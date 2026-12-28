// source_digest_test.go — the digest that binds a member's recorded
// kernel program to the Go source it was built from.
//
// A recording builds a member from Go and stores the program of that
// build; the replay of the program says nothing of the source after
// it. So the recording also stamps the row with a digest of the
// member's source (sourceDigests), and TestLintFamilyProofs computes
// the digest again from the source it reads and names each member
// whose two digests differ: its source was edited after its recording.
//
// What the digest covers is the member's declaration and every
// package-level declaration of its package that the declaration reaches
// by identifier: the family handle, a string constant a claim splices,
// a Go helper a proof calls. It is read from the tokens, so a comment,
// the layout of the lines and the cut of a string literal into
// `"a" + "b"` leave it alone.
//
// The family handle is reached by every member, and two of its
// arguments are not read as tokens. Of the chapter's abbreviation table
// (WithAbbrev) a member takes the entries it reads: the ones its texts
// spell as «Name», and the ones those entries spell. The chapter's
// vocabulary (WithVocabSpec) is taken by no member. So an entry or a
// word added for a new member leaves the digests of the others alone.
//
// What the digest does not cover: another entry's declaration (a
// restated dependency fails the replay of the stored program), a
// generated file, the chapter's vocabulary, a declaration of another
// package, and the engine.
package gates

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/familyblob"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// generatedSource reports whether a file of a chapter package is
// rendered by a generator: its declarations follow from what the
// generator read and are no part of a member's source.
func generatedSource(file string) bool {
	name := filepath.Base(file)
	return strings.HasSuffix(name, ".pb.go") || strings.HasPrefix(name, "zz_") && strings.HasSuffix(name, "_gen.go")
}

// sourceUnit is one package-level declaration as the digest reads it: a
// function, a method, one spec of a var, const or type declaration, or
// a whole const group whose values follow from the order of its specs.
type sourceUnit struct {
	name      string       // the first declared name; "T.m" for the method m of T
	file      string       // the file that declares it
	node      ast.Node     // the declaration's syntax, from its first token to its last
	keyword   token.Token  // var, const or type for a spec, whose own tokens begin at the name
	registers bool         // the declaration registers an entry
	table     *sourceTable // the table the declaration's value is, for a variable a WithAbbrev call names
	read      bool         // the fields below are computed
	sum       [sha256.Size]byte
	refs      []string
	spells    []string       // the abbreviation names its string tokens spell
	tables    []*sourceTable // the tables left out of sum, in source order
}

// sourceTable is an abbreviation table written out as a literal, read
// as its entries.
type sourceTable struct {
	lit     *ast.CompositeLit
	entries []sourceTableEntry
}

// sourceTableEntry is one entry of a table: its name, its fields in the
// form the digest hashes, and the entry names its texts spell.
type sourceTableEntry struct {
	name   string
	form   []byte
	spells []string
}

// readSourceTable reads e as a table written out: a composite literal
// whose elements are untyped literals of keyed fields, each field a
// string literal or a run of them joined by +, one of them the Name. It
// is nil for any other expression, which the digest reads as tokens.
func readSourceTable(e ast.Expr) *sourceTable {
	lit, ok := e.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	table := &sourceTable{lit: lit}
	for _, elt := range lit.Elts {
		entry, ok := elt.(*ast.CompositeLit)
		if !ok || entry.Type != nil {
			return nil
		}
		fields := map[string]string{}
		for _, f := range entry.Elts {
			kv, ok := f.(*ast.KeyValueExpr)
			if !ok {
				return nil
			}
			key, ok := kv.Key.(*ast.Ident)
			if !ok {
				return nil
			}
			value, ok := stringRun(kv.Value)
			if !ok {
				return nil
			}
			fields[key.Name] = value
		}
		name, ok := fields["Name"]
		if !ok {
			return nil
		}
		// The registry reads a name without the space around it, as the
		// parser reads the name a text spells.
		read := sourceTableEntry{name: strings.TrimSpace(name), form: []byte("entry\n")}
		spelled := map[string]bool{}
		for _, key := range slices.Sorted(maps.Keys(fields)) {
			read.form = append(read.form, key...)
			read.form = append(read.form, ' ')
			read.form = strconv.AppendQuote(read.form, fields[key])
			read.form = append(read.form, '\n')
			if key != "Name" {
				spelledAbbreviations(fields[key], spelled)
			}
		}
		read.spells = slices.Sorted(maps.Keys(spelled))
		table.entries = append(table.entries, read)
	}
	return table
}

// stringRun is the string e spells, for a string literal or a run of
// them joined by +: the run sourceTokens folds.
func stringRun(e ast.Expr) (string, bool) {
	switch x := e.(type) {
	case *ast.BasicLit:
		if x.Kind != token.STRING {
			return "", false
		}
		v, err := strconv.Unquote(x.Value)
		return v, err == nil
	case *ast.BinaryExpr:
		if x.Op != token.ADD {
			return "", false
		}
		left, ok := stringRun(x.X)
		if !ok {
			return "", false
		}
		right, ok := stringRun(x.Y)
		return left + right, ok
	}
	return "", false
}

// spelledAbbreviations adds to names each name text spells between
// guillemets, as the parser of a statement reads it: everything up to
// the closing guillemet, without the space around it.
func spelledAbbreviations(text string, names map[string]bool) {
	const opening, closing = "«", "»"
	for {
		open := strings.Index(text, opening)
		if open < 0 {
			return
		}
		text = text[open+len(opening):]
		end := strings.Index(text, closing)
		if end < 0 {
			return
		}
		names[strings.TrimSpace(text[:end])] = true
		text = text[end+len(closing):]
	}
}

// builderArgument is the one argument of a call of the family handle's
// builder method, `….method(argument)`, and nil for any other call.
func builderArgument(n ast.Node, method string) ast.Expr {
	call, ok := n.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil
	}
	if sel, ok := call.Fun.(*ast.SelectorExpr); !ok || sel.Sel.Name != method {
		return nil
	}
	return call.Args[0]
}

// packageSource indexes the hand-written package-level declarations of
// one chapter package by the names a reference reaches them under.
type packageSource struct {
	pkg     *chapterPackage
	byName  map[string][]*sourceUnit
	methods map[string][]*sourceUnit // by the receiver's type name
	bySpec  map[ast.Spec]*sourceUnit
}

// sourceUnits is the package's index, built once from the parse the
// package holds. A variable a WithAbbrev call names, whose value is a
// table written out, is marked as that table.
func (p *chapterPackage) sourceUnits(t *chapterRule) *packageSource {
	if p.source != nil {
		return p.source
	}
	ps := &packageSource{pkg: p, byName: map[string][]*sourceUnit{}, methods: map[string][]*sourceUnit{}, bySpec: map[ast.Spec]*sourceUnit{}}
	p.source = ps
	registering := map[ast.Spec]bool{}
	for _, s := range p.entrySites(t).sites {
		registering[s.spec] = true
	}
	for _, f := range p.files {
		if generatedSource(f) {
			continue
		}
		for _, d := range p.asts[f].Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				u := &sourceUnit{name: d.Name.Name, file: f, node: d}
				if d.Recv == nil {
					ps.declare(u, d.Name)
				} else if len(d.Recv.List) == 1 {
					receiver := receiverTypeName(d.Recv.List[0].Type)
					u.name = receiver + "." + d.Name.Name
					ps.methods[receiver] = append(ps.methods[receiver], u)
				}
			case *ast.GenDecl:
				if d.Tok == token.IMPORT {
					continue
				}
				if d.Tok == token.CONST && constsFollowOrder(d) {
					u := &sourceUnit{file: f, node: d}
					for _, spec := range d.Specs {
						ps.bySpec[spec] = u
						ps.declare(u, spec.(*ast.ValueSpec).Names...)
					}
					continue
				}
				for _, spec := range d.Specs {
					u := &sourceUnit{file: f, node: spec, keyword: d.Tok, registers: registering[spec]}
					ps.bySpec[spec] = u
					switch spec := spec.(type) {
					case *ast.ValueSpec:
						ps.declare(u, spec.Names...)
					case *ast.TypeSpec:
						ps.declare(u, spec.Name)
					}
				}
			}
		}
	}
	for _, f := range p.files {
		if generatedSource(f) {
			continue
		}
		ast.Inspect(p.asts[f], func(n ast.Node) bool {
			if id, ok := builderArgument(n, "WithAbbrev").(*ast.Ident); ok {
				for _, u := range ps.byName[id.Name] {
					if spec, ok := u.node.(*ast.ValueSpec); ok && len(spec.Names) == 1 && len(spec.Values) == 1 {
						u.table = readSourceTable(spec.Values[0])
					}
				}
			}
			return true
		})
	}
	return ps
}

// declare files u under each name it declares. The blank name and init
// are declared and never referred to.
func (ps *packageSource) declare(u *sourceUnit, names ...*ast.Ident) {
	for _, n := range names {
		if u.name == "" {
			u.name = n.Name
		}
		if n.Name != "_" && n.Name != "init" {
			ps.byName[n.Name] = append(ps.byName[n.Name], u)
		}
	}
}

// receiverTypeName is the type name of a method's receiver, under its
// pointer and its type arguments.
func receiverTypeName(t ast.Expr) string {
	for {
		switch x := t.(type) {
		case *ast.StarExpr:
			t = x.X
		case *ast.ParenExpr:
			t = x.X
		case *ast.IndexExpr:
			t = x.X
		case *ast.IndexListExpr:
			t = x.X
		case *ast.Ident:
			return x.Name
		default:
			return ""
		}
	}
}

// constsFollowOrder reports whether a const declaration's values depend
// on the order of its specs: a spec repeats the one before it, or one
// reads iota. Such a group is one unit.
func constsFollowOrder(d *ast.GenDecl) bool {
	found := false
	for _, spec := range d.Specs {
		if len(spec.(*ast.ValueSpec).Values) == 0 {
			return true
		}
		ast.Inspect(spec, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && id.Name == "iota" {
				found = true
			}
			return !found
		})
	}
	return found
}

// readUnit computes the unit's token sum, the names it refers to and
// the abbreviation names its strings spell. Two kinds of expression are
// left out of all three: a table written out, where it is the argument
// of a WithAbbrev call or the value of a variable such a call names,
// which is kept as its entries (tables); and the argument of a
// WithVocabSpec call. A WithAbbrev argument that is no table written
// out is read as the tokens it is.
func (ps *packageSource) readUnit(u *sourceUnit) {
	if u.read {
		return
	}
	u.read = true
	left := map[ast.Node]bool{}
	if u.table != nil {
		left[u.table.lit] = true
		u.tables = append(u.tables, u.table)
	}
	ast.Inspect(u.node, func(n ast.Node) bool {
		if left[n] {
			return false
		}
		if arg := builderArgument(n, "WithVocabSpec"); arg != nil {
			left[arg] = true
		} else if table := readSourceTable(builderArgument(n, "WithAbbrev")); table != nil {
			left[table.lit] = true
			u.tables = append(u.tables, table)
		}
		return true
	})
	slices.SortFunc(u.tables, func(a, b *sourceTable) int { return int(a.lit.Pos() - b.lit.Pos()) })
	cuts := slices.SortedFunc(maps.Keys(left), func(a, b ast.Node) int { return int(a.Pos() - b.Pos()) })

	// The source of the unit with a space for each expression left out.
	file := ps.pkg.fset.File(u.node.Pos())
	whole := ps.pkg.src[u.file]
	var src []byte
	at := file.Offset(u.node.Pos())
	for _, c := range cuts {
		src = append(src, whole[at:file.Offset(c.Pos())]...)
		src = append(src, ' ')
		at = file.Offset(c.End())
	}
	src = append(src, whole[at:file.Offset(u.node.End())]...)
	toks := foldedTokens(src)
	h := sha256.New()
	if u.keyword != token.ILLEGAL {
		h.Write([]byte(u.keyword.String() + "\n"))
	}
	h.Write(renderTokens(toks))
	h.Sum(u.sum[:0])

	spelled := map[string]bool{}
	for _, t := range toks {
		if t.tok == token.STRING {
			spelledAbbreviations(t.lit, spelled)
		}
	}
	u.spells = slices.Sorted(maps.Keys(spelled))

	names := map[string]bool{}
	var walk func(ast.Node)
	walk = func(n ast.Node) {
		ast.Inspect(n, func(n ast.Node) bool {
			if left[n] {
				return false
			}
			switch x := n.(type) {
			case *ast.SelectorExpr:
				// The selected name is a field, a method or another
				// package's declaration, never one of this package's.
				walk(x.X)
				return false
			case *ast.Ident:
				names[x.Name] = true
			}
			return true
		})
	}
	walk(u.node)
	u.refs = slices.Sorted(maps.Keys(names))
}

// sourceToken is one token of a declaration: an operator or keyword by
// its spelling, an identifier or a literal by its kind and text, a
// string by the text it spells.
type sourceToken struct {
	tok token.Token
	lit string
}

// sourceTokens renders the tokens of a declaration's source, one per
// line, in the form the digest hashes.
func sourceTokens(src []byte) []byte { return renderTokens(foldedTokens(src)) }

// foldedTokens is the token stream of a declaration's source as the
// digest reads it. Comments are not tokens. Three things the layout of
// the source decides are read out of the stream: a run of string
// literals joined by + is the one string it spells, so the cut of a
// long literal over several lines is not seen; a comma or a semicolon
// before a closing bracket, which a list broken over lines carries and
// the same list on one line does not, is dropped; and a semicolon is
// one token whether the source wrote it or a line end stands for it.
func foldedTokens(src []byte) []sourceToken {
	fset := token.NewFileSet()
	var s scanner.Scanner
	s.Init(fset.AddFile("", fset.Base(), len(src)), src, nil, 0)
	var toks []sourceToken
	for {
		_, tok, lit := s.Scan()
		if tok == token.EOF {
			break
		}
		toks = append(toks, sourceToken{tok, lit})
	}
	if s.ErrorCount > 0 {
		panic(fmt.Sprintf("sourceTokens: %d scan error(s) in a declaration the parser read:\n%s", s.ErrorCount, src))
	}
	text := func(t sourceToken) string {
		v, err := strconv.Unquote(t.lit)
		if err != nil {
			panic(fmt.Sprintf("sourceTokens: string literal %s: %v", t.lit, err))
		}
		return v
	}
	at := func(i int) token.Token {
		if i < len(toks) {
			return toks[i].tok
		}
		return token.EOF
	}
	var out []sourceToken
	for i := 0; i < len(toks); i++ {
		t := toks[i]
		next := at(i + 1)
		switch {
		case t.tok == token.STRING:
			v := text(t)
			// An index or a selector binds a literal before + does, so a
			// literal that carries one stays out of the run.
			for at(i+1) == token.ADD && at(i+2) == token.STRING && at(i+3) != token.LBRACK && at(i+3) != token.PERIOD {
				v += text(toks[i+2])
				i += 2
			}
			out = append(out, sourceToken{token.STRING, v})
		case t.tok == token.COMMA && (next == token.RPAREN || next == token.RBRACK || next == token.RBRACE):
		case t.tok == token.SEMICOLON && (next == token.RPAREN || next == token.RBRACE || next == token.EOF):
		case t.tok == token.SEMICOLON:
			out = append(out, sourceToken{tok: token.SEMICOLON})
		default:
			out = append(out, t)
		}
	}
	return out
}

// renderTokens writes a token stream one token per line.
func renderTokens(toks []sourceToken) []byte {
	var out []byte
	for _, t := range toks {
		switch {
		case t.tok == token.SEMICOLON:
			out = append(out, ';')
		case t.tok.IsLiteral():
			out = append(out, t.tok.String()...)
			out = append(out, ' ')
			out = strconv.AppendQuote(out, t.lit)
		default:
			out = append(out, t.tok.String()...)
		}
		out = append(out, '\n')
	}
	return out
}

// digest is the source digest of the member whose declaration is own:
// SHA-256 over the sum of own, then over the sums of the declarations
// own reaches, each as this member reads it (sumFor).
func (ps *packageSource) digest(own *sourceUnit) []byte {
	units, spelled := ps.reach(own)
	h := sha256.New()
	for _, u := range units {
		sum := u.sumFor(spelled)
		h.Write(sum[:])
	}
	return h.Sum(nil)
}

// sumFor is the unit's sum for a member that reads the table entries
// named in spelled: the token sum, hashed with those entries of the
// unit's tables, in table order, where there is one.
func (u *sourceUnit) sumFor(spelled map[string]bool) [sha256.Size]byte {
	var entries []byte
	for _, table := range u.tables {
		for _, e := range table.entries {
			if spelled[e.name] {
				entries = append(entries, e.form...)
			}
		}
	}
	if len(entries) == 0 {
		return u.sum
	}
	h := sha256.New()
	h.Write(u.sum[:])
	h.Write(entries)
	var sum [sha256.Size]byte
	h.Sum(sum[:0])
	return sum
}

// entriesRead names the table entries the digest of the member declared
// by own takes, sorted.
func (ps *packageSource) entriesRead(own *sourceUnit) []string {
	units, spelled := ps.reach(own)
	var names []string
	for _, u := range units {
		for _, table := range u.tables {
			for _, e := range table.entries {
				if spelled[e.name] {
					names = append(names, e.name)
				}
			}
		}
	}
	slices.Sort(names)
	return names
}

// reach is own followed by the declarations own reaches, sorted by
// name, and the names of the table entries the member reads. A
// declaration is reached when a declaration already taken names it: by
// an identifier, or, for a method, by its receiver's type. The reach
// stops at a declaration that registers another entry. A name is
// resolved without its scope, so a local variable spelled as a
// package-level declaration takes that declaration in. An entry is read
// when a string of a declaration taken spells its name, or an entry
// read does.
func (ps *packageSource) reach(own *sourceUnit) ([]*sourceUnit, map[string]bool) {
	taken := map[*sourceUnit]bool{own: true}
	queue := []*sourceUnit{own}
	var reached []*sourceUnit
	for len(queue) > 0 {
		u := queue[0]
		queue = queue[1:]
		ps.readUnit(u)
		for _, name := range u.refs {
			for _, v := range slices.Concat(ps.byName[name], ps.methods[name]) {
				if !taken[v] && !v.registers {
					taken[v] = true
					reached = append(reached, v)
					queue = append(queue, v)
				}
			}
		}
	}
	slices.SortFunc(reached, func(a, b *sourceUnit) int {
		if c := strings.Compare(a.name, b.name); c != 0 {
			return c
		}
		if c := strings.Compare(a.file, b.file); c != 0 {
			return c
		}
		return int(a.node.Pos() - b.node.Pos())
	})
	units := append([]*sourceUnit{own}, reached...)
	spelled := map[string]bool{}
	for _, u := range units {
		for _, name := range u.spells {
			spelled[name] = true
		}
	}
	for grew := true; grew; {
		grew = false
		for _, u := range units {
			for _, table := range u.tables {
				for _, e := range table.entries {
					if !spelled[e.name] {
						continue
					}
					for _, name := range e.spells {
						if !spelled[name] {
							spelled[name], grew = true, true
						}
					}
				}
			}
		}
	}
	return units, spelled
}

// memberSourceDigest is the source digest of the entry e, a member of
// the package's family. A member no declaration of the package
// registers under a literal Name has no source to digest, which is an
// error.
func (p *chapterPackage) memberSourceDigest(t *chapterRule, e *registry.ProofEntry) ([]byte, error) {
	ps := p.sourceUnits(t)
	for _, s := range p.entrySites(t).sites {
		if s.entry == e {
			if own := ps.bySpec[s.spec]; own != nil {
				return ps.digest(own), nil
			}
		}
	}
	return nil, fmt.Errorf("%s: no hand-written declaration in %s registers it under a literal Name, so its source has no digest", e.Name, p.dir)
}

// readFamilyPackage reads the package of one family: every Go file of
// its directory but the tests, as the chapter walk reads them.
func readFamilyPackage(t *testing.T, family *registry.Family) *chapterPackage {
	t.Helper()
	dir := familyDir(family)
	listing, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("read %s: %v", dir, err)
	}
	var files []string
	for _, d := range listing {
		if name := d.Name(); !d.IsDir() && strings.HasSuffix(name, ".go") && !strings.HasSuffix(name, "_test.go") {
			files = append(files, filepath.Join(dir, name))
		}
	}
	if len(files) == 0 {
		t.Fatalf("%s: no Go file in %s", family.Name, dir)
	}
	return readChapterPackage(t, files, map[string]*registry.Family{filepath.ToSlash(dir): family})
}

// sourceDigests reads the package of each family the entries stand in,
// once, and returns each entry's source digest by its name. A recorder
// calls it before it builds a member, when the source on disk is the
// source its binary was compiled from a moment earlier; a package is
// held only while its members are digested.
func sourceDigests(t *testing.T, entries []*registry.ProofEntry) map[string][]byte {
	t.Helper()
	byFamily := map[*registry.Family][]*registry.ProofEntry{}
	var families []*registry.Family
	for _, e := range entries {
		f := e.Family()
		if byFamily[f] == nil {
			families = append(families, f)
		}
		byFamily[f] = append(byFamily[f], e)
	}
	digests := make(map[string][]byte, len(entries))
	for _, f := range families {
		pkg := readFamilyPackage(t, f)
		// The collector reports the entry lints' findings to its rule;
		// they are not this caller's.
		rule := &chapterRule{}
		for _, e := range byFamily[f] {
			digest, err := pkg.memberSourceDigest(rule, e)
			if err != nil {
				t.Fatal(err)
			}
			digests[e.Name] = digest
		}
	}
	return digests
}

// TestLintFamilyProofs checks the bindings of all stored rows, including
// retired names, and holds each row that carries a source digest to the
// source the chapter walk reads. TestReplayCertificates requires and
// executes every proof.
func TestLintFamilyProofs(t *testing.T) { checkChapters(t) }

func lintFamilyProofs(r *chapterRule) {
	checked, stamped := 0, 0
	visited := map[*registry.Family]bool{}
	r.visit = func(pkg *chapterPackage) {
		family := pkg.family
		if family == nil {
			return
		}
		visited[family] = true
		path := familyPBPath(family)
		raw, err := familyblob.ReadProofs(path)
		if err != nil {
			r.Errorf("%v", err)
			return
		}
		if raw == nil {
			return
		}
		rows, err := familyblob.DecodeProofs(raw)
		if err != nil {
			r.Errorf("%s: %v", familyblob.ProofPath(path), err)
			return
		}
		cache := proof.DecodeCNFCache(family.CNF)
		for _, name := range slices.Sorted(maps.Keys(rows.Members)) {
			e, ok := registry.ByName(name)
			if !ok || e.Family() != family || e.ServedAsAxiom() {
				r.Errorf("%s: retired proof for %s, GC the family", familyblob.ProofPath(path), name)
				continue
			}
			if err := checkFamilyInputs(cache, e); err != nil {
				r.Errorf("%v", err)
			}
			if err := rows.Check(cache, name, e.Key); err != nil {
				r.Errorf("%v", err)
			}
			checked++
			recorded := rows.Members[name].SourceDigest
			if len(recorded) == 0 {
				continue
			}
			stamped++
			current, err := pkg.memberSourceDigest(r, e)
			if err != nil {
				r.Errorf("%v", err)
			} else if !bytes.Equal(current, recorded) {
				r.Errorf("%s: the source changed after its recording, record this member", name)
			}
		}
	}
	r.finish = func(t *testing.T) {
		for _, family := range lintFamilies(t) {
			if !visited[family] {
				t.Errorf("%s: the chapter walk read no package at %s, so its kernel certificate records are unchecked", family.Name, familyDir(family))
			}
		}
		t.Logf("checked %d kernel certificate records: %d carry a source digest and were held to the source, %d carry none",
			checked, stamped, checked-stamped)
	}
}

// digestSources parses in-memory files as one chapter package of no
// family and returns the source digest of the entry declared under each
// literal Name.
func digestSources(t *testing.T, files map[string]string) map[string][]byte {
	t.Helper()
	p, rule := parseSources(t, files), &chapterRule{}
	ps := p.sourceUnits(rule)
	digests := map[string][]byte{}
	for _, s := range p.entrySites(rule).sites {
		digests[s.nameLit] = ps.digest(ps.bySpec[s.spec])
	}
	return digests
}

// digestProbe returns, for the entry declared under each literal Name
// in the in-memory files, the names of the table entries its digest
// takes, sorted.
func digestProbe(t *testing.T, files map[string]string) map[string][]string {
	t.Helper()
	p, rule := parseSources(t, files), &chapterRule{}
	ps := p.sourceUnits(rule)
	read := map[string][]string{}
	for _, s := range p.entrySites(rule).sites {
		read[s.nameLit] = ps.entriesRead(ps.bySpec[s.spec])
	}
	return read
}

// parseSources parses in-memory files as one chapter package of no
// family.
func parseSources(t *testing.T, files map[string]string) *chapterPackage {
	t.Helper()
	p := &chapterPackage{dir: "p", fset: token.NewFileSet(), src: map[string][]byte{}, asts: map[string]*ast.File{}}
	for _, f := range slices.Sorted(maps.Keys(files)) {
		src := []byte(files[f])
		af, err := parser.ParseFile(p.fset, f, src, parser.SkipObjectResolution)
		if err != nil {
			t.Fatalf("parse %s: %v", f, err)
		}
		p.files = append(p.files, f)
		p.src[f], p.asts[f] = src, af
		p.parsed = append(p.parsed, af)
	}
	return p
}

// TestSourceDigest: a member's digest stands through an edit that
// changes no token it reads — a comment, the layout, the cut of a
// string literal, another member's declaration, a generated file, a
// declaration it does not reach — and moves with a token of its own
// declaration and of each declaration it reaches: a helper, a helper's
// helper, a constant, a type's method, the family handle, and a table
// the handle computes instead of writing it out.
func TestSourceDigest(t *testing.T) {
	const family = `package p

import "registry"

// The family handle.
var family = registry.NewFamily("d/p", nil).WithAbbrev(tableOf(words))

var words = map[string]string{"ab": "a long word"}
`
	const proofs = `package p

// A is the first member.
var A = aThm{family.Add(registry.ProofEntry{
	Name: "A",
	Key:  "prop_a",
	Build: family.Theorem(
		"∀n:num. n ≤ n * n",
		func(a *Argument) {
			a.Show("the square is no smaller", By(B.At(n), helper(a, word)))
		}),
})}

var B = bThm{family.Add(registry.ProofEntry{
	Name:  "B",
	Key:   "prop_b",
	Build: family.Theorem("∀n:num. n ≤ n", func(a *Argument) { a.Show("reflexivity", By()) }),
})}

const word = "first"

const unread = "never read"

func helper(a *Argument, w string) Action { return inner(a.Cite(w)) }

func inner(x Action) Action { return x }

type aThm struct{ registry.Entry }

func (t aThm) At(n any) Action { return nil }
`
	const generated = `package p

type bThm struct{ registry.Entry }

type Action any
`
	base := map[string]string{"family.go": family, "proofs.go": proofs, "zz_typed_thms_gen.go": generated}
	want := digestSources(t, base)
	if len(want["A"]) != sha256.Size || len(want["B"]) != sha256.Size || bytes.Equal(want["A"], want["B"]) {
		t.Fatalf("digests of A and B: %x, %x", want["A"], want["B"])
	}
	edit := func(file, old, new string) map[string][]byte {
		t.Helper()
		if !strings.Contains(base[file], old) {
			t.Fatalf("%s does not hold %q", file, old)
		}
		edited := maps.Clone(base)
		edited[file] = strings.Replace(base[file], old, new, 1)
		return digestSources(t, edited)
	}
	for _, tc := range []struct {
		what           string
		file, old, new string
		moves          bool
	}{
		{"a comment", "proofs.go", "// A is the first member.", "// A is the member\n// stated first.", false},
		{"a comment inside the proof", "proofs.go", "a.Show(\"the square", "// The one step.\n\t\t\ta.Show(\"the square", false},
		{"the layout of an argument list", "proofs.go", "By(B.At(n), helper(a, word))", "By(\n\t\t\t\tB.At(n),\n\t\t\t\thelper(a, word),\n\t\t\t)", false},
		{"a string cut in two", "proofs.go", `"the square is no smaller"`, "\"the square is \" +\n\t\t\t\t\"no smaller\"", false},
		{"a string cut in three", "proofs.go", `"∀n:num. n ≤ n * n"`, `"∀n:num. " + "n ≤ " + "n * n"`, false},
		{"a raw string for a quoted one", "proofs.go", `"the square is no smaller"`, "`the square is no smaller`", false},
		{"another member's proof", "proofs.go", `a.Show("reflexivity", By())`, `a.Show("reflexivity", ByArith())`, false},
		{"another member's statement", "proofs.go", `"∀n:num. n ≤ n"`, `"∀m:num. m ≤ m"`, false},
		{"a constant it does not read", "proofs.go", `"never read"`, `"read by no one"`, false},
		{"a generated declaration it names", "zz_typed_thms_gen.go", "type Action any", "type Action interface{ run() }", false},
		{"the family handle's comment", "family.go", "// The family handle.", "// The handle.", false},

		{"a word of a claim", "proofs.go", "the square is no smaller", "the square is no larger", true},
		{"a word across the cut of a string", "proofs.go", `"the square is no smaller"`, `"the square is" + "no smaller"`, true},
		{"its statement", "proofs.go", "n ≤ n * n", "n ≤ n + n", true},
		{"a premise", "proofs.go", "By(B.At(n), helper(a, word))", "By(B.At(n))", true},
		{"its key", "proofs.go", `"prop_a"`, `"prop_c"`, true},
		{"a helper", "proofs.go", "return inner(a.Cite(w))", "return inner(a.Read(w))", true},
		{"a helper's helper", "proofs.go", "{ return x }", "{ return nil }", true},
		{"a constant it reads", "proofs.go", `"first"`, `"second"`, true},
		{"a method of its wrapper type", "proofs.go", "func (t aThm) At(n any) Action { return nil }", "func (t aThm) At(n any) Action { return By() }", true},
		{"the family handle", "family.go", `"d/p"`, `"d/q"`, true},
		{"a table the handle computes", "family.go", `"a long word"`, `"another word"`, true},
	} {
		got := edit(tc.file, tc.old, tc.new)
		if moved := !bytes.Equal(got["A"], want["A"]); moved != tc.moves {
			t.Errorf("%s: the digest of A moved = %t, want %t", tc.what, moved, tc.moves)
		}
	}

	// B reads the family handle and nothing else of the package: A's
	// helper and constant are not B's.
	if got := edit("proofs.go", "return inner(a.Cite(w))", "return inner(a.Read(w))"); !bytes.Equal(got["B"], want["B"]) {
		t.Error("a helper B does not call moved the digest of B")
	}
	if got := edit("family.go", `"a long word"`, `"another word"`); bytes.Equal(got["B"], want["B"]) {
		t.Error("a table the handle computes left the digest of B as it was")
	}

	// A declaration moved to another file of the package, or into a
	// group, is the same declaration.
	moved := maps.Clone(base)
	moved["proofs.go"] = strings.Replace(proofs, "const word = \"first\"\n", "", 1)
	moved["words.go"] = "package p\n\nconst (\n\tword = \"first\"\n)\n"
	if got := digestSources(t, moved); !bytes.Equal(got["A"], want["A"]) {
		t.Error("moving a constant to another file moved the digest of A")
	}
}

// TestSourceDigestFamilyHandle: of the family handle a member takes the
// tokens outside the chapter's table and vocabulary, and of the table
// the entries its texts spell, through any number of entries. So an
// entry no member spells and a word of the vocabulary move no digest,
// an entry's text moves the members that read it, and any other
// argument of the handle moves them all. A table declared as a variable
// the handle names reads as one written in the handle.
func TestSourceDigestFamilyHandle(t *testing.T) {
	const inHandle = `package p

var family = registry.NewFamily("d/p", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(q.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "unit", Text: "{x:A | x = K.one}"},
	{Name: "ball", Text: "λr:real. {x:A | dist(x, «unit») < r}"},
	{Name: "lone", Text: "K.zero"},
}).WithVocabSpec(vocab)
`
	const inVariable = `package p

var family = registry.NewFamily("d/p", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(q.ChapterAbbrev).WithAbbrev(ChapterTable).WithVocabSpec(vocab)

var ChapterTable = Abbrev{
	{Name: "unit", Text: "{x:A | x = K.one}"},
	{Name: "ball", Text: "λr:real. {x:A | dist(x, «unit») < r}"},
	{Name: "lone", Text: "K.zero"},
}
`
	const vocab = `package p

var vocab = registry.NewVocabSpec(shared).Op("+", "add").Var("K", "field_on(A)")

var shared = []string{"dist"}
`
	const proofs = `package p

var Ball = family.Add(registry.ProofEntry{
	Name:  "Ball",
	Build: family.Theorem("∀r:real. &0 < r ⇒ K.one ∈ «ball»(r)", func(a *Argument) { a.Show("the centre", By()) }),
})

var Lone = family.Add(registry.ProofEntry{
	Name:  "Lone",
	Build: family.Theorem("«lone» + «lone» = «lone»", func(a *Argument) { a.Show(zeroLaw, By()) }),
})

var Const = family.Add(registry.ProofEntry{
	Name:  "Const",
	Build: family.Theorem("K.zero + K.zero = K.zero", func(a *Argument) { a.Show(zeroLaw, By()) }),
})

var Plain = family.Add(registry.ProofEntry{
	Name:  "Plain",
	Build: family.Theorem("∀x:A. x = x", func(a *Argument) { a.Show("reflexivity", By()) }),
})

const zeroLaw = "« lone » is neutral"
`
	members := []string{"Ball", "Lone", "Const", "Plain"}
	for _, layout := range []struct{ what, family string }{
		{"a table written in the handle", inHandle},
		{"a table in a variable the handle names", inVariable},
	} {
		base := map[string]string{"family.go": layout.family, "vocab.go": vocab, "proofs.go": proofs}
		want := digestSources(t, base)
		for _, tc := range []struct {
			what           string
			file, old, new string
			moves          string // the members whose digest moves, space-separated
		}{
			{"an entry no member spells", "family.go", "\t{Name: \"lone\"", "\t{Name: \"extra\", Text: \"«unit» ∪ «unit»\"},\n\t{Name: \"lone\"", ""},
			{"the cut of an entry's text", "family.go", `"{x:A | x = K.one}"`, "\"{x:A | \" +\n\t\t\"x = K.one}\"", ""},
			{"the layout of an entry", "family.go", `{Name: "lone", Text: "K.zero"}`, "{\n\t\tText: \"K.zero\",\n\t\tName: \"lone\",\n\t}", ""},
			{"a word of the vocabulary", "vocab.go", `.Var("K", "field_on(A)")`, `.Var("K", "field_on(A)").Var("L", "field_on(A)")`, ""},
			{"a declaration the vocabulary names", "vocab.go", `{"dist"}`, `{"dist", "norm"}`, ""},
			{"the vocabulary the handle names", "family.go", "WithVocabSpec(vocab)", "WithVocabSpec(registry.NewVocabSpec())", ""},

			{"the text of an entry a member spells", "family.go", `"K.zero"`, `"K.one"`, "Lone Const"},
			{"the text of an entry spelled applied", "family.go", "< r}", "≤ r}", "Ball"},
			{"the text of an entry another entry spells", "family.go", "x = K.one", "x = K.zero", "Ball"},
			{"the name of an entry a member spells", "family.go", `Name: "lone"`, `Name: "alone"`, "Lone Const"},
			{"an entry taken from the table", "family.go", "\t{Name: \"unit\", Text: \"{x:A | x = K.one}\"},\n", "", "Ball"},

			{"the coercion domain", "family.go", "RealDomain", "IntDomain", "Ball Lone Const Plain"},
			{"the table of another chapter", "family.go", "q.ChapterAbbrev", "r.ChapterAbbrev", "Ball Lone Const Plain"},
			{"the family's name", "family.go", `"d/p"`, `"d/q"`, "Ball Lone Const Plain"},
			{"a builder call taken away", "family.go", ".WithVocabSpec(vocab)", "", "Ball Lone Const Plain"},
		} {
			if !strings.Contains(base[tc.file], tc.old) {
				t.Fatalf("%s: %s does not hold %q", layout.what, tc.file, tc.old)
			}
			edited := maps.Clone(base)
			edited[tc.file] = strings.Replace(base[tc.file], tc.old, tc.new, 1)
			got := digestSources(t, edited)
			var moved []string
			for _, m := range members {
				if !bytes.Equal(got[m], want[m]) {
					moved = append(moved, m)
				}
			}
			if strings.Join(moved, " ") != tc.moves {
				t.Errorf("%s, %s: the digests that moved are [%s], want [%s]", layout.what, tc.what, strings.Join(moved, " "), tc.moves)
			}
		}
		for member, entries := range map[string]string{"Ball": "ball unit", "Lone": "lone", "Const": "lone", "Plain": ""} {
			if got := strings.Join(digestProbe(t, base)[member], " "); got != entries {
				t.Errorf("%s: %s reads the entries [%s] of the table, want [%s]", layout.what, member, got, entries)
			}
		}
	}
}

// TestSourceTokens: the stream the digest hashes, on the three readings
// it makes of the layout.
func TestSourceTokens(t *testing.T) {
	for _, tc := range []struct{ a, b string }{
		{`f("a" + "b", x)`, "f(\n\t\"ab\", // joined\n\tx,\n)"},
		{"T{1, 2}", "T{\n\t1,\n\t2,\n}"},
		{"func() { g(); h() }", "func() {\n\tg()\n\th()\n}"},
		{`x + "a" + "b"`, `x + "ab"`},
	} {
		if a, b := sourceTokens([]byte(tc.a)), sourceTokens([]byte(tc.b)); !bytes.Equal(a, b) {
			t.Errorf("%q and %q read differently:\n%s\n%s", tc.a, tc.b, a, b)
		}
	}
	for _, tc := range []struct{ a, b string }{
		{`"a" + "b"[0:1]`, `"ab"[0:1]`},
		{`"a" + "b".f`, `"ab".f`},
		{`f("a", "b")`, `f("ab")`},
		{`f("a")`, `f(a)`},
		{"x = 1", "x = 01"},
		{"g(); h()", "g(h())"},
	} {
		if a, b := sourceTokens([]byte(tc.a)), sourceTokens([]byte(tc.b)); bytes.Equal(a, b) {
			t.Errorf("%q and %q read alike:\n%s", tc.a, tc.b, a)
		}
	}
}
