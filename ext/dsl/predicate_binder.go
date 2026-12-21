// predicate_binder.go — predicate binders: a predicate standing as the
// type of the variable it is said of.
//
// A chapter's predicate may say what a variable IS: `vec⟨n⟩(u)`, u is a
// vector of dimension n; `matrix⟨n, m⟩(P)`, P is an n×m matrix. A
// statement over such a variable binds it at its carrier and states the
// predicate among its premises. A definition that declares the
// predicate's SUBJECT — its last argument, the one the predicate is
// said of (registry.DefEntry.Subject) — lets a text write the predicate
// where the subject's type goes:
//
//	∀u v:vec⟨n⟩(real). H ⇒ C   ↦ ∀u v:(num → real). vec⟨n⟩(u) ∧ vec⟨n⟩(v) ∧ H ⇒ C
//	∀u:vec⟨n⟩(real). C         ↦ ∀u:(num → real). vec⟨n⟩(u) ⇒ C
//	∃u:vec⟨n⟩(real). Q         ↦ ∃u:(num → real). vec⟨n⟩(u) ∧ Q
//	{u:vec⟨n⟩(real) | φ}       ↦ {u:(num → real) | vec⟨n⟩(u) ∧ φ}
//
// The ⟨…⟩ holds the predicate's dimensions, as its application's does.
// The parentheses hold the types the subject's type is written at: its
// type letters, in the order the subject's type first spells them, and
// no parentheses where it has none. The predicate's implicit prefix is
// the scope's, as in the application `vec⟨n⟩(u)` the binder stands for.
//
// The premises of a RUN of binders — the binders of one quantifier
// standing directly one under another — go together, in the binders'
// order, in front of what the run's body already assumes: the leading
// conjuncts of the antecedent under ∀ (the body itself becomes the
// consequent where it has none), of the body under ∃, of the condition
// in a set-builder. That is where the standard form puts them, so a
// statement whose memberships lead its hypotheses and the same
// statement written with predicate binders are one AST, one kernel
// term and one key. A bundle binder differs here on purpose: its
// structure fact stands curried above the binders that follow, whose
// types and arguments it scopes, and a predicate scopes nothing. `∃!`
// binds one variable to a run, since a premise moved under a second
// `∃!` would change what is unique.
//
// The parser is scope-free: it reads `name⟨…⟩(types)` in a type
// position into an astTypeNamed carrying the suffix's terms
// (parsePredicateType). expandPredicateBinders writes every binder out
// before any pass reads the text's names or types, so nothing below
// the AST changes. foldPredicateBinders is the printer's half, run last
// by ChapterSpelling: the leading premises of a run that are its own
// binders' predicates, in the binders' order, go back into the binders.
// The two are inverse on what the fold writes, which is why the fold
// keeps one premise above a consequent that is itself an implication
// or a further binder of the run's quantifier, and one conjunct under ∃.

package dsl

import (
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/utils"
)

// SubjectSyntax is a predicate's declaration that it is said of its last
// argument, so that it may stand as that argument's type in a binder.
// Type is the subject's type in the definition's own type variables.
type SubjectSyntax struct {
	Type core.HolType
}

// letters are the type variables of the subject's type, in the order it
// first spells them: what a predicate binder's parentheses list.
func (s *SubjectSyntax) letters() []core.VarType {
	var out []core.VarType
	for _, v := range s.Type.TypeVars() {
		if !slices.ContainsFunc(out, func(o core.VarType) bool { return o.Name() == v.Name() }) {
			out = append(out, v)
		}
	}
	return out
}

// carrier is the subject's type at the letters' types.
func (s *SubjectSyntax) carrier(at []core.HolType) core.HolType {
	letters := s.letters()
	substs := make([]core.TypeSubst, len(letters))
	for i, v := range letters {
		substs[i] = core.MakeTypeSubst(v, at[i])
	}
	return s.Type.Substitute(substs...)
}

// lettersAt reads the letters' types off a carrier, ok false for a type
// that is no instance of the subject's.
func (s *SubjectSyntax) lettersAt(carrier core.HolType) (at []core.HolType, ok bool) {
	var env []core.TypeSubst
	any := utils.Predicate[core.VarType](func(core.VarType) bool { return true })
	if !core.MatchTypeInto(s.Type, carrier, any, &env) {
		return nil, false
	}
	for _, v := range s.letters() {
		var t core.HolType = v
		for _, e := range env {
			if e.VarType.Name() == v.Name() {
				t = e.HolType
			}
		}
		at = append(at, t)
	}
	return at, true
}

const predicateBinderSuggestion = "a predicate that declares its subject (registry.DefEntry.Subject) stands as the whole type of a ∀ or ∃ binder or of a set-builder's variable — ∀u:vec⟨n⟩(real). body — its dimensions in the ⟨…⟩ and, in the parentheses, the types its subject's type is written at"

// parsePredicateType reads a predicate standing as a type, after its
// name: the ⟨…⟩ of dimensions, then the optional parenthesized types.
func (p *parser) parsePredicateType(name token) (astType, *InputDiagnostic) {
	bindings, dims, err := p.parseHeadAnnotation()
	if err != nil {
		return nil, err
	}
	if len(bindings) > 0 {
		return nil, &InputDiagnostic{Position: bindings[0].pos, Code: CodeParseError,
			Message:    fmt.Sprintf("%s⟨…⟩ as a binder's type writes a type letter in its parentheses, not in the ⟨…⟩", name.text),
			Suggestion: predicateBinderSuggestion}
	}
	closing := p.tokens[p.pos-1]
	node := &astTypeNamed{name: name.text, dims: dims, pos: name.pos, end: closing.pos + len(closing.text)}
	if p.peek().kind == tokLParen {
		p.advance()
		for {
			arg, err := p.parseType()
			if err != nil {
				return nil, err
			}
			node.args = append(node.args, arg)
			if p.peek().kind != tokComma {
				break
			}
			p.advance()
		}
		closeTok, err := p.expect(tokRParen)
		if err != nil {
			return nil, err
		}
		node.end = closeTok.pos + len(closeTok.text)
	}
	p.typeNames = append(p.typeNames, node)
	return node, nil
}

// predicateType reports the predicate a binder's type names and its
// syntax, nil where the type names none.
func predicateType(table SyntaxTable, t astType) (*astTypeNamed, *ConstSyntax) {
	named, ok := t.(*astTypeNamed)
	if !ok || table == nil {
		return nil, nil
	}
	syn := table.ConstSyntax(named.name)
	if syn == nil || syn.Subject == nil {
		return nil, nil
	}
	return named, syn
}

// quantifierRun is the run of binders n opens: n and the binders of its
// quantifier directly under it.
func quantifierRun(n *astQuantNode) []*astQuantNode {
	run := []*astQuantNode{n}
	if n.quantifier == utils.UniqueStr {
		return run
	}
	for {
		next, ok := run[len(run)-1].body.(*astQuantNode)
		if !ok || next.quantifier != n.quantifier {
			return run
		}
		run = append(run, next)
	}
}

// comprehensionCondition is the condition slot of the set-builder a run
// of ∃ binders ends in (parseSetBuilderCore), nil for any other body.
func comprehensionCondition(body astNode) *astNode {
	app, ok := body.(*astApp)
	if !ok || len(app.args) != 3 {
		return nil
	}
	if f, isVar := app.fun.(*astVar); !isVar || f.name != "comprehension_spec" || len(f.typeAnnot) > 0 {
		return nil
	}
	return &app.args[1]
}

// premiseSlot is where a run's premises stand: the antecedent under ∀
// (nil with implies set where the body has none), the body under ∃, the
// condition in a set-builder.
func premiseSlot(run []*astQuantNode) (slot *astNode, implies bool) {
	last := run[len(run)-1]
	if run[0].quantifier == utils.ForAllStr {
		if imp, ok := last.body.(*astBinOp); ok && imp.op == utils.ImplyStr {
			return &imp.left, true
		}
		return nil, true
	}
	if cond := comprehensionCondition(last.body); cond != nil {
		return cond, false
	}
	return &last.body, false
}

// leftmostConjunct is the first conjunct of a left-associated ∧ chain,
// as a slot.
func leftmostConjunct(slot *astNode) *astNode {
	for {
		b, ok := (*slot).(*astBinOp)
		if !ok || b.op != utils.AndStr {
			return slot
		}
		slot = &b.left
	}
}

// conjuncts are the conjuncts of a left-associated ∧ chain in order.
func conjuncts(n astNode) []astNode {
	if b, ok := n.(*astBinOp); ok && b.op == utils.AndStr {
		return append(conjuncts(b.left), b.right)
	}
	return []astNode{n}
}

// dropLeadingConjuncts removes the first k conjuncts of a
// left-associated ∧ chain, keeping the nodes that remain; out is nil
// where none does.
func dropLeadingConjuncts(n astNode, k int) (out astNode, dropped int) {
	b, ok := n.(*astBinOp)
	if !ok || b.op != utils.AndStr {
		if k > 0 {
			return nil, 1
		}
		return n, 0
	}
	left, dropped := dropLeadingConjuncts(b.left, k)
	if left == nil {
		if dropped < k {
			return nil, dropped + 1
		}
		return b.right, dropped
	}
	b.left = left
	return b, dropped
}

// expandPredicateBinders writes out every predicate binder under roots
// and returns typeNames without the nodes that named a predicate, which
// name no type. A predicate type anywhere but a binder's whole type
// stays in the list, where the type-name check refuses it.
func expandPredicateBinders(scope *ParseScope, roots []*astNode, typeNames []*astTypeNamed) ([]*astTypeNamed, *InputDiagnostic) {
	if scope == nil || scope.Syntax == nil {
		return typeNames, nil
	}
	written, _, diag := writeOutPredicateBinders(scope.Syntax, roots)
	if diag != nil || len(written) == 0 {
		return typeNames, diag
	}
	return slices.DeleteFunc(slices.Clone(typeNames), func(n *astTypeNamed) bool { return written[n] }), nil
}

// writeOutPredicateBinders is the expansion over the roots of one text:
// written holds the predicate type nodes it read, binders counts the
// binders it wrote out — a group `∀u v:vec⟨n⟩(real).` is one node and
// two binders.
func writeOutPredicateBinders(table SyntaxTable, roots []*astNode) (written map[*astTypeNamed]bool, binders int, diag *InputDiagnostic) {
	var quants []*astQuantNode
	var lambdas []*astAbsNode
	for _, r := range roots {
		walkAST(*r, func(n astNode) {
			switch n := n.(type) {
			case *astQuantNode:
				quants = append(quants, n)
			case *astAbsNode:
				lambdas = append(lambdas, n)
			}
		})
	}
	// Inner binders first: each premise goes in front of the ones
	// already placed, so a run's premises end in its binders' order.
	carriers := map[*astTypeNamed]astType{}
	for _, q := range slices.Backward(quants) {
		t, syn := predicateType(table, q.varType)
		if t == nil {
			continue
		}
		carrier, ok := carriers[t]
		if !ok {
			var err *InputDiagnostic
			if carrier, err = predicateCarrier(t, syn); err != nil {
				return nil, 0, err
			}
			carriers[t] = carrier
		}
		if err := placePredicatePremise(q, t); err != nil {
			return nil, 0, err
		}
		q.varType = carrier
		binders++
	}
	// The identity set-builder writes its variable's type on the λ it
	// lowers to as well (parseSetBuilderCore): the same node.
	for _, lam := range lambdas {
		if t, ok := lam.varType.(*astTypeNamed); ok {
			if carrier, expanded := carriers[t]; expanded {
				lam.varType = carrier
			}
		}
	}
	written = map[*astTypeNamed]bool{}
	for t := range carriers {
		written[t] = true
	}
	return written, binders, nil
}

// predicateCarrier is the type a predicate binder binds its variable
// at: the subject's type at the types the parentheses list.
func predicateCarrier(t *astTypeNamed, syn *ConstSyntax) (astType, *InputDiagnostic) {
	refuse := func(format string, args ...any) (astType, *InputDiagnostic) {
		return nil, &InputDiagnostic{Position: t.pos, Code: CodeValidation,
			Message: fmt.Sprintf(format, args...), Suggestion: predicateBinderSuggestion}
	}
	if len(t.dims) != syn.Dims {
		return refuse("%s takes %d dimension(s) in its ⟨…⟩; the binder writes %d", t.name, syn.Dims, len(t.dims))
	}
	letters := syn.Subject.letters()
	if len(t.args) != len(letters) {
		return refuse("%s's subject has type %s: the binder writes %d type(s) in its parentheses where that type has %d letter(s)",
			t.name, ext.FormatType(syn.Subject.Type), len(t.args), len(letters))
	}
	at := make([]core.HolType, len(t.args))
	for i, a := range t.args {
		at[i] = resolveType(a)
	}
	return astTypeOf(syn.Subject.carrier(at)), nil
}

// placePredicatePremise states q's predicate of q's variable in front
// of what q's run assumes.
func placePredicatePremise(q *astQuantNode, t *astTypeNamed) *InputDiagnostic {
	if q.quantifier == utils.HilbertStr {
		return &InputDiagnostic{Position: q.pos, Code: CodeValidation,
			Message:    fmt.Sprintf("%s⟨…⟩ as the type of an ε binder: a predicate binder is ∀, ∃ or a set-builder's", t.name),
			Suggestion: predicateBinderSuggestion}
	}
	run := quantifierRun(q)
	named := map[string]bool{}
	for _, d := range t.dims {
		collectASTNames(d, named)
	}
	for _, b := range run {
		for _, name := range b.boundNames() {
			if named[name] {
				return &InputDiagnostic{Position: t.pos, Code: CodeValidation,
					Message: fmt.Sprintf("%s's binder reads its dimension at %s, which the same run of binders binds: bind %s before the run, or state %s⟨…⟩(%s) as a premise",
						prettyName(q.varName), prettyName(name), prettyName(name), t.name, prettyName(q.varName)),
					Suggestion: predicateBinderSuggestion}
			}
		}
	}
	args := make([]astNode, 0, len(t.dims)+1)
	for _, d := range t.dims {
		args = append(args, cloneAST(d))
	}
	args = append(args, &astVar{name: q.varName, pos: q.pos})
	var premise astNode = &astApp{fun: &astVar{name: t.name, pos: t.pos}, args: args, dims: len(t.dims), pos: t.pos}
	slot, _ := premiseSlot(run)
	if slot == nil {
		last := run[len(run)-1]
		last.body = &astBinOp{op: utils.ImplyStr, left: premise, right: last.body, pos: q.pos}
		return nil
	}
	first := leftmostConjunct(slot)
	*first = &astBinOp{op: utils.AndStr, left: premise, right: *first, pos: q.pos}
	return nil
}

// PredicateBinderSpelling reads a text that states, as a leading
// premise of a run of binders, the predicate of one of the run's
// binders where the binder itself could carry it: spelled is the text
// with every such premise in its binder, as ChapterSpelling writes
// them, and binders how many there are. A text with none, or one that
// does not parse, gives "" and 0. The reading needs no scope: a
// premise is one written short, `vec⟨n⟩(u)`, of a constant the table
// says declares its subject.
func PredicateBinderSpelling(text string, table SyntaxTable) (spelled string, binders int) {
	work, err := parseStmtAST(text)
	if err != nil {
		return "", 0
	}
	roots := []*astNode{&work.body}
	for i := range work.decls {
		if work.decls[i].hyp != nil {
			roots = append(roots, &work.decls[i].hyp)
		}
	}
	_, written, diag := writeOutPredicateBinders(table, roots)
	if diag != nil {
		return "", 0
	}
	folded := foldPredicateBinders(table, roots)
	if folded <= written {
		return "", 0
	}
	var pr stmtPrinter
	out, err := pr.prop(work)
	if err != nil {
		return "", 0
	}
	return out, folded - written
}

// foldPredicateBinders writes back, in every run of binders under
// roots, the leading premises that are the run's own binders'
// predicates, in the binders' order; folded counts the binders it
// wrote.
func foldPredicateBinders(table SyntaxTable, roots []*astNode) (folded int) {
	var heads []*astQuantNode
	inner := map[*astQuantNode]bool{}
	lambdaOf := map[*astQuantNode]*astAbsNode{}
	for _, r := range roots {
		walkAST(*r, func(n astNode) {
			switch n := n.(type) {
			case *astQuantNode:
				if !inner[n] {
					heads = append(heads, n)
					for _, b := range quantifierRun(n)[1:] {
						inner[b] = true
					}
				}
			case *astAbsNode:
				if q, ok := n.body.(*astQuantNode); ok {
					lambdaOf[q] = n
				}
			}
		})
	}
	for _, head := range heads {
		folded += foldPredicateRun(table, quantifierRun(head), lambdaOf[head])
	}
	return folded
}

// joinsRun reports whether body, standing directly under run, would be
// read as part of it: a binder of the run's quantifier, which extends
// the run, or under ∀ an implication, whose antecedent is where the
// run's premises go.
func joinsRun(run []*astQuantNode, body astNode) bool {
	switch b := body.(type) {
	case *astQuantNode:
		return b.quantifier == run[0].quantifier && b.quantifier != utils.UniqueStr
	case *astBinOp:
		return run[0].quantifier == utils.ForAllStr && b.op == utils.ImplyStr
	}
	return false
}

// identitySetBuilder reports whether run is the one binder of an
// identity set-builder `{x:T | φ}` that lam lowers: the λ directly over
// the binder, both at one type, the output the binder's variable.
func identitySetBuilder(run []*astQuantNode, lam *astAbsNode) bool {
	if lam == nil || len(run) != 1 || lam.varType == nil || run[0].varType == nil || !astTypeEqual(lam.varType, run[0].varType) {
		return false
	}
	spec, ok := run[0].body.(*astApp)
	if !ok || comprehensionCondition(spec) == nil {
		return false
	}
	out, isVar := spec.args[2].(*astVar)
	return isVar && out.name == run[0].varName && len(out.typeAnnot) == 0
}

// foldPredicateRun folds one run. lam is the λ directly over the run,
// nil where none is: an identity set-builder writes its variable's type
// there too.
func foldPredicateRun(table SyntaxTable, run []*astQuantNode, lam *astAbsNode) int {
	if run[0].quantifier == utils.HilbertStr {
		return 0
	}
	slot, implies := premiseSlot(run)
	if slot == nil {
		return 0
	}
	leaves := conjuncts(*slot)
	type fold struct {
		binder *astQuantNode
		typ    *astTypeNamed
	}
	var folds []fold
	next := 0
	for _, leaf := range leaves {
		typ, at := predicatePremise(table, leaf, run, next)
		if typ == nil {
			break
		}
		folds = append(folds, fold{run[at], typ})
		next = at + 1
	}
	// What the fold leaves directly under the run must read back as it
	// stands: one premise stays where the rest would join the run or
	// take its premises, and one conjunct stays under ∃.
	last := run[len(run)-1]
	if implies {
		if len(folds) == len(leaves) && joinsRun(run, last.body.(*astBinOp).right) {
			folds = folds[:len(folds)-1]
		}
	} else {
		if len(folds) == len(leaves) {
			folds = folds[:len(folds)-1]
		}
		if len(folds) > 0 && len(folds) == len(leaves)-1 && slot == &last.body && joinsRun(run, leaves[len(leaves)-1]) {
			folds = folds[:len(folds)-1]
		}
	}
	if len(folds) == 0 {
		return 0
	}
	identity := identitySetBuilder(run, lam)
	for _, f := range folds {
		f.binder.varType = f.typ
		if identity {
			lam.varType = f.typ
		}
	}
	rest, _ := dropLeadingConjuncts(*slot, len(folds))
	if rest == nil {
		last.body = last.body.(*astBinOp).right
	} else {
		*slot = rest
	}
	return len(folds)
}

// predicatePremise reads leaf as the predicate of one of run's binders
// from index from on, written short — its dimensions in the ⟨…⟩, its
// implicit prefix elided, the binder's variable its one argument — and
// returns the predicate type that binder would carry and the binder's
// index; typ is nil for any other leaf.
func predicatePremise(table SyntaxTable, leaf astNode, run []*astQuantNode, from int) (typ *astTypeNamed, at int) {
	app, ok := leaf.(*astApp)
	if !ok {
		return nil, 0
	}
	head, isVar := app.fun.(*astVar)
	if !isVar || len(head.typeAnnot) > 0 {
		return nil, 0
	}
	syn := table.ConstSyntax(head.name)
	// The dimensions and one argument more: an application that spells
	// its implicit prefix has those arguments besides.
	if syn == nil || syn.Subject == nil || app.dims != syn.Dims || len(app.args) != syn.Dims+1 {
		return nil, 0
	}
	subject, isVar := app.args[syn.Dims].(*astVar)
	if !isVar || len(subject.typeAnnot) > 0 {
		return nil, 0
	}
	at = -1
	for i := from; i < len(run); i++ {
		if run[i].varName == subject.name {
			at = i
		}
	}
	if at < 0 {
		return nil, 0
	}
	// A binder's type is read where the binder stands: a dimension the
	// run binds from the subject on is out of its reach, and so is the
	// predicate under a binder of its own name.
	dimNames := map[string]bool{}
	for _, d := range app.args[:syn.Dims] {
		collectASTNames(d, dimNames)
	}
	for i, b := range run {
		for _, name := range b.boundNames() {
			if name == head.name || (i >= at && dimNames[name]) {
				return nil, 0
			}
		}
	}
	// The binder is typed at a type, not already at a predicate or a
	// structure.
	if run[at].varType == nil {
		return nil, 0
	}
	if t, isNamed := run[at].varType.(*astTypeNamed); isNamed {
		if s := table.ConstSyntax(t.name); len(t.dims) > 0 || (s != nil && (s.Subject != nil || (s.Bundle != nil && s.Bundle.Structure))) {
			return nil, 0
		}
	}
	letters, ok := syn.Subject.lettersAt(resolveType(run[at].varType))
	if !ok {
		return nil, 0
	}
	typ = &astTypeNamed{name: head.name, pos: app.pos, end: app.pos}
	for _, d := range app.args[:syn.Dims] {
		typ.dims = append(typ.dims, cloneAST(d))
	}
	for _, l := range letters {
		typ.args = append(typ.args, astTypeOf(l))
	}
	return typ, at
}
