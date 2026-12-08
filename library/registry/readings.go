// readings.go — the laws readable through a projection.
//
// A PROJECTION is a law of one structure whose body states another
// structure at terms over the first's components: `comm_ring_on(R) ⇒
// abelian_group_on(additive_group(R))` (comm_ring.AddGroupOn),
// `ring_homomorphism(R, S, f) ⇒ group_homomorphism(additive_group(R),
// additive_group(S), f)` (ring_homomorphism.AdditiveHomomorphism),
// `comm_ring_on(R) ⇒ is_topology(zariski_topology(R))`
// (prime_spectrum's Zariski topology). Read at a fact of the first structure, a
// projection is an instance of the second, and every law of the second
// is then a value at it — `group_homomorphism.MapOne.Read(
// ring_homomorphism.AdditiveHomomorphism.Read(hom))` states that a ring
// homomorphism keeps zero — which the constitution's §Readings says is
// cited where it is used and never written as a member. What a
// projection makes readable is therefore stated by no entry; this file
// derives it, so that `retrieve`, `query` and the index find it.
//
// The derivation is the kernel's, the one a cite of the reading runs,
// taken at the laws' statements (proof.ReadLawStated). A structure
// fact is taken — assumed, where a goal holds it, or as the statement
// of the instance entry that states it — and read at each projection
// of its structure; each fact so derived is read at the projections of
// the structure it states, while the chain visits no structure twice
// (ProjectedFrom, ProjectedFromInstances). Every law of the structure
// a projected fact states is then a value at it (Projected.Read): the
// body is the one a cite hands over, in the instance normal form with
// the record equations installed (prover/tactic, InstanceNormal), each
// read as its statement, so nothing here builds a proof, and a law
// read at a packed record value states its parts.
//
// Nothing is derived ahead of a question. The laws readable through
// the corpus's projections are many times the members — a structure
// above another reads all the other reads, at every chain that reaches
// it — so no list of them is kept. A scan by goal (`retrieve`'s
// readings group) projects the facts that goal has and derives, at each
// projected fact, only the laws whose conclusion could meet the goal;
// a reader of one projection — the index, its pages and `xugo query` —
// asks for its first level (ReadableDirectlyThrough). What is kept is
// the shape of the structure laws among the entries — the laws of each
// structure, and the projections among them — once per state of those
// laws, of the structure predicates and of the record equations
// installed, and with it what the instance entries project to, which
// is the same for every goal.

package registry

import (
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/prover/tactic"
)

// Projection is a law of one structure whose body states another: read
// at a fact of From, it is an instance of To.
type Projection struct {
	Law *ProofEntry
	// From and To are the two structures' predicates.
	From, To string
}

// Readable is a law of one structure read through a chain of
// projections from a fact of another: the law, the projections it is
// read through — the root structure's first, the law's own structure's
// last — and the statement the reading derives. In Go the value is
// `Law.Read(Through[n-1].Read(… Through[0].Read(fact)))`, the fact a
// statement of the root structure.
type Readable struct {
	Law     *ProofEntry
	Through []*ProofEntry
	// Statement is the law's body at the components the chain pins,
	// derived by the kernel, keyless: under the root fact where that was
	// assumed — `∀vars. A(args) ⇒ body`, A the root structure, over the
	// fact's variables (proof.ReadingUnderItsFact) — and the body alone
	// where an entry states the root fact.
	Statement core.Prop
	// sequent retains the root hypothesis separately from the derived
	// conclusion, so spelling the body never searches for an implication.
	sequent core.Prop
}

// Head is the reading prepared to be read as a head at a goal that
// holds the fact it was read at (proof.ReadingHeadOf): the fact's
// variables are left the goal's.
func (r Readable) Head() *proof.StatedHead { return proof.ReadingHeadOf(r.sequent) }

// BodyText spells the derived conclusion in the root chapter's notation.
// The sequent supplies the structure facts that license that notation;
// removing its declaration prelude leaves every binder and condition of
// the conclusion intact, even when the closed law has a bundle binder.
func (r Readable) BodyText() string {
	text := r.Root().Family().SpellStatement(r.sequent)
	_, body, ok := strings.Cut(text, "⊢")
	if !ok {
		panic("registry: a readable law's sequent has no turnstile")
	}
	return strings.TrimSpace(body)
}

// Sequent is the reading as derived: the law's body at the fact's
// components, under the root fact where it was assumed.
func (r Readable) Sequent() core.Prop { return r.sequent }

// Depth is the chain's length.
func (r Readable) Depth() int { return len(r.Through) }

// Root is the projection the chain starts at: a law of the structure
// whose fact the whole reading is read at.
func (r Readable) Root() *ProofEntry { return r.Through[0] }

// StandsOnCard reports whether the law or a projection in the chain is
// a card, so a cite of the reading stands on one.
func (r Readable) StandsOnCard() bool {
	if r.Law.IsCard() {
		return true
	}
	for _, p := range r.Through {
		if p.IsCard() {
			return true
		}
	}
	return false
}

// readingsView is what is kept for one state of the registry: the
// structure laws it is read from — the registry is process-global and
// a test or a session registers entries after the chapters, so a view
// read before a structure law is replaced — and the generations of the
// structure predicates and of the record equations a reading's
// instance is computed with (structureGeneration,
// tactic.RecordNormalGeneration). The laws are indexed by structure
// and the projections listed once, by the first door that asks
// (prepare).
type readingsView struct {
	laws       []shapedLaw
	structures uint64
	records    uint64

	prepareOnce sync.Once
	shapes      map[*ProofEntry]lawShape
	lawsOf      map[string][]*ProofEntry
	projections []Projection
	// states holds, for each projection law, the structure it states;
	// projectionsOf lists the projections leaving each structure, in
	// registration order.
	states        map[*ProofEntry]string
	projectionsOf map[string][]Projection
	// instances are the instance entries among the first instancesRead
	// of the registry's entries, in registration order; fromEntry keeps
	// what each one's fact projects to, and fromInstances what they all
	// do, each fact once: derived when a scan first asks
	// (ProjectedFromInstances), instancesStarted while a derivation a
	// request started is on its way (ProjectedFromInstancesIfReady).
	instancesMu      sync.Mutex
	instances        []*ProofEntry
	fromEntry        map[*ProofEntry][]Projected
	fromInstances    []Projected
	instancesRead    int
	instancesStarted bool
}

// shapedLaw is a structure law among the entries, shaped.
type shapedLaw struct {
	entry *ProofEntry
	shape lawShape
}

var readings struct {
	mu   sync.Mutex
	view *readingsView
	// read is how many of the registry's entries are read for the
	// structure laws among them, laws those laws in registration order,
	// and structures the generation of the structure predicates they
	// were read at: a structure added later may make a law read before
	// it one, so the entries are read again from the first.
	read       int
	laws       []shapedLaw
	structures uint64
}

// view is the view of the registry as it stands: the current one, or a
// new one, nothing of it read yet, which replaces the current one.
// The structure laws only grow — an entry is never removed, and a
// predicate never stops being a structure — so a view whose laws are as
// many as the registry's has the registry's.
func view() *readingsView {
	readings.mu.Lock()
	defer readings.mu.Unlock()
	entries := all
	structures := structureGeneration.Load()
	records := tactic.RecordNormalGeneration()
	if structures != readings.structures {
		readings.read, readings.laws, readings.structures = 0, nil, structures
	}
	for _, e := range entries[readings.read:] {
		if shape, ok := shapeLaw(e); ok {
			readings.laws = append(readings.laws, shapedLaw{entry: e, shape: shape})
		}
	}
	readings.read = len(entries)
	if v := readings.view; v != nil && len(v.laws) == len(readings.laws) && v.structures == structures && v.records == records {
		return v
	}
	v := &readingsView{laws: readings.laws, structures: structures, records: records}
	readings.view = v
	return v
}

// ReadStructureLaws reads the structure laws among the entries and
// indexes them by structure, for the state of the registry as it
// stands: an engine does it at construction, so that the first request
// reading through a projection does not.
func ReadStructureLaws() { view().prepare() }

// Projections lists every projection law, in registration order.
func Projections() []Projection {
	v := view()
	v.prepare()
	return v.projections
}

// ProjectionOf reports the projection a law is, when it is one.
func ProjectionOf(law *ProofEntry) (Projection, bool) {
	v := view()
	v.prepare()
	for _, p := range v.projections {
		if p.Law == law {
			return p, true
		}
	}
	return Projection{}, false
}

// ReadableDirectlyThrough lists the laws of the structure a projection
// law states, read through it at its own hypothesis: each law of that
// structure in registration order, one entry per derived statement,
// its chain the projection alone and its statement `∀comps. A(comps) ⇒
// body` over the projection's components — and no chain further. Nil
// for a law that is no projection.
func ReadableDirectlyThrough(law *ProofEntry) []Readable {
	v := view()
	v.prepare()
	to, ok := v.states[law]
	if !ok {
		return nil
	}
	shape := v.shapes[law]
	first, err := proof.ReadLawStated(law.Statement().Prop, core.Assume(shape.hypothesis))
	if err != nil {
		panic(fmt.Sprintf("registry: the projection %s does not read at its own hypothesis: %v", law.Name, err))
	}
	through := []*ProofEntry{law}
	var out []Readable
	// A derived statement is fresh, so it is recognized by α-equality
	// with the ones of its size rather than by a key, which would copy
	// and hash every node of it.
	seen := map[int][]core.Prop{}
	for _, l := range v.lawsOf[to] {
		derived, err := v.readAt(l, first)
		if err != nil {
			continue
		}
		closed := hornLaw(shape.binders, shape.hypothesis, derived.Conclusion())
		size := closed.Size()
		if slices.ContainsFunc(seen[size], closed.AlphaEquals) {
			continue
		}
		seen[size] = append(seen[size], closed)
		out = append(out, Readable{Law: l, Through: through, Statement: closed, sequent: derived})
	}
	return out
}

// readAt is a structure law read at an instance of its structure, its
// loose letters kept apart from the instance's.
func (v *readingsView) readAt(law *ProofEntry, instance core.Prop) (core.Prop, error) {
	return proof.ReadLawStated(freshenLooseLetters(law.Statement().Prop, v.shapes[law].binders, instance), instance)
}

// lawShape is a structure law as a reading reads it: its structure's
// predicate, its hypothesis `S(comps)`, its binders and its body.
type lawShape struct {
	pred       string
	hypothesis core.Term
	body       core.Term
	binders    []core.VarTerm
}

// shapeLaw shapes an entry when it is a structure law: a law whose
// hypothesis is a structure predicate applied to its components.
func shapeLaw(e *ProofEntry) (lawShape, bool) {
	hyp, body, binders, ok := proof.StructureLaw(e.Statement().Prop)
	if !ok {
		return lawShape{}, false
	}
	pred := predicateOf(hyp)
	if !IsStructurePredicate(pred) {
		return lawShape{}, false
	}
	return lawShape{pred: pred, hypothesis: hyp, body: body, binders: binders}, true
}

// prepare indexes the structure laws by their structure and lists the
// projections, once.
func (v *readingsView) prepare() {
	v.prepareOnce.Do(func() {
		v.shapes = map[*ProofEntry]lawShape{}
		v.lawsOf = map[string][]*ProofEntry{}
		for _, l := range v.laws {
			v.shapes[l.entry] = l.shape
			v.lawsOf[l.shape.pred] = append(v.lawsOf[l.shape.pred], l.entry)
		}
		v.states = map[*ProofEntry]string{}
		v.projectionsOf = map[string][]Projection{}
		v.fromEntry = map[*ProofEntry][]Projected{}
		for _, l := range v.laws {
			if to, ok := v.projectsTo(l.entry); ok {
				p := Projection{Law: l.entry, From: l.shape.pred, To: to}
				v.projections = append(v.projections, p)
				v.projectionsOf[p.From] = append(v.projectionsOf[p.From], p)
				v.states[l.entry] = to
			}
		}
	})
}

// projectsTo is the structure a law's body states, when the law is a
// projection: a structure law whose body is headed by another
// structure's predicate.
func (v *readingsView) projectsTo(e *ProofEntry) (string, bool) {
	sh, ok := v.shapes[e]
	if !ok {
		return "", false
	}
	to := predicateOf(sh.body)
	if to == "" || to == sh.pred || !IsStructurePredicate(to) {
		return "", false
	}
	return to, true
}

// hop is one chain under construction: the projections so far, the
// derived instance `Γ ⊢ T(args)` the next projection is read at, the
// structure T it states, and the structures the chain has visited.
type hop struct {
	through  []*ProofEntry
	instance core.Prop
	pred     string
	visited  map[string]bool
}

// Projected is a fact of one structure read from a fact of another
// through a chain of projections: the chain, the root structure's
// projection first; the structure the fact states; the derived sequent
// `Γ ⊢ T(args)`, Γ the root fact where it was assumed and empty where
// an entry states it; and that entry. Every law of T is a value at it
// (Read).
type Projected struct {
	Through   []*ProofEntry
	Structure string
	Fact      core.Prop
	// Entry is the instance entry whose fact the chain is read at, nil
	// for a chain read at an assumed fact.
	Entry *ProofEntry
}

// Depth is the chain's length.
func (p Projected) Depth() int { return len(p.Through) }

// ProjectedFrom reads a structure fact the goal holds through every
// chain of projections: the fact assumed, read at each projection of
// its structure, and each fact so derived at the projections of the
// structure it states, while the chain visits no structure twice.
// Breadth-first, the projections of a structure in registration order,
// so a fact two chains derive is listed once, at a shortest. Nil for a
// fact of a structure no projection leaves, and for a term that states
// no structure.
func ProjectedFrom(fact core.Term) []Projected {
	v := view()
	v.prepare()
	if len(v.projectionsOf[predicateOf(fact)]) == 0 {
		return nil
	}
	return v.projectedFrom(core.Assume(fact), nil)
}

// ProjectedFromInstances is what the corpus's instance entries project
// to: the entries stating a bare structure fact — no hypothesis, no
// leading ∀, no free variable: `comm_ring_on(real_ring)` — each read
// as ProjectedFrom reads a fact the goal holds, a fact several of them
// reach listed once, at a shortest chain and the earliest entry. The
// facts are the same for every goal, so they are derived once for the
// instance entries the registry holds and kept with the view; an
// instance entry registered later is read when the list is next asked
// for.
func ProjectedFromInstances() []Projected {
	v := view()
	v.prepare()
	entries := all
	v.instancesMu.Lock()
	defer v.instancesMu.Unlock()
	v.readInstances(entries, v.newInstances(entries))
	return v.fromInstances
}

// ProjectedFromInstancesIfReady is ProjectedFromInstances without the
// wait, for a caller on a request path: ok is false while the facts are
// being derived, and where an instance entry the registry holds is not
// read yet, in which case its reading is started.
func ProjectedFromInstancesIfReady() (projected []Projected, ok bool) {
	v := view()
	v.prepare()
	entries := all
	if !v.instancesMu.TryLock() {
		return nil, false
	}
	defer v.instancesMu.Unlock()
	if unread := v.newInstances(entries); len(unread) > 0 {
		if !v.instancesStarted {
			v.instancesStarted = true
			go func() {
				ProjectedFromInstances()
				v.instancesMu.Lock()
				v.instancesStarted = false
				v.instancesMu.Unlock()
			}()
		}
		return nil, false
	}
	v.instancesRead = len(entries)
	return v.fromInstances, true
}

// newInstances lists the instance entries among the entries registered
// since the instances were last read. instancesMu is held.
func (v *readingsView) newInstances(entries []*ProofEntry) []*ProofEntry {
	var unread []*ProofEntry
	for _, e := range entries[v.instancesRead:] {
		if statesAnInstance(e) {
			unread = append(unread, e)
		}
	}
	return unread
}

// readInstances reads the instance entries not read yet and lists what
// all of them project to, each fact once. instancesMu is held.
func (v *readingsView) readInstances(entries, unread []*ProofEntry) {
	v.instancesRead = len(entries)
	if len(unread) == 0 {
		return
	}
	for _, e := range unread {
		v.instances = append(v.instances, e)
		v.fromEntry[e] = v.projectedFrom(e.Statement().Prop, e)
	}
	var projected []Projected
	for _, e := range v.instances {
		projected = append(projected, v.fromEntry[e]...)
	}
	v.fromInstances = EachFactOnce(projected)
}

// statesAnInstance reports whether an entry states a bare structure
// fact.
func statesAnInstance(e *ProofEntry) bool {
	st := e.Statement().Prop
	c := st.Conclusion()
	return st.NumHyps() == 0 && ext.MatchesFORALL(c).IsZero() && len(c.Frees(nil)) == 0 && IsStructurePredicate(predicateOf(c))
}

// EachFactOnce keeps, of the facts several roots project to, each fact
// once: at a shortest chain, and among those the first listed.
func EachFactOnce(projected []Projected) []Projected {
	sorted := slices.Clone(projected)
	slices.SortStableFunc(sorted, func(a, b Projected) int { return a.Depth() - b.Depth() })
	seen := map[string][]core.Term{}
	var out []Projected
	for _, p := range sorted {
		c := p.Fact.Conclusion()
		if slices.ContainsFunc(seen[p.Structure], c.AlphaEquals) {
			continue
		}
		seen[p.Structure] = append(seen[p.Structure], c)
		out = append(out, p)
	}
	return out
}

// projectedFrom walks the projections from a root fact, a sequent
// stating a structure; entry is the entry stating it, if one does.
func (v *readingsView) projectedFrom(fact core.Prop, entry *ProofEntry) []Projected {
	pred := predicateOf(fact.Conclusion())
	queue := []hop{{instance: fact, pred: pred, visited: map[string]bool{pred: true}}}
	seen := []core.Term{fact.Conclusion()}
	var out []Projected
	for len(queue) > 0 {
		h := queue[0]
		queue = queue[1:]
		for _, p := range v.projectionsOf[h.pred] {
			if h.visited[p.To] {
				continue
			}
			derived, err := v.readAt(p.Law, h.instance)
			if err != nil || slices.ContainsFunc(seen, derived.Conclusion().AlphaEquals) {
				continue
			}
			seen = append(seen, derived.Conclusion())
			through := append(slices.Clone(h.through), p.Law)
			out = append(out, Projected{Through: through, Structure: p.To, Fact: derived, Entry: entry})
			visited := maps.Clone(h.visited)
			visited[p.To] = true
			queue = append(queue, hop{through: through, instance: derived, pred: p.To, visited: visited})
		}
	}
	return out
}

// LawsOf lists the laws of a structure, by its predicate, in
// registration order: what is read at a fact of it.
func LawsOf(structure string) []*ProofEntry {
	v := view()
	v.prepare()
	return v.lawsOf[structure]
}

// Read is a law of the structure the fact states, read at it: the
// law's body at the fact's components, in the instance normal form —
// what a cite of `Law.Read(…)` through the chain hands over. The error
// is the reading's refusal: a law stated at a type the fact's
// components do not fit.
func (p Projected) Read(law *ProofEntry) (Readable, error) {
	v := view()
	v.prepare()
	shape, ok := v.shapes[law]
	if !ok || shape.pred != p.Structure {
		panic(fmt.Sprintf("registry: %s is no law of %s", law.Name, p.Structure))
	}
	derived, err := v.readAt(law, p.Fact)
	if err != nil {
		return Readable{}, err
	}
	stated, _ := proof.ReadingUnderItsFact(derived)
	return Readable{Law: law, Through: p.Through, Statement: stated, sequent: derived}, nil
}

// hornLaw is the statement `∀binders. hypothesis ⇒ body`: a derived
// sequent's conclusion written back under the root's hypothesis and
// components.
func hornLaw(binders []core.VarTerm, hypothesis, body core.Term) core.Prop {
	t := core.Term(ext.WrapTerm(hypothesis).Imply(body))
	for i := len(binders) - 1; i >= 0; i-- {
		t = ext.ForAll(binders[i])(t)
	}
	return prop.MakeProp(t)
}

// predicateOf is the constant at the head of a term's application
// spine, "" where the head is no constant.
func predicateOf(t core.Term) string {
	head, _ := ext.MatchesApply(t)
	if c, ok := head.AsConst(); ok {
		return string(c.Name())
	}
	return ""
}

// freshenLooseLetters renames the type letters of a law that no
// component binder's type carries — the letters its instance cannot
// fix — away from the letters the instance carries, so that reading
// the law at the instance does not conflate a letter of the law with
// one of the instance's. A law without such a collision is returned
// as it is.
func freshenLooseLetters(law core.Prop, binders []core.VarTerm, instance core.Prop) core.Prop {
	fixed := map[core.TypeName]bool{}
	for _, b := range binders {
		for _, v := range b.Type().TypeVars() {
			fixed[v.Name()] = true
		}
	}
	taken := map[core.TypeName]bool{}
	note := func(v core.VarType) bool { taken[v.Name()] = true; return false }
	ext.TermAnyTypeVar(instance.Conclusion(), note)
	for _, h := range instance.Hyps() {
		ext.TermAnyTypeVar(h, note)
	}
	var loose []core.VarType
	seen := map[core.TypeName]bool{}
	ext.TermAnyTypeVar(law.Conclusion(), func(v core.VarType) bool {
		if !fixed[v.Name()] && !seen[v.Name()] {
			seen[v.Name()] = true
			loose = append(loose, v)
		}
		return false
	})
	var subst []core.TypeSubst
	for _, v := range loose {
		if !taken[v.Name()] {
			continue
		}
		subst = append(subst, core.MakeTypeSubst(v, core.MakeVarType(freshLetter(taken, seen))))
	}
	if len(subst) == 0 {
		return law
	}
	return prop.WrapProp(law).TypeInst(subst...)
}

// freshLetter picks a type letter neither map holds and marks it taken.
func freshLetter(taken, used map[core.TypeName]bool) string {
	for i := 0; ; i++ {
		var name string
		if i < 26 {
			name = string(rune('A' + i))
		} else {
			name = fmt.Sprintf("T%d", i-25)
		}
		if !taken[core.TypeName(name)] && !used[core.TypeName(name)] {
			taken[core.TypeName(name)] = true
			return name
		}
	}
}
