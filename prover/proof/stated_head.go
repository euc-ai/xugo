// stated_head.go — a stated form prepared to be read as a head.
//
// `retrieve` reads a goal against every member's statement and against
// the laws readable through a projection from a structure fact the
// goal has (registry.ProjectedFrom), by the apply rung's own plan.
// What the plan costs at one stated form is the type instances it
// enumerates and the matches it runs; what it decides before either
// depends on the stated form alone and on little of the goal — the
// rigid skeleton of the conclusion, with its types, and whether
// anything could pin the binders the conclusion does not spell — so a
// StatedHead computes it once per stated form, off the request path,
// and a scan declines most of its candidates at the cost of a lookup.
// The registry keeps one per member statement. A law read at a
// structure fact is derived for the goal at hand, and what is decided
// of it before that derivation is decided from the law's own prepared
// statement and the fact (MayReadAt).
//
// A law stated at a structure record — `∀R:ring_ops(A). comm_ring(R) ⇒
// ∀x:A. R.zero * x = R.zero`, raw `ring_mul(R, ring_zero(R), x) =
// ring_zero(R)` — spells its operations as record projections applied
// to the record binder. At a concrete instance those projections are
// computed away: the instance normal form (prover/tactic,
// InstanceNormal) makes `ring_mul(real_ring)` the `real_mul` the goal
// `&0 * x = &0` spells. A projection applied to a record a stated
// binder decides therefore has no rigid head of its own: the instance
// decides it. The skeleton defers such a node and reads it at the
// record values the goal's hypotheses and the facts offer for the
// binder at the antecedent pieces that take it whole (`comm_ring(R)`
// against `comm_ring(real_ring)`), by the head of the projection's
// part at each value; and Read, where the conclusion as stated meets
// nothing, pins those binders first, from the pieces that take them
// whole, and matches the conclusion read at them in the instance
// normal form — the instance `by` hands over when it reads the law at
// that fact.

package proof

import (
	"context"
	"maps"
	"slices"
	"sync"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/ext/unify"
	"github.com/euc-ai/xugo/prover/solver/ematch"
	"github.com/euc-ai/xugo/prover/tactic"
	"github.com/euc-ai/xugo/utils"
)

// StatedHead is a stated form prepared to be read as a head at any
// goal: the form with its free variables ∀-closed (an install closes
// them too; the binder order differs, and nothing reads the order),
// the conclusions the plan reads it at, and what its binders are pinned
// by — the conclusion for the
// ones it spells, and for the rest the antecedent pieces that spell
// them, by the constant at each piece's head.
type StatedHead struct {
	closed core.Prop
	// reading marks a law read at a structure fact (ReadingHeadOf):
	// fixed are the variables it is closed over, which a reading at a
	// goal leaves as they are, and underFact says its first antecedent is
	// that fact. With its components pinned by an entry's fact it may
	// state a fact outright, no binder and no antecedent left, and Read
	// then reads it as that fact.
	reading   bool
	fixed     []core.VarTerm
	underFact bool
	// conclusions are the plan's readings of the matrix — the
	// conclusion under the guarded ∀s, its leading antecedents stripped
	// — as matchHeadSpelling lists them: the matrix whole; each
	// conjunct, where it is a conjunction; and either side, where it is
	// an ⇔, the other side joining the antecedents, and each conjunct
	// of a side that is a conjunction.
	conclusions []core.Term
	// binders are the telescope's, as stated; spelled are the names
	// occurring in the conclusion, bound or free — the binders its match
	// can pin are among them.
	binders []core.VarTerm
	spelled []core.TermName
	pieces  []_HeadPiece
	// takenWhole holds, for each binder some antecedent piece takes
	// whole — as an argument of the constant at the piece's head, as a
	// structure fact takes its record (`comm_ring(R)`) — those
	// positions: a hypothesis or a fact at that head offers the binder's
	// value as its argument there. They are what pins a binder the
	// conclusion spells only in the record of a projection, before the
	// conclusion is matched (recordSeeds).
	takenWhole map[core.TermName][]_ArgAt
}

// _HeadPiece is one conjunct of an antecedent, as the plan pins binders
// from it: the constants at its head — as spelled and in the membership
// normal form, "" for a piece headed by a slot — and the names
// occurring in it.
type _HeadPiece struct {
	heads  []core.TermName
	spells []core.TermName
	// whole holds, per argument of the constant at the piece's head, the
	// binder the piece takes whole there, "" where the argument is no
	// bare binder; nil for a piece headed by a slot.
	whole []core.TermName
}

// _ArgAt is a position an antecedent piece takes a binder at: the
// constant at the piece's head and the argument's index under it.
type _ArgAt struct {
	head  core.TermName
	index int
}

// StatedHeadOf prepares a stated form. A sequent is prepared as it
// stands: Read declines it, and a variable free in its hypotheses is
// not closed over them.
func StatedHeadOf(stated core.Prop) *StatedHead {
	closed := prop.WrapProp(stated)
	if stated.NumHyps() == 0 && !closed.Conclusion().AllFree(noVariable) {
		closed = closed.ConclForAllList(closed.Conclusion().Frees(nil)...)
	}
	return headOf(closed)
}

// ReadingHeadOf prepares a law read at a structure fact — the derived
// sequent `Γ ⊢ body`, Γ the fact where the goal holds it and empty
// where an entry states it (ReadLawStated) — to be read at that goal.
// The reading is prepared as the law it is under its fact
// (ReadingUnderItsFact), and read with the fact's variables fixed: they
// are the goal's own, so the law is read at that fact and at no other.
func ReadingHeadOf(reading core.Prop) *StatedHead {
	stated, fixed := ReadingUnderItsFact(reading)
	h := headOf(stated)
	h.reading, h.fixed, h.underFact = true, fixed, reading.NumHyps() > 0
	return h
}

// ReadingUnderItsFact writes a law read at a structure fact back as one
// statement: the body of a reading no hypothesis stands over, and
// `∀vars. fact ⇒ body` for `fact ⊢ body`, over the variables free in
// it, which it returns — the fact's first, in order of occurrence.
func ReadingUnderItsFact(reading core.Prop) (stated core.Prop, vars []core.VarTerm) {
	if reading.NumHyps() == 0 {
		return prop.MakeProp(reading.Conclusion()), nil
	}
	if reading.NumHyps() != 1 {
		panic("ReadingUnderItsFact: a law read at one fact stands under one hypothesis (engine invariant)")
	}
	fact := reading.Hyp(0)
	vars = fact.Frees(nil)
	for _, v := range reading.Conclusion().Frees(nil) {
		if !slices.ContainsFunc(vars, func(w core.VarTerm) bool { return w.Name() == v.Name() }) {
			vars = append(vars, v)
		}
	}
	t := core.Term(ext.WrapTerm(fact).Imply(reading.Conclusion()))
	for i := len(vars) - 1; i >= 0; i-- {
		t = ext.ForAll(vars[i])(t)
	}
	return prop.MakeProp(t), vars
}

// headOf prepares a form as it stands.
func headOf(closed core.Prop) *StatedHead {
	binders, antes, matrix := telescopeStated(closed.Conclusion())
	h := &StatedHead{closed: closed, binders: binders, takenWhole: map[core.TermName][]_ArgAt{}}
	read := []core.Term{matrix}
	if parts := conjuncts(matrix); len(parts) > 1 {
		read = append(read, parts...)
	}
	if l, r, ok := ext.MatchesIFF(matrix); ok {
		read = append(read, r, l)
		for _, side := range []core.Term{r, l} {
			if parts := conjuncts(side); len(parts) > 1 {
				read = append(read, parts...)
			}
		}
	}
	for _, c := range read {
		h.conclusions = append(h.conclusions, c)
	}
	h.spelled = ext.CollectVarNames(matrix, nil)
	for _, a := range antes {
		for _, piece := range conjuncts(a) {
			p := _HeadPiece{heads: []core.TermName{pieceHead(piece)}, spells: ext.CollectVarNames(piece, nil)}
			// The rung's reading moves a piece's head where the piece is
			// itself a membership, `x ∈ {p | φ}` read as φ, or a projection
			// of a packed value, read as the part.
			if read := plainReader.reading(piece); !read.Equals(piece) {
				if head := pieceHead(read); head != p.heads[0] {
					p.heads = append(p.heads, head)
				}
			}
			if p.heads[0] == "" {
				h.pieces = append(h.pieces, p)
				continue
			}
			whole := map[core.TermName]bool{}
			_, args := ext.MatchesApply(piece)
			p.whole = make([]core.TermName, len(args))
			for i, arg := range args {
				if v, ok := arg.AsVar(); ok && h.isBinder(v.Name()) && !whole[v.Name()] {
					whole[v.Name()] = true
					p.whole[i] = v.Name()
					h.takenWhole[v.Name()] = append(h.takenWhole[v.Name()], _ArgAt{head: p.heads[0], index: i})
				}
			}
			h.pieces = append(h.pieces, p)
		}
	}
	return h
}

// setMemberName is the membership constant, by the name the set_basic
// chapter mints it under.
const setMemberName core.TermName = "set_member"

// pieceHead is the constant at the head of a piece's spine, "" for a
// slot.
func pieceHead(piece core.Term) core.TermName {
	head, _ := unify.SpineHeadConst(piece)
	return head
}

// noVariable is the predicate no variable satisfies: a term all of
// whose free variables satisfy it has none.
func noVariable(core.VarTerm) bool { return false }

// Stated is the prepared form, closed.
func (h *StatedHead) Stated() core.Prop { return h.closed }

// isBinder reports whether name is one of the stated form's binders.
func (h *StatedHead) isBinder(name core.TermName) bool {
	return slices.ContainsFunc(h.binders, func(b core.VarTerm) bool { return b.Name() == name })
}

// decidedByInstance reports whether a node at a rigid head with these
// arguments is a projection applied to a record a stated binder decides:
// a projection the instance normal form computes
// (tactic.IsRecordProjection) whose record, its first argument, spells
// one of the form's binders. Its value is the instance's — the part of
// the record value the binder is pinned to — so its head is no rigid
// head of the stated form.
func (h *StatedHead) decidedByInstance(head RigidHead, args []core.Term) bool {
	if head.Wild() || head.Abs || len(args) == 0 || !tactic.IsRecordProjection(head.Const) {
		return false
	}
	return !args[0].AllFree(func(v core.VarTerm) bool { return !h.isBinder(v.Name()) })
}

// HeadGoal is a goal prepared to be read against stated heads, once
// per request: the goal and the facts it is read with; the targets a
// head's conclusion is matched against — the goal's conclusion and,
// where that is an equation whose sides differ, the equation the
// other way round, which the plan matches too (matchHeadSpelling's
// flip); and what the goal offers the plan to pin a binder the
// conclusion does not spell — the constants at the head of its
// hypotheses, as spelled and in the membership normal form, and of
// the facts, against which an antecedent piece at that head is
// matched, and whether it has a hypothesis at all, which a piece
// headed by a slot is matched against (the first-order approximation
// of a flexible head). What the skeleton reads a projection node at —
// the record values offered at a position, each projection's part at
// a value — is computed on first ask and kept for the request.
type HeadGoal struct {
	goal    Prop
	facts   *FactSource
	targets []core.Term
	heads   utils.Set[core.TermName]
	hyps    bool
	// byHead holds the hypotheses at each constant head, as spelled and
	// in the membership normal form.
	byHead map[core.TermName][]core.Term
	mu     sync.Mutex
	// offered holds the record values at a position (offeredAt); parts
	// the normal form of a projection at a record value (partAt).
	offered map[_ArgAt][]core.Term
	parts   map[_PartAt]core.Term
}

// _PartAt is a projection at a record value: the projection's name and
// the value, by identity — a term the goal's hypotheses or the facts
// hold.
type _PartAt struct {
	projection core.TermName
	record     core.Term
}

// HeadGoalOf prepares a goal, with the facts it is read with, or nil.
func HeadGoalOf(goal Prop, facts *FactSource) *HeadGoal {
	g := &HeadGoal{goal: goal, facts: facts, heads: utils.EmptySet[core.TermName](), hyps: goal.NumHyps() > 0,
		byHead: map[core.TermName][]core.Term{}, offered: map[_ArgAt][]core.Term{}, parts: map[_PartAt]core.Term{}}
	target := goal.Conclusion()
	g.targets = []core.Term{target}
	if a, b, ok := ext.MatchesEQ(target); ok && !a.AlphaEquals(b) {
		g.targets = append(g.targets, ext.WrapTerm(b).Eq(ext.WrapTerm(a)).Core())
	}
	add := func(t core.Term) {
		if head, ok := unify.SpineHeadConst(t); ok {
			g.heads.Add(head)
			g.byHead[head] = append(g.byHead[head], t)
		}
	}
	for i := range goal.NumHyps() {
		h := goal.Hyp(i)
		add(h)
		if read := plainReader.reading(h); !read.Equals(h) {
			add(read)
		}
	}
	if facts != nil {
		for head := range facts.ByHead {
			g.heads.Add(head)
		}
	}
	return g
}

// offeredAt lists the record values the goal's hypotheses and the facts
// hold at a position: the argument there of each one at the position's
// head, each once.
func (g *HeadGoal) offeredAt(at _ArgAt) []core.Term {
	g.mu.Lock()
	defer g.mu.Unlock()
	if values, ok := g.offered[at]; ok {
		return values
	}
	var values []core.Term
	collect := func(t core.Term) {
		if _, args := ext.MatchesApply(t); at.index < len(args) && !slices.ContainsFunc(values, args[at.index].AlphaEquals) {
			values = append(values, args[at.index])
		}
	}
	for _, h := range g.byHead[at.head] {
		collect(h)
	}
	if g.facts != nil {
		for _, f := range g.facts.ByHead[at.head] {
			collect(f)
		}
	}
	g.offered[at] = values
	return values
}

// partAt is a projection applied to a record value, in the instance
// normal form (tactic.InstanceNormalTerm) — the record's part the
// projection names, where the value is one the normal form computes at.
// The projection is the stated form's, at the stated letters; its type
// instance is the record's.
func (g *HeadGoal) partAt(projection core.ConstTerm, record core.Term) core.Term {
	key := _PartAt{projection: projection.Name(), record: record}
	g.mu.Lock()
	part, ok := g.parts[key]
	g.mu.Unlock()
	if ok {
		return part
	}
	var env []core.TypeSubst
	if !core.MatchTypeInto(ext.MatchesFun(projection.Type())[0], record.Type(), anyLetter, &env) {
		panic("StatedHead: a projection's record type does not meet the record value its binder's type met (engine invariant)")
	}
	part = tactic.InstanceNormalTerm(core.Apply(projection.TypeSubstitute(env...), record))
	g.mu.Lock()
	g.parts[key] = part
	g.mu.Unlock()
	return part
}

// MayRead is a necessary condition of Read, decided before the stated
// form's type instances are enumerated and before any match runs — the
// enumeration is most of what reading a polymorphic form costs. A
// sequent is out of Read's scope (the stated-form path telescopes a
// conclusion; a sequent member is not read here — a deliberate cut).
// The rigid skeleton of one of the plan's readings of the conclusion
// must sit against one of the goal's targets, with the types
// (_Skeleton.mayMatch), its projection nodes an instance decides read
// at the record values offered (instancesMayMatch); and every binder
// the conclusion does not spell must be spelled by some antecedent
// piece the goal can match — a piece at a head its hypotheses or the
// facts carry, or headed by a slot where it has a hypothesis — since a
// binder nothing pins is the miss the plan reports.
func (h *StatedHead) MayRead(g *HeadGoal) bool {
	may, _ := h.mayRead(g)
	return may
}

// mayRead is MayRead, with whether some reading sits against a target
// only at an instance — through a projection node the skeleton
// deferred — which is where Read pins the record binders first.
func (h *StatedHead) mayRead(g *HeadGoal) (may, atAnInstance bool) {
	if h.closed.NumHyps() > 0 || !h.pinnable(g) {
		return false, false
	}
	return h.mayConclude(g, nil, _Offered{values: func(name core.TermName) []core.Term { return h.offeredFor(g, name) }})
}

// _Offered is what a pre-read reads the stated form's binders at: the
// record values offered each binder a piece takes whole, and, where the
// form is read at one fact of its structure (MayReadAt), the components
// that fact pins.
type _Offered struct {
	values     func(core.TermName) []core.Term
	components map[core.TermName]core.Term
}

// mayConclude is the conclusion's half of mayRead: whether the rigid
// skeleton of one of the plan's readings of the conclusion sits against
// one of the goal's targets, its projection nodes read at the record
// values offered each binder, with the type letters already fixed.
func (h *StatedHead) mayConclude(g *HeadGoal, letters []core.TypeSubst, offered _Offered) (may, atAnInstance bool) {
	for _, c := range h.conclusions {
		for _, target := range g.targets {
			sk := &_Skeleton{head: h, letters: slices.Clone(letters), components: offered.components}
			if !sk.slotAppliedMayMatch(c, target) || !sk.mayMatch(c, target) || !h.instancesMayMatch(g, offered, sk.deferred, sk.letters, nil) {
				continue
			}
			if len(sk.deferred) > 0 {
				return true, true
			}
			may = true
		}
	}
	return may, false
}

// MayConclude is the conclusion's half of MayRead alone, at the record
// values the goal's hypotheses and its facts offer: it leaves out what
// pins the binders the conclusion does not spell. A scan that reads a
// structure law at facts of its own deriving (the registry's
// ProjectedFrom) hands them to the goal as its facts and asks this of
// the law's statement first, of all those facts at once, and MayReadAt
// of each fact after.
func (h *StatedHead) MayConclude(g *HeadGoal) bool {
	if h.closed.NumHyps() > 0 {
		return false
	}
	may, _ := h.mayConclude(g, nil, _Offered{values: func(name core.TermName) []core.Term { return h.offeredFor(g, name) }})
	return may
}

// MayReadAt is a necessary condition of reading a structure law at one
// fact of its structure — of ReadingHeadOf(the law read at fact).Read
// — decided from the law's statement as prepared, before the reading
// is derived. The fact pins the law's components: the binders the
// antecedent piece it discharges takes whole are read at the fact's
// arguments there, which fixes their type letters. Then the
// conclusion must sit against one of the goal's targets at those types
// (mayConclude), its projection nodes read at the fact's components;
// and every other binder the conclusion does not spell must be spelled
// by an antecedent piece the goal could match once the reading
// respells it — a piece at a head the goal's hypotheses or facts
// carry, or, where the goal has a hypothesis, one headed by a slot, by
// a record's projection or by membership, whose head the reading at
// the fact decides.
func (h *StatedHead) MayReadAt(g *HeadGoal, fact core.Term) bool {
	if h.closed.NumHyps() > 0 {
		return false
	}
	at := pieceHead(fact)
	_, args := ext.MatchesApply(fact)
	// The piece the fact discharges is the one a reading reads first
	// (prop.LawTelescopeAt): the first at the fact's predicate, with as
	// many arguments, every binder it spells an argument of its own.
	structure := slices.IndexFunc(h.pieces, func(p _HeadPiece) bool {
		return at != "" && p.heads[0] == at && len(p.whole) == len(args) &&
			!slices.ContainsFunc(p.spells, func(name core.TermName) bool { return h.isBinder(name) && !slices.Contains(p.whole, name) })
	})
	if structure < 0 {
		return false
	}
	components := map[core.TermName]core.Term{}
	var letters []core.TypeSubst
	for i, name := range h.pieces[structure].whole {
		if name == "" || i >= len(args) {
			continue
		}
		b := h.binders[slices.IndexFunc(h.binders, func(b core.VarTerm) bool { return b.Name() == name })]
		if !core.MatchTypeInto(b.Type(), args[i].Type(), anyLetter, &letters) {
			return false
		}
		components[name] = args[i]
	}
	for _, b := range h.binders {
		if _, component := components[b.Name()]; component || containsName(h.spelled, b.Name()) {
			continue
		}
		if !slices.ContainsFunc(h.pieces, func(p _HeadPiece) bool {
			return containsName(p.spells, b.Name()) && slices.ContainsFunc(p.heads, func(head core.TermName) bool {
				if head == "" || head == setMemberName || tactic.IsRecordProjection(head) {
					return g.hyps
				}
				return g.heads.Has(head)
			})
		}) {
			return false
		}
	}
	may, _ := h.mayConclude(g, letters, _Offered{components: components, values: func(name core.TermName) []core.Term {
		if c, component := components[name]; component {
			return []core.Term{c}
		}
		return h.offeredFor(g, name)
	}})
	return may
}

func (h *StatedHead) pinnable(g *HeadGoal) bool {
	for _, b := range h.binders {
		if !containsName(h.spelled, b.Name()) && !h.pinnedByAPiece(g, b.Name()) {
			return false
		}
	}
	return true
}

// pinnedByAPiece reports whether some antecedent piece spelling the
// binder is one the goal can match: at a head its hypotheses or the
// facts carry, or headed by a slot where it has a hypothesis.
func (h *StatedHead) pinnedByAPiece(g *HeadGoal, name core.TermName) bool {
	for _, p := range h.pieces {
		if !containsName(p.spells, name) {
			continue
		}
		for _, head := range p.heads {
			if head == "" && g.hyps || head != "" && g.heads.Has(head) {
				return true
			}
		}
	}
	return false
}

func containsName(names []core.TermName, name core.TermName) bool {
	for _, n := range names {
		if n == name {
			return true
		}
	}
	return false
}

// instancesMayMatch decides the projection nodes the skeleton deferred
// (_Deferred) at the instances the goal offers. Read pins a node's
// record binders before the conclusion is matched, each from an
// antecedent piece that takes it whole (recordSeeds), so every binder
// the record spells must be offered a value at such a position
// (offeredFor). Where the record is that binder alone, the node is
// read at each of its values — one value per binder across the nodes
// (at): it sits against the goal's subterm where the projection's part
// at the value does, a part at the subterm's head with the node's
// further arguments the subterm's last ones, which the skeleton reads
// on, the subterm's first ones the part's own. A part headed by a
// variable or an abstraction decides nothing; nor does a node whose
// record is compound, which the skeleton cannot read without building
// the instance.
func (h *StatedHead) instancesMayMatch(g *HeadGoal, offered _Offered, pending []_Deferred, letters []core.TypeSubst, at map[core.TermName]core.Term) bool {
	if len(pending) == 0 {
		return true
	}
	d, rest := pending[0], pending[1:]
	binder, bare := d.record.AsVar()
	if !bare {
		for _, v := range d.record.Frees(nil) {
			if h.isBinder(v.Name()) && len(offered.values(v.Name())) == 0 {
				return false
			}
		}
		return h.instancesMayMatch(g, offered, rest, letters, at)
	}
	values, assigned := []core.Term{at[binder.Name()]}, at[binder.Name()] != nil
	if !assigned {
		values = offered.values(binder.Name())
	}
	for _, v := range values {
		sub := slices.Clone(letters)
		if !core.MatchTypeInto(binder.Type(), v.Type(), anyLetter, &sub) {
			continue
		}
		next := at
		if !assigned {
			next = maps.Clone(at)
			if next == nil {
				next = map[core.TermName]core.Term{}
			}
			next[binder.Name()] = v
		}
		part := g.partAt(d.projection, v)
		head, own := rigidHead(part)
		if head.Wild() || head.Abs {
			if h.instancesMayMatch(g, offered, rest, sub, next) {
				return true
			}
			continue
		}
		targetHead, targetArgs := rigidHead(d.target)
		if targetHead.Abs || targetHead.Const != head.Const || targetHead.Args != len(own)+len(d.further) {
			continue
		}
		sk := &_Skeleton{head: h, letters: sub, components: offered.components}
		matched := true
		for i, a := range d.further {
			if !sk.mayMatch(a, targetArgs[len(own)+i]) {
				matched = false
				break
			}
		}
		if matched && h.instancesMayMatch(g, offered, append(sk.deferred, rest...), sk.letters, next) {
			return true
		}
	}
	return false
}

// offeredFor lists the values the goal offers a binder at the
// positions antecedent pieces take it whole (takenWhole).
func (h *StatedHead) offeredFor(g *HeadGoal, name core.TermName) []core.Term {
	var values []core.Term
	for _, position := range h.takenWhole[name] {
		for _, v := range g.offeredAt(position) {
			if !slices.Contains(values, v) {
				values = append(values, v)
			}
		}
	}
	return values
}

// Read runs the apply rung's plan over the stated form at a goal, as
// `by` reads a named premise's stated form: a form MayRead declines —
// a sequent among them — is declined before anything else, and the
// head is tried at
// every type instance the goal offers, the identity instance last, and
// then at the instances the facts' structure instances offer for its
// antecedents (FactSource.instances) — the carrier of a law whose
// conclusion spells no constant the goal shares. Where no instance's
// conclusion as stated matches and some reading sits against the goal
// only through a projection node the instance decides (mayRead), the
// form is tried again at each instance with the binders its
// conclusion spells in a projection's record (recordBinders) pinned
// first, from the antecedent pieces that take them whole against the
// goal's hypotheses and the facts (recordSeeds), its conclusion then
// read at them in the instance normal form — the law at a structure
// record whose operations the goal spells by the values the record's
// instance computes them to.
// ok is false when no instance's conclusion matches the goal with
// every binder pinned. A bare fact — no binders, no antecedents — is
// not a head either; that is the exact match's business. Nor is a head
// whose conclusion is one of its own binders (`∀a. a ⇒ a`): it matches
// every goal and pins nothing from it, and the rung only ever fires it
// where assumption already closed.
func (h *StatedHead) Read(g *HeadGoal) (*HeadReading, bool) {
	if h.reading {
		return h.readAtItsFact(g)
	}
	may, atAnInstance := h.mayRead(g)
	if !may {
		return nil, false
	}
	goal, facts := g.goal, g.facts
	candidates := headCandidates(h.closed, goal)
	if facts != nil {
		offered := map[core.PropKey]bool{}
		for _, cand := range candidates {
			offered[cand.AlphaKey()] = true
		}
		for _, inst := range facts.instances(h.closed) {
			if !offered[inst.AlphaKey()] {
				candidates = append(candidates, inst)
			}
		}
	}
	for _, cand := range candidates {
		if reading, ok := readPlan(goal, cand.Conclusion(), nil, facts); ok {
			return reading, true
		}
	}
	if !atAnInstance {
		return nil, false
	}
	records := h.recordBinders()
	for _, cand := range candidates {
		for _, seeds := range recordSeeds(cand.Conclusion(), records, g) {
			if reading, ok := readPlan(goal, cand.Conclusion(), seeds, facts); ok {
				return reading, true
			}
		}
	}
	return nil, false
}

// readAtItsFact is Read for a law read at a structure fact: the plan
// run with the fact's variables seeded at themselves, at the reading's
// own type instance first (readingCandidates), and read off without
// them — the witnesses are the law's remaining binders, the premises
// its remaining antecedents; the fact is the caller's to report.
func (h *StatedHead) readAtItsFact(g *HeadGoal) (*HeadReading, bool) {
	if len(h.binders) == 0 && len(h.pieces) == 0 {
		return h.readAsAFact(g)
	}
	if may, _ := h.mayRead(g); !may {
		return nil, false
	}
	seeds := make([]NamedWitness, len(h.fixed))
	for i, v := range h.fixed {
		seeds[i] = NamedWitness{Binder: string(v.Name()), Witness: v}
	}
	for _, cand := range readingCandidates(h.closed, g.goal) {
		reading, ok := readPlan(g.goal, cand.Conclusion(), seeds, g.facts)
		if !ok {
			continue
		}
		reading.Witnesses = reading.Witnesses[len(h.fixed):]
		if h.underFact {
			reading.Premises = reading.Premises[1:]
		}
		return reading, true
	}
	return nil, false
}

// readAsAFact reads a reading that states a fact outright — a law
// whose every binder its structure fact pinned, `subgroup(G, {G.one})`
// at a group: it applies where one of the plan's readings of it is one
// of the goal's targets, as spelled or in the rung's reading, with
// nothing left to pin and no premise but the structure fact. A member
// stating a bare fact is the exact match's, by key; a reading has no
// key to be found by.
func (h *StatedHead) readAsAFact(g *HeadGoal) (*HeadReading, bool) {
	for _, c := range h.conclusions {
		for _, target := range g.targets {
			if c.AlphaEquals(target) || plainReader.reading(c).AlphaEquals(plainReader.reading(target)) {
				return &HeadReading{}, true
			}
		}
	}
	return nil, false
}

// readPlan is the plan at one instance of the head, seeded with the
// binders named, read off as the witnesses and the antecedents at them.
func readPlan(goal Prop, head core.Term, seeds []NamedWitness, facts *FactSource) (*HeadReading, bool) {
	plan, _ := planHead(readerOf(nil), goal, head, "", seeds, facts)
	if plan == nil {
		return nil, false
	}
	if v, isVar := plan.concl.AsVar(); isVar && plan.slots.Has(v.Name()) {
		return nil, false
	}
	// Telescope renamed the binders away from the goal's names
	// position by position: the stated name at index j is the slot
	// binders[j].
	statedBinders, _ := ematch.StripGuardedForalls(head)
	reading := &HeadReading{}
	subs := make([]core.TermSubst, len(plan.binders))
	for j, b := range plan.binders {
		reading.Witnesses = append(reading.Witnesses, NamedWitness{Binder: string(statedBinders[j].Name()), Witness: plan.witnesses[j]})
		subs[j] = core.MakeTermSubst(b, plan.witnesses[j])
	}
	ctx := context.Background()
	for _, a := range plan.antes {
		inst := tactic.InstanceNormalTerm(ext.BetaCollapse(ctx, a.Substitute(subs...)))
		reading.Premises = append(reading.Premises, HeadPremise{Term: inst, Resident: structurallyResident(goal, inst, newRungOpts(context.Background(), 0))})
	}
	return reading, true
}

// recordBinders lists the binders the conclusion's readings spell in
// the record of a projection the instance normal form computes, in
// order of occurrence.
func (h *StatedHead) recordBinders() []core.TermName {
	var out []core.TermName
	var walk func(t core.Term)
	walk = func(t core.Term) {
		if abs, ok := t.AsAbsTerm(); ok {
			walk(abs.Body())
			return
		}
		head, args := ext.MatchesApply(t)
		if c, ok := head.AsConst(); ok && len(args) > 0 && tactic.IsRecordProjection(c.Name()) {
			for _, v := range args[0].Frees(nil) {
				if h.isBinder(v.Name()) && !slices.Contains(out, v.Name()) {
					out = append(out, v.Name())
				}
			}
		} else if _, ok := head.AsAbsTerm(); ok {
			walk(head)
		}
		for _, a := range args {
			walk(a)
		}
	}
	for _, c := range h.conclusions {
		walk(c)
	}
	return out
}

// recordSeeds pins the record binders of one instance of a head from
// the antecedent pieces that take them whole — a structure fact's
// record, `comm_ring(R)` — before any match: each such piece taking
// one still unpinned, in stated order, matched as spelled against the
// goal's hypotheses at its head (as spelled and in the membership
// normal form) and against the facts there, every consistent extension
// taken — a piece nothing meets passed over — pinningBound pinnings in
// all. A pinning is the values of the record binders the pieces take
// whole, by stated name; the plan reads every other binder as it reads
// an unseeded head.
func recordSeeds(head core.Term, records []core.TermName, g *HeadGoal) [][]NamedWitness {
	binders, antes, _ := telescopeStated(head)
	slots := utils.EmptySet[core.TermName]()
	for _, b := range binders {
		slots.Add(b.Name())
	}
	pinnings := []unify.MatchBindings{{}}
	for _, a := range antes {
		for _, piece := range conjuncts(a) {
			at, whole := pieceHead(piece), takenWholeBy(piece, records)
			if at == "" || len(whole) == 0 {
				continue
			}
			sources := g.byHead[at]
			if g.facts != nil {
				sources = append(slices.Clone(sources), g.facts.ByHead[at]...)
			}
			var next []unify.MatchBindings
			for _, pinning := range pinnings {
				if !slices.ContainsFunc(whole, func(r core.TermName) bool { _, has := pinning[r]; return !has }) {
					next = append(next, pinning)
					continue
				}
				met := false
				for _, source := range sources {
					trial := copyBindings(pinning)
					if !unify.TermMatchApproxEtaWith(piece, source, slots, trial) {
						continue
					}
					met = true
					extended := copyBindings(pinning)
					for _, r := range whole {
						extended[r] = trial[r]
					}
					if !slices.ContainsFunc(next, func(o unify.MatchBindings) bool { return sameBindings(o, extended) }) {
						next = append(next, extended)
					}
				}
				if !met {
					next = append(next, pinning)
				}
			}
			pinnings = next[:min(len(next), pinningBound)]
		}
	}
	var out [][]NamedWitness
	for _, pinning := range pinnings {
		if len(pinning) == 0 {
			continue
		}
		var seeds []NamedWitness
		for _, r := range records {
			if v, has := pinning[r]; has {
				seeds = append(seeds, NamedWitness{Binder: string(r), Witness: v})
			}
		}
		out = append(out, seeds)
	}
	return out
}

// takenWholeBy lists the record binders a piece takes whole, as
// arguments of the constant at its head.
func takenWholeBy(piece core.Term, records []core.TermName) []core.TermName {
	head, args := ext.MatchesApply(piece)
	if _, ok := head.AsConst(); !ok {
		return nil
	}
	var whole []core.TermName
	for _, arg := range args {
		if v, ok := arg.AsVar(); ok && slices.Contains(records, v.Name()) && !slices.Contains(whole, v.Name()) {
			whole = append(whole, v.Name())
		}
	}
	return whole
}

// sameBindings reports whether two bindings bind the same names to
// α-equal terms.
func sameBindings(a, b unify.MatchBindings) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		if w, has := b[k]; !has || !v.AlphaEquals(w) {
			return false
		}
	}
	return true
}

// RigidHead is the top of a term's rigid skeleton, the first thing
// _Skeleton.mayMatch decides: the constant at the head of the
// application spine with its number of arguments, an abstraction, or
// the zero value for a term headed by a variable — a slot, a bound
// variable — which decides nothing.
type RigidHead struct {
	Const core.TermName
	Args  int
	Abs   bool
}

// Wild reports the head that decides nothing: a variable's.
func (h RigidHead) Wild() bool { return h == RigidHead{} }

// rigidHead reads a term's rigid head, with the spine's arguments
// under a constant.
func rigidHead(t core.Term) (RigidHead, []core.Term) {
	if _, ok := t.AsAbsTerm(); ok {
		return RigidHead{Abs: true}, nil
	}
	head, args := ext.MatchesApply(t)
	if c, ok := head.AsConst(); ok {
		return RigidHead{Const: c.Name(), Args: len(args)}, args
	}
	return RigidHead{}, nil
}

// telescopeStated reads a stated conclusion as Telescope reads it: the
// ∀-binders and the antecedents met through leading ∀s and ⇒s in any
// interleaving, in stated order, and the matrix below them all. It is
// StripGuardedForalls with the antecedents the matrix keeps stripped
// again — a ⇒ it leaves in the matrix is one with no ∀ below, which
// the strip reaches too — read without rebuilding the matrix.
func telescopeStated(stated core.Term) (binders []core.VarTerm, antes []core.Term, matrix core.Term) {
	matrix = stated
	for {
		if abs := ext.MatchesFORALL(matrix); !abs.IsZero() {
			binders = append(binders, abs.Var())
			matrix = abs.Body()
			continue
		}
		if ante, rest, ok := ext.MatchesIMPLY(matrix); ok {
			antes = append(antes, ante)
			matrix = rest
			continue
		}
		return binders, antes, matrix
	}
}

// conclusionMatrix is a stated conclusion's matrix alone.
func conclusionMatrix(stated core.Term) core.Term {
	_, _, matrix := telescopeStated(stated)
	return matrix
}

// skeletonMayMatch is a necessary condition of matchHead's conclusion
// match, read before the stated form is closed and before any type
// instance is enumerated. What is decided is the rigid skeleton of
// unify's match: a stated subterm headed by a constant sits only
// against a goal subterm headed by that constant with as many
// arguments, argument by argument, and an abstraction only against an
// abstraction; a subterm headed by a variable — a slot, the law stated
// for an arbitrary operation or predicate, or a bound variable —
// decides nothing of what is below it. The match equates the types at
// every node it visits, after the stated form's letters are
// instantiated — by the goal or by a fact's carrier — and never the
// goal's: so at every node the stated type must match the goal's with
// the stated letters open and one substitution across the skeleton,
// which declines an equation of sets at an equation of reals before
// any instance of it is built. Read with no stated form's binders, no
// projection node is the instance's.
func skeletonMayMatch(matrix, target core.Term) bool {
	sk := &_Skeleton{}
	return sk.mayMatch(matrix, target)
}

// anyLetter instantiates every type variable of a stated form.
func anyLetter(core.VarType) bool { return true }

// _Skeleton is one reading of the rigid skeleton against a target: the
// stated form whose binders decide which projection nodes are the
// instance's (nil: none is), the type letters instantiated so far — one
// substitution across the skeleton — and the projection nodes deferred
// to the instances (StatedHead.instancesMayMatch).
type _Skeleton struct {
	head     *StatedHead
	letters  []core.TypeSubst
	deferred []_Deferred
	// components are the binders one fact pins (MayReadAt): a node
	// headed by one is read at its value.
	components map[core.TermName]core.Term
}

// _Deferred is a projection node the instance decides, against the
// goal's subterm there: the projection, its record, the arguments
// after the record, and the subterm.
type _Deferred struct {
	projection core.ConstTerm
	record     core.Term
	further    []core.Term
	target     core.Term
}

// slotAppliedMayMatch decides a reading of the conclusion that is a
// slot applied to arguments — `P(x)`, an induction principle's — which
// the skeleton below reads as a node that decides nothing. At the top
// of the conclusion the slot is unbound, and the match reads such an
// application in one of two ways (unify's matchFlexibleSpelled): first
// order, the slot at the target's head applied to its leading
// arguments and the node's arguments against the target's last ones;
// or, where no argument spells a slot, by abstracting the arguments
// out of the target. So where an argument spells a binder nothing has
// pinned, the target must carry at least as many arguments, its last
// ones meeting the node's. A component a fact pins is no slot
// (componentMayMatch reads a node it heads), and an argument spelling
// components alone is closed at the fact.
func (sk *_Skeleton) slotAppliedMayMatch(pattern, target core.Term) bool {
	node, args := ext.MatchesApply(pattern)
	v, isVar := node.AsVar()
	if !isVar || len(args) == 0 || sk.head == nil || !sk.head.isBinder(v.Name()) {
		return true
	}
	if _, pinned := sk.components[v.Name()]; pinned {
		return true
	}
	closed := func(f core.VarTerm) bool {
		_, pinned := sk.components[f.Name()]
		return pinned || !sk.head.isBinder(f.Name())
	}
	if !slices.ContainsFunc(args, func(a core.Term) bool { return !a.AllFree(closed) }) {
		return true
	}
	_, targetArgs := ext.MatchesApply(target)
	leading := len(targetArgs) - len(args)
	if leading < 0 {
		return false
	}
	at := &_Skeleton{head: sk.head, letters: slices.Clone(sk.letters), components: sk.components}
	for i, a := range args {
		if !at.mayMatch(a, targetArgs[leading+i]) {
			return false
		}
	}
	return true
}

// componentMayMatch decides a node headed by a variable where that
// variable is a component one fact pins: the node is the component's
// value applied to the node's arguments, and it sits against the
// target only where that application does. A value headed by a
// constant heads the target with it, its own arguments first and the
// node's after, which the skeleton reads on; a value headed by a
// variable is the goal's own variable, and heads the target as itself;
// and an abstraction taking every argument of the node is its body
// once β reduces it, whose constant head and number of arguments the
// target must carry. Any other node headed by a variable — a slot, a
// bound variable, an abstraction β leaves standing — decides nothing.
func (sk *_Skeleton) componentMayMatch(pattern, target core.Term) bool {
	node, args := ext.MatchesApply(pattern)
	v, isVar := node.AsVar()
	if !isVar {
		return true
	}
	value, pinned := sk.components[v.Name()]
	if !pinned {
		return true
	}
	targetNode, targetArgs := ext.MatchesApply(target)
	valueNode, own := ext.MatchesApply(value)
	if abs, isAbs := value.AsAbsTerm(); isAbs {
		taken := 0
		body := core.Term(abs)
		for taken < len(args) {
			inner, isAbs := body.AsAbsTerm()
			if !isAbs {
				break
			}
			body, taken = inner.Body(), taken+1
		}
		bodyNode, bodyArgs := ext.MatchesApply(body)
		c, isConst := bodyNode.AsConst()
		if _, standing := body.AsAbsTerm(); standing || !isConst {
			return true
		}
		tc, ok := targetNode.AsConst()
		return ok && tc.Name() == c.Name() && len(targetArgs) == len(bodyArgs)+len(args)-taken
	}
	if len(targetArgs) != len(own)+len(args) {
		return false
	}
	if c, isConst := valueNode.AsConst(); isConst {
		tc, ok := targetNode.AsConst()
		if !ok || tc.Name() != c.Name() {
			return false
		}
	} else if w, isVar := valueNode.AsVar(); isVar {
		tw, ok := targetNode.AsVar()
		if !ok || tw.Name() != w.Name() {
			return false
		}
	} else {
		return true
	}
	for i, a := range args {
		if !sk.mayMatch(a, targetArgs[len(own)+i]) {
			return false
		}
	}
	return true
}

// mayMatch decides the skeleton top down: the types, the heads — a
// node headed by a variable decides nothing, unless the variable is a
// component a fact pins (componentMayMatch) — then an abstraction's
// bodies or a constant's arguments position by position. A projection
// node the instance decides (StatedHead.decidedByInstance) at a subterm
// of another head is deferred rather than declined.
func (sk *_Skeleton) mayMatch(pattern core.Term, target core.Term) bool {
	if !core.MatchTypeInto(pattern.Type(), target.Type(), anyLetter, &sk.letters) {
		return false
	}
	head, args := rigidHead(pattern)
	if head.Wild() {
		return sk.componentMayMatch(pattern, target)
	}
	if head.Abs {
		pAbs, _ := pattern.AsAbsTerm()
		tAbs, ok := target.AsAbsTerm()
		return ok && sk.mayMatch(pAbs.Body(), tAbs.Body())
	}
	targetHead, targetArgs := rigidHead(target)
	if targetHead != head {
		if sk.head == nil || !sk.head.decidedByInstance(head, args) {
			return false
		}
		projection, _ := ext.MatchesApply(pattern)
		c, _ := projection.AsConst()
		sk.deferred = append(sk.deferred, _Deferred{projection: c, record: args[0], further: args[1:], target: target})
		return true
	}
	for i := range args {
		if !sk.mayMatch(args[i], targetArgs[i]) {
			return false
		}
	}
	return true
}
