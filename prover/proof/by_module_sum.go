package proof

import (
	"context"
	"fmt"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/prover/tactic"
)

// ByModuleSum selects finite fold laws from the goal and the listed
// monoid, ring and index facts. By proves every guard of the instances.
func ByModuleSum(premises ...any) Action {
	return _ByAction{premises: premises, inference: "ByModuleSum", site: authorCallSite()}
}

type fold struct {
	op, unit, set, f core.Term
}

func asFold(t core.Term) *fold {
	if a := lawArgs(t, "module_sum", 4); a != nil {
		return &fold{a[0], a[1], a[2], a[3]}
	}
	return nil
}

func (s *fold) sameMonoid(t *fold) bool {
	return t != nil && s.op.AlphaEquals(t.op) && s.unit.AlphaEquals(t.unit)
}

func (s *fold) sameRange(t *fold) bool {
	return s.sameMonoid(t) && s.set.AlphaEquals(t.set)
}

func (s *fold) indexType() core.HolType { return s.f.Type().(core.CompositeType).SubType(0) }

func foldEqual(x, y core.Term) bool {
	return ext.BetaEtaEquals(context.Background(), x, y)
}

type foldReader struct {
	facts []core.Term
	load  ext.LoadConstMeta
	plan  byLawPlan
}

// Use the registered projections, including at concrete records whose
// fields have already reduced to operations such as complex_add.
func (r *foldReader) project(name core.TermName, x core.Term) core.Term {
	m, ok := r.load(name)
	if !ok {
		panic(fmt.Sprintf("ByModuleSum: unregistered projection %s", name))
	}
	typ, err := inferPolyInstType(m.AbsType(), []core.Term{x})
	if err != nil {
		panic(fmt.Sprintf("ByModuleSum: projection %s: %v", name, err))
	}
	return tactic.InstanceNormalTerm(core.Apply(core.MakeConstTerm(m, typ), x))
}

type foldRing struct {
	record, carrier, mul core.Term
	commutative          bool
}

func (r *foldReader) ring(s *fold) (*foldRing, error) {
	var found *foldRing
	for _, h := range r.facts {
		a := lawArgs(h, "ring_on", 1)
		comm := a == nil
		if comm {
			a = lawArgs(h, "comm_ring_on", 1)
		}
		if a == nil {
			continue
		}
		R := a[0]
		if !tactic.InstanceNormalTerm(s.op).AlphaEquals(r.project("ring_add", R)) ||
			!tactic.InstanceNormalTerm(s.unit).AlphaEquals(r.project("ring_zero", R)) {
			continue
		}
		if found != nil {
			if !found.record.AlphaEquals(R) {
				return nil, fmt.Errorf("ByModuleSum: ambiguous rings for the additive fold")
			}
			if comm {
				continue
			}
		}
		found = &foldRing{R, r.project("ring_carrier", R), r.project("ring_mul", R), comm}
	}
	return found, nil
}

func (r *foldReader) carrier(s *fold) (core.Term, error) {
	op, unit := tactic.InstanceNormalTerm(s.op), tactic.InstanceNormalTerm(s.unit)
	var carrier core.Term
	for _, h := range r.facts {
		m := lawArgs(h, "comm_monoid_on", 3)
		if m == nil || !tactic.InstanceNormalTerm(m[1]).AlphaEquals(op) || !tactic.InstanceNormalTerm(m[2]).AlphaEquals(unit) {
			continue
		}
		c := tactic.InstanceNormalTerm(m[0])
		if carrier != nil && !carrier.AlphaEquals(c) {
			return nil, fmt.Errorf("ByModuleSum: ambiguous carriers for this operation and identity")
		}
		carrier = c
	}
	if carrier != nil {
		return carrier, nil
	}
	ring, err := r.ring(s)
	if err != nil {
		return nil, err
	}
	if ring == nil {
		return nil, fmt.Errorf("ByModuleSum: list a matching comm_monoid_on or additive ring fact for %s", ext.PrintTerm(s.op))
	}
	if ring.commutative {
		r.plan.add("comm_ring.AddMonoidOn", ring.record)
	} else {
		r.plan.add("ring.AddGroupOn", ring.record)
		r.plan.add("abelian_group.MonoidOn", r.project("additive_group", ring.record))
	}
	return ring.carrier, nil
}

func foldLaws(goal core.Term, facts []core.Term, load ext.LoadConstMeta) ([]InferredLaw, error) {
	r := foldReader{facts: facts, load: load}
	if a := lawArgs(goal, "set_member", 2); a != nil {
		if s := asFold(a[0]); s != nil {
			r.plan.add("finite_sum.ModuleSumIn", a[1], s.op, s.unit, s.set, s.f)
			return r.plan, nil
		}
	}
	l, h, ok := core.MatchesEQ(goal)
	if !ok {
		return nil, fmt.Errorf("ByModuleSum: expected module_sum membership or equality")
	}
	s, t := asFold(l), asFold(h)
	if s == nil {
		s, t, h = t, s, l
	}
	if s == nil {
		return nil, fmt.Errorf("ByModuleSum: neither side is a module_sum")
	}
	if t != nil {
		if !s.sameMonoid(t) {
			return nil, fmt.Errorf("ByModuleSum: the two folds use different operations or identities")
		}
		if law, ok := r.double(s, t); ok {
			c, err := r.carrier(s)
			if err == nil {
				r.plan.add(law.Name, append([]core.Term{c, s.op, s.unit}, law.Witnesses...)...)
				return r.plan, nil
			}
			if !s.sameRange(t) {
				return nil, err
			}
		}
		if s.sameRange(t) {
			r.plan.add("finite_sum.ModuleSumCongruence", s.op, s.unit, s.set, s.f, t.f)
			return r.plan, nil
		}
		c, err := r.carrier(s)
		if err != nil {
			return nil, err
		}
		if err := r.reindex(c, s, t); err != nil {
			return nil, err
		}
		return r.plan, nil
	}
	if h.AlphaEquals(s.unit) && lawArgs(s.set, "empty_set", 0) != nil {
		r.plan.add("finite_sum.ModuleSumEmpty", s.op, s.unit, s.f)
		return r.plan, nil
	}
	if err := r.evaluate(s, h); err != nil {
		return nil, err
	}
	return r.plan, nil
}

// Test both orientations. A candidate substitution has to reproduce the
// composite family, even when applying the map beta-reduces its body.
func (r *foldReader) reindex(c core.Term, s, t *fold) error {
	var candidates byLawPlan
	for range 2 {
		matches := func(g core.Term) bool {
			if !g.Type().Equals(core.MakeFun(t.indexType(), s.indexType())) {
				return false
			}
			i := core.Var("idx", t.indexType()).RenameToAvoid(s.f, g)
			return foldEqual(t.f, core.Abs(i, core.Apply(s.f, core.Apply(g, i))))
		}
		if image := lawArgs(s.set, "image", 2); image != nil && image[1].AlphaEquals(t.set) && matches(image[0]) {
			r.plan.add("finite_sum.ModuleSumImage", c, s.op, s.unit, t.set, image[0], s.f)
			return nil
		}
		for _, h := range r.facts {
			if a := lawArgs(h, "subset", 2); a != nil && a[1].AlphaEquals(s.set) {
				if a[0].AlphaEquals(t.set) && foldEqual(s.f, t.f) {
					r.plan.add("finite_sum.ModuleSumSupport", c, s.op, s.unit, s.set, t.set, s.f)
					return nil
				}
			}
			if inj := lawArgs(h, "injective_on", 2); inj != nil && inj[0].AlphaEquals(t.set) && matches(inj[1]) {
				candidates.add("finite_sum.ModuleSumSupportedImage", c, s.op, s.unit, s.set, t.set, inj[1], s.f)
			}
		}
		s, t = t, s
	}
	if len(candidates) > 1 {
		return fmt.Errorf("ByModuleSum: ambiguous image maps, list a single injection or split the change of index")
	}
	if len(candidates) == 1 {
		r.plan = append(r.plan, candidates[0])
		return nil
	}
	return fmt.Errorf("ByModuleSum: expected matching index sets, a support subset or an injective image between %s and %s", ext.PrintTerm(s.set), ext.PrintTerm(t.set))
}

// A rectangular double fold is specified by its two sets and a curried
// family. The outer variable may occur only in the inner summand.
func (r *foldReader) double(s, t *fold) (InferredLaw, bool) {
	for range 2 {
		i := core.Var("row", s.indexType()).RenameToAvoid(s.f, t.f)
		u := asFold(indexApp(s.f, i))
		if s.sameMonoid(u) && !u.set.HasFree(i) {
			f := core.Abs(i, u.f)
			w := []core.Term{s.set, u.set, f}
			if p := lawArgs(t.set, "set_cross", 2); p != nil && sameByTerms(p, w[:2]) {
				q := core.Var("pair", t.indexType()).RenameToAvoid(f)
				if foldEqual(t.f, core.Abs(q, ext.Apply(f, r.project("fst", q), r.project("snd", q)))) {
					return InferredLaw{"finite_sum.ModuleSumCross", w}, true
				}
			}
			if u.set.AlphaEquals(t.set) {
				j := core.Var("col", t.indexType()).RenameToAvoid(s.f, t.f, i)
				if v := asFold(indexApp(t.f, j)); s.sameRange(v) && foldEqual(core.Apply(u.f, j), core.Apply(v.f, i)) {
					return InferredLaw{"finite_sum.ModuleSumSwap", w}, true
				}
			}
		}
		s, t = t, s
	}
	return InferredLaw{}, false
}

// Strip the last two applications, leaving a possibly applied operation.
func foldBinary(t core.Term) (op, x, y core.Term) {
	if b, ok := t.AsAppliedTerm(); ok {
		if a, ok := b.Fun().AsAppliedTerm(); ok {
			return a.Fun(), a.Arg(), b.Arg()
		}
	}
	return nil, nil, nil
}

func (r *foldReader) evaluate(s *fold, other core.Term) error {
	// Multiplication is directional even in a commutative additive monoid.
	if f, err := r.factor(s, other, false); err != nil || f != nil {
		return err
	}
	op, x, y := foldBinary(other)
	if a, ok := other.AsAppliedTerm(); ok && (op == nil || !op.AlphaEquals(s.op)) {
		if src := asFold(a.Arg()); src != nil && src.set.AlphaEquals(s.set) {
			return r.mapFold(a.Fun(), src, s)
		}
	}
	c, err := r.carrier(s)
	if err != nil {
		return err
	}
	if other.AlphaEquals(s.unit) {
		r.plan.add("finite_sum.ModuleSumIdentity", c, s.op, s.unit, s.set, s.f)
		return nil
	}
	if x, single := r.point(s, other); x != nil {
		name := "finite_sum.ModuleSumAtOneIndex"
		if single {
			name = "finite_sum.ModuleSumSingle"
		}
		r.plan.add(name, c, s.op, s.unit, s.set, x, s.f)
		return nil
	}
	if op == nil || !op.AlphaEquals(s.op) {
		return fmt.Errorf("ByModuleSum: no matching fold law for %s", ext.PrintTerm(other))
	}
	if u := asFold(y); s.sameMonoid(u) && foldEqual(s.f, u.f) {
		if a := lawArgs(s.set, "insert", 2); a != nil && a[1].AlphaEquals(u.set) && foldEqual(indexApp(s.f, a[0]), x) {
			r.plan.add("finite_sum.ModuleSumInsert", c, s.op, s.unit, u.set, a[0], s.f)
			return nil
		}
		if a := lawArgs(u.set, "delete", 2); a != nil && a[0].AlphaEquals(s.set) && foldEqual(indexApp(s.f, a[1]), x) {
			r.plan.add("finite_sum.ModuleSumDelete", c, s.op, s.unit, s.set, a[1], s.f)
			return nil
		}
	}
	return r.split(c, s, x, y)
}

func (r *foldReader) point(s *fold, other core.Term) (core.Term, bool) {
	// A subset of a singleton may be empty. Its law requires the value
	// at the missing point to be the identity.
	for _, h := range r.facts {
		if a := lawArgs(h, "subset", 2); a != nil && a[0].AlphaEquals(s.set) {
			if p := lawArgs(a[1], "insert", 2); p != nil && lawArgs(p[1], "empty_set", 0) != nil && foldEqual(indexApp(s.f, p[0]), other) {
				return p[0], true
			}
		}
	}
	if a, ok := other.AsAppliedTerm(); ok && a.Fun().AlphaEquals(s.f) {
		return a.Arg(), false
	}
	for _, h := range r.facts {
		if a := lawArgs(h, "set_member", 2); a != nil && a[1].AlphaEquals(s.set) && foldEqual(indexApp(s.f, a[0]), other) {
			return a[0], false
		}
	}
	return nil, false
}

// Recover the pointwise family whose fold is the indicated product.
// When used in a split its membership follows from closure under multiplication.
func (r *foldReader) factor(s *fold, product core.Term, needClosure bool) (core.Term, error) {
	op, x, y := foldBinary(product)
	if op == nil || (asFold(x) == nil && asFold(y) == nil) {
		return nil, nil
	}
	ring, err := r.ring(s)
	if err != nil {
		return nil, err
	}
	if ring == nil || !tactic.InstanceNormalTerm(op).AlphaEquals(ring.mul) {
		return nil, nil
	}
	for _, left := range []bool{true, false} {
		c, t, law := x, asFold(y), "ring.LeftDistribSumOn"
		if !left {
			c, t, law = y, asFold(x), "ring.RightDistribSumOn"
		}
		if !s.sameRange(t) {
			continue
		}
		i := core.Var("idx", s.indexType()).RenameToAvoid(product)
		a, b := c, indexApp(t.f, i)
		if !left {
			a, b = b, a
		}
		f := core.Abs(i, ext.Apply(op, a, b))
		if !needClosure && !foldEqual(s.f, f) {
			continue
		}
		if ring.commutative {
			r.plan.add("comm_ring.RingOn", ring.record)
		}
		if needClosure {
			r.plan.add("ring.MulIn", ring.record)
		}
		r.plan.add(law, ring.record, s.set, c, t.f)
		return f, nil
	}
	return nil, fmt.Errorf("ByModuleSum: expected a constant factor on the indicated side of the same fold")
}

func (r *foldReader) split(c core.Term, s *fold, x, y core.Term) error {
	var fs [2]core.Term
	for k, a := range []core.Term{x, y} {
		if t := asFold(a); s.sameRange(t) {
			fs[k] = t.f
			continue
		}
		f, err := r.factor(s, a, true)
		if err != nil {
			return err
		}
		if f == nil {
			return fmt.Errorf("ByModuleSum: split requires matching operations, identities and index sets")
		}
		fs[k] = f
	}
	i := core.Var("idx", s.indexType()).RenameToAvoid(s.op, x, y)
	body := core.Abs(i, ext.Apply(s.op, indexApp(fs[0], i), indexApp(fs[1], i)))
	if !foldEqual(s.f, body) {
		r.plan.add("finite_sum.ModuleSumCongruence", s.op, s.unit, s.set, s.f, body)
	}
	r.plan.add("finite_sum.ModuleSumAdd", c, s.op, s.unit, s.set, fs[0], fs[1])
	return nil
}

// Read only the layers crossed by h. Specializing the rectangular
// law keeps the row index bound and the number of instances constant.
func (r *foldReader) mapFold(h core.Term, src, dst *fold) error {
	c, err := r.carrier(src)
	if err != nil {
		return err
	}
	unit := indexApp(h, src.unit)
	if !r.hasEquation(unit, dst.unit) {
		return fmt.Errorf("ByModuleSum: list the identity law %s = %s", ext.PrintTerm(unit), ext.PrintTerm(dst.unit))
	}
	i := core.Var("row", src.indexType()).RenameToAvoid(h, src.f, dst.f)
	a, b := indexApp(src.f, i), indexApp(dst.f, i)
	if foldEqual(core.Apply(h, a), b) {
		r.plan.add("finite_sum.ModuleSumMonoidHomomorphism", c, src.op, src.unit, dst.op, dst.unit, h, src.set, src.f)
		return nil
	}
	u, v := asFold(a), asFold(b)
	if src.sameMonoid(u) && dst.sameMonoid(v) && u.set.AlphaEquals(v.set) && !u.set.HasFree(i) {
		j := core.Var("col", u.indexType()).RenameToAvoid(h, a, b, i)
		if foldEqual(core.Apply(h, indexApp(u.f, j)), indexApp(v.f, j)) {
			r.plan.add("finite_sum.ModuleSumMapRows", c, src.op, src.unit, dst.op, dst.unit, h, src.set, u.set, core.Abs(i, u.f))
			return nil
		}
	}
	return fmt.Errorf("ByModuleSum: expected %s applied pointwise over one fold or a rectangle in %s", ext.PrintTerm(h), ext.PrintTerm(dst.f))
}

func (r *foldReader) hasEquation(x, y core.Term) bool {
	if foldEqual(x, y) {
		return true
	}
	for _, h := range r.facts {
		if a, b, ok := core.MatchesEQ(h); ok && (foldEqual(x, a) && foldEqual(y, b) || foldEqual(x, b) && foldEqual(y, a)) {
			return true
		}
	}
	return false
}
