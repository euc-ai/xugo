// conditioned_legs.go — a tensor on the legs below m extended by further legs whose labels a
// condition ties to the tensor's: it is a tensor on the legs below n, and nonzero where the tensor
// is.

package site_tensor

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// ConditionedLegsOn — let T be a tensor on the legs below m, and extend it past them by legs with
// the finite label sets F(j), the empty label alone from n ≥ m on, its coefficient T's at the choice
// cut at m where a condition P holds and zero elsewhere. If P puts on every new leg a label of that
// leg wherever T does not vanish at the cut choice, the extension is a tensor on the legs below n.
// Where its coefficient is not zero, the cut choice is a choice of T's labels, so the choice carries
// T's labels below m, and by the condition labels of F past them, the empty label from n on.
var ConditionedLegsOn = conditionedLegsOnThm{family.Add(registry.ProofEntry{
	Name: "ConditionedLegsOn",
	Key:  "prop_33898438e391c7aa",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀m n:num. " +
			"∀T:site_tensor(A, num). " +
			"∀F:(num → set(num → num)). " +
			"∀P:((num → num → num) → bool).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m}, T)",
			"m ≤ n",
			"∀j:num. finite(F(j))",
			"∀j:num. n ≤ j ⇒ F(j) = {λk:num. 0}",
			"∀y:(num → num → num). P(y) ∧ T.coeff(«cut»(y)) ≠ R.zero ⇒ (∀j:num. m ≤ j ⇒ y(j) ∈ F(j))",
		},
		Conclusion: "site_tensor_on(R, {j:num | j < n}, «extended»)",
		Abbrev: Abbrev{
			// A choice of labels kept on the legs below m, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// T extended by the legs of F, its coefficient kept where P holds.
			{Name: "extended", Text: "site_tensor_of(λj:num. COND(j < m, T.labels(j), F(j)), " +
				"    λy:(num → num → num). COND(P(y), T.coeff(«cut»(y)), R.zero))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		m, n *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		F *Arrow[Nat, Set[Fun[Nat, Nat]]],
		P *Arrow[Fun2[Nat, Nat, Nat], Bool],
		onT, below, finiteF, emptyF, conditioned Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		choice := a.Have(
			"a choice where P holds and T does not vanish at the cut is a choice of the extended labels",
			Statement{
				Binders:    "∀y:(num → num → num).",
				Hypotheses: []string{"P(y)", "T.coeff(«cut»(y)) ≠ R.zero"},
				Conclusion: "y ∈ indexed_functions({j:num | j < n}, λs:num. λk:num. 0, «extended».labels)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Conjuncts(
					b.Assume(),
					"P holds at y",
					"and T does not vanish at the cut choice")
				holds, nonzero := given[0], given[1]
				cut := b.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(y)")
				tLegs := b.Have(
					"below m, y carries T's labels, the cut choice reading y there",
					"∀i:num. i < m ⇒ y(i) ∈ T.labels(i)",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						before := d.Assume()
						d.Show(
							"T does not vanish at the cut choice, which carries y(i) at i",
							By(nonzero, before, onT, NonzeroAtLabels.At(ring, legs, T, cut, i)))
					}))
				newLegs := b.Have(
					"from m on, y carries labels of F",
					"∀j:num. m ≤ j ⇒ y(j) ∈ F(j)",
					By(holds, nonzero, conditioned.At(y)))
				pointwise := b.Have(
					"leg by leg y carries a label of the leg, and the empty label from n on",
					"∀i:num. (i < n ⇒ y(i) ∈ «extended».labels(i)) ∧ (¬(i < n) ⇒ y(i) = (λk:num. 0))",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						d.Cases(d.TermAs[Bool]("i < m"))
						d.When(
							"on T's legs y carries T's labels",
							func(e *Argument, before Fact) {
								e.Show(
									"there the extended tensor has T's labels",
									ByArith(before, below, tLegs.At(i)))
							})
						d.Otherwise(
							"past T's legs y carries a label of F",
							func(e *Argument, after Fact) {
								label := e.Have(
									"y carries a label of F at i",
									"y(i) ∈ F(i)",
									ByArith(after, newLegs.At(i)))
								late := e.Have(
									"from n on that label is the empty label, the one label of F there",
									"n ≤ i ⇒ y(i) = (λk:num. 0)",
									Derive(func(f *Argument) {
										past := f.Assume()
										f.Show(
											"F has the empty label alone from n on",
											BySets(label, emptyF.At(i), past))
									}))
								e.Show(
									"so below n a label of the leg, from n on the empty label",
									ByArith(after, label, late))
							})
					}))
				b.Show(
					"so y is a choice of the extended labels",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(pointwise))
			}))
		a.Show(
			"the five clauses of a tensor on the legs below n",
			Simp(Fwd(SiteTensorOnDef)),
			SplitConjAll(
				Case(
					"finitely many legs",
					By(num_segment.FiniteBelowStrict)),
				Case(
					"finitely many labels on each leg: T's or those of F",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						b.Show(
							"both are finite",
							By(onT, OnLabelsFinite.At(ring, legs, T, s), finiteF.At(s)))
					})),
				Case(
					"from n on a leg carries the empty label alone",
					Derive(func(b *Argument) {
						s := b.FixAs[Nat]("s")
						past := b.Assume()
						b.Show(
							"it lies past T's legs, where F has the empty label alone",
							ByArith(past, below, emptyF.At(s)))
					})),
				Case(
					"a coefficient is T's or zero, both in the ring",
					Derive(func(b *Argument) {
						b.FixAs[Fun2[Nat, Nat, Nat]]("y")
						b.Assume()
						cut := b.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(y)")
						b.Show(
							"T's coefficients and zero lie in the ring",
							By(OnCoeffIn.Read(R).At(legs, T, cut), onT, comm_ring.ZeroIn.Read(R)))
					})),
				Case(
					"off the choices of labels the coefficient is zero",
					Derive(func(b *Argument) {
						y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
						notChoice := b.Assume()
						b.Cases(b.TermAs[Bool]("P(y) ∧ T.coeff(«cut»(y)) ≠ R.zero"))
						b.When(
							"where P holds and T does not vanish at the cut, y would be a choice of labels",
							func(c *Argument, both Fact) {
								c.Show(
									"which it is not",
									By(notChoice, both, choice.At(y)))
							})
						b.Otherwise(
							"otherwise the coefficient is zero",
							func(c *Argument, either Fact) {
								c.Show(
									"P fails, or T's coefficient at the cut is zero",
									By(either))
							})
					}))))
	}),
})}

// ConditionedLegsNonzero — T, a nonzero tensor on the legs below m, extended past them by legs
// with any labels, its coefficient T's at the choice cut at m where a condition P holds and zero
// elsewhere, is not zero when every choice where T does not vanish agrees on T's legs with a choice
// where P holds. A choice x where T does not vanish carries the empty label past T's legs, so a
// choice agreeing with x below m is cut at m back to x, and there the extended coefficient is T's
// at x.
var ConditionedLegsNonzero = conditionedLegsNonzeroThm{family.Add(registry.ProofEntry{
	Name: "ConditionedLegsNonzero",
	Key:  "prop_2b1fb93e26a09ab0",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀m:num. " +
			"∀T:site_tensor(A, num). " +
			"∀L:(num → set(num → num)). " +
			"∀P:((num → num → num) → bool).",
		Hypotheses: []string{
			"site_tensor_on(R, {j:num | j < m}, T)",
			"site_nonzero(R, T)",
			"∀x:(num → num → num). " +
				"    T.coeff(x) ≠ R.zero ⇒ ∃y:(num → num → num). P(y) ∧ (∀j:num. j < m ⇒ y(j) = x(j))",
		},
		Conclusion: "site_nonzero(R, " +
			"    site_tensor_of(L, λy:(num → num → num). COND(P(y), T.coeff(«cut»(y)), R.zero)))",
		Abbrev: Abbrev{
			// A choice of labels kept on the legs below m, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		m *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		L *Arrow[Nat, Set[Fun[Nat, Nat]]],
		P *Arrow[Fun2[Nat, Nat, Nat], Bool],
		onT, nonzeroT, extends Fact,
	) {
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		x, nonzeroAt := a.UnpackAs[Fun2[Nat, Nat, Nat]](a.Unfolded(nonzeroT, SiteNonzeroDef), "x")
		vanishes := a.Have(
			"x carries the empty label past T's legs, T not vanishing at x",
			"∀j:num. ¬(j < m) ⇒ x(j) = (λk:num. 0)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				past := b.Assume()
				b.Show(
					"x carries a label of T there, and T's one label off its legs is the empty label",
					BySets(past, nonzeroAt, onT, NonzeroAtLabels.At(R, legs, T, x, j), OnOutside.At(R, legs, T, j)))
			}))
		y, agrees := a.UnpackAs[Fun2[Nat, Nat, Nat]](
			GroupPremises(nonzeroAt, extends.At(x)),
			"y")
		parts := a.Conjuncts(
			agrees,
			"P holds at y",
			"and y agrees with x on T's legs")
		holds, sameBelow := parts[0], parts[1]
		cutBack := a.Have(
			"y cut at m is x",
			"«cut»(y) = x",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"on T's legs y is x",
					func(c *Argument, before Fact) {
						c.Show(
							"the cut keeps y there",
							By(Normalized, before, sameBelow.At(j)))
					})
				b.Otherwise(
					"past them both carry the empty label",
					func(c *Argument, past Fact) {
						c.Show(
							"x carries the empty label there",
							By(Normalized, past, vanishes.At(j)))
					})
			}))
		a.Do(Simp(Fwd(SiteNonzeroDef)))
		a.Take(y)
		a.Show(
			"at y the extended coefficient is T's at x, which is not zero",
			By(nonzeroAt, holds, cutBack))
	}),
})}
