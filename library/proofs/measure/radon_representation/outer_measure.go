// outer_measure.go — the outer measure a positive functional L on the test
// functions of a locally compact metric space defines. The mass of an open
// set W is the supremum of L(f) over the tests f with values in [0, 1] and
// support in W: it grows with W, it is subadditive and countably
// subadditive, and it is additive on disjoint open sets. The outer measure
// of a set is the infimum of the masses of the open sets around it: it lies
// below each of those masses and above each of their lower bounds, it is
// countably subadditive, and on two sets at positive distance it is
// superadditive. Together these make it a metric outer measure.
// The tests measure it from both sides: a test with values in [0, 1] that
// vanishes off a closed set C has its value below the outer measure of C,
// and a nonnegative test at least 1 on a set of the space has its value
// above the outer measure of the set.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/outer_measure"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// MassUpper — the value of L at a test subordinate to W lies below the mass
// of W: it is one of the values whose supremum the mass is.
var MassUpper = massUpperThm{family.Add(registry.ProofEntry{
	Name: "MassUpper",
	Key:  "prop_44bb8296735abf0e",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀W:set(A). ∀h:(A → real).",
		Hypotheses: []string{"«subordinate»(W, h)"},
		Conclusion: "extended_of_real(L(h)) ≤ «mass»(W)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		W *Expr[Set[A]],
		h *Arrow[A, Real],
		subordinate Fact,
	) {
		value := a.Have(
			"L(h) is one of the values whose supremum is the mass",
			"extended_of_real(L(h)) ∈ «values»(W)",
			BySets(subordinate))
		a.Show(
			"so it lies below the supremum",
			By(value, extended_nonneg_real.SupUpper))
	}),
})}

// OpenMassSubadditive — the mass of the union of two open sets is at most
// the sum of their masses. A test f subordinate to U ∪ V has a compact
// support, covered by U and V. Where U and V differ, CompactCutoffs gives
// cutoffs g(U) and g(V) summing to 1 on that support; the products f·g(U)
// and f·g(V) are tests subordinate to U and to V that add up to f, and L
// adds their values.
var OpenMassSubadditive = openMassSubadditiveThm{family.Add(registry.ProofEntry{
	Name: "OpenMassSubadditive",
	Key:  "prop_2365d3b0fdffa0a6",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀U V:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"U ∈ T",
			"V ∈ T",
		},
		Conclusion: "«mass»(U ∪ V) ≤ «mass»(U) + «mass»(V)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
		U, V *Expr[Set[A]],
		openU, openV Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		bound := a.Have(
			"the value of L at a test subordinate to U ∪ V lies below «mass»(U) + «mass»(V)",
			"∀f:(A → real). «subordinate»(U ∪ V, f) ⇒ extended_of_real(L(f)) ≤ «mass»(U) + «mass»(V)",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				below := b.Assume()
				parts := b.Conjuncts(
					below,
					"f is a test",
					"its support lies in U ∪ V",
					"f takes values in [0, 1]")
				compactSupport := b.Have(
					"the support of f is compact",
					"compact_in(T, «support»(f))",
					By(top, hausdorff, parts[0], TestSupportCompact))
				apart := b.Unless(
					b.Term("V = U"),
					"if V = U, f is subordinate to U and its value lies below «mass»(U)",
					Given(func(c *Argument, same Fact) {
						belowU := c.Have(
							"f is subordinate to U",
							"«subordinate»(U, f)",
							BySets(same, below))
						c.Show(
							"and «mass»(U) is at most the sum",
							By(
								GroupPremises(belowU, MassUpper.At(T, L, U, f)),
								extended_nonneg_real.LeAddRight,
								extended_nonneg_real.LeTrans))
					}))
				finitePair := b.Have(
					"the pair {U, V} is finite",
					"finite({U, V})",
					By(finite_set.FiniteSing.At(V), finite_set.FiniteInsert.At(U, b.TermAs[Set[Set[A]]]("{V}"))))
				openPair := b.Have(
					"its members are open",
					"{U, V} ⊆ T",
					Simp(Fwd(set_order.InsertSubset), Fwd(set_order.EmptySubset)),
					By(openU, openV))
				covered := b.Have(
					"and it covers the support of f",
					"«support»(f) ⊆ ⋃{U, V}",
					BySets(parts[1]))
				_, partition := b.ObtainAs[Fun[Set[A], Fun[A, Real]]](
					"a partition of unity g on the support of f, subordinate to the pair",
					"∃g:(set(A) → A → real). "+
						"    (∀W:set(A). W ∈ {U, V} ⇒ «subordinate»(W, g(W))) ∧ "+
						"    (∀x:A. x ∈ «support»(f) ⇒ Σ_{W∈{U, V}} g(W, x) = &1)",
					By(
						metrizable,
						locallyCompact,
						compactSupport,
						finitePair,
						openPair,
						covered,
						CompactCutoffs.At(T, b.TermAs[Set[A]]("«support»(f)"), b.TermAs[Set[Set[A]]]("{U, V}"))))
				halves := b.Conjuncts(
					partition,
					"each g(W) is subordinate to W",
					"the g(W) sum to 1 on the support of f")
				members := b.Have(
					"U and V are the members of the pair",
					"U ∈ {U, V} ∧ V ∈ {U, V}",
					BySets())
				two := b.Have(
					"V ≠ U, so on the support of f the two cutoffs sum to 1",
					"∀x:A. x ∈ «support»(f) ⇒ g(U, x) + g(V, x) = &1",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inSupport := c.Assume()
						pair := c.Have(
							"the sum over the pair has the two terms",
							"Σ_{W∈{U, V}} g(W, x) = g(U, x) + g(V, x)",
							Simp(Fwd(finite_set.FiniteSing), Fwd(finite_set.FiniteRules), Fwd(real_sum.Clauses)),
							ByArith(apart, set_basic.NotInEmpty, set_basic.InSing))
						c.Show(
							"and that sum is 1 there",
							By(pair, GroupPremises(inSupport, halves[1].At(x))))
					}))
				vanishes := b.Have(
					"f vanishes off its support",
					"∀x:A. x ∉ «support»(f) ⇒ f(x) = &0",
					BySets(topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | f(x) ≠ &0}"))))
				continuousF := b.Conjuncts(
					b.Unfolded(parts[0], RadonTestsDef),
					"f is continuous",
					"f vanishes off a compact set")[0]
				products := b.Have(
					"multiplying by f keeps a test subordinate to W, f "+
						"lying in [0, 1] and vanishing off its compact support",
					"∀W:set(A). ∀h:(A → real). «subordinate»(W, h) ⇒ «subordinate»(W, λx:A. f(x) * h(x))",
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("W")
						c.FixAs[Fun[A, Real]]("h")
						hParts := c.Conjuncts(
							c.Assume(),
							"h is a test",
							"the support of h lies in W",
							"h takes values in [0, 1]")
						continuousH := c.Conjuncts(
							c.Unfolded(hParts[0], RadonTestsDef),
							"h is continuous",
							"h vanishes off a compact set")[0]
						continuous := c.Have(
							"the product is continuous",
							"continuous_map(T, real_topology, λx:A. f(x) * h(x))",
							By(top, continuousF, continuousH, real_valued.ContinuousRealMul))
						productVanishes := c.Have(
							"and vanishes off the support of f",
							"∀x:A. x ∉ «support»(f) ⇒ f(x) * h(x) = &0",
							ByArith(vanishes))
						test := c.Have(
							"so it is a test, vanishing off the compact support of f",
							"(λx:A. f(x) * h(x)) ∈ radon_tests(T)",
							Unfold(RadonTestsDef),
							By(continuous, compactSupport, productVanishes))
						nonzero := c.Have(
							"the product is nonzero only where h is",
							"∀x:A. f(x) * h(x) ≠ &0 ⇒ h(x) ≠ &0",
							ByArith())
						nonzeroSet := c.Have(
							"so its nonzero set lies in that of h",
							"{x:A | f(x) * h(x) ≠ &0} ⊆ {x:A | h(x) ≠ &0}",
							BySets(nonzero))
						inside := c.Have(
							"and its support lies in the support of h, inside W",
							"«support»(λx:A. f(x) * h(x)) ⊆ W",
							By(nonzeroSet, hParts[1], topological_space.ClosureMono, set_order.SubsetTrans))
						bounded := c.Have(
							"the product takes values in [0, 1]",
							"∀x:A. &0 ≤ f(x) * h(x) ∧ f(x) * h(x) ≤ &1",
							c.ForEach(func(x *Expr[A]) Action { return ByArith(parts[2].At(x), hParts[2].At(x)) }))
						c.Show(
							"so the product is subordinate to W",
							By(test, inside, bounded))
					}))
				subordinateU := b.Have(
					"f·g(U) is subordinate to U, g(U) being so",
					"«subordinate»(U, λx:A. f(x) * g(U, x))",
					By(
						Normalized,
						GroupPremises(
							GroupPremises(members, halves[0].At(U)),
							products.At(U, b.TermAs[Fun[A, Real]]("g(U)")))))
				subordinateV := b.Have(
					"and f·g(V) to V",
					"«subordinate»(V, λx:A. f(x) * g(V, x))",
					By(
						Normalized,
						GroupPremises(
							GroupPremises(members, halves[0].At(V)),
							products.At(V, b.TermAs[Fun[A, Real]]("g(V)")))))
				fromU := b.Conjuncts(
					subordinateU,
					"f·g(U) is a test",
					"its support lies in U",
					"it takes values in [0, 1]")
				fromV := b.Conjuncts(
					subordinateV,
					"f·g(V) is a test",
					"its support lies in V",
					"it takes values in [0, 1]")
				decomposition := b.Have(
					"f is the sum of f·g(U) and f·g(V)",
					"∀y:A. f(y) = f(y) * g(U, y) + f(y) * g(V, y)",
					Derive(func(c *Argument) {
						y := c.FixAs[A]("y")
						c.Cases(c.Term("y ∈ «support»(f)"))
						c.When(
							"on the support of f the two cutoffs sum to 1",
							func(d *Argument, inSupport Fact) {
								d.Show(
									"f(y) is f(y) times that sum",
									ByArith(Scaled(d.TermAs[Real]("f(y)"), GroupPremises(inSupport, two.At(y)))))
							})
						c.Otherwise(
							"off the support, f vanishes",
							func(d *Argument, offSupport Fact) {
								d.Show(
									"both sides are 0",
									ByArith(GroupPremises(offSupport, vanishes.At(y))))
							})
					}))
				function := b.Have(
					"as functions, f = f·g(U) + f·g(V)",
					"f = (λx:A. f(x) * g(U, x) + f(x) * g(V, x))",
					By(decomposition))
				productUTerm := b.TermAs[Fun[A, Real]]("λx:A. f(x) * g(U, x)")
				productVTerm := b.TermAs[Fun[A, Real]]("λx:A. f(x) * g(V, x)")
				split := b.Have(
					"L is additive, so L(f) = L(f·g(U)) + L(f·g(V))",
					"L(f) = L(λx:A. f(x) * g(U, x)) + L(λx:A. f(x) * g(V, x))",
					ByArith(
						function,
						functional,
						fromU[0],
						fromV[0],
						At(PositiveFunctionalLinear, T, L, productUTerm, productVTerm, b.TermAs[Real]("&1"))))
				nonnegativeU := b.Have(
					"f·g(U) is a nonnegative test, so L(f·g(U)) ≥ 0",
					"&0 ≤ L(λx:A. f(x) * g(U, x))",
					By(functional, fromU[0], fromU[2], At(PositiveFunctionalNonneg, T, L, productUTerm)))
				nonnegativeV := b.Have(
					"likewise L(f·g(V)) ≥ 0",
					"&0 ≤ L(λx:A. f(x) * g(V, x))",
					By(functional, fromV[0], fromV[2], At(PositiveFunctionalNonneg, T, L, productVTerm)))
				sum := b.Have(
					"both values being nonnegative, the value at f is the sum of the two in ⟦0, ∞⟧",
					"extended_of_real(L(f)) = "+
						"extended_of_real(L(λx:A. f(x) * g(U, x))) + extended_of_real(L(λx:A. f(x) * g(V, x)))",
					By(
						split,
						nonnegativeU,
						nonnegativeV,
						extended_nonneg_real.OfRealAdd.At(
							b.TermAs[Real]("L(λx:A. f(x) * g(U, x))"),
							b.TermAs[Real]("L(λx:A. f(x) * g(V, x))"))))
				belowU := b.Have(
					"the value at f·g(U) lies below «mass»(U)",
					"extended_of_real(L(λx:A. f(x) * g(U, x))) ≤ «mass»(U)",
					By(GroupPremises(subordinateU, MassUpper.At(T, L, U, productUTerm))))
				belowV := b.Have(
					"the value at f·g(V) lies below «mass»(V)",
					"extended_of_real(L(λx:A. f(x) * g(V, x))) ≤ «mass»(V)",
					By(GroupPremises(subordinateV, MassUpper.At(T, L, V, productVTerm))))
				b.Show(
					"so the value at f lies below «mass»(U) + «mass»(V)",
					sum.Rw(),
					By(
						belowU,
						belowV,
						extended_nonneg_real.AddLeAdd.At(
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(λx:A. f(x) * g(U, x)))"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(λx:A. f(x) * g(V, x)))"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(U)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(V)"))))
			}))
		a.Show(
			"so is their supremum, the mass of U ∪ V",
			By(bound, extended_nonneg_real.SupLeast))
	}),
})}

// MassMono — the mass grows with the set: a value at a test subordinate
// to a set is a value at a test subordinate to every larger set, so the
// supremum of the first values lies below that of the second.
var MassMono = massMonoThm{family.Add(registry.ProofEntry{
	Name: "MassMono",
	Key:  "prop_7f2b5e89740b36cd",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀U W:set(A).",
		Hypotheses: []string{"U ⊆ W"},
		Conclusion: "«mass»(U) ≤ «mass»(W)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		U, W *Expr[Set[A]],
		smaller Fact,
	) {
		values := a.Have(
			"a value at a test subordinate to U is a value at a test subordinate to W",
			"∀y:extended_nonneg_real. y ∈ «values»(U) ⇒ y ∈ «values»(W)",
			a.ForEach(func(y *Expr[extended_nonneg_real.ExtendedNonnegReal]) Action { return BySets(smaller) }))
		a.Show(
			"so the supremum of the first values lies below that of the second",
			By(values, set_basic.SubsetDef, extended_nonneg_real.SupMono))
	}),
})}

// OpenMassAdditive — the mass is additive on disjoint open sets. It is at
// most the sum by OpenMassSubadditive. For the other bound, a test
// subordinate to U and one subordinate to V are both subordinate to U ∪ V
// and never both nonzero, so their values add to at most «mass»(U ∪ V)
// (DisjointTestsBelowMass); the bound then passes to the supremum over
// each of the two.
var OpenMassAdditive = openMassAdditiveThm{family.Add(registry.ProofEntry{
	Name: "OpenMassAdditive",
	Key:  "prop_56d4cf18c0f66f33",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀U V:set(A).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"U ∈ T",
			"V ∈ T",
			"U ∩ V = ∅",
		},
		Conclusion: "«mass»(U ∪ V) = «mass»(U) + «mass»(V)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
		U, V *Expr[Set[A]],
		openU, openV, disjoint Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		upper := a.Have(
			"by subadditivity the mass of U ∪ V is at most the sum",
			"«mass»(U ∪ V) ≤ «mass»(U) + «mass»(V)",
			By(metrizable, locallyCompact, functional, openU, openV, OpenMassSubadditive.At(T, L, U, V)))
		pairs := a.Have(
			"the values at a test subordinate to U and one subordinate to V add to at most «mass»(U ∪ V)",
			Statement{
				Binders:    "∀f g:(A → real).",
				Hypotheses: []string{"«subordinate»(U, f)", "«subordinate»(V, g)"},
				Conclusion: "extended_of_real(L(f)) + extended_of_real(L(g)) ≤ «mass»(U ∪ V)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				g := b.FixAs[Fun[A, Real]]("g")
				parts := b.Conjuncts(
					b.Assume(),
					"f is a test",
					"the support of f lies in U",
					"f takes values in [0, 1]",
					"g is a test",
					"the support of g lies in V",
					"g takes values in [0, 1]")
				fBelow := b.Have(
					"f is subordinate to U ∪ V",
					"«subordinate»(U ∪ V, f)",
					BySets(parts[0], parts[1], parts[2]))
				gBelow := b.Have(
					"and so is g",
					"«subordinate»(U ∪ V, g)",
					BySets(parts[3], parts[4], parts[5]))
				offF := b.Have(
					"f vanishes off its support",
					"∀x:A. x ∉ «support»(f) ⇒ f(x) = &0",
					BySets(topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | f(x) ≠ &0}"))))
				offG := b.Have(
					"and g off its own",
					"∀x:A. x ∉ «support»(g) ⇒ g(x) = &0",
					BySets(topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | g(x) ≠ &0}"))))
				never := b.Have(
					"f and g are never both nonzero, their supports lying in the disjoint U and V",
					"∀x:A. f(x) = &0 ∨ g(x) = &0",
					BySets(disjoint, parts[1], parts[4], offF, offG))
				b.Show(
					"two tests subordinate to U ∪ V that are never both nonzero",
					By(
						top,
						hausdorff,
						functional,
						fBelow,
						gBelow,
						never,
						At(DisjointTestsBelowMass, T, L, b.TermAs[Set[A]]("U ∪ V"), f, g)))
			}))
		massU := a.Have(
			"U lies in U ∪ V, so «mass»(U) ≤ «mass»(U ∪ V)",
			"«mass»(U) ≤ «mass»(U ∪ V)",
			By(set_order.SubsetUnion.At(U, V), MassMono))
		partial := a.Have(
			"for a test g subordinate to V, «mass»(U) + L(g) ≤ «mass»(U ∪ V)",
			"∀g:(A → real). «subordinate»(V, g) ⇒ «mass»(U) + extended_of_real(L(g)) ≤ «mass»(U ∪ V)",
			Derive(func(b *Argument) {
				g := b.FixAs[Fun[A, Real]]("g")
				gBelow := b.Assume()
				each := b.Have(
					"each value at a test subordinate to U adds to L(g) below «mass»(U ∪ V)",
					"∀y:extended_nonneg_real. y ∈ «values»(U) ⇒ y + extended_of_real(L(g)) ≤ «mass»(U ∪ V)",
					Derive(func(c *Argument) {
						c.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
						f, value := c.UnpackAs[Fun[A, Real]](c.Assume(), "f")
						c.Show(
							"y is the value at a test f subordinate to U",
							By(value, gBelow, pairs.At(f, g)))
					}))
				inUnion := b.Have(
					"g is subordinate to U ∪ V",
					"«subordinate»(U ∪ V, g)",
					BySets(gBelow))
				b.Show(
					"and L(g) lies below «mass»(U ∪ V), so the bound passes to the supremum «mass»(U)",
					By(
						each,
						GroupPremises(inUnion, MassUpper.At(T, L, b.TermAs[Set[A]]("U ∪ V"), g)),
						extended_nonneg_real.SupAddLeWithBound))
			}))
		lower := a.Have(
			"so the bound passes to the supremum over the tests subordinate to V as well",
			"«mass»(V) + «mass»(U) ≤ «mass»(U ∪ V)",
			Derive(func(b *Argument) {
				each := b.Have(
					"each value at a test subordinate to V adds to «mass»(U) below «mass»(U ∪ V)",
					"∀y:extended_nonneg_real. y ∈ «values»(V) ⇒ y + «mass»(U) ≤ «mass»(U ∪ V)",
					Derive(func(c *Argument) {
						c.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
						g, value := c.UnpackAs[Fun[A, Real]](c.Assume(), "g")
						c.Show(
							"y is the value at a test g subordinate to V",
							By(value, partial.At(g), extended_nonneg_real.AddComm))
					}))
				b.Show(
					"«mass»(U) lies below «mass»(U ∪ V), so the bound passes to the supremum «mass»(V)",
					By(each, massU, extended_nonneg_real.SupAddLeWithBound))
			}))
		a.Show(
			"the two bounds meet",
			By(upper, lower, extended_nonneg_real.AddComm, extended_nonneg_real.LeAntisym))
	}),
})}

// OpenMassCountablySubadditive — the mass of the union of a sequence of
// open sets is at most the sum of their masses. By OpenMassSubadditive and
// induction on N, the mass of the union of V(0), …, V(N) is at most the
// sum of their masses; and a test subordinate to the whole union has a
// compact support, which finitely many of the V(n) already cover.
var OpenMassCountablySubadditive = openMassCountablySubadditiveThm{family.Add(registry.ProofEntry{
	Name: "OpenMassCountablySubadditive",
	Key:  "prop_fe7c2328767cf68",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀V:(num → set(A)).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"∀n:num. V(n) ∈ T",
		},
		Conclusion: "«mass»(⋃image(V, 𝕌)) ≤ extended_series(λn:num. «mass»(V(n)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
		V *Arrow[Nat, Set[A]],
		open Fact,
	) {
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		hausdorff := a.Have(
			"and Hausdorff",
			"hausdorff(T)",
			By(metrizable, metric_space.MetrizableHausdorff))
		masses := a.TermAs[Fun[Nat, extended_nonneg_real.ExtendedNonnegReal]]("λn:num. «mass»(V(n))")
		finitely := a.Have(
			"the mass of the union of V(0), …, V(N) is at most the sum of their masses",
			"∀N:num. «mass»(⋃image(V, 0 .. N)) ≤ Σ_{n∈0 .. N} «mass»(V(n))",
			Derive(func(b *Argument) {
				b.Induct(b.Binder("N"))
				b.Base(
					"the union of V(0) alone is V(0), whose mass is the one term of the sum",
					func(c *Argument) {
						single := c.Have(
							"the union of V(0) alone is V(0)",
							"⋃image(V, 0 .. 0) = V(0)",
							BySets(num_segment.Sing))
						c.Show(
							"its mass is the one term of the sum",
							single.Rw(),
							By(extended_nonneg_real.SumSegmentZero, extended_nonneg_real.LeRefl))
					})
				b.Step(
					"one more set adds at most its own mass",
					func(c *Argument, previous Fact) {
						c.Do(Simp(Fwd(nat_arith.Add1)))
						N := c.TermAs[Nat]("N")
						next := c.TermAs[Nat]("N + 1")
						split := c.Have(
							"an index up to N + 1 is an index up to N or N + 1 itself",
							"∀n:num. n ∈ 0 .. N + 1 ⇔ n ∈ 0 .. N ∨ n = N + 1",
							ByArith(num_segment.MembershipFromZero))
						peel := c.Have(
							"so the union up to N + 1 is the union up to N together with V(N + 1)",
							"⋃image(V, 0 .. N + 1) = ⋃image(V, 0 .. N) ∪ V(N + 1)",
							BySets(split))
						prefixSets := c.Have(
							"the sets up to N are open",
							"image(V, 0 .. N) ⊆ T",
							BySets(open))
						prefixOpen := c.Have(
							"so is their union",
							"⋃image(V, 0 .. N) ∈ T",
							By(top, prefixSets, topological_space.UnionsOpen))
						prefix := c.TermAs[Set[A]]("⋃image(V, 0 .. N)")
						two := c.Have(
							"by subadditivity on the two open sets",
							"«mass»(⋃image(V, 0 .. N) ∪ V(N + 1)) ≤ «mass»(⋃image(V, 0 .. N)) + «mass»(V(N + 1))",
							By(
								metrizable,
								locallyCompact,
								functional,
								prefixOpen,
								open.At(next),
								OpenMassSubadditive.At(T, L, prefix, V.Apply(next))))
						extend := c.Have(
							"adding the mass of V(N + 1) to the bound up to N gives the sum up to N + 1",
							"«mass»(⋃image(V, 0 .. N)) + «mass»(V(N + 1)) ≤ Σ_{n∈0 .. N + 1} «mass»(V(n))",
							By(
								previous,
								extended_nonneg_real.SumSegmentPeel.At(masses, N),
								extended_nonneg_real.AddLeMono.At(
									c.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(⋃image(V, 0 .. N))"),
									c.TermAs[extended_nonneg_real.ExtendedNonnegReal]("Σ_{n∈0 .. N} «mass»(V(n))"),
									c.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(V(N + 1))"))))
						c.Show(
							"so the mass of the union up to N + 1 is at most the sum up to N + 1",
							peel.Rw(),
							By(two, extend, extended_nonneg_real.LeTrans))
					})
			}))
		openFamily := a.Have(
			"the sets V(n) are an open family",
			"image(V, 𝕌) ⊆ T",
			BySets(open))
		bound := a.Have(
			"the value of L at a test subordinate to the union lies below the sum of the masses",
			Statement{
				Binders:    "∀f:(A → real).",
				Hypotheses: []string{"«subordinate»(⋃image(V, 𝕌), f)"},
				Conclusion: "extended_of_real(L(f)) ≤ extended_series(λn:num. «mass»(V(n)))",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				below := b.Assume()
				parts := b.Conjuncts(
					below,
					"f is a test",
					"its support lies in the union",
					"f takes values in [0, 1]")
				compactSupport := b.Have(
					"the support is compact",
					"compact_in(T, «support»(f))",
					By(top, hausdorff, parts[0], TestSupportCompact))
				_, subcover := b.ObtainAs[Set[Set[A]]](
					"so finitely many of the V(n) cover it",
					"∃D:set(set(A)). D ⊆ image(V, 𝕌) ∧ finite(D) ∧ «support»(f) ⊆ ⋃D",
					By(compactSupport, openFamily, parts[1], compact.CompactInDef))
				cover := b.Conjuncts(
					subcover,
					"D consists of sets V(n)",
					"D is finite",
					"D covers the support")
				_, finiteIndices := b.ObtainAs[Set[Nat]](
					"they are the V(n) for n in a finite set u of indices",
					"∃u:set(num). finite(u) ∧ u ⊆ 𝕌 ∧ D ⊆ image(V, u)",
					By(cover[1], cover[0], finite_set.FiniteSubsetImageImp))
				indices := b.Conjuncts(
					finiteIndices,
					"u is finite",
					"u is a set of indices",
					"D is among the V(n) for n in u")
				N, bounded := b.ObtainAs[Nat](
					"u is bounded by some N",
					"∃N:num. u ⊆ 0 .. N",
					By(indices[0], num_segment.FiniteIffBounded))
				covered := b.Have(
					"so V(0), …, V(N) cover the support",
					"«support»(f) ⊆ ⋃image(V, 0 .. N)",
					BySets(cover[2], indices[2], bounded))
				inPrefix := b.Have(
					"and f is subordinate to their union",
					"«subordinate»(⋃image(V, 0 .. N), f)",
					BySets(parts[0], covered, parts[2]))
				b.Show(
					"its value lies below the mass of that union, at most the partial sum up to N",
					By(
						GroupPremises(inPrefix, MassUpper.At(T, L, b.TermAs[Set[A]]("⋃image(V, 0 .. N)"), f)),
						finitely.At(N),
						extended_nonneg_real.SeriesPartialLe.At(masses, N),
						extended_nonneg_real.LeTrans))
			}))
		a.Show(
			"so is their supremum, the mass of the union",
			By(bound, extended_nonneg_real.SupLeast))
	}),
})}

// OuterBelowOpenMass — the outer measure of a set lies below the mass of
// each open set around it: that mass is one of those whose infimum the
// outer measure is.
var OuterBelowOpenMass = outerBelowOpenMassThm{family.Add(registry.ProofEntry{
	Name: "OuterBelowOpenMass",
	Key:  "prop_45751ceb073a5bb3",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀B U:set(A).",
		Hypotheses: []string{"U ∈ T", "B ⊆ U"},
		Conclusion: "radon_outer(T, L, B) ≤ «mass»(U)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		B, U *Expr[Set[A]],
		open, inside Fact,
	) {
		witness := a.Have(
			"U is an open set around B with the mass of U",
			"∃W:set(A). W ∈ T ∧ B ⊆ W ∧ «mass»(U) = «mass»(W)",
			Derive(func(c *Argument) {
				c.Take(U)
				c.Show(
					"U is open and holds B",
					By(open, inside))
			}))
		member := a.Have(
			"so «mass»(U) is one of the masses whose infimum is the outer measure",
			"«mass»(U) ∈ {«mass»(W):extended_nonneg_real | W:set(A) | W ∈ T ∧ B ⊆ W}",
			BySets(witness))
		a.Show(
			"so the infimum lies below it",
			Unfold(RadonOuterDef),
			By(member, extended_nonneg_real.InfLower))
	}),
})}

// OuterAboveLowerBound — a lower bound of the masses of the open sets
// around a set lies below its outer measure, their infimum.
var OuterAboveLowerBound = outerAboveLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "OuterAboveLowerBound",
	Key:  "prop_676beca8e9ccff97",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀L:((A → real) → real). ∀B:set(A). ∀z:extended_nonneg_real.",
		Hypotheses: []string{"∀U:set(A). U ∈ T ∧ B ⊆ U ⇒ z ≤ «mass»(U)"},
		Conclusion: "z ≤ radon_outer(T, L, B)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		B *Expr[Set[A]],
		z *Expr[extended_nonneg_real.ExtendedNonnegReal],
		bound Fact,
	) {
		each := a.Have(
			"z lies below each of those masses",
			"∀y:extended_nonneg_real. y ∈ {«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ B ⊆ U} ⇒ z ≤ y",
			Derive(func(c *Argument) {
				c.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
				_, around := c.UnpackAs[Set[A]](c.Assume(), "U")
				c.Show(
					"y is the mass of an open set U around B",
					By(around, bound))
			}))
		a.Show(
			"so it lies below their infimum",
			Unfold(RadonOuterDef),
			By(each, extended_nonneg_real.InfGreatest))
	}),
})}

// OuterCountablySubadditive — the outer measure of a countable union is at
// most the sum of the outer measures. Where the sum is finite, each a(n)
// lies in an open U(n) whose mass is within e/2^(n+1) of the outer measure
// of a(n); the union of the U(n) is open around the union of the a(n), and
// the mass is countably subadditive on open sets, so the outer measure of
// the union is at most the sum plus e, for every e > 0.
var OuterCountablySubadditive = outerCountablySubadditiveThm{family.Add(registry.ProofEntry{
	Name: "OuterCountablySubadditive",
	Key:  "prop_899590eb6d799584",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀a:(num → set(A)).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"positive_functional(T, L)",
		},
		Conclusion: "radon_outer(T, L, ⋃image(a, 𝕌)) ≤ extended_series(λn:num. radon_outer(T, L, a(n)))",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		metrizable, locallyCompact, functional Fact,
		a *Arrow[Nat, Set[A]],
	) {
		top := arg.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metrizable, metric_space.MetrizableTopology))
		measures := arg.TermAs[Fun[Nat, extended_nonneg_real.ExtendedNonnegReal]](
			"λn:num. radon_outer(T, L, a(n))")
		approximations := arg.Have(
			"for every e > 0 the outer measure of the union is at most the sum plus e",
			Statement{
				Binders:    "∀e:real.",
				Hypotheses: []string{"&0 < e"},
				Conclusion: "radon_outer(T, L, ⋃image(a, 𝕌)) ≤ " +
					"extended_series(λn:num. radon_outer(T, L, a(n))) + extended_of_real(e)",
			},
			Derive(func(ep *Argument) {
				e := ep.FixAs[Real]("e")
				ePositive := ep.Assume()
				finite := ep.Unless(
					ep.Term("extended_series(λn:num. radon_outer(T, L, a(n))) = extended_infinity"),
					"an infinite sum bounds everything",
					Given(func(c *Argument, infinite Fact) {
						c.Show(
							"the sum plus e is ∞",
							By(Normalized, infinite, extended_nonneg_real.AddEqInfinity, extended_nonneg_real.LeInfinity))
					}))
				near := ep.Have(
					"each a(n) lies in an open U whose mass is within e/2^(n+1) of the outer measure of a(n)",
					"∀n:num. ∃U:set(A). "+
						"    U ∈ T ∧ a(n) ⊆ U ∧ «mass»(U) ≤ radon_outer(T, L, a(n)) + extended_of_real(e / &2 ^ (n + 1))",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						piece := c.TermAs[Real]("e / &2 ^ (n + 1)")
						piecePositive := c.Have(
							"e/2^(n+1) is positive",
							"&0 < e / &2 ^ (n + 1)",
							ByArith(ePositive, real_pow.PowPos.At(c.TermAs[Real]("&2"), c.TermAs[Nat]("n + 1"))))
						masses := c.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]](
							"{«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ a(n) ⊆ U}")
						_, nearInfimum := c.ObtainAs[extended_nonneg_real.ExtendedNonnegReal](
							"the outer measure of a(n), a term of the finite sum, is the "+
								"finite infimum of these masses, so one lies within e/2^(n+1) of it",
							"∃y:extended_nonneg_real. "+
								"    y ∈ {«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ a(n) ⊆ U} ∧ "+
								"    y ≤ radon_outer(T, L, a(n)) + extended_of_real(e / &2 ^ (n + 1))",
							By(
								GroupPremises(finite, extended_nonneg_real.SeriesTermFinite.At(measures, n)),
								piecePositive,
								RadonOuterDef.At(T, L, c.TermAs[Set[A]]("a(n)")),
								extended_nonneg_real.InfApproxWithin.At(masses, piece)))
						parts := c.Conjuncts(
							nearInfimum,
							"y is the mass of an open set around a(n)",
							"y lies within e/2^(n+1) of the outer measure")
						U, around := c.UnpackAs[Set[A]](parts[0], "U")
						c.Take(U)
						c.Show(
							"that open set is U",
							By(around, parts[1]))
					}))
				_, chosen := ep.ObtainAs[Fun[Nat, Set[A]]](
					"choose such an open set U(n) for every n",
					"∃U:(num → set(A)). ∀n:num. "+
						"    U(n) ∈ T ∧ "+
						"    a(n) ⊆ U(n) ∧ "+
						"    «mass»(U(n)) ≤ radon_outer(T, L, a(n)) + extended_of_real(e / &2 ^ (n + 1))",
					By(near))
				openSequence := ep.Have(
					"the U(n) are open",
					"∀n:num. U(n) ∈ T",
					By(chosen))
				openFamily := ep.Have(
					"so they are an open family",
					"image(U, 𝕌) ⊆ T",
					BySets(openSequence))
				unionOpen := ep.Have(
					"and their union is open",
					"⋃image(U, 𝕌) ∈ T",
					By(top, openFamily, topological_space.UnionsOpen))
				inside := ep.Have(
					"it holds the union of the a(n)",
					"⋃image(a, 𝕌) ⊆ ⋃image(U, 𝕌)",
					BySets(chosen))
				atMost := ep.Have(
					"so the outer measure of the union of the a(n) is at most its mass",
					"radon_outer(T, L, ⋃image(a, 𝕌)) ≤ «mass»(⋃image(U, 𝕌))",
					By(unionOpen, inside, OuterBelowOpenMass))
				subadditive := ep.Have(
					"which is at most the sum of the masses of the U(n)",
					"«mass»(⋃image(U, 𝕌)) ≤ extended_series(λn:num. «mass»(U(n)))",
					By(
						metrizable,
						locallyCompact,
						functional,
						openSequence,
						OpenMassCountablySubadditive.At(T, L, ep.TermAs[Fun[Nat, Set[A]]]("U"))))
				termwise := ep.Have(
					"each mass lies below the outer measure of a(n) plus e/2^(n+1)",
					"extended_series(λn:num. «mass»(U(n))) ≤ "+
						"extended_series(λn:num. radon_outer(T, L, a(n)) + extended_of_real(e / &2 ^ (n + 1)))",
					By(extended_nonneg_real.SeriesMono, chosen))
				chain := ep.Have(
					"so the outer measure of the union lies below that series",
					"radon_outer(T, L, ⋃image(a, 𝕌)) ≤ "+
						"extended_series(λn:num. radon_outer(T, L, a(n)) + extended_of_real(e / &2 ^ (n + 1)))",
					By(atMost, subadditive, termwise, extended_nonneg_real.LeTrans))
				ep.Show(
					"and that series is the sum plus Σ e/2^(n+1), which is e",
					By(
						chain,
						ePositive,
						extended_nonneg_real.SeriesAdd.At(
							measures,
							ep.TermAs[Fun[Nat, extended_nonneg_real.ExtendedNonnegReal]](
								"λn:num. extended_of_real(e / &2 ^ (n + 1))")),
						extended_nonneg_real.SeriesGeometric.At(e),
						real_order_ring.LessEqOfLessThan))
			}))
		arg.Show(
			"so it is at most the sum itself",
			By(extended_nonneg_real.LeOfLeAddPositive, approximations))
	}),
})}

// OuterApartSuperadditive — the outer measures of two sets at positive
// distance r add to at most the outer measure of their union. Their
// r/2-neighbourhoods are open and disjoint. For an open set W around the
// union, the parts of W within r/2 of B and of C are disjoint open sets
// around B and around C; the mass is additive on them, and their union
// lies in W, so the two outer measures add to at most the mass of W.
var OuterApartSuperadditive = outerApartSuperadditiveThm{family.Add(registry.ProofEntry{
	Name: "OuterApartSuperadditive",
	Key:  "prop_a8abd81292f7d142",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀d:(A → A → real). ∀B C:set(A). ∀r:real.",
		Hypotheses: []string{
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"metric_space(⋃T, d)",
			"T = metric_topology(⋃T, d)",
			"B ⊆ ⋃T",
			"C ⊆ ⋃T",
			"&0 < r",
			"∀x y:A. x ∈ B ∧ y ∈ C ⇒ r ≤ d(x, y)",
		},
		Conclusion: "radon_outer(T, L, B) + radon_outer(T, L, C) ≤ radon_outer(T, L, B ∪ C)",
		Abbrev: Abbrev{
			{Name: "neighbourhood", Text: "λS:set(A). λρ:real. {x:A | ∃b:A. b ∈ S ∧ x ∈ ball(⋃T, d, b, ρ)}"},
		},
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		d *Arrow2[A, A, Real],
		locallyCompact, functional, metric, metricTopology Fact,
		B, C *Expr[Set[A]],
		r *Expr[Real],
		spaceB, spaceC, radius, distant Fact,
	) {
		top := arg.Have(
			"the topology of the metric d is a topology",
			"is_topology(T)",
			By(metricTopology, metric_space.MetricTopology))
		metrizable := arg.Have(
			"and T is metrizable, the topology of d on ⋃T",
			"metrizable_space(T)",
			By(metric, metricTopology, metric_space.MetrizableSpaceDef))
		half := arg.Have(
			"r/2 is positive",
			"&0 < r / &2",
			ByArith(radius))
		ballsOpen := arg.Have(
			"a ball about a point of the space is open",
			"∀x:A. x ∈ ⋃T ⇒ ball(⋃T, d, x, r / &2) ∈ T",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inSpace := b.Assume()
				b.Show(
					"T is the topology of the metric d",
					By(
						inSpace,
						metricTopology,
						metric_space.BallOpen.Read(metric).AsFact().At(x, b.TermAs[Real]("r / &2"))))
			}))
		neighbourhoodOpen := arg.Have(
			"so the r/2-neighbourhood of a set of points of the space is open",
			"∀S:set(A). S ⊆ ⋃T ⇒ «neighbourhood»(S, r / &2) ∈ T",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("S")
				inSpace := b.Assume()
				balls := b.Have(
					"the balls of radius r/2 about its points are open",
					"image(λb:A. ball(⋃T, d, b, r / &2), S) ⊆ T",
					BySets(inSpace, ballsOpen))
				union := b.Have(
					"and the neighbourhood is their union",
					"«neighbourhood»(S, r / &2) = ⋃image(λb:A. ball(⋃T, d, b, r / &2), S)",
					BySets())
				b.Show(
					"so it is open",
					union.Rw(),
					By(top, balls, topological_space.UnionsOpen))
			}))
		neighbourhoodHolds := arg.Have(
			"and it holds the set, each point lying in the ball about itself",
			"∀S:set(A). S ⊆ ⋃T ⇒ S ⊆ «neighbourhood»(S, r / &2)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("S")
				inSpace := b.Assume()
				each := b.Have(
					"each point of S lies in the ball about itself",
					"∀x:A. x ∈ S ⇒ x ∈ ball(⋃T, d, x, r / &2)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inS := c.Assume()
						centre := c.Have(
							"x lies in the space",
							"x ∈ ⋃T",
							BySets(inS, inSpace))
						c.Show(
							"the centre of a ball of positive radius lies in it",
							By(centre, half, metric_space.CentreInBall.Read(metric).AsFact().At(x, c.TermAs[Real]("r / &2"))))
					}))
				b.Show(
					"so S lies in the neighbourhood",
					BySets(each))
			}))
		farApart := arg.Have(
			"no point lies in both neighbourhoods",
			"∀x:A. x ∈ «neighbourhood»(B, r / &2) ⇒ x ∉ «neighbourhood»(C, r / &2)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inB := b.Assume()
				p, nearP := b.ObtainAs[A](
					"x lies in the ball about a point p of B",
					"∃p:A. p ∈ B ∧ x ∈ ball(⋃T, d, p, r / &2)",
					BySets(inB))
				inC := b.SupposeNot()
				q, nearQ := b.ObtainAs[A](
					"suppose it also lies in the ball about a point q of C",
					"∃q:A. q ∈ C ∧ x ∈ ball(⋃T, d, q, r / &2)",
					BySets(inC))
				aboutP := b.Conjuncts(
					nearP,
					"p lies in B",
					"x lies in the ball about p")
				aboutQ := b.Conjuncts(
					nearQ,
					"q lies in C",
					"x lies in the ball about q")
				distanceP := b.Have(
					"x is a point of the space within r/2 of p",
					"x ∈ ⋃T ∧ d(p, x) < r / &2",
					BySets(aboutP[1], metric_space.BallDef))
				distanceQ := b.Have(
					"and within r/2 of q",
					"d(q, x) < r / &2",
					BySets(aboutQ[1], metric_space.BallDef))
				inSpace := b.Have(
					"p, x and q lie in the space",
					"p ∈ ⋃T ∧ x ∈ ⋃T ∧ q ∈ ⋃T",
					BySets(aboutP[0], aboutQ[0], spaceB, spaceC, distanceP))
				b.Show(
					"then d(p, q) ≤ d(p, x) + d(x, q) < r, while r ≤ d(p, q)",
					ByArith(
						aboutP[0],
						aboutQ[0],
						distant.At(p, q),
						distanceP,
						distanceQ,
						inSpace,
						metric_space.DistTriangle.Read(metric).AsFact().At(p, x, q),
						metric_space.DistSym.Read(metric).AsFact().At(x, q)))
			}))
		lower := arg.Have(
			"the sum of the outer measures lies below the mass of every open set around B ∪ C",
			"∀W:set(A). W ∈ T ∧ B ∪ C ⊆ W ⇒ radon_outer(T, L, B) + radon_outer(T, L, C) ≤ «mass»(W)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("W")
				around := b.Conjuncts(
					b.Assume(),
					"W is open",
					"W holds B ∪ C")
				pieceB := b.TermAs[Set[A]]("W ∩ «neighbourhood»(B, r / &2)")
				pieceC := b.TermAs[Set[A]]("W ∩ «neighbourhood»(C, r / &2)")
				openB := b.Have(
					"the part of W within r/2 of B is open",
					"W ∩ «neighbourhood»(B, r / &2) ∈ T",
					By(top, around[0], GroupPremises(spaceB, neighbourhoodOpen.At(B)), topological_space.InterOpen))
				openC := b.Have(
					"so is the part within r/2 of C",
					"W ∩ «neighbourhood»(C, r / &2) ∈ T",
					By(top, around[0], GroupPremises(spaceC, neighbourhoodOpen.At(C)), topological_space.InterOpen))
				holdsB := b.Have(
					"the first part holds B",
					"B ⊆ W ∩ «neighbourhood»(B, r / &2)",
					BySets(around[1], GroupPremises(spaceB, neighbourhoodHolds.At(B))))
				holdsC := b.Have(
					"and the second holds C",
					"C ⊆ W ∩ «neighbourhood»(C, r / &2)",
					BySets(around[1], GroupPremises(spaceC, neighbourhoodHolds.At(C))))
				outerB := b.Have(
					"so the outer measure of B lies below the mass of the first part",
					"radon_outer(T, L, B) ≤ «mass»(W ∩ «neighbourhood»(B, r / &2))",
					By(openB, holdsB, OuterBelowOpenMass))
				outerC := b.Have(
					"and the outer measure of C below the mass of the second",
					"radon_outer(T, L, C) ≤ «mass»(W ∩ «neighbourhood»(C, r / &2))",
					By(openC, holdsC, OuterBelowOpenMass))
				disjointPieces := b.Have(
					"the two parts are disjoint",
					"(W ∩ «neighbourhood»(B, r / &2)) ∩ (W ∩ «neighbourhood»(C, r / &2)) = ∅",
					Derive(func(c *Argument) {
						x, inBoth := c.ObtainAs[A](
							"otherwise a point x lies in both",
							"∃x:A. x ∈ (W ∩ «neighbourhood»(B, r / &2)) ∩ (W ∩ «neighbourhood»(C, r / &2))",
							By(c.SupposeNot(), set_basic.MemberNotEmpty))
						inB := c.Have(
							"x lies in the neighbourhood of B",
							"x ∈ «neighbourhood»(B, r / &2)",
							BySets(inBoth))
						inC := c.Have(
							"and in that of C",
							"x ∈ «neighbourhood»(C, r / &2)",
							BySets(inBoth))
						c.Show(
							"which no point does",
							By(inC, GroupPremises(inB, farApart.At(x))))
					}))
				split := b.Have(
					"so the mass of their union is the sum of their masses",
					"«mass»((W ∩ «neighbourhood»(B, r / &2)) ∪ (W ∩ «neighbourhood»(C, r / &2))) = "+
						"«mass»(W ∩ «neighbourhood»(B, r / &2)) + «mass»(W ∩ «neighbourhood»(C, r / &2))",
					By(
						metrizable,
						locallyCompact,
						functional,
						openB,
						openC,
						disjointPieces,
						OpenMassAdditive.At(T, L, pieceB, pieceC)))
				piecesInW := b.Have(
					"their union lies in W",
					"(W ∩ «neighbourhood»(B, r / &2)) ∪ (W ∩ «neighbourhood»(C, r / &2)) ⊆ W",
					BySets())
				inW := b.Have(
					"so its mass is at most that of W",
					"«mass»((W ∩ «neighbourhood»(B, r / &2)) ∪ (W ∩ «neighbourhood»(C, r / &2))) ≤ «mass»(W)",
					By(piecesInW, MassMono))
				sum := b.Have(
					"so the two outer measures add to at most the mass of the union of the parts",
					"radon_outer(T, L, B) + radon_outer(T, L, C) ≤ "+
						"«mass»((W ∩ «neighbourhood»(B, r / &2)) ∪ (W ∩ «neighbourhood»(C, r / &2)))",
					split.Rw(),
					By(
						outerB,
						outerC,
						extended_nonneg_real.AddLeAdd.At(
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, B)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(W ∩ «neighbourhood»(B, r / &2))"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("«mass»(W ∩ «neighbourhood»(C, r / &2))"))))
				b.Show(
					"which lies below «mass»(W)",
					By(sum, inW, extended_nonneg_real.LeTrans))
			}))
		arg.Show(
			"so the sum lies below their infimum, the outer measure of B ∪ C",
			By(GroupPremises(
				lower,
				OuterAboveLowerBound.At(T, L,
					arg.TermAs[Set[A]]("B ∪ C"),
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal](
						"radon_outer(T, L, B) + radon_outer(T, L, C)")))))
	}),
})}

// PositiveOuterMeasure — a positive functional on the test functions of a
// locally compact metric space defines an outer measure, additive on sets
// at positive distance. The outer measure of a set is the infimum of the
// masses of the open sets around it. It vanishes on ∅, every test
// subordinate to ∅ being zero; it grows with the set, every open set
// around the larger lying around the smaller; and it is countably
// subadditive by OuterCountablySubadditive. On two sets at positive
// distance it is subadditive, being an outer measure, and superadditive by
// OuterApartSuperadditive.
var PositiveOuterMeasure = positiveOuterMeasureThm{family.Add(registry.ProofEntry{
	Name: "PositiveOuterMeasure",
	Key:  "prop_d183e59537939f3f",
	Reading: "A positive functional on compactly supported continuous functions " +
		"defines a metric outer measure. The metric d enters only to state the " +
		"additivity at positive distance, for sets of the space ⋃T: off ⋃T no open " +
		"set holds a set, and radon_outer is ∞ there, the infimum of nothing.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀d:(A → A → real).",
		Hypotheses: []string{
			"locally_compact_space(T)",
			"positive_functional(T, L)",
			"metric_space(⋃T, d)",
			"T = metric_topology(⋃T, d)",
		},
		Conclusion: "outer_measure_on(⋃T, radon_outer(T, L)) ∧ " +
			"(∀B C:set(A). ∀r:real. " +
			"    B ⊆ ⋃T ∧ C ⊆ ⋃T ∧ &0 < r ∧ (∀x y:A. x ∈ B ∧ y ∈ C ⇒ r ≤ d(x, y)) ⇒ " +
			"    radon_outer(T, L, B ∪ C) = radon_outer(T, L, B) + radon_outer(T, L, C))",
	}, func(
		arg *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		d *Arrow2[A, A, Real],
		locallyCompact, functional, metric, metricTopology Fact,
	) {
		top := arg.Have(
			"the topology of the metric d is a topology",
			"is_topology(T)",
			By(metricTopology, metric_space.MetricTopology))
		metrizable := arg.Have(
			"and T is metrizable, the topology of d on ⋃T",
			"metrizable_space(T)",
			By(metric, metricTopology, metric_space.MetrizableSpaceDef))
		zeroValue := arg.Have(
			"L vanishes at a test subordinate to ∅, which is zero everywhere",
			"∀f:(A → real). «subordinate»(∅, f) ⇒ L(f) = &0",
			Derive(func(b *Argument) {
				f := b.FixAs[Fun[A, Real]]("f")
				parts := b.Conjuncts(
					b.Assume(),
					"f is a test",
					"its support is empty",
					"f takes values in [0, 1]")
				zero := b.Have(
					"f is zero everywhere, its nonzero set lying in its support",
					"∀x:A. f(x) = &0",
					BySets(parts[1], topological_space.SubsetClosure.At(T, b.TermAs[Set[A]]("{x:A | f(x) ≠ &0}"))))
				twice := b.Have(
					"so f is twice itself at every point",
					"∀x:A. f(x) = f(x) + f(x)",
					b.ForEach(func(x *Expr[A]) Action { return ByArith(zero.At(x)) }))
				doubled := b.Have(
					"and f = f + f",
					"f = (λx:A. f(x) + f(x))",
					By(twice))
				b.Show(
					"so L(f) = L(f) + L(f), and L(f) = 0",
					ByArith(
						doubled,
						functional,
						parts[0],
						At(PositiveFunctionalLinear, T, L, f, f, b.TermAs[Real]("&1"))))
			}))
		massEmpty := arg.Have(
			"so the mass of ∅ is at most 0",
			"«mass»(∅) ≤ &0",
			Derive(func(b *Argument) {
				each := b.Have(
					"every value at a test subordinate to ∅ is the embedded 0",
					"∀y:extended_nonneg_real. y ∈ «values»(∅) ⇒ y ≤ &0",
					Derive(func(c *Argument) {
						c.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
						_, value := c.UnpackAs[Fun[A, Real]](c.Assume(), "f")
						c.Show(
							"y is the value at a test f subordinate to ∅, where L vanishes",
							By(
								value,
								zeroValue,
								extended_nonneg_real.OfRealNeg.At(c.TermAs[Real]("&0")),
								extended_nonneg_real.LeRefl))
					}))
				b.Show(
					"so is their supremum",
					By(each, extended_nonneg_real.SupLeast))
			}))
		emptyOpen := arg.Have(
			"∅ is open",
			"∅ ∈ T",
			By(top, topological_space.EmptyOpen))
		emptyAtMost := arg.Have(
			"∅ lies in the open set ∅, so its outer measure is at most the mass of ∅, which is 0",
			"radon_outer(T, L, ∅) ≤ &0",
			By(emptyOpen, set_order.EmptySubset, OuterBelowOpenMass, massEmpty, extended_nonneg_real.LeTrans))
		empty := arg.Have(
			"the empty set has outer measure 0",
			"radon_outer(T, L, ∅) = &0",
			By(emptyAtMost, extended_nonneg_real.ZeroLe, extended_nonneg_real.LeAntisym))
		monotone := arg.Have(
			"a larger set has a larger outer measure, every open set around it lying around the smaller",
			"∀s t:set(A). s ⊆ t ⇒ radon_outer(T, L, s) ≤ radon_outer(T, L, t)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("s")
				b.FixAs[Set[A]]("t")
				smaller := b.Assume()
				masses := b.Have(
					"the masses of the open sets around t are among the masses of the open sets around s",
					Statement{
						Binders: "∀y:extended_nonneg_real.",
						Hypotheses: []string{
							"y ∈ {«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ t ⊆ U}",
						},
						Conclusion: "y ∈ {«mass»(U):extended_nonneg_real | U:set(A) | U ∈ T ∧ s ⊆ U}",
					},
					b.ForEach(func(y *Expr[extended_nonneg_real.ExtendedNonnegReal]) Action {
						return By(smaller, set_order.SubsetTrans)
					}))
				b.Show(
					"so the infimum of the first lies above the infimum of the second",
					Unfold(RadonOuterDef),
					By(masses, set_basic.SubsetDef, extended_nonneg_real.InfAntitone))
			}))
		outer := arg.Have(
			"the three properties make radon_outer(T, L) an outer measure on the space",
			"outer_measure_on(⋃T, radon_outer(T, L))",
			By(
				empty,
				monotone,
				metrizable,
				locallyCompact,
				functional,
				At(OuterCountablySubadditive, T, L),
				outer_measure.OuterMeasureOn))
		metricAdditive := arg.Have(
			"sets at positive distance have additive outer measure",
			Statement{
				Binders: "∀B C:set(A). ∀r:real.",
				Hypotheses: []string{
					"B ⊆ ⋃T",
					"C ⊆ ⋃T",
					"&0 < r",
					"∀x y:A. x ∈ B ∧ y ∈ C ⇒ r ≤ d(x, y)",
				},
				Conclusion: "radon_outer(T, L, B ∪ C) = radon_outer(T, L, B) + radon_outer(T, L, C)",
			},
			Derive(func(b *Argument) {
				B := b.FixAs[Set[A]]("B")
				C := b.FixAs[Set[A]]("C")
				r := b.FixAs[Real]("r")
				facts := b.Conjuncts(
					b.Assume(),
					"B lies in the space",
					"C lies in the space",
					"r is positive",
					"points of B and of C lie at distance at least r")
				upper := b.Have(
					"the outer measure is subadditive",
					"radon_outer(T, L, B ∪ C) ≤ radon_outer(T, L, B) + radon_outer(T, L, C)",
					By(facts[0], facts[1], outer_measure.Subadditive.Read(outer).At(B, C)))
				below := b.Have(
					"the sum is at most the outer measure of the union, the two sets lying apart",
					"radon_outer(T, L, B) + radon_outer(T, L, C) ≤ radon_outer(T, L, B ∪ C)",
					By(
						locallyCompact,
						functional,
						metric,
						metricTopology,
						facts[0],
						facts[1],
						facts[2],
						facts[3],
						OuterApartSuperadditive.At(T, L, d, B, C, r)))
				b.Show(
					"the two bounds meet",
					By(upper, below, extended_nonneg_real.LeAntisym))
			}))
		arg.Show(
			"the outer measure, and its additivity at positive distance",
			By(outer, metricAdditive))
	}),
})}

// TestBelowOuter — the value of L at a test with values in [0, 1] that
// vanishes off a closed set C is at most the outer measure of C: the
// support of the test lies in C, so the test is subordinate to every open
// set around C and its value lies below the mass of each.
var TestBelowOuter = testBelowOuterThm{family.Add(registry.ProofEntry{
	Name: "TestBelowOuter",
	Key:  "prop_925ce64ab3a45fa",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀C:set(A). ∀h:(A → real).",
		Hypotheses: []string{
			"closed_in(T, C)",
			"h ∈ radon_tests(T)",
			"∀x:A. &0 ≤ h(x) ∧ h(x) ≤ &1",
			"∀x:A. x ∉ C ⇒ h(x) = &0",
		},
		Conclusion: "extended_of_real(L(h)) ≤ radon_outer(T, L, C)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		C *Expr[Set[A]],
		h *Arrow[A, Real],
		closed, test, bounded, vanishes Fact,
	) {
		nonzero := a.Have(
			"h is nonzero only on C",
			"{x:A | h(x) ≠ &0} ⊆ C",
			BySets(vanishes))
		inside := a.Have(
			"so its support, the closure of that set, lies in the closed set C",
			"«support»(h) ⊆ C",
			By(closed, nonzero, topological_space.ClosureMinimal))
		below := a.Have(
			"L(h) lies below the mass of each open set around C",
			"∀U:set(A). U ∈ T ∧ C ⊆ U ⇒ extended_of_real(L(h)) ≤ «mass»(U)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("U")
				around := b.Assume()
				inU := b.Have(
					"the support of h lies in U",
					"«support»(h) ⊆ U",
					BySets(inside, around))
				b.Show(
					"h is subordinate to U",
					By(test, bounded, inU, MassUpper))
			}))
		a.Show(
			"so it lies below their infimum, the outer measure of C",
			By(below, OuterAboveLowerBound))
	}),
})}

// OuterBelowTest — the outer measure of a set C of the space is at most
// L(h) for a nonnegative test h that is at least 1 on C. For 0 < c < 1 the
// set V where h exceeds c is open and holds C, and a test φ subordinate to
// V has c·φ ≤ h, so c·L(φ) ≤ L(h): the mass of V, and with it the outer
// measure of C, is at most L(h)/c. As c tends to 1 the bound is L(h).
var OuterBelowTest = outerBelowTestThm{family.Add(registry.ProofEntry{
	Name: "OuterBelowTest",
	Key:  "prop_f30d83648e0dd353",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀L:((A → real) → real). ∀C:set(A). ∀h:(A → real).",
		Hypotheses: []string{
			"is_topology(T)",
			"positive_functional(T, L)",
			"h ∈ radon_tests(T)",
			"∀x:A. &0 ≤ h(x)",
			"C ⊆ ⋃T",
			"∀x:A. x ∈ C ⇒ &1 ≤ h(x)",
		},
		Conclusion: "radon_outer(T, L, C) ≤ extended_of_real(L(h))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		L *Arrow[Fun[A, Real], Real],
		C *Expr[Set[A]],
		h *Arrow[A, Real],
		top, functional, test, nonnegative, inSpace, atLeastOne Fact,
	) {
		hParts := a.Conjuncts(
			a.Unfolded(test, RadonTestsDef),
			"h is continuous",
			"h vanishes off a compact set")
		rays := a.Have(
			"the points where h lies below a level, or above it, form open sets",
			"∀t:real. {x:A | x ∈ ⋃T ∧ h(x) < t} ∈ T ∧ {x:A | x ∈ ⋃T ∧ t < h(x)} ∈ T",
			By(Normalized, top, hParts[0], real_valued.ContinuousIntoRealIff.At(T, h)))
		scaled := a.Have(
			"for 0 < c < 1, c times the outer measure of C is at most L(h)",
			"∀c:real. &0 < c ∧ c < &1 ⇒ extended_of_real(c) * radon_outer(T, L, C) ≤ extended_of_real(L(h))",
			Derive(func(b *Argument) {
				c := b.FixAs[Real]("c")
				between := b.Assume()
				V, vDef := b.LetAs[Set[A]]("V", "{x:A | x ∈ ⋃T ∧ c < h(x)}")
				openV := b.Have(
					"V is open",
					"V ∈ T",
					vDef.Rw(),
					By(rays.At(c)))
				above := b.Have(
					"h exceeds c on C",
					"∀x:A. x ∈ C ⇒ c < h(x)",
					Derive(func(d *Argument) {
						x := d.FixAs[A]("x")
						inC := d.Assume()
						d.Show(
							"h is at least 1 there",
							ByArith(between, GroupPremises(inC, atLeastOne.At(x))))
					}))
				inV := b.Have(
					"so C lies in V",
					"C ⊆ V",
					vDef.Rw(),
					BySets(above, inSpace))
				below := b.Have(
					"L(h)/c bounds the values at the tests subordinate to V",
					"∀y:extended_nonneg_real. y ∈ «values»(V) ⇒ y ≤ extended_of_real(L(h) / c)",
					Derive(func(d *Argument) {
						d.FixAs[extended_nonneg_real.ExtendedNonnegReal]("y")
						phi, value := d.UnpackAs[Fun[A, Real]](d.Assume(), "φ")
						phiParts := d.Conjuncts(
							value,
							"φ is a test",
							"the support of φ lies in V",
							"φ takes values in [0, 1]",
							"y is L(φ)")
						off := d.Have(
							"φ vanishes off its support",
							"∀x:A. x ∉ «support»(φ) ⇒ φ(x) = &0",
							BySets(topological_space.SubsetClosure.At(T, d.TermAs[Set[A]]("{x:A | φ(x) ≠ &0}"))))
						either := d.Have(
							"at each point φ vanishes or h exceeds c",
							"∀x:A. φ(x) = &0 ∨ c < h(x)",
							BySets(off, vDef, phiParts[1]))
						dominated := d.Have(
							"so c·φ ≤ h",
							"∀x:A. &0 ≤ -c * φ(x) + h(x)",
							d.ForEach(func(x *Expr[A]) Action {
								return ByArith(either.At(x), phiParts[2].At(x), nonnegative.At(x), between)
							}))
						minusC := d.TermAs[Real]("-c")
						difference := d.Have(
							"h − c·φ is a test",
							"(λx:A. -c * φ(x) + h(x)) ∈ radon_tests(T)",
							By(top, phiParts[0], test, At(TestCombination, T, phi, h, minusC)))
						quotient := d.Have(
							"L being linear and positive, c·L(φ) ≤ L(h)",
							"L(φ) ≤ L(h) / c",
							ByArith(
								between,
								functional,
								phiParts[0],
								test,
								At(PositiveFunctionalLinear, T, L, phi, h, minusC),
								GroupPremises(
									functional,
									difference,
									dominated,
									At(PositiveFunctionalNonneg, T, L, d.TermAs[Fun[A, Real]]("λx:A. -c * φ(x) + h(x)")))))
						d.Show(
							"so y = L(φ) is at most L(h)/c",
							phiParts[3].Rw(),
							By(GroupPremises(
								quotient,
								extended_nonneg_real.OfRealMono.At(d.TermAs[Real]("L(φ)"), d.TermAs[Real]("L(h) / c")))))
					}))
				outer := b.Have(
					"so the outer measure of C, at most the mass of V, is at most L(h)/c",
					"radon_outer(T, L, C) ≤ extended_of_real(L(h) / c)",
					By(
						GroupPremises(openV, inV, OuterBelowOpenMass.At(T, L, C, V)),
						GroupPremises(below, extended_nonneg_real.SupLeast.At(
							b.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]]("«values»(V)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(h) / c)"))),
						extended_nonneg_real.LeTrans))
				nonnegativeC := b.Have(
					"c is nonnegative",
					"&0 ≤ c",
					ByArith(between))
				cancel := b.Have(
					"c·(L(h)/c) = L(h)",
					"c * (L(h) / c) = L(h)",
					ByArith(between))
				quotientC := b.TermAs[Real]("L(h) / c")
				b.Show(
					"multiplying by c",
					By(
						outer,
						cancel,
						extended_nonneg_real.MulLeMono.At(
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("radon_outer(T, L, C)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(L(h) / c)"),
							b.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(c)")),
						GroupPremises(nonnegativeC, extended_nonneg_real.OfRealMul.At(c, quotientC))))
			}))
		a.Show(
			"letting c tend to 1",
			By(scaled, extended_nonneg_real.LeOfScaledLe))
	}),
})}
