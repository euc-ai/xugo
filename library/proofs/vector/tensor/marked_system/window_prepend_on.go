package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowPrependOn puts m coordinate readings in front of the legs of T.
// The original legs still distinguish all assignments, even when some
// of the additional coordinates are in the zero padding.
var WindowPrependOn = windowPrependOnThm{family.Add(registry.ProofEntry{
	Name: "WindowPrependOn",
	Key:  "prop_10422a1e5b9e1a32",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀Θ:set(real). ∀T:window_test. ∀m:num. ∀h:real.",
		Hypotheses: []string{
			"∀i:num. " +
				"    i < T.arity ⇒ " +
				"    finite(T.alphabet(i)) ∧ " +
				"    T.alphabet(i) ≠ ∅ ∧ " +
				"    fst(T.sector(i)) < snd(T.sector(i)) ∧ " +
				"    fst(T.sector(i)) ∈ Θ ∧ " +
				"    snd(T.sector(i)) ∈ Θ",
			"∀j:num. j < T.legs ⇒ T.site(j) ∈ vec_plane",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(window_test_body(E, T)) ∧ " +
				"    y ∈ cone_assignments(window_test_body(E, T)) ∧ " +
				"    (∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)) ⇒ " +
				"    x = y",
		},
		Conclusion: "∃P:window_test. " +
			"    window_test_on(E, Θ, P) ∧ " +
			"    P.arity = T.arity ∧ " +
			"    P.alphabet = T.alphabet ∧ " +
			"    P.sector = T.sector ∧ " +
			"    P.legs = m + T.legs ∧ " +
			"    P.tapped = «read» ∧ " +
			"    P.site = «sites» ∧ " +
			"    P.masks = 0 ∧ " +
			"    P.windows = 0",
		Abbrev: Abbrev{
			{Name: "read", Text: "λj:num. COND(j < m, λy:(num → num). y(j), T.tapped(j - m))"},
			{Name: "sites", Text: "λj:num. COND(j < m, depth_site(h), T.site(j - m))"},
			{Name: "longer", Text: "window_test_of(T.arity, " +
				"    T.alphabet, " +
				"    T.sector, " +
				"    m + T.legs, " +
				"    «read», " +
				"    «sites», " +
				"    0, " +
				"    T.mask_leg, " +
				"    T.mask_group, " +
				"    T.mask_type, " +
				"    T.mask_across, " +
				"    T.mask_top, " +
				"    0, " +
				"    T.window_leg, " +
				"    T.number, " +
				"    T.denominator, " +
				"    T.window_type, " +
				"    T.window_across, " +
				"    T.band, " +
				"    T.top)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		m *Expr[Nat],
		h *Expr[Real],
		variables, sites, separate Fact,
	) {

		a.Take(a.TermAs[WindowTest]("«longer»"))
		valid := a.Have(
			"The longer test is admissible",
			"window_test_on(E, Θ, «longer»)",
			Unfold(window_product_formula.WindowTestOnDef),
			SplitConjAll(
				Case(
					"All variables retain their alphabets and sectors",
					By(variables)),
				Case(
					"The new sites are vertical, and the original sites stay in the plane",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						leg := b.Assume()
						location := b.Have(
							"Split between the new legs and the original legs",
							"j < m ∨ j - m < T.legs",
							ByArith(leg))
						b.Show(
							"Read the original index after subtracting m",
							By(location, plane_sector.DepthSiteInPlane.At(h), sites.At(b.TermAs[Nat]("j - m"))))
					})),
				Case(
					"The original legs still distinguish the assignments",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						facts := b.Conjuncts(
							b.Assume(),
							"First assignment",
							"Second assignment",
							"Agreement on all legs")
						same := b.Have(
							"Every old reading occurs after the m extra legs",
							"∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								leg := c.Assume()
								c.Do(ByArith(leg, facts[2].At(c.TermAs[Nat]("m + j"))))
							}))
						assign := b.Have(
							"Adding legs leaves the assignments unchanged",
							"cone_assignments(window_test_body(E, «longer»)) = cone_assignments(window_test_body(E, T))",
							Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
							TrivialNormalized())
						b.Show(
							"Use separation by the original readings",
							By(facts[0], facts[1], assign, same, separate.At(x, y)))
					})),
				Case(
					"There are no masks",
					By(nat_order.LessThanZeroClause)),
				Case(
					"There are no windows",
					By(nat_order.LessThanZeroClause))))
		a.Show(
			"The record has the prescribed fields",
			By(valid))
	}),
})}
