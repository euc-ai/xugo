package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowDigitContext makes a digit test at the origin a context in the limit.
// Each active letter is determined by its own list of legs, and the remaining
// coordinates of every assignment are zero.
var WindowDigitContext = windowDigitContextThm{family.Add(registry.ProofEntry{
	Name: "WindowDigitContext",
	Key:  "prop_9e5d931dd3977c3f",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀a:num. " +
			"∀S:(num → prod(real, real)). " +
			"∀B:(num → group_ops(num)). " +
			"∀R:window_test. " +
			"∀r:(num → num). " +
			"∀v:(num → num → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀l:num. l < a ⇒ abelian_group_on(B(l)) ∧ finite(B(l).carrier) ∧ fst(S(l)) < snd(S(l))",
			"R.arity = a",
			"R.alphabet = λl:num. B(l).carrier",
			"R.sector = S",
			"R.site = λj:num. depth_site(&0)",
			"R.masks = 0",
			"R.windows = 0",
			"∀j:num. j < R.legs ⇒ r(j) < a ∧ R.tapped(j) = λx:(num → num). v(j, x(r(j)))",
			"∀l:num. " +
				"    l < a ⇒ " +
				"    ∃m:num. ∃w:(num → num). " +
				"        (∀j:num. j < m ⇒ w(j) < R.legs ∧ r(w(j)) = l) ∧ " +
				"        (∀u b:num. " +
				"            u ∈ B(l).carrier ∧ b ∈ B(l).carrier ∧ (∀j:num. j < m ⇒ v(w(j), u) = v(w(j), b)) ⇒ " +
				"            u = b)",
		},
		Conclusion: "probe_limit_context(U, K, ν, λi:D. window_test_body(K(i), R))",
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			a *Expr[Nat],
			S *Arrow[Nat, Prod[Real, Real]],
			B *Arrow[Nat, GroupOps[Nat]],
			R *Expr[WindowTest],
			r *Arrow[Nat, Nat],
			v *Arrow2[Nat, Nat, Nat],
			system, variables, arity, alphabet, sector, site, masks, windows, taps, separates Fact,
		) {
			valid := arg.Have(
				"The digit test is admissible with all real slopes allowed",
				"window_test_on(complex_field_ops, 𝕌, R)",
				Unfold(window_product_formula.WindowTestOnDef),
				SplitConjAll(
					Case(
						"Each finite alphabet contains its identity and its sector has positive width",
						Simp(Fwd(alphabet), Fwd(sector), Fwd(arity)),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							active := b.Assume()
							b.Show(
								"The group identity supplies a letter",
								BySets(active, variables.At(i), abelian_group.GroupOn.At(B.Apply(i)), group.OneIn.At(B.Apply(i))))
						})),
					Case(
						"The origin lies in the plane",
						Simp(Fwd(site)),
						By(plane_sector.DepthSiteInPlane)),
					Case(
						"The digit readings determine the entire assignment",
						Derive(func(b *Argument) {
							x, y := b.FixAs[Fun[Nat, Nat]]("x"), b.FixAs[Fun[Nat, Nat]]("y")
							same := b.Assume()
							agree := b.Conjuncts(
								same,
								"The first assignment is admissible",
								"The second assignment is admissible",
								"Every leg gives equal readings")
							assignments := b.Simplified(
								same,
								Fwd(arity),
								Fwd(alphabet),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(window_product_formula.WindowTestBodyDef))
							indices := b.TermAs[Set[Nat]]("{i:num | i < a}")
							padding := b.TermAs[Fun[Nat, Nat]]("λi:num. 0")
							letters := b.TermAs[Fun2[Nat, Nat, Bool]]("λl:num. B(l).carrier")
							equal := b.Have(
								"The two letters agree at each active coordinate",
								"∀l:num. l < a ⇒ x(l) = y(l)",
								Derive(func(c *Argument) {
									l := c.FixAs[Nat]("l")
									active := c.Assume()
									_, _, list := c.Unpack2As[Nat, Fun[Nat, Nat]](GroupPremises(active, separates.At(l)), "m", "w")
									selected := c.Conjuncts(
										list,
										"The chosen legs read coordinate l",
										"Their digits separate the letters at l")
									digits := c.Have(
										"The chosen digits coincide at the two letters",
										"∀j:num. j < m ⇒ v(w(j), x(l)) = v(w(j), y(l))",
										Derive(func(d *Argument) {
											j := d.FixAs[Nat]("j")
											leg := d.TermAs[Nat]("w(j)")
											d.Show(
												"Read both assignments on the selected leg",
												By(Normalized, selected[0].At(j), taps.At(leg), agree[2].At(leg)))
										}))
									c.Show(
										"Apply separation to the two letters in the carrier",
										BySets(
											active,
											assignments,
											digits,
											selected[1].At(c.TermAs[Nat]("x(l)"), c.TermAs[Nat]("y(l)")),
											indexed_functions.IndexedFunctionsCoordinate.At(indices, padding, letters, l, x),
											indexed_functions.IndexedFunctionsCoordinate.At(indices, padding, letters, l, y)))
								}))
							b.Show(
								"Both assignments extend the same letters by zero",
								BySets(
									assignments,
									equal,
									indexed_functions.IndexedFunctionsExtensional.At(indices, padding, letters, x, y)))
						})),
					Case(
						"There are no masks",
						By(masks, nat_order.LessThanZeroClause)),
					Case(
						"There are no windows",
						By(windows, nat_order.LessThanZeroClause))))
			base := arg.Unfolded(system, probe_limit.ProbeLimitSystemDef)
			arg.Show(
				"The test gives a context wherever the system carries a tensor functional",
				By(
					base,
					valid,
					WindowTestLimitContext.At(
						U, K, ν, p, arg.TermAs[FieldOps[Complex]]("complex_field_ops"), arg.TermAs[Set[Real]]("𝕌"), R)))
		}),
})}
