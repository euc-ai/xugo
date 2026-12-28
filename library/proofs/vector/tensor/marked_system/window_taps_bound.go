package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestTapsBound bounds the cost of raising a list of readings from
// depth zero to a common height. Every prefix preserves the zero-depth
// readings. Any extra tap can be moved before the list without changing
// the value, so the comparison also holds in its presence.
var WindowTestTapsBound = windowTestTapsBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapsBound",
	Key:  "prop_a2a243ed5b84f308",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀f:(num → (num → num) → num). " +
			"∀I:(num → prod(real, real)). " +
			"∀Q:(num → set(num)). " +
			"∀h:real. " +
			"∀n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"&0 ≤ h",
			"«ready»(window_test_body(K, T))",
		},
		Conclusion: "cone_context_on(K, ν, «D»(n)) ∧ " +
			"cone_value(K, p, «D»(n)) ≤ cone_value(K, p, window_test_body(K, T)) + (Σ_{i<n} «cost»(i)) ∧ " +
			"(∀g:((num → num) → num). ∀b:(num → real). " +
			"    b ∈ vec_plane ⇒ «after»(window_test_body(K, T), g, b) ≤ «after»(«D»(n), g, b))",
		Abbrev: Abbrev{
			{Name: "D", Text: "λk:num. " +
				"    window_test_body(K, COND(k = 0, T, window_test_taps(T, k, f, λj:num. h)))"},
			{Name: "cost", Text: "λi:num. h * sector_width(I(i), {depth_site(&1)}) * log(&card(Q(i)))"},
			{Name: "ready", Text: "λC:cone_context(A). ∀i:num. " +
				"    i < n ⇒ " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    cone_type(C, I(i), f(i)) ∧ " +
				"    finite(Q(i)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(i,x) ∈ Q(i)) ∧ " +
				"    cone_explicit_tap(K, C, f(i), depth_site(&0))"},
			{Name: "after", Text: "λC:cone_context(A). λg:((num → num) → num). λb:(num → real). " +
				"    cone_value(K, p, cone_tap(K, C, g, b))"},
			{Name: "prefix", Text: "λk:num. " +
				"    «ready»(«D»(k)) ∧ " +
				"    cone_context_on(K, ν, «D»(k)) ∧ " +
				"    cone_value(K, p, «D»(k)) ≤ cone_value(K, p, window_test_body(K, T)) + (Σ_{i<k} «cost»(i)) ∧ " +
				"    (∀g:((num → num) → num). ∀b:(num → real). " +
				"        b ∈ vec_plane ⇒ «after»(window_test_body(K, T), g, b) ≤ «after»(«D»(k), g, b))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			T *Expr[WindowTest],
			f *Arrow[Nat, Fun[Fun[Nat, Nat], Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			Q *Arrow[Nat, Set[Nat]],
			h *Expr[Real],
			n *Expr[Nat],
			functional, initial, nonnegative, readings Fact,
		) {

			scalar := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			site := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
			inPlane := plane_sector.DepthSiteInPlane.At(h)
			sums := real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("«cost»"))
			prefixes := a.Have(
				"Each prefix satisfies the estimates and keeps every original reading available at depth zero",
				"∀k:num. k ≤ n ⇒ «prefix»(k)",
				Derive(func(b *Argument) {
					b.Induct("k")
					b.Base(
						"The empty prefix is the original test and costs nothing",
						ByArith(readings, initial, sums))
					b.Step(
						"Append the reading at index k",
						func(c *Argument, previous Fact) {
							k := c.TermAs[Nat]("k")
							within := c.Assume()
							prefix := c.Have(
								"The first k readings already satisfy the estimates",
								"«prefix»(k)",
								ByArith(within, previous))
							parts := c.Conjuncts(
								prefix,
								"All zero-depth readings remain available",
								"The prefix is a context",
								"The cost up to k",
								"Comparison after any extra tap")
							available, context, bound, compare := parts[0], parts[1], parts[2], parts[3]
							appendTap := c.Have(
								"The next body adds one tap to the prefix",
								"«D»(suc(k)) = cone_tap(K, «D»(k), f(k), depth_site(h))",
								ByArith(field.RingOn.Read(scalar), WindowTestTapsStep.At(K, T, f, h, k)))
							U, _ := c.LetAs[ConeContext[A]]("U", "«D»(k)")
							next := f.Apply(k)
							c.Show(
								"Apply the single tap estimates to the prefix",
								appendTap.Rw(),
								SplitConjAll(
									Case(
										"The assignments and sectors stay fixed and each explicit tap survives",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											active := d.Assume()
											reading := f.Apply(i)
											d.Show(
												"Use the original type and range on these same assignments",
												Simp(Fwd(cone_context.ConeTypeDef), Fwd(cone_tap.ConeTapFields)),
												By(
													active,
													available.At(i),
													context,
													scalar,
													inPlane,
													cone_tap.ConeTapKeepsExplicitTap.At(
														K, ν, U, reading, next, d.TermAs[Fun[Nat, Real]]("depth_site(&0)"), site),
													cone_context.ConeTypeDef.At(U, I.Apply(i), reading)))
										})),
									Case(
										"The added site lies in the plane and gives a new context",
										By(context, scalar, inPlane, cone_tap.ConeTapStructure.At(K, ν, U, next, site))),
									Case(
										"Only the last summand needs to be charged",
										Derive(func(d *Argument) {
											active := d.Have(
												"The new reading is among the prescribed ones",
												"k < n",
												ByArith(within))
											increment := d.Have(
												"The depth bound charges the width of the sector times the log size of the alphabet at height h",
												"«after»(U, f(k), depth_site(h)) ≤ cone_value(K, p, U) + «cost»(k)",
												By(
													functional,
													context,
													nonnegative,
													active,
													available.At(k),
													cone_tap_bound.ConeDepthTapBound.At(K, ν, p, U, I.Apply(k), next, Q.Apply(k), h)))
											d.Show(
												"Add the charge to the bound for the preceding terms",
												ByArith(bound, increment, sums))
										})),
									Case(
										"An extra tap can be taken before the last reading",
										Derive(func(d *Argument) {
											g := d.FixAs[Fun[Fun[Nat, Nat], Nat]]("g")
											b := d.FixAs[Fun[Nat, Real]]("b")
											plane := d.Assume()
											swap := d.Have(
												"Exchanging the two taps preserves the value",
												"«after»(cone_tap(K, U, f(k), depth_site(h)), g, b) = "+
													"«after»(cone_tap(K, U, g, b), f(k), depth_site(h))",
												By(functional, context, plane, inPlane, cone_tap.ConeTapsCommute.At(K, ν, p, U, next, g, site, b)))
											extra := d.Have(
												"The extra tap alone gives a context",
												"cone_context_on(K, ν, cone_tap(K, U, g, b))",
												By(context, plane, scalar, cone_tap.ConeTapStructure.At(K, ν, U, g, b)))
											d.Show(
												"Append the last reading monotonically after the extra tap",
												ByArith(
													plane,
													compare.At(g, b),
													swap,
													functional,
													extra,
													inPlane,
													cone_tap.ConeTapMonotone.At(K, ν, p, d.TermAs[ConeContext[A]]("cone_tap(K, U, g, b)"), next, site)))
										}))))
						})
				}))
			a.Show(
				"Take the full prefix",
				ByArith(prefixes.At(n)))
		}),
})}
