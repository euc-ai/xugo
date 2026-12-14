// The homotopy operator K, integration along the time coordinate of a form
// near U × [0, 1]: K takes forms to forms, and dK + Kd = j₁* − j₀* between the
// two endpoint slices. Each member follows the members it cites.

package form_homotopy

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// HomotopyDef — integrate contraction with the time vector over [0, 1].
var HomotopyDef = homotopyDefThm{family.Define(registry.DefEntry{
	Name:  "HomotopyDef",
	Key:   "prop_891deb1134d7aa09",
	Const: "vec_form_homotopy",
	Type: "num → " +
		"set(num → real) → " +
		"num → " +
		"((num → real) → (num → num → real) → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Dim: "n",
	Reading: "The argument k is the output degree: K takes (k+1)-forms in dimension n+1 " +
		"to k-forms in dimension n. The parameter is coordinate n but its vector occupies the " +
		"first input column, fixing dK+Kd = j₁*−j₀*. A degree-zero input has a separate " +
		"chain-homotopy statement; no negative degree is encoded by truncated subtraction.",
	Equations: []string{
		"∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀P:(num → num → real). " +
			"    vec_form_homotopy⟨n⟩(U, k, ω, x, P) = " +
			"    COND(x ∈ U, " +
			"        real_integral(λt:real. " +
			"                ω(«append»(x, t), " +
			"                    λi:num. λj:num. " +
			"                        COND(j = 0, " +
			"                            basis_vector(n, i), " +
			"                            COND(i < n ∧ j < k + 1, P(i, j - 1), &0))), " +
			"            &0, " +
			"            &1), " +
			"        &0)",
	},
})}

// HomotopyForm — the homotopy operator K takes a (k + 1)-form near U × [0, 1]
// to a k-form on U. vec_form.FormFromAlternating reduces this to K's values:
// zero off U, reading only P's n×k block, linear in each column and zero on
// two equal adjacent columns, since the time frame of P carries P's block and
// columns one place to the right and ω has these properties at every frame;
// integrals over [0, 1] of continuous integrands keep them. The values at a
// fixed frame are smooth on U, being parameter integrals of smooth functions.
var HomotopyForm = homotopyFormThm{family.Add(registry.ProofEntry{
	Name: "HomotopyForm",
	Key:  "prop_53ffa3e100106279",
	Reading: "The input is a form on a set W holding the cylinder U×[0,1]. About each " +
		"point of U a closed ball lies in U, U being open, and the cylinder over the ball " +
		"is a compact tube inside W by that hypothesis: the local tube smooth parameter " +
		"integration needs, with no compact support or global uniform tube required.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀U W:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_form_on⟨n + 1⟩(W, k + 1, ω)",
			"∀x:(num → real). ∀t:real. x ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
		},
		Conclusion: "vec_form_on⟨n⟩(U, k, vec_form_homotopy⟨n⟩(U, k, ω))",
		Abbrev: Abbrev{
			{Name: "K", Text: "vec_form_homotopy⟨n⟩(U, k, ω)"},
			{Name: "integrand", Text: "λx:(num → real). λQ:(num → num → real). λt:real. " +
				"    ω(«append»(x, t), «time frame»(k, Q))"},
		},
	}, func(a *Argument, n, k *Expr[Nat], U, W *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real], open, form, cylinder Fact) {
		zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
		nPlus, kPlus := a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("k + 1")
		outside := a.Have(
			"(1) K vanishes off U",
			"∀x:(num → real). ∀P:(num → num → real). x ∉ U ⇒ «K»(x, P) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				off := b.Assume()
				b.Show(
					"off U, K's value at (x, P) is 0",
					Unfold(HomotopyDef),
					Simp(Fwd(off)),
					Refl())
			}))
		block := a.Have(
			"(2) on U, K reads only P's n×k block",
			Statement{
				Binders:    "∀x:(num → real). ∀P Q:(num → num → real).",
				Hypotheses: []string{"x ∈ U", "∀i j:num. i < n ∧ j < k ⇒ P(i, j) = Q(i, j)"},
				Conclusion: "«K»(x, P) = «K»(x, Q)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.FixAs[Fun2[Nat, Nat, Real]]("Q")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"P and Q agree on the n×k block")
				frames := b.Have(
					"so their time frames agree on the (n + 1)×(k + 1) block",
					"∀i j:num. i < n + 1 ∧ j < k + 1 ⇒ «time frame»(k, P, i, j) = «time frame»(k, Q, i, j)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.FixAs[Nat]("j")
						bounds := c.Assume()
						c.Cases(c.Term("i < n ∧ 0 < j"))
						c.When(
							"below row n and right of the time column the entries are P's and Q's at column j − 1",
							func(d *Argument, inside Fact) {
								shifted := d.Have(
									"column j − 1 lies in the block",
									"i < n ∧ j - 1 < k",
									ByArith(inside, bounds))
								d.Show(
									"P and Q agree there",
									ByArith(inside, shifted, given[1].At(i, d.TermAs[Nat]("j - 1"))))
							})
						c.Otherwise(
							"the time column and the time row are the same in both",
							func(d *Argument, edge Fact) {
								d.Show(
									"e_n's entry or zero",
									ByArith(edge))
							})
					}))
				values := b.Have(
					"so ω reads the same at both time frames, at every point",
					"∀z:(num → real). ω(z, «time frame»(k, P)) = ω(z, «time frame»(k, Q))",
					b.ForEach(func(z *Expr[Fun[Nat, Real]]) Action {
						return By(form, frames, vec_form.FormAlternating.At(nPlus, kPlus, W, ω, z))
					}))
				b.Show(
					"the integrands agree",
					Unfold(HomotopyDef),
					Simp(Fwd(given[0]), Fwd(values)),
					Refl())
			}))
		linear := a.Have(
			"(3) on U, K is linear in each column",
			Statement{
				Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num. ∀u v:(num → real). ∀c:real.",
				Hypotheses: []string{"x ∈ U", "j < k"},
				Conclusion: "«K»(x, «with column»(P, j, λi:num. c * u(i) + v(i))) = " +
					"c * «K»(x, «with column»(P, j, u)) + «K»(x, «with column»(P, j, v))",
			},
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.FixAs[Nat]("j")
				b.FixAs[Fun[Nat, Real]]("u")
				b.FixAs[Fun[Nat, Real]]("v")
				c := b.FixAs[Real]("c")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"j is a column of P")
				xVec := b.Have(
					"x is an n-vector, U being open",
					"vec⟨n⟩(x)",
					By(open, given[0], At(euclidean_topology.OpenIffNorm, n, U)))
				segment := b.Have(
					"the segment {x} × [0, 1] lies in W",
					"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
					Derive(func(d *Argument) {
						t := d.FixAs[Real]("t")
						during := d.Assume()
						d.Show(
							"(x, t) is a point of the cylinder",
							By(given[0], during, cylinder.At(x, t)))
					}))
				integrable := b.Have(
					"at x every integrand of K is integrable along the time line",
					"∀Q:(num → num → real). "+
						"    real_has_integral(«integrand»(x, Q), &0, &1, real_integral(«integrand»(x, Q), &0, &1))",
					Derive(func(d *Argument) {
						d.FixAs[Fun2[Nat, Nat, Real]]("Q")
						atFrame := d.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «time frame»(k, Q))")
						continuousOnW := d.Simplified(
							d.Have(
								"ω at the time frame of Q is of class 0, continuous at every point of W, being smooth there",
								"vec_continuously_differentiable_on⟨n + 1⟩(W, 0, λz:(num → real). ω(z, «time frame»(k, Q)))",
								By(
									form,
									vec_form.FormValueSmooth.At(
										nPlus, kPlus, W, ω, d.TermAs[Fun2[Nat, Nat, Real]]("«time frame»(k, Q)")),
									vec_smooth.SmoothOnDef)),
							Fwd(vec_smooth.ContinuouslyDifferentiableOnDef))
						continuous := d.Have(
							"so it is continuous along the time line",
							"real_continuous_on(⟦&0, &1⟧, «integrand»(x, Q))",
							By(
								continuousOnW,
								segment,
								euclidean_topology.AppendSliceContinuous.At(W, atFrame, proof.Inhabit(x, xVec), zero, one)))
						d.Show(
							"a continuous function on [0, 1] has its integral",
							By(
								continuous,
								real_integral.ContinuousHasIntegral.At(d.TermAs[Fun[Real, Real]]("«integrand»(x, Q)"), zero, one)))
					}))
				replaced := b.Have(
					"in the time frame, P's column j is column j + 1, cut to the first n rows",
					"∀w:(num → real). "+
						"    «time frame»(k, «with column»(P, j, w)) = "+
						"    «with column»(«time frame»(k, P), j + 1, λi:num. COND(i < n, w(i), &0))",
					b.ForEach(func(w *Expr[Fun[Nat, Real]]) Action { return Chain(Funext(), ByArith(given[1])) }))
				summed := b.Have(
					"and a combination in column j is the combination of the cut columns in column j + 1",
					"«time frame»(k, «with column»(P, j, λi:num. c * u(i) + v(i))) = "+
						"«with column»(«time frame»(k, P), "+
						"    j + 1, "+
						"    λi:num. c * COND(i < n, u(i), &0) + COND(i < n, v(i), &0))",
					Funext(),
					ByArith(given[1]))
				column := b.Have(
					"column j + 1 is a column of the time frame",
					"j + 1 < k + 1",
					ByArith(given[1]))
				pointwise := b.Have(
					"so ω at the time frames is linear in column j, at every point",
					"∀z:(num → real). "+
						"    ω(z, «time frame»(k, «with column»(P, j, λi:num. c * u(i) + v(i)))) = "+
						"    c * ω(z, «time frame»(k, «with column»(P, j, u))) + "+
						"    ω(z, «time frame»(k, «with column»(P, j, v)))",
					Derive(func(d *Argument) {
						z := d.FixAs[Fun[Nat, Real]]("z")
						d.Do(Simp(Fwd(summed), Fwd(replaced)))
						d.Show(
							"ω is linear in column j + 1 of the time frame",
							By(form, column, vec_form.FormAlternating.At(nPlus, kPlus, W, ω, z)))
					}))
				uFrame := b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(P, j, u)")
				vFrame := b.TermAs[Fun2[Nat, Nat, Real]]("«with column»(P, j, v)")
				uIntegral := b.TermAs[Real]("real_integral(«integrand»(x, «with column»(P, j, u)), &0, &1)")
				vIntegral := b.TermAs[Real]("real_integral(«integrand»(x, «with column»(P, j, v)), &0, &1)")
				combined := b.Have(
					"so the integrand of the sum integrates to the combination of the integrals",
					"real_has_integral(«integrand»(x, «with column»(P, j, λi:num. c * u(i) + v(i))), "+
						"    &0, "+
						"    &1, "+
						"    c * real_integral(«integrand»(x, «with column»(P, j, u)), &0, &1) + "+
						"    real_integral(«integrand»(x, «with column»(P, j, v)), &0, &1))",
					By(
						integrable.At(uFrame),
						integrable.At(vFrame),
						pointwise,
						real_integral.HasIntegralScale.At(
							b.TermAs[Fun[Real, Real]]("«integrand»(x, «with column»(P, j, u))"),
							zero, one, uIntegral, c),
						real_integral.HasIntegralAdd.At(
							b.TermAs[Fun[Real, Real]]("λt:real. c * «integrand»(x, «with column»(P, j, u), t)"),
							b.TermAs[Fun[Real, Real]]("«integrand»(x, «with column»(P, j, v))"),
							zero, one,
							b.TermAs[Real]("c * real_integral(«integrand»(x, «with column»(P, j, u)), &0, &1)"),
							vIntegral),
						real_integral.HasIntegralCongruence))
				b.Show(
					"K's values are these integrals",
					Unfold(HomotopyDef),
					Simp(Fwd(given[0])),
					By(combined, real_integral.HasIntegralValue))
			}))
		adjacent := a.Have(
			"(4) on U, K vanishes on two equal adjacent columns",
			Statement{
				Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num.",
				Hypotheses: []string{"x ∈ U", "j + 1 < k", "∀i:num. P(i, j) = P(i, j + 1)"},
				Conclusion: "«K»(x, P) = &0",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"column j + 1 is a column of P",
					"columns j and j + 1 are equal")
				columns := b.Have(
					"so columns j + 1 and j + 2 of the time frame are equal",
					"∀r:num. r < n + 1 ⇒ «time frame»(k, P, r, j + 1) = «time frame»(k, P, r, j + 1 + 1)",
					Derive(func(c *Argument) {
						r := c.FixAs[Nat]("r")
						c.Assume()
						c.Show(
							"both are P's column j below row n",
							ByArith(given[1], given[2].At(r)))
					}))
				order := b.Have(
					"and they are columns of the time frame",
					"j + 1 < j + 1 + 1 ∧ j + 1 + 1 < k + 1",
					ByArith(given[1]))
				vanish := b.Have(
					"so ω vanishes at the time frame, at every point",
					"∀z:(num → real). ω(z, «time frame»(k, P)) = &0",
					b.ForEach(func(z *Expr[Fun[Nat, Real]]) Action {
						return By(form, order, columns, vec_form.FormAlternating.At(nPlus, kPlus, W, ω, z))
					}))
				b.Show(
					"so does its integral",
					Unfold(HomotopyDef),
					Simp(Fwd(given[0]), Fwd(vanish)),
					By(
						real_integral.HasIntegralConst.At(zero, one, zero),
						real_ring.MulLeftZero,
						real_integral.HasIntegralValue))
			}))
		smooth := a.Have(
			"(5) at a fixed frame K's values are smooth on U",
			"∀Q:(num → num → real). vec_smooth_on⟨n⟩(U, λy:(num → real). «K»(y, Q))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Real]]("Q")
				atFrame := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «time frame»(k, Q))")
				parameter := b.Have(
					"the parameter integral of ω at the time frame of Q is smooth on U",
					"vec_smooth_on⟨n⟩(U, λy:(num → real). real_integral(«integrand»(y, Q), &0, &1))",
					By(
						open,
						cylinder,
						form,
						vec_form.FormValueSmooth.At(
							nPlus, kPlus, W, ω, b.TermAs[Fun2[Nat, Nat, Real]]("«time frame»(k, Q)")),
						vec_smooth.SmoothParameterIntegral.At(n, U, W, atFrame)))
				agree := b.Have(
					"on U it is K at Q",
					"∀y:(num → real). y ∈ U ⇒ real_integral(«integrand»(y, Q), &0, &1) = «K»(y, Q)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("y")
						inside := c.Assume()
						c.Show(
							"inside U, K at Q is the integral along the time line",
							Unfold(HomotopyDef),
							Simp(Fwd(inside)),
							Refl())
					}))
				b.Show(
					"smoothness passes to a function agreeing with it on the open set U",
					By(
						open,
						agree,
						parameter,
						vec_smooth.SmoothCongruence.At(n, U,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). real_integral(«integrand»(y, Q), &0, &1)"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «K»(y, Q)"))))
			}))
		a.Show(
			"zero off U, alternating multilinear on U with smooth values: K is a k-form on U",
			By(
				open,
				smooth,
				outside,
				block,
				linear,
				adjacent,
				vec_form.FormFromAlternating.At(
					n, k, U, a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("«K»"))))
	}),
})}

var HomotopyLinear = homotopyLinearThm{family.Add(registry.ProofEntry{
	Name: "HomotopyLinear",
	Key:  "prop_552eb1e63bfd25ea",
	Deps: []registry.EntryLike{
		HomotopyForm,
		vec_form.FormModule,
		real_integral.ContinuousIntegrable,
		real_integral.HasIntegralAdd,
		real_integral.HasIntegralScale,
		real_integral.HasIntegralValue,
	},
	Build: family.Card(Statement{
		Binders: "∀n k:num. ∀U W:set(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"W ∈ euclidean_topology(n + 1)",
			"∀x:(num → real). ∀t:real. x ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    vec_form_module⟨n + 1⟩(W, k + 1), " +
			"    vec_form_module⟨n⟩(U, k), " +
			"    vec_form_homotopy⟨n⟩(U, k))",
	},
		"Smooth coefficient functions restricted to the parameter interval are "+
			"continuous and integrable. Linearity of the real integral gives "+
			"addition and scalar multiplication pointwise, while HomotopyForm gives "+
			"the target carrier and vec_form.FormModule gives both module structures."),
})}

// HomotopyPartialDerivative — on U the homotopy operator's value at a frame Q
// has, along each of the first n coordinates, the integral over [0, 1] of that
// partial of the integrand: on the open set U it agrees with the parameter
// integral, so has its partials, which PartialDerivativeUnderIntegral gives.
var HomotopyPartialDerivative = homotopyPartialDerivativeThm{family.Add(registry.ProofEntry{
	Name: "HomotopyPartialDerivative",
	Key:  "prop_9ae145d909016e0b",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U W:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀Q:(num → num → real). " +
			"∀r:num. " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_form_on⟨n + 1⟩(W, k + 1, ω)",
			"∀y:(num → real). ∀t:real. y ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(y, t) ∈ W",
			"r < n",
			"x ∈ U",
		},
		Conclusion: "partial_derivative(λy:(num → real). vec_form_homotopy⟨n⟩(U, k, ω, y, Q), r, x) = " +
			"real_integral( " +
			"    λt:real. partial_derivative(λz:(num → real). ω(z, «time frame»(k, Q)), r, «append»(x, t)), " +
			"    &0, " +
			"    &1)",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λx:(num → real). λQ:(num → num → real). λt:real. " +
				"    ω(«append»(x, t), «time frame»(k, Q))"},
		},
	}, func(a *Argument, n, k *Expr[Nat], U, W *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real], Q *Arrow2[Nat, Nat, Real], r *Expr[Nat],
		x *Arrow[Nat, Real], open, form, cylinder, below, inU Fact) {
		atFrame := a.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «time frame»(k, Q))")
		classOne := a.Have(
			"ω at the time frame of Q is of class 1 on W",
			"vec_continuously_differentiable_on⟨n + 1⟩(W, 1, λz:(num → real). ω(z, «time frame»(k, Q)))",
			By(
				form,
				vec_form.FormValueSmooth.At(a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("k + 1"), W, ω,
					a.TermAs[Fun2[Nat, Nat, Real]]("«time frame»(k, Q)")),
				vec_smooth.SmoothOnDef))
		underIntegral := a.Have(
			"the parameter integral is differentiated under the integral sign",
			"partial_derivative_at(λy:(num → real). real_integral(«integrand»(y, Q), &0, &1), "+
				"    r, "+
				"    x, "+
				"    real_integral(λt:real. "+
				"            partial_derivative(λz:(num → real). ω(z, «time frame»(k, Q)), r, «append»(x, t)), "+
				"        &0, "+
				"        &1))",
			By(
				open,
				cylinder,
				classOne,
				below,
				inU,
				vec_smooth.PartialDerivativeUnderIntegral.At(n, U, W, atFrame, r, x)))
		agree := a.Have(
			"on U the homotopy operator at Q is the parameter integral",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ U"},
				Conclusion: "vec_form_homotopy⟨n⟩(U, k, ω, y, Q) = real_integral(«integrand»(y, Q), &0, &1)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				inside := b.Assume()
				b.Show(
					"inside U the operator is its integral",
					Unfold(HomotopyDef),
					Simp(Fwd(inside)),
					Refl())
			}))
		a.Show(
			"functions agreeing on the open set U have the same partial derivatives at its points",
			By(
				open,
				agree,
				below,
				inU,
				underIntegral,
				vec_smooth.PartialDerivativeOpenLocal.At(n, U,
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). vec_form_homotopy⟨n⟩(U, k, ω, y, Q)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). real_integral(«integrand»(y, Q), &0, &1)"),
					r, x),
				vec_smooth.PartialDerivativeValue))
	}),
})}

// ExteriorDerivativeTimeFrame — the exterior derivative of a form on ℝⁿ⁺¹ at a
// frame whose first column is the time vector e_n and whose later columns are
// P's: omitting the time column leaves P cut to its block, read by the
// derivative along e_n; omitting column i + 1 leaves the time frame of P with
// column i omitted, read along the first n coordinates by P's column i, which
// has no time component.
var ExteriorDerivativeTimeFrame = exteriorDerivativeTimeFrameThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeTimeFrame",
	Key:  "prop_a9bc1c068b3d0be6",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀W:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀z:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"z ∈ W"},
		Conclusion: "vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω, z, «time frame»(k + 1, P)) = " +
			"partial_derivative(λy:(num → real). ω(y, «cut»(P, k + 1)), n, z) - " +
			"Σ_{i<k + 1} (-&1) ^ i * " +
			"Σ_{r<n} P(r, i) * " +
			"partial_derivative(λy:(num → real). ω(y, «time frame»(k, «omit»(P, k, i))), r, z)",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		W *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		z *Arrow[Nat, Real],
		P *Arrow2[Nat, Nat, Real],
		inW Fact,
	) {
		dropTime := a.Have(
			"omitting the time column leaves P cut to its block",
			"(λa:num. λb:num. "+
				"    COND(a < n + 1 ∧ b < k + 1, «time frame»(k + 1, P, a, COND(b < 0, b, b + 1)), &0)) = "+
				"«cut»(P, k + 1)",
			Funext(),
			ByArith())
		dropLater := a.Have(
			"omitting column j + 1 leaves the time frame of P with column j omitted",
			"∀j:num. "+
				"    (λa:num. λb:num. "+
				"        COND(a < n + 1 ∧ b < k + 1, "+
				"            «time frame»(k + 1, P, a, COND(b < j + 1, b, b + 1)), "+
				"            &0)) = "+
				"    «time frame»(k, «omit»(P, k, j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Do(Funext())
				b.FixAs[Nat]("a")
				b.FixAs[Nat]("b")
				b.Do(Unfold(vec_space.BasisVectorDef))
				b.Cases(b.Term("b = 0"))
				b.When(
					"the time column stays in front",
					func(c *Argument, first Fact) {
						c.Show(
							"both entries are e_n's",
							ByArith(first))
					})
				b.Otherwise(
					"a later column moves one place down",
					func(c *Argument, later Fact) {
						c.Show(
							"both entries are P's at the same column",
							ByArith(later))
					})
			}))
		timeColumn := a.Have(
			"the time column is e_n, so it reads coordinate n",
			"∀E:(num → real). Σ_{r<n + 1} «time frame»(k + 1, P, r, 0) * E(r) = E(n)",
			Derive(func(b *Argument) {
				E := b.FixAs[Fun[Nat, Real]]("E")
				b.Do(Arith())
				below := b.Have(
					"n lies below n + 1",
					"n < n + 1",
					ByArith())
				nPlus := b.TermAs[Nat]("n + 1")
				b.Show(
					"the sum is the inner product of e_n with E",
					By(
						below,
						At(dot.BasisVectorLeft.Read(real_ring.CommRing), nPlus, n, E),
						At(dot.DotDef.Inst[Real](),
							b.TermAs[Op[Real]]("real_add"),
							b.TermAs[Op[Real]]("real_mul"),
							nPlus,
							b.TermAs[Fun[Nat, Real]]("basis_vector(n)"),
							E),
						real_sum.RealSumDef))
			}))
		laterColumn := a.Have(
			"column j + 1 is P's column j, with no time component",
			Statement{
				Binders:    "∀j:num. ∀E:(num → real).",
				Hypotheses: []string{"j < k + 1"},
				Conclusion: "Σ_{r<n + 1} «time frame»(k + 1, P, r, j + 1) * E(r) = Σ_{r<n} P(r, j) * E(r)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Fun[Nat, Real]]("E")
				b.Assume()
				b.Do(Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)), Arith())
				b.Show(
					"the first n rows agree with P's column j",
					By(real_sum.Congruence))
			}))
		signed := a.Have(
			"so the signed term of column j + 1 is minus that of the double sum",
			Statement{
				Binders:    "∀j:num. ∀E:(num → real).",
				Hypotheses: []string{"j < k + 1"},
				Conclusion: "-&1 * (-&1) ^ j * Σ_{r<n + 1} «time frame»(k + 1, P, r, j + 1) * E(r) = " +
					"-((-&1) ^ j * Σ_{r<n} P(r, j) * E(r))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				E := b.FixAs[Fun[Nat, Real]]("E")
				below := b.Assume()
				b.Show(
					"the sign of column j + 1 is the opposite of column j's",
					ByArith(below, laterColumn.At(j, E)))
			}))
		laterSum := a.Have(
			"the later columns add up to minus the double sum",
			"Σ_{j<k + 1} (-&1) ^ (j + 1) * "+
				"Σ_{r<n + 1} «time frame»(k + 1, P, r, j + 1) * "+
				"partial_derivative(λy:(num → real). ω(y, «time frame»(k, «omit»(P, k, j))), r, z) = "+
				"-Σ_{j<k + 1} (-&1) ^ j * "+
				"Σ_{r<n} P(r, j) * "+
				"partial_derivative(λy:(num → real). ω(y, «time frame»(k, «omit»(P, k, j))), r, z)",
			Simp(Fwd(real_pow.PowAddOne), Fwd(real_sum.Neg)),
			By(signed, real_sum.Congruence))
		columns := a.Have(
			"the sum over the k + 2 columns is its time column plus the later ones",
			"∀f:(num → real). Σ_{j<k + 1 + 1} f(j) = f(0) + Σ_{j<k + 1} f(j + 1)",
			By(real_sum.SumBelowPeelFirst))
		a.Show(
			"the time column gives the derivative along e_n, the later columns minus the double sum",
			Unfold(vec_form.ExteriorDerivativeDef),
			Simp(Fwd(inW)),
			Simp(Fwd(columns)),
			Simp(Fwd(dropTime), Fwd(dropLater)),
			Simp(Fwd(timeColumn)),
			ByArith(laterSum, real_pow.PowExpZeroClause.At(a.TermAs[Real]("-&1"))))
	}),
})}

// PullbackAppend — pulling a form back along the slice y ↦ (y, c) of ℝⁿ into
// ℝⁿ⁺¹ reads it at (x, c) on P cut to its n×k block: the slice's Jacobian is
// the n×n identity in n + 1 rows, its time row zero.
var PullbackAppend = pullbackAppendThm{family.Add(registry.ProofEntry{
	Name: "PullbackAppend",
	Key:  "prop_8d459a153b8bf58d",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀c:real. " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"x ∈ U"},
		Conclusion: "vec_form_pullback⟨n, n + 1⟩(U, k, λy:(num → real). «append»(y, c), ω, x, P) = " +
			"ω(«append»(x, c), «cut»(P, k))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		jacobian := ctx.Lemma(
			"∀n:num. ∀c:real. ∀x:(num → real). "+
				"    vec_jacobian_matrix⟨n, n + 1⟩(λy:(num → real). «append»(y, c), x) = "+
				"    matrix_identity(real_ring, n)",
			func(a *Argument, n *Expr[Nat], c *Expr[Real], x *Arrow[Nat, Real]) {
				constant := a.Have(
					"the constant c has the partial derivative 0 along every coordinate",
					"∀j:num. partial_derivative(λy:(num → real). c, j, x) = &0",
					a.ForEach(func(j *Expr[Nat]) Action {
						zero := a.TermAs[Real]("&0")
						return By(
							vec_smooth.PartialDerivativeConst.At(j, x, c),
							vec_smooth.PartialDerivativeValue.At(
								a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). c"), j, x, zero))
					}))
				coordinate := a.Have(
					"along e_j the coordinate y(i) moves at the rate e_j(i)",
					"∀i j:num. partial_derivative_at(λy:(num → real). y(i), j, x, basis_vector(j, i))",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.FixAs[Nat]("j")
						zero := b.TermAs[Real]("&0")
						slope := b.TermAs[Real]("basis_vector(j, i)")
						b.Do(Simp(
							Fwd(vec_derivative.PartialDerivativeAtDef),
							Fwd(vec_space.VecAddDef),
							Fwd(vec_space.VecScalarMulDef)))
						b.Show(
							"t ↦ x(i) + t·e_j(i), a constant plus t times a constant, has the derivative e_j(i)",
							ByArith(
								Normalized,
								real_derivative.DerivativeConst.At(slope, zero),
								real_derivative.DerivativeConst.At(x.Apply(i), zero),
								real_derivative.DerivativeId.At(zero),
								real_derivative.DerivativeMul.At(
									b.TermAs[Fun[Real, Real]]("λt:real. t"),
									b.TermAs[Fun[Real, Real]]("λt:real. basis_vector(j, i)"),
									zero,
									b.TermAs[Real]("&1"),
									zero),
								real_derivative.DerivativeAdd.At(
									b.TermAs[Fun[Real, Real]]("λt:real. x(i)"),
									b.TermAs[Fun[Real, Real]]("λt:real. t * basis_vector(j, i)"),
									zero,
									zero,
									slope)))
					}))
				a.Show(
					"entry (i, j) is the derivative along e_j of coordinate i of (y, c)",
					Funext(),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						b.Do(Simp(
							Fwd(vec_smooth.JacobianMatrixDef),
							Fwd(matrix.MatrixIdentityDef),
							Fwd(real_ring.RealRingDef)))
						b.Cases(b.Term("i = n"))
						b.When(
							"the time row is the constant c",
							func(d *Argument, timeRow Fact) {
								d.Do(Simp(Fwd(timeRow)), Arith())
								d.Show(
									"its derivatives vanish",
									Simp(Fwd(constant)),
									ByArith())
							})
						b.Otherwise(
							"row i below n is the coordinate y(i)",
							func(d *Argument, spaceRow Fact) {
								d.Do(Simp(Fwd(spaceRow)))
								value := d.Have(
									"the derivative of y(i) along e_j is e_j(i)",
									"partial_derivative(λy:(num → real). y(i), j, x) = basis_vector(j, i)",
									By(coordinate.At(i, j), vec_smooth.PartialDerivativeValue))
								d.Show(
									"e_j(i) is the identity's entry",
									Simp(Fwd(value), Fwd(vec_space.BasisVectorDef)),
									ByArith(spaceRow))
							})
					}))
			})
		identity := ctx.Lemma(
			"∀n:num. ∀Q:(num → num → real). "+
				"    matrix_mul(n, matrix_identity(real_ring, n), Q) = (λi:num. λj:num. COND(i < n, Q(i, j), &0))",
			func(a *Argument, n *Expr[Nat], Q *Arrow2[Nat, Nat, Real]) {
				a.Show(
					"row i of the identity picks row i of Q",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.FixAs[Nat]("j")
						b.Do(Simp(
							Fwd(matrix.MatrixMulDef),
							Fwd(dot.DotDef),
							Fwd(matrix.TransposeDef),
							Fwd(matrix.MatrixIdentityDef),
							Fwd(real_ring.RealRingDef),
							Rev(real_sum.RealSumDef)))
						delta := b.Have(
							"each term is the Kronecker delta at i",
							"∀l:num. COND(i < n ∧ i = l, &1, &0) * Q(l, j) = COND(l = i, COND(i < n, Q(i, j), &0), &0)",
							ByArith())
						b.Show(
							"the delta sum keeps the term at i",
							Simp(Fwd(delta), Fwd(real_sum.Delta)),
							ByArith())
					}))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			c *Expr[Real],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Arrow[Nat, Real],
			P *Arrow2[Nat, Nat, Real],
			inU Fact,
		) {
			a.Show(
				"the Jacobian is the identity, which keeps P's first n rows",
				Unfold(vec_form.PullbackDef),
				Simp(Fwd(inU), Fwd(jacobian), Fwd(identity)),
				Arith(),
				TrivialNormalized())
		})
	}),
})}

// HomotopyOperator — the homotopy operator K, integration along the time
// coordinate, satisfies dK + Kd = j₁* − j₀* between the two endpoint slices.
// Fix x in U and a frame P. Along the time line through x, dω at the time
// frame of P splits by its omitted column into dF, the time derivative of
// F(t) = ω((x, t), P's block), and the double sum of the space partials
// g(i, r, t) of ω at the time frame of P with column i omitted. Integrated
// over [0, 1], the double sum becomes that of their integrals G(i, r), which is
// dKω by differentiation under the integral sign, and dF integrates to
// F(1) − F(0), whose two values are the two pullbacks.
var HomotopyOperator = homotopyOperatorThm{family.Add(registry.ProofEntry{
	Name: "HomotopyOperator",
	Key:  "prop_fd34923410bf3399",
	Build: family.Sections(Statement{
		Binders: "∀n k:num. ∀U W:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_form_on⟨n + 1⟩(W, k + 1, ω)",
			"∀x:(num → real). ∀t:real. x ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
		},
		Conclusion: "(λx:(num → real). λP:(num → num → real). " +
			"    vec_exterior_derivative⟨n⟩(U, k, vec_form_homotopy⟨n⟩(U, k, ω), x, P) + " +
			"    vec_form_homotopy⟨n⟩(U, k + 1, vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω), x, P)) = " +
			"(λx:(num → real). λP:(num → num → real). " +
			"    vec_form_pullback⟨n, n + 1⟩(U, k + 1, λy:(num → real). «append»(y, &1), ω, x, P) - " +
			"    vec_form_pullback⟨n, n + 1⟩(U, k + 1, λy:(num → real). «append»(y, &0), ω, x, P))",
		Abbrev: Abbrev{
			{Name: "g", Text: "λi:num. λr:num. λt:real. " +
				"    partial_derivative(λz:(num → real). ω(z, «time frame»(k, «omit»(P, k, i))), " +
				"        r, " +
				"        «append»(x, t))"},
			{Name: "G", Text: "λi:num. λr:num. real_integral(λt:real. «g»(i, r, t), &0, &1)"},
			{Name: "F", Text: "λt:real. ω(«append»(x, t), «cut»(P, k + 1))"},
			{Name: "dF", Text: "λt:real. " +
				"    partial_derivative(λz:(num → real). ω(z, «cut»(P, k + 1)), n, «append»(x, t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sumIntegral := ctx.Lemma(Statement{
			Binders:    "∀u:(num → real → real). ∀c:(num → real). ∀a b:real. ∀N:num.",
			Hypotheses: []string{"a ≤ b", "∀j:num. j < N ⇒ real_has_integral(u(j), a, b, c(j))"},
			Conclusion: "real_has_integral(λt:real. Σ_{j<N} u(j)(t), a, b, Σ_{j<N} c(j))",
		}, func(arg *Argument, u *Arrow2[Nat, Real, Real], c *Arrow[Nat, Real], a, b *Expr[Real]) {
			arg.Induct("N")
			arg.Base(
				"the empty sum has the integral 0",
				func(d *Argument) {
					given := d.Assume()
					d.Show(
						"the constant 0 has the integral 0 · (b − a)",
						Simp(Fwd(real_sum.BelowClauses)),
						By(given, real_integral.HasIntegralConst.At(a, b, d.TermAs[Real]("&0")), real_ring.MulLeftZero))
				})
			arg.Step(
				"the integral of the next term adds to that of the shorter sum",
				func(d *Argument, shorter Fact) {
					given := d.Assume()
					N := d.TermAs[Nat]("N")
					d.Do(Simp(Fwd(real_sum.BelowClauses)))
					d.Show(
						"the integral of a sum is the sum of the integrals",
						By(
							given,
							shorter,
							nat_order.LessThanSucClause,
							real_integral.HasIntegralAdd.At(
								d.TermAs[Fun[Real, Real]]("λt:real. Σ_{j<N} u(j)(t)"),
								d.TermAs[Fun[Real, Real]]("u(N)"), a, b,
								d.TermAs[Real]("Σ_{j<N} c(j)"),
								c.Apply(N))))
				})
		})
		return ctx.Theorem(headline, func(a *Argument, n, k *Expr[Nat], U, W *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real], open, form, cylinder Fact) {
			a.Do(Funext())
			x := a.FixAs[Fun[Nat, Real]]("x")
			P := a.FixAs[Fun2[Nat, Nat, Real]]("P")
			a.Cases(a.Term("x ∈ U"))
			a.Otherwise(
				"off U all four terms vanish",
				func(b *Argument, outside Fact) {
					b.Show(
						"each definition is zero off U",
						Simp(
							Fwd(vec_form.ExteriorDerivativeDef),
							Fwd(HomotopyDef),
							Fwd(vec_form.PullbackDef),
							Fwd(outside)),
						By(real_ring.AddRightId, real_ring.SubRefl))
				})
			a.When(
				"on U the two sides agree at (x, P)",
				func(b *Argument, inU Fact) {
					zero, one := b.TermAs[Real]("&0"), b.TermAs[Real]("&1")
					nPlus, kPlus := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("k + 1")
					onBlock := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «cut»(P, k + 1))")
					xVec := b.Have(
						"x is an n-vector, U being open",
						"vec⟨n⟩(x)",
						By(open, inU, At(euclidean_topology.OpenIffNorm, n, U)))
					xM := proof.Inhabit(b.VecAs[Real, DimN]("x"), xVec)
					segment := b.Have(
						"the segment {x} × [0, 1] lies in W",
						"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							during := c.Assume()
							c.Show(
								"(x, t) is a point of the cylinder",
								By(inU, during, cylinder.At(x, t)))
						}))

					integral := b.Have(
						"(a) K(dω) at (x, P) is the integral of dω along the time line",
						"vec_form_homotopy⟨n⟩(U, k + 1, vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω), x, P) = "+
							"real_integral(λt:real. "+
							"        vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω, «append»(x, t), «time frame»(k + 1, P)), "+
							"    &0, "+
							"    &1)",
						Unfold(HomotopyDef),
						Simp(Fwd(inU)),
						Refl())

					split := b.Have(
						"(b) on the time line dω splits by its omitted column",
						Statement{
							Binders:    "∀t:real.",
							Hypotheses: []string{"&0 ≤ t ∧ t ≤ &1"},
							Conclusion: "«dF»(t) - Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «g»(i, r, t) = " +
								"vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω, «append»(x, t), «time frame»(k + 1, P))",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							during := c.Assume()
							c.Show(
								"at (x, t), a point of W, dω is the time derivative of F minus the signed space partials",
								By(
									during,
									segment.At(t),
									At(ExteriorDerivativeTimeFrame, n, k, W, ω, c.TermAs[Fun[Nat, Real]]("«append»(x, t)"), P)))
						}))

					column := b.Have(
						"each term of an inner sum of dKω is P(r, i) times the integral of the integrand's partial",
						Statement{
							Binders:    "∀i r:num.",
							Hypotheses: []string{"r < n"},
							Conclusion: "P(r, i) * " +
								"partial_derivative(λy:(num → real). vec_form_homotopy⟨n⟩(U, k, ω, y, «omit»(P, k, i)), r, x) = " +
								"P(r, i) * «G»(i, r)",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							r := c.FixAs[Nat]("r")
							below := c.Assume()
							c.Show(
								"K at P with column i omitted is differentiated under the integral sign",
								By(
									open,
									form,
									cylinder,
									below,
									inU,
									At(HomotopyPartialDerivative, n, k, U, W, ω,
										c.TermAs[Fun2[Nat, Nat, Real]]("«omit»(P, k, i)"), r, x)))
						}))
					columns := b.Have(
						"so each inner sum of dKω is a sum of integrals",
						"∀i:num. "+
							"    Σ_{r<n} P(r, i) * "+
							"    partial_derivative(λy:(num → real). vec_form_homotopy⟨n⟩(U, k, ω, y, «omit»(P, k, i)), "+
							"        r, "+
							"        x) = "+
							"    Σ_{r<n} P(r, i) * «G»(i, r)",
						b.ForEach(func(i *Expr[Nat]) Action { return By(column.At(i), real_sum.Congruence) }))
					dK := b.Have(
						"(c) dKω at (x, P) is the double sum of integrals",
						"vec_exterior_derivative⟨n⟩(U, k, vec_form_homotopy⟨n⟩(U, k, ω), x, P) = "+
							"Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r)",
						Unfold(vec_form.ExteriorDerivativeDef),
						Simp(Fwd(inU)),
						Simp(Fwd(columns)),
						Refl())

					integrable := b.Have(
						"each space partial of the integrand is integrable along the time line",
						"∀i r:num. r < n ⇒ real_has_integral(λt:real. «g»(i, r, t), &0, &1, «G»(i, r))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							r := c.FixAs[Nat]("r")
							rBelow := c.Assume()
							spaceRow := c.Have(
								"r lies below n + 1",
								"r < n + 1",
								ByArith(rBelow))
							integrandAt := c.TermAs[Fun[Fun[Nat, Real], Real]](
								"λz:(num → real). ω(z, «time frame»(k, «omit»(P, k, i)))")
							partial := c.TermAs[Fun[Fun[Nat, Real], Real]](
								"partial_derivative(λz:(num → real). ω(z, «time frame»(k, «omit»(P, k, i))), r)")
							pointwise := c.Simplified(
								c.Have(
									"the partial along e_r is of class 0, continuous at every point of W, being smooth there",
									"vec_continuously_differentiable_on⟨n + 1⟩(W, "+
										"    0, "+
										"    partial_derivative(λz:(num → real). ω(z, «time frame»(k, «omit»(P, k, i))), r))",
									By(
										spaceRow,
										form,
										vec_form.FormValueSmooth.At(nPlus, kPlus, W, ω,
											c.TermAs[Fun2[Nat, Nat, Real]]("«time frame»(k, «omit»(P, k, i))")),
										vec_smooth.SmoothPartial.At(nPlus, W, integrandAt, r),
										vec_smooth.SmoothOnDef)),
								Fwd(vec_smooth.ContinuouslyDifferentiableOnDef))
							continuous := c.Have(
								"so it is continuous along the time line",
								"real_continuous_on(⟦&0, &1⟧, λt:real. «g»(i, r, t))",
								By(pointwise, segment, euclidean_topology.AppendSliceContinuous.At(W, partial, xM, zero, one)))
							c.Show(
								"a continuous function on [0, 1] has its integral",
								By(
									continuous,
									real_integral.ContinuousHasIntegral.At(
										c.TermAs[Fun[Real, Real]]("λt:real. «g»(i, r, t)"),
										zero, one)))
						}))
					inner := b.Have(
						"each inner sum integrates term by term",
						"∀i:num. "+
							"    real_has_integral(λt:real. Σ_{r<n} P(r, i) * «g»(i, r, t), "+
							"        &0, "+
							"        &1, "+
							"        Σ_{r<n} P(r, i) * «G»(i, r))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							scaled := c.Have(
								"each term is a scaled integral",
								"∀r:num. r < n ⇒ real_has_integral(λt:real. P(r, i) * «g»(i, r, t), &0, &1, P(r, i) * «G»(i, r))",
								Derive(func(d *Argument) {
									r := d.FixAs[Nat]("r")
									rBelow := d.Assume()
									d.Show(
										"scale the integral of the partial by P(r, i)",
										By(
											rBelow,
											integrable.At(i, r),
											real_integral.HasIntegralScale.At(
												d.TermAs[Fun[Real, Real]]("λt:real. «g»(i, r, t)"),
												zero, one,
												d.TermAs[Real]("«G»(i, r)"),
												d.TermAs[Real]("P(r, i)"))))
								}))
							c.Show(
								"the sum over the n rows",
								By(
									scaled,
									At(sumIntegral,
										c.TermAs[Fun2[Nat, Real, Real]]("λr:num. λt:real. P(r, i) * «g»(i, r, t)"),
										c.TermAs[Fun[Nat, Real]]("λr:num. P(r, i) * «G»(i, r)"),
										zero, one, n)))
						}))
					signed := b.Have(
						"each signed inner sum integrates to its signed integral",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < k + 1"},
							Conclusion: "real_has_integral(λt:real. (-&1) ^ i * Σ_{r<n} P(r, i) * «g»(i, r, t), " +
								"    &0, " +
								"    &1, " +
								"    (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r))",
						},
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Assume()
							c.Show(
								"scale by the sign of column i",
								By(
									inner.At(i),
									real_integral.HasIntegralScale.At(
										c.TermAs[Fun[Real, Real]]("λt:real. Σ_{r<n} P(r, i) * «g»(i, r, t)"),
										zero, one,
										c.TermAs[Real]("Σ_{r<n} P(r, i) * «G»(i, r)"),
										c.TermAs[Real]("(-&1) ^ i"))))
						}))
					spaceTerms := b.Have(
						"(d) the double sum integrates to the double sum of integrals",
						"real_has_integral(λt:real. Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «g»(i, r, t), "+
							"    &0, "+
							"    &1, "+
							"    Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r))",
						By(
							signed,
							At(sumIntegral,
								b.TermAs[Fun2[Nat, Real, Real]]("λi:num. λt:real. (-&1) ^ i * Σ_{r<n} P(r, i) * «g»(i, r, t)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r)"),
								zero, one, kPlus)))

					endpoints := b.Have(
						"(e) the time derivative integrates to the difference of the endpoint values",
						"real_has_integral(«dF», &0, &1, «F»(&1) - «F»(&0))",
						By(
							form,
							xVec,
							segment,
							vec_form.FormValueSmooth.At(nPlus, kPlus, W, ω, b.TermAs[Fun2[Nat, Nat, Real]]("«cut»(P, k + 1)")),
							vec_smooth.SmoothOnDef,
							At(vec_smooth.TimeLineNewtonLeibniz, n, W, onBlock, x)))
					combined := b.Have(
						"so dω along the time line integrates to the endpoint difference minus dKω",
						"real_has_integral(λt:real. "+
							"        vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω, «append»(x, t), «time frame»(k + 1, P)), "+
							"    &0, "+
							"    &1, "+
							"    «F»(&1) - «F»(&0) - Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r))",
						By(
							split,
							endpoints,
							spaceTerms,
							real_integral.HasIntegralSub.At(
								b.TermAs[Fun[Real, Real]]("«dF»"),
								b.TermAs[Fun[Real, Real]]("λt:real. Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «g»(i, r, t)"),
								zero, one,
								b.TermAs[Real]("«F»(&1) - «F»(&0)"),
								b.TermAs[Real]("Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r)")),
							real_integral.HasIntegralCongruence))
					kd := b.Have(
						"so K(dω) at (x, P) is the endpoint difference minus dKω",
						"vec_form_homotopy⟨n⟩(U, k + 1, vec_exterior_derivative⟨n + 1⟩(W, k + 1, ω), x, P) = "+
							"«F»(&1) - «F»(&0) - Σ_{i<k + 1} (-&1) ^ i * Σ_{r<n} P(r, i) * «G»(i, r)",
						By(integral, combined, real_integral.HasIntegralValue))

					atOne := b.Have(
						"(f) at time 1 the pullback reads ω at (x, 1) on P's block",
						"vec_form_pullback⟨n, n + 1⟩(U, k + 1, λy:(num → real). «append»(y, &1), ω, x, P) = «F»(&1)",
						By(inU, At(PullbackAppend, n, kPlus, U, one, ω, x, P)))
					atZero := b.Have(
						"and at time 0 at (x, 0)",
						"vec_form_pullback⟨n, n + 1⟩(U, k + 1, λy:(num → real). «append»(y, &0), ω, x, P) = «F»(&0)",
						By(inU, At(PullbackAppend, n, kPlus, U, zero, ω, x, P)))
					b.Show(
						"dKω + K(dω) is the endpoint difference",
						ByArith(dK, kd, atOne, atZero))
				})
		})
	}),
})}

// HomotopyOperatorZeroDegree — for a 0-form ω near U × [0, 1], K(dω) = j₁*ω − j₀*ω.
// Fix x in U and a frame P. At degree zero the time frame of P is the single
// column e_n, so dω there is the derivative along e_n of z ↦ ω(z, ∅), the
// form's smooth coefficient; along the time line it integrates to its change
// from (x, 0) to (x, 1), and the two pullbacks read ω there on P cut to no
// columns, the empty frame.
var HomotopyOperatorZeroDegree = homotopyOperatorZeroDegreeThm{family.Add(registry.ProofEntry{
	Name: "HomotopyOperatorZeroDegree",
	Key:  "prop_8f9f56de9bf41030",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀U W:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_form_on⟨n + 1⟩(W, 0, ω)",
			"∀x:(num → real). ∀t:real. x ∈ U ∧ &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
		},
		Conclusion: "vec_form_homotopy⟨n⟩(U, 0, vec_exterior_derivative⟨n + 1⟩(W, 0, ω)) = " +
			"(λx:(num → real). λP:(num → num → real). " +
			"    vec_form_pullback⟨n, n + 1⟩(U, 0, λy:(num → real). «append»(y, &1), ω, x, P) - " +
			"    vec_form_pullback⟨n, n + 1⟩(U, 0, λy:(num → real). «append»(y, &0), ω, x, P))",
	}, func(a *Argument, n *Expr[Nat], U, W *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real], open, form, cylinder Fact) {
		a.Do(Funext())
		x := a.FixAs[Fun[Nat, Real]]("x")
		P := a.FixAs[Fun2[Nat, Nat, Real]]("P")
		a.Cases(a.Term("x ∈ U"))
		a.Otherwise(
			"off U both sides vanish",
			func(b *Argument, outside Fact) {
				b.Show(
					"each definition is zero off U",
					Simp(Fwd(HomotopyDef), Fwd(vec_form.PullbackDef), Fwd(outside)),
					By(real_ring.SubRefl))
			})
		a.When(
			"on U the two sides agree at (x, P)",
			func(b *Argument, inU Fact) {
				zero, one := b.TermAs[Real]("&0"), b.TermAs[Real]("&1")
				nPlus, noColumns := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("0")
				coefficient := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «empty frame»)")
				openW := b.Have(
					"W is open, ω being a form on it",
					"W ∈ euclidean_topology(n + 1)",
					By(form, vec_form.FormOnDef))
				xVec := b.Have(
					"x is an n-vector, U being open",
					"vec⟨n⟩(x)",
					By(open, inU, At(euclidean_topology.OpenIffNorm, n, U)))
				segment := b.Have(
					"the segment {x} × [0, 1] lies in W",
					"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «append»(x, t) ∈ W",
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						during := c.Assume()
						c.Show(
							"(x, t) is a point of the cylinder",
							By(inU, during, cylinder.At(x, t)))
					}))
				smooth := b.Have(
					"the coefficient z ↦ ω(z, ∅) of the 0-form is smooth on W",
					"vec_smooth_on⟨n + 1⟩(W, λz:(num → real). ω(z, «empty frame»))",
					By(openW, form, At(vec_form.FormZeroDegree, nPlus, W, ω)))
				integral := b.Have(
					"K(dω) at (x, P) is the integral of dω along the time line",
					"vec_form_homotopy⟨n⟩(U, 0, vec_exterior_derivative⟨n + 1⟩(W, 0, ω), x, P) = "+
						"real_integral( "+
						"    λt:real. vec_exterior_derivative⟨n + 1⟩(W, 0, ω, «append»(x, t), «time frame»(0, P)), &0, &1)",
					Unfold(HomotopyDef),
					Simp(Fwd(inU)),
					Refl())
				single := b.Have(
					"a sum over the single column 0 is its term at 0",
					"∀f:(num → real). Σ_{j<0 + 1} f(j) = f(0)",
					Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)),
					By(real_ring.AddAC, real_ring.AddRightId))
				below := b.Have(
					"n lies below n + 1",
					"n < n + 1",
					ByArith())
				integrand := b.Have(
					"the time frame at degree zero is the column e_n, so dω there is the derivative along e_n",
					Statement{
						Binders:    "∀t:real.",
						Hypotheses: []string{"&0 ≤ t", "t ≤ &1"},
						Conclusion: "partial_derivative(λz:(num → real). ω(z, «empty frame»), n, «append»(x, t)) = " +
							"vec_exterior_derivative⟨n + 1⟩(W, 0, ω, «append»(x, t), «time frame»(0, P))",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						during := c.Assume()
						inW := c.Have(
							"(x, t) lies in W",
							"«append»(x, t) ∈ W",
							By(during, segment.At(t)))
						rates := c.TermAs[Fun[Nat, Real]](
							"λr:num. partial_derivative(λz:(num → real). ω(z, «empty frame»), r, «append»(x, t))")
						c.Do(Unfold(vec_form.ExteriorDerivativeDef), Simp(Fwd(inW)), Simp(Fwd(single)), Arith())
						c.Show(
							"the sum of the partials against e_n picks out the one along e_n",
							By(
								below,
								At(dot.BasisVectorLeft.Read(real_ring.CommRing), nPlus, n, rates),
								At(dot.DotDef.Inst[Real](),
									c.TermAs[Op[Real]]("real_add"),
									c.TermAs[Op[Real]]("real_mul"),
									nPlus,
									c.TermAs[Fun[Nat, Real]]("basis_vector(n)"),
									rates),
								real_sum.RealSumDef))
					}))
				endpoints := b.Have(
					"Newton–Leibniz: the time derivative integrates to the change of ω(·, ∅) along the time line",
					"real_has_integral( "+
						"    λt:real. partial_derivative(λz:(num → real). ω(z, «empty frame»), n, «append»(x, t)), "+
						"    &0, "+
						"    &1, "+
						"    ω(«append»(x, &1), «empty frame») - ω(«append»(x, &0), «empty frame»))",
					By(
						smooth,
						vec_smooth.SmoothOnDef,
						xVec,
						segment,
						At(vec_smooth.TimeLineNewtonLeibniz, n, W, coefficient, x)))
				transported := b.Have(
					"so dω along the time line integrates to the same difference",
					"real_has_integral( "+
						"    λt:real. vec_exterior_derivative⟨n + 1⟩(W, 0, ω, «append»(x, t), «time frame»(0, P)), "+
						"    &0, "+
						"    &1, "+
						"    ω(«append»(x, &1), «empty frame») - ω(«append»(x, &0), «empty frame»))",
					By(integrand, endpoints, real_integral.HasIntegralCongruence))
				kd := b.Have(
					"so K(dω) at (x, P) is the change of ω(·, ∅) from (x, 0) to (x, 1)",
					"vec_form_homotopy⟨n⟩(U, 0, vec_exterior_derivative⟨n + 1⟩(W, 0, ω), x, P) = "+
						"ω(«append»(x, &1), «empty frame») - ω(«append»(x, &0), «empty frame»)",
					By(integral, transported, real_integral.HasIntegralValue))
				atOne := b.Have(
					"the pullback at time 1 reads ω at (x, 1) on P cut to no columns, the empty frame",
					"vec_form_pullback⟨n, n + 1⟩(U, 0, λy:(num → real). «append»(y, &1), ω, x, P) = "+
						"ω(«append»(x, &1), «empty frame»)",
					Cite(PullbackAppend, n, noColumns, U, one, ω, x, P),
					Arith(),
					TrivialNormalized())
				atZero := b.Have(
					"and the pullback at time 0 at (x, 0)",
					"vec_form_pullback⟨n, n + 1⟩(U, 0, λy:(num → real). «append»(y, &0), ω, x, P) = "+
						"ω(«append»(x, &0), «empty frame»)",
					Cite(PullbackAppend, n, noColumns, U, zero, ω, x, P),
					Arith(),
					TrivialNormalized())
				b.Show(
					"K(dω) is the difference of the two pullbacks",
					ByArith(kd, atOne, atZero))
			})
	}),
})}
