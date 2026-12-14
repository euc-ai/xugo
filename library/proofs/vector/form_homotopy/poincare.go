// The Poincaré lemma on a smoothly contractible set of ℝⁿ: a closed form of
// positive degree is exact, and a closed 0-form is constant. The homotopy
// operator applied to the pullback of the form along the contraction does it.

package form_homotopy

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PoincareLemma — on a smoothly contractible set O of ℝⁿ every closed form of
// positive degree is exact and every closed 0-form is constant. Pull the form
// back along the contraction h: at time 1 the pullback is the form itself, h
// being the identity there, and at time 0 it is the pullback along the constant
// map to p, which kills a form of positive degree and reads a 0-form at p. The
// pullback is closed with the form, so the homotopy formula dK + Kd = j₁* − j₀*
// makes the form d of the homotopy term, and in degree zero equal to its value
// at p.
var PoincareLemma = poincareLemmaThm{family.Add(registry.ProofEntry{
	Name: "PoincareLemma",
	Key:  "prop_12cf6643602f0b2f",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀O:set(num → real).",
		Hypotheses: []string{"vec_smoothly_contractible⟨n⟩(O)"},
		Conclusion: "(∀k:num. ∀ω:((num → real) → (num → num → real) → real). " +
			"    vec_form_on⟨n⟩(O, k + 1, ω) ∧ vec_exterior_derivative⟨n⟩(O, k + 1, ω) = «zero» ⇒ " +
			"    ∃η:((num → real) → (num → num → real) → real). " +
			"        vec_form_on⟨n⟩(O, k, η) ∧ vec_exterior_derivative⟨n⟩(O, k, η) = ω) ∧ " +
			"(∀ω:((num → real) → (num → num → real) → real). " +
			"    vec_form_on⟨n⟩(O, 0, ω) ∧ vec_exterior_derivative⟨n⟩(O, 0, ω) = «zero» ⇒ " +
			"    ∃a:real. ω = λx:(num → real). λP:(num → num → real). COND(x ∈ O, a, &0))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		appendSmooth := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀U:set(num → real). ∀t:real.",
			Hypotheses: []string{"U ∈ euclidean_topology(n)"},
			Conclusion: "vec_smooth_map_on⟨n, n + 1⟩(U, λy:(num → real). «append»(y, t))",
		}, func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], t *Expr[Real], open Fact) {
			vectors := a.Have(
				"U holds only n-vectors",
				"U ⊆ {u:num → real | vec⟨n⟩(u)}",
				By(open, euclidean_topology.OpenSubsetSpace))
			a.Do(
				Unfold(vec_smooth.SmoothMapOnDef),
				SplitConj(
					Case(
						"appending t to an n-vector gives an (n + 1)-vector",
						BySets(vectors, euclidean_topology.AppendCoordinateVec)),
					Case(
						"each coordinate is the constant t or a coordinate of y",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Assume()
							b.Cases(b.Term("i = n"))
							b.When(
								"at coordinate n the constant t",
								func(c *Argument, last Fact) {
									c.Show(
										"a constant is smooth",
										By(last, vectors, vec_smooth.SmoothConst))
								})
							b.Otherwise(
								"below n the coordinate y(i)",
								func(c *Argument, earlier Fact) {
									c.Show(
										"a coordinate is smooth",
										By(earlier, vectors, At(vec_smooth.SmoothCoordinate, n, U, i)))
								})
						}))))
		})
		constantPullback := ctx.Lemma(Statement{
			Binders: "∀n m k:num. " +
				"∀U V:set(num → real). " +
				"∀p:(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real).",
			Hypotheses: []string{"vec_form_on⟨m⟩(V, k + 1, ω)"},
			Conclusion: "vec_form_pullback⟨n, m⟩(U, k + 1, λx:(num → real). p, ω) = «zero»",
		}, func(
			a *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			p *Expr[Fun[Nat, Real]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			form Fact,
		) {
			linear := a.Have(
				"ω at p is linear in its first column, which may be taken zero",
				"ω(p, «with column»(«empty frame», 0, λi:num. &1 * &0 + &0)) = "+
					"&1 * ω(p, «with column»(«empty frame», 0, λi:num. &0)) + "+
					"ω(p, «with column»(«empty frame», 0, λi:num. &0))",
				By(
					form,
					a.Have(
						"the degree k + 1 has a first column",
						"0 < k + 1",
						ByArith()),
					At(vec_form.FormAlternating, m, a.TermAs[Nat]("k + 1"), V, ω, p)))
			vanishes := a.Have(
				"so ω vanishes at p on the zero frame",
				"ω(p, «empty frame») = &0",
				ByArith(linear))
			flat := a.Have(
				"the Jacobian of a constant map is zero",
				"∀x:(num → real). ∀i j:num. vec_jacobian_matrix⟨n, m⟩(λy:(num → real). p, x, i, j) = &0",
				By(
					vec_smooth.JacobianMatrixDef,
					vec_smooth.PartialDerivativeConst,
					vec_smooth.PartialDerivativeValue))
			image := a.Have(
				"so the Jacobian carries every frame to the zero frame",
				"∀x:(num → real). ∀Q:(num → num → real). "+
					"    matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(λy:(num → real). p, x), Q) = «empty frame»",
				Derive(func(b *Argument) {
					b.Do(Funext())
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("Q")
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					row := b.Have(
						"each row of the Jacobian is the zero vector",
						"vec_jacobian_matrix⟨n, m⟩(λy:(num → real). p, x, i) = vec_zero",
						By(flat, vec_space.VecZeroDef))
					b.Show(
						"the zero vector pairs to zero",
						By(row, matrix.MatrixMulDef, dot.ZeroLeft.Read(real_ring.CommRing)))
				}))
			a.Do(Funext())
			a.FixAs[Fun[Nat, Real]]("x")
			a.FixAs[Fun2[Nat, Nat, Real]]("P")
			a.Show(
				"the pullback reads ω at p on the zero frame",
				By(image, form, vanishes, vec_form.PullbackDef))
		})
		agreeingPullback := ctx.Lemma(Statement{
			Binders: "∀n m k:num. " +
				"∀U:set(num → real). " +
				"∀f g:((num → real) → num → real). " +
				"∀ω:((num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"∀x:(num → real). x ∈ U ⇒ f(x) = g(x)",
			},
			Conclusion: "vec_form_pullback⟨n, m⟩(U, k, f, ω) = vec_form_pullback⟨n, m⟩(U, k, g, ω)",
		}, func(
			a *Argument,
			n, m, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f, g *Arrow2[Fun[Nat, Real], Nat, Real],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			open, agree Fact,
		) {
			a.Do(Funext())
			x := a.FixAs[Fun[Nat, Real]]("x")
			a.FixAs[Fun2[Nat, Nat, Real]]("P")
			a.Cases(a.Term("x ∈ U"))
			a.When(
				"on U the two maps agree near x, so have one value and one Jacobian there",
				func(b *Argument, inU Fact) {
					b.Show(
						"the two pullbacks read ω at one point on one frame",
						By(open, agree, inU, vec_form.PullbackDef, At(vec_smooth.JacobianOpenLocal, n, m, U, f, g, x)))
				})
			a.Otherwise(
				"off U both pullbacks vanish",
				func(b *Argument, outside Fact) {
					b.Show(
						"each pullback is zero off U",
						By(outside, vec_form.PullbackDef))
				})
		})
		homotopyOfZero := ctx.Lemma(
			"∀n k:num. ∀U:set(num → real). vec_form_homotopy⟨n⟩(U, k, «zero») = «zero»",
			func(a *Argument, n, k *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]]) {
				zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
				integral := a.Have(
					"the zero function integrates to zero",
					"real_integral(λt:real. &0, &0, &1) = &0",
					By(
						At(real_integral.HasIntegralConst, zero, one, zero),
						real_integral.HasIntegralValue,
						real_ring.MulLeftZero))
				a.Do(Funext())
				a.Show(
					"K integrates the zero function",
					By(integral, HomotopyDef))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			O *Expr[Set[Fun[Nat, Real]]],
			contractible Fact,
		) {
			N, h, p, contraction := a.Unpack3(
				a.Unfolded(contractible, vec_smooth.SmoothlyContractibleDef), "N", "h", "p")
			parts := a.Conjuncts(
				contraction,
				"N is open in ℝⁿ⁺¹",
				"N holds O × [0, 1]",
				"h is smooth on N",
				"h maps N into O",
				"h is the identity at time 1 and the constant p at time 0")
			nPlus := a.TermAs[Nat]("n + 1")
			fixes := a.Have(
				"h after the slice at time 1 fixes each point of O",
				"∀x:(num → real). x ∈ O ⇒ (h ∘ (λy:(num → real). «append»(y, &1)))(x) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inO := b.Assume()
					b.Show(
						"h is the identity at time 1",
						By(inO, parts[4].At(x), functions.ComposeApply))
				}))
			collapses := a.Have(
				"h after the slice at time 0 sends each point of O to p",
				"∀x:(num → real). x ∈ O ⇒ (h ∘ (λy:(num → real). «append»(y, &0)))(x) = p",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inO := b.Assume()
					b.Show(
						"h is the constant p at time 0",
						By(inO, parts[4].At(x), functions.ComposeApply))
				}))
			transport := a.Have(
				"the pullback of a form along h is a form on N; at time 1 it is "+
					"the form, and at time 0 its pullback along the constant map to p",
				Statement{
					Binders:    "∀k:num. ∀ω:((num → real) → (num → num → real) → real).",
					Hypotheses: []string{"vec_form_on⟨n⟩(O, k, ω)"},
					Conclusion: "vec_form_on⟨n + 1⟩(N, k, vec_form_pullback⟨n + 1, n⟩(N, k, h, ω)) ∧ " +
						"vec_form_pullback⟨n, n + 1⟩(O, " +
						"    k, " +
						"    λy:(num → real). «append»(y, &1), " +
						"    vec_form_pullback⟨n + 1, n⟩(N, k, h, ω)) = " +
						"ω ∧ " +
						"vec_form_pullback⟨n, n + 1⟩(O, " +
						"    k, " +
						"    λy:(num → real). «append»(y, &0), " +
						"    vec_form_pullback⟨n + 1, n⟩(N, k, h, ω)) = " +
						"vec_form_pullback⟨n, n⟩(O, k, λx:(num → real). p, ω)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					ω := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω")
					form := b.Assume()
					open := b.Have(
						"O is open, ω being a form on it",
						"O ∈ euclidean_topology(n)",
						By(form, vec_form.FormOnDef))
					pulled := b.Have(
						"the pullback along h is a form on N",
						"vec_form_on⟨n + 1⟩(N, k, vec_form_pullback⟨n + 1, n⟩(N, k, h, ω))",
						By(parts[0], parts[2], parts[3], form, At(vec_form.PullbackForm, nPlus, n, k, N, O, h, ω)))
					one, zero := b.TermAs[Real]("&1"), b.TermAs[Real]("&0")
					atTime := b.Have(
						"at a time t in [0, 1] the pullback is ω pulled back along h after the slice at t",
						Statement{
							Binders:    "∀t:real.",
							Hypotheses: []string{"&0 ≤ t", "t ≤ &1"},
							Conclusion: "vec_form_pullback⟨n, n + 1⟩(O, " +
								"    k, " +
								"    λy:(num → real). «append»(y, t), " +
								"    vec_form_pullback⟨n + 1, n⟩(N, k, h, ω)) = " +
								"vec_form_pullback⟨n, n⟩(O, k, h ∘ (λy:(num → real). «append»(y, t)), ω)",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[Real]("t")
							inRange := c.Assume()
							inN := c.Have(
								"the slice at time t lies in N",
								"∀x:(num → real). x ∈ O ⇒ «append»(x, t) ∈ N",
								By(parts[1], inRange))
							c.Show(
								"pulling back along h and then the slice is pulling back along their composite",
								By(
									inN,
									open,
									parts[0],
									parts[2],
									form,
									At(appendSmooth, n, O, t),
									At(
										vec_form.PullbackCompose,
										n,
										nPlus,
										n,
										k,
										O,
										N,
										O,
										c.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λy:(num → real). «append»(y, t)"),
										h,
										ω)))
						}))
					identity := b.Have(
						"h after the slice at time 1 is the identity on O",
						"vec_form_pullback⟨n, n⟩(O, k, h ∘ (λy:(num → real). «append»(y, &1)), ω) = ω",
						By(
							open,
							fixes,
							form,
							At(agreeingPullback,
								n, n, k, O,
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("h ∘ (λy:(num → real). «append»(y, &1))"),
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). x"),
								ω),
							At(vec_form.PullbackIdentity, n, k, O, ω)))
					constant := b.Have(
						"h after the slice at time 0 is the constant map to p on O",
						"vec_form_pullback⟨n, n⟩(O, k, h ∘ (λy:(num → real). «append»(y, &0)), ω) = "+
							"vec_form_pullback⟨n, n⟩(O, k, λx:(num → real). p, ω)",
						By(
							open,
							collapses,
							At(agreeingPullback,
								n, n, k, O,
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("h ∘ (λy:(num → real). «append»(y, &0))"),
								b.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("λx:(num → real). p"),
								ω)))
					b.Show(
						"the three facts",
						By(
							pulled,
							atTime.At(one),
							identity,
							atTime.At(zero),
							constant,
							real_order_ring.ZeroLessEqOne,
							real_order_ring.LessEqRefl.At(one),
							real_order_ring.LessEqRefl.At(zero)))
				}))
			closedTransport := a.Have(
				"the pullback along h of a closed form is closed",
				Statement{
					Binders: "∀k:num. ∀ω:((num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"vec_form_on⟨n⟩(O, k, ω)",
						"vec_exterior_derivative⟨n⟩(O, k, ω) = «zero»",
					},
					Conclusion: "vec_exterior_derivative⟨n + 1⟩(N, k, vec_form_pullback⟨n + 1, n⟩(N, k, h, ω)) = " +
						"«zero»",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					ω := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω")
					closed := b.Assume()
					b.Show(
						"d commutes with the pullback, and the pullback of the zero form is zero",
						By(
							closed,
							parts[0],
							parts[2],
							parts[3],
							At(vec_form.PullbackExteriorDerivative, nPlus, n, k, N, O, h, ω),
							vec_form.PullbackDef))
				}))
			positive := a.Have(
				"a closed form of positive degree is exact",
				Statement{
					Binders: "∀k:num. ∀ω:((num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"vec_form_on⟨n⟩(O, k + 1, ω)",
						"vec_exterior_derivative⟨n⟩(O, k + 1, ω) = «zero»",
					},
					Conclusion: "∃η:((num → real) → (num → num → real) → real). " +
						"    vec_form_on⟨n⟩(O, k, η) ∧ vec_exterior_derivative⟨n⟩(O, k, η) = ω",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					ω := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω")
					given := b.Conjuncts(
						b.Assume(),
						"ω is a form of degree k + 1 on O",
						"ω is closed")
					form, closed := given[0], given[1]
					kPlus := b.TermAs[Nat]("k + 1")
					θ := b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
						"vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω)")
					open := b.Have(
						"O is open, ω being a form on it",
						"O ∈ euclidean_topology(n)",
						By(form, vec_form.FormOnDef))
					ends := b.Conjuncts(
						GroupPremises(form, transport.At(kPlus, ω)),
						"θ, the pullback of ω along h, is a form on N",
						"θ at time 1 is ω",
						"θ at time 0 is ω pulled back along the constant map")
					flat := b.Have(
						"θ is closed",
						"vec_exterior_derivative⟨n + 1⟩(N, k + 1, vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω)) = «zero»",
						By(form, closed, closedTransport.At(kPlus, ω)))
					killed := b.Have(
						"the constant map kills ω, its degree being positive",
						"vec_form_pullback⟨n, n⟩(O, k + 1, λx:(num → real). p, ω) = «zero»",
						By(form, At(constantPullback, n, n, k, O, O, p, ω)))
					b.Take(b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
						"vec_form_homotopy⟨n⟩(O, k, vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω))"))
					b.Do(SplitConj(
						Case(
							"the homotopy term Kθ is a form of degree k on O",
							By(open, ends[0], parts[1], At(HomotopyForm, n, k, O, N, θ))),
						Case(
							"and dKθ = ω",
							Derive(func(c *Argument) {
								c.Do(Funext())
								c.FixAs[Fun[Nat, Real]]("x")
								c.FixAs[Fun2[Nat, Nat, Real]]("P")

								formula := c.Have(
									"the homotopy formula dKθ + Kdθ = j₁*θ − j₀*θ at (x, P)",
									"vec_exterior_derivative⟨n⟩(O, "+
										"    k, "+
										"    vec_form_homotopy⟨n⟩(O, k, vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω)), "+
										"    x, "+
										"    P) + "+
										"vec_form_homotopy⟨n⟩(O, "+
										"    k + 1, "+
										"    vec_exterior_derivative⟨n + 1⟩(N, k + 1, vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω)), "+
										"    x, "+
										"    P) = "+
										"vec_form_pullback⟨n, n + 1⟩(O, "+
										"    k + 1, "+
										"    λy:(num → real). «append»(y, &1), "+
										"    vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω), "+
										"    x, "+
										"    P) - "+
										"vec_form_pullback⟨n, n + 1⟩(O, "+
										"    k + 1, "+
										"    λy:(num → real). «append»(y, &0), "+
										"    vec_form_pullback⟨n + 1, n⟩(N, k + 1, h, ω), "+
										"    x, "+
										"    P)",
									By(open, ends[0], parts[1], At(HomotopyOperator, n, k, O, N, θ)))
								c.Show(
									"Kdθ is K of zero, j₁*θ is ω and j₀*θ is zero",
									ByArith(formula, flat, ends[1], ends[2], killed, At(homotopyOfZero, n, kPlus, O)))
							})),
					))
				}))
			degreeZero := a.Have(
				"a closed 0-form is constant",
				Statement{
					Binders: "∀ω:((num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"vec_form_on⟨n⟩(O, 0, ω)",
						"vec_exterior_derivative⟨n⟩(O, 0, ω) = «zero»",
					},
					Conclusion: "∃a:real. ω = λx:(num → real). λP:(num → num → real). COND(x ∈ O, a, &0)",
				},
				Derive(func(b *Argument) {
					ω := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("ω")
					given := b.Conjuncts(
						b.Assume(),
						"ω is a 0-form on O",
						"ω is closed")
					form, closed := given[0], given[1]
					zeroDegree := b.TermAs[Nat]("0")
					θ := b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
						"vec_form_pullback⟨n + 1, n⟩(N, 0, h, ω)")
					open := b.Have(
						"O is open, ω being a form on it",
						"O ∈ euclidean_topology(n)",
						By(form, vec_form.FormOnDef))
					ends := b.Conjuncts(
						GroupPremises(form, transport.At(zeroDegree, ω)),
						"θ, the pullback of ω along h, is a 0-form on N",
						"θ at time 1 is ω",
						"θ at time 0 is ω pulled back along the constant map")
					flat := b.Have(
						"θ is closed",
						"vec_exterior_derivative⟨n + 1⟩(N, 0, vec_form_pullback⟨n + 1, n⟩(N, 0, h, ω)) = «zero»",
						By(form, closed, closedTransport.At(zeroDegree, ω)))
					b.Take(b.TermAs[Real]("ω(p, «empty frame»)"))
					b.Do(Funext())
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")

					atP := b.Have(
						"the pullback along the constant map reads ω at p, whatever the frame",
						"vec_form_pullback⟨n, n⟩(O, 0, λx:(num → real). p, ω, x, P) = COND(x ∈ O, ω(p, «empty frame»), &0)",
						By(open, form, vec_form.PullbackDef, At(vec_form.FormZeroDegree, n, O, ω)))
					formula := b.Have(
						"the homotopy formula Kdθ = j₁*θ − j₀*θ at (x, P)",
						"vec_form_homotopy⟨n⟩(O, "+
							"    0, "+
							"    vec_exterior_derivative⟨n + 1⟩(N, 0, vec_form_pullback⟨n + 1, n⟩(N, 0, h, ω)), "+
							"    x, "+
							"    P) = "+
							"vec_form_pullback⟨n, n + 1⟩(O, "+
							"    0, "+
							"    λy:(num → real). «append»(y, &1), "+
							"    vec_form_pullback⟨n + 1, n⟩(N, 0, h, ω), "+
							"    x, "+
							"    P) - "+
							"vec_form_pullback⟨n, n + 1⟩(O, "+
							"    0, "+
							"    λy:(num → real). «append»(y, &0), "+
							"    vec_form_pullback⟨n + 1, n⟩(N, 0, h, ω), "+
							"    x, "+
							"    P)",
						By(open, ends[0], parts[1], At(HomotopyOperatorZeroDegree, n, O, N, θ)))
					b.Show(
						"Kdθ is K of zero, j₁*θ is ω and j₀*θ is ω's value at p",
						ByArith(formula, flat, ends[1], ends[2], atP, At(homotopyOfZero, n, zeroDegree, O)))
				}))
			a.Show(
				"both degrees",
				By(positive, degreeZero))
		})
	}),
})}
