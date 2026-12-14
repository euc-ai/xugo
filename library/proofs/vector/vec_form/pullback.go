// The pullback of a form along a smooth map between Euclidean open sets:
// it is a form, it is linear, the identity pulls a form back to itself and
// a composite pulls back as the composite of the pullbacks, and it commutes
// with the wedge product and the exterior derivative. Read on the Jacobian of
// an inner map it is the form on the Jacobian of the composite, and on the
// identity frame the form on the Jacobian.

package vec_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PullbackForm — the pullback of a k-form along a smooth map is a k-form.
// FormFromAlternating reduces this to the pullback's values: zero off U, and at
// a point x of U the form ω at f(x) on the frame J(x)·P, the Jacobian applied to
// P's n×k block. That frame reads only P's block; replacing column j of P by w
// replaces column j of the frame by J(x)·w, which is linear in w, so ω's
// linearity in each column carries over; two equal adjacent columns of P give
// two equal columns of the frame, where ω vanishes. At a fixed P the entries of
// the frame are sums of partials of f times constants, smooth on U, so the
// values are smooth by FormAlongSmoothMap.
var PullbackForm = pullbackFormThm{family.Add(registry.ProofEntry{
	Name: "PullbackForm",
	Key:  "prop_fde4d8e760795cfe",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_form_on⟨m⟩(V, k, ω)",
		},
		Conclusion: "vec_form_on⟨n⟩(U, k, vec_form_pullback⟨n, m⟩(U, k, f, ω))",
		Abbrev: Abbrev{
			{Name: "F", Text: "vec_form_pullback⟨n, m⟩(U, k, f, ω)"},
			{Name: "frame", Text: "λP:(num → num → real). λy:(num → real). " +
				"    matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, y), «cut»(P, k))"},
		},
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		open, smooth, maps, form Fact,
	) {
		outside := a.Have(
			"F vanishes off U",
			"∀x:(num → real). ∀P:(num → num → real). x ∉ U ⇒ «F»(x, P) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				off := b.Assume()
				b.Show(
					"PullbackDef's guard",
					Unfold(PullbackDef),
					Simp(Fwd(off)),
					Refl())
			}))
		block := a.Have(
			"on U, F reads only P's n×k block",
			Statement{
				Binders:    "∀x:(num → real). ∀P Q:(num → num → real).",
				Hypotheses: []string{"x ∈ U", "∀i j:num. i < n ∧ j < k ⇒ P(i, j) = Q(i, j)"},
				Conclusion: "«F»(x, P) = «F»(x, Q)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.FixAs[Fun2[Nat, Nat, Real]]("Q")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"P and Q agree on the n×k block")
				cut := b.Have(
					"so P and Q cut to their n×k blocks are equal",
					"(λi:num. λj:num. COND(i < n ∧ j < k, P(i, j), &0)) = "+
						"(λi:num. λj:num. COND(i < n ∧ j < k, Q(i, j), &0))",
					Funext(),
					By(given[1]))
				b.Show(
					"and the Jacobian acts on the same block",
					Unfold(PullbackDef),
					Simp(Fwd(given[0]), Fwd(cut)),
					Refl())
			}))
		linear := a.Have(
			"on U, F is linear in each column",
			Statement{
				Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num. ∀u v:(num → real). ∀c:real.",
				Hypotheses: []string{"x ∈ U", "j < k"},
				Conclusion: "«F»(x, «with column»(P, j, λi:num. c * u(i) + v(i))) = " +
					"c * «F»(x, «with column»(P, j, u)) + «F»(x, «with column»(P, j, v))",
			},
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				j := b.FixAs[Nat]("j")
				b.FixAs[Fun[Nat, Real]]("u")
				b.FixAs[Fun[Nat, Real]]("v")
				c := b.FixAs[Real]("c")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"j is a column of P")
				replaced := b.Have(
					"replacing column j of P by w replaces column j of the frame by J(x)·w",
					"∀w:(num → real). "+
						"    «frame»(«with column»(P, j, w), x) = "+
						"    «with column»(«frame»(P, x), j, λi:num. Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * w(r))",
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Real]]("w")
						d.Do(Funext())
						d.FixAs[Nat]("i")
						d.FixAs[Nat]("l")
						d.Do(Simp(Fwd(matrix.MatrixMulDef), Fwd(euclidean.DotIsSum), Fwd(matrix.TransposeDef)))
						d.Cases(d.Term("l = j"))
						d.When(
							"in column j, the replaced block's column is w below row n",
							func(e *Argument, same Fact) {
								termwise := e.Have(
									"the sums agree term by term below row n",
									Statement{
										Binders:    "∀r:num.",
										Hypotheses: []string{"r < n"},
										Conclusion: "vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * " +
											"COND(r < n ∧ l < k, «with column»(P, j, w, r, l), &0) = " +
											"vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * w(r)",
									},
									Derive(func(g *Argument) {
										g.FixAs[Nat]("r")
										below := g.Assume()
										g.Show(
											"l is the column j of the block",
											By(Normalized, given[1], same, below))
									}))
								e.Show(
									"so the sums agree",
									By(
										termwise,
										same,
										real_sum.Congruence.At(
											e.TermAs[Set[Nat]]("{r:num | r < n}"),
											e.TermAs[Fun[Nat, Real]]("λr:num. "+
												"    vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * "+
												"    COND(r < n ∧ l < k, «with column»(P, j, w, r, l), &0)"),
											e.TermAs[Fun[Nat, Real]]("λr:num. vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * w(r)"))))
							})
						d.Otherwise(
							"another column of the block is P's own",
							func(e *Argument, other Fact) {
								e.Show(
									"the replacement does not reach column l",
									By(other))
							})
					}))
				columns := b.Have(
					"the Jacobian acts linearly on the replaced column, row by row",
					"∀i:num. "+
						"    Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * (c * u(r) + v(r)) = "+
						"    c * Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * u(r) + "+
						"    Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * v(r)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						termwise := d.Have(
							"term by term, the product distributes",
							"∀r:num. "+
								"    vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * (c * u(r) + v(r)) = "+
								"    c * (vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * u(r)) + "+
								"    vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * v(r)",
							d.ForEach(func(r *Expr[Nat]) Action { return ByArith() }))
						regrouped := d.Have(
							"so the sums agree",
							"Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * (c * u(r) + v(r)) = "+
								"Σ_{r<n} (c * (vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * u(r)) + vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * v(r))",
							By(termwise, real_sum.CongruenceEverywhere))
						d.Show(
							"a finite sum is additive and commutes with a constant factor",
							By(regrouped, num_segment.FiniteBelowStrict.At(n), real_sum.Add, real_sum.ScalarLeft))
					}))
				frame := b.TermAs[Fun2[Nat, Nat, Real]]("«frame»(P, x)")
				linearity := b.Conjuncts(
					GroupPremises(form, FormAlternating.At(m, k, V, ω, f.Apply(x))),
					"ω(f(x), ·) reads only the m×k block of a frame",
					"ω(f(x), ·) is linear in each column",
					"ω(f(x), ·) vanishes on two equal columns")[1]
				b.Show(
					"ω at f(x) is linear in column j of the frame",
					Unfold(PullbackDef),
					Simp(Fwd(given[0]), Fwd(replaced), Fwd(columns)),
					By(
						given[1],
						linearity.At(
							frame,
							j,
							b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * u(r)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{r<n} vec_jacobian_matrix⟨n, m⟩(f, x, i, r) * v(r)"),
							c)))
			}))
		adjacent := a.Have(
			"on U, F vanishes on two equal adjacent columns",
			Statement{
				Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num.",
				Hypotheses: []string{"x ∈ U", "j + 1 < k", "∀i:num. P(i, j) = P(i, j + 1)"},
				Conclusion: "«F»(x, P) = &0",
			},
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				j := b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"x lies in U",
					"column j + 1 is a column of P",
					"columns j and j + 1 of P are equal")
				cut := b.Have(
					"so are columns j and j + 1 of P's n×k block",
					"(λr:num. COND(r < n ∧ j < k, P(r, j), &0)) = (λr:num. COND(r < n ∧ j + 1 < k, P(r, j + 1), &0))",
					Funext(),
					ByArith(given[1], given[2]))
				columns := b.Have(
					"so columns j and j + 1 of the frame are equal",
					"∀r:num. «frame»(P, x, r, j) = «frame»(P, x, r, j + 1)",
					b.ForEach(func(r *Expr[Nat]) Action {
						return Chain(Simp(Fwd(matrix.MatrixMulDef), Fwd(matrix.TransposeDef)), By(cut))
					}))
				order := b.Have(
					"and they are columns j < j + 1 below k",
					"j < j + 1 ∧ j + 1 < k",
					ByArith(given[1]))
				vanishing := b.Conjuncts(
					GroupPremises(form, FormAlternating.At(m, k, V, ω, f.Apply(x))),
					"ω(f(x), ·) reads only the m×k block of a frame",
					"ω(f(x), ·) is linear in each column",
					"ω(f(x), ·) vanishes on two equal columns")[2]
				b.Show(
					"ω at f(x) vanishes on the frame",
					Simp(Fwd(PullbackDef)),
					By(
						given[0],
						columns,
						order,
						vanishing.At(b.TermAs[Fun2[Nat, Nat, Real]]("«frame»(P, x)"), j, b.TermAs[Nat]("j + 1"))))
			}))
		values := a.Have(
			"at a fixed frame F's values are smooth on U",
			"∀Q:(num → num → real). vec_smooth_on⟨n⟩(U, λy:(num → real). «F»(y, Q))",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Real]]("Q")
				coordinates := b.Conjuncts(
					b.Unfolded(smooth, vec_smooth.SmoothMapOnDef),
					"f maps U into m-vectors",
					"each coordinate of f is smooth on U")[1]
				entries := b.Have(
					"the entries of the frame J(y)·Q are smooth on U",
					"∀i l:num. i < m ∧ l < k ⇒ vec_smooth_on⟨n⟩(U, λy:(num → real). «frame»(Q, y, i, l))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.FixAs[Nat]("l")
						bounds := c.Assume()
						c.Do(Simp(
							Fwd(matrix.MatrixMulDef),
							Fwd(euclidean.DotIsSum),
							Fwd(matrix.TransposeDef),
							Fwd(vec_smooth.JacobianMatrixDef)))
						terms := c.Have(
							"each term is a partial of a coordinate of f times a constant",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r < n"},
								Conclusion: "vec_smooth_on⟨n⟩(U, " +
									"    λy:(num → real). " +
									"        COND(i < m ∧ r < n, partial_derivative(λz:(num → real). f(z, i), r, y), &0) * " +
									"        COND(r < n ∧ l < k, Q(r, l), &0))",
							},
							Derive(func(d *Argument) {
								r := d.FixAs[Nat]("r")
								below := d.Assume()
								d.Show(
									"the partial of a smooth coordinate is smooth, and so is a constant",
									By(
										below,
										open,
										bounds,
										coordinates.At(i),
										euclidean_topology.OpenSubsetSpace.At(n, U),
										vec_smooth.SmoothPartial.At(n, U,
											d.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). f(z, i)"), r),
										vec_smooth.SmoothConst.At(n, U, d.TermAs[Real]("Q(r, l)")),
										vec_smooth.SmoothMul.At(n, U,
											d.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(λz:(num → real). f(z, i), r)"),
											d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). Q(r, l)"))))
							}))
						c.Show(
							"a finite sum of smooth functions is smooth",
							By(
								open,
								terms,
								vec_smooth.SmoothSum.At(n, U, n, c.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
									"λr:num. λy:(num → real). "+
										"    COND(i < m ∧ r < n, partial_derivative(λz:(num → real). f(z, i), r, y), &0) * "+
										"    COND(r < n ∧ l < k, Q(r, l), &0)"))))
					}))
				along := b.Have(
					"so ω along f on the frame J(y)·Q is smooth on U",
					"vec_smooth_on⟨n⟩(U, λy:(num → real). ω(f(y), «frame»(Q, y)))",
					By(
						open,
						smooth,
						maps,
						form,
						entries,
						At(FormAlongSmoothMap, n, m, k, U, V, f, ω,
							b.TermAs[Fun[Fun[Nat, Real], Fun2[Nat, Nat, Real]]]("λy:(num → real). «frame»(Q, y)"))))
				agree := b.Have(
					"on U it is F at Q",
					"∀y:(num → real). y ∈ U ⇒ ω(f(y), «frame»(Q, y)) = «F»(y, Q)",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("y")
						inside := c.Assume()
						c.Show(
							"PullbackDef inside U",
							Unfold(PullbackDef),
							Simp(Fwd(inside)),
							Refl())
					}))
				b.Show(
					"smoothness passes to a function agreeing with it on the open set U",
					By(
						open,
						agree,
						along,
						vec_smooth.SmoothCongruence.At(n, U,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ω(f(y), «frame»(Q, y))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «F»(y, Q)"))))
			}))
		a.Show(
			"FormFromAlternating",
			By(
				open,
				values,
				outside,
				block,
				linear,
				adjacent,
				FormFromAlternating.At(n, k, U, a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("«F»"))))
	}),
})}

// PullbackLinear — pulling back along f is a homomorphism of the modules
// of k-forms: the pullback of a form on V is a form on U (PullbackForm),
// and at each point of U it evaluates its argument at f(x) and a frame
// that does not depend on the argument, while off U it is 0; addition and
// scaling being pointwise, it carries sums and multiples to sums and
// multiples.
var PullbackLinear = pullbackLinearThm{family.Add(registry.ProofEntry{
	Name: "PullbackLinear",
	Key:  "prop_ebabccd56a7b28cf",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(m)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    vec_form_module⟨m⟩(V, k), " +
			"    vec_form_module⟨n⟩(U, k), " +
			"    vec_form_pullback⟨n, m⟩(U, k, f))",
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		openU, openV, smooth, into Fact,
	) {
		type point = Fun[Nat, Real]
		type frame = Fun2[Nat, Nat, Real]
		type kForm = Fun2[point, frame, Real]
		a.Show(
			"read through the pointwise operations of the form modules, the pullback is linear",
			Unfold(module_homomorphism.ModuleHomomorphismDef),
			Simp(Fwd(function_module.FunAddDef), Fwd(function_module.FunSmulDef)),
			SplitConjAll(
				Case(
					"the k-forms on V are a real module",
					By(openV, FormModule.At(m, k, V))),
				Case(
					"so are the k-forms on U",
					By(openU, FormModule.At(n, k, U))),
				Case(
					"the pullback of a k-form on V is a k-form on U",
					Derive(func(b *Argument) {
						α := b.FixAs[kForm]("α")
						formOnV := b.Assume()
						b.Show(
							"f is smooth and maps U into V",
							By(openU, smooth, into, formOnV, PullbackForm.At(k, U, V, f, α)))
					})),
				Case(
					"the pullback carries a sum to the sum of the pullbacks",
					Derive(func(b *Argument) {
						b.FixAs[kForm]("α")
						b.FixAs[kForm]("β")
						b.Assume()
						b.Show(
							"at each point x and frame P",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[point]("x")
								e.FixAs[frame]("P")
								e.Show(
									"off U both sides are 0, and on U both evaluate the sum at f(x) and the Jacobian frame",
									Simp(Fwd(PullbackDef)),
									ByArith())
							}))
					})),
				Case(
					"and a multiple to the multiple of the pullback",
					Derive(func(b *Argument) {
						b.FixAs[Real]("c")
						b.FixAs[kForm]("α")
						b.Assume()
						b.Show(
							"at each point x and frame P",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[point]("x")
								e.FixAs[frame]("P")
								e.Show(
									"off U both sides are 0, and on U both scale the value at f(x) and the Jacobian frame",
									Simp(Fwd(PullbackDef)),
									ByArith())
							}))
					}))))
	}),
})}

// PullbackIdentity — pulling back along the identity changes no form. Off U
// the pullback is zero by its guard, and so is ω by its definition. At x in U
// the Jacobian of the identity is its matrix (vec_smooth.LinearSmoothMap),
// whose row i < n is the basis vector e_i, so J·P reads P on the n × k block,
// which is all ω reads (FormAlternating).
var PullbackIdentity = pullbackIdentityThm{family.Add(registry.ProofEntry{
	Name: "PullbackIdentity",
	Key:  "prop_f80639affd38c74c",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "vec_form_pullback⟨n, n⟩(U, k, λx:(num → real). x, ω) = ω",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		form Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(form, FormOnDef),
			"U is open",
			"the coefficients of ω are smooth on U",
			"ω is its coordinate expansion on U and zero off U")
		linear := a.Have(
			"the identity is linear",
			"vec_linear(λy:(num → real). y)",
			By(vec_space.VecLinearDef))
		a.Show(
			"the pullback and ω agree at every point and frame",
			Funext(),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("x ∈ U"))
				b.Otherwise(
					"off U both are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"by the guard of the pullback and by the definition of a form",
							Simp(Fwd(PullbackDef), Fwd(outside)),
							By(outside, parts[2].At(x, P)))
					})
				b.When(
					"at a point of U the Jacobian of the identity is the identity on the block",
					func(c *Argument, inU Fact) {
						jacobian := c.Have(
							"the Jacobian of the identity at x is its matrix",
							"vec_jacobian_matrix⟨n, n⟩(λy:(num → real). y, x) = matrix_of(n, λy:(num → real). y)",
							By(
								parts[0],
								inU,
								linear,
								euclidean_topology.OpenSubsetSpace.At(n, U),
								vec_smooth.LinearSmoothMap.At(U, c.VecFunAs[Real, DimN, DimN]("λy:(num → real). y"))))
						rows := c.Have(
							"its row i < n is the basis vector e_i",
							"∀i:num. i < n ⇒ vec_jacobian_matrix⟨n, n⟩(λy:(num → real). y, x, i) = basis_vector(i)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								below := d.Assume()
								d.Show(
									"entry r of that row is 1 at r = i and 0 elsewhere",
									jacobian.Rw(),
									Funext(),
									Simp(Fwd(matrix.MatrixOfDef), Fwd(vec_space.BasisVectorDef)),
									ByArith(below))
							}))
						frame := c.Have(
							"so J·P reads P on the n × k block",
							Statement{
								Binders:    "∀i j:num.",
								Hypotheses: []string{"i < n", "j < k"},
								Conclusion: "matrix_mul(n, " +
									"    vec_jacobian_matrix⟨n, n⟩(λy:(num → real). y, x), " +
									"    «cut»(P, k), " +
									"    i, " +
									"    j) = " +
									"P(i, j)",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								d.FixAs[Nat]("j")
								bounds := d.Assume()
								d.Show(
									"row i of J against column j of the cut is entry i of that column",
									By(
										rows.At(i),
										bounds,
										matrix.MatrixMulDef,
										matrix.TransposeDef,
										dot.BasisVectorLeft.Read(real_ring.CommRing).At(i, d.VecAt[Real](n, "transpose(«cut»(P, k), j)"))))
							}))
						c.Show(
							"so ω takes one value on J·P and on P",
							Simp(Fwd(PullbackDef), Fwd(inU)),
							By(frame, form, FormAlternating.At(n, k, U, ω, x)))
					})
			}))
	}),
})}

// PullbackCompose — pulling back by g and then by f is pulling back by
// g ∘ f. Off U both sides vanish. At x in U, f(x) lies in V, so the left side
// is ω at g(f(x)) on the frame J_g·(J_f·P cut to its m rows), the right side
// ω at (g ∘ f)(x) = g(f(x)) on J_{g∘f}·P. J_f·P is zero from row m on, as
// J_f is, so the cut to m rows changes no column; the chain rule
// (vec_smooth.JacobianChain) and the associativity of the product
// (matrix.MatrixMulAssociative) then make the two frames agree on every
// column ω reads (FormAlternating).
var PullbackCompose = pullbackComposeThm{family.Add(registry.ProofEntry{
	Name: "PullbackCompose",
	Key:  "prop_a6b482d78d830ca6",
	Reading: "The pullback along g is zero off V, and f maps U into V, so the " +
		"left side reads it only where it is ω pulled back. Nothing is asked of " +
		"where g sends V: both sides evaluate ω at g(f(x)). The open sets and the " +
		"smoothness of f and g are what the chain rule J_{g∘f} = J_g·J_f needs.",
	Build: family.Theorem(Statement{
		Binders: "∀n m l k:num. " +
			"∀U V W:set(num → real). " +
			"∀f g:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(m)",
			"vec_smooth_map_on⟨n, m⟩(U, f)", "vec_smooth_map_on⟨m, l⟩(V, g)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_form_on⟨l⟩(W, k, ω)",
		},
		Conclusion: "vec_form_pullback⟨n, m⟩(U, k, f, vec_form_pullback⟨m, l⟩(V, k, g, ω)) = " +
			"vec_form_pullback⟨n, l⟩(U, k, g ∘ f, ω)",
	}, func(
		a *Argument,
		n, m, l, k *Expr[Nat],
		U, V, W *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		g *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		openU, openV, smoothF, smoothG, mapsF, form Fact,
	) {
		a.Show(
			"the two pullbacks agree at every point and frame",
			Funext(),
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("x ∈ U"))
				b.Otherwise(
					"off U both pullbacks are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"by the pullback's guard",
							Simp(Fwd(PullbackDef), Fwd(outside)),
							Refl())
					})
				b.When(
					"at a point of U the chain rule and associativity give one frame",
					func(c *Argument, inU Fact) {
						inV := c.Have(
							"f takes x into V",
							"f(x) ∈ V",
							By(inU, mapsF.At(x)))
						chain := c.Have(
							"the Jacobian of g ∘ f at x is the product of the Jacobians of g and f",
							"vec_jacobian_matrix⟨n, l⟩(g ∘ f, x) = "+
								"matrix_mul(m, vec_jacobian_matrix⟨m, l⟩(g, f(x)), vec_jacobian_matrix⟨n, m⟩(f, x))",
							By(
								openU,
								openV,
								inU,
								mapsF,
								smoothF,
								smoothG,
								vec_smooth.VecSmoothMapClassOne.At(U, f),
								At(vec_smooth.VecSmoothMapClassOne, m, l, V, g),
								At(vec_smooth.JacobianChain, n, m, l, U, V, f, g, x)))
						jacobianRows := c.Have(
							"the Jacobian of f is zero from row m on",
							"∀s:num. m ≤ s ⇒ vec_jacobian_matrix⟨n, m⟩(f, x, s) = vec_zero(&0)",
							By(vec_smooth.JacobianIsMatrix.At(f, x), matrix.MatrixDef))
						rows := c.Have(
							"so J_f·P is zero from row m on too",
							"∀s c:num. m ≤ s ⇒ matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(P, k), s, c) = &0",
							Derive(func(d *Argument) {
								s := d.FixAs[Nat]("s")
								d.FixAs[Nat]("c")
								below := d.Assume()
								d.Show(
									"its entries are the zero row against the columns of P",
									By(
										jacobianRows.At(s),
										below,
										matrix.MatrixMulDef,
										dot.ZeroLeft.Read(real_ring.CommRing),
										real_ring.RealRingDef))
							}))
						frame := c.Have(
							"the two frames agree on every column ω reads",
							Statement{
								Binders:    "∀i j:num.",
								Hypotheses: []string{"j < k"},
								Conclusion: "matrix_mul(m, " +
									"    vec_jacobian_matrix⟨m, l⟩(g, f(x)), " +
									"    λr:num. λc:num. " +
									"        COND(r < m ∧ c < k, " +
									"            matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(P, k), r, c), " +
									"            &0), " +
									"    i, " +
									"    j) = " +
									"matrix_mul(n, vec_jacobian_matrix⟨n, l⟩(g ∘ f, x), «cut»(P, k), i, j)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								j := d.FixAs[Nat]("j")
								inBlock := d.Assume()
								column := d.Have(
									"cutting J_f·P to its first m rows changes no column",
									"transpose(λr:num. λc:num. "+
										"        COND(r < m ∧ c < k, "+
										"            matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(P, k), r, c), "+
										"            &0), "+
										"    j) = "+
										"transpose(matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(P, k)), j)",
									Funext(),
									Simp(Fwd(matrix.TransposeDef)),
									Derive(func(e *Argument) {
										r := e.FixAs[Nat]("r")
										e.Cases(e.Term("r < m"))
										e.When(
											"a row the cut keeps",
											func(z *Argument, kept Fact) {
												z.Show(
													"the entry is kept",
													By(inBlock, kept))
											})
										e.Otherwise(
											"a row from m on, zero on both sides",
											func(z *Argument, dropped Fact) {
												z.Show(
													"J_f·P vanishes there",
													ByArith(dropped, rows.At(r, j)))
											})
									}))
								d.Show(
									"so both entries are those of J_g·J_f·P",
									By(
										chain,
										column,
										matrix.MatrixMulDef,
										At(
											matrix.MatrixMulAssociative.Read(real_ring.CommRing),
											m,
											n,
											d.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨m, l⟩(g, f(x))"),
											d.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨n, m⟩(f, x)"),
											d.TermAs[Fun2[Nat, Nat, Real]]("«cut»(P, k)"))))
							}))
						composite := c.Have(
							"g ∘ f takes x to g(f(x))",
							"(g ∘ f)(x) = g(f(x))",
							By(functions.ComposeApply))
						c.Show(
							"so ω takes one value on the two frames at g(f(x))",
							Simp(Fwd(PullbackDef), Fwd(inV)),
							composite.Rw(),
							By(frame, form, FormAlternating.At(l, k, W, ω, c.TermAs[Fun[Nat, Real]]("g(f(x))"))))
					})
			}))
	}),
})}

// PullbackWedge — pulling back along f commutes with the wedge product. Off
// U both sides vanish. At x in U, with J the Jacobian of f at x, the left side
// is the wedge at f(x) ∈ V of the frame J·P, and the right side is the wedge
// at x of the two pulled-back forms, which apply J to the blocks of P. Both
// are sums over the same shuffles, and they agree term by term: column j of a
// block of J·P is J applied to the column of P that the shuffle selects, so
// α and β, reading only the m rows of their blocks (FormAlternating), take
// the same values.
var PullbackWedge = pullbackWedgeThm{family.Add(registry.ProofEntry{
	Name: "PullbackWedge",
	Key:  "prop_c5d3c045c7dcb826",
	Build: family.Sections(Statement{
		Binders: "∀n m p q:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀α β:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_form_on⟨m⟩(V, p, α)", "vec_form_on⟨m⟩(V, q, β)",
		},
		Conclusion: "vec_form_pullback⟨n, m⟩(U, p + q, f, vec_form_wedge⟨m⟩(V, p, q, α, β)) = " +
			"vec_form_wedge⟨n⟩(U, " +
			"    p, " +
			"    q, " +
			"    vec_form_pullback⟨n, m⟩(U, p, f, α), " +
			"    vec_form_pullback⟨n, m⟩(U, q, f, β))",
		Abbrev: Abbrev{
			{Name: "pushed", Text: "λQ:(num → num → real). λk:num. " +
				"    matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(Q, k))"},
			{Name: "first image block", Text: "λM:(num → num → real). λs:permutation(num). λi:num. λj:num. " +
				"    COND(i < m ∧ j < p, M(i, permutation_map(s, j)), &0)"},
			{Name: "second image block", Text: "λM:(num → num → real). λs:permutation(num). λi:num. λj:num. " +
				"    COND(i < m ∧ j < q, M(i, permutation_map(s, p + j)), &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// selectColumns — J applied to P cut to its first d columns, read at
		// column σ(j), is J applied to the columns of P that σ selects, read
		// at column j. The selected frame carries two guards because it is
		// spelled as «pushed» reads a block: the inner guard is the block's
		// own («first block», «second block»), the outer the cut «pushed»
		// applies to its argument.
		selectColumns := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀J P:(num → num → real). ∀k d:num. ∀σ:(num → num). ∀i j:num.",
			Hypotheses: []string{"j < k", "σ(j) < d"},
			Conclusion: "matrix_mul(n, J, λr:num. λc:num. COND(r < n ∧ c < d, P(r, c), &0), i, σ(j)) = " +
				"matrix_mul(n, " +
				"    J, " +
				"    λr:num. λc:num. COND(r < n ∧ c < k, COND(r < n ∧ c < k, P(r, σ(c)), &0), &0), " +
				"    i, " +
				"    j)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			J, P *Arrow2[Nat, Nat, Real],
			k, d *Expr[Nat],
			σ *Arrow[Nat, Nat],
			i, j *Expr[Nat],
			bounds Fact,
		) {
			column := a.Have(
				"column σ(j) of the first matrix is column j of the second",
				"transpose(λr:num. λc:num. COND(r < n ∧ c < d, P(r, c), &0), σ(j)) = "+
					"transpose(λr:num. λc:num. COND(r < n ∧ c < k, COND(r < n ∧ c < k, P(r, σ(c)), &0), &0), j)",
				Funext(),
				Simp(Fwd(matrix.TransposeDef)),
				ByArith(bounds))
			a.Show(
				"so J takes them to one column of the products",
				Simp(Fwd(matrix.MatrixMulDef)),
				By(column))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, m, p, q *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			maps, formα, formβ Fact,
		) {
			shuffles := a.TermAs[Set[permutation]]("«shuffles»")
			columns := a.TermAs[Set[Nat]]("{k:num | k < p + q}")
			finite := a.Have(
				"the shuffles are finitely many: they are permutations of the columns below p + q",
				"finite(«shuffles»)",
				By(
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("p + q")),
					symmetric_group.SymmetricGroupFinite.At(a.TermAs[Set[Nat]]("{j:num | j < p + q}")),
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[permutation]]("symmetric_group({j:num | j < p + q})"),
						a.TermAs[Set[permutation]](
							"λs:permutation(num). "+
								"    (∀i j:num. i < j ∧ j < p ⇒ permutation_map(s, i) < permutation_map(s, j)) ∧ "+
								"    (∀i j:num. p ≤ i ∧ i < j ∧ j < p + q ⇒ permutation_map(s, i) < permutation_map(s, j))"))))
			a.Show(
				"the two forms agree at every point and frame",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.Cases(b.Term("x ∈ U"))
					b.Otherwise(
						"off U both sides are zero",
						func(c *Argument, outside Fact) {
							c.Show(
								"by the guards of the pullback and of the wedge",
								Simp(Fwd(PullbackDef), Fwd(WedgeDef), Fwd(outside)),
								Refl())
						})
					b.When(
						"at a point of U both sides are sums over the same shuffles",
						func(c *Argument, inU Fact) {
							fx := c.TermAs[Fun[Nat, Real]]("f(x)")
							jacobian := c.TermAs[Fun2[Nat, Nat, Real]]("vec_jacobian_matrix⟨n, m⟩(f, x)")
							left := c.Have(
								"the left side is the wedge at f(x) ∈ V of the frame J·P",
								"vec_form_pullback⟨n, m⟩(U, p + q, f, vec_form_wedge⟨m⟩(V, p, q, α, β), x, P) = "+
									"Σ_{s∈«shuffles»} «sign»(s) * "+
									"α(f(x), «first image block»(«pushed»(P, p + q), s)) * "+
									"β(f(x), «second image block»(«pushed»(P, p + q), s))",
								Simp(Fwd(PullbackDef), Fwd(WedgeDef), Fwd(real_ring.RealRingDef)),
								By(
									finite,
									inU,
									maps.At(x),
									real_sum.RealModuleSum.At(
										c.TermAs[Fun[permutation, Real]](
											"λs:permutation(num). "+
												"    «sign»(s) * "+
												"    α(f(x), «first image block»(«pushed»(P, p + q), s)) * "+
												"    β(f(x), «second image block»(«pushed»(P, p + q), s))"),
										shuffles)))
							right := c.Have(
								"the right side is the wedge at x of the forms that apply J to the blocks of P",
								"vec_form_wedge⟨n⟩(U, "+
									"    p, "+
									"    q, "+
									"    vec_form_pullback⟨n, m⟩(U, p, f, α), "+
									"    vec_form_pullback⟨n, m⟩(U, q, f, β), "+
									"    x, "+
									"    P) = "+
									"Σ_{s∈«shuffles»} «sign»(s) * "+
									"α(f(x), «pushed»(«first block»(P, s), p)) * "+
									"β(f(x), «pushed»(«second block»(P, s), q))",
								Simp(Fwd(WedgeDef), Fwd(PullbackDef), Fwd(real_ring.RealRingDef)),
								By(
									finite,
									real_sum.RealModuleSum.At(
										c.TermAs[Fun[permutation, Real]](
											"λs:permutation(num). "+
												"    «sign»(s) * "+
												"    α(f(x), «pushed»(«first block»(P, s), p)) * "+
												"    β(f(x), «pushed»(«second block»(P, s), q))"),
										shuffles)))
							termwise := c.Have(
								"term by term the two sums agree",
								Statement{
									Binders:    "∀s:permutation(num).",
									Hypotheses: []string{"s ∈ «shuffles»"},
									Conclusion: "«sign»(s) * " +
										"α(f(x), «first image block»(«pushed»(P, p + q), s)) * " +
										"β(f(x), «second image block»(«pushed»(P, p + q), s)) = " +
										"«sign»(s) * " +
										"α(f(x), «pushed»(«first block»(P, s), p)) * " +
										"β(f(x), «pushed»(«second block»(P, s), q))",
								},
								Derive(func(d *Argument) {
									s := d.FixAs[permutation]("s")
									shuffle := d.Assume()
									first := d.Have(
										"in the first block, J·P reads as J applied to the columns of P that s selects",
										Statement{
											Binders:    "∀i j:num.",
											Hypotheses: []string{"i < m", "j < p"},
											Conclusion: "«first image block»(«pushed»(P, p + q), s, i, j) = " +
												"«pushed»(«first block»(P, s), p, i, j)",
										},
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("i")
											j := e.FixAs[Nat]("j")
											bounds := e.Assume()
											column := e.Have(
												"s takes j to a column below p + q",
												"permutation_map(s, j) < p + q",
												ByArith(shuffle, bounds, symmetric_group.SymmetricGroupMapsInto.At(columns, s, j)))
											e.Show(
												"so J takes the two frames to one column",
												By(
													column,
													bounds,
													At(
														selectColumns,
														n,
														jacobian,
														P,
														p,
														e.TermAs[Nat]("p + q"),
														e.TermAs[Fun[Nat, Nat]]("permutation_map(s)"),
														i,
														j)))
										}))
									second := d.Have(
										"and so it does in the second block",
										Statement{
											Binders:    "∀i j:num.",
											Hypotheses: []string{"i < m", "j < q"},
											Conclusion: "«second image block»(«pushed»(P, p + q), s, i, j) = " +
												"«pushed»(«second block»(P, s), q, i, j)",
										},
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("i")
											j := e.FixAs[Nat]("j")
											bounds := e.Assume()
											column := e.Have(
												"s takes p + j to a column below p + q",
												"permutation_map(s, p + j) < p + q",
												ByArith(
													shuffle,
													bounds,
													symmetric_group.SymmetricGroupMapsInto.At(columns, s, e.TermAs[Nat]("p + j"))))
											e.Show(
												"so J takes the two frames to one column",
												By(
													column,
													bounds,
													At(
														selectColumns,
														n,
														jacobian,
														P,
														q,
														e.TermAs[Nat]("p + q"),
														e.TermAs[Fun[Nat, Nat]]("λc:num. permutation_map(s, p + c)"),
														i,
														j)))
										}))
									factors := d.Have(
										"so α and β, reading only their m-row blocks, take the same values",
										"α(f(x), «first image block»(«pushed»(P, p + q), s)) = "+
											"α(f(x), «pushed»(«first block»(P, s), p)) ∧ "+
											"β(f(x), «second image block»(«pushed»(P, p + q), s)) = β(f(x), «pushed»(«second block»(P, s), q))",
										By(
											first,
											second,
											formα,
											formβ,
											FormAlternating.At(m, p, V, α, fx),
											FormAlternating.At(m, q, V, β, fx)))
									d.Show(
										"and the two terms are one",
										By(factors))
								}))
							c.Show(
								"so the two sums agree",
								By(
									left,
									right,
									termwise,
									real_sum.Congruence.At(
										shuffles,
										c.TermAs[Fun[permutation, Real]](
											"λs:permutation(num). "+
												"    «sign»(s) * "+
												"    α(f(x), «first image block»(«pushed»(P, p + q), s)) * "+
												"    β(f(x), «second image block»(«pushed»(P, p + q), s))"),
										c.TermAs[Fun[permutation, Real]](
											"λs:permutation(num). "+
												"    «sign»(s) * "+
												"    α(f(x), «pushed»(«first block»(P, s), p)) * "+
												"    β(f(x), «pushed»(«second block»(P, s), q))"))))
						})
				}))
		})
	}),
})}

// PullbackExteriorDerivative — pullback commutes with the exterior
// derivative. Off U both sides vanish. At a point x of U the right side is
// the alternating sum, over the columns j of P, of the derivative along
// column j of P of the pulled-back form on P with column j deleted. By the
// product rule for a form on a moving frame (FormPartialDerivative) each
// such derivative is a chain-rule part, differentiating the coefficients
// through f, plus a mixed part, differentiating the Jacobian; summed against
// column j of P, the chain-rule parts are dω's term for column j at f(x) on
// the Jacobian's action on P. The mixed parts pair the second partials of f
// with two columns of P, symmetrically by equality of mixed partials, so the
// two terms deleting a pair of columns in either order agree up to the sign
// of the shift (FormDeleteEqualColumns) and cancel in the alternating sum
// (AlternatingDoubleSum).
var PullbackExteriorDerivative = pullbackExteriorDerivativeThm{family.Add(registry.ProofEntry{
	Name: "PullbackExteriorDerivative",
	Key:  "prop_7b2106aebab1e77c",
	Build: family.Sections(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)", "vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_form_on⟨m⟩(V, k, ω)",
		},
		Conclusion: "vec_form_pullback⟨n, m⟩(U, k + 1, f, vec_exterior_derivative⟨m⟩(V, k, ω)) = " +
			"vec_exterior_derivative⟨n⟩(U, k, vec_form_pullback⟨n, m⟩(U, k, f, ω))",
		Abbrev: Abbrev{
			{Name: "frame", Text: "λP:(num → num → real). λy:(num → real). " +
				"    matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, y), «cut»(P, k + 1))"},
			{Name: "shift", Text: "λj:num. λl:num. COND(l < j, l, l + 1)"},
			{Name: "target deleted", Text: "λN:(num → num → real). λj:num. λa:num. λb:num. " +
				"    COND(a < m ∧ b < k, N(a, «shift»(j, b)), &0)"},
			{Name: "deleted partial", Text: "λP:(num → num → real). λx:(num → real). λj:num. λs:num. " +
				"    partial_derivative(λw:(num → real). ω(w, «target deleted»(«frame»(P, x), j)), s, f(x))"},
			{Name: "hessian", Text: "λi:num. λq:num. λr:num. λx:(num → real). " +
				"    partial_derivative(partial_derivative(λy:(num → real). f(y, i), q), r, x)"},
			{Name: "frame partial", Text: "λP:(num → num → real). λx:(num → real). λr:num. λi:num. λc:num. " +
				"    Σ_{q<n} «hessian»(i, q, r, x) * P(q, c)"},
			{Name: "mixed part", Text: "λP:(num → num → real). λx:(num → real). λj:num. λr:num. λl:num. " +
				"    ω(f(x), " +
				"        λi:num. λc:num. " +
				"            COND(c = l, " +
				"                «frame partial»(P, x, r, i, «shift»(j, l)), " +
				"                «target deleted»(«frame»(P, x), j, i, c)))"},
			{Name: "mixed column", Text: "λP:(num → num → real). λx:(num → real). λj:num. λc:num. λi:num. " +
				"    Σ_{r<n} P(r, j) * «frame partial»(P, x, r, i, c)"},
			{Name: "mixed", Text: "λP:(num → num → real). λx:(num → real). λj:num. λl:num. " +
				"    ω(f(x), " +
				"        λi:num. λc:num. " +
				"            COND(c = l, " +
				"                «mixed column»(P, x, j, «shift»(j, l), i), " +
				"                «target deleted»(«frame»(P, x), j, i, c)))"},
			{Name: "both replaced", Text: "λP:(num → num → real). " +
				"λx:(num → real). " +
				"λa:num. " +
				"λb:num. " +
				"λi:num. " +
				"λc:num. " +
				"    COND(c = a, " +
				"        «mixed column»(P, x, b, a, i), " +
				"        COND(c = b, «mixed column»(P, x, b, a, i), «frame»(P, x, i, c)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// symmetric — the second partials of f pair two columns of P
		// symmetrically, by equality of mixed partials.
		symmetric := ctx.Lemma(Statement{
			Binders: "∀n m:num. " +
				"∀U:set(num → real). " +
				"∀f:((num → real) → num → real). " +
				"∀P:(num → num → real). " +
				"∀x:(num → real). " +
				"∀u v i:num.",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨n, m⟩(U, f)",
				"x ∈ U",
				"i < m",
			},
			Conclusion: "«mixed column»(P, x, u, v, i) = «mixed column»(P, x, v, u, i)",
		}, func(
			a *Argument,
			n, m *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			P *Arrow2[Nat, Nat, Real],
			x *Arrow[Nat, Real],
			u, v, i *Expr[Nat],
			open, smooth, inU, row Fact,
		) {
			mixedPartials := a.Have(
				"the second partials of the i-th coordinate of f commute",
				"∀q r:num. q < n ∧ r < n ⇒ «hessian»(i, q, r, x) = «hessian»(i, r, q, x)",
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					r := b.FixAs[Nat]("r")
					bounds := b.Assume()
					b.Show(
						"the coordinate is smooth, so of class C²",
						By(
							row,
							bounds,
							open,
							inU,
							smooth,
							vec_smooth.SmoothMapOnDef,
							vec_smooth.SmoothOnDef,
							vec_smooth.PartialDerivativeSymmetric.At(n, U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). f(y, i)"), q, r, x)))
				}))
			rowwise := a.Have(
				"for each r, the inner sums agree term by term",
				Statement{
					Binders: "∀r:num.",
					Hypotheses: []string{
						"r < n",
					},
					Conclusion: "Σ_{q<n} P(r, u) * («hessian»(i, q, r, x) * P(q, v)) = " +
						"Σ_{q<n} P(q, v) * («hessian»(i, r, q, x) * P(r, u))",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					rBelow := b.Assume()
					termwise := b.Have(
						"each term, by the commuting partials",
						Statement{
							Binders: "∀q:num.",
							Hypotheses: []string{
								"q < n",
							},
							Conclusion: "P(r, u) * («hessian»(i, q, r, x) * P(q, v)) = " +
								"P(q, v) * («hessian»(i, r, q, x) * P(r, u))",
						},
						Derive(func(c *Argument) {
							q := c.FixAs[Nat]("q")
							qBelow := c.Assume()
							c.Show(
								"multiply the commuted partials by the two coordinates of P",
								ByArith(rBelow, qBelow, Scaled(c.TermAs[Real]("P(r, u) * P(q, v)"), mixedPartials.At(q, r))))
						}))
					b.Show(
						"so the sums agree",
						By(
							termwise,
							real_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{q:num | q < n}"),
								b.TermAs[Fun[Nat, Real]]("λq:num. P(r, u) * («hessian»(i, q, r, x) * P(q, v))"),
								b.TermAs[Fun[Nat, Real]]("λq:num. P(q, v) * («hessian»(i, r, q, x) * P(r, u))"))))
				}))
			rowSet := a.TermAs[Set[Nat]]("{r:num | r < n}")
			a.Show(
				"expand both double sums and exchange the order on the right",
				Simp(Fwd(real_sum.ScalarLeft)),
				By(
					rowwise,
					num_segment.FiniteBelowStrict.At(n),
					real_sum.Swap.At(rowSet, a.TermAs[Set[Nat]]("{q:num | q < n}"),
						a.TermAs[Fun2[Nat, Nat, Real]]("λr:num. λq:num. P(r, v) * («hessian»(i, q, r, x) * P(q, u))")),
					real_sum.Congruence.At(rowSet,
						a.TermAs[Fun[Nat, Real]]("λr:num. Σ_{q<n} P(r, u) * («hessian»(i, q, r, x) * P(q, v))"),
						a.TermAs[Fun[Nat, Real]]("λr:num. Σ_{q<n} P(q, v) * («hessian»(i, r, q, x) * P(r, u))"))))
		})
		// rows — summed against column j of P, the partials of the pulled-back
		// form on P with column j deleted are dω's term for column j at f(x) on
		// the Jacobian's action on P, plus the mixed terms.
		rows := ctx.Lemma(Statement{
			Binders: "∀n m k:num. " +
				"∀U V:set(num → real). " +
				"∀f:((num → real) → num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀P:(num → num → real). " +
				"∀j:num.",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨n, m⟩(U, f)",
				"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
				"vec_form_on⟨m⟩(V, k, ω)",
				"x ∈ U",
				"j < k + 1",
			},
			Conclusion: "Σ_{r<n} P(r, j) * " +
				"partial_derivative(λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), " +
				"    r, " +
				"    x) = " +
				"Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s) + Σ_{l<k} «mixed»(P, x, j, l)",
		}, func(
			a *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Vec[Real, DimN],
			P *Arrow2[Nat, Nat, Real],
			j *Expr[Nat],
			open, smooth, maps, form, inU, column Fact,
		) {
			openV := a.Have(
				"V is open",
				"V ∈ euclidean_topology(m)",
				By(form, FormOnDef.At(m, k, V, ω)))
			frameEntries := a.Have(
				"each entry of the Jacobian's action on P has its "+
					"partial derivative: the second partials of f against P",
				Statement{
					Binders: "∀r i c:num.",
					Hypotheses: []string{
						"r < n",
						"i < m",
						"c < k + 1",
					},
					Conclusion: "partial_derivative_at(λy:(num → real). «frame»(P, y, i, c), " +
						"    r, " +
						"    x, " +
						"    «frame partial»(P, x, r, i, c))",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("c")
					bounds := b.Conjuncts(
						b.Assume(),
						"r is below n",
						"i is below m",
						"c is below k + 1")
					b.Do(Simp(
						Fwd(matrix.MatrixMulDef),
						Fwd(euclidean.DotIsSum),
						Fwd(matrix.TransposeDef),
						Fwd(vec_smooth.JacobianMatrixDef)))
					terms := b.Have(
						"each term is a partial of f times a constant",
						Statement{
							Binders: "∀q:num.",
							Hypotheses: []string{
								"q < n",
							},
							Conclusion: "partial_derivative_at(λy:(num → real). " +
								"        COND(i < m ∧ q < n, partial_derivative(λz:(num → real). f(z, i), q, y), &0) * " +
								"        COND(q < n ∧ c < k + 1, P(q, c), &0), " +
								"    r, " +
								"    x, " +
								"    «hessian»(i, q, r, x) * P(q, c))",
						},
						Derive(func(e *Argument) {
							q := e.FixAs[Nat]("q")
							qBelow := e.Assume()
							partial := e.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(λz:(num → real). f(z, i), q)")
							e.Show(
								"the partial of a smooth coordinate is smooth, so has its own partials",
								CondRewrite(),
								ByArith(
									bounds[2],
									bounds[1],
									qBelow,
									bounds[0],
									inU,
									smooth,
									vec_smooth.SmoothMapOnDef,
									vec_smooth.SmoothPartial.At(n, U,
										e.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). f(z, i)"), q),
									vec_smooth.SmoothPartial.At(n, U, partial, r),
									vec_smooth.PartialDerivativeScale.At(partial, r, x,
										e.TermAs[Real]("P(q, c)"),
										e.TermAs[Real]("«hessian»(i, q, r, x)"))))
						}))
					b.Show(
						"the sum rule",
						By(
							terms,
							vec_smooth.PartialDerivativeSum.At(n,
								b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λq:num. λy:(num → real). "+
									"    COND(i < m ∧ q < n, partial_derivative(λz:(num → real). f(z, i), q, y), &0) * "+
									"    COND(q < n ∧ c < k + 1, P(q, c), &0)"),
								b.TermAs[Fun[Nat, Real]]("λq:num. «hessian»(i, q, r, x) * P(q, c)"),
								r, x)))
				}))
			deletedColumns := a.Have(
				"column c of P with column j deleted is column c or c + 1 of P",
				Statement{
					Binders: "∀c:num.",
					Hypotheses: []string{
						"c < k",
					},
					Conclusion: "(λq:num. COND(q < n ∧ c < k, «omit»(P, k, j, q, c), &0)) = " +
						"λq:num. COND(q < n ∧ «shift»(j, c) < k + 1, P(q, «shift»(j, c)), &0)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("c")
					below := b.Assume()
					b.Show(
						"entry by entry",
						Funext(),
						b.ForEach(func(q *Expr[Nat]) Action { return ByArith(below) }))
				}))
			deletedActions := a.Have(
				"acting on P with column j deleted, or deleting column j after acting on P, gives the same entries",
				Statement{
					Binders: "∀y:(num → real). ∀i c:num.",
					Hypotheses: []string{
						"i < m",
						"c < k",
					},
					Conclusion: "matrix_mul(n, " +
						"    vec_jacobian_matrix⟨n, m⟩(f, y), " +
						"    λa:num. λb:num. COND(a < n ∧ b < k, «omit»(P, k, j, a, b), &0), " +
						"    i, " +
						"    c) = " +
						"«target deleted»(«frame»(P, y), j, i, c)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("y")
					b.FixAs[Nat]("i")
					c := b.FixAs[Nat]("c")
					bounds := b.Assume()
					b.Show(
						"the entries are the same sums",
						Simp(Fwd(matrix.MatrixMulDef), Fwd(euclidean.DotIsSum), Fwd(matrix.TransposeDef)),
						By(bounds, deletedColumns.At(c), real_sum.CongruenceEverywhere))
				}))
			pulledBack := a.Have(
				"on U the pulled-back form at P with column j deleted is ω on that deleted action",
				Statement{
					Binders: "∀y:(num → real).",
					Hypotheses: []string{
						"y ∈ U",
					},
					Conclusion: "vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)) = " +
						"ω(f(y), «target deleted»(«frame»(P, y), j))",
				},
				Derive(func(b *Argument) {
					y := b.VecFixAs[Real, DimN]("y")
					inUy := b.Assume()
					readsBlock := b.Conjuncts(
						GroupPremises(form, FormAlternating.At(m, k, V, ω, f.Apply(y))),
						"ω(f(y), ·) reads only the m×k block of a frame",
						"ω(f(y), ·) is linear in each column",
						"ω(f(y), ·) vanishes on two equal columns")[0]
					deletedFrame := b.TermAs[Fun2[Nat, Nat, Real]]("«omit»(P, k, j)")
					b.Show(
						"the two frames agree in the block ω reads",
						By(
							inUy,
							deletedActions.At(y),
							readsBlock.At(
								b.TermAs[Fun2[Nat, Nat, Real]]("matrix_mul(n, "+
									"    vec_jacobian_matrix⟨n, m⟩(f, y), "+
									"    λa:num. λb:num. COND(a < n ∧ b < k, «omit»(P, k, j, a, b), &0))"),
								b.TermAs[Fun2[Nat, Nat, Real]]("«target deleted»(«frame»(P, y), j)")),
							PullbackDef.At(k, U, f, ω, y, deletedFrame)))
				}))
			deletedEntries := a.Have(
				"each entry of the action with column j deleted has its "+
					"partial derivative, the frame's at the shifted column",
				Statement{
					Binders: "∀r i l:num.",
					Hypotheses: []string{
						"r < n",
						"i < m",
						"l < k",
					},
					Conclusion: "partial_derivative_at(λy:(num → real). «target deleted»(«frame»(P, y), j, i, l), " +
						"    r, " +
						"    x, " +
						"    «frame partial»(P, x, r, i, «shift»(j, l)))",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					i := b.FixAs[Nat]("i")
					b.FixAs[Nat]("l")
					bounds := b.Assume()
					b.Show(
						"inside the block the entry is the action's",
						CondRewrite(),
						ByArith(bounds, frameEntries.At(r, i, b.TermAs[Nat]("«shift»(j, l)"))))
				}))
			derivatives := a.Have(
				"each partial of the pulled-back form at P with "+
					"column j deleted: a chain-rule part and a mixed part",
				Statement{
					Binders: "∀r:num.",
					Hypotheses: []string{
						"r < n",
					},
					Conclusion: "partial_derivative( " +
						"    λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), r, x) = " +
						"Σ_{s<m} «deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x) + " +
						"Σ_{l<k} «mixed part»(P, x, j, r, l)",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					below := b.Assume()
					local := b.Have(
						"on U the pulled-back form is ω along f on the moving frame with "+
							"column j deleted, so the two have one partial derivative at x",
						"partial_derivative(λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), "+
							"    r, "+
							"    x) = "+
							"partial_derivative(λy:(num → real). ω(f(y), «target deleted»(«frame»(P, y), j)), r, x)",
						By(
							pulledBack,
							open,
							below,
							inU,
							At(vec_smooth.PartialDerivativeOpenLocal, n, U,
								b.Term("λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j))"),
								b.Term("λy:(num → real). ω(f(y), «target deleted»(«frame»(P, y), j))"),
								r, x)))
					frozen := b.TermAs[Fun[Fun[Nat, Real], Real]](
						"λw:(num → real). ω(w, «target deleted»(«frame»(P, x), j))")
					chain := b.Have(
						"with the frame held at x, the chain rule through f",
						"partial_derivative_at(λy:(num → real). ω(f(y), «target deleted»(«frame»(P, x), j)), "+
							"    r, "+
							"    x, "+
							"    Σ_{s<m} «deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x))",
						By(
							maps,
							below,
							open,
							openV,
							inU,
							form,
							smooth,
							vec_smooth.VecSmoothMapClassOne.At(U, f),
							vec_smooth.PartialDerivativeChain.At(U, V, f, frozen, r, x),
							FormValueSmooth.At(
								m, k, V, ω, b.TermAs[Fun2[Nat, Nat, Real]]("«target deleted»(«frame»(P, x), j)")),
							vec_smooth.SmoothOnDef))
					b.Show(
						"the product rule for a form on a moving frame",
						local.Rw(),
						By(
							open,
							smooth,
							maps,
							form,
							inU,
							below,
							chain,
							deletedEntries.At(r),
							At(FormPartialDerivative, n, m, k, U, V, f, ω,
								b.Term("λy:(num → real). «target deleted»(«frame»(P, y), j)"),
								b.Term("λi:num. λl:num. «frame partial»(P, x, r, i, «shift»(j, l))"),
								r, x),
							vec_smooth.PartialDerivativeValue))
				}))
			sources := a.TermAs[Set[Nat]]("{r:num | r < n}")
			twoParts := a.Have(
				"split each term into its two parts",
				"Σ_{r<n} P(r, j) * "+
					"partial_derivative(λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), "+
					"    r, "+
					"    x) = "+
					"Σ_{r<n} P(r, j) * "+
					"Σ_{s<m} «deleted partial»(P, x, j, s) * "+
					"partial_derivative(λy:(num → real). f(y, s), r, x) + "+
					"Σ_{r<n} P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l)",
				Derive(func(c *Argument) {
					perTerm := c.Have(
						"term by term",
						Statement{
							Binders: "∀r:num.",
							Hypotheses: []string{
								"r < n",
							},
							Conclusion: "P(r, j) * " +
								"partial_derivative(λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), " +
								"    r, " +
								"    x) = " +
								"P(r, j) * " +
								"(Σ_{s<m} «deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x)) + " +
								"P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l)",
						},
						Derive(func(d *Argument) {
							r := d.FixAs[Nat]("r")
							rBelow := d.Assume()
							d.Show(
								"scale the two-part derivative by P(r, j)",
								ByArith(rBelow, Scaled(d.TermAs[Real]("P(r, j)"), derivatives.At(r))))
						}))
					chainSummand := c.TermAs[Fun[Nat, Real]]("λr:num. " +
						"    P(r, j) * " +
						"    Σ_{s<m} «deleted partial»(P, x, j, s) * " +
						"    partial_derivative(λy:(num → real). f(y, s), r, x)")
					mixedSummand := c.TermAs[Fun[Nat, Real]]("λr:num. P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l)")
					c.Show(
						"the sum of a sum of two parts",
						By(
							perTerm,
							real_sum.Congruence.At(sources,
								c.TermAs[Fun[Nat, Real]]("λr:num. "+
									"    P(r, j) * "+
									"    partial_derivative( "+
									"        λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), r, x)"),
								c.TermAs[Fun[Nat, Real]]("λr:num. "+
									"    P(r, j) * "+
									"    Σ_{s<m} «deleted partial»(P, x, j, s) * "+
									"    partial_derivative(λy:(num → real). f(y, s), r, x) + "+
									"    P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l)")),
							real_sum.Add.At(chainSummand, mixedSummand, sources),
							num_segment.FiniteBelowStrict.At(n)))
				}))
			entries := a.Have(
				"the entries of the Jacobian's action on P in column j",
				Statement{
					Binders: "∀s:num.",
					Hypotheses: []string{
						"s < m",
					},
					Conclusion: "«frame»(P, x, s, j) = " +
						"Σ_{r<n} P(r, j) * partial_derivative(λy:(num → real). f(y, s), r, x)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("s")
					row := c.Assume()
					c.Show(
						"the Jacobian's entries are the partials of f",
						Simp(
							Fwd(matrix.MatrixMulDef),
							Fwd(euclidean.DotIsSum),
							Fwd(matrix.TransposeDef),
							Fwd(vec_smooth.JacobianMatrixDef)),
						ByArith(
							column,
							row,
							real_sum.Congruence.At(
								c.TermAs[Set[Nat]]("{i:num | i < n}"),
								c.TermAs[Fun[Nat, Real]]("λi:num. "+
									"    COND(s < m ∧ i < n, partial_derivative(λy:(num → real). f(y, s), i, x), &0) * "+
									"    COND(i < n ∧ j < k + 1, P(i, j), &0)"),
								c.TermAs[Fun[Nat, Real]]("λr:num. P(r, j) * partial_derivative(λy:(num → real). f(y, s), r, x)"))))
				}))
			regrouped := a.Have(
				"for each s the chain-rule parts gather the entry of the action",
				Statement{
					Binders: "∀s:num.",
					Hypotheses: []string{
						"s < m",
					},
					Conclusion: "Σ_{r<n} P(r, j) * " +
						"(«deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x)) = " +
						"«frame»(P, x, s, j) * «deleted partial»(P, x, j, s)",
				},
				Derive(func(c *Argument) {
					s := c.FixAs[Nat]("s")
					row := c.Assume()
					c.Show(
						"factor out the partial of ω",
						ByArith(
							row,
							entries.At(s),
							real_sum.ScalarRight.At(c.TermAs[Real]("«deleted partial»(P, x, j, s)"),
								c.TermAs[Fun[Nat, Real]]("λr:num. P(r, j) * partial_derivative(λy:(num → real). f(y, s), r, x)"),
								sources),
							real_sum.Congruence.At(sources,
								c.TermAs[Fun[Nat, Real]]("λr:num. "+
									"    P(r, j) * "+
									"    («deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x))"),
								c.TermAs[Fun[Nat, Real]]("λr:num. "+
									"    P(r, j) * "+
									"    partial_derivative(λy:(num → real). f(y, s), r, x) * "+
									"    «deleted partial»(P, x, j, s)"))))
				}))
			targets := a.TermAs[Set[Nat]]("{s:num | s < m}")
			chainPart := a.Have(
				"the chain-rule parts are dω's term for column j",
				"Σ_{r<n} P(r, j) * "+
					"Σ_{s<m} «deleted partial»(P, x, j, s) * "+
					"partial_derivative(λy:(num → real). f(y, s), r, x) = "+
					"Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s)",
				Simp(Fwd(real_sum.ScalarLeft)),
				By(
					num_segment.FiniteBelowStrict.At(n),
					num_segment.FiniteBelowStrict.At(m),
					regrouped,
					real_sum.Swap.At(sources, targets,
						a.TermAs[Fun2[Nat, Nat, Real]]("λr:num. λs:num. "+
							"    P(r, j) * "+
							"    («deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x))")),
					real_sum.Congruence.At(targets,
						a.TermAs[Fun[Nat, Real]]("λs:num. "+
							"    Σ_{r<n} P(r, j) * "+
							"    («deleted partial»(P, x, j, s) * partial_derivative(λy:(num → real). f(y, s), r, x))"),
						a.TermAs[Fun[Nat, Real]]("λs:num. «frame»(P, x, s, j) * «deleted partial»(P, x, j, s)"))))
			combined := a.Have(
				"for each column l, the mixed parts combine into one column by linearity",
				"∀l:num. l < k ⇒ Σ_{r<n} P(r, j) * «mixed part»(P, x, j, r, l) = «mixed»(P, x, j, l)",
				Derive(func(c *Argument) {
					l := c.FixAs[Nat]("l")
					lBelow := c.Assume()
					c.Show(
						"ω is linear in column l",
						By(
							lBelow,
							form,
							FormAlternating.At(m, k, V, ω, f.Apply(x)),
							FormColumnSum.At(k,
								c.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("ω(f(x))"),
								c.TermAs[Fun2[Nat, Nat, Real]]("«target deleted»(«frame»(P, x), j)"),
								l, n,
								c.TermAs[Fun[Nat, Real]]("λr:num. P(r, j)"),
								c.TermAs[Fun2[Nat, Nat, Real]]("λr:num. λi:num. «frame partial»(P, x, r, i, «shift»(j, l))"))))
				}))
			distributed := a.Have(
				"P(r, j) passes into the sum over the columns",
				"∀r:num. "+
					"    P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l) = Σ_{l<k} P(r, j) * «mixed part»(P, x, j, r, l)",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("r")
					c.Show(
						"a constant factor of a sum",
						By(real_sum.ScalarLeft.At(c.TermAs[Real]("P(r, j)"),
							c.TermAs[Fun[Nat, Real]]("λl:num. «mixed part»(P, x, j, r, l)"),
							c.TermAs[Set[Nat]]("{l:num | l < k}"))))
				}))
			columnsBelow := a.TermAs[Set[Nat]]("{l:num | l < k}")
			mixedPart := a.Have(
				"the mixed parts are the combined columns",
				"Σ_{r<n} P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l) = Σ_{l<k} «mixed»(P, x, j, l)",
				CalcEq(
					Leg(
						a.Term("Σ_{r<n} Σ_{l<k} P(r, j) * «mixed part»(P, x, j, r, l)"),
						"P(r, j) into each inner sum",
						By(
							distributed,
							real_sum.CongruenceEverywhere.At(sources,
								a.TermAs[Fun[Nat, Real]]("λr:num. P(r, j) * Σ_{l<k} «mixed part»(P, x, j, r, l)"),
								a.TermAs[Fun[Nat, Real]]("λr:num. Σ_{l<k} P(r, j) * «mixed part»(P, x, j, r, l)")))),
					Leg(
						a.Term("Σ_{l<k} Σ_{r<n} P(r, j) * «mixed part»(P, x, j, r, l)"),
						"exchange the two finite sums",
						By(
							num_segment.FiniteBelowStrict.At(n),
							num_segment.FiniteBelowStrict.At(k),
							real_sum.Swap.At(sources, columnsBelow,
								a.TermAs[Fun2[Nat, Nat, Real]]("λr:num. λl:num. P(r, j) * «mixed part»(P, x, j, r, l)")))),
					FinalLeg(
						"combine each column",
						By(
							combined,
							real_sum.Congruence.At(columnsBelow,
								a.TermAs[Fun[Nat, Real]]("λl:num. Σ_{r<n} P(r, j) * «mixed part»(P, x, j, r, l)"),
								a.TermAs[Fun[Nat, Real]]("λl:num. «mixed»(P, x, j, l)"))))))
			a.Show(
				"put the two parts together",
				ByArith(twoParts, chainPart, mixedPart))
		})
		// cancelling — the mixed terms deleting a pair of columns in either
		// order agree up to the sign of the shift, so their alternating sum
		// vanishes.
		cancelling := ctx.Lemma(Statement{
			Binders: "∀n m k:num. " +
				"∀U V:set(num → real). " +
				"∀f:((num → real) → num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀x:(num → real). " +
				"∀P:(num → num → real).",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨n, m⟩(U, f)",
				"vec_form_on⟨m⟩(V, k, ω)",
				"x ∈ U",
			},
			Conclusion: "Σ_{j<k + 1} (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l) = &0",
		}, func(
			arg *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			x *Vec[Real, DimN],
			P *Arrow2[Nat, Nat, Real],
			open, smooth, form, inU Fact,
		) {
			pairs := arg.Have(
				"the mixed terms deleting columns b and a < b, in either order, agree up to the sign of the shift",
				Statement{
					Binders: "∀a b:num.",
					Hypotheses: []string{
						"a < b",
						"b ≤ k",
					},
					Conclusion: "(-&1) ^ a * «mixed»(P, x, b, a) = (-&1) ^ (b - 1) * «mixed»(P, x, a, b - 1)",
				},
				Derive(func(c *Argument) {
					a := c.FixAs[Nat]("a")
					b := c.FixAs[Nat]("b")
					bounds := c.Conjuncts(
						c.Assume(),
						"a < b",
						"b ≤ k")
					kept := c.Have(
						"column a keeps its position when column b is deleted",
						"«shift»(b, a) = a",
						ByArith(bounds[0]))
					moved := c.Have(
						"position b − 1 is column b once column a is deleted",
						"«shift»(a, b - 1) = b",
						ByArith(bounds[0]))
					c.Do(kept.Rw(), moved.Rw())
					block := c.Conjuncts(
						GroupPremises(form, FormAlternating.At(m, k, V, ω, f.Apply(x))),
						"ω(f(x), ·) reads only the m×k block of a frame",
						"ω(f(x), ·) is linear in each column",
						"ω(f(x), ·) vanishes on two equal columns")[0]
					deleted := c.Have(
						"deleting either of the two equal columns a and b of the action with both replaced",
						"ω(f(x), λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(b, c))) = "+
							"(-&1) ^ (b - 1 - a) * ω(f(x), λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(a, c)))",
						ByArith(
							bounds[0],
							bounds[1],
							form,
							At(FormDeleteEqualColumns, m, k, V, ω, f.Apply(x),
								c.TermAs[Fun2[Nat, Nat, Real]]("«both replaced»(P, x, a, b)"), a, b)))
					deletingB := c.Have(
						"the term deleting column b is ω at the frame with column b deleted",
						"ω(f(x), "+
							"    λi:num. λc:num. "+
							"        COND(c = a, «mixed column»(P, x, b, a, i), «target deleted»(«frame»(P, x), b, i, c))) = "+
							"ω(f(x), λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(b, c)))",
						ByArith(
							bounds[0],
							block.At(
								c.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λc:num. "+
									"    COND(c = a, «mixed column»(P, x, b, a, i), «target deleted»(«frame»(P, x), b, i, c))"),
								c.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(b, c))"))))
					agree := c.Have(
						"the term deleting column a agrees in the block with the frame with column a deleted",
						Statement{
							Binders: "∀i c:num.",
							Hypotheses: []string{
								"i < m",
								"c < k",
							},
							Conclusion: "COND(c = b - 1, " +
								"    «mixed column»(P, x, a, b, i), " +
								"    «target deleted»(«frame»(P, x), a, i, c)) = " +
								"«both replaced»(P, x, a, b, i, «shift»(a, c))",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							d.FixAs[Nat]("c")
							entry := d.Assume()
							d.Show(
								"the pairing of columns a and b is symmetric",
								ByArith(bounds[0], bounds[1], entry, open, smooth, inU, At(symmetric, n, m, U, f, P, x, a, b, i)))
						}))
					deletingA := c.Have(
						"so the term deleting column a is ω at the frame with column a deleted",
						"ω(f(x), "+
							"    λi:num. λc:num. "+
							"        COND(c = b - 1, "+
							"            «mixed column»(P, x, a, b, i), "+
							"            «target deleted»(«frame»(P, x), a, i, c))) = "+
							"ω(f(x), λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(a, c)))",
						By(
							agree,
							block.At(
								c.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λc:num. "+
									"    COND(c = b - 1, «mixed column»(P, x, a, b, i), «target deleted»(«frame»(P, x), a, i, c))"),
								c.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(a, c))"))))
					exponent := c.Have(
						"the shift splits the exponent",
						"b - 1 = a + (b - 1 - a)",
						ByArith(bounds[0]))
					sign := c.Have(
						"the signs combine",
						"(-&1) ^ (b - 1) = (-&1) ^ a * (-&1) ^ (b - 1 - a)",
						ByArith(exponent, real_pow.PowAdd.At(c.TermAs[Real]("-&1"), a, c.TermAs[Nat]("b - 1 - a"))))
					c.Show(
						"both sides are ω at the frame with column a deleted, with the same sign",
						deletingB.Rw(),
						deleted.Rw(),
						deletingA.Rw(),
						ByArith(Scaled(
							c.TermAs[Real]("ω(f(x), λi:num. λc:num. «both replaced»(P, x, a, b, i, «shift»(a, c)))"), sign)))
				}))
			signs := arg.Have(
				"the factor (−1)^l meets itself and cancels",
				"∀j l:num. (-&1) ^ (j + l) * (-&1) ^ l = (-&1) ^ j",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					l := c.FixAs[Nat]("l")
					c.Show(
						"the exponents add, and (−1)^l squares to 1",
						ByArith(
							Scaled(c.TermAs[Real]("(-&1) ^ l"), real_pow.PowAdd.At(c.TermAs[Real]("-&1"), j, l)),
							Scaled(c.TermAs[Real]("(-&1) ^ j"), real_pow.NegOnePowMulSelf.At(l))))
				}))
			doubleSumTerms := arg.Have(
				"AlternatingDoubleSum signs its term at (j, l) by (−1)^(j + l), so the "+
					"sign (−1)^j of each mixed term is written as (−1)^(j + l) times (−1)^l",
				"∀j l:num. (-&1) ^ j * «mixed»(P, x, j, l) = (-&1) ^ (j + l) * ((-&1) ^ l * «mixed»(P, x, j, l))",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					l := c.FixAs[Nat]("l")
					c.Show(
						"by the signs",
						ByArith(Scaled(c.TermAs[Real]("«mixed»(P, x, j, l)"), signs.At(j, l))))
				}))
			signedMixedRows := arg.Have(
				"row j of the mixed terms, with its sign",
				"∀j:num. "+
					"    (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l) = "+
					"    Σ_{l<k} (-&1) ^ (j + l) * ((-&1) ^ l * «mixed»(P, x, j, l))",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					positions := c.TermAs[Set[Nat]]("{l:num | l < k}")
					c.Show(
						"the sign enters the sum",
						By(
							doubleSumTerms,
							real_sum.ScalarLeft.At(c.TermAs[Real]("(-&1) ^ j"),
								c.TermAs[Fun[Nat, Real]]("λl:num. «mixed»(P, x, j, l)"), positions),
							real_sum.CongruenceEverywhere.At(positions,
								c.TermAs[Fun[Nat, Real]]("λl:num. (-&1) ^ j * «mixed»(P, x, j, l)"),
								c.TermAs[Fun[Nat, Real]]("λl:num. (-&1) ^ (j + l) * ((-&1) ^ l * «mixed»(P, x, j, l))"))))
				}))
			arg.Show(
				"the alternating double sum of the mixed terms vanishes",
				By(
					signedMixedRows,
					pairs,
					real_sum.CongruenceEverywhere.At(arg.TermAs[Set[Nat]]("{j:num | j < k + 1}"),
						arg.TermAs[Fun[Nat, Real]]("λj:num. (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l)"),
						arg.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<k} (-&1) ^ (j + l) * ((-&1) ^ l * «mixed»(P, x, j, l))")),
					AlternatingDoubleSum.At(k,
						arg.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λl:num. (-&1) ^ l * «mixed»(P, x, j, l)"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			n, m, k *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *VecFun[Real, DimN, DimM],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			open, smooth, maps, form Fact,
		) {
			arg.Do(Funext())
			x := arg.VecFixAs[Real, DimN]("x")
			P := arg.FixAs[Fun2[Nat, Nat, Real]]("P")
			left := arg.Have(
				"on the left, dω at f(x) on the Jacobian's action on P",
				"vec_form_pullback⟨n, m⟩(U, k + 1, f, vec_exterior_derivative⟨m⟩(V, k, ω), x, P) = "+
					"COND(x ∈ U, vec_exterior_derivative⟨m⟩(V, k, ω, f(x), «frame»(P, x)), &0)",
				Cite(PullbackDef))
			arg.Do(left.Rw(), Simp(Fwd(ExteriorDerivativeDef)))
			arg.Cases(arg.TermAs[Bool]("x ∈ U"))
			arg.Otherwise(
				"off U both sides vanish",
				func(a *Argument, outside Fact) {
					a.Show(
						"both guards fail",
						ByArith(outside))
				})
			arg.When(
				"at a point x of U",
				func(a *Argument, inU Fact) {
					signedRows := a.Have(
						"each signed row of the right side: dω's signed term plus the signed mixed terms",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < k + 1",
							},
							Conclusion: "(-&1) ^ j * " +
								"(Σ_{r<n} P(r, j) * " +
								"    partial_derivative( " +
								"        λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), r, x)) = " +
								"(-&1) ^ j * (Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s)) + " +
								"(-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l)",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							column := c.Assume()
							c.Show(
								"scale row j by its sign",
								ByArith(
									open,
									smooth,
									maps,
									form,
									inU,
									column,
									Scaled(c.TermAs[Real]("(-&1) ^ j"), At(rows, n, m, k, U, V, f, ω, x, P, j))))
						}))
					signedColumns := a.TermAs[Set[Nat]]("{j:num | j < k + 1}")
					signedChain := a.TermAs[Fun[Nat, Real]]("λj:num. " +
						"    (-&1) ^ j * Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s)")
					signedMixed := a.TermAs[Fun[Nat, Real]]("λj:num. (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l)")
					sides := a.Have(
						"the right side is dω's sum plus the mixed sum",
						"Σ_{j<k + 1} (-&1) ^ j * "+
							"Σ_{r<n} P(r, j) * "+
							"partial_derivative(λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), "+
							"    r, "+
							"    x) = "+
							"Σ_{j<k + 1} (-&1) ^ j * Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s) + "+
							"Σ_{j<k + 1} (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l)",
						By(
							signedRows,
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("k + 1")),
							real_sum.Congruence.At(signedColumns,
								a.TermAs[Fun[Nat, Real]]("λj:num. "+
									"    (-&1) ^ j * "+
									"    Σ_{r<n} P(r, j) * "+
									"    partial_derivative( "+
									"        λy:(num → real). vec_form_pullback⟨n, m⟩(U, k, f, ω, y, «omit»(P, k, j)), r, x)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. "+
									"    (-&1) ^ j * Σ_{s<m} «frame»(P, x, s, j) * «deleted partial»(P, x, j, s) + "+
									"    (-&1) ^ j * Σ_{l<k} «mixed»(P, x, j, l)")),
							real_sum.Add.At(signedChain, signedMixed, signedColumns)))
					a.Show(
						"the mixed sum cancels, leaving dω's sum",
						ByArith(sides, open, smooth, form, inU, maps.At(x), At(cancelling, n, m, k, U, V, f, ω, x, P)))
				})
		})
	}),
})}

// PullbackRestrict — on an open V ⊆ U, the pullback over U along f, read
// only on V, is the pullback over V along any g that agrees with f on V. Off
// V both sides are zero. At x in V, x lies in U and f(x) = g(x), and two maps
// that agree on the open V have one Jacobian at its points
// (vec_smooth.JacobianOpenLocal), so both sides are ω at g(x) on one frame.
var PullbackRestrict = pullbackRestrictThm{family.Add(registry.ProofEntry{
	Name: "PullbackRestrict",
	Key:  "prop_3c137de2c3fc0b48",
	Reading: "Neither map need be smooth and ω need not be a form: at a point of the open V " +
		"the Jacobian reads each coordinate of the map only near that point. With g = f this says " +
		"that pulling back over U and then restricting to an open V ⊆ U is pulling back over V.",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f g:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"V ∈ euclidean_topology(n)",
			"V ⊆ U",
			"∀x:(num → real). x ∈ V ⇒ f(x) = g(x)",
		},
		Conclusion: "normalize_on(V, λP:(num → num → real). &0, vec_form_pullback⟨n, m⟩(U, k, f, ω)) = " +
			"vec_form_pullback⟨n, m⟩(V, k, g, ω)",
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f, g *VecFun[Real, DimN, DimM],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		openV, smaller, agree Fact,
	) {
		a.Show(
			"the two sides agree at every point and frame",
			Funext(),
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Cases(b.Term("x ∈ V"))
				b.Otherwise(
					"off V both sides are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"by the normalization to V and by the guard of the pullback over V",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(PullbackDef), Fwd(outside)),
							Refl())
					})
				b.When(
					"at a point of V the two maps and their Jacobians agree",
					func(c *Argument, inV Fact) {
						inU := c.Have(
							"x lies in U",
							"x ∈ U",
							BySets(inV, smaller))
						jacobian := c.Have(
							"f and g agree on the open V, so they have one Jacobian at x",
							"vec_jacobian_matrix⟨n, m⟩(f, x) = vec_jacobian_matrix⟨n, m⟩(g, x)",
							By(openV, agree, inV, vec_smooth.JacobianOpenLocal.At(V, f, g, x)))
						c.Show(
							"so both sides are ω at g(x) on one frame",
							Simp(
								Fwd(functions.NormalizeOnDef),
								Fwd(PullbackDef),
								Fwd(inV),
								Fwd(inU),
								Fwd(agree),
								Fwd(jacobian)),
							Refl())
					})
			}))
	}),
})}

// PullbackNormalizeTarget — a pullback along a map f that sends U into V reads
// the form only at points of V, so normalizing the form to zero off V first
// changes nothing: at a point x of U both pullbacks evaluate at f(x), which
// lies in V, and off U both are zero.
var PullbackNormalizeTarget = pullbackNormalizeTargetThm{family.Add(registry.ProofEntry{
	Name: "PullbackNormalizeTarget",
	Key:  "prop_6e36ebb3c5d9155c",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V"},
		Conclusion: "vec_form_pullback⟨n, m⟩(U, k, f, normalize_on(V, λP:(num → num → real). &0, ω)) = " +
			"vec_form_pullback⟨n, m⟩(U, k, f, ω)",
	}, func(
		a *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		maps Fact,
	) {
		zero := a.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")
		a.Show(
			"the two pullbacks agree at every point and frame",
			Funext(),
			Derive(func(b *Argument) {
				x := b.VecFixAs[Real, DimN]("x")
				b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Show(
					"at a point of U the form is read at f(x), which lies in V, and off U both are zero",
					Simp(Fwd(PullbackDef)),
					By(maps.At(x), functions.NormalizeOnIn.At(V, zero, ω, f.Apply(x))))
			}))
	}),
})}

// PullbackAtJacobian — a pullback along h, read at g(y) on the Jacobian of g
// at y, is the form at h(g(y)) on the Jacobian of h ∘ g at y: the pullback
// reads the form on the Jacobian of h times its frame, cut to its block, which
// the Jacobian of g already is, and that product is the Jacobian of h ∘ g by
// the chain rule.
var PullbackAtJacobian = pullbackAtJacobianThm{family.Add(registry.ProofEntry{
	Name: "PullbackAtJacobian",
	Key:  "prop_845d3ab29284718f",
	Build: family.Theorem(Statement{
		Binders: "∀m n l:num. " +
			"∀U W V:set(num → real). " +
			"∀g h:((num → real) → num → real). " +
			"∀β:((num → real) → (num → num → real) → real). " +
			"∀y:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(m)",
			"W ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨m, n⟩(U, g)",
			"∀x:(num → real). x ∈ U ⇒ g(x) ∈ W",
			"vec_smooth_map_on⟨n, l⟩(W, h)",
			"y ∈ U",
			"g(y) ∈ V",
		},
		Conclusion: "vec_form_pullback⟨n, l⟩(V, m, h, β, g(y), vec_jacobian_matrix⟨m, n⟩(g, y)) = " +
			"β(h(g(y)), vec_jacobian_matrix⟨m, l⟩(h ∘ g, y))",
	}, func(
		a *Argument,
		m, n, l *Expr[Nat],
		U, W, V *Expr[Set[Fun[Nat, Real]]],
		g, h *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		y *Expr[Fun[Nat, Real]],
		openU, openW, smoothG, mapsG, smoothH, inU, inV Fact,
	) {
		chain := a.Have(
			"by the chain rule the Jacobian of h ∘ g at y is h's at g(y) times g's at y",
			"vec_jacobian_matrix⟨m, l⟩(h ∘ g, y) = "+
				"matrix_mul(n, vec_jacobian_matrix⟨n, l⟩(h, g(y)), vec_jacobian_matrix⟨m, n⟩(g, y))",
			By(
				openU,
				openW,
				mapsG,
				inU,
				GroupPremises(smoothG, At(vec_smooth.VecSmoothMapClassOne, m, n, U, g)),
				GroupPremises(smoothH, At(vec_smooth.VecSmoothMapClassOne, n, l, W, h)),
				At(vec_smooth.JacobianChain, m, n, l, U, W, g, h, y)))
		cut := a.Have(
			"the Jacobian of g vanishes past its n × m block",
			"«cut»(vec_jacobian_matrix⟨m, n⟩(g, y), m) = vec_jacobian_matrix⟨m, n⟩(g, y)",
			Funext(),
			Simp(Fwd(vec_smooth.JacobianMatrixDef)),
			ByArith())
		a.Show(
			"the pullback at g(y) ∈ V reads β on the Jacobian of h times that block",
			Simp(Fwd(PullbackDef)),
			By(inV, cut, chain))
	}),
})}

// PullbackIdentityFrame — at a point of its domain, the pullback of a form of
// degree n along a map of ℝⁿ, read on the identity frame, is the form at the
// image on the Jacobian: the Jacobian times the identity block is the
// Jacobian, which vanishes past its n columns.
var PullbackIdentityFrame = pullbackIdentityFrameThm{family.Add(registry.ProofEntry{
	Name: "PullbackIdentityFrame",
	Key:  "prop_7974fead2f1f8ab1",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀β:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{"x ∈ V"},
		Conclusion: "vec_form_pullback⟨n, m⟩(V, n, f, β, x, λi:num. λj:num. COND(i = j, &1, &0)) = " +
			"β(f(x), vec_jacobian_matrix⟨n, m⟩(f, x))",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		V *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Expr[Fun[Nat, Real]],
		inV Fact,
	) {
		product := a.Have(
			"the Jacobian times the identity block is the Jacobian",
			"matrix_mul(n, vec_jacobian_matrix⟨n, m⟩(f, x), «cut»(λi:num. λj:num. COND(i = j, &1, &0), n)) = "+
				"vec_jacobian_matrix⟨n, m⟩(f, x)",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				c := b.FixAs[Nat]("c")
				b.Do(Simp(Fwd(matrix.MatrixMulDef), Fwd(euclidean.DotIsSum), Fwd(matrix.TransposeDef)))
				weights := b.Have(
					"the identity block weighs entry s of row r by 1 at s = c < n and by 0 elsewhere",
					"∀s:num. "+
						"    vec_jacobian_matrix⟨n, m⟩(f, x, r, s) * COND(s < n ∧ c < n, COND(s = c, &1, &0), &0) = "+
						"    COND(s = c, COND(c < n, vec_jacobian_matrix⟨n, m⟩(f, x, r, c), &0), &0)",
					b.ForEach(func(_ *Expr[Nat]) Action {
						return Chain(CondRewrite(), ByArith())
					}))
				b.Show(
					"so the row sum keeps entry c alone, which is zero past the n columns",
					Simp(Fwd(weights), Fwd(real_sum.Delta)),
					ByArith(At(vec_smooth.JacobianMatrixDef, n, m, f, x, r, c)))
			}))
		a.Show(
			"the pullback at x ∈ V reads β on that product",
			Simp(Fwd(PullbackDef)),
			By(inV, product))
	}),
})}

// PullbackLocalFactor — if f carries an open W ⊆ U into V and g ∘ f agrees
// with h on W, then pulling a form back along g and then along f over U,
// read only on W, is pulling it back along h over W. Restricted to the open W
// the outer pullback is the pullback over W (PullbackRestrict); there the two
// pullbacks compose to the pullback along g ∘ f (PullbackCompose); and a
// pullback over W reads its map only on W, where g ∘ f is h (PullbackRestrict
// again).
var PullbackLocalFactor = pullbackLocalFactorThm{family.Add(registry.ProofEntry{
	Name: "PullbackLocalFactor",
	Key:  "prop_c9120648c8cacf66",
	Build: family.Theorem(Statement{
		Binders: "∀n m l k:num. " +
			"∀U V W X:set(num → real). " +
			"∀f g h:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"W ∈ euclidean_topology(n)",
			"W ⊆ U",
			"V ∈ euclidean_topology(m)",
			"vec_smooth_map_on⟨n, m⟩(W, f)",
			"vec_smooth_map_on⟨m, l⟩(V, g)",
			"∀x:(num → real). x ∈ W ⇒ f(x) ∈ V",
			"∀x:(num → real). x ∈ W ⇒ g(f(x)) = h(x)",
			"vec_form_on⟨l⟩(X, k, ω)",
		},
		Conclusion: "normalize_on(W, " +
			"    λP:(num → num → real). &0, " +
			"    vec_form_pullback⟨n, m⟩(U, k, f, vec_form_pullback⟨m, l⟩(V, k, g, ω))) = " +
			"vec_form_pullback⟨n, l⟩(W, k, h, ω)",
	}, func(
		a *Argument,
		n, m, l, k *Expr[Nat],
		U, V, W, X *Expr[Set[Fun[Nat, Real]]],
		f, g, h *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		openW, inside, openV, smoothF, smoothG, mapsF, factors, form Fact,
	) {
		pulled := a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
			"vec_form_pullback⟨m, l⟩(V, k, g, ω)")
		first := a.VecFunAt[Real](n, m, "f")
		second := a.VecFunAt[Real](m, l, "g")
		composite := a.VecFunAt[Real](n, l, "g ∘ f")
		direct := a.VecFunAt[Real](n, l, "h")
		agree := a.Have(
			"on W the composite g ∘ f is h",
			"∀x:(num → real). x ∈ W ⇒ (g ∘ f)(x) = h(x)",
			By(Normalized, factors, functions.ComposeApply.At(g, f)))
		a.Show(
			"restricted to W, the two pullbacks are one pullback along h",
			CalcEq(
				Leg(
					a.Term("vec_form_pullback⟨n, m⟩(W, k, f, vec_form_pullback⟨m, l⟩(V, k, g, ω))"),
					"read only on the open W ⊆ U, the pullback over U is the pullback over W",
					By(openW, inside, PullbackRestrict.At(k, U, W, first, first, pulled))),
				Leg(
					a.Term("vec_form_pullback⟨n, l⟩(W, k, g ∘ f, ω)"),
					"over W, pulling back along g and then along f is pulling back along g ∘ f",
					By(openW, openV, smoothF, smoothG, mapsF, form, PullbackCompose.At(k, W, V, X, first, second, ω))),
				Leg(
					a.Term("normalize_on(W, λP:(num → num → real). &0, vec_form_pullback⟨n, l⟩(W, k, g ∘ f, ω))"),
					"a pullback over W is already zero off W",
					By(openW, set_order.SubsetRefl.At(W), PullbackRestrict.At(k, W, W, composite, composite, ω))),
				FinalLeg(
					"and the pullback over W reads its map only on W, where g ∘ f is h",
					By(openW, agree, set_order.SubsetRefl.At(W), PullbackRestrict.At(k, W, W, composite, direct, ω)))))
	}),
})}
