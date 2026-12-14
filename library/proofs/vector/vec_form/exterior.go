// The exterior derivative raises degree, is linear, squares to zero,
// and is a derivation of the shuffle product with the degree sign. On the
// identity frame it is the alternating sum of the partial derivatives along
// the columns.

package vec_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// ExteriorDerivativeForm — the exterior derivative of a k-form is a
// (k + 1)-form. FormFromAlternating reduces this to dω's values: smooth at a
// fixed frame, zero off U, reading only the n×(k + 1) block, linear in each
// column and zero on two equal adjacent columns. A column l enters the
// term deleting l only as the factor P(r, l), and the other terms through a
// column of the deleted frame, where ω is linear; two equal adjacent columns
// leave every other deleted frame with two equal columns, where ω vanishes,
// and give the two terms deleting them the same value with opposite signs.
var ExteriorDerivativeForm = exteriorDerivativeFormThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeForm",
	Key:  "prop_3053fcf25286031d",
	Build: family.Sections(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "vec_form_on⟨n⟩(U, k + 1, vec_exterior_derivative⟨n⟩(U, k, ω))",
		Abbrev: Abbrev{
			{Name: "d", Text: "vec_exterior_derivative⟨n⟩(U, k, ω)"},
			{Name: "coordinate sum", Text: "λQ:(num → num → real). λy:(num → real). " +
				"    Σ_{j<k + 1} (-&1) ^ j * " +
				"    Σ_{r<n} Q(r, j) * " +
				"    partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y)"},
			{Name: "deleted partial", Text: "λw:(num → real). λm:num. λr:num. " +
				"    partial_derivative(λy:(num → real). ω(y, «omit»(«with column»(P, j, w), k, m)), r, x)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sumLinear := ctx.Lemma(Statement{
			Binders:    "∀N:num. ∀c:real. ∀f g h:(num → real).",
			Hypotheses: []string{"∀r:num. r < N ⇒ f(r) = c * g(r) + h(r)"},
			Conclusion: "Σ_{r<N} f(r) = c * Σ_{r<N} g(r) + Σ_{r<N} h(r)",
		}, func(a *Argument, N *Expr[Nat], c *Expr[Real], f, g, h *Arrow[Nat, Real], termwise Fact) {
			regrouped := a.Have(
				"termwise the sums agree",
				"Σ_{r<N} f(r) = Σ_{r<N} (c * g(r) + h(r))",
				By(termwise, real_sum.Congruence))
			a.Show(
				"a finite sum is additive and commutes with a constant factor",
				By(regrouped, num_segment.FiniteBelowStrict.At(N), real_sum.Add, real_sum.ScalarLeft))
		})
		pairSum := ctx.Lemma(Statement{
			Binders:    "∀N j:num. ∀f:(num → real).",
			Hypotheses: []string{"j + 1 < N", "∀m:num. m < N ∧ m ≠ j ∧ m ≠ j + 1 ⇒ f(m) = &0"},
			Conclusion: "Σ_{m<N} f(m) = f(j) + f(j + 1)",
		}, func(a *Argument, N, j *Expr[Nat], f *Arrow[Nat, Real], inside, elsewhere Fact) {
			pointwise := a.Have(
				"f is its values at j and j + 1 and zero elsewhere",
				"∀m:num. m < N ⇒ f(m) = COND(m = j, f(j), &0) + COND(m = j + 1, f(j + 1), &0)",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					below := b.Assume()
					b.Cases(b.Term("m = j ∨ m = j + 1"))
					b.When(
						"at j or j + 1 one indicator is f's value there",
						func(c *Argument, there Fact) {
							c.Show(
								"the other indicator is zero",
								ByArith(there))
						})
					b.Otherwise(
						"elsewhere f vanishes",
						func(c *Argument, away Fact) {
							apart := c.Have(
								"m is neither j nor j + 1",
								"m ≠ j ∧ m ≠ j + 1",
								ByArith(away))
							c.Show(
								"both indicators are zero",
								ByArith(apart, below, elsewhere.At(m)))
						})
				}))
			split := a.Have(
				"so the sum is that of the two indicators",
				"Σ_{m<N} f(m) = Σ_{m<N} (COND(m = j, f(j), &0) + COND(m = j + 1, f(j + 1), &0))",
				By(pointwise, real_sum.Congruence))
			a.Show(
				"each indicator sums to its value, j and j + 1 being below N",
				Simp(Fwd(split)),
				Simp(Rev(real_sum.Add), Fwd(num_segment.FiniteBelowStrict), Fwd(real_sum.Delta)),
				ByArith(inside))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			form Fact,
		) {
			kPlus := a.TermAs[Nat]("k + 1")
			open := a.Have(
				"U is open, being the domain of ω",
				"U ∈ euclidean_topology(n)",
				By(form, FormOnDef))
			vectors := a.Have(
				"its points are n-vectors",
				"U ⊆ {u:num → real | vec⟨n⟩(u)}",
				By(open, euclidean_topology.OpenSubsetSpace.At(n, U)))
			smooth := a.Have(
				"at a fixed frame dω's values are smooth on U",
				"∀Q:(num → num → real). vec_smooth_on⟨n⟩(U, λy:(num → real). «d»(y, Q))",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Real]]("Q")
					terms := b.Have(
						"each term Q(r, j)·∂ᵣω(·, Q without column j) is smooth on U",
						Statement{
							Binders:    "∀j r:num.",
							Hypotheses: []string{"r < n"},
							Conclusion: "vec_smooth_on⟨n⟩(U, " +
								"    λy:(num → real). Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							r := c.FixAs[Nat]("r")
							rBelow := c.Assume()
							value := c.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «omit»(Q, k, j))")
							c.Show(
								"a constant times a partial of a smooth function",
								By(
									open,
									vectors,
									rBelow,
									form,
									FormValueSmooth.At(n, k, U, ω, c.TermAs[Fun2[Nat, Nat, Real]]("«omit»(Q, k, j)")),
									vec_smooth.SmoothPartial.At(n, U, value, r),
									vec_smooth.SmoothConst.At(n, U, c.TermAs[Real]("Q(r, j)")),
									vec_smooth.SmoothMul.At(n, U,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). Q(r, j)"),
										c.TermAs[Fun[Fun[Nat, Real], Real]](
											"partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r)"))))
						}))
					rows := b.Have(
						"so is each signed row sum",
						"∀j:num. "+
							"    vec_smooth_on⟨n⟩(U, "+
							"        λy:(num → real). "+
							"            (-&1) ^ j * "+
							"            Σ_{r<n} Q(r, j) * "+
							"            partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							c.Show(
								"a sign times a finite sum of smooth functions",
								By(
									open,
									vectors,
									terms.At(j),
									vec_smooth.SmoothSum.At(n, U, n, c.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
										"λr:num. λy:(num → real). "+
											"    Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y)")),
									vec_smooth.SmoothConst.At(n, U, c.TermAs[Real]("(-&1) ^ j")),
									vec_smooth.SmoothMul.At(n, U,
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). (-&1) ^ j"),
										c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). "+
											"    Σ_{r<n} Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y)"))))
						}))
					expansion := b.Have(
						"and so is the coordinate sum",
						"vec_smooth_on⟨n⟩(U, «coordinate sum»(Q))",
						By(
							open,
							rows,
							vec_smooth.SmoothSum.At(n, U, kPlus, b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
								"λj:num. λy:(num → real). "+
									"    (-&1) ^ j * "+
									"    Σ_{r<n} Q(r, j) * "+
									"    partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, y)"))))
					agree := b.Have(
						"on U it is dω at Q",
						"∀y:(num → real). y ∈ U ⇒ «coordinate sum»(Q, y) = «d»(y, Q)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Real]]("y")
							inside := c.Assume()
							c.Show(
								"the definition inside U",
								Unfold(ExteriorDerivativeDef),
								Simp(Fwd(inside)),
								Refl())
						}))
					b.Show(
						"smoothness passes to a function agreeing with it on the open set U",
						By(
							open,
							agree,
							expansion,
							vec_smooth.SmoothCongruence.At(n, U,
								b.TermAs[Fun[Fun[Nat, Real], Real]]("«coordinate sum»(Q)"),
								b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «d»(y, Q)"))))
				}))
			outside := a.Have(
				"dω vanishes off U",
				"∀x:(num → real). ∀P:(num → num → real). x ∉ U ⇒ «d»(x, P) = &0",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					off := b.Assume()
					b.Show(
						"the definition's guard",
						Unfold(ExteriorDerivativeDef),
						Simp(Fwd(off)),
						Refl())
				}))
			block := a.Have(
				"on U, dω reads only the n×(k + 1) block",
				Statement{
					Binders:    "∀x:(num → real). ∀P Q:(num → num → real).",
					Hypotheses: []string{"x ∈ U", "∀i j:num. i < n ∧ j < k + 1 ⇒ P(i, j) = Q(i, j)"},
					Conclusion: "«d»(x, P) = «d»(x, Q)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.FixAs[Fun2[Nat, Nat, Real]]("Q")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"P and Q agree on the block")
					frames := b.Have(
						"deleting a column leaves the same frame of P and of Q",
						"∀j:num. «omit»(P, k, j) = «omit»(Q, k, j)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("j")
							c.Do(Funext())
							u := c.FixAs[Nat]("u")
							c.FixAs[Nat]("v")
							c.Cases(c.Term("u < n ∧ v < k"))
							c.When(
								"inside the deleted frame both read the block at the same entry",
								func(d *Argument, inside Fact) {
									reads := d.Have(
										"that entry lies in the block",
										"u < n ∧ COND(v < j, v, v + 1) < k + 1",
										ByArith(inside))
									d.Show(
										"P and Q agree there",
										ByArith(inside, reads, given[1].At(u, d.TermAs[Nat]("COND(v < j, v, v + 1)"))))
								})
							c.Otherwise(
								"outside it both are zero",
								func(d *Argument, beyond Fact) {
									d.Show(
										"the deletion's guard",
										ByArith(beyond))
								})
						}))
					rows := b.Have(
						"and each signed row sum reads the entries P and Q share",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < k + 1"},
							Conclusion: "(-&1) ^ j * " +
								"Σ_{r<n} P(r, j) * " +
								"partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x) = " +
								"(-&1) ^ j * Σ_{r<n} Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x)",
						},
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							column := c.Assume()
							entries := c.Have(
								"termwise the rows agree",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < n"},
									Conclusion: "P(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x) = " +
										"Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x)",
								},
								Derive(func(d *Argument) {
									r := d.FixAs[Nat]("r")
									row := d.Assume()
									d.Show(
										"P(r, j) = Q(r, j)",
										By(row, column, given[1].At(r, j)))
								}))
							inner := c.Have(
								"so the row sums agree",
								"Σ_{r<n} P(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x) = "+
									"Σ_{r<n} Q(r, j) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, j)), r, x)",
								By(entries, real_sum.Congruence))
							c.Show(
								"with the same sign",
								By(inner))
						}))
					b.Show(
						"the two coordinate sums agree term by term",
						Unfold(ExteriorDerivativeDef),
						Simp(Fwd(given[0]), Fwd(frames)),
						By(rows, real_sum.Congruence))
				}))
			linear := a.Have(
				"on U, dω is linear in each column",
				Statement{
					Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num. ∀u v:(num → real). ∀c:real.",
					Hypotheses: []string{"x ∈ U", "j < k + 1"},
					Conclusion: "«d»(x, «with column»(P, j, λi:num. c * u(i) + v(i))) = " +
						"c * «d»(x, «with column»(P, j, u)) + «d»(x, «with column»(P, j, v))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.FixAs[Nat]("j")
					u := b.FixAs[Fun[Nat, Real]]("u")
					v := b.FixAs[Fun[Nat, Real]]("v")
					c := b.FixAs[Real]("c")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"j is a column")
					same := b.Have(
						"deleting column j forgets what stood there",
						"∀w:(num → real). «omit»(«with column»(P, j, w), k, j) = «omit»(P, k, j)",
						b.ForEach(func(w *Expr[Fun[Nat, Real]]) Action { return Chain(Funext(), ByArith()) }))
					shifted := b.Have(
						"deleting another column m moves column j to j or j − 1, below row n",
						Statement{
							Binders:    "∀m:num. ∀w:(num → real).",
							Hypotheses: []string{"m < k + 1 ∧ m ≠ j"},
							Conclusion: "«omit»(«with column»(P, j, w), k, m) = " +
								"«with column»(«omit»(P, k, m), COND(j < m, j, j - 1), λi:num. COND(i < n, w(i), &0))",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							d.FixAs[Fun[Nat, Real]]("w")
							other := d.Assume()
							d.Show(
								"entry by entry",
								Funext(),
								ByArith(given[1], other))
						}))
					cut := b.Have(
						"cut off below row n, the combination is the combination of the cut columns",
						"(λi:num. COND(i < n, c * u(i) + v(i), &0)) = "+
							"(λi:num. c * COND(i < n, u(i), &0) + COND(i < n, v(i), &0))",
						Funext(),
						ByArith())
					shiftedSum := b.Have(
						"so a combination in column j moves to the combination of the cut columns",
						Statement{
							Binders:    "∀m:num.",
							Hypotheses: []string{"m < k + 1 ∧ m ≠ j"},
							Conclusion: "«omit»(«with column»(P, j, λi:num. c * u(i) + v(i)), k, m) = " +
								"«with column»(«omit»(P, k, m), " +
								"    COND(j < m, j, j - 1), " +
								"    λi:num. c * COND(i < n, u(i), &0) + COND(i < n, v(i), &0))",
						},
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							other := d.Assume()
							d.Show(
								"the move of column j, at the combination",
								By(other, cut, shifted.At(m, d.TermAs[Fun[Nat, Real]]("λi:num. c * u(i) + v(i)"))))
						}))
					values := b.Have(
						"where ω is linear in that column, at every point",
						Statement{
							Binders:    "∀m:num. ∀y:(num → real).",
							Hypotheses: []string{"m < k + 1 ∧ m ≠ j"},
							Conclusion: "ω(y, «omit»(«with column»(P, j, λi:num. c * u(i) + v(i)), k, m)) = " +
								"c * ω(y, «omit»(«with column»(P, j, u), k, m)) + ω(y, «omit»(«with column»(P, j, v), k, m))",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							y := d.FixAs[Fun[Nat, Real]]("y")
							other := d.Assume()
							moved := d.Have(
								"the moved column is a column of the deleted frame",
								"COND(j < m, j, j - 1) < k",
								ByArith(given[1], other))
							d.Do(Simp(Fwd(shiftedSum), Fwd(shifted)))
							d.Show(
								"FormAlternating's linearity",
								By(form, moved, FormAlternating.At(n, k, U, ω, y)))
						}))
					partials := b.Have(
						"so its partials at x are linear there too",
						Statement{
							Binders:    "∀m r:num.",
							Hypotheses: []string{"m < k + 1 ∧ m ≠ j ∧ r < n"},
							Conclusion: "«deleted partial»(λi:num. c * u(i) + v(i), m, r) = " +
								"c * «deleted partial»(u, m, r) + «deleted partial»(v, m, r)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							r := d.FixAs[Nat]("r")
							other := d.Assume()
							uValue := d.TermAs[Fun[Fun[Nat, Real], Real]](
								"λy:(num → real). ω(y, «omit»(«with column»(P, j, u), k, m))")
							combined := d.Have(
								"the function is the combination of the two",
								"(λy:(num → real). ω(y, «omit»(«with column»(P, j, λi:num. c * u(i) + v(i)), k, m))) = "+
									"(λy:(num → real). "+
									"    c * ω(y, «omit»(«with column»(P, j, u), k, m)) + ω(y, «omit»(«with column»(P, j, v), k, m)))",
								Funext(),
								By(other, values))
							columnPartial := d.Have(
								"whatever stands in column j, the term has its partial along r at x",
								"∀w:(num → real). "+
									"    partial_derivative_at(λy:(num → real). ω(y, «omit»(«with column»(P, j, w), k, m)), "+
									"        r, "+
									"        x, "+
									"        «deleted partial»(w, m, r))",
								Derive(func(e *Argument) {
									e.FixAs[Fun[Nat, Real]]("w")
									e.Show(
										"ω at a fixed frame is smooth on U, so differentiable along r at x",
										By(
											form,
											other,
											given[0],
											FormValueSmooth.At(
												n, k, U, ω, e.TermAs[Fun2[Nat, Nat, Real]]("«omit»(«with column»(P, j, w), k, m)")),
											vec_smooth.SmoothPartial.At(
												n,
												U,
												e.TermAs[Fun[Fun[Nat, Real], Real]](
													"λy:(num → real). ω(y, «omit»(«with column»(P, j, w), k, m))"),
												r)))
								}))
							d.Show(
								"partial derivatives scale and add",
								Simp(Fwd(combined)),
								By(
									columnPartial.At(u),
									columnPartial.At(v),
									vec_smooth.PartialDerivativeScale.At(uValue, r, x, c, d.TermAs[Real]("«deleted partial»(u, m, r)")),
									vec_smooth.PartialDerivativeAdd,
									vec_smooth.PartialDerivativeValue))
						}))
					terms := b.Have(
						"so every term of dω is linear in column j",
						Statement{
							Binders:    "∀m r:num.",
							Hypotheses: []string{"m < k + 1 ∧ r < n"},
							Conclusion: "«with column»(P, j, λi:num. c * u(i) + v(i), r, m) * " +
								"«deleted partial»(λi:num. c * u(i) + v(i), m, r) = " +
								"c * («with column»(P, j, u, r, m) * «deleted partial»(u, m, r)) + " +
								"«with column»(P, j, v, r, m) * «deleted partial»(v, m, r)",
						},
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							r := d.FixAs[Nat]("r")
							bounds := d.Assume()
							d.Cases(d.Term("m = j"))
							d.When(
								"the term deleting column j carries it only as the factor",
								func(e *Argument, here Fact) {
									e.Do(Simp(Fwd(here)), Simp(Fwd(same)))
									e.Show(
										"its deleted frame does not read column j",
										ByArith())
								})
							d.Otherwise(
								"another term carries column j in its deleted frame",
								func(e *Argument, other Fact) {
									split := e.Have(
										"where the partials are linear",
										"«deleted partial»(λi:num. c * u(i) + v(i), m, r) = "+
											"c * «deleted partial»(u, m, r) + «deleted partial»(v, m, r)",
										By(other, bounds, partials.At(m, r)))
									e.Show(
										"and the factor P(r, m) is the same",
										Simp(Fwd(split)),
										ByArith(other))
								})
						}))
					rows := b.Have(
						"so is every signed row sum",
						Statement{
							Binders:    "∀m:num.",
							Hypotheses: []string{"m < k + 1"},
							Conclusion: "(-&1) ^ m * " +
								"Σ_{r<n} «with column»(P, j, λi:num. c * u(i) + v(i), r, m) * " +
								"«deleted partial»(λi:num. c * u(i) + v(i), m, r) = " +
								"c * ((-&1) ^ m * Σ_{r<n} «with column»(P, j, u, r, m) * «deleted partial»(u, m, r)) + " +
								"(-&1) ^ m * Σ_{r<n} «with column»(P, j, v, r, m) * «deleted partial»(v, m, r)",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							column := d.Assume()
							inner := d.Have(
								"the row sum is linear",
								"Σ_{r<n} «with column»(P, j, λi:num. c * u(i) + v(i), r, m) * "+
									"«deleted partial»(λi:num. c * u(i) + v(i), m, r) = "+
									"c * Σ_{r<n} «with column»(P, j, u, r, m) * «deleted partial»(u, m, r) + "+
									"Σ_{r<n} «with column»(P, j, v, r, m) * «deleted partial»(v, m, r)",
								By(column, terms, sumLinear))
							d.Show(
								"and so is its signed value",
								Simp(Fwd(inner)),
								ByArith())
						}))
					b.Show(
						"so is the sum over the deleted column",
						Unfold(ExteriorDerivativeDef),
						Simp(Fwd(given[0])),
						By(rows, sumLinear))
				}))
			adjacent := a.Have(
				"on U, dω vanishes on two equal adjacent columns",
				Statement{
					Binders:    "∀x:(num → real). ∀P:(num → num → real). ∀j:num.",
					Hypotheses: []string{"x ∈ U", "j + 1 < k + 1", "∀i:num. P(i, j) = P(i, j + 1)"},
					Conclusion: "«d»(x, P) = &0",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					b.FixAs[Fun2[Nat, Nat, Real]]("P")
					b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in U",
						"j + 1 is a column",
						"columns j and j + 1 are equal")
					vanish := b.Have(
						"deleting another column leaves two equal adjacent columns, where ω vanishes",
						"∀m:num. ∀y:(num → real). m < k + 1 ∧ m ≠ j ∧ m ≠ j + 1 ⇒ ω(y, «omit»(P, k, m)) = &0",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							y := d.FixAs[Fun[Nat, Real]]("y")
							other := d.Assume()
							equal := d.Have(
								"the two columns now stand at j or j − 1 and the next",
								Statement{
									Binders:    "∀r:num.",
									Hypotheses: []string{"r < n"},
									Conclusion: "«omit»(P, k, m, r, COND(j < m, j, j - 1)) = " +
										"«omit»(P, k, m, r, COND(j < m, j, j - 1) + 1)",
								},
								Derive(func(e *Argument) {
									r := e.FixAs[Nat]("r")
									e.Assume()
									e.Show(
										"both read P's columns j and j + 1",
										ByArith(given[1], other, given[2].At(r)))
								}))
							order := d.Have(
								"and both are columns of the deleted frame",
								"COND(j < m, j, j - 1) < COND(j < m, j, j - 1) + 1 ∧ COND(j < m, j, j - 1) + 1 < k",
								ByArith(given[1], other))
							d.Show(
								"FormAlternating's equal columns",
								By(form, order, equal, FormAlternating.At(n, k, U, ω, y)))
						}))
					offTerms := b.Have(
						"so the terms deleting another column vanish",
						Statement{
							Binders:    "∀m:num.",
							Hypotheses: []string{"m < k + 1 ∧ m ≠ j ∧ m ≠ j + 1"},
							Conclusion: "(-&1) ^ m * " +
								"Σ_{r<n} P(r, m) * " +
								"partial_derivative(λy:(num → real). ω(y, «omit»(P, k, m)), r, x) = " +
								"&0",
						},
						Derive(func(d *Argument) {
							d.FixAs[Nat]("m")
							other := d.Assume()
							zero := d.TermAs[Real]("&0")
							flat := d.Have(
								"ω at the deleted frame is the constant 0",
								"(λy:(num → real). ω(y, «omit»(P, k, m))) = (λy:(num → real). &0)",
								Funext(),
								By(other, vanish))
							constant := d.Have(
								"whose partials vanish",
								"∀r:num. partial_derivative(λy:(num → real). ω(y, «omit»(P, k, m)), r, x) = &0",
								Simp(Fwd(flat)),
								d.ForEach(func(r *Expr[Nat]) Action {
									return By(
										vec_smooth.PartialDerivativeValue.At(
											d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). &0"), r, x, zero),
										vec_smooth.PartialDerivativeConst.At(r, x, zero))
								}))
							d.Show(
								"a sum of zeros",
								Simp(Fwd(constant), Fwd(real_ring.MulRightZero), Fwd(real_sum.Zero)),
								ByArith())
						}))
					same := b.Have(
						"deleting column j or column j + 1 leaves the same frame",
						"«omit»(P, k, j + 1) = «omit»(P, k, j)",
						Derive(func(d *Argument) {
							d.Do(Funext())
							u := d.FixAs[Nat]("u")
							d.FixAs[Nat]("v")
							d.Show(
								"columns j and j + 1 agree",
								ByArith(given[2].At(u)))
						}))
					pair := b.Have(
						"so only the terms deleting j and j + 1 remain",
						"Σ_{m<k + 1} (-&1) ^ m * "+
							"Σ_{r<n} P(r, m) * "+
							"partial_derivative(λy:(num → real). ω(y, «omit»(P, k, m)), r, x) = "+
							"(-&1) ^ j * "+
							"Σ_{r<n} P(r, j) * "+
							"partial_derivative(λy:(num → real). ω(y, «omit»(P, k, j)), r, x) + "+
							"(-&1) ^ (j + 1) * "+
							"Σ_{r<n} P(r, j + 1) * "+
							"partial_derivative(λy:(num → real). ω(y, «omit»(P, k, j + 1)), r, x)",
						By(given[1], offTerms, pairSum))
					b.Show(
						"and these are one value with opposite signs",
						Unfold(ExteriorDerivativeDef),
						Simp(Fwd(given[0])),
						Simp(Fwd(pair)),
						Simp(Fwd(same), Rev(given[2]), Fwd(real_pow.PowAddOne)),
						ByArith())
				}))
			a.Show(
				"FormFromAlternating at degree k + 1",
				By(
					open,
					smooth,
					outside,
					block,
					linear,
					adjacent,
					FormFromAlternating.At(
						n, kPlus, U, a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("«d»"))))
		})
	}),
})}

// ExteriorDerivativeLinear — on an open set the exterior derivative is a
// linear map from the k-forms to the (k + 1)-forms. Off U both sides of each
// law vanish; on U, at each deleted frame, the partial derivatives of u + v and
// of c·u are those of u and v added and of u scaled, since a form's value at a
// fixed frame is smooth, and the two signed sums that define d pass the sum
// and the factor through.
var ExteriorDerivativeLinear = exteriorDerivativeLinearThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeLinear",
	Key:  "prop_3ca997452f9fc62c",
	Build: family.Sections(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    vec_form_module⟨n⟩(U, k), " +
			"    vec_form_module⟨n⟩(U, k + 1), " +
			"    vec_exterior_derivative⟨n⟩(U, k))",
		Abbrev: Abbrev{
			{Name: "row", Text: "λw:((num → real) → (num → num → real) → real). λj:num. " +
				"    Σ_{r<n} P(r, j) * partial_derivative(λy:(num → real). w(y, «omit»(P, k, j)), r, x)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		weightedAdd := ctx.Lemma(Statement{
			Binders:    "∀N:num. ∀p f g h:(num → real).",
			Hypotheses: []string{"∀r:num. r < N ⇒ f(r) = g(r) + h(r)"},
			Conclusion: "Σ_{r<N} p(r) * f(r) = Σ_{r<N} p(r) * g(r) + Σ_{r<N} p(r) * h(r)",
		}, func(a *Argument, N *Expr[Nat], p, f, g, h *Arrow[Nat, Real], termwise Fact) {
			distributed := a.Have(
				"the weight distributes over each term",
				"∀r:num. r < N ⇒ p(r) * f(r) = p(r) * g(r) + p(r) * h(r)",
				By(termwise, real_construction.LeftDistrib))
			regrouped := a.Have(
				"so termwise the sums agree",
				"Σ_{r<N} p(r) * f(r) = Σ_{r<N} (p(r) * g(r) + p(r) * h(r))",
				By(distributed, real_sum.Congruence))
			a.Show(
				"a finite sum is additive",
				By(regrouped, num_segment.FiniteBelowStrict.At(N), real_sum.Add))
		})
		weightedScale := ctx.Lemma(Statement{
			Binders:    "∀N:num. ∀c:real. ∀p f g:(num → real).",
			Hypotheses: []string{"∀r:num. r < N ⇒ f(r) = c * g(r)"},
			Conclusion: "Σ_{r<N} p(r) * f(r) = c * Σ_{r<N} p(r) * g(r)",
		}, func(a *Argument, N *Expr[Nat], c *Expr[Real], p, f, g *Arrow[Nat, Real], termwise Fact) {
			moved := a.Have(
				"the factor c moves past the weight in each term",
				"∀r:num. r < N ⇒ p(r) * f(r) = c * (p(r) * g(r))",
				By(termwise, real_construction.MulSym, real_construction.MulAssoc))
			regrouped := a.Have(
				"so termwise the sums agree",
				"Σ_{r<N} p(r) * f(r) = Σ_{r<N} c * (p(r) * g(r))",
				By(moved, real_sum.Congruence))
			a.Show(
				"a constant factor leaves a finite sum",
				By(regrouped, real_sum.ScalarLeft))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			open Fact,
		) {
			kPlus := a.TermAs[Nat]("k + 1")
			a.Show(
				"read through the pointwise operations of the form modules, d is linear",
				Unfold(module_homomorphism.ModuleHomomorphismDef),
				Simp(Fwd(function_module.FunAddDef), Fwd(function_module.FunSmulDef)),
				SplitConjAll(
					Case(
						"the k-forms on the open set U are a real module",
						By(open, FormModule.At(n, k, U))),
					Case(
						"so are the (k + 1)-forms",
						By(open, FormModule.At(n, kPlus, U))),
					Case(
						"d carries a k-form to a (k + 1)-form",
						By(ExteriorDerivativeForm)),
					Case(
						"d(u + v) = du + dv",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("u")
							v := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("v")
							forms := b.Conjuncts(
								b.Assume(),
								"u is a k-form",
								"so is v")
							b.Show(
								"at each point x and frame P",
								Funext(),
								Derive(func(d *Argument) {
									d.FixAs[Fun[Nat, Real]]("x")
									d.FixAs[Fun2[Nat, Nat, Real]]("P")
									d.Cases(d.Term("x ∈ U"))
									d.When(
										"on U the partial derivatives add",
										func(e *Argument, inU Fact) {
											partials := e.Have(
												"along each coordinate the partial derivative of u + v at a frame is the sum of those of u and v",
												Statement{
													Binders:    "∀Q:(num → num → real). ∀r:num.",
													Hypotheses: []string{"r < n"},
													Conclusion: "partial_derivative(λy:(num → real). u(y, Q) + v(y, Q), r, x) = " +
														"partial_derivative(λy:(num → real). u(y, Q), r, x) + " +
														"partial_derivative(λy:(num → real). v(y, Q), r, x)",
												},
												Derive(func(f *Argument) {
													Q := f.FixAs[Fun2[Nat, Nat, Real]]("Q")
													r := f.FixAs[Nat]("r")
													below := f.Assume()
													uQ := f.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). u(y, Q)")
													vQ := f.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). v(y, Q)")
													f.Show(
														"u and v at Q are smooth on U, so differentiable along r at x, and derivatives add",
														By(
															inU,
															below,
															forms[0],
															forms[1],
															FormValueSmooth.At(n, k, U, u, Q),
															FormValueSmooth.At(n, k, U, v, Q),
															vec_smooth.SmoothPartial.At(n, U, uQ, r),
															vec_smooth.SmoothPartial.At(n, U, vQ, r),
															vec_smooth.PartialDerivativeAdd,
															vec_smooth.PartialDerivativeValue))
												}))
											rows := e.Have(
												"so each row of d(u + v) is the sum of those of du and dv",
												Statement{
													Binders:    "∀j:num.",
													Hypotheses: []string{"j < k + 1"},
													Conclusion: "«row»(λz:(num → real). λQ:(num → num → real). u(z, Q) + v(z, Q), j) = " +
														"«row»(u, j) + «row»(v, j)",
												},
												By(partials, weightedAdd))
											e.Show(
												"and so is their signed sum",
												Unfold(ExteriorDerivativeDef),
												Simp(Fwd(inU)),
												By(rows, weightedAdd))
										})
									d.Otherwise(
										"off U all three values are zero",
										func(e *Argument, outside Fact) {
											e.Show(
												"d vanishes off U",
												Unfold(ExteriorDerivativeDef),
												Simp(Fwd(outside)),
												ByArith())
										})
								}))
						})),
					Case(
						"d(c·u) = c·du",
						Derive(func(b *Argument) {
							c := b.FixAs[Real]("c")
							u := b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("u")
							form := b.Conjuncts(
								b.Assume(),
								"c is a scalar",
								"u is a k-form")[1]
							b.Show(
								"at each point x and frame P",
								Funext(),
								Derive(func(d *Argument) {
									x := d.FixAs[Fun[Nat, Real]]("x")
									d.FixAs[Fun2[Nat, Nat, Real]]("P")
									d.Cases(d.Term("x ∈ U"))
									d.When(
										"on U the partial derivatives scale",
										func(e *Argument, inU Fact) {
											partials := e.Have(
												"along each coordinate the partial derivative of c·u at a frame is c times that of u",
												Statement{
													Binders:    "∀Q:(num → num → real). ∀r:num.",
													Hypotheses: []string{"r < n"},
													Conclusion: "partial_derivative(λy:(num → real). c * u(y, Q), r, x) = " +
														"c * partial_derivative(λy:(num → real). u(y, Q), r, x)",
												},
												Derive(func(f *Argument) {
													Q := f.FixAs[Fun2[Nat, Nat, Real]]("Q")
													r := f.FixAs[Nat]("r")
													below := f.Assume()
													uQ := f.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). u(y, Q)")
													f.Show(
														"u at Q is smooth on U, so differentiable along r at x, and the derivative scales",
														By(
															inU,
															below,
															form,
															FormValueSmooth.At(n, k, U, u, Q),
															vec_smooth.SmoothPartial.At(n, U, uQ, r),
															vec_smooth.PartialDerivativeScale.At(
																uQ, r, x, c, f.TermAs[Real]("partial_derivative(λy:(num → real). u(y, Q), r, x)")),
															vec_smooth.PartialDerivativeValue))
												}))
											rows := e.Have(
												"so each row of d(c·u) is c times that of du",
												Statement{
													Binders:    "∀j:num.",
													Hypotheses: []string{"j < k + 1"},
													Conclusion: "«row»(λz:(num → real). λQ:(num → num → real). c * u(z, Q), j) = c * «row»(u, j)",
												},
												By(partials, weightedScale))
											e.Show(
												"and so is their signed sum",
												Unfold(ExteriorDerivativeDef),
												Simp(Fwd(inU)),
												By(rows, weightedScale))
										})
									d.Otherwise(
										"off U both values are zero",
										func(e *Argument, outside Fact) {
											e.Show(
												"d vanishes off U",
												Unfold(ExteriorDerivativeDef),
												Simp(Fwd(outside)),
												ByArith())
										})
								}))
						}))))
		})
	}),
})}

// AlternatingDoubleSum — a double sum with alternating signs vanishes when
// each term deleting the pair a < b in one order equals the term deleting it
// in the other: the sign identity behind d² = 0. By induction on N: passing
// from N to N + 1 adds the column i = N and the row j = N + 1, and the
// hypothesis at b = N + 1 matches each term of the row with the opposite of
// a term of the column.
var AlternatingDoubleSum = alternatingDoubleSumThm{family.Add(registry.ProofEntry{
	Name: "AlternatingDoubleSum",
	Key:  "prop_e1fbd363df0e0f",
	Reading: "(b, a) ↦ (a, b − 1) matches the entries of the rectangle j ≤ N, i < N below " +
		"the diagonal, i < j, one to one with those on or above it, j ≤ i, and the exponents of " +
		"matched entries differ by one: the hypothesis is exactly that matched entries are equal.",
	Build: family.Theorem(Statement{
		Binders:    "∀N:num. ∀A:(num → num → real).",
		Hypotheses: []string{"∀a b:num. a < b ∧ b ≤ N ⇒ A(b, a) = A(a, b - 1)"},
		Conclusion: "Σ_{j<N + 1} Σ_{i<N} (-&1) ^ (j + i) * A(j, i) = &0",
	},
		func(a *Argument) {
			a.Induct("N")
			a.Base(
				"at N = 0 every inner sum is empty",
				func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Real]]("A")
					b.Assume()
					b.Show(
						"an empty sum is 0, and so is a sum of zeros",
						Simp(Fwd(real_sum.BelowClauses), Fwd(real_sum.Zero)),
						Refl())
				})
			a.Step(
				"passing to N + 1 adds the column i = N and the row j = N + 1, which cancel",
				func(b *Argument, ih Fact) {
					// read the step's suc(N) as N + 1
					b.Do(Simp(Fwd(nat_arith.Add1)))
					A := b.FixAs[Fun2[Nat, Nat, Real]]("A")
					swap := b.Assume()
					N := b.TermAs[Nat]("N")
					earlier := b.Have(
						"the hypothesis holds in particular for b ≤ N",
						"∀a b:num. a < b ∧ b ≤ N ⇒ A(b, a) = A(a, b - 1)",
						ByArith(swap))
					split := b.Have(
						"split off the last row j = N + 1 and, in each row, the last column i = N",
						"Σ_{j<N + 1 + 1} Σ_{i<N + 1} (-&1) ^ (j + i) * A(j, i) = "+
							"Σ_{j<N + 1} Σ_{i<N} (-&1) ^ (j + i) * A(j, i) + "+
							"(Σ_{j<N + 1} (-&1) ^ (j + N) * A(j, N) + Σ_{i<N + 1} (-&1) ^ (N + 1 + i) * A(N + 1, i))",
						Simp(Rev(nat_arith.Add1), Fwd(real_sum.BelowClauses)),
						ByArith(
							num_segment.FiniteBelowStrict.At(N),
							real_sum.Add.At(
								b.TermAs[Fun[Nat, Real]]("λj:num. Σ_{i<N} (-&1) ^ (j + i) * A(j, i)"),
								b.TermAs[Fun[Nat, Real]]("λj:num. (-&1) ^ (j + N) * A(j, N)"),
								b.TermAs[Set[Nat]]("{i:num | i < N}"))))
					sign := b.Have(
						"a term of the row carries the opposite sign of a term of the column",
						"∀i:num. (-&1) ^ (N + 1 + i) = -((-&1) ^ (i + N))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							exponent := c.Have(
								"its exponent is one more",
								"N + 1 + i = i + N + 1",
								ByArith())
							c.Show(
								"one more factor -1",
								ByArith(exponent, real_pow.PowAddOne.At(c.TermAs[Real]("-&1"), c.TermAs[Nat]("i + N"))))
						}))
					rowTerms := b.Have(
						"the hypothesis at a = i, b = N + 1 turns each term of the row into minus a term of the column",
						"∀i:num. i < N + 1 ⇒ (-&1) ^ (N + 1 + i) * A(N + 1, i) = -((-&1) ^ (i + N) * A(i, N))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							below := c.Assume()
							c.Show(
								"A(N + 1, i) is A(i, N), and the sign is reversed",
								Simp(Fwd(sign)),
								ByArith(swap.At(i, b.TermAs[Nat]("N + 1")), below))
						}))
					cancel := b.Have(
						"so the new column and the new row cancel",
						"Σ_{j<N + 1} (-&1) ^ (j + N) * A(j, N) + Σ_{i<N + 1} (-&1) ^ (N + 1 + i) * A(N + 1, i) = &0",
						ByArith(
							rowTerms,
							real_sum.Congruence.At(
								b.TermAs[Set[Nat]]("{i:num | i < N + 1}"),
								b.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ (N + 1 + i) * A(N + 1, i)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. -((-&1) ^ (i + N) * A(i, N))")),
							real_sum.Neg.At(
								b.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ (i + N) * A(i, N)"),
								b.TermAs[Set[Nat]]("{i:num | i < N + 1}"))))
					b.Show(
						"and the induction hypothesis makes the rest vanish",
						ByArith(split, ih.At(A), earlier, cancel))
				})
		}),
})}

// ColumnDeletionsCommute — deleting column j of a frame and then column
// i < j of what is left reads the same frame as deleting column i and then
// column j − 1: both remove columns i and j and close up the rest.
var ColumnDeletionsCommute = columnDeletionsCommuteThm{family.Add(registry.ProofEntry{
	Name: "ColumnDeletionsCommute",
	Key:  "prop_11fbe7100f3f690e",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀P:(num → num → real). ∀i j:num.",
		Hypotheses: []string{"i < j"},
		Conclusion: "«omit»(«omit»(P, k + 1, j), k, i) = «omit»(«omit»(P, k + 1, i), k, j - 1)",
	}, func(a *Argument, n, k *Expr[Nat], P *Arrow2[Nat, Nat, Real], i, j *Expr[Nat], below Fact) {
		a.Show(
			"entry by entry, columns below i, between i and j − 1, and from j − 1 on read the same column of P",
			Funext(),
			ByArith(below))
	}),
})}

// ExteriorDerivativePartial — at a point of U, the partial derivative along a
// coordinate of dω read at a fixed frame Q is the alternating sum, over the
// column i that dω deletes, of Q's entries in that column times the mixed second
// partials of ω read at Q without column i: on the open U, dω at Q is its
// coordinate sum, whose terms are smooth on U and differentiate term by term.
var ExteriorDerivativePartial = exteriorDerivativePartialThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativePartial",
	Key:  "prop_4943ba7919d539f1",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀Q:(num → num → real). " +
			"∀r:num. " +
			"∀x:(num → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)", "r < n", "x ∈ U"},
		Conclusion: "partial_derivative(λy:(num → real). vec_exterior_derivative⟨n⟩(U, k, ω, y, Q), " +
			"    r, " +
			"    x) = " +
			"Σ_{i<k + 1} (-&1) ^ i * " +
			"Σ_{s<n} Q(s, i) * " +
			"partial_derivative(partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s), r, x)",
		Abbrev: Abbrev{
			{Name: "coordinate sum", Text: "λP:(num → num → real). λy:(num → real). " +
				"    Σ_{i<k + 1} (-&1) ^ i * " +
				"    Σ_{s<n} P(s, i) * " +
				"    partial_derivative(λz:(num → real). ω(z, «omit»(P, k, i)), s, y)"},
		},
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		Q *Arrow2[Nat, Nat, Real],
		r *Expr[Nat],
		x *Arrow[Nat, Real],
		form, rBelow, xIn Fact,
	) {
		open := a.Have(
			"the domain of a form is open",
			"U ∈ euclidean_topology(n)",
			By(form, FormOnDef))
		onU := a.Have(
			"on U, dω read at Q is its coordinate sum",
			"∀y:(num → real). y ∈ U ⇒ vec_exterior_derivative⟨n⟩(U, k, ω, y, Q) = «coordinate sum»(Q, y)",
			Derive(func(b *Argument) {
				y := b.VecFixAs[Real, DimN]("y")
				inside := b.Assume()
				b.Show(
					"the definition's guard holds inside U",
					By(inside, ExteriorDerivativeDef.At(k, U, ω, y, Q)))
			}))
		secondPartials := a.Have(
			"each first partial of ω read at Q without column i is smooth on U, so differentiable at x",
			Statement{
				Binders:    "∀i s:num.",
				Hypotheses: []string{"s < n"},
				Conclusion: "partial_derivative_at( " +
					"    partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s), " +
					"    r, " +
					"    x, " +
					"    partial_derivative(partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s), r, x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				s := b.FixAs[Nat]("s")
				sBelow := b.Assume()
				frame := b.TermAs[Fun2[Nat, Nat, Real]]("«omit»(Q, k, i)")
				value := b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, «omit»(Q, k, i))")
				firstPartial := b.TermAs[Fun[Fun[Nat, Real], Real]](
					"partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s)")
				smooth := b.Have(
					"ω read at Q without column i is smooth, and so is its partial along s",
					"vec_smooth_on⟨n⟩(U, partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s))",
					By(
						form,
						sBelow,
						FormValueSmooth.At(n, k, U, ω, frame),
						vec_smooth.SmoothPartial.At(n, U, value, s)))
				b.Show(
					"a smooth function has its partial along r at every point of U",
					By(rBelow, xIn, smooth, vec_smooth.SmoothPartial.At(n, U, firstPartial, r)))
			}))
		rows := a.Have(
			"each inner sum over s is then differentiable at x, term by term",
			"∀i:num. "+
				"    partial_derivative_at(λy:(num → real). "+
				"            Σ_{s<n} Q(s, i) * partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s, y), "+
				"        r, "+
				"        x, "+
				"        Σ_{s<n} Q(s, i) * "+
				"        partial_derivative(partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s), r, x))",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(secondPartials, vec_smooth.PartialDerivativeSum, vec_smooth.PartialDerivativeScale)
			}))
		derivative := a.Have(
			"and so is the alternating sum over the deleted column",
			"partial_derivative_at(«coordinate sum»(Q), "+
				"    r, "+
				"    x, "+
				"    Σ_{i<k + 1} (-&1) ^ i * "+
				"    Σ_{s<n} Q(s, i) * "+
				"    partial_derivative(partial_derivative(λz:(num → real). ω(z, «omit»(Q, k, i)), s), r, x))",
			By(rows, vec_smooth.PartialDerivativeSum, vec_smooth.PartialDerivativeScale))
		a.Show(
			"on the open U, dω at Q is the coordinate sum, so the two partial derivatives at x agree",
			By(
				open,
				onU,
				rBelow,
				xIn,
				derivative,
				vec_smooth.PartialDerivativeOpenLocal.At(
					n,
					U,
					a.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). vec_exterior_derivative⟨n⟩(U, k, ω, y, Q)"),
					a.TermAs[Fun[Fun[Nat, Real], Real]]("«coordinate sum»(Q)"),
					r,
					x),
				vec_smooth.PartialDerivativeValue))
	}),
})}

// ExteriorDerivativeSquareZero — the exterior derivative of an exterior
// derivative is zero: at a point of U the terms of d(dω) that delete two
// columns pair off with opposite signs, their mixed second partials agreeing.
var ExteriorDerivativeSquareZero = exteriorDerivativeSquareZeroThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeSquareZero",
	Key:  "prop_fec99a8eef0aad62",
	Reading: "The outer derivative is taken on the same U, at the degree k + 1 " +
		"of dω. The equation is one of functions of the point and the frame, so it " +
		"holds off U too, where the outer derivative is zero by its normalization.",
	Build: family.Sections(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "vec_exterior_derivative⟨n⟩(U, k + 1, vec_exterior_derivative⟨n⟩(U, k, ω)) = «zero»",
		Abbrev: Abbrev{
			{Name: "mixed", Text: "λF:(num → num → real). λy:(num → real). λj:num. λr:num. λi:num. " +
				"    Σ_{s<n} «omit»(F, k + 1, j, s, i) * " +
				"    partial_derivative( " +
				"        partial_derivative(λz:(num → real). ω(z, «omit»(«omit»(F, k + 1, j), k, i)), s), r, y)"},
			{Name: "term", Text: "λF:(num → num → real). λy:(num → real). λj:num. λi:num. " +
				"    Σ_{r<n} F(r, j) * «mixed»(F, y, j, r, i)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		signs := ctx.Lemma("∀M n j:num. ∀u:(num → real). ∀B:(num → num → real). "+
			"    (-&1) ^ j * Σ_{r<n} u(r) * Σ_{i<M} (-&1) ^ i * B(r, i) = "+
			"    Σ_{i<M} (-&1) ^ (j + i) * Σ_{r<n} u(r) * B(r, i)",
			func(a *Argument, M, n, j *Expr[Nat], u *Arrow[Nat, Real], B *Arrow2[Nat, Nat, Real]) {
				collected := a.Have(
					"each summand carries the sign (−1)^(j + i)",
					"∀r i:num. (-&1) ^ j * (u(r) * ((-&1) ^ i * B(r, i))) = (-&1) ^ (j + i) * (u(r) * B(r, i))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("r")
						b.FixAs[Nat]("i")
						b.Show(
							"powers of −1 multiply by adding their exponents",
							Simp(Fwd(real_pow.PowAdd)),
							ByArith())
					}))
				a.Show(
					"move the factors into the sums, collect the signs and exchange the two finite sums",
					Simp(Fwd(real_sum.ScalarLeft), Fwd(collected)),
					By(real_sum.Swap, num_segment.FiniteBelowStrict))
			})
		swapped := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀u v:(num → real). ∀D:(num → num → real).",
			Hypotheses: []string{"∀r s:num. r < n ∧ s < n ⇒ D(s, r) = D(r, s)"},
			Conclusion: "Σ_{r<n} u(r) * Σ_{s<n} v(s) * D(s, r) = Σ_{r<n} v(r) * Σ_{s<n} u(s) * D(s, r)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			u, v *Arrow[Nat, Real],
			D *Arrow2[Nat, Nat, Real],
			symmetric Fact,
		) {
			terms := a.Have(
				"termwise, the symmetry of D lets u and v trade indices",
				"∀r s:num. r < n ∧ s < n ⇒ u(r) * (v(s) * D(s, r)) = v(s) * (u(r) * D(r, s))",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					s := b.FixAs[Nat]("s")
					both := b.Assume()
					b.Show(
						"D(s, r) is D(r, s), and the product regroups",
						GroupPremises(both, symmetric.At(r, s)).Rw(),
						ByArith())
				}))
			rows := a.Have(
				"so each row sum agrees",
				"∀r:num. r < n ⇒ Σ_{s<n} u(r) * (v(s) * D(s, r)) = Σ_{s<n} v(s) * (u(r) * D(r, s))",
				Derive(func(b *Argument) {
					r := b.FixAs[Nat]("r")
					rBelow := b.Assume()
					b.Show(
						"the summands agree below n",
						By(rBelow, terms.At(r), real_sum.Congruence))
				}))
			a.Show(
				"move the factors into the sums, then exchange r and s",
				Simp(Fwd(real_sum.ScalarLeft)),
				CalcEq(
					Leg(
						a.Term("Σ_{r<n} Σ_{s<n} v(s) * (u(r) * D(r, s))"),
						"row by row",
						By(rows, real_sum.Congruence)),
					FinalLeg(
						"exchanging the two finite sums renames r and s",
						By(real_sum.Swap, num_segment.FiniteBelowStrict))))
		})
		pairing := ctx.Lemma(Statement{
			Binders: "∀n k:num. " +
				"∀U:set(num → real). " +
				"∀ω:((num → real) → (num → num → real) → real). " +
				"∀P:(num → num → real). " +
				"∀x:(num → real). " +
				"∀i j:num.",
			Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)", "x ∈ U", "i < j", "j ≤ k + 1"},
			Conclusion: "«term»(P, x, j, i) = «term»(P, x, i, j - 1)",
			Abbrev: Abbrev{
				{Name: "second", Text: "λs:num. λr:num. " +
					"    partial_derivative( " +
					"        partial_derivative(λz:(num → real). ω(z, «omit»(«omit»(P, k + 1, i), k, j - 1)), s), " +
					"        r, " +
					"        x)"},
			},
		}, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			P *Arrow2[Nat, Nat, Real],
			x *Arrow[Nat, Real],
			i, j *Expr[Nat],
			form, xIn, ij, jBound Fact,
		) {
			same := a.Have(
				"deleting column j and then i leaves the frame that deleting i and then j − 1 leaves",
				"«omit»(«omit»(P, k + 1, j), k, i) = «omit»(«omit»(P, k + 1, i), k, j - 1)",
				By(ij, At(ColumnDeletionsCommute, n, k, P, i, j)))
			a.Do(same.Rw())
			frame := a.TermAs[Fun2[Nat, Nat, Real]]("«omit»(«omit»(P, k + 1, i), k, j - 1)")
			symmetric := a.Have(
				"ω read at that frame is smooth on the open U, so its mixed second partials at x agree",
				"∀r s:num. r < n ∧ s < n ⇒ «second»(s, r) = «second»(r, s)",
				By(
					form,
					xIn,
					FormValueSmooth.At(n, k, U, ω, frame),
					vec_smooth.SmoothOnDef,
					FormOnDef,
					vec_smooth.PartialDerivativeSymmetric))
			leftTerms := a.Have(
				"in the n rows a form reads, column i of P without column j is column i of P",
				"∀r s:num. s < n ⇒ «omit»(P, k + 1, j, s, i) * «second»(s, r) = P(s, i) * «second»(s, r)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					b.FixAs[Nat]("s")
					sBelow := b.Assume()
					b.Show(
						"i lies before j and below k + 1",
						ByArith(ij, jBound, sBelow))
				}))
			rightTerms := a.Have(
				"and column j − 1 of P without column i is column j of P",
				"∀r s:num. s < n ⇒ «omit»(P, k + 1, i, s, j - 1) * «second»(s, r) = P(s, j) * «second»(s, r)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("r")
					b.FixAs[Nat]("s")
					sBelow := b.Assume()
					b.Show(
						"j − 1 lies at or after i and below k + 1",
						ByArith(ij, jBound, sBelow))
				}))
			left := a.Have(
				"so the inner sums of the first term read P's column i",
				"∀r:num. Σ_{s<n} «omit»(P, k + 1, j, s, i) * «second»(s, r) = Σ_{s<n} P(s, i) * «second»(s, r)",
				a.ForEach(func(r *Expr[Nat]) Action { return By(leftTerms.At(r), real_sum.Congruence) }))
			right := a.Have(
				"and those of the second read P's column j",
				"∀r:num. Σ_{s<n} «omit»(P, k + 1, i, s, j - 1) * «second»(s, r) = Σ_{s<n} P(s, j) * «second»(s, r)",
				a.ForEach(func(r *Expr[Nat]) Action { return By(rightTerms.At(r), real_sum.Congruence) }))
			a.Show(
				"the two terms are one double sum with the rows r and s exchanged",
				Simp(Fwd(left), Fwd(right)),
				By(symmetric, swapped))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			form Fact,
		) {
			a.Do(Funext())
			x := a.VecFixAs[Real, DimN]("x")
			P := a.FixAs[Fun2[Nat, Nat, Real]]("P")
			degree := a.TermAs[Nat]("k + 1")
			outer := ExteriorDerivativeDef.At(
				degree,
				U,
				a.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("vec_exterior_derivative⟨n⟩(U, k, ω)"),
				x,
				P)
			inU := a.Assuming(
				a.Term("x ∈ U"),
				"off U the outer derivative is zero by its definition",
				Given(func(b *Argument, outside Fact) {
					b.Show(
						"the definition's guard fails at x",
						By(outside, outer))
				}))
			firstPartials := a.Have(
				"each first partial of dω read at P without column j expands into mixed second partials of ω",
				Statement{
					Binders:    "∀j r:num.",
					Hypotheses: []string{"r < n"},
					Conclusion: "P(r, j) * " +
						"partial_derivative( " +
						"    λy:(num → real). vec_exterior_derivative⟨n⟩(U, k, ω, y, «omit»(P, k + 1, j)), r, x) = " +
						"P(r, j) * Σ_{i<k + 1} (-&1) ^ i * «mixed»(P, x, j, r, i)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					r := b.FixAs[Nat]("r")
					rBelow := b.Assume()
					b.Show(
						"the partial derivative of dω at the frame without column j",
						By(
							form,
							rBelow,
							inU,
							At(
								ExteriorDerivativePartial,
								n,
								k,
								U,
								ω,
								b.TermAs[Fun2[Nat, Nat, Real]]("«omit»(P, k + 1, j)"),
								r,
								x)))
				}))
			rows := a.Have(
				"summed over the rows of column j",
				"∀j:num. "+
					"    Σ_{r<n} P(r, j) * "+
					"    partial_derivative( "+
					"        λy:(num → real). vec_exterior_derivative⟨n⟩(U, k, ω, y, «omit»(P, k + 1, j)), r, x) = "+
					"    Σ_{r<n} P(r, j) * Σ_{i<k + 1} (-&1) ^ i * «mixed»(P, x, j, r, i)",
				a.ForEach(func(j *Expr[Nat]) Action { return By(firstPartials.At(j), real_sum.Congruence) }))
			columns := a.Have(
				"with its sign, column j contributes the terms deleting j and then each i, signed (−1)^(j + i)",
				"∀j:num. "+
					"    (-&1) ^ j * "+
					"    Σ_{r<n} P(r, j) * "+
					"    partial_derivative( "+
					"        λy:(num → real). vec_exterior_derivative⟨n⟩(U, k, ω, y, «omit»(P, k + 1, j)), r, x) = "+
					"    Σ_{i<k + 1} (-&1) ^ (j + i) * «term»(P, x, j, i)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"rearrange the signs and the sums",
						By(
							rows.At(j),
							At(
								signs,
								degree,
								n,
								j,
								b.TermAs[Fun[Nat, Real]]("λr:num. P(r, j)"),
								b.TermAs[Fun2[Nat, Nat, Real]]("λr:num. λi:num. «mixed»(P, x, j, r, i)"))))
				}))
			expanded := a.Have(
				"so d(dω) at x and P is the alternating double sum of those terms",
				"vec_exterior_derivative⟨n⟩(U, k + 1, vec_exterior_derivative⟨n⟩(U, k, ω), x, P) = "+
					"Σ_{j<k + 1 + 1} Σ_{i<k + 1} (-&1) ^ (j + i) * «term»(P, x, j, i)",
				By(inU, columns, outer))
			pairs := a.Have(
				"deleting j and then i < j gives the term that deleting i and then j − 1 gives",
				"∀i j:num. i < j ∧ j ≤ k + 1 ⇒ «term»(P, x, j, i) = «term»(P, x, i, j - 1)",
				By(form, inU, pairing))
			a.Show(
				"the terms cancel in pairs",
				By(
					expanded,
					pairs,
					AlternatingDoubleSum.At(
						degree, a.TermAs[Fun2[Nat, Nat, Real]]("λj:num. λi:num. «term»(P, x, j, i)"))))
		})
	}),
})}

var ExteriorDerivativeLeibniz = exteriorDerivativeLeibnizThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeLeibniz",
	Key:  "prop_d083a47b890b848a",
	Deps: []registry.EntryLike{
		WedgeForm,
		ExteriorDerivativeForm,
		WedgeDef,
		ExteriorDerivativeDef,
		vec_smooth.PartialDerivativeMul,
	},
	Build: family.Card(Statement{
		Binders:    "∀n p q:num. ∀U:set(num → real). ∀α β:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, p, α)", "vec_form_on⟨n⟩(U, q, β)"},
		Conclusion: "vec_exterior_derivative⟨n⟩(U, p + q, vec_form_wedge⟨n⟩(U, p, q, α, β)) = " +
			"(λx:(num → real). λP:(num → num → real). " +
			"    vec_form_wedge⟨n⟩(U, p + 1, q, vec_exterior_derivative⟨n⟩(U, p, α), β, x, P) + " +
			"    (-&1)^p * vec_form_wedge⟨n⟩(U, p, q + 1, α, vec_exterior_derivative⟨n⟩(U, q, β), x, P))",
	},
		"Differentiate each shuffle summand with PartialDerivativeMul. Terms "+
			"differentiating α form dα∧β; moving the differentiating slot past the p slots of "+
			"α gives (-1)^p for the terms forming α∧dβ. All three expressions vanish off U."),
})}

// ExteriorDerivativeRestrict — on an open V ⊆ U, the exterior derivative over
// V of ω normalized to V is the exterior derivative of ω over U, normalized to
// V. Off V both sides are zero. At x in V, x lies in U, and both sides are the
// alternating sum of the coordinate sums of partial derivatives at x of the
// coefficient functions y ↦ ω(y, Q); normalizing ω to V leaves each of them
// unchanged on the open V, so PartialDerivativeOpenLocal gives the same
// partial derivatives at x, and the sums agree term by term.
var ExteriorDerivativeRestrict = exteriorDerivativeRestrictThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeRestrict",
	Key:  "prop_d672811f5d810bab",
	Reading: "No smoothness of ω is asked: at a point of the open V each partial derivative reads " +
		"the coefficient function only near that point, where normalizing to V changes nothing. U " +
		"need not be open; V ⊆ U is what makes the right side's U-normalization invisible on V.",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀U V:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"V ∈ euclidean_topology(n)", "V ⊆ U"},
		Conclusion: "vec_exterior_derivative⟨n⟩(V, k, normalize_on(V, λP:(num → num → real). &0, ω)) = " +
			"normalize_on(V, λP:(num → num → real). &0, vec_exterior_derivative⟨n⟩(U, k, ω))",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		openV, smaller Fact,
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
							"by the normalization to V and by the guard of the derivative over V",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(ExteriorDerivativeDef), Fwd(outside)),
							Refl())
					})
				b.When(
					"at a point of V the coefficient functions have the same partial derivatives",
					func(c *Argument, inV Fact) {
						inU := c.Have(
							"x lies in U",
							"x ∈ U",
							BySets(inV, smaller))
						partials := c.Have(
							"normalizing ω to the open V changes no partial derivative at x",
							Statement{
								Binders:    "∀Q:(num → num → real). ∀r:num.",
								Hypotheses: []string{"r < n"},
								Conclusion: "partial_derivative( " +
									"    λy:(num → real). normalize_on(V, λP:(num → num → real). &0, ω, y, Q), r, x) = " +
									"partial_derivative(λy:(num → real). ω(y, Q), r, x)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Fun2[Nat, Nat, Real]]("Q")
								r := d.FixAs[Nat]("r")
								below := d.Assume()
								d.Show(
									"the two coefficient functions agree on the open V",
									By(
										below,
										openV,
										inV,
										functions.NormalizeOnIn,
										vec_smooth.PartialDerivativeOpenLocal.At(
											n,
											V,
											d.TermAs[Fun[Fun[Nat, Real], Real]](
												"λy:(num → real). normalize_on(V, λP:(num → num → real). &0, ω, y, Q)"),
											d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ω(y, Q)"),
											r,
											x)))
							}))
						sums := c.Have(
							"so do the coordinate sums of the partial derivatives",
							"∀Q:(num → num → real). ∀u:(num → real). "+
								"    Σ_{r<n} u(r) * "+
								"    partial_derivative(λy:(num → real). normalize_on(V, λP:(num → num → real). &0, ω, y, Q), "+
								"        r, "+
								"        x) = "+
								"    Σ_{r<n} u(r) * partial_derivative(λy:(num → real). ω(y, Q), r, x)",
							Derive(func(d *Argument) {
								d.FixAs[Fun2[Nat, Nat, Real]]("Q")
								d.FixAs[Fun[Nat, Real]]("u")
								d.Show(
									"term by term",
									By(partials, real_sum.Congruence))
							}))
						c.Show(
							"so both sides are one alternating sum",
							Simp(Fwd(functions.NormalizeOnIn), Fwd(ExteriorDerivativeDef), Fwd(inV), Fwd(inU), Fwd(sums)),
							Refl())
					})
			}))
	}),
})}

// ExteriorDerivativeIdentityFrame — for k < n, at a point of U the exterior
// derivative of a k-form, read on the identity frame, is the alternating sum
// over the columns j ≤ k of the partial derivative along e_j of the form on the
// identity frame with column j deleted: of the derivatives along each column
// of the identity, that along column j is ∂_j.
var ExteriorDerivativeIdentityFrame = exteriorDerivativeIdentityFrameThm{family.Add(registry.ProofEntry{
	Name: "ExteriorDerivativeIdentityFrame",
	Key:  "prop_c48db926533f630a",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{"k < n", "x ∈ U"},
		Conclusion: "vec_exterior_derivative⟨n⟩(U, k, ω, x, λi:num. λj:num. COND(i = j, &1, &0)) = " +
			"Σ_{j<k + 1} (-&1) ^ j * " +
			"partial_derivative(λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), " +
			"    j, " +
			"    x)",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Expr[Fun[Nat, Real]],
		below, inU Fact,
	) {
		along := a.Have(
			"of the derivatives along the columns r of the identity, column j keeps ∂_j alone",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < k + 1",
				},
				Conclusion: "(-&1) ^ j * " +
					"(Σ_{r<n} COND(r = j, &1, &0) * " +
					"    partial_derivative( " +
					"        λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), r, x)) = " +
					"(-&1) ^ j * " +
					"partial_derivative(λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), " +
					"    j, " +
					"    x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				column := b.Assume()
				weights := b.Have(
					"the identity weighs ∂_r by 1 at r = j and by 0 elsewhere",
					"∀r:num. "+
						"    COND(r = j, &1, &0) * "+
						"    partial_derivative( "+
						"        λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), r, x) = "+
						"    COND(r = j, "+
						"        partial_derivative( "+
						"            λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), j, x), "+
						"        &0)",
					b.ForEach(func(_ *Expr[Nat]) Action {
						return Chain(CondRewrite(), ByArith())
					}))
				b.Show(
					"j < n lies among the columns",
					Simp(Fwd(weights), Fwd(real_sum.Delta)),
					ByArith(below, column))
			}))
		derivatives := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ j * " +
			"(Σ_{r<n} COND(r = j, &1, &0) * " +
			"    partial_derivative( " +
			"        λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), r, x))")
		partials := a.BigOpAs[Nat, Real]("Σ_{j<k + 1} (-&1) ^ j * " +
			"partial_derivative(λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), " +
			"    j, " +
			"    x)")
		sums := a.Have(
			"so the alternating sums over the columns j ≤ k agree term by term",
			"Σ_{j<k + 1} (-&1) ^ j * "+
				"(Σ_{r<n} COND(r = j, &1, &0) * "+
				"    partial_derivative( "+
				"        λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), r, x)) = "+
				"Σ_{j<k + 1} (-&1) ^ j * "+
				"partial_derivative(λy:(num → real). ω(y, «omit»(λi:num. λj:num. COND(i = j, &1, &0), k, j)), "+
				"    j, "+
				"    x)",
			By(along, real_sum.Congruence.At(derivatives.Range(), derivatives.Summand(), partials.Summand())))
		a.Show(
			"at x ∈ U the exterior derivative is that sum",
			Simp(Fwd(ExteriorDerivativeDef)),
			By(inU, sums))
	}),
})}
