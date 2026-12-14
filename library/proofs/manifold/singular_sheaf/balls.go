// balls.go — singular cochains over a chart-convex open set are those of a
// point. A cochain of a simplicial set constant on its simplices of positive
// degree is a coboundary once it is a cocycle; on a manifold smoothly
// homotopic to a constant map every smooth cocycle has the class of its
// pullback to the point, such a constant cochain; and an open set with convex
// image in a chart is such a manifold, the chart carrying the straight-line
// contraction of its image back to it (SmoothBall). For continuous simplices
// the chart makes the set a retract of its convex image, and the cone there
// gives the same (ContinuousBall).

package singular_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_singular"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_local_cochain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConstantCocycleCoboundary — a cochain of a simplicial set K taking one value
// a on every simplex of degree m + 1 is a coboundary once it is a cocycle. Its
// coboundary at an (m + 2)-simplex is a times the alternating sum S(m + 2) of
// the signs of its m + 3 faces, and the coboundary of the cochain taking the
// value a in degree m is a·S(m + 1) on each (m + 1)-simplex. The two sums add
// up to 1, so where the cocycle condition kills a·S(m + 2), read at a
// degeneracy of each (m + 1)-simplex, the cochain is a·S(m + 1) there, the
// coboundary of the lower one.
var ConstantCocycleCoboundary = constantCocycleCoboundaryThm{family.Add(registry.ProofEntry{
	Name: "ConstantCocycleCoboundary",
	Key:  "prop_5eb8a96ed9bff67",
	Build: family.Sections(Statement{
		Binders:    "∀K:simplicial_set((num → real) → A). ∀m:num. ∀a:real.",
		Hypotheses: []string{"«constant» ∈ cocycles(singular_cochain_complex_of(K), m + 1)"},
		Conclusion: "«constant» ∈ coboundaries(singular_cochain_complex_of(K), m + 1)",
		Abbrev: Abbrev{
			{Name: "constant", Text: "λσ:((num → real) → A). COND(σ ∈ K.simplices(m + 1), a, &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		alternating := ctx.Lemma(
			"∀n:num. Σ_{i∈{i:num | i ≤ n}} (-&1) ^ i + Σ_{i∈{i:num | i ≤ n + 1}} (-&1) ^ i = &1",
			func(a *Argument, n *Expr[Nat]) {
				a.Induct(n)
				a.Base(
					"the sums up to 0 and up to 1 are 1 and 1 − 1",
					Simp(
						Fwd(num_segment.Below),
						Rev(nat_arith.Add1),
						Fwd(real_sum.IntervalClauses),
						Fwd(real_pow.PowExpSucClause),
						Fwd(real_pow.PowExpZeroClause)),
					ByArith())
				a.Step(
					"each sum peels off its last sign, and consecutive signs cancel",
					func(b *Argument, ih Fact) {
						peeled := b.Simplified(
							ih,
							Fwd(num_segment.Below),
							Rev(nat_arith.Add1),
							Fwd(real_sum.IntervalClauses),
							Fwd(real_pow.PowExpSucClause))
						b.Show(
							"the sums up to n + 1 and n + 2 add up as those up to n and n + 1 do",
							Simp(
								Fwd(num_segment.Below),
								Rev(nat_arith.Add1),
								Fwd(real_sum.IntervalClauses),
								Fwd(real_pow.PowExpSucClause)),
							ByArith(peeled))
					})
			})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K Fact,
			m *Expr[Nat],
			a *Expr[Real],
			cocycle Fact,
		) {
			faceSum := arg.Have(
				"the faces of a (k + 1)-simplex are k-simplices, so on them the cochain "+
					"taking the value b in degree k sums to b times the alternating signs",
				Statement{
					Binders: "∀k:num. ∀b:real. ∀σ:((num → real) → A).",
					Hypotheses: []string{
						"σ ∈ K.simplices(k + 1)",
					},
					Conclusion: "Σ_{i∈{i:num | i ≤ k + 1}} (-&1) ^ i * " +
						"COND(K.d(k + 1, i, σ) ∈ K.simplices(k), b, &0) = " +
						"(Σ_{i∈{i:num | i ≤ k + 1}} (-&1) ^ i) * b",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					value := b.FixAs[Real]("b")
					b.FixAs[singularSimplex]("σ")
					σIn := b.Assume()
					faces := b.Have(
						"each face lies in degree k, where the cochain is b",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i ≤ k + 1}"},
							Conclusion: "(-&1) ^ i * COND(K.d(k + 1, i, σ) ∈ K.simplices(k), b, &0) = (-&1) ^ i * b",
						},
						By(simplicial_set.FaceIn.Read(K), σIn))
					indices := b.TermAs[Set[Nat]]("{i:num | i ≤ k + 1}")
					signs := b.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ i")
					b.Show(
						"term by term, then b comes out of the sum",
						By(
							faces,
							real_sum.Congruence.At(
								indices,
								b.TermAs[Fun[Nat, Real]](
									"λi:num. (-&1) ^ i * COND(K.d(k + 1, i, σ) ∈ K.simplices(k), b, &0)"),
								b.TermAs[Fun[Nat, Real]]("λi:num. (-&1) ^ i * b")),
							real_sum.ScalarRight.At(value, signs, indices)))
				}))
			vanishing := arg.Have(
				"the cocycle condition at an (m + 2)-simplex kills a times the alternating sum of its signs",
				Statement{
					Binders: "∀τ:((num → real) → A).",
					Hypotheses: []string{
						"τ ∈ K.simplices(m + 1 + 1)",
					},
					Conclusion: "(Σ_{i∈{i:num | i ≤ m + 1 + 1}} (-&1) ^ i) * a = &0",
				},
				Derive(func(b *Argument) {
					τ := b.FixAs[singularSimplex]("τ")
					τIn := b.Assume()
					closed := b.Conjuncts(
						b.Simplified(cocycle, Fwd(cochain_complex.CocyclesDef)),
						"the cochain lies in degree m + 1",
						"its coboundary is zero")
					b.Show(
						"its coboundary at τ is the sum over the faces of τ",
						By(K, closed[1], τIn, faceSum.At(b.TermAs[Nat]("m + 1"), a, τ)))
				}))
			lowerValue := arg.Have(
				"so on each (m + 1)-simplex a times the alternating sum up to m + 1 is a",
				"∀σ:((num → real) → A). σ ∈ K.simplices(m + 1) ⇒ (Σ_{i∈{i:num | i ≤ m + 1}} (-&1) ^ i) * a = a",
				Derive(func(b *Argument) {
					σ := b.FixAs[singularSimplex]("σ")
					σIn := b.Assume()
					next := b.TermAs[Nat]("m + 1")
					b.Show(
						"read the cocycle condition at the first degeneracy of σ, beside the sums adding up to 1",
						ByArith(
							σIn,
							vanishing.At(b.TermAs[singularSimplex]("K.s(m + 1, 0, σ)")),
							simplicial_set.DegeneracyIn.Read(K).At(next, b.TermAs[Nat]("0"), σ),
							Scaled(a, At(alternating, next))))
				}))
			complexK := arg.Have(
				"the cochains of K form a cochain complex",
				"cochain_complex(real_ring, singular_cochain_complex_of(K))",
				By(K, singular_cohomology.CochainComplex))
			lowerCochain := arg.Have(
				"the cochain taking the value a in degree m is a cochain of degree m",
				"(λτ:((num → real) → A). COND(τ ∈ K.simplices(m), a, &0)) ∈ "+
					"singular_cochain_complex_of(K).terms(m)",
				BySets())
			lowerCoboundary := arg.Have(
				"its coboundary is a times the alternating sum on each (m + 1)-simplex, which is a",
				"singular_cochain_complex_of(K).d(m, λτ:((num → real) → A). COND(τ ∈ K.simplices(m), a, &0)) = "+
					"«constant»",
				Derive(func(b *Argument) {
					b.Do(Funext())
					σ := b.FixAs[singularSimplex]("σ")
					b.Do(Simp(Fwd(singular_cohomology.ComplexOfDef)))
					b.Cases(b.TermAs[Bool]("σ ∈ K.simplices(m + 1)"))
					b.When(
						"on a simplex of degree m + 1 both sides are a",
						func(c *Argument, σIn Fact) {
							c.Show(
								"by the face sum and the value of the alternating sum",
								By(K, σIn, lowerValue.At(σ), faceSum.At(m, a, σ)))
						})
					b.Otherwise(
						"off the simplices of degree m + 1 both sides are 0",
						func(c *Argument, σOut Fact) {
							c.Show(
								"both conditionals take their second branch",
								By(σOut))
						})
				}))
			lower := arg.TermAs[singularCochain]("λτ:((num → real) → A). COND(τ ∈ K.simplices(m), a, &0)")
			lowerBoundary := arg.Have(
				"the coboundary of a cochain of degree m is a coboundary",
				"singular_cochain_complex_of(K).d(m, λτ:((num → real) → A). COND(τ ∈ K.simplices(m), a, &0)) ∈ "+
					"coboundaries(singular_cochain_complex_of(K), m + 1)",
				By(
					lowerCochain,
					cochain_complex.CoboundariesSucc.Read(complexK).At(m),
					set_image.FunInImage.At(
						arg.TermAs[Fun[singularCochain, singularCochain]]("singular_cochain_complex_of(K).d(m)"),
						arg.TermAs[Set[singularCochain]]("singular_cochain_complex_of(K).terms(m)"),
						lower)))
			arg.Show(
				"so the cochain is a coboundary",
				By(lowerBoundary, lowerCoboundary))
		})
	}),
})}

// SmoothContractibleCochains — on a smooth manifold N carrying a smooth
// homotopy H from the constant map at a point p to the identity, the smooth
// singular cochains are those of a point: a 0-cocycle takes one value on all
// points, and in positive degree every cocycle is a coboundary. Homotopy
// invariance makes pulling back along the constant map and along the identity
// agree on cohomology, so a cocycle u has the class of its pullback to p. That
// pullback takes the value of u at the constant simplex at p on every simplex:
// in degree 0 the classes are single cochains, so u is constant, and in
// positive degree it is a constant cocycle, a coboundary
// (ConstantCocycleCoboundary), so the class of u is zero.
var SmoothContractibleCochains = smoothContractibleCochainsThm{family.Add(registry.ProofEntry{
	Name: "SmoothContractibleCochains",
	Key:  "prop_176ace542207d65a",
	Build: family.Theorem(Statement{
		Binders: "∀N:smooth_manifold_on(A). ∀p:A. ∀H:(prod(A, num → real) → A).",
		Hypotheses: []string{
			"p ∈ ⋃N.topology",
			"smooth_manifold_map(product_manifold(N, euclidean_manifold(1)), N, H)",
			"∀x:A. x ∈ ⋃N.topology ⇒ H((x, λj:num. &0)) = p ∧ H((x, λj:num. COND(j = 0, &1, &0))) = x",
		},
		Conclusion: "«pointCochains»(smooth_singular_set(N))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "singular_cochain_complex_of(smooth_singular_set(N))"},
			{Name: "toPoint", Text: "singular_cochain_pullback_of(smooth_singular_set(N), λx:A. p)"},
			{Name: "class", Text: "λk:num. λu:(((num → real) → A) → real). " +
				"    left_coset(«cochains».add, u, coboundaries(«cochains», k))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		p *Expr[A],
		H *Arrow[Prod[A, Fun[Nat, Real]], A],
		point, smoothH, ends Fact,
	) {
		N := a.TermAs[smooth_manifold.ManifoldOps[A]]("N")
		K := a.TermAs[SimplicialOps[singularSimplex]]("smooth_singular_set(N)")
		Q := a.TermAs[chain_complex.ComplexOps[Real, singularCochain]]("«cochains»")
		constant := a.TermAs[Fun[A, A]]("λx:A. p")
		identity := a.TermAs[Fun[A, A]]("identity_map")
		toPoint := a.TermAs[Fun2[Nat, singularCochain, singularCochain]]("«toPoint»")
		fromIdentity := a.TermAs[Fun2[Nat, singularCochain, singularCochain]](
			"singular_cochain_pullback_of(smooth_singular_set(N), identity_map)")
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		simplicialK := a.Have(
			"the smooth simplices of N form a simplicial set",
			"simplicial_set(smooth_singular_set(N))",
			By(smooth_singular.SmoothSingularSimplicial.At(N)))
		complexQ := a.Have(
			"so their cochains form a cochain complex",
			"cochain_complex(real_ring, «cochains»)",
			By(simplicialK, singular_cohomology.CochainComplex.At(K)))
		toPointMap := a.Have(
			"the constant map at p is smooth, so pulling back along it is a cochain map",
			"cochain_map(«cochains», «cochains», «toPoint»)",
			By(
				manifold,
				point,
				smooth_manifold.SmoothMapConstant.At(N, N, p),
				smooth_singular.SmoothSingularMap.At(N, N, constant),
				singular_cohomology.PullbackCochain.At(K, K, constant)))
		identityMap := a.Have(
			"and so is pulling back along the identity",
			"cochain_map(«cochains», "+
				"    «cochains», "+
				"    singular_cochain_pullback_of(smooth_singular_set(N), identity_map))",
			By(
				manifold,
				smooth_manifold.SmoothMapIdentity,
				smooth_singular.SmoothSingularMap.At(N, N, identity),
				singular_cohomology.PullbackCochain.At(K, K, identity)))
		homotopic := a.Have(
			"H joins the constant map at p to the identity, so their pullbacks agree on cohomology",
			Statement{
				Binders: "∀k:num. ∀s:set(((num → real) → A) → real).",
				Hypotheses: []string{
					"s ∈ cohomology(«cochains», k)",
				},
				Conclusion: "smooth_singular_cohomology_pullback(N, λx:A. p, k, s) = " +
					"smooth_singular_cohomology_pullback(N, identity_map, k, s)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				s := b.FixAs[Set[singularCochain]]("s")
				class := b.Assume()
				times := b.Have(
					"every time is a 1-vector",
					"∀t:real. (λj:num. COND(j = 0, t, &0)) ∈ {x:num → real | vec⟨1⟩(x)}",
					Derive(func(c *Argument) {
						c.FixAs[Real]("t")
						c.Show(
							"only its coordinate 0 can be nonzero",
							Simp(Fwd(vec_space.VecDef)),
							ByArith())
					}))
				onLine := b.Have(
					"the time line is the Euclidean open manifold on the 1-vectors",
					"smooth_manifold_map( "+
						"    product_manifold(N, euclidean_open_manifold(1, {x:num → real | vec⟨1⟩(x)})), N, H)",
					By(smoothH, smooth_manifold.EuclideanManifoldWhole.At(one)))
				endsRead := b.Have(
					"at time 0 H is the constant map at p, at time 1 the identity",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ ⋃N.topology",
						},
						Conclusion: "H((x, λj:num. COND(j = 0, &0, &0))) = (λx:A. p)(x) ∧ " +
							"H((x, λj:num. COND(j = 0, &1, &0))) = identity_map(x)",
					},
					By(ends, functions.IdentityApply))
				carrier := b.Have(
					"s is a class of the smooth singular cohomology of N",
					"s ∈ smooth_singular_cohomology_module(N, k).carrier",
					Simp(Fwd(smooth_singular.CohomologyModuleDef), Fwd(cochain_complex.CohomologyClassCarrier)),
					By(class))
				b.Show(
					"smooth homotopy invariance",
					By(
						manifold,
						euclidean_topology.EuclideanSpaceOpen.At(one),
						times,
						onLine,
						endsRead,
						carrier,
						smooth_singular.HomotopyInvariance.At(
							N, N, constant, identity,
							b.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨1⟩(x)}"),
							H, k, s)))
			}))
		fixed := a.Have(
			"pulling back along the identity fixes every cochain",
			Statement{
				Binders: "∀k:num. ∀u:(((num → real) → A) → real).",
				Hypotheses: []string{
					"u ∈ «cochains».terms(k)",
				},
				Conclusion: "singular_cochain_pullback_of(smooth_singular_set(N), identity_map, k, u) = u",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.FixAs[singularCochain]("u")
				cochain := b.Assume()
				b.Do(Funext())
				σ := b.FixAs[singularSimplex]("σ")
				b.Cases(b.TermAs[Bool]("σ ∈ smooth_singular_set(N).simplices(k)"))
				b.When(
					"a smooth simplex is a singular one, which the identity fixes",
					func(c *Argument, smooth Fact) {
						c.Show(
							"the pullback reads u at σ itself",
							By(
								smooth,
								singular_cohomology.PullbackOfDef,
								set_basic.SubsetDef,
								smooth_singular.SmoothSimplexSingular.At(N, k),
								singular_set.SingularMapIdentity.At(c.TermAs[Set[Set[A]]]("N.topology"), k, σ)))
					})
				b.Otherwise(
					"off the smooth simplices both are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"the pullback is zero there, and so is u",
							By(outside, cochain, singular_cohomology.PullbackOfDef))
					})
			}))
		atPoint := a.Have(
			"the constant map at p carries every simplex to the constant simplex at p",
			"∀k:num. ∀σ:((num → real) → A). "+
				"    singular_map(λx:A. p, k, σ) = normalize_on(euclidean_simplex(k), junk, λt:(num → real). p)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.FixAs[singularSimplex]("σ")
				b.Show(
					"p after σ is the constant at p",
					Simp(Fwd(singular_set.SingularMapDef), Fwd(functions.ComposeApply)),
					Refl())
			}))
		sameClass := a.Have(
			"a cocycle and its pullback to p are cocycles of one class",
			Statement{
				Binders: "∀k:num. ∀u:(((num → real) → A) → real).",
				Hypotheses: []string{
					"u ∈ cocycles(«cochains», k)",
				},
				Conclusion: "«toPoint»(k, u) ∈ cocycles(«cochains», k) ∧ " +
					"«class»(k, «toPoint»(k, u)) = «class»(k, u)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				u := b.FixAs[singularCochain]("u")
				cocycle := b.Assume()
				own := b.Conjuncts(
					GroupPremises(cocycle, cochain_complex.CocycleOwnClass.Read(complexQ).At(k, u)),
					"the class of u is a cohomology class",
					"u lies in it")
				pulled := b.Have(
					"pulling the class of u back to p gives the class of the pullback of u",
					"cohomology_map(«cochains», «toPoint», k, «class»(k, u)) = «class»(k, «toPoint»(k, u))",
					By(
						complexQ,
						toPointMap,
						cocycle,
						cochain_complex.CohomologyMapCoset.Read(complexQ).At(Q, toPoint, k, u)))
				cochain := b.Have(
					"u is a cochain of degree k",
					"u ∈ «cochains».terms(k)",
					Derive(func(c *Argument) {
						c.Show(
							"a cocycle is a cochain with zero coboundary",
							BySets(c.Simplified(cocycle, Fwd(cochain_complex.CocyclesDef))))
					}))
				kept := b.Have(
					"pulling it back along the identity gives the class of u again",
					"cohomology_map(«cochains», "+
						"    singular_cochain_pullback_of(smooth_singular_set(N), identity_map), "+
						"    k, "+
						"    «class»(k, u)) = "+
						"«class»(k, u)",
					By(
						complexQ,
						identityMap,
						cocycle,
						cochain_complex.CohomologyMapCoset.Read(complexQ).At(Q, fromIdentity, k, u),
						cochain,
						fixed.At(k, u)))
				agree := b.Simplified(
					GroupPremises(own[0], homotopic.At(k, b.TermAs[Set[singularCochain]]("«class»(k, u)"))),
					Fwd(smooth_singular.CohomologyPullbackDef))
				pulledCocycle := b.Have(
					"the pullback of a cocycle is a cocycle",
					"«toPoint»(k, u) ∈ cocycles(«cochains», k)",
					By(
						complexQ,
						toPointMap,
						cocycle,
						cochain_complex.CochainMapCocycles.Read(complexQ).At(Q, toPoint, k)))
				b.Show(
					"and homotopy invariance equates the two classes",
					By(pulledCocycle, pulled, kept, agree))
			}))
		pointValue := a.Have(
			"the pullback of a cochain to p takes its value at the constant simplex at p on every simplex",
			"∀k:num. ∀u:(((num → real) → A) → real). "+
				"    «toPoint»(k, u) = "+
				"    λσ:((num → real) → A). "+
				"        COND(σ ∈ smooth_singular_set(N).simplices(k), "+
				"            u(normalize_on(euclidean_simplex(k), junk, λt:(num → real). p)), "+
				"            &0)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.FixAs[singularCochain]("u")
				b.Do(Funext())
				σ := b.FixAs[singularSimplex]("σ")
				b.Show(
					"the pullback reads u at the image of σ, the constant simplex at p",
					Simp(Fwd(singular_cohomology.PullbackOfDef)),
					By(Normalized, atPoint.At(k, σ)))
			}))
		onPoints := a.Have(
			"in degree 0 a cocycle takes its value at the constant simplex at p on every point",
			Statement{
				Binders: "∀u:(((num → real) → A) → real). ∀σ:((num → real) → A).",
				Hypotheses: []string{
					"u ∈ cocycles(«cochains», 0)",
					"σ ∈ smooth_singular_set(N).simplices(0)",
				},
				Conclusion: "u(σ) = u(normalize_on(euclidean_simplex(0), junk, λt:(num → real). p))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[singularCochain]("u")
				b.FixAs[singularSimplex]("σ")
				given := b.Conjuncts(
					b.Assume(),
					"u is a 0-cocycle",
					"σ is a point")
				cocycle, σPoint := given[0], given[1]
				same := b.Conjuncts(
					GroupPremises(cocycle, sameClass.At(zero, u)),
					"the pullback of u is a cocycle",
					"of the class of u")
				shared := b.Conjuncts(
					cochain_complex.CohomologyClassEq.Read(complexQ).AsFact().At(zero),
					"a cocycle's class is zero exactly when it is a coboundary",
					"adding a coboundary keeps the class",
					"two cocycles share a class exactly when they differ by a coboundary")[2]
				boundary := b.Have(
					"so u and its pullback differ by a 0-coboundary",
					"«cochains».add(«cochains».neg(u), «toPoint»(0, u)) ∈ coboundaries(«cochains», 0)",
					By(cocycle, same[0], same[1], shared.At(u, b.TermAs[singularCochain]("«toPoint»(0, u)"))))
				difference := b.Have(
					"and the only 0-coboundary is zero",
					"«cochains».add(«cochains».neg(u), «toPoint»(0, u)) = «cochains».zero",
					By(b.Simplified(boundary, Fwd(cochain_complex.CoboundariesDef)), set_basic.InSing))
				atσ := b.Have(
					"read at σ",
					"-u(σ) + «toPoint»(0, u, σ) = &0",
					By(Normalized, b.Simplified(difference, Fwd(singular_cohomology.ComplexOfDef))))
				pulledAtσ := b.Have(
					"where the pullback is u at the constant simplex",
					"«toPoint»(0, u, σ) = u(normalize_on(euclidean_simplex(0), junk, λt:(num → real). p))",
					By(σPoint, pointValue.At(zero, u)))
				b.Show(
					"so u takes that value at σ",
					ByArith(atσ, pulledAtσ))
			}))
		positive := a.Have(
			"in degree j + 1 every cocycle is a coboundary",
			"∀j:num. cocycles(«cochains», j + 1) = coboundaries(«cochains», j + 1)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				next := b.TermAs[Nat]("j + 1")
				inward := b.Have(
					"every cocycle of degree j + 1 is a coboundary",
					Statement{
						Binders:    "∀u:(((num → real) → A) → real).",
						Hypotheses: []string{"u ∈ cocycles(«cochains», j + 1)"},
						Conclusion: "u ∈ coboundaries(«cochains», j + 1)",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[singularCochain]("u")
						cocycle := c.Assume()
						same := c.Conjuncts(
							GroupPremises(cocycle, sameClass.At(next, u)),
							"the pullback of u is a cocycle",
							"of the class of u")
						pulled := c.TermAs[singularCochain]("«toPoint»(j + 1, u)")
						zeroClass := c.Conjuncts(
							cochain_complex.CohomologyClassEq.Read(complexQ).AsFact().At(next),
							"a cocycle's class is zero exactly when it is a coboundary",
							"adding a coboundary keeps the class",
							"two cocycles share a class exactly when they differ by a coboundary")[0]
						value := c.TermAs[Real]("u(normalize_on(euclidean_simplex(j + 1), junk, λt:(num → real). p))")
						constantCocycle := c.Have(
							"the pullback is the cocycle taking one value on the simplices of degree j + 1",
							"(λσ:((num → real) → A). "+
								"    COND(σ ∈ smooth_singular_set(N).simplices(j + 1), "+
								"        u(normalize_on(euclidean_simplex(j + 1), junk, λt:(num → real). p)), "+
								"        &0)) ∈ "+
								"cocycles(«cochains», j + 1)",
							By(same[0], pointValue.At(next, u)))
						boundary := c.Have(
							"a constant cocycle of positive degree is a coboundary",
							"«toPoint»(j + 1, u) ∈ coboundaries(«cochains», j + 1)",
							By(
								simplicialK,
								constantCocycle,
								pointValue.At(next, u),
								At(ConstantCocycleCoboundary, K, j, value)))
						c.Show(
							"so the class of u is that of a coboundary, the zero class",
							By(cocycle, same[0], same[1], boundary, zeroClass.At(pulled), zeroClass.At(u)))
					}))
				b.Show(
					"and every coboundary is a cocycle",
					By(
						inward,
						cochain_complex.CoboundariesSubsetCocycles.Read(complexQ).At(next),
						set_basic.SubsetDef,
						set_order.SubsetAntisym))
			}))
		constantOnPoints := a.Have(
			"in degree 0 a cocycle takes one value on all points",
			Statement{
				Binders: "∀u:(((num → real) → A) → real). ∀σ τ:((num → real) → A).",
				Hypotheses: []string{
					"u ∈ cocycles(«cochains», 0)",
					"σ ∈ smooth_singular_set(N).simplices(0)",
					"τ ∈ smooth_singular_set(N).simplices(0)",
				},
				Conclusion: "u(σ) = u(τ)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[singularCochain]("u")
				σ := b.FixAs[singularSimplex]("σ")
				τ := b.FixAs[singularSimplex]("τ")
				given := b.Conjuncts(
					b.Assume(),
					"u is a 0-cocycle",
					"σ is a point",
					"τ is a point")
				b.Show(
					"both values are u at the constant simplex at p",
					By(Normalized, given[0], given[1], given[2], onPoints.At(u, σ), onPoints.At(u, τ)))
			}))
		a.Show(
			"both degrees",
			Unfold(cochain_complex.CochainExactAtDef),
			By(constantOnPoints, positive))
	}),
})}

// ChartBallContraction — an open set B inside the domain of a compatible chart
// c, whose image under the chart is convex, contracts smoothly onto any of its
// points p: on the open submanifold B there is a smooth homotopy from the
// constant map at p, at time 0, to the identity, at time 1. Restricted to B
// the chart is a diffeomorphism onto its image, a convex open set of ℝⁿ that
// contracts smoothly onto c(p) (ConvexOpenContraction); read a point of B in
// the chart, run that contraction beside the time, and return through the
// inverse of the chart.
var ChartBallContraction = chartBallContractionThm{family.Add(registry.ProofEntry{
	Name: "ChartBallContraction",
	Key:  "prop_84537f7d455212c0",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀B:set(A). ∀p:A.",
		Hypotheses: []string{
			"«chartBall»",
			"p ∈ B",
		},
		Conclusion: "∃H:(prod(A, num → real) → A). " +
			"    smooth_manifold_map(product_manifold(open_submanifold(M, B), euclidean_manifold(1)), " +
			"        open_submanifold(M, B), " +
			"        H) ∧ " +
			"    (∀x:A. x ∈ B ⇒ H((x, λj:num. &0)) = p ∧ H((x, λj:num. COND(j = 0, &1, &0))) = x)",
	}, func(
		a *Argument,
		manifold Fact,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		B *Expr[Set[A]],
		p *Expr[A],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		parts := a.Conjuncts(
			given,
			"c is a compatible chart of M",
			"B is open",
			"B lies in the domain of c",
			"the image of B in c is convex",
			"p lies in B")
		compatible, open, inside, convexImage, pIn := parts[0], parts[1], parts[2], parts[3], parts[4]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		sub := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, B)")
		line := a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_manifold(1)")
		ball := a.TermAs[smooth_manifold.ManifoldOps[point]](
			"euclidean_open_manifold(M.dim, image(snd(c), B))")
		cylinder := a.TermAs[smooth_manifold.ManifoldOps[Prod[A, point]]](
			"product_manifold(open_submanifold(M, B), euclidean_manifold(1))")
		ballCylinder := a.TermAs[smooth_manifold.ManifoldOps[Prod[point, point]]](
			"product_manifold(euclidean_open_manifold(M.dim, image(snd(c), B)), euclidean_manifold(1))")
		restricted := a.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("(B, snd(c))")
		dim := a.TermAs[Nat]("M.dim")
		one := a.TermAs[Nat]("1")
		chartMap := a.TermAs[Fun[A, point]]("snd(c)")
		inverse := a.TermAs[Fun[point, A]]("inverse_on(B, snd(c))")
		image := a.TermAs[Set[point]]("image(snd(c), B)")
		inChart := a.TermAs[Fun[Prod[A, point], Prod[point, point]]](
			"λz:prod(A, num → real). (snd(c)(fst(z)), snd(z))")
		restrictedChart := a.Have(
			"c restricted to B is a compatible chart of M",
			"compatible_chart(M, (B, snd(c)))",
			By(
				compatible,
				open,
				inside,
				smooth_manifold.SmoothManifoldAtlas.Read(manifold),
				smooth_manifold.CompatibleChartRestrict.At(M, c, B)))
		diffeomorphism := a.Have(
			"so c carries the open submanifold B diffeomorphically onto its image",
			"smooth_manifold_diffeomorphism(open_submanifold(M, B), "+
				"    euclidean_open_manifold(M.dim, image(snd(c), B)), "+
				"    snd(c))",
			By(
				manifold,
				restrictedChart,
				smooth_manifold.CompatibleChartDiffeomorphism.At(M, restricted),
				pairs.Fst,
				pairs.Snd))
		inSpace := a.Have(
			"B lies in the space",
			"B ⊆ ⋃M.topology",
			BySets(open))
		whole := a.Have(
			"the space of the open submanifold B is B",
			"⋃open_submanifold(M, B).topology = B",
			By(
				inSpace,
				smooth_manifold.OpenSubmanifoldDef,
				topological_space.SubtopologySpaceOfSubset.At(a.TermAs[Set[Set[A]]]("M.topology"), B)))
		diffeomorphic := a.Conjuncts(
			a.Simplified(diffeomorphism, Fwd(smooth_manifold.DiffeomorphismDef)),
			"the dimensions agree",
			"c is smooth on B",
			"c is a homeomorphism of B onto its image",
			"its inverse is smooth")
		inverseSmooth := a.Have(
			"the inverse of c on B is smooth from the image back to B",
			"smooth_manifold_map(euclidean_open_manifold(M.dim, image(snd(c), B)), "+
				"    open_submanifold(M, B), "+
				"    inverse_on(B, snd(c)))",
			By(diffeomorphic[3], whole, smooth_manifold.OpenSubmanifoldDef))
		imageOpen := a.Have(
			"the image of B is open in ℝⁿ",
			"image(snd(c), B) ∈ euclidean_topology(M.dim)",
			By(restrictedChart, smooth_manifold.CompatibleChartImage.At(M, restricted), pairs.Fst, pairs.Snd))
		pImage := a.Have(
			"c(p) lies in it",
			"snd(c)(p) ∈ image(snd(c), B)",
			By(pIn, set_basic.InImage))
		G, contraction := a.UnpackAs[Fun[Prod[point, point], point]](
			GroupPremises(
				imageOpen,
				convexImage,
				pImage,
				smooth_manifold.ConvexOpenContraction.At(dim, image, a.TermAs[point]("snd(c)(p)"))),
			"G")
		contracts := a.Conjuncts(
			contraction,
			"G is smooth",
			"G runs from the constant c(p) at time 0 to the identity at time 1",
			"G keeps c(p) fixed")
		factors := a.Have(
			"B and the time line are smooth manifolds",
			"smooth_manifold_on(open_submanifold(M, B)) ∧ smooth_manifold_on(euclidean_manifold(1))",
			By(
				manifold,
				open,
				smooth_manifold.OpenSubmanifold.At(M, B),
				smooth_manifold.EuclideanManifoldWhole.At(one),
				smooth_manifold.EuclideanOpenManifold.At(one, a.TermAs[Set[point]]("{x:num → real | vec⟨1⟩(x)}")),
				euclidean_topology.EuclideanSpaceOpen.At(one)))
		paired := a.Have(
			"reading a point of B in c beside its time is smooth into the image cylinder",
			"smooth_manifold_map(product_manifold(open_submanifold(M, B), euclidean_manifold(1)), "+
				"    product_manifold(euclidean_open_manifold(M.dim, image(snd(c), B)), euclidean_manifold(1)), "+
				"    λz:prod(A, num → real). (snd(c)(fst(z)), snd(z)))",
			By(
				factors,
				diffeomorphic[1],
				smooth_manifold.SmoothProductProjections.At(sub, line),
				smooth_manifold.SmoothMapCompose.At(
					cylinder, sub, ball, a.TermAs[Fun[Prod[A, point], A]]("fst"), chartMap),
				smooth_manifold.SmoothProductPair.At(
					cylinder, ball, line,
					a.TermAs[Fun[Prod[A, point], point]]("snd(c) ∘ fst"),
					a.TermAs[Fun[Prod[A, point], point]]("snd")),
				functions.ComposeApply))
		composite := a.Have(
			"so is G after it, and the inverse of c after that",
			"smooth_manifold_map(product_manifold(open_submanifold(M, B), euclidean_manifold(1)), "+
				"    open_submanifold(M, B), "+
				"    inverse_on(B, snd(c)) ∘ (G ∘ (λz:prod(A, num → real). (snd(c)(fst(z)), snd(z)))))",
			By(
				inverseSmooth,
				paired,
				contracts[0],
				smooth_manifold.SmoothMapCompose.At(cylinder, ballCylinder, ball, inChart, G),
				smooth_manifold.SmoothMapCompose.At(
					cylinder, ball, sub,
					a.TermAs[Fun[Prod[A, point], point]]("G ∘ (λz:prod(A, num → real). (snd(c)(fst(z)), snd(z)))"),
					inverse)))
		injective := a.Have(
			"c is one-to-one on B",
			"injective_on(B, snd(c))",
			By(
				restrictedChart,
				smooth_manifold.CompatibleChartIsChart.At(M, restricted),
				smooth_manifold.ChartInjective.At(dim, a.TermAs[Set[Set[A]]]("M.topology"), restricted),
				pairs.Fst,
				pairs.Snd))
		H, HDef := a.LetAs[Fun[Prod[A, point], A]](
			"H",
			"λz:prod(A, num → real). inverse_on(B, snd(c), G((snd(c)(fst(z)), snd(z))))")
		smoothH := a.Have(
			"H is that composite",
			"smooth_manifold_map(product_manifold(open_submanifold(M, B), euclidean_manifold(1)), "+
				"    open_submanifold(M, B), "+
				"    H)",
			By(HDef, a.Simplified(composite, Fwd(functions.ComposeApply))))
		endsH := a.Have(
			"H starts at the constant map at p and ends at the identity",
			"∀x:A. x ∈ B ⇒ H((x, λj:num. &0)) = p ∧ H((x, λj:num. COND(j = 0, &1, &0))) = x",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				xIn := b.Assume()
				b.Show(
					"G carries c(x) to c(p) at time 0 and keeps it at time 1, and the inverse of c undoes c on B",
					By(
						HDef,
						injective,
						pIn,
						xIn,
						contracts[1].At(b.TermAs[point]("snd(c)(x)")),
						pairs.Fst,
						pairs.Snd,
						set_basic.InImage,
						functions.InverseOnLeft.At(B, chartMap, p),
						functions.InverseOnLeft.At(B, chartMap, x)))
			}))
		a.Take(H)
		a.Show(
			"H is the homotopy",
			By(smoothH, endsH))
	}),
})}

// EmptyRestrictedCochains — the simplices of K inside an empty set B are
// none, a simplex inside B carrying its first vertex into B, so the cochains
// inside B are those of a point: there are no 0-simplices to compare, and in
// positive degree every cocycle is the zero cochain, a coboundary
// (ConstantCocycleCoboundary).
var EmptyRestrictedCochains = emptyRestrictedCochainsThm{family.Add(registry.ProofEntry{
	Name: "EmptyRestrictedCochains",
	Key:  "prop_b737a6b475063074",
	Build: family.Theorem(Statement{
		Binders: "∀K:simplicial_ops((num → real) → A). ∀B:set(A).",
		Hypotheses: []string{
			"simplicial_set(singular_restricted_set(K, B))",
			"¬(∃q:A. q ∈ B)",
		},
		Conclusion: "«pointCochains»(singular_restricted_set(K, B))",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "singular_cochain_complex_of(singular_restricted_set(K, B))"},
		},
	}, func(
		a *Argument,
		K *Expr[SimplicialOps[singularSimplex]],
		B *Expr[Set[A]],
		simplicialK, empty Fact,
	) {
		restricted := a.TermAs[SimplicialOps[singularSimplex]]("singular_restricted_set(K, B)")
		complexK := a.Have(
			"the cochains inside B are a cochain complex",
			"cochain_complex(real_ring, «cochains»)",
			By(simplicialK, singular_cohomology.CochainComplex.At(restricted)))
		noSimplex := a.Have(
			"a simplex inside B would carry its first vertex into B",
			"∀k:num. ∀σ:((num → real) → A). σ ∉ singular_restricted_set(K, B).simplices(k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.FixAs[singularSimplex]("σ")
				b.Show(
					"the image of the first vertex e₀ would be a point of B",
					By(
						empty,
						singular_set.RestrictedSetDef,
						euclidean_simplex.VertexInSimplex.At(k, b.TermAs[Nat]("0")),
						nat_order.ZeroLessEq.At(k),
						set_basic.SubsetDef,
						set_basic.InImage))
			}))
		noPoints := a.Have(
			"there are no points to compare",
			Statement{
				Binders: "∀u:(((num → real) → A) → real). ∀σ τ:((num → real) → A).",
				Hypotheses: []string{
					"u ∈ cocycles(«cochains», 0)",
					"σ ∈ singular_restricted_set(K, B).simplices(0)",
					"τ ∈ singular_restricted_set(K, B).simplices(0)",
				},
				Conclusion: "u(σ) = u(τ)",
			},
			By(noSimplex))
		vanish := a.Have(
			"every cocycle of positive degree is the zero cochain, a coboundary",
			Statement{
				Binders:    "∀j:num. ∀u:(((num → real) → A) → real).",
				Hypotheses: []string{"u ∈ cocycles(«cochains», j + 1)"},
				Conclusion: "u ∈ coboundaries(«cochains», j + 1)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[singularCochain]("u")
				cocycle := b.Assume()
				zero := b.Have(
					"u vanishes off the simplices of degree j + 1, which is everywhere",
					"u = λσ:((num → real) → A). COND(σ ∈ singular_restricted_set(K, B).simplices(j + 1), &0, &0)",
					Derive(func(c *Argument) {
						c.Do(Funext())
						σ := c.FixAs[singularSimplex]("σ")
						c.Show(
							"a cocycle is a cochain of degree j + 1",
							BySets(
								c.Simplified(cocycle, Fwd(cochain_complex.CocyclesDef)),
								noSimplex.At(c.TermAs[Nat]("j + 1"), σ)))
					}))
				b.Show(
					"a constant cocycle of positive degree is a coboundary",
					By(simplicialK, cocycle, zero, At(ConstantCocycleCoboundary, restricted, j, b.TermAs[Real]("&0"))))
			}))
		a.Show(
			"both degrees",
			Unfold(cochain_complex.CochainExactAtDef),
			By(
				noPoints,
				vanish,
				complexK,
				cochain_complex.CoboundariesSubsetCocycles.Read(complexK),
				set_basic.SubsetDef,
				set_order.SubsetAntisym))
	}),
})}

// ContinuousBall — over an open set B inside the domain of a compatible chart
// c with convex image in the chart, the continuous singular cochains of M
// inside B are those of a point: a 0-cocycle takes one value on all points of
// B, and in positive degree every cocycle is a coboundary. The chart is a
// homeomorphism of its domain onto its image (ChartHomeomorphism); restricted
// to B it is continuous into the convex image of B, its inverse g is
// continuous back from there and undoes it on B, so ConvexConeAcyclic applies
// with the apex at the image of a point of B. An empty B holds no simplex
// (EmptyRestrictedCochains).
var ContinuousBall = continuousBallThm{family.Add(registry.ProofEntry{
	Name: "ContinuousBall",
	Key:  "prop_535c551842ee7d37",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). ∀B:set(A).",
		Hypotheses: []string{
			"«chartBall»",
		},
		Conclusion: "«pointCochains»(«simplices»)",
		Abbrev: Abbrev{
			{Name: "simplices", Text: "singular_restricted_set(singular_set(M.topology), B)"},
			{Name: "cochains", Text: "singular_cochain_complex_of(«simplices»)"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		B *Expr[Set[A]],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"c is a compatible chart of M",
			"B is open",
			"B lies in the domain of c",
			"the image of B in c is convex")
		compatible, open, inside, convexImage := parts[0], parts[1], parts[2], parts[3]
		type point = Fun[Nat, Real]
		T := a.TermAs[Set[Set[A]]]("M.topology")
		E := a.TermAs[Set[Set[point]]]("euclidean_topology(M.dim)")
		domain := a.TermAs[Set[A]]("fst(c)")
		chartImage := a.TermAs[Set[point]]("image(snd(c), fst(c))")
		C := a.TermAs[Set[point]]("image(snd(c), B)")
		chart := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		homeomorphism := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the chart is a homeomorphism of its domain onto its image",
					"homeomorphic_map(subtopology(M.topology, fst(c)), "+
						"    subtopology(euclidean_topology(M.dim), image(snd(c), fst(c))), "+
						"    snd(c))",
					By(
						compatible,
						smooth_manifold.CompatibleChartDef.At(M, c),
						At(smooth_manifold.ChartHomeomorphism, a.TermAs[Nat]("M.dim"), T, c))),
				continuous.HomeomorphicMap),
			"the chart is continuous onto its image",
			"and has a continuous inverse there")
		g, hasInverse := a.UnpackAs[Fun[point, A]](homeomorphism[1], "g")
		inverse := a.Conjuncts(
			hasInverse,
			"g is continuous from the image back into the domain",
			"g undoes the chart on its domain",
			"the chart undoes g on its image")
		inSpace := a.Have(
			"B lies in the space",
			"B ⊆ ⋃M.topology",
			BySets(open))
		back := a.Have(
			"g undoes the chart on B",
			"∀y:A. y ∈ B ⇒ g(snd(c, y)) = y",
			BySets(inverse[1], inSpace, inside, topological_space.SubtopologySpace.At(T, domain)))
		intoB := a.Have(
			"so g takes the image of B back into B",
			"∀z:(num → real). z ∈ image(snd(c), B) ⇒ g(z) ∈ B",
			BySets(back))
		inEuclidean := a.Have(
			"the image of B lies in Euclidean space",
			"image(snd(c), B) ⊆ ⋃euclidean_topology(M.dim)",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				y := b.FixAs[A]("y")
				inB := b.Assume()
				inDomain := b.Have(
					"y is a point of the chart's domain",
					"y ∈ ⋃subtopology(M.topology, fst(c))",
					BySets(inB, inSpace, inside, topological_space.SubtopologySpace.At(T, domain)))
				b.Show(
					"which the chart takes into its image",
					BySets(
						inDomain,
						continuous.MapsInto.Read(homeomorphism[0]).At(y),
						topological_space.SubtopologySpace.At(E, chartImage)))
			}))
		onDomain := a.Have(
			"the chart is continuous into Euclidean space",
			"continuous_map(subtopology(M.topology, fst(c)), euclidean_topology(M.dim), snd(c))",
			By(
				homeomorphism[0],
				continuous.IntoSubtopology.At(
					a.TermAs[Set[Set[A]]]("subtopology(M.topology, fst(c))"),
					E,
					chart,
					chartImage)))
		onB := a.Have(
			"and so is its restriction to B",
			"continuous_map(subtopology(M.topology, B), euclidean_topology(M.dim), snd(c))",
			By(
				Normalized,
				a.Have(
					"B lies in the chart's domain",
					"fst(c) ∩ B = B",
					BySets(inside)),
				continuous.FromSubtopology.Read(onDomain).At(B),
				topological_space.SubtopologySubtopology.At(T, domain, B)))
		forward := a.Have(
			"the chart is continuous from B into the image of B",
			"continuous_map(subtopology(M.topology, B), "+
				"    subtopology(euclidean_topology(M.dim), image(snd(c), B)), "+
				"    snd(c))",
			By(
				onB,
				inSpace,
				continuous.IntoSubtopology.At(a.TermAs[Set[Set[A]]]("subtopology(M.topology, B)"), E, chart, C),
				topological_space.SubtopologySpaceOfSubset.At(T, B),
				set_image.FunInImage))
		backIntoSpace := a.Have(
			"g is continuous from the chart's image into the space",
			"continuous_map(subtopology(euclidean_topology(M.dim), image(snd(c), fst(c))), M.topology, g)",
			By(
				inverse[0],
				continuous.IntoSubtopology.At(
					a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(M.dim), image(snd(c), fst(c)))"),
					T,
					g,
					domain)))
		backward := a.Have(
			"and so from the image of B",
			"continuous_map(subtopology(euclidean_topology(M.dim), image(snd(c), B)), M.topology, g)",
			By(
				a.Have(
					"the image of B lies in the chart's image",
					"image(snd(c), fst(c)) ∩ image(snd(c), B) = image(snd(c), B)",
					BySets(inside)),
				continuous.FromSubtopology.Read(backIntoSpace).At(C),
				topological_space.SubtopologySubtopology.At(E, chartImage, C)))
		a.Cases(a.TermAs[Bool]("∃q:A. q ∈ B"))
		a.When(
			"B has a point x, whose image is the apex of the cone",
			func(b *Argument, nonempty Fact) {
				x, center := b.UnpackAs[A](nonempty, "x")
				b.Show(
					"the cone from the image of x in the convex image of B makes the cochains those of a point",
					By(
						convexImage,
						back,
						intoB,
						center,
						inEuclidean,
						forward,
						backward,
						set_image.FunInImage.At(chart, B, x),
						At(ConvexConeAcyclic, T, B, b.TermAs[Nat]("M.dim"), C, b.TermAs[point]("snd(c, x)"), chart, g)))
			})
		a.Otherwise(
			"B is empty, so no simplex lies inside it",
			func(b *Argument, empty Fact) {
				singularT := b.TermAs[SimplicialOps[singularSimplex]]("singular_set(M.topology)")
				K := b.TermAs[SimplicialOps[singularSimplex]]("«simplices»")
				b.Show(
					"the cochains over the empty set are those of a point",
					By(
						empty,
						At(singular_set.SingularSimplicialSet, T),
						At(singular_set.SingularSetSubSimplicial, T),
						At(singular_local_cochain.RestrictedSetSubset, T, singularT, B),
						At(simplicial_set.SimplicialSubsetSimplicial, singularT, K),
						EmptyRestrictedCochains.At(singularT, B)))
			})
	}),
})}

// SmoothBall — over an open set B inside the domain of a compatible chart c,
// with convex image in the chart, the smooth singular cochains of M inside B
// are those of a point: a 0-cocycle takes one value on all points of B, and in
// positive degree every cocycle is a coboundary. The smooth simplices of M
// inside B are those of the open submanifold B (OpenSubmanifoldSingularSet),
// which contracts smoothly onto any of its points (ChartBallContraction), so
// SmoothContractibleCochains applies. An empty B holds no simplex
// (EmptyRestrictedCochains).
var SmoothBall = smoothBallThm{family.Add(registry.ProofEntry{
	Name: "SmoothBall",
	Key:  "prop_c8f850da956b2032",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀B:set(A).",
		Hypotheses: []string{
			"«chartBall»",
		},
		Conclusion: "«pointCochains»(«simplices»)",
		Abbrev: Abbrev{
			{Name: "simplices", Text: "singular_restricted_set(smooth_singular_set(M), B)"},
			{Name: "cochains", Text: "singular_cochain_complex_of(«simplices»)"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		B *Expr[Set[A]],
		given Fact,
	) {
		type point = Fun[Nat, Real]
		parts := a.Conjuncts(
			given,
			"c is a compatible chart of M",
			"B is open",
			"B lies in the domain of c",
			"the image of B in c is convex")
		compatible, open, inside, convexImage := parts[0], parts[1], parts[2], parts[3]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		N := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, B)")
		same := a.Have(
			"the smooth simplices of M inside B are those of the open submanifold B",
			"smooth_singular_set(open_submanifold(M, B)) = «simplices»",
			By(manifold, open, smooth_singular.OpenSubmanifoldSingularSet.At(M, B)))
		a.Cases(a.TermAs[Bool]("∃q:A. q ∈ B"))
		a.When(
			"B has a point p, onto which it contracts smoothly",
			func(b *Argument, nonempty Fact) {
				p, pIn := b.UnpackAs[A](nonempty, "p")
				H, homotopy := b.UnpackAs[Fun[Prod[A, point], A]](
					GroupPremises(
						manifold,
						compatible,
						open,
						inside,
						convexImage,
						pIn,
						At(ChartBallContraction, M, c, B, p)),
					"H")
				ends := b.Conjuncts(
					homotopy,
					"H is smooth",
					"H runs from the constant map at p to the identity")
				inSpace := b.Have(
					"B lies in the space",
					"B ⊆ ⋃M.topology",
					BySets(open))
				whole := b.Have(
					"the space of the open submanifold B is B",
					"⋃open_submanifold(M, B).topology = B",
					By(
						inSpace,
						smooth_manifold.OpenSubmanifoldDef,
						topological_space.SubtopologySpaceOfSubset.At(b.TermAs[Set[Set[A]]]("M.topology"), B)))
				subManifold := b.Have(
					"the open set B is a smooth manifold",
					"smooth_manifold_on(open_submanifold(M, B))",
					By(manifold, open, smooth_manifold.OpenSubmanifold.At(M, B)))
				pInN := b.Have(
					"p is a point of it",
					"p ∈ ⋃open_submanifold(M, B).topology",
					By(Normalized, pIn, whole))
				endsN := b.Have(
					"H runs over its points",
					Statement{
						Binders: "∀x:A.",
						Hypotheses: []string{
							"x ∈ ⋃open_submanifold(M, B).topology",
						},
						Conclusion: "H((x, λj:num. &0)) = p ∧ H((x, λj:num. COND(j = 0, &1, &0))) = x",
					},
					By(ends[1], whole))
				contractible := b.Have(
					"so the smooth cochains of the open submanifold B are those of a point",
					"«pointCochains»(smooth_singular_set(open_submanifold(M, B)))",
					By(subManifold, pInN, ends[0], endsN, At(SmoothContractibleCochains, N, p, H)))
				b.Show(
					"which are those of M inside B",
					same.RwRev(),
					By(contractible))
			})
		a.Otherwise(
			"B is empty, so no simplex lies inside it",
			func(b *Argument, empty Fact) {
				simplicialK := b.Have(
					"the smooth simplices inside B form a simplicial set",
					"simplicial_set(«simplices»)",
					By(Normalized, same, smooth_singular.SmoothSingularSimplicial.At(N)))
				b.Show(
					"the cochains over the empty set are those of a point",
					By(
						empty,
						simplicialK,
						EmptyRestrictedCochains.At(b.TermAs[SimplicialOps[singularSimplex]]("smooth_singular_set(M)"), B)))
			})
	}),
})}
