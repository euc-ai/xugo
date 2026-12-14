// Integration of forms over smooth simplices. The integral over a smooth
// simplex does not depend on the smooth extension it is read through
// (SimplexIntegralExtension); the integral of an exterior derivative over a
// simplex is the alternating sum of the integrals over its faces
// (SimplexStokes), so integration is a cochain map from the de Rham complex to
// the smooth singular cochains (IntegrationCochain), natural for smooth maps
// (IntegrationNaturality).
//
// Simplex Stokes is proved in the coordinates of an extension, where it is
// Stokes for the reduced simplex on a Euclidean open set holding Δᵏ⁺¹
// (simplex_integral.EuclideanSimplexStokes); each face integral is read there
// as a Euclidean one, through the face's extension along its coface
// (SimplexFaceIntegral).
//
// On an open submanifold, integrating the restriction of a form to it is
// restricting the form's integration cochain to the smooth simplices inside it
// (IntegrationRestriction), and for open sets U ⊆ V the same holds with the
// open submanifold V's integration cochain in place of the manifold's
// (NestedIntegrationRestriction); integration on an open submanifold is a
// cochain map into the cochains of those simplices
// (OpenSubmanifoldIntegrationCochain); on the open submanifold that is the
// whole space it is the manifold's (WholeOpenSubmanifold); and on a function,
// read as a 0-form, it is the function's value at the vertex of each smooth
// 0-simplex (FunctionFormIntegral).

package smooth_singular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/simplex_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SimplexIntegralExtension — the integral of a form over a smooth simplex σ
// may be computed through any smooth extension e of σ, not only the one the
// definition chooses. At a point y of the k-simplex the pullback along an
// extension reads ω in a chart d around σ(y), on the vectors the Jacobian of
// the coordinate map of the extension makes of the frame columns
// e_{j+1} − e₀. Two extensions agree on the k-simplex, a convex set holding
// y and the vertices, so their coordinate maps have derivatives at y that
// agree on every difference of two of its points (vec_smooth.JacobianConvexLocal).
// Every frame column is such a difference: past the k frame columns, j ≥ k,
// the column is e₀ − e₀ = 0, so degree 0 needs no case of its own. The two
// pullbacks agree on the simplex, and the two integrals, whose integrands
// vanish off it, are equal.
var SimplexIntegralExtension = simplexIntegralExtensionThm{family.Add(registry.ProofEntry{
	Name: "SimplexIntegralExtension",
	Key:  "prop_b7c8611de46735e7",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀σ:((num → real) → A). " +
			"∀e:prod(set(num → real), (num → real) → A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"σ ∈ smooth_singular_simplices(M, k)",
			"smooth_simplex_extension(M, k, σ, e)",
			"manifold_form_on(M, k, ω)",
		},
		Conclusion: "smooth_simplex_integral(M, k, ω, σ) = " +
			"«simplex integral»(λx:(num → real). «pulled back»(e, ω, simplex_affine_coordinates(k, x)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]

			// «domain»(d, e) and «coordinates»(d, e) are the coordinate domain and the
			// coordinate map of e in the charts (fst(e), identity_map) and d: the general
			// forms read at the identity chart of fst(e).
			chartwise := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀k:num. " +
					"∀σ:((num → real) → A). " +
					"∀e:prod(set(num → real), (num → real) → A). " +
					"∀d:prod(set(A), A → num → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_simplex_extension(M, k, σ, e)",
					"compatible_chart(M, d)",
					"y ∈ euclidean_simplex(k)",
					"σ(y) ∈ fst(d)",
				},
				Conclusion: "«domain»(d, e) ∈ euclidean_topology(k + 1) ∧ " +
					"vec_smooth_map_on⟨k + 1, M.dim⟩(«domain»(d, e), «coordinates»(d, e)) ∧ " +
					"y ∈ «domain»(d, e) ∧ " +
					"compatible_chart(euclidean_open_manifold(k + 1, fst(e)), (fst(e), identity_map))",
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				k *Expr[Nat],
				σ *Expr[simplexMap],
				e *Expr[extensionPair],
				d *Expr[chart],
				y *Expr[point],
				extends, compatible, inSimplex, lands Fact,
			) {
				domainChart := a.Have(
					"the identity on the domain of e is a compatible chart",
					"compatible_chart(euclidean_open_manifold(k + 1, fst(e)), (fst(e), identity_map))",
					By(
						ExtensionDomainOpen.Read(extends),
						smooth_manifold.EuclideanIdentityCompatible.At(
							a.TermAs[Nat]("k + 1"), a.TermAs[Set[point]]("fst(e)"))))
				smooth := a.Simplified(
					GroupPremises(
						ExtensionSmooth.Read(extends),
						domainChart,
						compatible,
						smooth_manifold.CoordinateMapSmooth.At(
							a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, fst(e))"),
							M,
							a.TermAs[simplexMap]("snd(e)"),
							a.TermAs[Prod[Set[point], pointMap]]("(fst(e), identity_map)"),
							d)),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd))
				a.Show(
					"the coordinate map of e in the identity chart and d is smooth on its "+
						"open domain, which holds y, carried by e to σ(y) in the domain of d",
					BySets(
						smooth,
						ExtensionAgrees.Read(extends).At(y),
						lands,
						inSimplex,
						ExtensionHoldsSimplex.Read(extends),
						domainChart,
						functions.IdentityApply))
			})

			// The pullback is taken on «edge frame»(k), the frame columns written for every
			// row; vec_form.PullbackDef reads them cut to the first k + 1 rows, «frame».
			reading := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀k:num. " +
					"∀σ:((num → real) → A). " +
					"∀e:prod(set(num → real), (num → real) → A). " +
					"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
					"∀d:prod(set(A), A → num → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_simplex_extension(M, k, σ, e)",
					"manifold_form_on(M, k, ω)",
					"compatible_chart(M, d)",
					"y ∈ euclidean_simplex(k)",
					"σ(y) ∈ fst(d)",
				},
				Conclusion: "«pulled back»(e, ω, y) = " +
					"ω(d, snd(d)(σ(y)), matrix_mul(k + 1, «Jacobian»(d, e, y), «frame»))",
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				k *Expr[Nat],
				σ *Expr[simplexMap],
				e *Expr[extensionPair],
				ω *Expr[form],
				d *Expr[chart],
				y *Expr[point],
				extends, onM, compatible, inSimplex, lands Fact,
			) {
				chart := GroupPremises(extends, compatible, inSimplex, lands, At(chartwise, M, k, σ, e, d, y))
				inDomain := a.Have(
					"y lies in the coordinate domain of e in d",
					"y ∈ «domain»(d, e)",
					By(chart))
				domainChart := a.Have(
					"the identity on the domain of e is a compatible chart",
					"compatible_chart(euclidean_open_manifold(k + 1, fst(e)), (fst(e), identity_map))",
					By(chart))
				inFst := a.Have(
					"y lies in the domain of e",
					"y ∈ fst(e)",
					BySets(inSimplex, ExtensionHoldsSimplex.Read(extends)))
				value := a.Have(
					"the coordinate map carries y to the coordinates of σ(y) in d",
					"«coordinates»(d, e)(y) = snd(d)(σ(y))",
					Simp(Fwd(functions.ComposeApply)),
					By(
						Normalized,
						inFst,
						inSimplex,
						ExtensionAgrees.Read(extends).At(y),
						functions.InverseOnIdentity.At(a.TermAs[Set[point]]("fst(e)"), y)))
				restricted := a.Simplified(
					GroupPremises(
						ExtensionSmooth.Read(extends),
						onM,
						domainChart,
						compatible,
						differential_form.PullbackOnMapDomain.At(
							a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, fst(e))"),
							M,
							k,
							a.TermAs[simplexMap]("snd(e)"),
							ω,
							a.TermAs[Prod[Set[point], pointMap]]("(fst(e), identity_map)"),
							d)),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd))
				a.Show(
					"the pullback at y is the Euclidean pullback of ω's expression in d",
					CalcEq(
						Leg(
							a.Term(
								"vec_form_pullback⟨k + 1, M.dim⟩(«domain»(d, e), "+
									"    k, "+
									"    «coordinates»(d, e), "+
									"    ω(d), "+
									"    y, "+
									"    «edge frame»(k))"),
							"on the coordinate domain, which holds y, the pullback is "+
								"the Euclidean pullback of ω(d) along the coordinate map",
							restricted.RwRev(),
							Simp(Fwd(functions.NormalizeOnIn), Fwd(inDomain))),
						FinalLeg(
							"which reads ω(d) at the image of y on the Jacobian's images of the frame columns",
							Simp(Fwd(vec_form.PullbackDef), Fwd(value)),
							By(inDomain))))
			})

			pointwise := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀k:num. " +
					"∀σ:((num → real) → A). " +
					"∀e₁ e₂:prod(set(num → real), (num → real) → A). " +
					"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_simplex_extension(M, k, σ, e₁)",
					"smooth_simplex_extension(M, k, σ, e₂)",
					"manifold_form_on(M, k, ω)",
					"y ∈ euclidean_simplex(k)",
				},
				Conclusion: "«pulled back»(e₁, ω, y) = «pulled back»(e₂, ω, y)",
				Abbrev: Abbrev{
					{Name: "common", Text: "λd:prod(set(A), A → num → real). «domain»(d, e₁) ∩ «domain»(d, e₂)"},
				},
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				k *Expr[Nat],
				σ *Expr[simplexMap],
				e1, e2 *Expr[extensionPair],
				ω *Expr[form],
				y *Expr[point],
				extends1, extends2, onM, inSimplex Fact,
			) {
				mapParts := a.Conjuncts(
					a.Unfolded(ExtensionSmooth.Read(extends1), smooth_manifold.SmoothMapDef),
					"the domain of e₁ is a smooth manifold",
					"M is a smooth manifold",
					"e₁ is continuous",
					"e₁ is smooth in charts")

				// A chart d of M around σ(y), in which both pullbacks read ω.
				kPlus1 := a.TermAs[Nat]("k + 1")
				inSpace := a.Have(
					"y is a point of the open domain of e₁",
					"y ∈ ⋃subtopology(euclidean_topology(k + 1), fst(e₁))",
					BySets(
						ExtensionDomainOpen.Read(extends1),
						inSimplex,
						ExtensionHoldsSimplex.Read(extends1),
						topological_space.SubtopologySpaceOfOpen.At(
							a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
							a.TermAs[Set[point]]("fst(e₁)"))))
				inM := a.Have(
					"so σ(y) = e₁(y) is a point of M",
					"σ(y) ∈ ⋃M.topology",
					By(
						inSpace,
						inSimplex,
						ExtensionAgrees.Read(extends1).At(y),
						continuous.MapsInto.Read(mapParts[2]).At(y)))
				d, around := a.ObtainAs[chart](
					"M has a compatible chart d around σ(y)",
					"∃d:prod(set(A), A → num → real). compatible_chart(M, d) ∧ σ(y) ∈ fst(d)",
					By(
						mapParts[1],
						smooth_manifold.SmoothManifoldAtlas,
						inM,
						smooth_manifold.CompatibleChartAround.At(M, a.TermAs[A]("σ(y)"))))
				chartD := a.Conjuncts(
					around,
					"d is a compatible chart of M",
					"its domain holds σ(y)")
				chart1 := a.Conjuncts(
					GroupPremises(extends1, chartD[0], inSimplex, chartD[1], At(chartwise, M, k, σ, e1, d, y)),
					"the coordinate domain of e₁ in d is open",
					"the coordinate map of e₁ is smooth on it",
					"y lies in it",
					"the identity on the domain of e₁ is a compatible chart")
				chart2 := a.Conjuncts(
					GroupPremises(extends2, chartD[0], inSimplex, chartD[1], At(chartwise, M, k, σ, e2, d, y)),
					"the coordinate domain of e₂ in d is open",
					"the coordinate map of e₂ is smooth on it",
					"y lies in it",
					"the identity on the domain of e₂ is a compatible chart")

				// The two coordinate maps are of class C¹ on the common part of their
				// domains, an open set holding y, and agree on the k-simplex.
				common := a.TermAs[Set[point]]("«common»(d)")
				open := a.Have(
					"the common part of the two coordinate domains is open",
					"«common»(d) ∈ euclidean_topology(k + 1)",
					By(
						chart1[0],
						chart2[0],
						euclidean_topology.EuclideanTopology.At(kPlus1),
						topological_space.InterOpen.At(
							a.TermAs[Set[Set[point]]]("euclidean_topology(k + 1)"),
							a.TermAs[Set[point]]("«domain»(d, e₁)"),
							a.TermAs[Set[point]]("«domain»(d, e₂)"))))
				inside := a.Have(
					"and lies in each",
					"«common»(d) ⊆ «domain»(d, e₁) ∧ «common»(d) ⊆ «domain»(d, e₂)",
					BySets())
				coordinates1 := a.TermAs[pointMap]("«coordinates»(d, e₁)")
				coordinates2 := a.TermAs[pointMap]("«coordinates»(d, e₂)")
				dimM := a.TermAs[Nat]("M.dim")
				classOne := a.Have(
					"so both coordinate maps are of class C¹ there",
					"vec_continuously_differentiable_map_on⟨k + 1, M.dim⟩(«common»(d), 1, «coordinates»(d, e₁)) ∧ "+
						"vec_continuously_differentiable_map_on⟨k + 1, M.dim⟩(«common»(d), 1, «coordinates»(d, e₂))",
					By(
						inside,
						chart1[1],
						chart2[1],
						At(
							vec_smooth.VecSmoothMapSubset,
							kPlus1,
							dimM,
							a.TermAs[Set[point]]("«domain»(d, e₁)"),
							common,
							coordinates1),
						At(
							vec_smooth.VecSmoothMapSubset,
							kPlus1,
							dimM,
							a.TermAs[Set[point]]("«domain»(d, e₂)"),
							common,
							coordinates2),
						vec_smooth.VecSmoothMapClassOne))
				agree := a.Have(
					"the two coordinate maps agree on the k-simplex, where e₁ and e₂ agree with σ",
					"∀z:(num → real). z ∈ euclidean_simplex(k) ⇒ «coordinates»(d, e₁)(z) = «coordinates»(d, e₂)(z)",
					Derive(func(b *Argument) {
						z := b.FixAs[point]("z")
						inZ := b.Assume()
						domains := b.Have(
							"z lies in the domains of e₁ and e₂",
							"z ∈ fst(e₁) ∧ z ∈ fst(e₂)",
							BySets(inZ, ExtensionHoldsSimplex.Read(extends1), ExtensionHoldsSimplex.Read(extends2)))
						b.Show(
							"each coordinate map carries z to the coordinates of σ(z) in d",
							Simp(Fwd(functions.ComposeApply)),
							By(
								Normalized,
								inZ,
								domains,
								ExtensionAgrees.Read(extends1).At(z),
								ExtensionAgrees.Read(extends2).At(z),
								functions.InverseOnIdentity.At(b.TermAs[Set[point]]("fst(e₁)"), z),
								functions.InverseOnIdentity.At(b.TermAs[Set[point]]("fst(e₂)"), z)))
					}))

				// The vertices of the k-simplex, whose differences are the frame columns.
				vertices := a.Have(
					"each vertex e_i, i ≤ k, is a point of the k-simplex and a (k + 1)-vector",
					"∀i:num. i ≤ k ⇒ basis_vector(i) ∈ euclidean_simplex(k) ∧ vec⟨k + 1⟩(basis_vector(i))",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"a vertex of the k-simplex, whose index lies below k + 1",
							ByArith(
								below,
								euclidean_simplex.VertexInSimplex.At(k, i),
								vec_space.VecBasisVector.At(b.TermAs[Real]("&0"), b.TermAs[Real]("&1"), kPlus1, i)))
					}))
				columns := a.Have(
					"the two Jacobians at y agree on each difference of two vertices, "+
						"since the coordinate maps agree on the convex k-simplex holding y",
					"∀j:num. "+
						"    matrix_act⟨k + 1⟩(«Jacobian»(d, e₁, y), «column»(j)) = "+
						"    matrix_act⟨k + 1⟩(«Jacobian»(d, e₂, y), «column»(j))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						inCommon := b.Have(
							"y lies in the common part of the coordinate domains",
							"y ∈ «common»(d)",
							BySets(chart1[2], chart2[2]))
						top := b.TermAs[Nat]("«head»(j)")
						index := b.Have(
							"the head of the j-th column is a vertex",
							"«head»(j) ≤ k",
							ByArith())
						first := b.Have(
							"and so is its tail e₀",
							"0 ≤ k",
							ByArith())
						zero := b.TermAs[Nat]("0")
						b.Show(
							"the two Jacobians agree on e_top − e₀, both vertices of the convex simplex",
							By(
								agree,
								index,
								first,
								vertices.At(top),
								vertices.At(zero),
								open,
								inSimplex,
								inCommon,
								classOne,
								euclidean_simplex.SimplexConvex.At(k),
								At(
									vec_smooth.JacobianConvexLocal,
									kPlus1,
									dimM,
									common,
									b.TermAs[Set[point]]("euclidean_simplex(k)"),
									coordinates1,
									coordinates2,
									y,
									b.TermAs[point]("basis_vector(«head»(j))"),
									b.TermAs[point]("basis_vector(0)"))))
					}))
				frames := a.Have(
					"so the two Jacobians make the same vectors of the frame columns",
					"matrix_mul(k + 1, «Jacobian»(d, e₁, y), «frame») = "+
						"matrix_mul(k + 1, «Jacobian»(d, e₂, y), «frame»)",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						column := b.Have(
							"the j-th frame column is e_{j+1} − e₀ for j < k, and 0 = e₀ − e₀ past it",
							"transpose(«frame», j) = «column»(j)",
							Funext(),
							Simp(Fwd(matrix.TransposeDef), Fwd(vec_space.VecSubDef), Fwd(vec_space.BasisVectorDef)),
							ByArith())
						row := b.Have(
							"the two Jacobians make the same vector of it, row i included",
							"matrix_act⟨k + 1⟩(«Jacobian»(d, e₁, y), «column»(j), i) = "+
								"matrix_act⟨k + 1⟩(«Jacobian»(d, e₂, y), «column»(j), i)",
							columns.At(j).Rw(),
							Basic())
						b.Show(
							"entry (i, j) of each product is row i of the Jacobian against the j-th column",
							Simp(Fwd(matrix.MatrixMulDef), Fwd(column)),
							By(row, matrix.MatrixActDef))
					}))
				a.Show(
					"both pullbacks read ω in d at σ(y), on the vectors their Jacobians make of the frame",
					CalcEq(
						Leg(
							a.Term("ω(d, snd(d)(σ(y)), matrix_mul(k + 1, «Jacobian»(d, e₁, y), «frame»))"),
							"the pullback along e₁ reads ω in d",
							By(extends1, onM, chartD[0], inSimplex, chartD[1], At(reading, M, k, σ, e1, ω, d, y))),
						Leg(
							a.Term("ω(d, snd(d)(σ(y)), matrix_mul(k + 1, «Jacobian»(d, e₂, y), «frame»))"),
							"on the same vectors",
							frames.Rw()),
						FinalLeg(
							"as does the pullback along e₂",
							By(extends2, onM, chartD[0], inSimplex, chartD[1], At(reading, M, k, σ, e2, ω, d, y)))))
			})

			integral := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀k:num. " +
					"∀σ:((num → real) → A). " +
					"∀e₁ e₂:prod(set(num → real), (num → real) → A). " +
					"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{
					"smooth_simplex_extension(M, k, σ, e₁)",
					"smooth_simplex_extension(M, k, σ, e₂)",
					"manifold_form_on(M, k, ω)",
				},
				Conclusion: "«integral»(e₁) = «integral»(e₂)",
				Abbrev: Abbrev{
					{Name: "integrand", Text: "λe:prod(set(num → real), (num → real) → A). λx:(num → real). " +
						"    COND(vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k), " +
						"        «pulled back»(e, ω, simplex_affine_coordinates(k, x)), " +
						"        &0)"},
					{Name: "integral", Text: "λe:prod(set(num → real), (num → real) → A). " +
						"    vec_integral⟨k⟩(«integrand»(e))"},
				},
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				k *Expr[Nat],
				σ *Expr[simplexMap],
				e1, e2 *Expr[extensionPair],
				ω *Expr[form],
				extends1, extends2, onM Fact,
			) {
				integrands := a.Have(
					"the two integrands agree everywhere",
					"∀x:(num → real). «integrand»(e₁, x) = «integrand»(e₂, x)",
					Derive(func(b *Argument) {
						b.FixAs[point]("x")
						b.Cases(b.Term("vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k)"))
						b.When(
							"where the affine coordinates of x lie in the k-simplex the two pullbacks agree",
							func(c *Argument, inside Fact) {
								c.Show(
									"by the agreement of the pullbacks on the k-simplex",
									By(
										extends1,
										extends2,
										onM,
										inside,
										At(pointwise, M, k, σ, e1, e2, ω, c.TermAs[point]("simplex_affine_coordinates(k, x)"))))
							})
						b.Otherwise(
							"elsewhere both integrands are zero",
							func(c *Argument, outside Fact) {
								c.Show(
									"by their guard",
									By(outside))
							})
					}))
				a.Show(
					"so are the integrals",
					By(integrands, vec_integral.IntegralCongruence))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				k *Expr[Nat],
				σ *Expr[simplexMap],
				e *Expr[extensionPair],
				ω *Expr[form],
				smooth, extends, onM Fact,
			) {
				chosen, chosenExtends := a.ObtainChosen(
					"σ extends smoothly, so the integral reads it through an extension it chooses",
					"∃e:prod(set(num → real), (num → real) → A). smooth_simplex_extension(M, k, σ, e)",
					extends)
				a.Show(
					"on the smooth simplex σ the integral is the one through the chosen extension, which e gives too",
					Simp(Fwd(simplexIntegralDef), Fwd(smooth)),
					By(onM, extends, chosenExtends, At(integral, M, k, σ, e, chosen, ω)))
			})
		}),
})}

// SimplexFaceIntegral — the integral of a k-form ω over the i-th face of a
// smooth (k + 1)-simplex σ with smooth extension (U, ε) is the integral over the
// reduced k-simplex of the chart form of ε^*ω pulled back along the coface δⁱ:
// the face is σ read through δⁱ, extended by ε ∘ δⁱ on the preimage of U under δⁱ
// (PrecomposeExtension); the pullback of ω along ε ∘ δⁱ is the pullback along δⁱ
// of the pullback along ε, which the identity charts read as the Euclidean
// pullback along δⁱ.
var SimplexFaceIntegral = simplexFaceIntegralThm{family.Add(registry.ProofEntry{
	Name: "SimplexFaceIntegral",
	Key:  "prop_26266e38a2d11b33",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀σ:((num → real) → A). " +
			"∀e:prod(set(num → real), (num → real) → A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀i:num.",
		Hypotheses: []string{
			"σ ∈ smooth_singular_simplices(M, k + 1)",
			"smooth_simplex_extension(M, k + 1, σ, e)",
			"manifold_form_on(M, k, ω)",
		},
		Conclusion: "smooth_simplex_integral(M, k, ω, smooth_singular_set(M).d(k + 1, i, σ)) = " +
			"vec_integral⟨k⟩(λy:(num → real). " +
			"        COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
			"            vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», " +
			"                k, " +
			"                euclidean_coface(i), " +
			"                «chart form», " +
			"                simplex_affine_coordinates(k, y), " +
			"                «edge frame»(k)), " +
			"            &0))",
		Abbrev: Abbrev{
			{Name: "face domain", Text: "preimage_on(⋃euclidean_topology(k + 1), euclidean_coface(i), fst(e))"},
			{Name: "chart form", Text: "manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), " +
				"    M, " +
				"    k, " +
				"    snd(e), " +
				"    ω, " +
				"    (fst(e), identity_map))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		σ *Arrow[point, A],
		e *Expr[extensionPair],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smooth, extends, form Fact,
		i *Expr[Nat],
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		k1 := a.TermAs[Nat]("k + 1")
		coface := a.TermAs[pointMap]("euclidean_coface(i)")
		face := a.TermAs[simplexMap]("smooth_singular_set(M).d(k + 1, i, σ)")
		faceReading := a.Have(
			"the i-th face of σ is σ read through δⁱ, normalized off Δᵏ",
			"smooth_singular_set(M).d(k + 1, i, σ) = "+
				"normalize_on(euclidean_simplex(k), junk, σ ∘ euclidean_coface(i))",
			Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialFaceDef), Fwd(singular_set.SingularSetDef)),
			ByArith())
		linear := euclidean_simplex.CofaceLinear.At(i)
		continuity := a.Have(
			"δⁱ is continuous from ℝᵏ⁺¹ into ℝᵏ⁺²",
			"continuous_map(euclidean_topology(k + 1), euclidean_topology(k + 1 + 1), euclidean_coface(i))",
			ByArith(euclidean_simplex.CofaceContinuous.At(k, i)))
		carries := a.Have(
			"and carries Δᵏ into Δᵏ⁺¹",
			"∀t:(num → real). t ∈ euclidean_simplex(k) ⇒ euclidean_coface(i, t) ∈ euclidean_simplex(k + 1)",
			By(euclidean_simplex.CofaceSimplex))
		faceSmooth := a.Have(
			"so the face is a smooth k-simplex",
			"smooth_singular_set(M).d(k + 1, i, σ) ∈ smooth_singular_simplices(M, k)",
			By(faceReading, linear, continuity, carries, smooth, SmoothPrecompose.At(M, k, k1, coface, σ)))
		faceExtension := a.Have(
			"extended by ε ∘ δⁱ on the preimage of U",
			"smooth_simplex_extension(M, "+
				"    k, "+
				"    smooth_singular_set(M).d(k + 1, i, σ), "+
				"    («face domain», snd(e) ∘ euclidean_coface(i)))",
			By(
				faceReading,
				linear,
				continuity,
				carries,
				extends,
				PrecomposeExtension.At(M, k, k1, coface, σ, e)))
		facePair := a.TermAs[extensionPair]("(«face domain», snd(e) ∘ euclidean_coface(i))")
		reading := a.Have(
			"the face integrates through its extension ε ∘ δⁱ",
			"smooth_simplex_integral(M, k, ω, smooth_singular_set(M).d(k + 1, i, σ)) = "+
				"vec_integral⟨k⟩(λy:(num → real). "+
				"        COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), "+
				"            manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
				"                M, "+
				"                k, "+
				"                snd(e) ∘ euclidean_coface(i), "+
				"                ω, "+
				"                («face domain», identity_map), "+
				"                simplex_affine_coordinates(k, y), "+
				"                «edge frame»(k)), "+
				"            &0))",
			By(a.Simplified(
				GroupPremises(
					faceSmooth, faceExtension, form, SimplexIntegralExtension.At(M, k, face, facePair, ω)),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd))))
		ε := a.TermAs[simplexMap]("snd(e)")
		domain := a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1 + 1, fst(e))")
		faceDomain := a.TermAs[smooth_manifold.ManifoldOps[point]](
			"euclidean_open_manifold(k + 1, «face domain»)")
		W := a.TermAs[Set[point]]("«face domain»")
		faceOpen := a.Simplified(ExtensionDomainOpen.Read(faceExtension), Fwd(pairs.Fst))
		faceHolds := a.Simplified(ExtensionHoldsSimplex.Read(faceExtension), Fwd(pairs.Fst))
		into := a.Have(
			"δⁱ carries the face domain into U",
			"∀x:(num → real). x ∈ «face domain» ⇒ euclidean_coface(i, x) ∈ fst(e)",
			Simp(Fwd(functions.PreimageOnDef)),
			BySets())
		landing := a.Have(
			"δⁱ carries ℝᵏ⁺¹ into ℝᵏ⁺²",
			"∀u:(num → real). vec⟨k + 1⟩(u) ⇒ vec⟨k + 1 + 1⟩(euclidean_coface(i, u))",
			BySets(continuous.MapsInto.Read(continuity), euclidean_topology.EuclideanSpace))
		imageInto := a.Have(
			"as an image",
			"image(euclidean_coface(i), «face domain») ⊆ fst(e)",
			BySets())
		cofaceSmooth := a.Have(
			"so δⁱ, linear, is a smooth map of the face domain into U",
			"smooth_manifold_map(euclidean_open_manifold(k + 1, «face domain»), "+
				"    euclidean_open_manifold(k + 1 + 1, fst(e)), "+
				"    euclidean_coface(i))",
			By(
				faceOpen,
				ExtensionDomainOpen.Read(extends),
				linear,
				landing,
				imageInto,
				smooth_manifold.LinearEuclideanSmooth))
		β := a.Term("manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω)")
		pulledForm := a.Have(
			"ε^*ω is a k-form on the open manifold U",
			"manifold_form_on(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
				"    k, "+
				"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω))",
			By(ExtensionSmooth.Read(extends), form, At(differential_form.PullbackForm, domain, M, k, ε, ω)))
		compose := a.Have(
			"pulling ω back along ε ∘ δⁱ is pulling it back along ε, then along δⁱ",
			"manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
				"    euclidean_open_manifold(k + 1 + 1, fst(e)), "+
				"    k, "+
				"    euclidean_coface(i), "+
				"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω)) = "+
				"manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
				"    M, "+
				"    k, "+
				"    snd(e) ∘ euclidean_coface(i), "+
				"    ω)",
			By(
				cofaceSmooth,
				ExtensionSmooth.Read(extends),
				form,
				At(differential_form.PullbackCompose, faceDomain, domain, M, k, coface, ε, ω)))
		faceManifold := a.Conjuncts(
			a.Unfolded(cofaceSmooth, smooth_manifold.SmoothMapDef),
			"the face domain is a smooth manifold",
			"so is U",
			"δⁱ is continuous",
			"δⁱ is smooth in charts")
		faceRecord := a.Have(
			"the face domain has dimension k + 1 and the identity chart",
			"euclidean_open_manifold(k + 1, «face domain»).dim = k + 1 ∧ "+
				"euclidean_open_manifold(k + 1, «face domain»).atlas = {(«face domain», identity_map)}",
			By(smooth_manifold.EuclideanOpenManifoldDef.At(k1, W), smooth_manifold.EuclideanAtlasDef.At(W)))
		record := a.Have(
			"U has dimension k + 2 and the identity chart",
			"euclidean_open_manifold(k + 1 + 1, fst(e)).dim = k + 1 + 1 ∧ "+
				"euclidean_open_manifold(k + 1 + 1, fst(e)).atlas = {(fst(e), identity_map)}",
			By(
				smooth_manifold.EuclideanOpenManifoldDef.At(
					a.TermAs[Nat]("k + 1 + 1"), a.TermAs[Set[point]]("fst(e)")),
				smooth_manifold.EuclideanAtlasDef.At(a.TermAs[Set[point]]("fst(e)"))))
		faceChart := a.Have(
			"the identity chart of the face domain is compatible",
			"compatible_chart(euclidean_open_manifold(k + 1, «face domain»), («face domain», identity_map))",
			By(
				faceManifold[0],
				faceRecord,
				smooth_manifold.SmoothManifoldAtlas,
				set_basic.InInsert,
				smooth_manifold.AtlasMemberCompatible))
		chart := a.Have(
			"and so is that of U",
			"compatible_chart(euclidean_open_manifold(k + 1 + 1, fst(e)), (fst(e), identity_map))",
			By(
				faceManifold[1],
				record,
				smooth_manifold.SmoothManifoldAtlas,
				set_basic.InInsert,
				smooth_manifold.AtlasMemberCompatible))
		faceChartPair := a.TermAs[Prod[Set[point], pointMap]]("(«face domain», identity_map)")
		chartPair := a.TermAs[Prod[Set[point], pointMap]]("(fst(e), identity_map)")
		inverse := a.Have(
			"the inverse of the identity chart returns each point of the face domain, which δⁱ carries into U",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"y ∈ «face domain»",
				},
				Conclusion: "euclidean_coface(i, inverse_on(«face domain», identity_map, y)) ∈ fst(e)",
			},
			By(into, functions.InverseOnIdentity))
		image := a.Have(
			"the identity chart of the face domain covers it",
			"«face domain» ⊆ image(identity_map, «face domain»)",
			BySets(functions.IdentityApply.Inst[point]()))
		coordinate := a.Have(
			"so the identity charts read the pullback along δⁱ of ε^*ω "+
				"as the Euclidean pullback along the coordinate map of δⁱ",
			"normalize_on(«face domain», "+
				"    λP:(num → num → real). &0, "+
				"    manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
				"        euclidean_open_manifold(k + 1 + 1, fst(e)), "+
				"        k, "+
				"        euclidean_coface(i), "+
				"        manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω), "+
				"        («face domain», identity_map))) = "+
				"vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», "+
				"    k, "+
				"    identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map), "+
				"    «chart form»)",
			By(
				cofaceSmooth,
				pulledForm,
				faceChart,
				chart,
				faceRecord,
				record,
				pairs.Fst,
				pairs.Snd,
				image,
				inverse,
				At(
					differential_form.PullbackCoordinate,
					faceDomain,
					domain,
					k,
					coface,
					β,
					faceChartPair,
					chartPair,
					W)))
		agree := a.Have(
			"on the face domain the coordinate map of δⁱ is δⁱ",
			Statement{
				Binders: "∀x:(num → real).",
				Hypotheses: []string{
					"x ∈ «face domain»",
				},
				Conclusion: "(identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map))(x) = " +
					"euclidean_coface(i, x)",
			},
			By(functions.InverseOnIdentity, functions.ComposeApply, functions.IdentityApply))
		restrict := a.Have(
			"so, on the face domain, the Euclidean pullback along it is that along δⁱ",
			"normalize_on(«face domain», "+
				"    λP:(num → num → real). &0, "+
				"    vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», "+
				"        k, "+
				"        identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map), "+
				"        «chart form»)) = "+
				"vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», k, euclidean_coface(i), «chart form»)",
			By(
				faceOpen,
				set_order.SubsetRefl.At(W),
				agree,
				At(
					vec_form.PullbackRestrict,
					k1,
					a.TermAs[Nat]("k + 1 + 1"),
					k,
					W,
					W,
					a.Term("identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map)"),
					coface,
					a.Term("«chart form»"))))
		integrands := a.Have(
			"on the reduced k-simplex the two integrands agree",
			Statement{
				Binders: "∀y:(num → real).",
				Hypotheses: []string{
					"vec⟨k⟩(y)",
				},
				Conclusion: "COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
					"    manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), " +
					"        M, " +
					"        k, " +
					"        snd(e) ∘ euclidean_coface(i), " +
					"        ω, " +
					"        («face domain», identity_map), " +
					"        simplex_affine_coordinates(k, y), " +
					"        «edge frame»(k)), " +
					"    &0) = " +
					"COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
					"    vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», " +
					"        k, " +
					"        euclidean_coface(i), " +
					"        «chart form», " +
					"        simplex_affine_coordinates(k, y), " +
					"        «edge frame»(k)), " +
					"    &0)",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("y")
				vector := b.Assume()
				b.Cases(b.TermAs[Bool]("simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k)"))
				b.When(
					"inside the simplex A_k(y) lies in the face domain, where the readings agree",
					func(c *Argument, inside Fact) {
						inW := c.Have(
							"A_k(y) lies in the face domain",
							"simplex_affine_coordinates(k, y) ∈ «face domain»",
							BySets(inside, faceHolds))
						at := c.TermAs[point]("simplex_affine_coordinates(k, y)")
						zero := c.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")
						alongCoface := c.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
							"manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), " +
								"    euclidean_open_manifold(k + 1 + 1, fst(e)), " +
								"    k, " +
								"    euclidean_coface(i), " +
								"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω), " +
								"    («face domain», identity_map))")
						alongCoordinates := c.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
							"vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», " +
								"    k, " +
								"    identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map), " +
								"    «chart form»)")
						value := c.Have(
							"at A_k(y), by the composition and the two chart readings",
							"manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
								"    M, "+
								"    k, "+
								"    snd(e) ∘ euclidean_coface(i), "+
								"    ω, "+
								"    («face domain», identity_map), "+
								"    simplex_affine_coordinates(k, y), "+
								"    «edge frame»(k)) = "+
								"vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», "+
								"    k, "+
								"    euclidean_coface(i), "+
								"    «chart form», "+
								"    simplex_affine_coordinates(k, y), "+
								"    «edge frame»(k))",
							CalcEq(
								Leg(
									c.Term("manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), "+
										"    euclidean_open_manifold(k + 1 + 1, fst(e)), "+
										"    k, "+
										"    euclidean_coface(i), "+
										"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω), "+
										"    («face domain», identity_map), "+
										"    simplex_affine_coordinates(k, y), "+
										"    «edge frame»(k))"),
									"the pullback along ε ∘ δⁱ is that along δⁱ of ε^*ω",
									By(compose)),
								Leg(
									c.Term("vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», "+
										"    k, "+
										"    identity_map ∘ euclidean_coface(i) ∘ inverse_on(«face domain», identity_map), "+
										"    «chart form», "+
										"    simplex_affine_coordinates(k, y), "+
										"    «edge frame»(k))"),
									"which the identity charts read at A_k(y), a point of the face domain",
									By(inW, coordinate, functions.NormalizeOnIn.At(W, zero, alongCoface, at))),
								FinalLeg(
									"as the Euclidean pullback along δⁱ",
									By(inW, restrict, functions.NormalizeOnIn.At(W, zero, alongCoordinates, at)))))
						c.Show(
							"the integrands agree there",
							By(vector, inside, value))
					})
				b.Otherwise(
					"outside both are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"both zero",
							By(outside))
					})
			}))
		faceIntegrand := a.TermAs[Fun[point, Real]]("λy:(num → real). " +
			"    COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
			"        manifold_form_pullback(euclidean_open_manifold(k + 1, «face domain»), " +
			"            M, " +
			"            k, " +
			"            snd(e) ∘ euclidean_coface(i), " +
			"            ω, " +
			"            («face domain», identity_map), " +
			"            simplex_affine_coordinates(k, y), " +
			"            «edge frame»(k)), " +
			"        &0)")
		euclideanIntegrand := a.TermAs[Fun[point, Real]]("λy:(num → real). " +
			"    COND(vec⟨k⟩(y) ∧ simplex_affine_coordinates(k, y) ∈ euclidean_simplex(k), " +
			"        vec_form_pullback⟨k + 1, k + 1 + 1⟩(«face domain», " +
			"            k, " +
			"            euclidean_coface(i), " +
			"            «chart form», " +
			"            simplex_affine_coordinates(k, y), " +
			"            «edge frame»(k)), " +
			"        &0)")
		a.Show(
			"the face integral is the Euclidean one",
			By(reading, integrands, At(vec_integral.IntegralCongruence, k, faceIntegrand, euclideanIntegrand)))
	}),
})}

// SimplexStokes — the integral of dω over a smooth (k + 1)-simplex σ is the
// alternating sum of the integrals of ω over its faces. Read through a smooth
// extension (U, ε) of σ, dω integrates as d of the chart form α of ε^*ω over the
// reduced (k + 1)-simplex, pullback commuting with d, and each face as α pulled
// back along its coface (SimplexFaceIntegral); Stokes on the Euclidean simplex
// (simplex_integral.EuclideanSimplexStokes) relates the two.
var SimplexStokes = simplexStokesThm{family.Add(registry.ProofEntry{
	Name: "SimplexStokes",
	Key:  "prop_14163c27c836f890",
	Reading: "This is Stokes for smooth singular simplices, reduced to the Euclidean simplex " +
		"(simplex_integral.EuclideanSimplexStokes), not the no-boundary manifold Stokes theorem. " +
		"The simplex is closed and has corners, but its extension is smooth on an open neighbourhood.",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A). " +
				"∀k:num. " +
				"∀σ:((num → real) → A). " +
				"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"σ ∈ smooth_singular_simplices(M, k + 1)",
				"manifold_form_on(M, k, ω)",
			},
			Conclusion: "smooth_simplex_integral(M, k + 1, manifold_exterior_derivative(M, k, ω), σ) = " +
				"real_sum({i:num | i ≤ k + 1}, " +
				"    λi:num. (-&1)^i * smooth_simplex_integral(M, k, ω, smooth_singular_set(M).d(k + 1, i, σ)))",
		},
		func(
			a *Argument,
			manifold Fact,
			k *Expr[Nat],
			σ *Arrow[point, A],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			smooth, form Fact,
		) {
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			k1 := a.TermAs[Nat]("k + 1")
			given := a.Conjuncts(
				a.Unfolded(smooth, simplicesDef),
				"σ is a singular (k + 1)-simplex",
				"and extends smoothly")
			e, extends := a.UnpackAs[extensionPair](given[1], "e")
			domain := a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1 + 1, fst(e))")
			ε := a.TermAs[simplexMap]("snd(e)")
			chartPair := a.TermAs[Prod[Set[point], pointMap]]("(fst(e), identity_map)")
			derivative := a.Have(
				"dω is a (k + 1)-form",
				"manifold_form_on(M, k + 1, manifold_exterior_derivative(M, k, ω))",
				By(form, differential_form.ExteriorDerivativeForm.At(M, k, ω)))
			domainManifold := a.Conjuncts(
				a.Unfolded(ExtensionSmooth.Read(extends), smooth_manifold.SmoothMapDef),
				"U is a smooth manifold",
				"so is M",
				"ε is continuous",
				"ε is smooth in charts")
			record := a.Have(
				"U has dimension k + 2 and the identity chart",
				"euclidean_open_manifold(k + 1 + 1, fst(e)).dim = k + 1 + 1 ∧ "+
					"euclidean_open_manifold(k + 1 + 1, fst(e)).atlas = {(fst(e), identity_map)}",
				By(
					smooth_manifold.EuclideanOpenManifoldDef.At(
						a.TermAs[Nat]("k + 1 + 1"), a.TermAs[Set[point]]("fst(e)")),
					smooth_manifold.EuclideanAtlasDef.At(a.TermAs[Set[point]]("fst(e)"))))
			chart := a.Have(
				"whose identity chart is compatible",
				"compatible_chart(euclidean_open_manifold(k + 1 + 1, fst(e)), (fst(e), identity_map))",
				By(
					domainManifold[0],
					record,
					smooth_manifold.SmoothManifoldAtlas,
					set_basic.InInsert,
					smooth_manifold.AtlasMemberCompatible))
			chartImage := a.Have(
				"and covers U",
				"image(identity_map⟨A:num → real⟩, fst(e)) = fst(e)",
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.IdentityApply.Inst[point]())),
				BySets())
			chartForm := a.Have(
				"the chart form α of ε^*ω is a k-form on U",
				"vec_form_on⟨k + 1 + 1⟩(fst(e), "+
					"    k, "+
					"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"        M, "+
					"        k, "+
					"        snd(e), "+
					"        ω, "+
					"        (fst(e), identity_map)))",
				By(
					chartImage,
					a.Simplified(
						GroupPremises(
							ExtensionSmooth.Read(extends),
							form,
							chart,
							At(differential_form.PullbackChartForm, domain, M, k, ε, ω, chartPair)),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					record))
			chartDerivative := a.Have(
				"the identity chart reads d of ε^*ω as the Euclidean dα",
				"manifold_exterior_derivative(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"    k, "+
					"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω), "+
					"    (fst(e), identity_map)) = "+
					"vec_exterior_derivative⟨k + 1 + 1⟩(fst(e), "+
					"    k, "+
					"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"        M, "+
					"        k, "+
					"        snd(e), "+
					"        ω, "+
					"        (fst(e), identity_map)))",
				By(
					a.Simplified(
						At(
							differential_form.ExteriorDerivativeDef,
							domain,
							k,
							a.Term("manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω)"),
							chartPair),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd)),
					chart,
					record,
					chartImage))
			pulledDerivative := a.Have(
				"pulling dω back along ε is taking d of ε^*ω",
				"manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"    M, "+
					"    k + 1, "+
					"    snd(e), "+
					"    manifold_exterior_derivative(M, k, ω)) = "+
					"manifold_exterior_derivative(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"    k, "+
					"    manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), M, k, snd(e), ω))",
				By(
					ExtensionSmooth.Read(extends),
					form,
					At(differential_form.PullbackExteriorDerivative, domain, M, k, ε, ω)))
			left := a.Have(
				"so the integral of dω over σ is the integral of dα over the reduced (k + 1)-simplex",
				"smooth_simplex_integral(M, k + 1, manifold_exterior_derivative(M, k, ω), σ) = "+
					"vec_integral⟨k + 1⟩(λx:(num → real). "+
					"        COND(vec⟨k + 1⟩(x) ∧ simplex_affine_coordinates(k + 1, x) ∈ euclidean_simplex(k + 1), "+
					"            vec_exterior_derivative⟨k + 1 + 1⟩(fst(e), "+
					"                k, "+
					"                manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
					"                    M, "+
					"                    k, "+
					"                    snd(e), "+
					"                    ω, "+
					"                    (fst(e), identity_map)), "+
					"                simplex_affine_coordinates(k + 1, x), "+
					"                λi:num. λj:num. "+
					"                    COND(j < k + 1, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0)), "+
					"            &0))",
				By(
					pulledDerivative,
					chartDerivative,
					GroupPremises(
						manifold,
						smooth,
						extends,
						derivative,
						SimplexIntegralExtension.At(
							M,
							k1,
							σ,
							e,
							a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
								"manifold_exterior_derivative(M, k, ω)")))))
			stokes := At(simplex_integral.EuclideanSimplexStokes,
				k,
				a.TermAs[Set[point]]("fst(e)"),
				a.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
					"manifold_form_pullback(euclidean_open_manifold(k + 1 + 1, fst(e)), "+
						"    M, "+
						"    k, "+
						"    snd(e), "+
						"    ω, "+
						"    (fst(e), identity_map))"))
			a.Show(
				"Stokes on the Euclidean simplex for α, with each face read back on the manifold",
				By(
					left,
					GroupPremises(manifold, smooth, extends, form, At(SimplexFaceIntegral, M, k, σ, e, ω)),
					GroupPremises(
						ExtensionDomainOpen.Read(extends), ExtensionHoldsSimplex.Read(extends), chartForm, stokes)))
		}),
})}

// SimplexIntegralScale — integrating r times a form over a simplex is r times
// integrating the form. Pulling r·ω back along the chosen extension is r times
// pulling ω back, at every chart and point, so on a smooth simplex the
// integrand is r times ω's, and an integrand r times another, both cut off
// outside the reduced simplex, integrates to r times the other's integral
// (vec_integral.CutOffIntegralScale); off the smooth simplices both sides are
// zero.
var SimplexIntegralScale = simplexIntegralScaleThm{family.Add(registry.ProofEntry{
	Name: "SimplexIntegralScale",
	Key:  "prop_85838490e7d91b3",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀k:num. " +
				"∀r:real. " +
				"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
				"∀σ:((num → real) → A).",
			Conclusion: "smooth_simplex_integral(M, k, «r·ω», σ) = r * smooth_simplex_integral(M, k, ω, σ)",
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			r *Expr[Real],
			ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			σ *Expr[simplexMap],
		) {
			pullback := a.Have(
				"pulling r·ω back along any map is r times pulling ω back, at every chart and point",
				"∀E:manifold_ops(num → real). "+
					"∀e:((num → real) → A). "+
					"∀d:prod(set(num → real), (num → real) → num → real). "+
					"∀y:(num → real). "+
					"∀P:(num → num → real). "+
					"    manifold_form_pullback(E, M, k, e, «r·ω», d, y, P) = "+
					"    r * manifold_form_pullback(E, M, k, e, ω, d, y, P)",
				Simp(Fwd(differential_form.PullbackDef), Fwd(vec_form.PullbackDef)),
				ByArith())
			a.Cases(a.Term("σ ∈ smooth_singular_simplices(M, k)"))
			a.When(
				"on a smooth simplex σ both integrals read σ through the extension it chooses",
				func(c *Argument, inside Fact) {
					integrand := c.Have(
						"the integrand of r·ω is r times that of ω",
						"∀x:(num → real). «pulled back»(«chosen», «r·ω», x) = r * «pulled back»(«chosen», ω, x)",
						By(pullback))
					c.Show(
						"so the integral of r·ω over σ is r times that of ω",
						Simp(Fwd(simplexIntegralDef)),
						ByArith(vec_integral.CutOffIntegralScale, integrand, inside))
				})
			a.Otherwise(
				"off the smooth simplices both sides are zero",
				func(c *Argument, off Fact) {
					c.Show(
						"by the guard of the simplex integral",
						Simp(Fwd(simplexIntegralDef)),
						ByArith(off))
				})
		}),
})}

// SimplexIntegralAdd — integrating the sum of two k-forms over a simplex
// is the sum of their integrals. The extension the definition chooses for a
// smooth simplex σ does not depend on the form, and pulling α + β back along
// it adds the pullbacks of α and β at every chart and point, so the integrand
// of α + β is the sum of theirs. Each of these is continuous on the reduced
// simplex: the pullback of a form is a Euclidean form on the extension's open
// domain U, whose value on the tangent frame is smooth there, and read through
// the affine coordinates it is smooth on the open set those carry into U,
// which holds the reduced simplex. The integral over the reduced simplex adds
// on such integrands (simplex_integral.ReducedSimplexIntegralAdd, through euclidean_simplex.SimplexReading and
// simplex_integral.SimplexContinuousUniform). Off the smooth simplices all three integrals are
// zero.
var SimplexIntegralAdd = simplexIntegralAddThm{family.Add(registry.ProofEntry{
	Name: "SimplexIntegralAdd",
	Key:  "prop_85d1090c8d1d6e73",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀k:num. " +
				"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
				"∀σ:((num → real) → A).",
			Hypotheses: []string{
				"manifold_form_on(M, k, α)",
				"manifold_form_on(M, k, β)",
			},
			Conclusion: "smooth_simplex_integral(M, k, «α+β», σ) = " +
				"smooth_simplex_integral(M, k, α, σ) + smooth_simplex_integral(M, k, β, σ)",
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			k *Expr[Nat],
			α, β *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
			σ *Expr[simplexMap],
			formα, formβ Fact,
		) {
			type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			pullback := a.Have(
				"pulling α + β back along any map adds the pullbacks of α and β, at every chart and point",
				"∀E:manifold_ops(num → real). "+
					"∀e:((num → real) → A). "+
					"∀d:prod(set(num → real), (num → real) → num → real). "+
					"∀y:(num → real). "+
					"∀P:(num → num → real). "+
					"    manifold_form_pullback(E, M, k, e, «α+β», d, y, P) = "+
					"    manifold_form_pullback(E, M, k, e, α, d, y, P) + "+
					"    manifold_form_pullback(E, M, k, e, β, d, y, P)",
				Simp(Fwd(differential_form.PullbackDef), Fwd(vec_form.PullbackDef)),
				ByArith())
			integrals := a.Have(
				"over the reduced simplex the integral adds on integrands continuous there",
				Statement{
					Binders: "∀f g h:((num → real) → real).",
					Hypotheses: []string{
						"∀x:(num → real). f(x) = g(x) + h(x)",
						"continuous_map(subtopology(euclidean_topology(k), «reduced simplex»), real_topology, g)",
						"continuous_map(subtopology(euclidean_topology(k), «reduced simplex»), real_topology, h)",
					},
					Conclusion: "«simplex integral»(f) = «simplex integral»(g) + «simplex integral»(h)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[point, Real]]("f")
					g := b.FixAs[Fun[point, Real]]("g")
					h := b.FixAs[Fun[point, Real]]("h")
					given := b.Conjuncts(
						b.Assume(),
						"f is g + h",
						"g is continuous on the reduced simplex",
						"and so is h")
					one := b.TermAs[Real]("&1")
					simplex := b.Have(
						"the reduced simplex is the simplex of size 1",
						"«reduced simplex» = {x:num → real | vec⟨k⟩(x) ∧ (∀i:num. i < k ⇒ &0 ≤ x(i)) ∧ Σ_{i<k} x(i) ≤ &1}",
						BySets(euclidean_simplex.SimplexReading))
					b.Show(
						"g and h are bounded and uniformly continuous on the compact simplex, so the integral adds",
						Simp(Fwd(given[0]), Rev(euclidean_simplex.SimplexReading)),
						By(
							b.Simplified(given[1], Fwd(simplex)),
							b.Simplified(given[2], Fwd(simplex)),
							At(simplex_integral.SimplexContinuousUniform, k, one, g),
							At(simplex_integral.SimplexContinuousUniform, k, one, h),
							At(simplex_integral.ReducedSimplexIntegralAdd, k, one, g, h)))
				}))
			continuity := a.Have(
				"read through any extension of σ, the integrand of a k-form is continuous on the reduced simplex",
				Statement{
					Binders: "∀e:prod(set(num → real), (num → real) → A). " +
						"∀ψ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"smooth_simplex_extension(M, k, σ, e)",
						"manifold_form_on(M, k, ψ)",
					},
					Conclusion: "continuous_map(subtopology(euclidean_topology(k), «reduced simplex»), " +
						"    real_topology, " +
						"    λx:(num → real). «pulled back»(e, ψ, simplex_affine_coordinates(k, x)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[extensionPair]("e")
					ψ := b.FixAs[form]("ψ")
					given := b.Conjuncts(
						b.Assume(),
						"e extends σ",
						"ψ is a k-form")
					k1 := b.TermAs[Nat]("k + 1")
					U := b.TermAs[Set[point]]("fst(e)")
					domain := b.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, fst(e))")
					ε := b.TermAs[simplexMap]("snd(e)")
					chartPair := b.TermAs[Prod[Set[point], pointMap]]("(fst(e), identity_map)")
					affineK := b.TermAs[pointMap]("simplex_affine_coordinates(k)")
					spaceK := b.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(x)}")
					record := b.Have(
						"U has dimension k + 1 and the identity chart",
						"euclidean_open_manifold(k + 1, fst(e)).dim = k + 1 ∧ "+
							"euclidean_open_manifold(k + 1, fst(e)).atlas = {(fst(e), identity_map)}",
						By(smooth_manifold.EuclideanOpenManifoldDef.At(k1, U), smooth_manifold.EuclideanAtlasDef.At(U)))
					chart := b.Have(
						"whose identity chart is compatible",
						"compatible_chart(euclidean_open_manifold(k + 1, fst(e)), (fst(e), identity_map))",
						By(
							ExtensionDomainOpen.Read(given[0]),
							record,
							smooth_manifold.EuclideanOpenManifold.At(k1, U),
							smooth_manifold.SmoothManifoldAtlas,
							set_basic.InInsert,
							smooth_manifold.AtlasMemberCompatible))
					chartImage := b.Have(
						"and covers U",
						"image(identity_map⟨A:num → real⟩, fst(e)) = fst(e)",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.IdentityApply.Inst[point]())),
						BySets())
					chartForm := b.Have(
						"the chart form of the pullback of ψ is a k-form on U",
						"vec_form_on⟨k + 1⟩(fst(e), "+
							"    k, "+
							"    manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), "+
							"        M, "+
							"        k, "+
							"        snd(e), "+
							"        ψ, "+
							"        (fst(e), identity_map)))",
						By(
							chartImage,
							b.Simplified(
								GroupPremises(
									ExtensionSmooth.Read(given[0]),
									given[1],
									chart,
									At(differential_form.PullbackChartForm, domain, M, k, ε, ψ, chartPair)),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd)),
							record))
					η := b.TermAs[Fun2[point, Fun2[Nat, Nat, Real], Real]](
						"manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), " +
							"    M, " +
							"    k, " +
							"    snd(e), " +
							"    ψ, " +
							"    (fst(e), identity_map))")
					coefficient := b.Have(
						"its value on the tangent frame is smooth on U",
						"vec_smooth_on⟨k + 1⟩(fst(e), λz:(num → real). «pulled back»(e, ψ, z))",
						By(
							chartForm,
							At(vec_form.FormValueSmooth, k1, k, U, η, b.TermAs[Fun2[Nat, Nat, Real]]("«edge frame»(k)"))))
					coordinatesK := b.Conjuncts(
						At(euclidean_simplex.AffineCoordinatesSmooth, k),
						"the affine coordinates A_k are smooth on ℝᵏ",
						"with the tangent frame as Jacobian")
					continuityK := b.Have(
						"so A_k is continuous from ℝᵏ into ℝᵏ⁺¹",
						"continuous_map(euclidean_topology(k), euclidean_topology(k + 1), simplex_affine_coordinates(k))",
						By(
							coordinatesK[0],
							At(vec_smooth.VecSmoothMapContinuous, k, k1, spaceK, affineK),
							topological_space.SubtopologySelf.At(b.TermAs[Set[Set[point]]]("euclidean_topology(k)")),
							euclidean_topology.EuclideanSpace.At(k)))
					Y, YDef := b.LetAs[Set[point]](
						"Y", "preimage_on(⋃euclidean_topology(k), simplex_affine_coordinates(k), fst(e))")
					yOpen := b.Have(
						"Y, the points A_k carries into U, is open in ℝᵏ",
						"Y ∈ euclidean_topology(k)",
						By(
							Normalized,
							YDef,
							ExtensionDomainOpen.Read(given[0]),
							continuous.PreimageOpen.Read(continuityK).AsFact().At(U)))
					ySub := b.Have(
						"Y lies in ℝᵏ",
						"Y ⊆ {x:num → real | vec⟨k⟩(x)}",
						YDef.Rw(),
						Simp(Fwd(euclidean_topology.EuclideanSpace), Fwd(functions.PreimageOnDef)),
						BySets())
					ySmooth := b.Have(
						"A_k is smooth on Y",
						"vec_smooth_map_on⟨k, k + 1⟩(Y, simplex_affine_coordinates(k))",
						By(ySub, coordinatesK[0], At(vec_smooth.VecSmoothMapSubset, k, k1, spaceK, Y, affineK)))
					yInto := b.Have(
						"and carries Y into U",
						"∀x:(num → real). x ∈ Y ⇒ simplex_affine_coordinates(k, x) ∈ fst(e)",
						YDef.Rw(),
						Simp(Fwd(functions.PreimageOnDef)),
						BySets())
					simplexInY := b.Have(
						"the reduced simplex lies in Y",
						"«reduced simplex» ⊆ Y",
						YDef.Rw(),
						Simp(Fwd(functions.PreimageOnDef), Fwd(euclidean_topology.EuclideanSpace)),
						BySets(ExtensionHoldsSimplex.Read(given[0])))
					composite := b.Have(
						"read through A_k the value is smooth on Y",
						"vec_smooth_on⟨k⟩(Y, λx:(num → real). «pulled back»(e, ψ, simplex_affine_coordinates(k, x)))",
						By(
							yOpen,
							ExtensionDomainOpen.Read(given[0]),
							ySmooth,
							yInto,
							coefficient,
							At(vec_smooth.SmoothCompose,
								k,
								k1,
								Y,
								U,
								affineK,
								b.TermAs[Fun[point, Real]]("λz:(num → real). «pulled back»(e, ψ, z)"))))
					b.Show(
						"smooth on Y, it is continuous on the reduced simplex inside Y",
						By(simplexInY, composite, vec_smooth.SmoothSubset, vec_smooth.SmoothOnContinuous))
				}))
			a.Cases(a.Term("σ ∈ smooth_singular_simplices(M, k)"))
			a.When(
				"on a smooth simplex σ the three integrals read σ through the one extension it chooses",
				func(c *Argument, inside Fact) {
					chosen, extends := c.ObtainChosen(
						"σ extends smoothly, and the integrals read it through the extension it chooses",
						"∃e:prod(set(num → real), (num → real) → A). smooth_simplex_extension(M, k, σ, e)",
						c.Unfolded(inside, simplicesDef))
					integrand := c.Have(
						"the integrand of α + β is the sum of those of α and β",
						"∀x:(num → real). "+
							"    «pulled back»(«chosen», «α+β», x) = "+
							"    «pulled back»(«chosen», α, x) + «pulled back»(«chosen», β, x)",
						By(pullback))
					c.Show(
						"so the integral of α + β over σ is the sum of theirs",
						Simp(Fwd(simplexIntegralDef)),
						By(
							inside,
							integrand,
							GroupPremises(extends, formα, continuity.At(chosen, α)),
							GroupPremises(extends, formβ, continuity.At(chosen, β)),
							integrals))
				})
			a.Otherwise(
				"off the smooth simplices all three integrals are zero",
				func(c *Argument, off Fact) {
					c.Show(
						"by the guard of the simplex integral",
						Simp(Fwd(simplexIntegralDef)),
						ByArith(off))
				})
		}),
})}

// IntegrationCochain — integration of forms over smooth simplices is a
// cochain map from the de Rham complex to the smooth singular cochains. In
// each degree it is a module homomorphism: the forms and the cochains are
// modules, the integral of a form vanishes off the smooth simplices, and the
// simplex integral is additive (SimplexIntegralAdd) and homogeneous
// (SimplexIntegralScale) in the form. It commutes with the differentials: on
// a smooth simplex the integral of dω is the alternating sum of the integrals
// of ω over the faces, which is the coboundary (SimplexStokes), and off the
// smooth simplices both sides are zero.
var IntegrationCochain = integrationCochainThm{family.Add(registry.ProofEntry{
	Name: "IntegrationCochain",
	Key:  "prop_fe52f5741a134527",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A).",
			Conclusion: "cochain_map(real_ring, " +
				"    de_rham_complex(M), " +
				"    singular_cochain_complex_of(smooth_singular_set(M)), " +
				"    de_rham_integration_cochain(M))",
		},
		func(a *Argument, manifold Fact) {
			type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
			M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
			square := a.Have(
				"integrating dω is taking the coboundary of the integral of ω",
				Statement{
					Binders: "∀n:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
					Hypotheses: []string{
						"manifold_form_on(M, n, ω)",
					},
					Conclusion: "de_rham_integration_cochain(M, n + 1, manifold_exterior_derivative(M, n, ω)) = " +
						"singular_cochain_complex_of(smooth_singular_set(M)).d(n, de_rham_integration_cochain(M, n, ω))",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					ω := b.FixAs[form]("ω")
					formω := b.Assume()
					b.Show(
						"the two cochains agree on every (n + 1)-simplex",
						Funext(),
						Derive(func(c *Argument) {
							σ := c.FixAs[simplexMap]("σ")
							c.Cases(c.Term("σ ∈ smooth_singular_simplices(M, n + 1)"))
							c.When(
								"on a smooth simplex this is Stokes for the simplex",
								func(d *Argument, inside Fact) {
									d.Show(
										"the integral of dω over σ is the alternating sum over its faces",
										Simp(Fwd(IntegrationDef), Fwd(singular_cohomology.ComplexOfDef)),
										By(manifold, inside, formω, SimplexStokes.At(M, n, σ, ω)))
								})
							c.Otherwise(
								"off the smooth simplices both cochains are zero",
								func(d *Argument, _ Fact) {
									d.Show(
										"by the guards of the simplex integral and of the coboundary",
										Simp(
											Fwd(IntegrationDef),
											Fwd(simplexIntegralDef),
											Fwd(singular_cohomology.ComplexOfDef),
											Fwd(SingularSetDef)),
										Refl())
								})
						}))
				}))
			modules := a.Have(
				"in each degree the de Rham complex holds the module of forms",
				"∀n:num. complex_module(de_rham_complex(M), n) = manifold_form_module(M, n)",
				Simp(
					Fwd(differential_form.FormModulePointwise),
					Fwd(de_rham.ComplexDef),
					Fwd(module_record.ModuleOpsData.Ext),
					Fwd(chain_complex.ComplexModuleDef)),
				Basic())
			cochains := a.Have(
				"the smooth singular cochains form a cochain complex",
				"cochain_complex(real_ring, singular_cochain_complex_of(smooth_singular_set(M)))",
				By(SmoothSingularSimplicial.At(M), singular_cohomology.CochainComplex))
			homomorphism := a.Have(
				"in each degree integration is a module homomorphism",
				"∀n:num. "+
					"    module_homomorphism(real_ring, "+
					"        complex_module(de_rham_complex(M), n), "+
					"        complex_module(singular_cochain_complex_of(smooth_singular_set(M)), n), "+
					"        de_rham_integration_cochain(M, n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Show(
						"forms to cochains, additive and homogeneous",
						Simp(
							Fwd(singular_cohomology.CochainFunctionModule),
							Fwd(de_rham.ComplexDef),
							Fwd(module_homomorphism.ModuleHomomorphismDef),
							Fwd(chain_complex.ComplexModuleDef)),
						SplitConjAll(
							Case(
								"the n-forms are a module",
								By(
									manifold,
									modules.At(n),
									differential_form.FormModule,
									chain_complex.ComplexModuleDef,
									de_rham.ComplexDef)),
							Case(
								"so are the n-cochains",
								By(
									Normalized,
									cochain_complex.CochainModules.Read(cochains).At(n),
									singular_cohomology.CochainFunctionModule)),
							Case(
								"the integral of a form vanishes off the smooth simplices, so it is a cochain",
								Simp(Fwd(IntegrationDef), Fwd(simplexIntegralDef), Fwd(function_module.FunModuleDef)),
								BySets()),
							Case(
								"integration is additive in the form",
								Funext(),
								Derive(func(c *Argument) {
									u := c.FixAs[form]("u")
									v := c.FixAs[form]("v")
									forms := c.Assume()
									c.FixAs[simplexMap]("σ")
									c.Show(
										"the integral of u + v over each simplex is the sum of theirs",
										By(forms, At(SimplexIntegralAdd, M, n, u, v), function_module.FunAddDef, IntegrationDef))
								})),
							Case(
								"and homogeneous",
								Funext(),
								By(SimplexIntegralScale, function_module.FunSmulDef, IntegrationDef))))
				}))
			a.Show(
				"so integration commutes with the differentials in every degree",
				Simp(Fwd(cochain_complex.CochainMapDef)),
				By(square, homomorphism, singular_cohomology.ComplexOfDef, SingularSetDef))
		}),
})}

// IntegrationNaturality — integrating the pullback of a k-form ω along a smooth
// map f over a smooth simplex σ of M is integrating ω over f after σ. Off the
// smooth simplices both cochains vanish. On one, read σ through an extension
// e: f after e extends f after σ (SmoothExtensionCompose), the pullback of the
// pullback of ω along f to the domain of e is the pullback of ω along f after
// e (differential_form.PullbackCompose), and the simplex integral may be
// computed through any extension (SimplexIntegralExtension).
var IntegrationNaturality = integrationNaturalityThm{family.Add(registry.ProofEntry{
	Name: "IntegrationNaturality",
	Key:  "prop_dea41e606456605b",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀k:num. " +
			"∀ω:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)", "manifold_form_on(N, k, ω)"},
		Conclusion: "de_rham_integration_cochain(M, k, manifold_form_pullback(M, N, k, f, ω)) = " +
			"singular_cochain_pullback_of(smooth_singular_set(M), f, k, de_rham_integration_cochain(N, k, ω))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f *Arrow[A, B],
		k *Expr[Nat],
		ω *Expr[Fun3[Prod[Set[B], Fun2[B, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		smooth, form Fact,
	) {
		simplicial := a.Have(
			"f induces a map of the smooth singular sets",
			"simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(f))",
			By(smooth, SmoothSingularMap))
		pulledBack := a.Have(
			"the pullback of ω along f is a k-form on M",
			"manifold_form_on(M, k, manifold_form_pullback(M, N, k, f, ω))",
			By(smooth, form, differential_form.PullbackForm))
		pointwise := a.Have(
			"at each simplex the integral of the pullback is the pulled-back integral",
			"∀σ:((num → real) → A). "+
				"    smooth_simplex_integral(M, k, manifold_form_pullback(M, N, k, f, ω), σ) = "+
				"    COND(σ ∈ smooth_singular_simplices(M, k), "+
				"        smooth_simplex_integral(N, k, ω, singular_map(f, k, σ)), "+
				"        &0)",
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				b.Cases(b.Term("σ ∈ smooth_singular_simplices(M, k)"))
				b.When(
					"on a smooth simplex σ, read it through an extension e",
					func(c *Argument, inside Fact) {
						e, extends := c.ObtainAs[extensionPair](
							"a smooth simplex has a smooth extension e",
							"∃e:prod(set(num → real), (num → real) → A). smooth_simplex_extension(M, k, σ, e)",
							BySets(inside, simplicesDef))
						image := c.Have(
							"f after σ is a smooth simplex of N",
							"singular_map(f, k, σ) ∈ smooth_singular_simplices(N, k)",
							By(inside, At(simplicial_set.MapIn.Read(simplicial), k, σ)))
						composed := c.Have(
							"f after e extends it",
							"smooth_simplex_extension(N, k, singular_map(f, k, σ), (fst(e), f ∘ snd(e)))",
							By(smooth, extends, SmoothExtensionCompose))
						c.Show(
							"integrate both forms through the extension",
							CalcEq(
								Leg(
									c.Term("«coordinate integral»(fst(e), "+
										"    manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), "+
										"        M, "+
										"        k, "+
										"        snd(e), "+
										"        manifold_form_pullback(M, N, k, f, ω)))"),
									"the integral over σ through the extension e",
									By(
										inside,
										extends,
										pulledBack,
										At(
											SimplexIntegralExtension,
											M,
											k,
											σ,
											e,
											c.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
												"manifold_form_pullback(M, N, k, f, ω)")))),
								Leg(
									c.Term("«coordinate integral»(fst(e), "+
										"    manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), N, k, f ∘ snd(e), ω))"),
									"pulling back along f and then along e is pulling back along f after e",
									By(
										ExtensionSmooth.Read(extends),
										smooth,
										form,
										At(
											differential_form.PullbackCompose,
											c.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(k + 1, fst(e))"),
											M,
											N,
											k,
											c.TermAs[simplexMap]("snd(e)"),
											f,
											ω))),
								Leg(
									c.Term("smooth_simplex_integral(N, k, ω, singular_map(f, k, σ))"),
									"the integral over f after σ through the extension f after e",
									By(
										image,
										composed,
										form,
										At(
											SimplexIntegralExtension,
											N,
											k,
											c.TermAs[Fun[point, B]]("singular_map(f, k, σ)"),
											c.TermAs[Prod[Set[point], Fun[point, B]]]("(fst(e), f ∘ snd(e))"),
											ω),
										pairs.Fst,
										pairs.Snd)),
								FinalLeg(
									"σ is a smooth simplex",
									By(inside))))
					})
				b.Otherwise(
					"off the smooth simplices both sides are zero",
					func(c *Argument, _ Fact) {
						c.Show(
							"by the guard of the simplex integral",
							Simp(Fwd(simplexIntegralDef)),
							Refl())
					})
			}))
		a.Show(
			"so the two cochains agree",
			Funext(),
			Simp(Fwd(IntegrationDef), Fwd(singular_cohomology.PullbackOfDef), Fwd(SingularSetDef)),
			By(pointwise))
	}),
})}

// IntegrationRestriction — integrating the restriction of a k-form to an open
// set U, on the open submanifold U, is restricting its integration cochain to
// the smooth simplices inside U: restriction is pullback along the inclusion
// of U, integration is natural for that smooth map, the smooth simplices of U
// are those of the manifold inside U, and the inclusion moves none of them.
var IntegrationRestriction = integrationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "IntegrationRestriction",
	Key:  "prop_6abd9e77d12be83c",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, k, ω)",
			"U ∈ M.topology",
		},
		Conclusion: "de_rham_integration_cochain(open_submanifold(M, U), " +
			"    k, " +
			"    manifold_form_restrict(M, U, ω)) = " +
			"singular_cochain_restriction(singular_restricted_set(smooth_singular_set(M), U), " +
			"    k, " +
			"    de_rham_integration_cochain(M, k, ω))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		k *Expr[Nat],
		U *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		form, uOpen Fact,
	) {
		manifold := a.Have(
			"ω is a form on a smooth manifold",
			"smooth_manifold_on(M)",
			By(form, differential_form.FormOnDef))
		inclusion := a.Have(
			"the inclusion of the open submanifold U is smooth",
			"smooth_manifold_map(open_submanifold(M, U), M, identity_map)",
			By(manifold, uOpen, smooth_manifold.SmoothOpenInclusion))
		sub := a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, U)")
		id := a.TermAs[Fun[A, A]]("identity_map")
		fixed := a.Have(
			"the inclusion moves no smooth simplex",
			"∀σ:((num → real) → A). σ ∈ smooth_singular_simplices(M, k) ⇒ singular_map(identity_map, k, σ) = σ",
			Derive(func(b *Argument) {
				σ := b.FixAs[simplexMap]("σ")
				singular := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(simplicesDef)),
					"σ is a singular simplex",
					"σ extends smoothly")[0]
				b.Show(
					"the identity fixes a singular simplex",
					By(singular, singular_set.SingularMapIdentity.At(b.TermAs[Set[Set[A]]]("M.topology"), k, σ)))
			}))
		a.Show(
			"so integrating the restricted form over a smooth simplex inside U integrates ω over it",
			CalcEq(
				Leg(
					a.Term("singular_cochain_pullback_of(smooth_singular_set(open_submanifold(M, U)), "+
						"    identity_map, "+
						"    k, "+
						"    de_rham_integration_cochain(M, k, ω))"),
					"restriction to U is pullback along the inclusion, and integration is natural for it",
					By(
						form,
						uOpen,
						inclusion,
						differential_form.PullbackOpenInclusion.At(M, k, U, ω),
						IntegrationNaturality.At(sub, M, id, k, ω))),
				Leg(
					a.Term(
						"singular_cochain_pullback_of(singular_restricted_set(smooth_singular_set(M), U), "+
							"    identity_map, "+
							"    k, "+
							"    de_rham_integration_cochain(M, k, ω))"),
					"the smooth simplices of U are those of the manifold inside U",
					By(manifold, uOpen, OpenSubmanifoldSingularSet.At(M, U))),
				FinalLeg(
					"on a smooth simplex inside U, which the inclusion does not "+
						"move, the pullback is the value; elsewhere both are zero",
					Funext(),
					Simp(
						Fwd(singular_cohomology.PullbackOfDef),
						Fwd(singular_cohomology.RestrictionDef),
						Fwd(singular_set.RestrictedSetDef),
						Fwd(functions.NormalizeOnDef)),
					By(fixed))))
	}),
})}

// NestedIntegrationRestriction — for open sets U ⊆ V of a smooth manifold and a
// k-form ω on the open submanifold V, integrating the restriction of ω to U, on
// the open submanifold U, is restricting V's integration cochain of ω to the
// smooth simplices inside U: it is IntegrationRestriction on the open
// submanifold V, whose open submanifold U is the manifold's
// (smooth_manifold.NestedOpenSubmanifold), whose restriction of ω to U is the
// manifold's, and whose smooth simplices are the manifold's inside V, of which
// those inside U are the manifold's inside U.
var NestedIntegrationRestriction = nestedIntegrationRestrictionThm{family.Add(registry.ProofEntry{
	Name: "NestedIntegrationRestriction",
	Key:  "prop_ebbf4b7ed6d92fd0",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U V:set(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ⊆ V",
			"manifold_form_on(open_submanifold(M, V), k, ω)",
		},
		Conclusion: "de_rham_integration_cochain(open_submanifold(M, U), " +
			"    k, " +
			"    manifold_form_restrict(M, U, ω)) = " +
			"singular_cochain_restriction(singular_restricted_set(smooth_singular_set(M), U), " +
			"    k, " +
			"    de_rham_integration_cochain(open_submanifold(M, V), k, ω))",
	}, func(
		a *Argument,
		manifold Fact,
		k *Expr[Nat],
		U, V *Expr[Set[A]],
		ω *Expr[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]],
		uOpen, vOpen, inside, form Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		subOpen := a.Have(
			"U is open in the open submanifold V",
			"U ∈ open_submanifold(M, V).topology",
			Simp(Fwd(smooth_manifold.OpenSubmanifoldDef), smooth_manifold.ManifoldOpsData.Parts),
			By(
				manifold,
				smooth_manifold.SmoothManifoldTopology,
				vOpen,
				uOpen,
				inside,
				topological_space.OpenInOpenSubtopology.At(a.TermAs[Set[Set[A]]]("M.topology"), V, U)))
		nested := a.Have(
			"the open submanifold U of V is the open submanifold U of M",
			"open_submanifold(open_submanifold(M, V), U) = open_submanifold(M, U)",
			By(manifold, vOpen, inside, smooth_manifold.NestedOpenSubmanifold.At(M, U, V)))
		restriction := a.Have(
			"restricting ω to U on the manifold is restricting it on the open submanifold V",
			"manifold_form_restrict(M, U, ω) = manifold_form_restrict(open_submanifold(M, V), U, ω)",
			By(nested, differential_form.RestrictDef))
		twice := a.Have(
			"the smooth simplices inside V that lie inside U are those inside U",
			"singular_restricted_set(singular_restricted_set(smooth_singular_set(M), V), U) = "+
				"singular_restricted_set(smooth_singular_set(M), U)",
			Simp(Fwd(singular_set.RestrictedSetDef), Fwd(simplicial_set.SimplicialOpsData.Inj)),
			Funext(),
			BySets(inside))
		a.Show(
			"so the integral of ω restricted to U, on the open submanifold U of "+
				"V, is V's integral of ω restricted to its smooth simplices inside U",
			By(
				restriction,
				a.Simplified(
					GroupPremises(
						form,
						subOpen,
						IntegrationRestriction.At(
							a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, V)"),
							k,
							U,
							ω)),
					Fwd(nested),
					Fwd(GroupPremises(manifold, vOpen, OpenSubmanifoldSingularSet)),
					Fwd(twice))))
	}),
})}

// OpenSubmanifoldIntegrationCochain — integration on an open submanifold W is
// a cochain map from its de Rham complex into the cochains of the manifold's
// smooth simplices inside W: W is a smooth manifold, on which integration is
// a cochain map into its smooth cochains, and its smooth simplices are those
// of the manifold inside W.
var OpenSubmanifoldIntegrationCochain = openSubmanifoldIntegrationCochainThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldIntegrationCochain",
	Key:  "prop_5190ebb11543c650",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀W:set(A).",
		Hypotheses: []string{"W ∈ M.topology"},
		Conclusion: "cochain_map(real_ring, " +
			"    de_rham_complex(open_submanifold(M, W)), " +
			"    singular_cochain_complex_of(singular_restricted_set(smooth_singular_set(M), W)), " +
			"    λj:num. de_rham_integration_cochain(open_submanifold(M, W), j))",
	}, func(
		a *Argument,
		manifold Fact,
		W *Expr[Set[A]],
		open Fact,
	) {
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		a.Show(
			"integration on the smooth manifold W is a cochain map into its "+
				"smooth cochains, and its smooth simplices are the manifold's inside W",
			By(
				manifold,
				open,
				smooth_manifold.OpenSubmanifold.At(M, W),
				OpenSubmanifoldSingularSet.At(M, W),
				IntegrationCochain.At(a.TermAs[smooth_manifold.ManifoldOps[A]]("open_submanifold(M, W)"))))
	}),
})}

// WholeOpenSubmanifold — the open submanifold of a smooth manifold on the
// whole space has the manifold's smooth singular set, and in each degree
// integrates each form of the manifold to the manifold's cochain and each de
// Rham class to the manifold's integration class. Its smooth simplices are the
// manifold's inside ⋃M.topology (OpenSubmanifoldSingularSet), which are all of
// them, every simplex of M.topology lying in ⋃M.topology. Integrating on the
// open submanifold ⋃M.topology is IntegrationRestriction at U = ⋃M.topology:
// restricting a form to ⋃M.topology keeps it (RestrictionWhole), and
// restricting its integration cochain to the smooth simplices keeps the
// cochain, which vanishes off them. Two integrations that agree on the forms
// induce one map on the cohomology of the de Rham complex.
var WholeOpenSubmanifold = wholeOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "WholeOpenSubmanifold",
	Key:  "prop_de467b376e3fff16",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_singular_set(open_submanifold(M, ⋃M.topology)) = smooth_singular_set(M) ∧ " +
			"(∀k:num. " +
			"    (∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, ω) ⇒ " +
			"        de_rham_integration_cochain(open_submanifold(M, ⋃M.topology), k, ω) = " +
			"        de_rham_integration_cochain(M, k, ω)) ∧ " +
			"    (∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        c ∈ de_rham_cohomology_module(M, k).carrier ⇒ " +
			"        de_rham_integration_class(open_submanifold(M, ⋃M.topology), k, c) = " +
			"        de_rham_integration_class(M, k, c)))",
	}, func(
		a *Argument,
		manifold Fact,
	) {
		type form = Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]
		type cochain = Fun[simplexMap, Real]
		M := a.TermAs[smooth_manifold.ManifoldOps[A]]("M")
		whole := a.TermAs[Set[A]]("⋃M.topology")
		unionOpen := a.Have(
			"the whole space is open",
			"⋃M.topology ∈ M.topology",
			By(
				manifold,
				smooth_manifold.SmoothManifoldTopology,
				topological_space.SpaceOpen.At(a.TermAs[Set[Set[A]]]("M.topology"))))
		wholeRestricted := a.Have(
			"a smooth simplex is a singular one, so restricting "+
				"the smooth singular set to the whole space keeps it",
			"singular_restricted_set(smooth_singular_set(M), ⋃M.topology) = smooth_singular_set(M)",
			By(
				SmoothSimplexSingular,
				singular_cohomology.RestrictedSetWhole.At(
					a.TermAs[Set[Set[A]]]("M.topology"),
					a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("smooth_singular_set(M)"))))
		sameSet := a.Have(
			"and the open submanifold on ⋃M.topology, which restricts "+
				"the smooth singular set to ⋃M.topology, has the manifold's",
			"smooth_singular_set(open_submanifold(M, ⋃M.topology)) = smooth_singular_set(M)",
			By(manifold, unionOpen, wholeRestricted, OpenSubmanifoldSingularSet.At(M, whole)))
		cochains := a.Have(
			"the open submanifold integrates each form of the manifold as the manifold does",
			Statement{
				Binders:    "∀k:num. ∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{"manifold_form_on(M, k, ω)"},
				Conclusion: "de_rham_integration_cochain(open_submanifold(M, ⋃M.topology), k, ω) = " +
					"de_rham_integration_cochain(M, k, ω)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				ω := b.FixAs[form]("ω")
				onManifold := b.Assume()
				supported := b.Have(
					"the integration cochain of ω vanishes off the "+
						"smooth simplices, so restricting it to them keeps it",
					"singular_cochain_restriction(smooth_singular_set(M), k, de_rham_integration_cochain(M, k, ω)) = "+
						"de_rham_integration_cochain(M, k, ω)",
					Simp(
						Fwd(singular_cohomology.RestrictionDef),
						Fwd(SingularSetDef),
						Fwd(IntegrationDef),
						Fwd(simplexIntegralDef),
						Fwd(functions.NormalizeOnDef)),
					Basic())
				b.Show(
					"restricting ω and its integration cochain to the whole manifold leaves both unchanged",
					By(
						Normalized,
						onManifold,
						unionOpen,
						differential_form.RestrictionWhole.At(M, k, ω),
						wholeRestricted,
						supported,
						IntegrationRestriction.At(M, k, whole, ω)))
			}))
		complex := a.Have(
			"the de Rham complex is a cochain complex",
			"cochain_complex(real_ring, de_rham_complex(M))",
			By(manifold, de_rham.Complex.At(M)))
		classes := a.Have(
			"so its integration class of a de Rham class is the manifold's",
			Statement{
				Binders: "∀k:num. " +
					"∀c:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
				Hypotheses: []string{"c ∈ de_rham_cohomology_module(M, k).carrier"},
				Conclusion: "de_rham_integration_class(open_submanifold(M, ⋃M.topology), k, c) = " +
					"de_rham_integration_class(M, k, c)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				c := b.FixAs[Set[form]]("c")
				inModule := b.Assume()
				isClass := b.Have(
					"c is a class of the de Rham complex",
					"c ∈ cohomology(de_rham_complex(M), k)",
					By(
						inModule,
						de_rham.CohomologyModuleDef.At(M, k),
						cochain_complex.CohomologyClassCarrier.At(
							b.TermAs[chain_complex.ComplexOps[Real, form]]("de_rham_complex(M)"), k)))
				b.Show(
					"the two integrations agree on the forms, the terms "+
						"of the complex, so induce one map on its cohomology",
					By(
						sameSet,
						cochains,
						de_rham.ComplexDef,
						isClass,
						IntegrationClassDef,
						cochain_complex.CohomologyMapCongruence.Read(complex).At(
							b.TermAs[chain_complex.ComplexOps[Real, cochain]](
								"singular_cochain_complex_of(smooth_singular_set(M))"),
							b.TermAs[Fun2[Nat, form, cochain]]("de_rham_integration_cochain(M)"),
							b.TermAs[Fun2[Nat, form, cochain]](
								"de_rham_integration_cochain(open_submanifold(M, ⋃M.topology))"),
							k, c)))
			}))
		a.Show(
			"the smooth singular set, the integration of forms and the integration of classes",
			By(sameSet, cochains, classes))
	}),
})}

// FunctionFormIntegral — integrating a function, read as a 0-form, over the
// smooth 0-simplices is evaluating it at their vertices: the integral over a
// point is the value at its vertex of the form pulled back along the extension
// e of the simplex, the 0-form of s ∘ e
// (differential_form.PullbackFunctionForm), which the identity chart of the
// domain of e reads at the vertex e₀ = basis_vector(0) as s(e(e₀)) = s(σ(e₀))
// (differential_form.FunctionFormInChart). No hypothesis is needed, on M or
// s: off the smooth 0-simplices both sides are zero; on one, its extension is a
// smooth map into M, which makes M a manifold whose charts cover it, and a
// 0-form reads s only through inverse charts, whatever s is.
var FunctionFormIntegral = functionFormIntegralThm{family.Add(registry.ProofEntry{
	Name: "FunctionFormIntegral",
	Key:  "prop_43c96bfd16f58c67",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). ∀s:(A → real).",
		Conclusion: "de_rham_integration_cochain(M, 0, manifold_function_form(M, s)) = " +
			"λσ:((num → real) → A). COND(σ ∈ smooth_singular_simplices(M, 0), s(σ(basis_vector(0))), &0)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			vertex := ctx.Lemma(Statement{
				Binders:    "∀M:manifold_ops(A). ∀s:(A → real). ∀σ:((num → real) → A).",
				Hypotheses: []string{"σ ∈ smooth_singular_simplices(M, 0)"},
				Conclusion: "smooth_simplex_integral(M, 0, manifold_function_form(M, s), σ) = " +
					"s(σ(basis_vector(0)))",
				Abbrev: Abbrev{
					{Name: "point pullback", Text: "λe:prod(set(num → real), (num → real) → A). λx:(num → real). " +
						"    manifold_form_pullback(euclidean_open_manifold(0 + 1, fst(e)), " +
						"        M, " +
						"        0, " +
						"        snd(e), " +
						"        manifold_function_form(M, s), " +
						"        (fst(e), identity_map), " +
						"        x, " +
						"        «edge frame»(0))"},
				},
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				s *Expr[Fun[A, Real]],
				σ *Expr[simplexMap],
				smooth Fact,
			) {
				// The integral over σ is defined through a smooth extension of σ
				// that it chooses: name it e.
				_, extension := a.LetAs[extensionPair](
					"e",
					"εe:prod(set(num → real), (num → real) → A). smooth_simplex_extension(M, 0, σ, e)")
				extends := a.Conjuncts(
					a.Unfolded(smooth, simplicesDef),
					"σ is a singular simplex",
					"σ extends smoothly")[1]
				chosen := a.Have(
					"e is a smooth extension of σ",
					"smooth_simplex_extension(M, 0, σ, e)",
					By(extension, extends))
				mapParts := a.Conjuncts(
					a.Unfolded(ExtensionSmooth.Read(chosen), smooth_manifold.SmoothMapDef),
					"the domain of e is a smooth manifold",
					"the target is a smooth manifold",
					"e is continuous",
					"e is smooth in charts")

				// The vertex e₀ = basis_vector(0) is the point of the 0-simplex,
				// and the image of the origin of ℝ⁰ under the affine coordinates.
				e0 := a.TermAs[Fun[Nat, Real]]("basis_vector(0)")
				vertexIn := a.Have(
					"the vertex e₀ is the point of the 0-simplex: a "+
						"vector of ℝ¹ whose one coordinate, at index 0, is 1",
					"basis_vector(0) ∈ euclidean_simplex(0)",
					Simp(Fwd(euclidean_simplex.EuclideanSimplexDef), Fwd(vec_space.BasisVectorDef)),
					ByArith(
						vec_space.VecDef,
						real_sum.BelowClauses.At(a.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, &1, &0)"))))
				coordinates := a.Have(
					"the affine coordinates of the origin of ℝ⁰ are the vertex e₀",
					"simplex_affine_coordinates(0, vec_zero) = basis_vector(0)",
					Simp(
						Fwd(euclidean_simplex.AffineCoordinatesDef),
						Fwd(vec_space.VecZeroDef),
						Fwd(real_sum.BelowClauses),
						Fwd(vec_space.BasisVectorDef)),
					ByArith())

				// The domain of e, an open set of ℝ¹ with its Euclidean atlas, and
				// its identity chart, at which the integral reads the pulled-back
				// form: a compatible chart, which fixes the vertex.
				domain := a.TermAs[smooth_manifold.ManifoldOps[point]]("euclidean_open_manifold(0 + 1, fst(e))")
				inDomain := a.Have(
					"the vertex lies in the domain of e",
					"basis_vector(0) ∈ fst(e)",
					BySets(vertexIn, ExtensionHoldsSimplex.Read(chosen)))
				identityChart := a.Have(
					"the identity on the domain of e is the chart of its Euclidean atlas",
					"(fst(e), identity_map) ∈ euclidean_open_manifold(0 + 1, fst(e)).atlas",
					Simp(
						Fwd(smooth_manifold.EuclideanOpenManifoldDef),
						smooth_manifold.ManifoldOpsData.Parts,
						Fwd(smooth_manifold.EuclideanAtlasDef)),
					BySets())
				identityCompatible := a.Have(
					"so it is a compatible chart",
					"compatible_chart(euclidean_open_manifold(0 + 1, fst(e)), (fst(e), identity_map))",
					By(
						mapParts[0],
						smooth_manifold.SmoothManifoldAtlas,
						identityChart,
						smooth_manifold.AtlasMemberCompatible))

				a.Show(
					"the integral over the point σ is the value of s at its vertex",
					CalcEq(
						Leg(
							a.Term("vec_integral⟨0⟩(λx:(num → real). "+
								"        COND(vec⟨0⟩(x) ∧ simplex_affine_coordinates(0, x) ∈ euclidean_simplex(0), "+
								"            «point pullback»(e, simplex_affine_coordinates(0, x)), "+
								"            &0))"),
							"on the smooth simplex σ the integral is the integral over ℝ⁰ of the function pulled back along e",
							By(
								smooth,
								extension,
								simplexIntegralDef.At(
									M,
									a.TermAs[Nat]("0"),
									a.TermAs[Fun3[Prod[Set[A], Fun2[A, Nat, Real]], Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
										"manifold_function_form(M, s)"),
									σ))),
						Leg(
							a.Term("COND(vec⟨0⟩(vec_zero) ∧ simplex_affine_coordinates(0, vec_zero) ∈ euclidean_simplex(0), "+
								"    «point pullback»(e, simplex_affine_coordinates(0, vec_zero)), "+
								"    &0)"),
							"the integral over ℝ⁰ is evaluation at the origin",
							Simp(Fwd(vec_integral.VecIntegralDef))),
						Leg(
							a.Term("«point pullback»(e, basis_vector(0))"),
							"the origin is a vector of ℝ⁰, and its affine coordinates are e₀, the point of the 0-simplex",
							By(vec_space.VecDef, vec_space.VecZeroDef, coordinates, vertexIn)),
						Leg(
							a.Term("manifold_function_form(euclidean_open_manifold(0 + 1, fst(e)), "+
								"    s ∘ snd(e), "+
								"    (fst(e), identity_map), "+
								"    basis_vector(0), "+
								"    «edge frame»(0))"),
							"pulled back along e, which carries its domain into the manifold, whose "+
								"charts form a smooth atlas, the 0-form of s is the 0-form of s ∘ e",
							By(
								mapParts[1],
								smooth_manifold.SmoothManifoldAtlas,
								continuous.MapsInto.Read(mapParts[2]),
								differential_form.PullbackFunctionForm.At(
									domain,
									M,
									a.TermAs[simplexMap]("snd(e)"),
									s))),
						FinalLeg(
							"the identity chart is compatible and holds e₀, which it fixes, so it "+
								"reads the 0-form of s ∘ e at e₀ as s(e(e₀)), and e agrees with σ at e₀",
							By(
								identityCompatible,
								inDomain,
								At(functions.IdentityApply, e0),
								differential_form.FunctionFormInChart.At(
									domain,
									a.TermAs[Fun[Fun[Nat, Real], Real]]("s ∘ snd(e)"),
									a.TermAs[Prod[Set[Fun[Nat, Real]], Fun2[Fun[Nat, Real], Nat, Real]]](
										"(fst(e), identity_map)"),
									e0,
									a.TermAs[Fun2[Nat, Nat, Real]]("«edge frame»(0)")),
								pairs.Fst,
								pairs.Snd,
								functions.ComposeApply,
								vertexIn,
								ExtensionAgrees.Read(chosen).At(e0)))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				s *Expr[Fun[A, Real]],
			) {
				a.Show(
					"the integration cochain is the simplex integral, "+
						"which we compare with the vertex values at each σ",
					Unfold(IntegrationDef),
					Funext(),
					Derive(func(b *Argument) {
						σ := b.FixAs[simplexMap]("σ")
						b.Cases(b.Term("σ ∈ smooth_singular_simplices(M, 0)"))
						b.When(
							"on a smooth 0-simplex both sides are the value of s at its vertex",
							func(c *Argument, smooth Fact) {
								c.Show(
									"on σ the integral is s at its vertex",
									By(smooth, At(vertex, M, s, σ)))
							})
						b.Otherwise(
							"off the smooth 0-simplices both sides are zero",
							func(c *Argument, other Fact) {
								c.Show(
									"the simplex integral is defined to be zero off the smooth simplices",
									Simp(Fwd(simplexIntegralDef)),
									By(other))
							})
					}))
			})
		}),
})}
