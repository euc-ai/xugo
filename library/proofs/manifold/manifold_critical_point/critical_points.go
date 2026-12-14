// Criticality is independent of active charts, while regular values may have empty fibers.

package manifold_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/basis"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_critical_point"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CriticalPointCoordinate — a point is critical for a smooth map between
// manifolds exactly when its coordinate differential in a chosen active
// chart pair (c, d) misses a vector. Criticality asks for some active pair
// (b, e) whose differential misses one. Near the point the coordinate map
// Q of (c, d) agrees with the composite of the source chart change F from
// c to b, the coordinate map G of (b, e) and the target chart change H from
// e to d, so by the chain rule and uniqueness of the derivative its
// Jacobian action is the composite of theirs. The Jacobian action of H has
// a left inverse, the action of the change back from d to e, so a vector G
// misses, carried through H, is one Q misses; conversely (c, d) is itself
// a witness.
var CriticalPointCoordinate = criticalPointCoordinateThm{family.Add(registry.ProofEntry{
	Name: "CriticalPointCoordinate",
	Key:  "prop_fb412bcf5dcf3b67",
	Reading: "Both chart memberships are essential. A source chart need not map wholly into the " +
		"target chart; the differential comparison takes place near x inside the target-chart preimage.",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀x:A. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
			"x ∈ fst(c)",
			"f(x) ∈ fst(d)",
		},
		Conclusion: "manifold_critical_point(M, N, f, x) ⇔ " +
			"vec_critical_point⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), snd(c)(x))",
		Abbrev: Abbrev{
			{Name: "Jacobian action", Text: "λn:num. " +
				"λm:num. " +
				"λF:((num → real) → num → real). " +
				"λp:(num → real). " +
				"    matrix_act⟨n⟩(real_add, real_mul, vec_jacobian_matrix⟨n, m⟩(F, p))"},
			{Name: "common chart patch", Text: "λc:prod(set(A), A → num → real). " +
				"λb:prod(set(A), A → num → real). " +
				"λd:prod(set(B), B → num → real). " +
				"λe:prod(set(B), B → num → real). " +
				"λf:(A → B). " +
				"    fst(b) ∩ «chartPreimage»(c, f, fst(d) ∩ fst(e))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type vectorMap = Fun2[point, Nat, Real]
			type sourceChart = Prod[Set[A], Fun2[A, Nat, Real]]
			type targetChart = Prod[Set[B], Fun2[B, Nat, Real]]

			chartPreimageOpen := ctx.Lemma(Statement{
				Binders: "∀n:num. " +
					"∀T:set(set(A)). " +
					"∀S:set(set(B)). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀f:(A → B). " +
					"∀E:set(B).",
				Hypotheses: []string{"continuous_map(T, S, f)", "manifold_chart⟨n⟩(T, c)", "E ∈ S"},
				Conclusion: "«chartPreimage»(c, f, E) ∈ T",
			}, func(a *Argument, n *Expr[Nat], T *Expr[Set[Set[A]]], S *Expr[Set[Set[B]]], c *Expr[sourceChart],
				f *Arrow[A, B], E *Expr[Set[B]], continuousF, chart, openE Fact) {
				properties := a.Unfolded(chart, smooth_manifold.ChartDef)
				topology := a.Have(
					"The source carries a topology",
					"is_topology(T)",
					By(properties))
				openChart := a.Have(
					"The chart domain is open",
					"fst(c) ∈ T",
					By(properties))
				domain := a.TermAs[Set[A]]("fst(c)")
				preimage := a.TermAs[Set[A]]("preimage_on(⋃T, f, E)")
				subset := a.Have(
					"The chart domain lies in the carrier",
					"fst(c) ⊆ ⋃T",
					By(openChart, set_order.MemberSubsetUnions.At(T, domain)))
				openPreimage := a.Have(
					"The preimage of the target open set is open in the source",
					"preimage_on(⋃T, f, E) ∈ T",
					By(continuous.PreimageOpen.Read(continuousF).At(proof.MemberOf(E, openE))))
				openIntersection := a.Have(
					"Intersect the preimage with the chart domain",
					"fst(c) ∩ preimage_on(⋃T, f, E) ∈ T",
					By(topological_space.InterOpen.Read(topology).At(
						proof.MemberOf(domain, openChart),
						proof.MemberOf(preimage, openPreimage))))
				equivalent := a.Have(
					"The chart restriction already lies inside the carrier",
					"fst(c) ∩ preimage_on(⋃T, f, E) = «chartPreimage»(c, f, E)",
					Unfold(functions.PreimageOnDef),
					BySets(subset))
				a.Show(
					"The chart preimage is the intersection of the two open sets",
					By(openIntersection, equivalent))
			})
			coordinateDerivative := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀N:manifold_ops(B). " +
					"∀f:(A → B). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀d:prod(set(B), B → num → real). " +
					"∀z:A.",
				Hypotheses: []string{
					"smooth_manifold_map(M, N, f)",
					"compatible_chart(M, c)",
					"compatible_chart(N, d)",
					"z ∈ fst(c)",
					"f(z) ∈ fst(d)",
				},
				Conclusion: "vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), " +
					"    snd(c, z), " +
					"    «Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, z)))",
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				N *Expr[smooth_manifold.ManifoldOps[B]],
				f *Arrow[A, B],
				c *Expr[sourceChart],
				d *Expr[targetChart],
				z *Expr[A],
				smoothMap, sourceCompatible, targetCompatible, inC, inD Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				m := a.TermAs[Nat]("N.dim")
				coordinates := a.Conjuncts(
					GroupPremises(
						smoothMap,
						sourceCompatible,
						targetCompatible,
						smooth_manifold.CoordinateMapSmooth.At(M, N, f, c, d)),
					"The coordinate domain is open",
					"The coordinate map is smooth on it")
				preimage := a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d))")
				zInPreimage := a.Have(
					"The point lies in the chart preimage",
					"z ∈ «chartPreimage»(c, f, fst(d))",
					BySets(inC, inD))
				inCoordinates := a.Have(
					"Its coordinates lie in the coordinate domain",
					"snd(c, z) ∈ «map domain»(c, d, f)",
					By(zInPreimage, set_image.FunInImage.At(a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), preimage, z)))
				domain := a.TermAs[Set[point]]("«map domain»(c, d, f)")
				coordinateMap := a.TermAs[vectorMap]("«coordinate map»(c, d, f)")
				a.Show(
					"The smooth coordinate map is of class C¹ on its open "+
						"domain, where its Jacobian acts as its derivative",
					By(
						coordinates[0],
						coordinates[1],
						inCoordinates,
						At(vec_smooth.VecSmoothMapClassOne, n, m, domain, coordinateMap),
						At(vec_smooth.JacobianDerivative, n, m, domain, coordinateMap, a.TermAs[point]("snd(c, z)"))))
			})

			localCompositeDerivative := ctx.Lemma(Statement{
				Binders: "∀n m k:num. " +
					"∀U:set(num → real). " +
					"∀F G H L K:((num → real) → num → real). " +
					"∀p q:(num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"p ∈ U",
					"∀u:(num → real). u ∈ U ⇒ vec⟨m⟩(F(u))",
					"∀u:(num → real). u ∈ U ⇒ H(u) = G(F(u))",
					"vec_derivative_at⟨n, m⟩(F, p, L)",
					"F(p) = q",
					"vec_derivative_at⟨m, k⟩(G, q, K)",
				},
				Conclusion: "vec_derivative_at⟨n, k⟩(H, p, K ∘ L)",
			}, func(
				a *Argument,
				n, m, k *Expr[Nat],
				U *Expr[Set[point]],
				F *VecFun[Real, DimN, DimM],
				G *VecFun[Real, DimM, DimK],
				H *VecFun[Real, DimN, DimK],
				L *VecFun[Real, DimN, DimM],
				K *VecFun[Real, DimM, DimK],
				p *Vec[Real, DimN],
				q *Vec[Real, DimM],
				openU, inU, values, agreement, derivativeF, image, derivativeG Fact,
			) {
				r, ball := a.ObtainAs[Real](
					"Choose a ball inside the open set",
					"∃r:real. &0 < r ∧ (∀u:(num → real). vec⟨n⟩(u) ∧ ‖u - p‖_n < r ⇒ u ∈ U)",
					By(openU, inU, euclidean_topology.OpenIffNorm.At(n, U)),
					Named("r"))
				radius := a.Conjuncts(
					ball,
					"The radius is positive",
					"The ball lies in the open set")
				ballValues := a.Have(
					"The inner map takes the ball to target vectors",
					"∀u:(num → real). vec⟨n⟩(u) ∧ ‖u - p‖_n < r ⇒ vec⟨m⟩(F(u))",
					Derive(func(b *Argument) {
						u := b.FixAs[point]("u")
						near := b.Assume()
						b.Show(
							"Use the range condition on the open set",
							By(near, radius[1].At(u), values.At(u)))
					}))
				ballAgreement := a.Have(
					"The given map agrees with the composition on the ball",
					"∀u:(num → real). vec⟨n⟩(u) ∧ ‖u - p‖_n < r ⇒ H(u) = (G ∘ F)(u)",
					Derive(func(b *Argument) {
						u := b.FixAs[point]("u")
						near := b.Assume()
						b.Show(
							"Read the composition at the point",
							By(near, radius[1].At(u), agreement.At(u), functions.ComposeApply.At(G, F)))
					}))
				composed := a.VecFunAs[Real, DimN, DimK]("G ∘ F")
				composedDerivative := a.VecFunAs[Real, DimN, DimK]("K ∘ L")
				outerAtImage := a.Simplified(derivativeG, Rev(image))
				derivative := a.Have(
					"The chain rule differentiates the composition",
					"vec_derivative_at⟨n, k⟩(G ∘ F, p, K ∘ L)",
					By(
						derivativeF,
						outerAtImage,
						radius[0],
						ballValues,
						vec_derivative.VecDerivativeChain.At(F, G, L, K, p, r)))
				a.Show(
					"Local agreement gives the same derivative",
					By(
						radius[0],
						ballAgreement,
						derivative,
						vec_derivative.VecDerivativeLocal.At(H, composed, composedDerivative, p, r)))
			})
			// factorsThroughWitness — at a point of two active chart pairs the
			// selected coordinate map Q agrees, near the point, with the chart
			// change F to the witnessing source chart, the witnessing coordinate
			// map G, and the chart change H back to the selected target chart; the
			// chain rule and local agreement give its derivative as the composite,
			// and uniqueness of the derivative makes the selected Jacobian action
			// that composite. A chart change is the coordinate map of the identity,
			// spelled λt. t, not identity_map, so that read at a point it β-reduces.
			factorsThroughWitness := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀N:manifold_ops(B). " +
					"∀f:(A → B). " +
					"∀x:A. " +
					"∀c b:prod(set(A), A → num → real). " +
					"∀d e:prod(set(B), B → num → real).",
				Hypotheses: []string{
					"smooth_manifold_map(M, N, f)",
					"compatible_chart(M, c)",
					"compatible_chart(M, b)",
					"compatible_chart(N, d)",
					"compatible_chart(N, e)",
					"x ∈ fst(c)",
					"x ∈ fst(b)",
					"f(x) ∈ fst(d)",
					"f(x) ∈ fst(e)",
				},
				Conclusion: "vec_derivative_at⟨M.dim, M.dim⟩(«coordinate map»(c, b, λt:A. t), " +
					"    snd(c, x), " +
					"    «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))) ∧ " +
					"vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(b, e, f), " +
					"    snd(b, x), " +
					"    «Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x))) ∧ " +
					"vec_derivative_at⟨N.dim, N.dim⟩(«coordinate map»(e, d, λt:B. t), " +
					"    snd(e, f(x)), " +
					"    «Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))) ∧ " +
					"(∀v:(num → real). " +
					"    vec⟨M.dim⟩(v) ⇒ " +
					"    «Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, x))(v) = " +
					"    («Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x))) ∘ " +
					"        («Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ " +
					"            «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))))(v))",
			}, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				N *Expr[smooth_manifold.ManifoldOps[B]],
				f *Arrow[A, B],
				x *Expr[A],
				c, b *Expr[sourceChart],
				d, e *Expr[targetChart],
				smoothMap, cCompatible, bCompatible, dCompatible, eCompatible, inC, inB, inD, inE Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				m := a.TermAs[Nat]("N.dim")
				T := a.TermAs[Set[Set[A]]]("M.topology")
				S := a.TermAs[Set[Set[B]]]("N.topology")
				mapData := a.Conjuncts(
					a.Unfolded(smoothMap, smooth_manifold.SmoothMapDef),
					"The source is a smooth manifold",
					"The target is a smooth manifold",
					"The map is continuous",
					"The coordinate maps between atlas charts are smooth")
				sourceManifold, targetManifold, continuousMap := mapData[0], mapData[1], mapData[2]
				chartC := a.Have(
					"The selected source chart is a chart",
					"manifold_chart⟨M.dim⟩(M.topology, c)",
					By(cCompatible, smooth_manifold.CompatibleChartDef.At(M, c)))
				chartB := a.Have(
					"The witnessing source chart is a chart",
					"manifold_chart⟨M.dim⟩(M.topology, b)",
					By(bCompatible, smooth_manifold.CompatibleChartDef.At(M, b)))
				chartD := a.Have(
					"The selected target chart is a chart",
					"manifold_chart⟨N.dim⟩(N.topology, d)",
					By(dCompatible, smooth_manifold.CompatibleChartDef.At(N, d)))
				chartE := a.Have(
					"The witnessing target chart is a chart",
					"manifold_chart⟨N.dim⟩(N.topology, e)",
					By(eCompatible, smooth_manifold.CompatibleChartDef.At(N, e)))
				injectiveC := a.Have(
					"The selected source chart is injective on its domain",
					"injective_on(fst(c), snd(c))",
					By(chartC, smooth_manifold.ChartInjective.At(n, T, c)))
				injectiveB := a.Have(
					"The witnessing source chart is injective on its domain",
					"injective_on(fst(b), snd(b))",
					By(chartB, smooth_manifold.ChartInjective.At(n, T, b)))
				identityA := a.TermAs[Fun[A, A]]("λt:A. t")
				identityB := a.TermAs[Fun[B, B]]("λt:B. t")
				smoothIdentityA := a.Have(
					"The identity is a smooth self-map of the source manifold",
					"smooth_manifold_map(M, M, λt:A. t)",
					Simp(Rev(functions.IdentityApply.Inst[A]())),
					By(sourceManifold, smooth_manifold.SmoothMapIdentity.At(M)))
				smoothIdentityB := a.Have(
					"The identity is a smooth self-map of the target manifold",
					"smooth_manifold_map(N, N, λt:B. t)",
					Simp(Rev(functions.IdentityApply.Inst[B]())),
					By(targetManifold, smooth_manifold.SmoothMapIdentity.At(N)))
				sourceChangeDerivative := ctx.AtTypeVars(
					coordinateDerivative, TypeBinder.BindA[A](), TypeBinder.BindB[A]())
				targetChangeDerivative := ctx.AtTypeVars(
					coordinateDerivative, TypeBinder.BindA[B](), TypeBinder.BindB[B]())
				mapDerivative := ctx.AtTypeVars(
					coordinateDerivative, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
				derivativeF := a.Have(
					"Differentiate the source chart change at the selected coordinates",
					"vec_derivative_at⟨M.dim, M.dim⟩(«coordinate map»(c, b, λt:A. t), "+
						"    snd(c, x), "+
						"    «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x)))",
					By(
						smoothIdentityA,
						cCompatible,
						bCompatible,
						inC,
						inB,
						At(sourceChangeDerivative, M, M, identityA, c, b, x)))
				derivativeG := a.Have(
					"Differentiate the witnessing coordinate map",
					"vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(b, e, f), "+
						"    snd(b, x), "+
						"    «Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)))",
					By(smoothMap, bCompatible, eCompatible, inB, inE, At(mapDerivative, M, N, f, b, e, x)))
				derivativeH := a.Have(
					"Differentiate the target chart change at the witnessing coordinates",
					"vec_derivative_at⟨N.dim, N.dim⟩(«coordinate map»(e, d, λt:B. t), "+
						"    snd(e, f(x)), "+
						"    «Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x))))",
					By(
						smoothIdentityB,
						eCompatible,
						dCompatible,
						inE,
						inD,
						At(targetChangeDerivative, N, N, identityB, e, d, f.Apply(x))))
				derivativeQ := a.Have(
					"Differentiate the selected coordinate map",
					"vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), "+
						"    snd(c, x), "+
						"    «Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, x)))",
					By(smoothMap, cCompatible, dCompatible, inC, inD, At(mapDerivative, M, N, f, c, d, x)))

				patch := a.TermAs[Set[A]]("«common chart patch»(c, b, d, e, f)")
				U := a.TermAs[Set[point]]("image(snd(c), «common chart patch»(c, b, d, e, f))")
				coordinatesC := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
				topologyT := a.Have(
					"The source carries a topology",
					"is_topology(M.topology)",
					By(chartC, smooth_manifold.ChartDef.At(n, T, c)))
				topologyS := a.Have(
					"The target carries a topology",
					"is_topology(N.topology)",
					By(chartD, smooth_manifold.ChartDef.At(m, S, d)))
				openB := a.Have(
					"The witnessing source chart domain is open",
					"fst(b) ∈ M.topology",
					By(chartB, smooth_manifold.ChartDef.At(n, T, b)))
				openD := a.Have(
					"The selected target chart domain is open",
					"fst(d) ∈ N.topology",
					By(chartD, smooth_manifold.ChartDef.At(m, S, d)))
				openE := a.Have(
					"The witnessing target chart domain is open",
					"fst(e) ∈ N.topology",
					By(chartE, smooth_manifold.ChartDef.At(m, S, e)))
				targetOverlap := a.TermAs[Set[B]]("fst(d) ∩ fst(e)")
				openOverlap := a.Have(
					"The target chart overlap is open",
					"fst(d) ∩ fst(e) ∈ N.topology",
					By(topological_space.InterOpen.Read(topologyS).At(
						proof.MemberOf(a.TermAs[Set[B]]("fst(d)"), openD),
						proof.MemberOf(a.TermAs[Set[B]]("fst(e)"), openE))))
				overlapPreimage := a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d) ∩ fst(e))")
				preimageOpen := a.Have(
					"The target overlap has open preimage in the selected source chart",
					"«chartPreimage»(c, f, fst(d) ∩ fst(e)) ∈ M.topology",
					By(continuousMap, chartC, openOverlap, At(chartPreimageOpen, n, T, S, c, f, targetOverlap)))
				patchOpen := a.Have(
					"Intersect with the witnessing source chart to form the common patch",
					"«common chart patch»(c, b, d, e, f) ∈ M.topology",
					By(topological_space.InterOpen.Read(topologyT).At(
						proof.MemberOf(a.TermAs[Set[A]]("fst(b)"), openB),
						proof.MemberOf(overlapPreimage, preimageOpen))))
				patchSubset := a.Have(
					"The patch lies inside the selected source chart",
					"«common chart patch»(c, b, d, e, f) ⊆ fst(c)",
					BySets())
				openU := a.Have(
					"The selected coordinates carry the common patch to an open set",
					"image(snd(c), «common chart patch»(c, b, d, e, f)) ∈ euclidean_topology(M.dim)",
					By(chartC, patchOpen, patchSubset, smooth_manifold.ChartOpenImage.At(n, T, c, patch)))
				xInPatch := a.Have(
					"Both chart pairs are active at the given point",
					"x ∈ «common chart patch»(c, b, d, e, f)",
					BySets(inC, inB, inD, inE))
				pInU := a.Have(
					"The coordinates of the point lie in the open image",
					"snd(c, x) ∈ image(snd(c), «common chart patch»(c, b, d, e, f))",
					By(xInPatch, set_image.FunInImage.At(coordinatesC, patch, x)))

				F := a.TermAs[vectorMap]("«coordinate map»(c, b, λt:A. t)")
				G := a.TermAs[vectorMap]("«coordinate map»(b, e, f)")
				H := a.TermAs[vectorMap]("«coordinate map»(e, d, λt:B. t)")
				Q := a.TermAs[vectorMap]("«coordinate map»(c, d, f)")
				GF := a.TermAs[vectorMap]("«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t)")
				p := a.TermAs[point]("snd(c, x)")
				q := a.TermAs[point]("snd(b, x)")
				r := a.TermAs[point]("snd(e, f(x))")
				DF := a.TermAs[vectorMap](
					"«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))")
				DG := a.TermAs[vectorMap]("«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x))")
				DH := a.TermAs[vectorMap](
					"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))")
				DQ := a.TermAs[vectorMap]("«Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, x))")
				DGF := a.TermAs[vectorMap](
					"«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ " +
						"«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))")
				DHGF := a.TermAs[vectorMap](
					"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x))) ∘ " +
						"(«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ " +
						"    «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x)))")
				composeGF := functions.ComposeApply.At(G, F)
				pointwise := a.Have(
					"Evaluate the factorization at every original point of the common patch",
					Statement{
						Binders:    "∀z:A.",
						Hypotheses: []string{"z ∈ «common chart patch»(c, b, d, e, f)"},
						Conclusion: "vec⟨M.dim⟩(«coordinate map»(c, b, λt:A. t)(snd(c, z))) ∧ " +
							"vec⟨N.dim⟩((«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t))(snd(c, z))) ∧ " +
							"«coordinate map»(c, d, f)(snd(c, z)) = " +
							"«coordinate map»(e, d, λt:B. t)( " +
							"    («coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t))(snd(c, z)))",
					},
					Derive(func(atZ *Argument) {
						z := atZ.FixAs[A]("z")
						inside := atZ.Assume()
						zInC := atZ.Have(
							"The point lies in the selected source chart",
							"z ∈ fst(c)",
							BySets(inside))
						zInB := atZ.Have(
							"The point lies in the witnessing source chart",
							"z ∈ fst(b)",
							BySets(inside))
						fzInE := atZ.Have(
							"The image lies in the witnessing target chart",
							"f(z) ∈ fst(e)",
							BySets(inside))
						sourceChangeAtZ := atZ.Have(
							"The source change reads the coordinates in the witnessing chart",
							"«coordinate map»(c, b, λt:A. t)(snd(c, z)) = snd(b, z)",
							By(injectiveC, zInC, smooth_manifold.CoordinateMapAtChartPoint.At(c, b, identityA, z)))
						witnessMapAtZ := atZ.Have(
							"The witnessing map reads the image coordinates in its target chart",
							"«coordinate map»(b, e, f)(snd(b, z)) = snd(e, f(z))",
							By(injectiveB, zInB, smooth_manifold.CoordinateMapAtChartPoint.At(b, e, f, z)))
						targetChangeAtZ := atZ.Have(
							"The target change reads the image in the selected target chart",
							"«coordinate map»(e, d, λt:B. t)(snd(e, f(z))) = snd(d, f(z))",
							By(
								chartE,
								smooth_manifold.ChartInjective.At(m, S, e),
								fzInE,
								smooth_manifold.CoordinateMapAtChartPoint.At(e, d, identityB, f.Apply(z))))
						selectedMapAtZ := atZ.Have(
							"The selected expression gives the same image coordinates",
							"«coordinate map»(c, d, f)(snd(c, z)) = snd(d, f(z))",
							By(injectiveC, zInC, smooth_manifold.CoordinateMapAtChartPoint.At(c, d, f, z)))
						vectorB := atZ.Have(
							"The intermediate source coordinates form a zero-padded vector",
							"vec⟨M.dim⟩(snd(b, z))",
							By(chartB, zInB, smooth_manifold.ChartCoordinateVector.At(n, T, b, z)))
						vectorE := atZ.Have(
							"The intermediate target coordinates form a zero-padded vector",
							"vec⟨N.dim⟩(snd(e, f(z)))",
							By(chartE, fzInE, smooth_manifold.ChartCoordinateVector.At(m, S, e, f.Apply(z))))
						atZ.Do(SplitConjAll(
							Case(
								"The source change preserves the source carrier",
								By(sourceChangeAtZ, vectorB)),
							Case(
								"The first two maps land in the target carrier",
								By(sourceChangeAtZ, witnessMapAtZ, vectorE, composeGF)),
							Case(
								"The three maps agree with the selected coordinates",
								By(sourceChangeAtZ, witnessMapAtZ, targetChangeAtZ, selectedMapAtZ, composeGF))))
					}))
				onCoordinates := a.Have(
					"Carry the factorization to the coordinates of the patch",
					Statement{
						Binders:    "∀u:(num → real).",
						Hypotheses: []string{"u ∈ image(snd(c), «common chart patch»(c, b, d, e, f))"},
						Conclusion: "vec⟨M.dim⟩(«coordinate map»(c, b, λt:A. t)(u)) ∧ " +
							"vec⟨N.dim⟩((«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t))(u)) ∧ " +
							"«coordinate map»(c, d, f)(u) = " +
							"«coordinate map»(e, d, λt:B. t)((«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t))(u))",
					},
					Simp(Fwd(set_image.ForallInImage)),
					By(pointwise))
				valueF := a.Have(
					"The source change sends the centre to the witnessing source coordinates",
					"«coordinate map»(c, b, λt:A. t)(snd(c, x)) = snd(b, x)",
					By(injectiveC, inC, smooth_manifold.CoordinateMapAtChartPoint.At(c, b, identityA, x)))
				valueG := a.Have(
					"The witnessing map sends that point to the witnessing target coordinates",
					"«coordinate map»(b, e, f)(snd(b, x)) = snd(e, f(x))",
					By(injectiveB, inB, smooth_manifold.CoordinateMapAtChartPoint.At(b, e, f, x)))
				valueGF := a.Have(
					"The first two maps send the centre to the witnessing target coordinates",
					"(«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t))(snd(c, x)) = snd(e, f(x))",
					By(valueF, valueG, composeGF))
				derivativeGF := a.Have(
					"Apply the chain rule to the first two maps",
					"vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(b, e, f) ∘ «coordinate map»(c, b, λt:A. t), "+
						"    snd(c, x), "+
						"    «Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ "+
						"    «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x)))",
					By(
						openU,
						pInU,
						onCoordinates,
						derivativeF,
						valueF,
						derivativeG,
						composeGF,
						At(localCompositeDerivative, n, n, m, U, F, G, GF, DF, DG, p, q)))
				derivativeFactorization := a.Have(
					"Apply the chain rule and local agreement to the selected map",
					"vec_derivative_at⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), "+
						"    snd(c, x), "+
						"    «Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x))) ∘ "+
						"    («Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ "+
						"        «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))))",
					By(
						openU,
						pInU,
						onCoordinates,
						derivativeGF,
						valueGF,
						derivativeH,
						At(localCompositeDerivative, n, m, m, U, GF, H, Q, DGF, DH, p, r)))
				a.Show(
					"The three maps are differentiable, and by uniqueness of the "+
						"derivative the selected Jacobian action is the composite of theirs",
					By(
						derivativeF,
						derivativeG,
						derivativeH,
						derivativeQ,
						derivativeFactorization,
						At(vec_derivative.VecDerivativeUnique, n, m, Q, DQ, DHGF, p)))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[smooth_manifold.ManifoldOps[A]],
				N *Expr[smooth_manifold.ManifoldOps[B]],
				f *Arrow[A, B],
				x *Expr[A], c *Expr[sourceChart], d *Expr[targetChart],
				smoothMap, cCompatible, dCompatible, inC, inD Fact,
			) {
				a.Iff()
				a.Forward(
					"Transport a missed vector from the witnessing chart pair",
					func(forward *Argument, critical Fact) {
						n := forward.TermAs[Nat]("M.dim")
						m := forward.TermAs[Nat]("N.dim")
						criticalData := forward.Conjuncts(
							forward.Unfolded(critical, CriticalPointDef),
							"The point lies in the source",
							"Some active chart pair is critical")
						b, e, witness := forward.Unpack2As[sourceChart, targetChart](criticalData[1], "b", "e")
						witnessData := forward.Conjuncts(
							witness,
							"The witnessing source chart is compatible",
							"The witnessing target chart is compatible",
							"The point lies in the witnessing source chart",
							"The image lies in the witnessing target chart",
							"The witnessing coordinate map is critical")
						bCompatible, eCompatible, inB, inE := witnessData[0], witnessData[1], witnessData[2], witnessData[3]
						chain := forward.Conjuncts(
							GroupPremises(
								smoothMap,
								cCompatible,
								bCompatible,
								dCompatible,
								eCompatible,
								inC,
								inB,
								inD,
								inE,
								At(factorsThroughWitness, M, N, f, x, c, b, d, e)),
							"The source chart change is differentiable",
							"The witnessing coordinate map is differentiable",
							"The target chart change is differentiable",
							"The selected derivative factors through the witnessing one")
						derivativeF, derivativeG, derivativeH, factors := chain[0], chain[1], chain[2], chain[3]
						undoTarget := forward.Have(
							"The reverse target derivative undoes the forward target derivative",
							Statement{
								Binders:    "∀u:(num → real).",
								Hypotheses: []string{"vec⟨N.dim⟩(u)"},
								Conclusion: "«Jacobian action»(N.dim, N.dim, «coordinate map»(d, e, λt:B. t), snd(d, f(x)))( " +
									"    «Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))(u)) = " +
									"u",
							},
							By(
								smoothMap,
								smooth_manifold.SmoothMapDef.At(M, N, f),
								smooth_manifold.SmoothManifoldAtlas,
								eCompatible,
								dCompatible,
								inE,
								inD,
								At(smooth_manifold.TransitionDerivativeInverse.Inst[B](), N, e, d, f.Apply(x))))
						criticalCoordinates := forward.Conjuncts(
							forward.Unfolded(witnessData[4], vec_critical_point.CriticalPointDef),
							"The witnessing source coordinates form a vector",
							"The witnessing differential misses a target vector")
						y, missed := forward.UnpackAs[point](criticalCoordinates[1], "y")
						missedParts := forward.Conjuncts(
							missed,
							"The missed vector is zero-padded",
							"No input vector has that image")
						yVector, missedByDG := missedParts[0], missedParts[1]
						F := forward.TermAs[vectorMap]("«coordinate map»(c, b, λt:A. t)")
						G := forward.TermAs[vectorMap]("«coordinate map»(b, e, f)")
						H := forward.TermAs[vectorMap]("«coordinate map»(e, d, λt:B. t)")
						p := forward.TermAs[point]("snd(c, x)")
						q := forward.TermAs[point]("snd(b, x)")
						r := forward.TermAs[point]("snd(e, f(x))")
						DF := forward.TermAs[vectorMap](
							"«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))")
						DG := forward.TermAs[vectorMap](
							"«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x))")
						DH := forward.TermAs[vectorMap](
							"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))")
						DGF := forward.TermAs[vectorMap](
							"«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x)) ∘ " +
								"«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))")
						targetMissed := forward.TermAs[point](
							"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))(y)")
						forward.Show(
							"The target transition sends the missed vector to a missed vector of the selected map",
							Unfold(vec_critical_point.CriticalPointDef),
							SplitConj(
								Case(
									"The selected source coordinates form a vector",
									By(derivativeF, At(vec_derivative.VecDerivativeAtDef, n, n, F, p, DF))),
								Case(
									"Use the image of the missed vector under the target derivative",
									Witness(targetMissed),
									SplitConj(
										Case(
											"The target derivative preserves zero-padded vectors",
											By(derivativeH, yVector, At(vec_derivative.VecDerivativeAtDef, m, m, H, r, DH))),
										Case(
											"An input mapping to it would give an input for the witnessing differential",
											Derive(func(atV *Argument) {
												v := atV.FixAs[point]("v")
												vVector := atV.Assume()
												supposed := atV.SupposeNot()
												hits := atV.Have(
													"Supposing otherwise, the selected derivative takes v to the image of the missed vector",
													"«Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, x))(v) = "+
														"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))(y)",
													By(supposed))
												sourceInput := atV.TermAs[point](
													"«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))(v)")
												w, wDef := atV.LetAs[point](
													"w",
													"«Jacobian action»(M.dim, N.dim, «coordinate map»(b, e, f), snd(b, x))( "+
														"    «Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))(v))")
												sourceInputVector := atV.Have(
													"The source transition derivative preserves zero-padded vectors",
													"vec⟨M.dim⟩(«Jacobian action»(M.dim, M.dim, «coordinate map»(c, b, λt:A. t), snd(c, x))(v))",
													By(vVector, derivativeF, At(vec_derivative.VecDerivativeAtDef, n, n, F, p, DF)))
												witnessOutputVector := atV.Have(
													"The witnessing derivative takes the source change's image of v to a zero-padded vector w",
													"vec⟨N.dim⟩(w)",
													By(wDef, sourceInputVector, derivativeG, At(vec_derivative.VecDerivativeAtDef, n, m, G, q, DG)))
												factorValue := atV.Have(
													"The factorization takes v through w",
													"«Jacobian action»(M.dim, N.dim, «coordinate map»(c, d, f), snd(c, x))(v) = "+
														"«Jacobian action»(N.dim, N.dim, «coordinate map»(e, d, λt:B. t), snd(e, f(x)))(w)",
													Simp(Fwd(wDef)),
													By(vVector, factors.At(v), functions.ComposeApply.At(DH, DGF), functions.ComposeApply.At(DG, DF)))
												equalBeforeTarget := atV.Have(
													"The left inverse identifies the two zero-padded preimages",
													"w = y",
													By(hits, factorValue, witnessOutputVector, yVector, undoTarget.At(w), undoTarget.At(y)))
												atV.Show(
													"This contradicts the missed vector in the witnessing chart",
													By(sourceInputVector, equalBeforeTarget, wDef, missedByDG.At(sourceInput)))
											}))))))
					})
				a.Backward(
					"The selected active charts are witnesses for intrinsic criticality",
					func(backward *Argument, critical Fact) {
						n := backward.TermAs[Nat]("M.dim")
						T := backward.TermAs[Set[Set[A]]]("M.topology")
						chartC := backward.Have(
							"The compatible source chart is a chart",
							"manifold_chart⟨M.dim⟩(M.topology, c)",
							By(cCompatible, smooth_manifold.CompatibleChartDef.At(M, c)))
						domainOpen := backward.Have(
							"The source chart domain is open",
							"fst(c) ∈ M.topology",
							By(chartC, smooth_manifold.ChartDef.At(n, T, c)))
						inCarrier := backward.Have(
							"A point in an open set lies in the carrier",
							"x ∈ ⋃M.topology",
							By(
								inC,
								domainOpen,
								set_order.MemberSubsetUnions.At(T, backward.TermAs[Set[A]]("fst(c)")),
								set_basic.SubsetDef))
						backward.Show(
							"Supply the carrier membership and the two selected charts",
							Unfold(CriticalPointDef),
							SplitConj(
								Case(
									"The point belongs to the manifold",
									By(inCarrier)),
								Case(
									"The selected chart pair witnesses criticality",
									Witness(c),
									Witness(d),
									By(cCompatible, dCompatible, inC, inD, critical))))
					})
			})
		}),
})}

var RegularPointDimensionBound = regularPointDimensionBoundThm{family.Add(registry.ProofEntry{
	Name: "RegularPointDimensionBound",
	Key:  "prop_499e9c12d3463c30",
	Reading: "The bound requires an actual regular source point. It is not inferred from a " +
		"regular target value whose fiber may be empty. When M.dim<N.dim every actual source " +
		"point is critical, while regular target values can still occur through empty fibers.",
	Deps: []registry.EntryLike{
		CriticalPointCoordinate,
		smooth_manifold.AtlasDef,
		matrix.MatrixActLinear,
		basis.StandardBasis,
		basis.IndependentBound,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"x ∈ ⋃M.topology",
			"¬manifold_critical_point(M, N, f, x)",
		},
		Conclusion: "N.dim ≤ M.dim",
	},
		"Choose active source and target charts. By CriticalPointCoordinate the coordinate "+
			"differential is onto the N.dim-vectors; preimages of the N.dim standard basis vectors "+
			"form an independent family of M.dim-vectors, so IndependentBound gives N.dim ≤ M.dim."),
})}

var RegularValueIff = regularValueIffThm{family.Add(registry.ProofEntry{
	Name: "RegularValueIff",
	Key:  "prop_b525fbed10ec77c4",
	Reading: "Values outside the image of the source carrier are regular " +
		"whenever they lie in the target carrier. This statement asserts neither " +
		"surjectivity nor nonempty regular fibers, and reads no smoothness of f.",
	Deps: []registry.EntryLike{RegularValueDef, CriticalPointDef},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀y:B.",
		Hypotheses: []string{},
		Conclusion: "manifold_regular_value(M, N, f, y) ⇔ " +
			"y ∈ ⋃N.topology ∧ y ∉ image(f, {x:A | manifold_critical_point(M, N, f, x)})",
	},
		"Unfold RegularValueDef and the image membership condition. "+
			"CriticalPointDef already includes source-carrier membership, so "+
			"excluding all critical preimages is exactly exclusion from this image."),
})}
