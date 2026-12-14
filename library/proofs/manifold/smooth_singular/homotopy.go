// Smooth homotopies and smooth singular chains. A smooth homotopy H from f to
// g, smooth on M × J for J ⊆ ℝ¹ an open neighbourhood of the times [0, 1], is
// read on the prism over a smooth n-simplex σ through the codegeneracies: the
// j-th prism simplex sends a point u of Δⁿ⁺¹ to H at σ(sʲ(u)) and at the time
// the sum of u's first j + 1 coordinates. Each is a smooth (n + 1)-simplex
// (HomotopyPrismSmooth). Together they are a simplicial homotopy from
// F = singular_map(f) to G = singular_map(g) (PrismSimplicialHomotopy), so
// the alternating sum of the prisms is a chain homotopy between the chain
// maps of f and g (HomotopyChainHomotopy); so smoothly homotopic maps induce
// one map in smooth singular cohomology (HomotopyInvariance).

package smooth_singular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_homotopy"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_module"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_simplex"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// HomotopyPrismSmooth — under a smooth homotopy H on M × J, J ⊆ ℝ¹ an open
// neighbourhood of the times [0, 1], the j-th prism simplex of a smooth n-simplex σ,
// u ↦ H(σ(sʲ(u)), the partial sum of u through place j), normalized off
// Δⁿ⁺¹, is a smooth (n + 1)-simplex of N. Where σ extends to a smooth ε on
// an open U ⊇ Δⁿ, the points of ℝⁿ⁺² that sʲ carries into U and whose time τ
// lies in J form an open V ⊇ Δⁿ⁺¹, the partial sum of a point of Δⁿ⁺¹ lying
// in [0, 1]; sʲ and τ are linear, so smooth maps of V into U and J
// (smooth_manifold.LinearEuclideanSmooth), and ψ, H after the pair of ε ∘ sʲ
// and τ, is a smooth map on V agreeing with the prism simplex on Δⁿ⁺¹.
var HomotopyPrismSmooth = homotopyPrismSmoothThm{family.Add(registry.ProofEntry{
	Name: "HomotopyPrismSmooth",
	Key:  "prop_48202495a5d0e5e0",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀J:set(num → real). " +
			"∀H:(prod(A, num → real) → B). " +
			"∀n j:num. " +
			"∀σ:((num → real) → A).",
		Hypotheses: []string{
			"J ∈ euclidean_topology(1)",
			"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
			"smooth_manifold_map(«cylinder manifold»(M, J), N, H)",
			"σ ∈ smooth_singular_simplices(M, n)",
			"j ≤ n",
		},
		Conclusion: "«prism»(H, n, j, σ) ∈ smooth_singular_simplices(N, n + 1)",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		J *Expr[Set[point]],
		H *Arrow[Prod[A, point], B],
		n, j *Expr[Nat],
		σ *Arrow[point, A],
		open, unitTimes, smooth, simplex, atMost Fact,
	) {
		given := a.Conjuncts(
			a.Simplified(simplex, Fwd(simplicesDef)),
			"σ is a singular n-simplex",
			"and extends smoothly")
		_, extends := a.UnpackAs[extensionPair](given[1], "e")
		U, UDef := a.LetAs[Set[point]]("U", "fst(e)")
		_, εDef := a.LetAs[simplexMap]("ε", "snd(e)")
		_, τDef := a.LetAs[pointMap]("τ", "λu:(num → real). «time point»(Σ_{k<j + 1} u(k))")
		_, VDef := a.LetAs[Set[point]](
			"V",
			"preimage_on(⋃euclidean_topology(n + 2), euclidean_codegeneracy(j), U) ∩ "+
				"preimage_on(⋃euclidean_topology(n + 2), τ, J)")
		codegeneracy := a.Have(
			"sʲ is continuous from ℝⁿ⁺² to ℝⁿ⁺¹",
			"continuous_map(euclidean_topology(n + 2), euclidean_topology(n + 1), euclidean_codegeneracy(j))",
			By(atMost, euclidean_simplex.CodegeneracyContinuous))
		timePoint := a.Have(
			"the time of a point is a point of ℝ¹",
			"∀u:(num → real). vec⟨1⟩(τ(u))",
			ByArith(τDef, vec_space.VecDef))
		linear := a.Have(
			"τ, a partial sum of the coordinates, is linear",
			"vec_linear(τ)",
			By(τDef, euclidean_simplex.PartialSumLinear.At(a.TermAs[Nat]("j + 1"))))
		timeContinuous := a.Have(
			"so τ is continuous from ℝⁿ⁺² to ℝ¹",
			"continuous_map(euclidean_topology(n + 2), euclidean_topology(1), τ)",
			By(timePoint, linear, euclidean_topology.LinearContinuous))
		openV := a.Have(
			"V, an intersection of preimages of open sets under continuous maps, is open",
			"V ∈ euclidean_topology(n + 2)",
			By(
				VDef,
				UDef,
				ExtensionDomainOpen.Read(extends),
				open,
				continuous.PreimageOpen.Read(codegeneracy).AsFact().At(U),
				continuous.PreimageOpen.Read(timeContinuous).AsFact().At(J),
				euclidean_topology.EuclideanTopology.At(a.TermAs[Nat]("n + 2")),
				topological_space.IsTopology))
		contains := a.Have(
			"V holds Δⁿ⁺¹",
			"euclidean_simplex(n + 1) ⊆ V",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[point]("u")
				inSimplex := b.Assume()
				coordinates := b.Conjuncts(
					b.Unfolded(inSimplex, euclidean_simplex.EuclideanSimplexDef),
					"u has n + 2 coordinates",
					"they are nonnegative",
					"they sum to 1")
				bounds := b.Have(
					"the partial sum of u through place j lies in [0, 1], as j + 1 ≤ n + 2",
					"&0 ≤ Σ_{k<j + 1} u(k) ∧ Σ_{k<j + 1} u(k) ≤ &1",
					ByArith(
						atMost,
						inSimplex,
						euclidean_simplex.SimplexPartialSum.At(b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("j + 1"), u)))
				inJ := b.Have(
					"so the time of u lies in J",
					"τ(u) ∈ J",
					By(τDef, bounds, unitTimes))
				inU := b.Have(
					"sʲ carries u into Δⁿ ⊆ U",
					"euclidean_codegeneracy(j, u) ∈ U",
					BySets(
						atMost,
						inSimplex,
						UDef,
						ExtensionHoldsSimplex.Read(extends),
						euclidean_simplex.CodegeneracySimplex.At(n, j, u)))
				vector := b.Have(
					"u is a point of ℝⁿ⁺²",
					"vec⟨n + 2⟩(u)",
					ByArith(coordinates[0]))
				b.Show(
					"u lies in both preimages",
					BySets(VDef, inJ, inU, vector, euclidean_topology.EuclideanSpace))
			}))
		images := a.Have(
			"sʲ carries V into U, and the time coordinate carries V into J",
			"image(euclidean_codegeneracy(j), V) ⊆ U ∧ image(τ, V) ⊆ J",
			BySets(VDef))
		codegeneracySmooth := a.Have(
			"sʲ, linear, is a smooth map of V into U",
			"smooth_manifold_map(euclidean_open_manifold(n + 2, V), "+
				"    euclidean_open_manifold(n + 1, U), "+
				"    euclidean_codegeneracy(j))",
			By(
				openV,
				UDef,
				ExtensionDomainOpen.Read(extends),
				atMost,
				euclidean_simplex.CodegeneracyLinear,
				euclidean_simplex.CodegeneracyVec,
				images,
				smooth_manifold.LinearEuclideanSmooth))
		timeSmooth := a.Have(
			"and the time coordinate, linear, a smooth map of V into J",
			"smooth_manifold_map(euclidean_open_manifold(n + 2, V), euclidean_open_manifold(1, J), τ)",
			By(openV, open, linear, timePoint, images, smooth_manifold.LinearEuclideanSmooth))
		spatial := a.Have(
			"ε after sʲ is smooth on V",
			"smooth_manifold_map(euclidean_open_manifold(n + 2, V), M, ε ∘ euclidean_codegeneracy(j))",
			By(codegeneracySmooth, UDef, εDef, ExtensionSmooth.Read(extends), smooth_manifold.SmoothMapCompose))
		pair := a.Have(
			"and so is its pair with the time coordinate, into M × J",
			"smooth_manifold_map(euclidean_open_manifold(n + 2, V), "+
				"    «cylinder manifold»(M, J), "+
				"    λu:(num → real). ((ε ∘ euclidean_codegeneracy(j))(u), τ(u)))",
			By(spatial, timeSmooth, smooth_manifold.SmoothProductPair))
		_, ψDef := a.LetAs[Fun[point, B]](
			"ψ", "H ∘ (λu:(num → real). ((ε ∘ euclidean_codegeneracy(j))(u), τ(u)))")
		composite := a.Have(
			"so ψ, H after the pair, is smooth on V",
			"smooth_manifold_map(euclidean_open_manifold(n + 2, V), N, ψ)",
			By(ψDef, pair, smooth, smooth_manifold.SmoothMapCompose))
		agree := a.Have(
			"on Δⁿ⁺¹, where sʲ lands in Δⁿ and ε agrees with σ, ψ is the prism simplex",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ euclidean_simplex(n + 1)"},
				Conclusion: "ψ(y) = " +
					"normalize_on(euclidean_simplex(n + 1), " +
					"    junk, " +
					"    λu:(num → real). H((σ(euclidean_codegeneracy(j, u)), τ(u))), " +
					"    y)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[point]("y")
				inSimplex := b.Assume()
				b.Show(
					"σ(sʲ(y)) is ε(sʲ(y)) there",
					Simp(Fwd(ψDef), Fwd(functions.ComposeApply)),
					By(
						εDef,
						ExtensionAgrees.Read(extends),
						atMost,
						inSimplex,
						euclidean_simplex.CodegeneracySimplex.At(n, j, y),
						functions.NormalizeOnIn))
			}))
		extended := a.Have(
			"so (V, ψ) extends the prism simplex smoothly, ℝ⁽ⁿ⁺¹⁾⁺¹ being ℝⁿ⁺²",
			"smooth_simplex_extension(N, "+
				"    n + 1, "+
				"    normalize_on(euclidean_simplex(n + 1), "+
				"        junk, "+
				"        λu:(num → real). H((σ(euclidean_codegeneracy(j, u)), τ(u)))), "+
				"    (V, ψ))",
			Simp(Fwd(simplexExtensionDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			ByArith(openV, contains, composite, agree))
		a.Show(
			"normalized off Δⁿ⁺¹ and extending smoothly, the prism simplex is a smooth (n + 1)-simplex",
			By(extended, functions.NormalizeOnIdempotent, SmoothExtensionSimplex))
	}),
})}

// PrismSimplicialHomotopy — a smooth homotopy H from f to g on M × J, J ⊆ ℝ¹
// an open neighbourhood of the times [0, 1], gives a simplicial homotopy of
// the smooth singular sets from F = singular_map(f) to G = singular_map(g):
// its prism simplices hⱼ(σ) = H(σ ∘ sʲ, the partial sum through place j),
// j ≤ n, read on Δⁿ⁺¹. Each is smooth (HomotopyPrismSmooth). The face d₀ of
// h₀ is σ at time 0, so f ∘ σ, and the face dₙ₊₁ of hₙ is σ at time 1,
// g ∘ σ; with the faces of h₀ and hₙ smooth, F and G carry smooth simplices
// to smooth simplices, so they are simplicial maps
// (SingularMapSmoothSimplicial). The other five identities hold pointwise on
// the simplex. Their spatial parts are the cosimplicial identities between
// the cofaces and the codegeneracies (CodegeneracyCofaceBelow,
// CodegeneracyCofaceIdentity, CodegeneracyCofaceAbove) and among the
// codegeneracies (CodegeneracyCodegeneracy). Their times are partial sums of
// a coface or a codegeneracy: t's one place lower below a coface's zero, one
// place higher where a codegeneracy merges places inside the sum (sᵢ hⱼ for
// i ≤ j), and t's own elsewhere.
var PrismSimplicialHomotopy = prismSimplicialHomotopyThm{family.Add(registry.ProofEntry{
	Name: "PrismSimplicialHomotopy",
	Key:  "prop_2545cf964bfd3a3f",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f g:(A → B). " +
			"∀J:set(num → real). " +
			"∀H:(prod(A, num → real) → B).",
		Hypotheses: []string{
			"J ∈ euclidean_topology(1)",
			"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
			"smooth_manifold_map(«cylinder manifold»(M, J), N, H)",
			"∀x:A. x ∈ ⋃M.topology ⇒ H((x, «time point»(&0))) = f(x) ∧ H((x, «time point»(&1))) = g(x)",
		},
		Conclusion: "simplicial_homotopy(smooth_singular_set(M), " +
			"    smooth_singular_set(N), " +
			"    singular_map(f), " +
			"    singular_map(g), " +
			"    «prism»(H))",
	}, func(
		a *Argument,
		M *Expr[smooth_manifold.ManifoldOps[A]],
		N *Expr[smooth_manifold.ManifoldOps[B]],
		f, g *Arrow[A, B],
		J *Expr[Set[point]],
		H *Arrow[Prod[A, point], B],
		open, unitTimes, smooth, ends Fact,
	) {
		zero := a.TermAs[Nat]("0")
		closure := a.Have(
			"each prism of a smooth n-simplex is a smooth (n + 1)-simplex",
			Statement{
				Binders:    "∀n j:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)", "j ≤ n"},
				Conclusion: "«prism»(H, n, j, x) ∈ smooth_singular_set(N).simplices(n + 1)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x is a smooth n-simplex",
					"j ≤ n")
				smoothX := b.Simplified(given[0], Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialSimplicesDef))
				b.Show(
					"the prism of a smooth simplex under the smooth homotopy is smooth",
					Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialSimplicesDef)),
					By(open, unitTimes, smooth, smoothX, given[1], HomotopyPrismSmooth))
			}))
		points := a.Have(
			"a smooth n-simplex carries Δⁿ into the manifold",
			Statement{
				Binders:    "∀n:num. ∀x:((num → real) → A). ∀t:(num → real).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)", "t ∈ euclidean_simplex(n)"},
				Conclusion: "x(t) ∈ ⋃M.topology",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[simplexMap]("x")
				b.FixAs[point]("t")
				given := b.Conjuncts(
					b.Assume(),
					"x is a smooth n-simplex",
					"t ∈ Δⁿ")
				smoothX := b.Conjuncts(
					b.Simplified(
						given[0],
						Fwd(SingularSetDef),
						Fwd(simplicial_set.SimplicialSimplicesDef),
						Fwd(simplicesDef)),
					"x is a singular n-simplex",
					"and extends smoothly")
				singular := b.Conjuncts(
					b.Simplified(smoothX[0], Fwd(singular_set.SingularSimplicesMember)),
					"x is continuous on Δⁿ",
					"and normalized off it")
				b.Show(
					"x, continuous on Δⁿ, carries t into the space of M",
					BySets(given[1], continuous.MapsInto.Read(singular[0]), euclidean_simplex.SimplexSpace.At(n)))
			}))
		start := a.Have(
			"d₀ h₀ = F: at the face t₀ = 0 the time is 0, where H is f",
			Statement{
				Binders:    "∀n:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)"},
				Conclusion: "smooth_singular_set(N).d(n + 1, 0, «prism»(H, n, 0, x)) = singular_map(f, n, x)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[simplexMap]("x")
				smoothX := b.Assume()
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFace),
					Fwd(singular_set.SingularMapDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				lands := b.Have(
					"δ⁰ carries t into Δⁿ⁺¹",
					"euclidean_coface(0, t) ∈ euclidean_simplex(n + 1)",
					By(inSimplex, euclidean_simplex.CofaceSimplex.At(n, zero, t)))
				back := b.Have(
					"s⁰ undoes δ⁰",
					"euclidean_codegeneracy(0, euclidean_coface(0, t)) = t",
					By(euclidean_simplex.CodegeneracyCofaceIdentity.At(zero), functions.ComposeApply))
				time := b.Have(
					"the first coordinate of δ⁰(t), its time, is 0",
					"Σ_{k<0 + 1} euclidean_coface(0, t, k) = &0",
					ByArith(euclidean_simplex.CofaceSum.At(zero, t, zero), real_sum.BelowClauses.At(t)))
				value := b.Have(
					"x(t) lies in the manifold, where H at time 0 is f",
					"H((x(t), «time point»(&0))) = f(x(t))",
					By(ends, points, smoothX, inSimplex))
				b.Show(
					"so both sides are f(x(t))",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(value, back, time))
			}))
		end := a.Have(
			"dₙ₊₁ hₙ = G: at the last face the time is the whole sum 1, where H is g",
			Statement{
				Binders:    "∀n:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)"},
				Conclusion: "smooth_singular_set(N).d(n + 1, n + 1, «prism»(H, n, n, x)) = singular_map(g, n, x)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[simplexMap]("x")
				smoothX := b.Assume()
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFace),
					Fwd(singular_set.SingularMapDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				last := b.TermAs[Nat]("n + 1")
				coordinates := b.Conjuncts(
					b.Unfolded(inSimplex, euclidean_simplex.EuclideanSimplexDef),
					"t has n + 1 coordinates",
					"they are nonnegative",
					"they sum to 1")
				lands := b.Have(
					"δⁿ⁺¹ carries t into Δⁿ⁺¹",
					"euclidean_coface(n + 1, t) ∈ euclidean_simplex(n + 1)",
					By(inSimplex, euclidean_simplex.CofaceSimplex.At(n, last, t)))
				back := b.Have(
					"sⁿ undoes δⁿ⁺¹",
					"euclidean_codegeneracy(n, euclidean_coface(n + 1, t)) = t",
					By(euclidean_simplex.CodegeneracyCofaceIdentity.At(n), functions.ComposeApply))
				time := b.Have(
					"below place n + 1 the coface is t, so the time of δⁿ⁺¹(t) is t's whole sum, 1",
					"Σ_{k<n + 1} euclidean_coface(n + 1, t, k) = &1",
					ByArith(coordinates[2], euclidean_simplex.CofaceSumBelow.At(last, t, last)))
				value := b.Have(
					"x(t) lies in the manifold, where H at time 1 is g",
					"H((x(t), «time point»(&1))) = g(x(t))",
					By(ends, points, smoothX, inSimplex))
				b.Show(
					"so both sides are g(x(t))",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(value, back, time))
			}))
		simplicialN := a.Have(
			"the smooth singular set of N is a simplicial set",
			"simplicial_set(smooth_singular_set(N))",
			Cite(SmoothSingularSimplicial, N))
		intoF := a.Have(
			"F carries smooth simplices to smooth simplices: F(x) = "+
				"d₀ h₀(x), the face 0 ≤ n + 1 of the smooth h₀(x), 0 ≤ n",
			Statement{
				Binders:    "∀n:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)"},
				Conclusion: "singular_map(f, n, x) ∈ smooth_singular_set(N).simplices(n)",
			},
			ByArith(start, closure, simplicial_set.FaceIn.Read(simplicialN)))
		mapF := a.Have(
			"so F = singular_map(f) is a simplicial map",
			"simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(f))",
			By(intoF, SingularMapSmoothSimplicial))
		intoG := a.Have(
			"G carries smooth simplices to smooth simplices: G(x) = dₙ₊₁ "+
				"hₙ(x), the face n + 1 ≤ n + 1 of the smooth hₙ(x), n ≤ n",
			Statement{
				Binders:    "∀n:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"x ∈ smooth_singular_set(M).simplices(n)"},
				Conclusion: "singular_map(g, n, x) ∈ smooth_singular_set(N).simplices(n)",
			},
			ByArith(end, closure, simplicial_set.FaceIn.Read(simplicialN)))
		mapG := a.Have(
			"so G = singular_map(g) is a simplicial map",
			"simplicial_map(smooth_singular_set(M), smooth_singular_set(N), singular_map(g))",
			By(intoG, SingularMapSmoothSimplicial))
		facesBelow := a.Have(
			"dᵢ hⱼ = hⱼ₋₁ dᵢ for i < j: sʲ δⁱ = δⁱ sʲ⁻¹, and the time of δⁱ(t) is t's one place lower",
			Statement{
				Binders:    "∀n i j:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"i < j", "j ≤ n + 1"},
				Conclusion: "smooth_singular_set(N).d(n + 2, i, «prism»(H, n + 1, j, x)) = " +
					"«prism»(H, n, j - 1, smooth_singular_set(M).d(n + 1, i, x))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				given := b.Conjuncts(
					b.Assume(),
					"i < j",
					"j ≤ n + 1")
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFacePlusTwo),
					Fwd(singular_set.SingularFace)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				lands := b.Have(
					"δⁱ carries t into Δ⁽ⁿ⁺¹⁾⁺¹, and sʲ⁻¹ into Δⁿ, j − 1 ≤ n as j ≤ n + 1",
					"euclidean_coface(i, t) ∈ euclidean_simplex(n + 1 + 1) ∧ "+
						"euclidean_codegeneracy(j - 1, t) ∈ euclidean_simplex(n)",
					ByArith(
						inSimplex,
						given[1],
						euclidean_simplex.CofaceSimplex.At(b.TermAs[Nat]("n + 1"), i, t),
						euclidean_simplex.CodegeneracySimplex.At(n, b.TermAs[Nat]("j - 1"), t)))
				spatial := b.Have(
					"sʲ δⁱ = δⁱ sʲ⁻¹ at t",
					"euclidean_codegeneracy(j, euclidean_coface(i, t)) = "+
						"euclidean_coface(i, euclidean_codegeneracy(j - 1, t))",
					By(given[0], euclidean_simplex.CodegeneracyCofaceBelow.At(i, j), functions.ComposeApply))
				time := b.Have(
					"the time of δⁱ(t) is the sum of t's first j places",
					"Σ_{k<j + 1} euclidean_coface(i, t, k) = Σ_{k<j - 1 + 1} t(k)",
					ByArith(given[0], euclidean_simplex.CofaceSum.At(i, t, j)))
				b.Show(
					"so the two prism values at t agree",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(spatial, time))
			}))
		facesBetween := a.Have(
			"dⱼ₊₁ hⱼ₊₁ = dⱼ₊₁ hⱼ: sʲ⁺¹ and sʲ both undo δʲ⁺¹, and the times agree before place j + 1",
			"∀n j:num. ∀x:((num → real) → A). "+
				"    smooth_singular_set(N).d(n + 1, j + 1, «prism»(H, n, j + 1, x)) = "+
				"    smooth_singular_set(N).d(n + 1, j + 1, «prism»(H, n, j, x))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				j := b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFace)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				next := b.TermAs[Nat]("j + 1")
				lands := b.Have(
					"δʲ⁺¹ carries t into Δⁿ⁺¹",
					"euclidean_coface(j + 1, t) ∈ euclidean_simplex(n + 1)",
					By(inSimplex, euclidean_simplex.CofaceSimplex.At(n, next, t)))
				spatial := b.Have(
					"sʲ⁺¹ and sʲ undo δʲ⁺¹",
					"euclidean_codegeneracy(j + 1, euclidean_coface(j + 1, t)) = t ∧ "+
						"euclidean_codegeneracy(j, euclidean_coface(j + 1, t)) = t",
					By(
						euclidean_simplex.CodegeneracyCofaceIdentity.At(next),
						euclidean_simplex.CodegeneracyCofaceIdentity.At(j),
						functions.ComposeApply))
				time := b.Have(
					"both times of δʲ⁺¹(t) are the sum of t's first j + 1 places",
					"Σ_{k<j + 1 + 1} euclidean_coface(j + 1, t, k) = Σ_{k<j + 1} t(k) ∧ "+
						"Σ_{k<j + 1} euclidean_coface(j + 1, t, k) = Σ_{k<j + 1} t(k)",
					ByArith(
						euclidean_simplex.CofaceSum.At(next, t, next),
						euclidean_simplex.CofaceSumBelow.At(next, t, next)))
				b.Show(
					"so the two prism values at δʲ⁺¹(t) agree",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(spatial, time))
			}))
		facesAbove := a.Have(
			"dᵢ hⱼ = hⱼ dᵢ₋₁ for i > j + 1: sʲ δⁱ = δⁱ⁻¹ sʲ, and before place i the coface is t",
			Statement{
				Binders:    "∀n i j:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"j + 1 < i", "i ≤ n + 2"},
				Conclusion: "smooth_singular_set(N).d(n + 2, i, «prism»(H, n + 1, j, x)) = " +
					"«prism»(H, n, j, smooth_singular_set(M).d(n + 1, i - 1, x))",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				given := b.Conjuncts(
					b.Assume(),
					"j + 1 < i",
					"i ≤ n + 2")
				b.Do(Simp(
					Fwd(SingularSetDef),
					Fwd(simplicial_set.SimplicialFaceDef),
					Fwd(singular_set.SingularFacePlusTwo),
					Fwd(singular_set.SingularFace)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				lands := b.Have(
					"δⁱ carries t into Δ⁽ⁿ⁺¹⁾⁺¹, and sʲ into Δⁿ, j ≤ n as j + 1 < i ≤ n + 2",
					"euclidean_coface(i, t) ∈ euclidean_simplex(n + 1 + 1) ∧ "+
						"euclidean_codegeneracy(j, t) ∈ euclidean_simplex(n)",
					ByArith(
						inSimplex,
						given[0],
						given[1],
						euclidean_simplex.CofaceSimplex.At(b.TermAs[Nat]("n + 1"), i, t),
						euclidean_simplex.CodegeneracySimplex.At(n, j, t)))
				spatial := b.Have(
					"sʲ δⁱ = δⁱ⁻¹ sʲ at t",
					"euclidean_codegeneracy(j, euclidean_coface(i, t)) = "+
						"euclidean_coface(i - 1, euclidean_codegeneracy(j, t))",
					By(given[0], euclidean_simplex.CodegeneracyCofaceAbove.At(i, j), functions.ComposeApply))
				time := b.Have(
					"before place i the coface is t, so the times agree",
					"Σ_{k<j + 1} euclidean_coface(i, t, k) = Σ_{k<j + 1} t(k)",
					ByArith(given[0], euclidean_simplex.CofaceSumBelow.At(i, t, b.TermAs[Nat]("j + 1"))))
				b.Show(
					"so the two prism values at t agree",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(spatial, time))
			}))
		degeneraciesBelow := a.Have(
			"sᵢ hⱼ = hⱼ₊₁ sᵢ for i ≤ j: sʲ sⁱ = sⁱ sʲ⁺¹, and merging place i ≤ j keeps the sum through j + 1",
			Statement{
				Binders:    "∀n i j:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"i ≤ j", "j ≤ n"},
				Conclusion: "smooth_singular_set(N).s(n + 1, i, «prism»(H, n, j, x)) = " +
					"«prism»(H, n + 1, j + 1, smooth_singular_set(M).s(n, i, x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				given := b.Conjuncts(
					b.Assume(),
					"i ≤ j",
					"j ≤ n")
				b.Do(Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialDegeneracyDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				above := b.TermAs[Nat]("n + 1")
				lands := b.Have(
					"sⁱ and sʲ⁺¹ carry t into Δⁿ⁺¹, i and j + 1 are at most n + 1 as i ≤ j ≤ n",
					"euclidean_codegeneracy(i, t) ∈ euclidean_simplex(n + 1) ∧ "+
						"euclidean_codegeneracy(j + 1, t) ∈ euclidean_simplex(n + 1)",
					ByArith(
						inSimplex,
						given[0],
						given[1],
						euclidean_simplex.CodegeneracySimplex.At(above, i, t),
						euclidean_simplex.CodegeneracySimplex.At(above, b.TermAs[Nat]("j + 1"), t)))
				spatial := b.Have(
					"sʲ sⁱ = sⁱ sʲ⁺¹ at t",
					"euclidean_codegeneracy(j, euclidean_codegeneracy(i, t)) = "+
						"euclidean_codegeneracy(i, euclidean_codegeneracy(j + 1, t))",
					By(given[0], euclidean_simplex.CodegeneracyCodegeneracy.At(i, j), functions.ComposeApply))
				time := b.Have(
					"the time of sⁱ(t) is the sum of t's first j + 2 places",
					"Σ_{k<j + 1} euclidean_codegeneracy(i, t, k) = Σ_{k<j + 1 + 1} t(k)",
					ByArith(given[0], euclidean_simplex.CodegeneracySum.At(i, t, j)))
				b.Show(
					"so the two prism values at t agree",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(spatial, time))
			}))
		degeneraciesAbove := a.Have(
			"sᵢ hⱼ = hⱼ sᵢ₋₁ for i > j: sʲ sⁱ = sⁱ⁻¹ sʲ, and before place i the codegeneracy is t",
			Statement{
				Binders:    "∀n i j:num. ∀x:((num → real) → A).",
				Hypotheses: []string{"j < i", "i ≤ n + 1"},
				Conclusion: "smooth_singular_set(N).s(n + 1, i, «prism»(H, n, j, x)) = " +
					"«prism»(H, n + 1, j, smooth_singular_set(M).s(n, i - 1, x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.FixAs[simplexMap]("x")
				given := b.Conjuncts(
					b.Assume(),
					"j < i",
					"i ≤ n + 1")
				b.Do(Simp(Fwd(SingularSetDef), Fwd(simplicial_set.SimplicialDegeneracyDef)))
				b.Do(Simp(Fwd(functions.NormalizeOnEqIff)))
				t := b.FixAs[point]("t")
				inSimplex := b.Assume()
				above := b.TermAs[Nat]("n + 1")
				lands := b.Have(
					"sⁱ and sʲ carry t into Δⁿ⁺¹, j < i ≤ n + 1",
					"euclidean_codegeneracy(i, t) ∈ euclidean_simplex(n + 1) ∧ "+
						"euclidean_codegeneracy(j, t) ∈ euclidean_simplex(n + 1)",
					ByArith(
						inSimplex,
						given[0],
						given[1],
						euclidean_simplex.CodegeneracySimplex.At(above, i, t),
						euclidean_simplex.CodegeneracySimplex.At(above, j, t)))
				below := b.TermAs[Nat]("i - 1")
				shifted := b.Have(
					"j ≤ i − 1, and i − 1 + 1 is i",
					"j ≤ i - 1 ∧ i - 1 + 1 = i",
					ByArith(given[0]))
				spatial := b.Have(
					"sʲ sⁱ = sⁱ⁻¹ sʲ at t",
					"euclidean_codegeneracy(j, euclidean_codegeneracy(i, t)) = "+
						"euclidean_codegeneracy(i - 1, euclidean_codegeneracy(j, t))",
					By(shifted, euclidean_simplex.CodegeneracyCodegeneracy.At(j, below), functions.ComposeApply))
				time := b.Have(
					"before place i the codegeneracy is t, so the times agree",
					"Σ_{k<j + 1} euclidean_codegeneracy(i, t, k) = Σ_{k<j + 1} t(k)",
					ByArith(given[0], euclidean_simplex.CodegeneracySumBelow.At(i, t, b.TermAs[Nat]("j + 1"))))
				b.Show(
					"so the two prism values at t agree",
					Simp(Fwd(functions.ComposeApply)),
					Simp(Fwd(functions.NormalizeOnIn), Fwd(lands)),
					By(spatial, time))
			}))
		a.Show(
			"the prisms meet every condition of a simplicial homotopy from F to G",
			By(
				mapF,
				mapG,
				closure,
				start,
				end,
				facesBelow,
				facesBetween,
				facesAbove,
				degeneraciesBelow,
				degeneraciesAbove,
				simplicial_homotopy.SimplicialHomotopy))
	}),
})}

// HomotopyChainHomotopy — a smooth homotopy from f to g induces a chain
// homotopy between the chain maps of f and g on smooth singular chains: its
// prism simplices are a simplicial homotopy of the smooth singular sets from
// F = singular_map(f) to G = singular_map(g) (PrismSimplicialHomotopy), and a
// simplicial homotopy gives the chain homotopy that sends a chain to the
// alternating sum of its prisms. That last step is the card
// simplicial_module.SimplicialHomotopyChainHomotopy, which this member
// stands on.
var HomotopyChainHomotopy = homotopyChainHomotopyThm{family.Add(registry.ProofEntry{
	Name: "HomotopyChainHomotopy",
	Key:  "prop_6d463c1885a95637",
	Reading: "The homotopy is smooth on an open time neighbourhood of [0, 1]. No " +
		"compactness of the source manifold is required; every prism is compact separately.",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀N:manifold_ops(B). " +
				"∀f g:(A → B). " +
				"∀J:set(num → real). " +
				"∀H:(prod(A, num → real) → B).",
			Hypotheses: []string{
				"J ∈ euclidean_topology(1)",
				"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
				"smooth_manifold_map(«cylinder manifold»(M, J), N, H)",
				"∀x:A. x ∈ ⋃M.topology ⇒ H((x, «time point»(&0))) = f(x) ∧ H((x, «time point»(&1))) = g(x)",
			},
			Conclusion: "∃h:(num → (((num → real) → A) → real) → ((num → real) → B) → real). " +
				"    chain_homotopy(real_ring, " +
				"        smooth_singular_complex(M), " +
				"        smooth_singular_complex(N), " +
				"        (λj:num. free_pushforward(real_ring, singular_map(f, j))), " +
				"        (λj:num. free_pushforward(real_ring, singular_map(g, j))), " +
				"        h)",
		},
		func(
			a *Argument,
			M *Expr[smooth_manifold.ManifoldOps[A]],
			N *Expr[smooth_manifold.ManifoldOps[B]],
			f, g *Arrow[A, B],
			J *Expr[Set[point]],
			H *Arrow[Prod[A, point], B],
			open, unitTimes, smooth, ends Fact,
		) {
			homotopy := a.Have(
				"the prism simplices of H are a simplicial homotopy from F to G",
				"simplicial_homotopy(smooth_singular_set(M), "+
					"    smooth_singular_set(N), "+
					"    singular_map(f), "+
					"    singular_map(g), "+
					"    «prism»(H))",
				By(open, unitTimes, smooth, ends, PrismSimplicialHomotopy))
			a.Take(a.Term("λn:num. λu:(((num → real) → A) → real). " +
				"    module_sum(fun_add, " +
				"        fun_zero, " +
				"        0 .. n, " +
				"        λj:num. fun_smul(alternating_sign(j), free_pushforward(real_ring, «prism»(H, n, j), u)))"))
			a.Show(
				"the alternating sum of the prisms' pushforwards is the chain homotopy a simplicial homotopy gives",
				Simp(Fwd(ChainComplexDef)),
				By(
					homotopy,
					real_ring.CommRingOn,
					simplicial_module.SimplicialHomotopyChainHomotopy.At(
						a.TermAs[module_record.RingOps[Real]]("real_ring"),
						a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("smooth_singular_set(M)"),
						a.TermAs[simplicial_set.SimplicialOps[Fun[point, B]]]("smooth_singular_set(N)"),
						a.TermAs[Fun2[Nat, simplexMap, Fun[point, B]]]("singular_map(f)"),
						a.TermAs[Fun2[Nat, simplexMap, Fun[point, B]]]("singular_map(g)"),
						a.TermAs[Fun3[Nat, Nat, simplexMap, Fun[point, B]]]("«prism»(H)"))))
		}),
})}

// HomotopyInvariance — smoothly homotopic maps induce the same map on smooth
// singular cohomology. The ends f and g of the homotopy are smooth, each the
// homotopy read on a slice M × {t} (smooth_manifold.SmoothProductSlice); so
// their singular maps are simplicial, and their pushforwards of smooth chains
// are chain homotopic (HomotopyChainHomotopy), so they pull cohomology back
// alike (singular_cohomology.ChainHomotopicPullback).
var HomotopyInvariance = homotopyInvarianceThm{family.Add(registry.ProofEntry{
	Name: "HomotopyInvariance",
	Key:  "prop_651a8fa1a227c573",
	Build: family.Theorem(
		Statement{
			Binders: "∀M:smooth_manifold_on(A). " +
				"∀N:manifold_ops(B). " +
				"∀f g:(A → B). " +
				"∀J:set(num → real). " +
				"∀H:(prod(A, num → real) → B). " +
				"∀k:num. " +
				"∀s:set(((num → real) → B) → real).",
			Hypotheses: []string{
				"J ∈ euclidean_topology(1)",
				"∀t:real. &0 ≤ t ∧ t ≤ &1 ⇒ «time point»(t) ∈ J",
				"smooth_manifold_map(«cylinder manifold»(M, J), N, H)",
				"∀x:A. x ∈ ⋃M.topology ⇒ H((x, «time point»(&0))) = f(x) ∧ H((x, «time point»(&1))) = g(x)",
				"s ∈ smooth_singular_cohomology_module(N, k).carrier",
			},
			Conclusion: "smooth_singular_cohomology_pullback(M, f, k, s) = " +
				"smooth_singular_cohomology_pullback(M, g, k, s)",
		},
		func(
			a *Argument,
			manifold Fact,
			N *Expr[smooth_manifold.ManifoldOps[B]],
			f, g *Arrow[A, B],
			J *Expr[Set[point]],
			H *Arrow[Prod[A, point], B],
			k *Expr[Nat],
			s *Expr[Set[Fun[Fun[point, B], Real]]],
			open, interval, smoothH, ends, class Fact,
		) {
			smoothF := a.Have(
				"f is smooth, H on the slice at time 0",
				"smooth_manifold_map(M, N, f)",
				By(
					open,
					smoothH,
					ends,
					interval.At(a.TermAs[Real]("&0")),
					Read(smooth_manifold.SmoothProductSlice, manifold).At(
						N, J, H, a.TermAs[point]("«time point»(&0)")),
					smooth_manifold.SmoothMapCongruence))
			smoothG := a.Have(
				"g is smooth, H on the slice at time 1",
				"smooth_manifold_map(M, N, g)",
				By(
					open,
					smoothH,
					ends,
					interval.At(a.TermAs[Real]("&1")),
					Read(smooth_manifold.SmoothProductSlice, manifold).At(
						N, J, H, a.TermAs[point]("«time point»(&1)")),
					smooth_manifold.SmoothMapCongruence))
			_, homotopy := a.Obtain(
				"the homotopy gives a chain homotopy h between the pushforwards along f and g",
				"∃h:(num → (((num → real) → A) → real) → ((num → real) → B) → real). "+
					"    chain_homotopy(real_ring, "+
					"        smooth_singular_complex(M), "+
					"        smooth_singular_complex(N), "+
					"        λj:num. free_pushforward(real_ring, singular_map(f, j)), "+
					"        λj:num. free_pushforward(real_ring, singular_map(g, j)), "+
					"        h)",
				By(manifold, open, interval, smoothH, ends, HomotopyChainHomotopy))
			a.Show(
				"maps whose pushforwards are chain homotopic pull cohomology back alike",
				Simp(Fwd(CohomologyPullbackDef)),
				By(
					a.Simplified(class, Fwd(CohomologyModuleDef), Fwd(cochain_complex.CohomologyClassCarrier)),
					a.Simplified(homotopy, Fwd(ChainComplexDef)),
					smoothF,
					smoothG,
					SmoothSingularMap,
					singular_cohomology.ChainHomotopicPullback))
		}),
})}
