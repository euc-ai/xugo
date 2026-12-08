// first_classes.go — the first Čech cohomology of a presheaf of modules over an
// object U. A class is the set of covering cocycles compatible with one of
// them: two cocycles are compatible when they become cohomologous on a common
// refinement. Compatibility is an equivalence, a class is zero exactly when
// its cocycle is a coboundary on its own family, and three classes have
// representatives on one covering family, where the module operations of
// classes are those of cocycles; so the classes form a module.

package first_cech

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// firstCechClass is the Go type of a first Čech class: a set of pairs of a
// covering family and a cochain on it.
type firstCechClass[D TypePhantom] = Set[Prod[Set[M], Fun[overlapTuple, D]]]

// FirstCechRepresented — a set is a first Čech class over U exactly when it
// is the class of a 1-cocycle on some covering family of U.
var FirstCechRepresented = firstCechRepresentedThm{family.Add(registry.ProofEntry{
	Name: "FirstCechRepresented",
	Key:  "prop_9b7da0cb417c49c4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))).",
		Conclusion: "γ∈«first».carrier ⇔ " +
			"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ γ=«class»(S,c)",
	}, func(b *Argument) {
		b.Show(
			"the carrier collects the classes of covering cocycles",
			Simp(Fwd(SiteFirstCohomologyDef), Fwd(module_record.ModCarrierDef)),
			BySets())
	}),
})}

// FirstCechClassMembership — a pair (T, d) lies in the class of (S, c)
// exactly when T covers U, d is a 1-cocycle on T, and the two cocycles are
// compatible.
var FirstCechClassMembership = firstCechClassMembershipThm{family.Add(registry.ProofEntry{
	Name: "FirstCechClassMembership",
	Key:  "prop_10fd3a4fff87e935",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Conclusion: "(T,d)∈«class»(S,c) ⇔ T∈J(U) ∧ d∈cocycles(«cech»(T),1) ∧ «compatible»(S,c,T,d)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "admissible", Text: "λY:set(M). λe:(prod(num,num→prod(M,M))→D). " +
				"    Y∈J(U) ∧ e∈cocycles(«cech»(Y),1) ∧ «compatible»(S,c,Y,e)"},
		},
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		_ *Expr[A],
		_, T *Expr[Set[M]],
		_, d *Arrow[overlapTuple, D],
	) {
		type representative = Prod[Set[M], Fun[overlapTuple, D]]
		b.Do(Simp(
			Fwd(SiteCechClassDef),
			Fwd(set_basic.SetMemberDef.Inst[representative]()),
			Fwd(set_basic.SetComprehensionDef.Inst[representative]()),
			Fwd(set_basic.ComprehensionSpecDef.Inst[representative]())))
		b.Iff()
		b.Forward(
			"the chosen representative has the specified coordinates",
			func(c *Argument, in Fact) {
				Y, e, rep := c.Obtain2As[Set[M], Fun[overlapTuple, D]](
					"read the pair that represents the class member",
					"∃Y:set(M). ∃e:(prod(num,num→prod(M,M))→D). (T,d)=(Y,e) ∧ «admissible»(Y,e)",
					By(in))
				eq := c.Have(
					"the two coordinates of the pairs are equal",
					"T=Y ∧ d=e",
					By(rep, pairs.PairEq.At(T, d, Y, e)))
				c.Show(
					"the specified coordinates satisfy the class criterion",
					By(eq, rep))
			})
		b.Backward(
			"the pair satisfying the criterion belongs to the class",
			func(c *Argument, in Fact) {
				c.Take(T)
				c.Take(d)
				c.Show(
					"use the specified representative itself",
					By(in))
			})
	}),
})}

// firstCechEquivalentSymmetric — compatibility of covering 1-cocycles is
// symmetric: the common refinement and the equality of the refined cosets
// read both ways.
var firstCechEquivalentSymmetric = firstCechEquivalentSymmetricThm{family.Add(registry.ProofEntry{
	Name: "firstCechEquivalentSymmetric",
	Key:  "prop_4e6c9a58cc73bde1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(T),1)",
			"«compatible»(S,c,T,d)",
		},
		Conclusion: "«compatible»(T,d,S,c)",
		Abbrev: Abbrev{
			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "coset", Text: "λW:set(M). λv:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(W).add,v,coboundaries(«cech»(W),1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module presheaf",
			"the object",
			"the first cover",
			"the second cover",
			"the first cocycle",
			"the second cocycle",
			"the refinement witness")
		coverage, object, refinementWitness := hypotheses[0], hypotheses[2], hypotheses[7]
		arrows := b.Have(
			"each cover is a family of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				in := e.Assume()
				e.Show(
					"members are morphisms",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(f *Argument) {
						u := f.FixAs[M]("u")
						f.Show(
							"apply the covering arrow law",
							By(coverage, in, object, f.Assume(), site.CoverageArrows.At(C, J, U, Y, u)))
					}))
			}))
		W, ρ, σ, w := b.Unpack3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			refinementWitness, "W", "ρ", "σ")
		c1 := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,ρ,c)")
		d1 := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,σ,d)")
		cochain := b.Have(
			"the pullbacks are cocycles of the common cover",
			"cochain_complex(R,«cech»(W)) ∧ "+
				"site_cech_refinement(C,F,W,ρ,c)∈cocycles(«cech»(W),1) ∧ "+
				"site_cech_refinement(C,F,W,σ,d)∈cocycles(«cech»(W),1)",
			By(
				given,
				w,
				arrows.At(S),
				arrows.At(T),
				arrows.At(W),
				cech_complex.SiteCechComplex.At(R, C, F, res, W),
				CechRefinementCoset.At(R, C, F, res, S, W, ρ, c),
				CechRefinementCoset.At(R, C, F, res, T, W, σ, d)))
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(W)")
		agree := b.Have(
			"the two pulled classes coincide",
			"«coset»(W,site_cech_refinement(C,F,W,ρ,c))=«coset»(W,site_cech_refinement(C,F,W,σ,d))",
			By(cochain, w, cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), c1, d1)))
		b.Take(W)
		b.Take(σ)
		b.Take(ρ)
		b.Show(
			"the same equality of cosets gives the reversed witness",
			By(w, cochain, agree, cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), d1, c1)))
	}),
})}

// firstCechEquivalentTransitive — compatibility of covering 1-cocycles is
// transitive: refine the two comparison families to one, where homotopic
// refinements give one coset.
var firstCechEquivalentTransitive = firstCechEquivalentTransitiveThm{family.Add(registry.ProofEntry{
	Name: "firstCechEquivalentTransitive",
	Key:  "prop_7e1a2018c9c92a81",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T V:set(M). " +
			"∀c d e:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"V∈J(U)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(T),1)",
			"e∈cocycles(«cech»(V),1)",
			"«compatible»(S,c,T,d)",
			"«compatible»(T,d,V,e)",
		},
		Conclusion: "«compatible»(S,c,V,e)",
		Abbrev: Abbrev{
			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "coset", Text: "λW:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(W).add,c,coboundaries(«cech»(W),1))"},
			{Name: "composite", Text: "λρ:(M→prod(M,M)). λδ:(M→prod(M,M)). λf:M. " +
				"    (fst(ρ(fst(δ(f)))),C.compose(snd(ρ(fst(δ(f)))),snd(δ(f))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T, V *Expr[Set[M]],
		c, d, e *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module presheaf",
			"the object",
			"the first cover",
			"the middle cover",
			"the last cover",
			"the first cocycle",
			"the middle cocycle",
			"the last cocycle",
			"the first compatibility",
			"the second compatibility")
		coverage, modulePresheaf, object, firstCompatibility, secondCompatibility :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[9], hypotheses[10]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"a cover consists of site morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(f *Argument) {
				Y := f.FixAs[Set[M]]("Y")
				in := f.Assume()
				f.Show(
					"covering arrows are morphisms",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(g *Argument) {
						u := g.FixAs[M]("u")
						g.Show(
							"use the coverage axiom",
							By(coverage, object, in, g.Assume(), site.CoverageArrows.At(C, J, U, Y, u)))
					}))
			}))
		Y, ρ, σ, left := b.Unpack3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			firstCompatibility, "Y", "ρ", "σ")
		Z, τ, μ, right := b.Unpack3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			secondCompatibility, "Z", "τ", "μ")
		W, η, ζ, common := b.Obtain3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			"choose a common refinement of the two comparison covers",
			"∃W:set(M). ∃η ζ:(M→prod(M,M)). W∈J(U) ∧ site_refinement(C,Y,W,η) ∧ site_refinement(C,Z,W,ζ)",
			By(given, left, right, site.CommonCoverRefinement.At(C, J, U, Y, Z)))
		one := b.Ctx().Nat(1)
		Qy := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(Y)")
		Qz := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(Z)")
		equalY := b.Have(
			"c and d have one coset on Y",
			"«coset»(Y,site_cech_refinement(C,F,Y,ρ,c))=«coset»(Y,site_cech_refinement(C,F,Y,σ,d))",
			By(
				given,
				left,
				arrows.At(S),
				arrows.At(T),
				arrows.At(Y),
				cech_complex.SiteCechComplex.At(R, C, F, res, Y),
				CechRefinementCoset.At(R, C, F, res, S, Y, ρ, c),
				CechRefinementCoset.At(R, C, F, res, T, Y, σ, d),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					Qy,
					one,
					b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,Y,ρ,c)"),
					b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,Y,σ,d)"))))
		first := b.Have(
			"refining further to W keeps the cosets of c and d equal",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(ρ,η),c))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(σ,η),d)) ∧ "+
				"site_cech_refinement(C,F,W,«composite»(ρ,η),c)∈cocycles(«cech»(W),1) ∧ "+
				"site_cech_refinement(C,F,W,«composite»(σ,η),d)∈cocycles(«cech»(W),1)",
			By(
				given,
				left,
				common,
				arrows.At(S),
				arrows.At(T),
				arrows.At(Y),
				arrows.At(W),
				equalY,
				cechCompositeRefinementCoset.At(R, C, F, res, S, Y, W, ρ, η, c),
				cechCompositeRefinementCoset.At(R, C, F, res, T, Y, W, σ, η, d)))
		equalZ := b.Have(
			"d and e have one coset on Z",
			"«coset»(Z,site_cech_refinement(C,F,Z,τ,d))=«coset»(Z,site_cech_refinement(C,F,Z,μ,e))",
			By(
				given,
				right,
				arrows.At(T),
				arrows.At(V),
				arrows.At(Z),
				cech_complex.SiteCechComplex.At(R, C, F, res, Z),
				CechRefinementCoset.At(R, C, F, res, T, Z, τ, d),
				CechRefinementCoset.At(R, C, F, res, V, Z, μ, e),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					Qz,
					one,
					b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,Z,τ,d)"),
					b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,Z,μ,e)"))))
		second := b.Have(
			"refining further to W keeps the cosets of d and e equal",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(τ,ζ),d))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(μ,ζ),e)) ∧ "+
				"site_cech_refinement(C,F,W,«composite»(τ,ζ),d)∈cocycles(«cech»(W),1) ∧ "+
				"site_cech_refinement(C,F,W,«composite»(μ,ζ),e)∈cocycles(«cech»(W),1)",
			By(
				given,
				right,
				common,
				arrows.At(T),
				arrows.At(V),
				arrows.At(Z),
				arrows.At(W),
				equalZ,
				cechCompositeRefinementCoset.At(R, C, F, res, T, Z, W, τ, ζ, d),
				cechCompositeRefinementCoset.At(R, C, F, res, V, Z, W, μ, ζ, e)))
		firstMap := b.TermAs[Fun[M, Prod[M, M]]]("«composite»(ρ,η)")
		leftMiddleMap := b.TermAs[Fun[M, Prod[M, M]]]("«composite»(σ,η)")
		rightMiddleMap := b.TermAs[Fun[M, Prod[M, M]]]("«composite»(τ,ζ)")
		lastMap := b.TermAs[Fun[M, Prod[M, M]]]("«composite»(μ,ζ)")
		factors := b.Have(
			"the composite outer and middle maps are refinements into the common cover",
			"site_refinement(C,S,W,«composite»(ρ,η)) ∧ "+
				"site_refinement(C,T,W,«composite»(σ,η)) ∧ "+
				"site_refinement(C,T,W,«composite»(τ,ζ)) ∧ "+
				"site_refinement(C,V,W,«composite»(μ,ζ))",
			By(
				given,
				left,
				right,
				common,
				siteCategory,
				arrows.At(S),
				arrows.At(T),
				arrows.At(V),
				arrows.At(Y),
				arrows.At(Z),
				cech_refinement.CechRefinementCompose.At(C, F, S, Y, W, ρ, η),
				cech_refinement.CechRefinementCompose.At(C, F, T, Y, W, σ, η),
				cech_refinement.CechRefinementCompose.At(C, F, T, Z, W, τ, ζ),
				cech_refinement.CechRefinementCompose.At(C, F, V, Z, W, μ, ζ)))
		middle := b.Have(
			"the two middle cosets agree by refinement homotopy",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(σ,η),d))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(τ,ζ),d))",
			By(
				given,
				common,
				factors,
				arrows.At(T),
				arrows.At(W),
				cechRefinementCosetsAgree.At(R, C, F, res, T, W, leftMiddleMap, rightMiddleMap, d)))
		outer := b.Have(
			"the initial and final cosets now agree",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(ρ,η),c))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(μ,ζ),e))",
			By(first, middle, second))
		origin := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,«composite»(ρ,η),c)")
		end := b.TermAs[Fun[overlapTuple, D]]("site_cech_refinement(C,F,W,«composite»(μ,ζ),e)")
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(W)")
		b.Take(W)
		b.Take(firstMap)
		b.Take(lastMap)
		b.Show(
			"their difference is a boundary on the common cover",
			By(
				modulePresheaf,
				common,
				factors,
				first,
				second,
				outer,
				arrows.At(W),
				cech_complex.SiteCechComplex.At(R, C, F, res, W),
				cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), origin, end)))
	}),
})}

// FirstCechClassOwnRepresentative — a covering 1-cocycle lies in its own
// class, by the identity refinement of its family.
var FirstCechClassOwnRepresentative = firstCechClassOwnRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "FirstCechClassOwnRepresentative",
	Key:  "prop_1f863df04cfaed7c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"c∈cocycles(«cech»(S),1)",
		},
		Conclusion: "(S,c)∈«class»(S,c)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		one := b.Ctx().Nat(1)
		id := b.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module presheaf",
			"the object",
			"the cover",
			"the first cocycle")
		coverage, firstCocycle := hypotheses[0], hypotheses[4]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"the cover is a family of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(d *Argument) {
				f := d.FixAs[M]("f")
				d.Show(
					"use the covering arrow law",
					By(coverage, given, d.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		ref := b.Have(
			"the cover refines itself by identity legs",
			"site_refinement(C,S,S,«identity refinement»)",
			By(siteCategory, arrows, cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		terms := b.Have(
			"the cocycle is a cochain in degree one",
			"c∈site_cech_terms(C,F,res,S,1)",
			By(firstCocycle, cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c)))
		pull := b.Have(
			"the identity refinement preserves the cocycle",
			"site_cech_refinement(C,F,S,«identity refinement»,c)=c",
			By(siteCategory, arrows, terms, cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		boundary := b.Have(
			"the difference of the cocycle with itself is a boundary",
			"«cech»(S).add(c,«cech»(S).neg(c))∈coboundaries(«cech»(S),1)",
			By(
				given,
				arrows,
				cech_complex.SiteCechComplex.At(R, C, F, res, S),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(S)"),
					b.Ctx().Nat(1),
					c,
					c)))
		compat := b.Have(
			"the identity refinement shows the cocycle agrees with itself",
			"«compatible»(S,c,S,c)",
			Derive(func(d *Argument) {
				d.Take(S)
				d.Take(id)
				d.Take(id)
				d.Show(
					"the difference on this cover is a boundary",
					By(Normalized, given, ref, pull, boundary))
			}))
		b.Show(
			"the original cocycle lies in its class",
			By(given, compat, FirstCechClassMembership.At(R, C, J, F, res, U, S, S, c, c)))
	}),
})}

// FirstCechClassEquality — two covering 1-cocycles have the same class
// exactly when they are compatible.
var FirstCechClassEquality = firstCechClassEqualityThm{family.Add(registry.ProofEntry{
	Name: "FirstCechClassEquality",
	Key:  "prop_bf5b2dddf6810b6d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(T),1)",
		},
		Conclusion: "«class»(S,c)=«class»(T,d) ⇔ «compatible»(S,c,T,d)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		b.Iff()
		b.Forward(
			"equal classes contain the final cocycle in the initial class",
			func(e *Argument, eq Fact) {
				e.Show(
					"read membership of the representative in either class",
					By(
						given,
						eq,
						FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, T, d),
						FirstCechClassMembership.At(R, C, J, F, res, U, S, T, c, d)))
			})
		b.Backward(
			"equivalent representatives give the same class",
			func(e *Argument, rel Fact) {
				rev := e.Have(
					"the compatibility also holds in reverse",
					"«compatible»(T,d,S,c)",
					By(given, rel, firstCechEquivalentSymmetric.At(R, C, J, F, res, U, S, T, c, d)))
				e.Show(
					"the two classes contain the same pairs",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(f *Argument) {
						x := f.FixAs[Prod[Set[M], Fun[overlapTuple, D]]]("x")
						W := f.TermAs[Set[M]]("fst(x)")
						z := f.TermAs[Fun[overlapTuple, D]]("snd(x)")
						first := FirstCechClassMembership.At(R, C, J, F, res, U, S, W, c, z)
						second := FirstCechClassMembership.At(R, C, J, F, res, U, T, W, d, z)
						f.Iff()
						f.Forward(
							"compatibility passes through the first representative",
							func(g *Argument, in Fact) {
								g.Show(
									"apply transitivity to the final and initial representatives",
									By(
										given,
										in,
										rev,
										pairs.PairEta.At(x),
										first,
										second,
										firstCechEquivalentTransitive.At(R, C, J, F, res, U, T, S, W, d, c, z)))
							})
						f.Backward(
							"compatibility passes through the second representative",
							func(g *Argument, in Fact) {
								g.Show(
									"apply transitivity to the initial and final representatives",
									By(
										given,
										in,
										rel,
										pairs.PairEta.At(x),
										first,
										second,
										firstCechEquivalentTransitive.At(R, C, J, F, res, U, S, T, W, c, d, z)))
							})
					}))
			})
	}),
})}

// firstCechZeroClassesAgree — the zero cocycles of any two covering
// families of U have one class: both refine to the zero cocycle of a common
// refinement.
var firstCechZeroClassesAgree = firstCechZeroClassesAgreeThm{family.Add(registry.ProofEntry{
	Name: "firstCechZeroClassesAgree",
	Key:  "prop_d78001eb36354ab5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
		},
		Conclusion: "«class»(S,«cech»(S).zero)=«class»(T,«cech»(T).zero)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
		},
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S, T *Expr[Set[M]], given Fact) {
		one := b.Ctx().Nat(1)
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module presheaf",
			"the object",
			"the first cover",
			"the second cover")
		coverage, modulePresheaf, object := hypotheses[0], hypotheses[1], hypotheses[2]
		arrows := b.Have(
			"each cover is a family of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(c *Argument) {
				Y := c.FixAs[Set[M]]("Y")
				in := c.Assume()
				c.Show(
					"use the covering arrow law",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(d *Argument) {
						f := d.FixAs[M]("f")
						d.Show(
							"the cover member is a site morphism",
							By(coverage, object, in, d.Assume(), site.CoverageArrows.At(C, J, U, Y, f)))
					}))
			}))
		W, ρ, σ, common := b.Obtain3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
			"refine the two covers",
			"∃W:set(M). ∃ρ σ:(M→prod(M,M)). W∈J(U) ∧ site_refinement(C,S,W,ρ) ∧ site_refinement(C,T,W,σ)",
			By(given, site.CommonCoverRefinement.At(C, J, U, S, T)))
		zeros := b.Have(
			"the degree-one zeros of all covering families are cocycles",
			"∀Y:set(M). Y∈J(U) ⇒ «cech»(Y).zero∈cocycles(«cech»(Y),1)",
			Derive(func(c *Argument) {
				Y := c.FixAs[Set[M]]("Y")
				in := c.Assume()
				complex := c.Have(
					"the cover gives a cochain complex",
					"cochain_complex(R,«cech»(Y))",
					By(modulePresheaf, in, arrows.At(Y), cech_complex.SiteCechComplex.At(R, C, F, res, Y)))
				c.Show(
					"the cocycle submodule contains the zero",
					Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModZeroDef)),
					By(
						cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(one),
						submodule.SubmoduleZero.At(
							R,
							c.TermAs[ModuleOps[B, Fun[overlapTuple, D]]]("complex_module(«cech»(Y),1)"),
							c.TermAs[Set[Fun[overlapTuple, D]]]("cocycles(«cech»(Y),1)"))))
			}))
		zeroPull := b.Have(
			"refining to W sends the zero cochain to the zero cochain",
			Statement{
				Binders: "∀Y:set(M). ∀κ:(M → prod(M, M)).",
				Hypotheses: []string{
					"Y ∈ J(U)",
					"site_refinement(C, Y, W, κ)",
				},
				Conclusion: "site_cech_refinement(C, F, W, κ, «cech»(Y).zero) = «cech»(W).zero",
			},
			Derive(func(c *Argument) {
				Y := c.FixAs[Set[M]]("Y")
				κ := c.FixAs[Fun[M, Prod[M, M]]]("κ")
				in := c.Assume()
				hom := c.Have(
					"refinement is linear in degree one",
					"module_homomorphism( "+
						"    R,complex_module(«cech»(Y),1),complex_module(«cech»(W),1),site_cech_refinement(C,F,W,κ))",
					By(
						given,
						in,
						common,
						arrows.At(Y),
						arrows.At(W),
						cech_refinement.CechRefinementCochainMap.At(R, C, F, res, Y, W, κ),
						cochain_complex.CochainMapHom.At(
							R,
							c.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(Y)"),
							c.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(W)"),
							c.TermAs[Fun2[Nat, Fun[overlapTuple, D], Fun[overlapTuple, D]]](
								"λn:num. site_cech_refinement(C,F,W,κ)"),
							one)))
				c.Show(
					"a linear map keeps zero",
					Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModZeroDef)),
					By(module_homomorphism.HomZero.Read(hom)))
			}))
		lo, hi := zeroPull.At(S, ρ), zeroPull.At(T, σ)
		z := b.TermAs[Fun[overlapTuple, D]]("«cech»(W).zero")
		zeroDiff := b.Have(
			"the difference of the two zero cochains is a boundary",
			"«cech»(W).add(«cech»(W).zero,«cech»(W).neg(«cech»(W).zero))∈coboundaries(«cech»(W),1)",
			By(
				modulePresheaf,
				common,
				arrows.At(W),
				zeros.At(W),
				cech_complex.SiteCechComplex.At(R, C, F, res, W),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(W)"),
					b.Ctx().Nat(1),
					z,
					z)))
		agree := b.Have(
			"the zero cocycles agree on the common refinement",
			"«compatible»(S,«cech»(S).zero,T,«cech»(T).zero)",
			Derive(func(c *Argument) {
				c.Take(W)
				c.Take(ρ)
				c.Take(σ)
				c.Show(
					"use the zero pulled cochains",
					By(given, common, lo, hi, zeroDiff))
			}))
		b.Show(
			"the common refinement identifies the two zero classes",
			By(
				given,
				agree,
				zeros.At(S),
				zeros.At(T),
				At(
					FirstCechClassEquality,
					R,
					C,
					J,
					F,
					res,
					U,
					S,
					T,
					b.TermAs[Fun[overlapTuple, D]]("«cech»(S).zero"),
					b.TermAs[Fun[overlapTuple, D]]("«cech»(T).zero"))))
	}),
})}

// FirstCechZeroValue — the zero of the first Čech cohomology over U is the
// class of the zero cocycle of any covering family of U.
var FirstCechZeroValue = firstCechZeroValueThm{family.Add(registry.ProofEntry{
	Name: "FirstCechZeroValue",
	Key:  "prop_3dd490ff7c2ad551",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{"coverage(C,J)", "module_site_presheaf(R,C,F,res)", "U∈C.objects", "S∈J(U)"},
		Conclusion: "site_first_cohomology(R,C,J,F,res,U).zero=«class»(S,«cech»(S).zero)",
	}, func(b *Argument, R *Expr[RingOps[B]], C *Expr[CategoryOps[A, M]], J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]], res *Arrow2[M, D, D], U *Expr[A], S *Expr[Set[M]], given Fact) {
		agrees := b.Have(
			"all covering zeros yield the chosen class",
			"∀T:set(M). T∈J(U) ⇒ «class»(T,«cech»(T).zero)=«class»(S,«cech»(S).zero)",
			Derive(func(c *Argument) {
				T := c.FixAs[Set[M]]("T")
				c.Show(
					"apply zero-class agreement",
					By(given, c.Assume(), firstCechZeroClassesAgree.At(R, C, J, F, res, U, T, S)))
			}))
		b.Show(
			"the union of this constant nonempty family is the zero class",
			Simp(Fwd(SiteFirstCohomologyDef), Fwd(module_record.ModZeroDef), Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				c.FixAs[Prod[Set[M], Fun[overlapTuple, D]]]("w")
				c.Iff()
				c.Forward(
					"a member of the union belongs to one of the equal classes",
					func(d *Argument, in Fact) {
						witness := d.Have(
							"choose the class supplying this member",
							"∃T:set(M). T∈J(U) ∧ w∈«class»(T,«cech»(T).zero)",
							BySets(in))
						T, data := d.UnpackAs[Set[M]](witness, "T")
						d.Show(
							"use zero-class agreement",
							By(data, agrees.At(T)))
					})
				c.Backward(
					"the chosen class is one of the classes in the union",
					func(d *Argument, in Fact) {
						witness := d.Have(
							"the chosen cover supplies a class containing the element",
							"∃T:set(M). T∈J(U) ∧ w∈«class»(T,«cech»(T).zero)",
							Derive(func(e *Argument) {
								e.Take(S)
								e.Show(
									"use the chosen covering",
									By(in, given))
							}))
						d.Show(
							"include the element in the union",
							BySets(witness))
					})
			}))
	}),
})}

// FirstCechClassBoundary — the class of a covering 1-cocycle is zero
// exactly when the cocycle is a coboundary on its own family: refinement to
// a covering family is injective on first cohomology.
var FirstCechClassBoundary = firstCechClassBoundaryThm{family.Add(registry.ProofEntry{
	Name: "FirstCechClassBoundary",
	Key:  "prop_e0a2646cc87cb0b7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_sheaf(R,C,J,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"c∈cocycles(«cech»(S),1)",
		},
		Conclusion: "«class»(S,c)=site_first_cohomology(R,C,J,F,res,U).zero ⇔ c∈coboundaries(«cech»(S),1)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the module sheaf",
			"the base object",
			"the covering family",
			"the first cocycle")
		coverage, moduleSheaf, baseObject, coveringFamily, firstCocycle :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[4]
		presheaf := b.Have(
			"the sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(moduleSheaf, site.ModuleSiteSheafDef.At(R, C, J, F, res)))
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"every covering family consists of morphisms",
			"∀T:set(M). T∈J(U) ⇒ T⊆C.morphisms",
			Derive(func(d *Argument) {
				T := d.FixAs[Set[M]]("T")
				in := d.Assume()
				d.Show(
					"the covering arrow law gives morphism membership",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(e *Argument) {
						f := e.FixAs[M]("f")
						e.Show(
							"a covering arrow is a morphism",
							By(coverage, in, baseObject, e.Assume(), site.CoverageArrows.At(C, J, U, T, f)))
					}))
			}))
		allComplex := b.Have(
			"all covers have a cochain complex",
			"∀T:set(M). T∈J(U) ⇒ cochain_complex(R,«cech»(T))",
			Derive(func(d *Argument) {
				T := d.FixAs[Set[M]]("T")
				d.Show(
					"use the Čech complex over the cover",
					By(presheaf, d.Assume(), arrows.At(T), cech_complex.SiteCechComplex.At(R, C, F, res, T)))
			}))
		type Cochain = Fun[overlapTuple, D]
		one := b.Ctx().Nat(1)
		Q := b.TermAs[chain_complex.ComplexOps[B, Cochain]]("«cech»(S)")
		z := b.TermAs[Cochain]("«cech»(S).zero")
		zeros := b.Have(
			"the zero cochain of every cover is a first cocycle",
			"∀T:set(M). T∈J(U) ⇒ «cech»(T).zero∈cocycles(«cech»(T),1)",
			Derive(func(d *Argument) {
				T := d.FixAs[Set[M]]("T")
				in := d.Assume()
				complex := d.Have(
					"the chosen cover gives a cochain complex",
					"cochain_complex(R,«cech»(T))",
					By(in, allComplex.At(T)))
				sub := d.Have(
					"its first cocycles are a submodule",
					"submodule(R,complex_module(«cech»(T),1),cocycles(«cech»(T),1))",
					By(cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(one)))
				inZero := d.Have(
					"the zero of the first degree belongs to the cocycle submodule",
					"complex_module(«cech»(T),1).zero∈cocycles(«cech»(T),1)",
					By(
						sub,
						submodule.SubmoduleZero.At(R, d.TermAs[ModuleOps[B, Cochain]]("complex_module(«cech»(T),1)"),
							d.TermAs[Set[Cochain]]("cocycles(«cech»(T),1)"))))
				d.Show(
					"the degree module uses the complex zero",
					Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModZeroDef)),
					By(inZero))
			}))
		zeroCycle := b.Have(
			"the zero cochain is a first cocycle",
			"«cech»(S).zero∈cocycles(«cech»(S),1)",
			By(coveringFamily, zeros.At(S)))
		complex := b.Have(
			"the original cover gives a cochain complex",
			"cochain_complex(R,«cech»(S))",
			By(coveringFamily, allComplex.At(S)))
		degree := b.Have(
			"the first degree is a module",
			"module_on(R,complex_module(«cech»(S),1))",
			By(cochain_complex.CochainModules.Read(complex).At(one)))
		inDegree := b.Have(
			"the cocycle is an element of the first degree module",
			"c∈complex_module(«cech»(S),1).carrier",
			Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModCarrierDef)),
			BySets(firstCocycle, cochain_complex.CocyclesDef.At(Q, one)))
		diff := b.Have(
			"subtracting the zero cochain leaves the original cochain",
			"«cech»(S).add(c,«cech»(S).neg(«cech»(S).zero))=c",
			Derive(func(d *Argument) {
				addG := module.AddGroupOn.Read(degree)
				raw := d.Have(
					"the module difference from zero equals the original cochain",
					"complex_module(«cech»(S),1).add(c,complex_module(«cech»(S),1).neg(complex_module(«cech»(S),1).zero))=c",
					By(inDegree, group.InvOneOn.Read(addG), group.RightIdentityOn.Read(addG).AsFact().At(c)))
				d.Show(
					"the first term uses the complex operations",
					By(d.Simplified(
						raw,
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(module_record.ModZeroDef),
						Fwd(module_record.ModNegDef),
						Fwd(module_record.ModAddDef))))
			}))
		zeroValue := b.Have(
			"the zero class is represented on the given cover",
			"site_first_cohomology(R,C,J,F,res,U).zero=«class»(S,«cech»(S).zero)",
			By(given, presheaf, FirstCechZeroValue.At(R, C, J, F, res, U, S)))
		eq := b.Have(
			"equality with zero is common-refinement compatibility with the zero cocycle",
			"«class»(S,c)=site_first_cohomology(R,C,J,F,res,U).zero ⇔ «compatible»(S,c,S,«cech»(S).zero)",
			By(
				given,
				presheaf,
				zeroCycle,
				zeroValue,
				FirstCechClassEquality.At(R, C, J, F, res, U, S, S, c, z)))
		b.Iff()
		b.Forward(
			"a class zero on a refinement was already zero",
			func(d *Argument, vanishes Fact) {
				rel := d.Have(
					"the cocycle becomes a boundary on a common refinement",
					"«compatible»(S,c,S,«cech»(S).zero)",
					By(vanishes, eq))
				T, rho, sigma, common := d.Unpack3As[Set[M], Fun[M, Prod[M, M]], Fun[M, Prod[M, M]]](
					rel, "W", "ρ", "σ")
				T0 := d.TermAs[chain_complex.ComplexOps[B, Cochain]]("«cech»(W)")
				g := d.TermAs[Fun2[Nat, Cochain, Cochain]]("λn:num. site_cech_refinement(C,F,W,σ)")
				u := d.TermAs[Cochain]("site_cech_refinement(C,F,W,ρ,c)")
				mapZero := d.Have(
					"the refinement of the zero cocycle is zero",
					"site_cech_refinement(C,F,W,σ,«cech»(S).zero)=«cech»(W).zero",
					Derive(func(e *Argument) {
						linear := e.Have(
							"the second refinement is linear in degree one",
							"module_homomorphism( "+
								"    R,complex_module(«cech»(S),1),complex_module(«cech»(W),1),site_cech_refinement(C,F,W,σ))",
							By(
								presheaf,
								coveringFamily,
								common,
								arrows.At(S),
								arrows.At(T),
								cech_refinement.CechRefinementCochainMap.At(R, C, F, res, S, T, sigma),
								cochain_complex.CochainMapHom.At(R, Q, T0, g, one)))
						e.Show(
							"linearity preserves the degree zero value",
							Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModZeroDef)),
							By(module_homomorphism.HomZero.Read(linear)))
					}))
				pulled := d.Have(
					"the first refinement carries the cocycle and its coset to the target",
					"site_cech_refinement(C,F,W,ρ,c)∈cocycles(«cech»(W),1) ∧ "+
						"cohomology_map(«cech»(W),λn:num. site_cech_refinement(C,F,W,ρ),1,left_coset(«cech»(S).add,c,coboundaries(«cech»(S),1)))=left_coset( "+
						"    «cech»(W).add,site_cech_refinement(C,F,W,ρ,c),coboundaries(«cech»(W),1))",
					By(
						presheaf,
						given,
						common,
						arrows.At(S),
						arrows.At(T),
						CechRefinementCoset.At(R, C, F, res, S, T, rho, c)))
				targetEq := d.Have(
					"the pulled cocycle and the zero cocycle have the same coset",
					"left_coset(«cech»(W).add,site_cech_refinement(C,F,W,ρ,c),coboundaries(«cech»(W),1))=left_coset( "+
						"    «cech»(W).add,«cech»(W).zero,coboundaries(«cech»(W),1))",
					By(
						common,
						mapZero,
						pulled,
						allComplex.At(T),
						zeros.At(T),
						At(
							cochain_complex.CohomologyClassDifference,
							R,
							T0,
							b.Ctx().Nat(1),
							u,
							d.TermAs[Cochain]("«cech»(W).zero"))))
				mapZeroCoset := d.Have(
					"the first refinement maps the zero coset to the zero coset",
					"cohomology_map(«cech»(W),λn:num. site_cech_refinement(C,F,W,ρ),1,left_coset(«cech»(S).add,«cech»(S).zero,coboundaries(«cech»(S),1)))=left_coset( "+
						"    «cech»(W).add,«cech»(W).zero,coboundaries(«cech»(W),1))",
					By(
						presheaf,
						given,
						common,
						arrows.At(S),
						arrows.At(T),
						zeroCycle,
						targetEq,
						CechRefinementCoset.At(R, C, F, res, S, T, rho, z),
						cechRefinementCosetsAgree.At(R, C, F, res, S, T, rho, sigma, z),
						CechRefinementCoset.At(R, C, F, res, S, T, sigma, z),
						mapZero))
				targets := d.Have(
					"every member of the cover is an arrow into U",
					"∀f:M. f∈S ⇒ C.target(f)=U",
					Derive(func(e *Argument) {
						f := e.FixAs[M]("f")
						e.Show(
							"a covering arrow ends at the covered object",
							By(coverage, baseObject, coveringFamily, e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
					}))
				injective := d.Have(
					"refinement is injective on first cohomology",
					"injective_on(cohomology(«cech»(S),1),cohomology_map( "+
						"        «cech»(W),λn:num. site_cech_refinement(C,F,W,ρ),1))",
					By(
						presheaf,
						given,
						common,
						targets,
						arrows.At(S),
						arrows.At(T),
						cech_refinement.CechRefinementFirstInjective.At(R, C, F, res, S, T, rho, J, U)))
				cc := d.TermAs[Set[Cochain]]("left_coset(«cech»(S).add,c,coboundaries(«cech»(S),1))")
				zc := d.TermAs[Set[Cochain]]("left_coset(«cech»(S).add,«cech»(S).zero,coboundaries(«cech»(S),1))")
				same := d.Have(
					"injectivity identifies the two source cosets",
					"left_coset(«cech»(S).add,c,coboundaries(«cech»(S),1))=left_coset( "+
						"    «cech»(S).add,«cech»(S).zero,coboundaries(«cech»(S),1))",
					By(
						given,
						zeroCycle,
						allComplex.At(S),
						pulled,
						targetEq,
						mapZeroCoset,
						cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), c, z),
						cochain_complex.InCohomology.At(R, Q, b.Ctx().Nat(1), cc),
						cochain_complex.InCohomology.At(R, Q, b.Ctx().Nat(1), zc),
						d.Unfolded(injective, functions.InjectiveOnDef).At(cc, zc)))
				d.Show(
					"a cocycle in the zero coset is a boundary",
					By(
						firstCocycle,
						zeroCycle,
						complex,
						same,
						diff,
						cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), c, z)))
			})
		b.Backward(
			"a boundary represents the zero class already on its own cover",
			func(d *Argument, boundary Fact) {
				id := d.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
				ref := d.Have(
					"the identity refinement is valid",
					"site_refinement(C,S,S,«identity refinement»)",
					By(
						coveringFamily,
						siteCategory,
						arrows.At(S),
						cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
				term := d.Have(
					"both cochains are in degree one",
					"c∈site_cech_terms(C,F,res,S,1) ∧ «cech»(S).zero∈site_cech_terms(C,F,res,S,1)",
					By(
						firstCocycle,
						zeroCycle,
						cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
						cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, z)))
				compat := d.Have(
					"the identity maps exhibit agreement with zero",
					"«compatible»(S,c,S,«cech»(S).zero)",
					Derive(func(e *Argument) {
						e.Take(S)
						e.Take(id)
						e.Take(id)
						e.Show(
							"the difference on S is the given boundary",
							By(
								given,
								boundary,
								ref,
								diff,
								term,
								siteCategory,
								arrows.At(S),
								cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
					}))
				d.Show(
					"apply the zero-class criterion",
					By(compat, eq))
			})
	}),
})}

// firstCechPairCosetsOnRefinement — two pairs of covering cocycles with
// equal classes have, on one common refinement, refined cocycles with equal
// cosets in both pairs.
var firstCechPairCosetsOnRefinement = firstCechPairCosetsOnRefinementThm{family.Add(registry.ProofEntry{
	Name: "firstCechPairCosetsOnRefinement", Key: "prop_45ed9e30dfd2c32d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀c d x y:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(S),1)",
			"x∈cocycles(«cech»(T),1)",
			"y∈cocycles(«cech»(T),1)",
			"«class»(S,c)=«class»(T,x)",
			"«class»(S,d)=«class»(T,y)",
		},
		Conclusion: "∃W:set(M). ∃r s:(M→prod(M,M)). " +
			"    W∈J(U) ∧ " +
			"    site_refinement(C,S,W,r) ∧ " +
			"    site_refinement(C,T,W,s) ∧ " +
			"    «coset»(W,site_cech_refinement(C,F,W,r,c))=«coset»(W,site_cech_refinement(C,F,W,s,x)) ∧ " +
			"    «coset»(W,site_cech_refinement(C,F,W,r,d))=«coset»(W,site_cech_refinement(C,F,W,s,y))",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "coset", Text: "λW:set(M). λc:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(W).add,c,coboundaries(«cech»(W),1))"},
			{Name: "composite", Text: "λρ:(M→prod(M,M)). λτ:(M→prod(M,M)). λf:M. " +
				"    (fst(ρ(fst(τ(f)))),C.compose(snd(ρ(fst(τ(f)))),snd(τ(f))))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		c, d, x, y *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Ref = Fun[M, Prod[M, M]]
		type Co = Fun[overlapTuple, D]
		hypotheses := b.Conjuncts(
			given,
			"coverage",
			"module presheaf",
			"the object",
			"the first cover",
			"the second cover",
			"the first cocycle",
			"the second cocycle",
			"the third cocycle",
			"the fourth cocycle",
			"the first classes agree",
			"the second classes agree")
		coverage, modulePresheaf, object, firstCover, secondCover, firstCocycle, secondCocycle, thirdCocycle, fourthCocycle, firstClassesAgree, secondClassesAgree :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9],
			hypotheses[10]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"covers of U consist of morphisms",
			"∀V:set(M). V∈J(U) ⇒ V⊆C.morphisms",
			Derive(func(a *Argument) {
				V := a.FixAs[Set[M]]("V")
				cover := a.Assume()
				a.Show(
					"each arrow belongs to the category",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(e *Argument) {
						f := e.FixAs[M]("f")
						e.Show(
							"use the covering-arrow law",
							By(coverage, object, cover, e.Assume(), site.CoverageArrows.At(C, J, U, V, f)))
					}))
			}))
		left := b.Have(
			"the first equality is witnessed on a comparison cover",
			"«compatible»(S,c,T,x)",
			By(
				coverage,
				modulePresheaf,
				object,
				firstCover,
				secondCover,
				firstCocycle,
				thirdCocycle,
				firstClassesAgree,
				FirstCechClassEquality.At(R, C, J, F, res, U, S, T, c, x)))
		right := b.Have(
			"the second equality is witnessed on a comparison cover",
			"«compatible»(S,d,T,y)",
			By(
				coverage,
				modulePresheaf,
				object,
				firstCover,
				secondCover,
				secondCocycle,
				fourthCocycle,
				secondClassesAgree,
				FirstCechClassEquality.At(R, C, J, F, res, U, S, T, d, y)))
		Y, rho, sigma, ly := b.Unpack3As[Set[M], Ref, Ref](left, "Y", "ρ", "σ")
		Z, eta, zeta, rz := b.Unpack3As[Set[M], Ref, Ref](right, "Z", "η", "ζ")
		l := b.Conjuncts(
			ly,
			"the first comparison cover",
			"its map into S",
			"its map into T",
			"the first pair differs by a boundary")
		r := b.Conjuncts(
			rz,
			"the second comparison cover",
			"its map into S",
			"its map into T",
			"the second pair differs by a boundary")
		W, tau, mu, common := b.Obtain3As[Set[M], Ref, Ref](
			"choose one cover refining both comparison covers",
			"∃W:set(M). ∃τ μ:(M→prod(M,M)). W∈J(U) ∧ site_refinement(C,Y,W,τ) ∧ site_refinement(C,Z,W,μ)",
			By(coverage, object, l[0], r[0], site.CommonCoverRefinement.At(C, J, U, Y, Z)))
		w := b.Conjuncts(
			common,
			"the final cover",
			"it refines Y",
			"it refines Z")
		finalS := b.TermAs[Ref]("«composite»(ρ,τ)")
		finalT := b.TermAs[Ref]("«composite»(σ,τ)")
		factors := b.Have(
			"the composite refinements give maps from both initial covers",
			"site_refinement(C,S,W,«composite»(ρ,τ)) ∧ site_refinement(C,T,W,«composite»(σ,τ))",
			By(
				siteCategory,
				firstCover,
				secondCover,
				arrows.At(S),
				arrows.At(T),
				arrows.At(Y),
				l[0],
				l[1],
				l[2],
				w[1],
				cech_refinement.CechRefinementCompose.At(C, F, S, Y, W, rho, tau),
				cech_refinement.CechRefinementCompose.At(C, F, T, Y, W, sigma, tau)))
		first := b.Have(
			"on Y the refined c and x have one coset",
			"«coset»(Y,site_cech_refinement(C,F,Y,ρ,c))=«coset»(Y,site_cech_refinement(C,F,Y,σ,x))",
			By(
				modulePresheaf,
				firstCover,
				secondCover,
				l[0],
				l[1],
				l[2],
				l[3],
				firstCocycle,
				thirdCocycle,
				arrows.At(S),
				arrows.At(T),
				arrows.At(Y),
				cech_complex.SiteCechComplex.At(R, C, F, res, Y),
				CechRefinementCoset.At(R, C, F, res, S, Y, rho, c),
				CechRefinementCoset.At(R, C, F, res, T, Y, sigma, x),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					b.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(Y)"),
					b.Ctx().Nat(1),
					b.TermAs[Co]("site_cech_refinement(C,F,Y,ρ,c)"),
					b.TermAs[Co]("site_cech_refinement(C,F,Y,σ,x)"))))
		second := b.Have(
			"on Z the refined d and y have one coset",
			"«coset»(Z,site_cech_refinement(C,F,Z,η,d))=«coset»(Z,site_cech_refinement(C,F,Z,ζ,y))",
			By(
				modulePresheaf,
				firstCover,
				secondCover,
				r[0],
				r[1],
				r[2],
				r[3],
				secondCocycle,
				fourthCocycle,
				arrows.At(S),
				arrows.At(T),
				arrows.At(Z),
				cech_complex.SiteCechComplex.At(R, C, F, res, Z),
				CechRefinementCoset.At(R, C, F, res, S, Z, eta, d),
				CechRefinementCoset.At(R, C, F, res, T, Z, zeta, y),
				At(
					cochain_complex.CohomologyClassDifference,
					R,
					b.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(Z)"),
					b.Ctx().Nat(1),
					b.TermAs[Co]("site_cech_refinement(C,F,Z,η,d)"),
					b.TermAs[Co]("site_cech_refinement(C,F,Z,ζ,y)"))))
		firstCarried := b.Have(
			"the first equality persists on the final cover",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(ρ,τ),c))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(σ,τ),x))",
			By(
				modulePresheaf,
				firstCover,
				secondCover,
				l[0],
				w[0],
				arrows.At(S),
				arrows.At(T),
				arrows.At(Y),
				arrows.At(W),
				l[1],
				l[2],
				w[1],
				factors,
				firstCocycle,
				thirdCocycle,
				first,
				At(
					firstCechRefinementCosetsCarry, R, C, F, res, S, T, Y, W, rho, sigma, tau, finalS, finalT, c, x)))
		secondCarried := b.Have(
			"the second equality persists with the very same final refinements",
			"«coset»(W,site_cech_refinement(C,F,W,«composite»(ρ,τ),d))=«coset»(W,site_cech_refinement( "+
				"        C,F,W,«composite»(σ,τ),y))",
			By(
				modulePresheaf,
				firstCover,
				secondCover,
				r[0],
				w[0],
				arrows.At(S),
				arrows.At(T),
				arrows.At(Z),
				arrows.At(W),
				r[1],
				r[2],
				w[2],
				factors,
				secondCocycle,
				fourthCocycle,
				second,
				firstCechRefinementCosetsCarry.At(R, C, F, res, S, T, Z, W, eta, zeta, mu, finalS, finalT, d, y)))
		b.Take(W)
		b.Take(finalS)
		b.Take(finalT)
		b.Show(
			"the final refinements witness both equalities",
			By(w[0], factors, firstCarried, secondCarried))
	}),
})}

// firstCechClassOfEqualCosets — two 1-cocycles of one covering family with
// the same coset have the same class.
var firstCechClassOfEqualCosets = firstCechClassOfEqualCosetsThm{family.Add(registry.ProofEntry{
	Name: "firstCechClassOfEqualCosets", Key: "prop_1118b6226a12fd41",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{"coverage(C,J)", "module_site_presheaf(R,C,F,res)", "U∈C.objects", "S∈J(U)",
			"c∈cocycles(«cech»(S),1)", "d∈cocycles(«cech»(S),1)", "«coset»(S,c)=«coset»(S,d)"},
		Conclusion: "«class»(S,c)=«class»(S,d)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "coset", Text: "λY:set(M). λx:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(Y).add,x,coboundaries(«cech»(Y),1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		hypotheses := b.Conjuncts(
			given,
			"coverage",
			"module presheaf",
			"the object",
			"the cover",
			"the first cocycle",
			"the second cocycle",
			"the cosets agree")
		coverage, modulePresheaf, object, cover, firstCocycle, secondCocycle, cosetsAgree :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6]
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"the cover consists of morphisms",
			"S⊆C.morphisms",
			By(coverage, object, cover, site.CoveringFamilyArrows.At(C, J, U, S)))
		Q := b.TermAs[chain_complex.ComplexOps[B, Fun[overlapTuple, D]]]("«cech»(S)")
		complex := b.Have(
			"the cover gives a Čech complex",
			"cochain_complex(R,«cech»(S))",
			By(modulePresheaf, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		id := b.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
		ref := b.Have(
			"the identity refines the cover",
			"site_refinement(C,S,S,«identity refinement»)",
			By(siteCategory, arrows, cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		bound := b.Have(
			"the two cocycles differ by a coboundary",
			"«cech»(S).add(c,«cech»(S).neg(d))∈coboundaries(«cech»(S),1)",
			By(
				complex,
				firstCocycle,
				secondCocycle,
				cosetsAgree,
				cochain_complex.CohomologyClassDifference.At(R, Q, b.Ctx().Nat(1), c, d)))
		one := b.Ctx().Nat(1)
		cochains := b.Have(
			"the cocycles both are cochains in degree one",
			"c∈site_cech_terms(C,F,res,S,1) ∧ d∈site_cech_terms(C,F,res,S,1)",
			By(
				firstCocycle,
				secondCocycle,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, d)))
		unchanged := b.Have(
			"the identities leave both cocycles fixed",
			"site_cech_refinement(C,F,S,«identity refinement»,c)=c ∧ "+
				"site_cech_refinement(C,F,S,«identity refinement»,d)=d",
			By(siteCategory, arrows, cochains, cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		compatible := b.Have(
			"the original cover witnesses compatibility of the cocycles",
			"«compatible»(S,c,S,d)",
			Derive(func(e *Argument) {
				e.Take(S)
				e.Take(id)
				e.Take(id)
				e.Show(
					"both identity pullbacks differ by the given coboundary",
					By(cover, ref, bound, unchanged))
			}))
		b.Show(
			"compatible cocycles represent the same class",
			By(
				coverage,
				modulePresheaf,
				object,
				cover,
				firstCocycle,
				secondCocycle,
				compatible,
				FirstCechClassEquality.At(R, C, J, F, res, U, S, S, c, d)))
	}),
})}

// FirstCechCommonRepresentatives — any three first Čech classes over U have
// cocycle representatives on one covering family.
var FirstCechCommonRepresentatives = firstCechCommonRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "FirstCechCommonRepresentatives",
	Key:  "prop_1c70ce72c2ca4b01",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀γ δ η:set(prod(set(M),(prod(num,num→prod(M,M))→D))).",
		Hypotheses: []string{"coverage(C,J)", "module_site_presheaf(R,C,F,res)", "U∈C.objects",
			"γ∈«first».carrier", "δ∈«first».carrier", "η∈«first».carrier"},
		Conclusion: "∃V:set(M). ∃u v w:(prod(num,num→prod(M,M))→D). " +
			"    V∈J(U) ∧ " +
			"    u∈cocycles(«cech»(V),1) ∧ " +
			"    v∈cocycles(«cech»(V),1) ∧ " +
			"    w∈cocycles(«cech»(V),1) ∧ " +
			"    «class»(V,u)=γ ∧ " +
			"    «class»(V,v)=δ ∧ " +
			"    «class»(V,w)=η",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		γ, δ, η *Expr[firstCechClass[D]],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the coefficient presheaf",
			"the base object",
			"the first class",
			"the second class",
			"the third class")
		firstClass, secondClass, thirdClass := hypotheses[3], hypotheses[4], hypotheses[5]
		S, c, left := b.Obtain2As[Set[M], Co](
			"represent the first class",
			"∃S:set(M). ∃c:(prod(num,num→prod(M,M))→D). S∈J(U) ∧ c∈cocycles(«cech»(S),1) ∧ γ=«class»(S,c)",
			By(firstClass, FirstCechRepresented.At(R, C, J, F, res, U, γ)))
		T, d, middle := b.Obtain2As[Set[M], Co](
			"represent the second class",
			"∃T:set(M). ∃d:(prod(num,num→prod(M,M))→D). T∈J(U) ∧ d∈cocycles(«cech»(T),1) ∧ δ=«class»(T,d)",
			By(secondClass, FirstCechRepresented.At(R, C, J, F, res, U, δ)))
		W, e, right := b.Obtain2As[Set[M], Co](
			"represent the third class",
			"∃W:set(M). ∃e:(prod(num,num→prod(M,M))→D). W∈J(U) ∧ e∈cocycles(«cech»(W),1) ∧ η=«class»(W,e)",
			By(thirdClass, FirstCechRepresented.At(R, C, J, F, res, U, η)))
		P, rho, sigma, refST := b.Obtain3As[Set[M], Ref, Ref](
			"refine the first two covers",
			"∃P:set(M). ∃ρ σ:(M→prod(M,M)). P∈J(U) ∧ site_refinement(C,S,P,ρ) ∧ site_refinement(C,T,P,σ)",
			By(given, left, middle, site.CommonCoverRefinement.At(C, J, U, S, T)))
		V, phi, psi, refPW := b.Obtain3As[Set[M], Ref, Ref](
			"refine that cover together with the third cover",
			"∃V:set(M). ∃φ ψ:(M→prod(M,M)). V∈J(U) ∧ site_refinement(C,P,V,φ) ∧ site_refinement(C,W,V,ψ)",
			By(given, refST, right, site.CommonCoverRefinement.At(C, J, U, P, W)))
		pc := b.TermAs[Co]("site_cech_refinement(C,F,P,ρ,c)")
		pd := b.TermAs[Co]("site_cech_refinement(C,F,P,σ,d)")
		first := b.Have(
			"the first two cocycles represent their classes on the intermediate cover",
			"site_cech_refinement(C,F,P,ρ,c)∈cocycles(«cech»(P),1) ∧ "+
				"site_cech_refinement(C,F,P,σ,d)∈cocycles(«cech»(P),1) ∧ "+
				"«class»(P,site_cech_refinement(C,F,P,ρ,c))=γ ∧ "+
				"«class»(P,site_cech_refinement(C,F,P,σ,d))=δ",
			By(
				given,
				left,
				middle,
				refST,
				FirstCechClassRefine.At(R, C, J, F, res, U, S, P, rho, c),
				FirstCechClassRefine.At(R, C, J, F, res, U, T, P, sigma, d)))
		b.Take(V)
		b.Take(b.TermAs[Co]("site_cech_refinement(C,F,V,φ,site_cech_refinement(C,F,P,ρ,c))"))
		b.Take(b.TermAs[Co]("site_cech_refinement(C,F,V,φ,site_cech_refinement(C,F,P,σ,d))"))
		b.Take(b.TermAs[Co]("site_cech_refinement(C,F,V,ψ,e)"))
		b.Show(
			"the three pulled cocycles represent the prescribed classes on the final cover",
			By(
				given,
				first,
				right,
				refST,
				refPW,
				FirstCechClassRefine.At(R, C, J, F, res, U, P, V, phi, pc),
				FirstCechClassRefine.At(R, C, J, F, res, U, P, V, phi, pd),
				FirstCechClassRefine.At(R, C, J, F, res, U, W, V, psi, e)))
	}),
})}

// FirstCechCoverOperations — on a covering family S, the class map from the
// cocycle module of S takes values in the first cohomology and carries its
// zero, sums, negatives and scalar multiples to those of classes.
var FirstCechCoverOperations = firstCechCoverOperationsThm{family.Add(registry.ProofEntry{
	Name: "FirstCechCoverOperations",
	Key:  "prop_40c397e1a89ee3aa",

	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{"coverage(C,J)", "module_site_presheaf(R,C,F,res)", "U∈C.objects", "S∈J(U)"},
		Conclusion: "module_on(R,«cycles») ∧ " +
			"«first».zero=«class»(S,«cycles».zero) ∧ " +
			"(∀x:(prod(num,num→prod(M,M))→D). x∈«cycles».carrier ⇒ «class»(S,x)∈«first».carrier) ∧ " +
			"(∀x y:(prod(num,num→prod(M,M))→D). " +
			"    x∈«cycles».carrier ∧ y∈«cycles».carrier ⇒ " +
			"    «first».add(«class»(S,x),«class»(S,y))=«class»(S,«cycles».add(x,y))) ∧ " +
			"(∀x:(prod(num,num→prod(M,M))→D). " +
			"    x∈«cycles».carrier ⇒ «first».neg(«class»(S,x))=«class»(S,«cycles».neg(x))) ∧ " +
			"(∀a:B. ∀x:(prod(num,num→prod(M,M))→D). " +
			"    a∈R.carrier ∧ x∈«cycles».carrier ⇒ " +
			"    «first».smul(a,«class»(S,x))=«class»(S,«cycles».smul(a,x)))",
		Abbrev: Abbrev{

			{Name: "cycles", Text: "restrict_module(complex_module(«cech»(S),1),cocycles(«cech»(S),1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the coefficient presheaf",
			"the object",
			"the chosen cover")
		coverage, coefficientPresheaf, object, chosenCover :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3]
		pre := coefficientPresheaf
		arrows := b.Have(
			"the chosen cover consists of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"the coverage supplies the morphism",
					By(coverage, object, chosenCover, e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		complex := b.Have(
			"the cover gives a cochain complex",
			"cochain_complex(R,«cech»(S))",
			By(pre, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		on := b.Have(
			"the first cocycles form a module",
			"module_on(R,«cycles»)",
			By(
				cochain_complex.CochainModules.Read(complex).AsFact().At(b.Ctx().Nat(1)),
				cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(b.Ctx().Nat(1)),
				submodule.SubmoduleModuleOn.At(
					R,
					b.TermAs[ModuleOps[B, Co]]("complex_module(«cech»(S),1)"),
					b.TermAs[Set[Co]]("cocycles(«cech»(S),1)"))))
		ring := b.Have(
			"the scalars form a ring",
			"comm_ring_on(R)",
			By(module.RingOn.Read(on)))
		one := b.TermAs[B]("R.one")
		unit := b.Have(
			"the ring identity belongs to the scalar carrier",
			"R.one∈R.carrier",
			By(comm_ring.OneIn.Read(ring)))
		b.Show(
			"the local module operations give the global class operations",
			SplitConjAll(
				Case(
					"the local cocycles form a module",
					By(on)),
				Case(
					"the class of the local zero is zero",
					By(given, pre, FirstCechZeroValue.At(R, C, J, F, res, U, S))),
				Case(
					"a local cocycle gives a class",
					Derive(func(e *Argument) {
						x := e.FixAs[Co]("x")
						in := e.Assume()
						class := e.TermAs[firstCechClass[D]]("«class»(S,x)")
						ex := e.Have(
							"the given pair represents the class",
							"∃T:set(M). ∃z:(prod(num,num→prod(M,M))→D). "+
								"    T∈J(U) ∧ z∈cocycles(«cech»(T),1) ∧ «class»(S,x)=«class»(T,z)",
							Derive(func(f *Argument) {
								f.Take(S)
								f.Take(x)
								f.Show(
									"use the chosen cover and cocycle",
									By(in, chosenCover))
							}))
						e.Show(
							"the represented class belongs to the carrier",
							By(ex, FirstCechRepresented.At(R, C, J, F, res, U, class)))
					})),
				Case(
					"addition is represented by the local sum",
					Derive(func(e *Argument) {
						x, y := e.FixAs[Co]("x"), e.FixAs[Co]("y")
						e.Show(
							"evaluate addition on this common cover",
							By(given, unit, e.Assume(), FirstCechAddition.At(R, C, J, F, res, U, S, one, x, y)))
					})),
				Case(
					"negation is represented by the local negative",
					Derive(func(e *Argument) {
						x := e.FixAs[Co]("x")
						e.Show(
							"evaluate negation on this cover",
							By(given, unit, e.Assume(), FirstCechUnaryOperations.At(R, C, J, F, res, U, S, one, x)))
					})),
				Case(
					"scaling is represented by local scalar multiplication",
					Derive(func(e *Argument) {
						a, x := e.FixAs[B]("a"), e.FixAs[Co]("x")
						e.Show(
							"evaluate scaling on this cover",
							By(given, e.Assume(), FirstCechUnaryOperations.At(R, C, J, F, res, U, S, a, x)))
					}))))
	}),
})}

// firstCechRefineOperations — refining two covering cocycles keeps their
// classes and the classes of their sum, negative and scalar multiple.
var firstCechRefineOperations = firstCechRefineOperationsThm{family.Add(registry.ProofEntry{
	Name: "firstCechRefineOperations",
	Key:  "prop_bd3b13d0b1898e8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀ρ:(M→prod(M,M)). " +
			"∀a:B. " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"site_refinement(C,S,T,ρ)",
			"a∈R.carrier",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(S),1)",
		},
		Conclusion: "«c»∈cocycles(«cech»(T),1) ∧ " +
			"«e»∈cocycles(«cech»(T),1) ∧ " +
			"«class»(T,«c»)=«class»(S,c) ∧ " +
			"«class»(T,«e»)=«class»(S,d) ∧ " +
			"«class»(T,«cech»(T).add(«c»,«e»))=«class»(S,«cech»(S).add(c,d)) ∧ " +
			"«class»(T,«cech»(T).neg(«c»))=«class»(S,«cech»(S).neg(c)) ∧ " +
			"«class»(T,«cech»(T).smul(a,«c»))=«class»(S,«cech»(S).smul(a,c))",
		Abbrev: Abbrev{

			{Name: "c", Text: "site_cech_refinement(C,F,T,ρ,c)"},
			{Name: "e", Text: "site_cech_refinement(C,F,T,ρ,d)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		ρ *Arrow[M, Prod[M, M]],
		a *Expr[B],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the presheaf",
			"the object",
			"the source cover",
			"the target cover",
			"the refinement",
			"the scalar",
			"the first cocycle",
			"the second cocycle")
		coverage, presheaf, object, sourceCover, targetCover, refinement, scalar, firstCocycle, secondCocycle :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8]
		arrows := b.Have(
			"covering families consist of morphisms",
			"∀Y:set(M). Y∈J(U) ⇒ Y⊆C.morphisms",
			Derive(func(e *Argument) {
				Y := e.FixAs[Set[M]]("Y")
				in := e.Assume()
				e.Show(
					"use the covering arrow law",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(f *Argument) {
						g := f.FixAs[M]("g")
						f.Show(
							"the covering arrow belongs to the category",
							By(coverage, in, object, f.Assume(), site.CoverageArrows.At(C, J, U, Y, g)))
					}))
			}))
		one := b.Ctx().Nat(1)
		Q := b.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(S)")
		complex := b.Have(
			"the source cover gives a cochain complex",
			"cochain_complex(R,«cech»(S))",
			By(presheaf, sourceCover, arrows.At(S), cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		cycles := b.Have(
			"addition, negation, and scaling preserve source cocycles",
			"«cech»(S).add(c,d)∈cocycles(«cech»(S),1) ∧ "+
				"«cech»(S).neg(c)∈cocycles(«cech»(S),1) ∧ "+
				"«cech»(S).smul(a,c)∈cocycles(«cech»(S),1)",
			By(
				complex,
				scalar,
				firstCocycle,
				secondCocycle,
				cochain_complex.CocycleOperations.At(R, Q, b.Ctx().Nat(1), a, c, d)))
		hom := b.Have(
			"the pullback is linear in degree one",
			"module_homomorphism( "+
				"    R,complex_module(«cech»(S),1),complex_module(«cech»(T),1),site_cech_refinement(C,F,T,ρ))",
			By(
				presheaf,
				sourceCover,
				targetCover,
				refinement,
				arrows.At(S),
				arrows.At(T),
				cech_refinement.CechRefinementLinear.At(R, C, F, res, S, T, ρ, one)))
		terms := b.Have(
			"the cocycles are in the degree-one term module",
			"c∈complex_module(«cech»(S),1).carrier ∧ d∈complex_module(«cech»(S),1).carrier",
			By(
				firstCocycle,
				secondCocycle,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, d),
				cech_complex.CechDegreeOperations.At(R, C, F, res, S, one)))
		refine := func(e *Expr[Co]) Fact {
			return At(
				FirstCechClassRefine, R, C, J, F, res, U, S, T, ρ, e)
		}
		add := b.TermAs[Co]("«cech»(S).add(c,d)")
		neg := b.TermAs[Co]("«cech»(S).neg(c)")
		smul := b.TermAs[Co]("«cech»(S).smul(a,c)")
		linear := b.Have(
			"refinement preserves the three operations on these cocycles",
			"site_cech_refinement(C,F,T,ρ,«cech»(S).add(c,d))=«cech»(T).add(«c»,«e») ∧ "+
				"site_cech_refinement(C,F,T,ρ,«cech»(S).neg(c))=«cech»(T).neg(«c») ∧ "+
				"site_cech_refinement(C,F,T,ρ,«cech»(S).smul(a,c))=«cech»(T).smul(a,«c»)",
			By(
				terms,
				scalar,
				cech_complex.CechDegreeOperations.At(R, C, F, res, S, one),
				cech_complex.CechDegreeOperations.At(R, C, F, res, T, one),
				module_homomorphism.HomAdd.Read(hom).AsFact().At(c, d),
				module_homomorphism.HomNeg.Read(hom).AsFact().At(c),
				module_homomorphism.HomSmul.Read(hom).AsFact().At(a, c)))
		b.Show(
			"refining each cocycle and each operated cocycle preserves its class",
			By(
				given,
				cycles,
				linear,
				refine(b.TermAs[Co]("c")),
				refine(b.TermAs[Co]("d")),
				refine(add),
				refine(neg),
				refine(smul)))
	}),
})}

// firstCechOperationComparison — the class of a sum, negative or scalar
// multiple of covering cocycles depends only on the classes of the
// cocycles.
var firstCechOperationComparison = firstCechOperationComparisonThm{family.Add(registry.ProofEntry{
	Name: "firstCechOperationComparison",
	Key:  "prop_b1d2f66d161c10dd",

	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S T:set(M). " +
			"∀a:B. " +
			"∀c d x y:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"T∈J(U)",
			"a∈R.carrier",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(S),1)",
			"x∈cocycles(«cech»(T),1)",
			"y∈cocycles(«cech»(T),1)",
			"«class»(S,c)=«class»(T,x)",
			"«class»(S,d)=«class»(T,y)",
		},
		Conclusion: "«class»(S,«cech»(S).add(c,d))=«class»(T,«cech»(T).add(x,y)) ∧ " +
			"«class»(S,«cech»(S).neg(c))=«class»(T,«cech»(T).neg(x)) ∧ " +
			"«class»(S,«cech»(S).smul(a,c))=«class»(T,«cech»(T).smul(a,x))",
		Abbrev: Abbrev{

			{Name: "coset", Text: "λW:set(M). λz:(prod(num,num→prod(M,M))→D). " +
				"    left_coset(«cech»(W).add,z,coboundaries(«cech»(W),1))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S, T *Expr[Set[M]],
		a *Expr[B],
		c, d, x, y *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the presheaf",
			"the object",
			"the first cover",
			"the second cover",
			"the scalar",
			"the first cocycle",
			"the second cocycle",
			"the third cocycle",
			"the fourth cocycle",
			"the first classes agree",
			"the second classes agree")
		coverage, presheaf2, object, firstCover, secondCover, scalar, firstCocycle, secondCocycle, thirdCocycle, fourthCocycle :=
			hypotheses[0],
			hypotheses[1],
			hypotheses[2],
			hypotheses[3],
			hypotheses[4],
			hypotheses[5],
			hypotheses[6],
			hypotheses[7],
			hypotheses[8],
			hypotheses[9]
		presheaf := presheaf2
		common := b.Have(
			"both pairs of representatives have equal cosets on one common refinement",
			"∃W:set(M). ∃ρ σ:(M→prod(M,M)). "+
				"    W∈J(U) ∧ "+
				"    site_refinement(C,S,W,ρ) ∧ "+
				"    site_refinement(C,T,W,σ) ∧ "+
				"    «coset»(W,site_cech_refinement(C,F,W,ρ,c))=«coset»(W,site_cech_refinement(C,F,W,σ,x)) ∧ "+
				"    «coset»(W,site_cech_refinement(C,F,W,ρ,d))=«coset»(W,site_cech_refinement(C,F,W,σ,y))",
			By(given, firstCechPairCosetsOnRefinement.At(R, C, J, F, res, U, S, T, c, d, x, y)))
		W, rho, sigma, data := b.Unpack3As[Set[M], Ref, Ref](common, "W", "ρ", "σ")
		w := b.Conjuncts(
			data,
			"the common cover",
			"the first refinement",
			"the second refinement",
			"the first pair of cosets",
			"the second pair of cosets")
		arrows := b.Have(
			"the common covering family consists of morphisms",
			"W⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"the coverage supplies the stated morphism",
					By(coverage, object, w[0], e.Assume(), site.CoverageArrows.At(C, J, U, W, f)))
			}))
		Q := b.TermAs[chain_complex.ComplexOps[B, Co]]("«cech»(W)")
		complex := b.Have(
			"the common cover gives a cochain complex",
			"cochain_complex(R,«cech»(W))",
			By(presheaf, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, W)))
		left := b.Conjuncts(
			GroupPremises(
				coverage,
				presheaf,
				object,
				firstCover,
				w[0],
				w[1],
				scalar,
				firstCocycle,
				secondCocycle,
				firstCechRefineOperations.At(R, C, J, F, res, U, S, W, rho, a, c, d)),
			"the first pulled cocycle",
			"the second pulled cocycle",
			"the first pulled class",
			"the second pulled class",
			"the pulled sum class",
			"the pulled negative class",
			"the pulled scaled class")
		right := b.Conjuncts(
			GroupPremises(
				coverage,
				presheaf,
				object,
				secondCover,
				w[0],
				w[2],
				scalar,
				thirdCocycle,
				fourthCocycle,
				firstCechRefineOperations.At(R, C, J, F, res, U, T, W, sigma, a, x, y)),
			"the third pulled cocycle",
			"the fourth pulled cocycle",
			"the third pulled class",
			"the fourth pulled class",
			"the pulled sum class",
			"the pulled negative class",
			"the pulled scaled class")
		p := b.TermAs[Co]("site_cech_refinement(C,F,W,ρ,c)")
		q := b.TermAs[Co]("site_cech_refinement(C,F,W,ρ,d)")
		r := b.TermAs[Co]("site_cech_refinement(C,F,W,σ,x)")
		s := b.TermAs[Co]("site_cech_refinement(C,F,W,σ,y)")
		first, second := w[3], w[4]
		ops := b.Conjuncts(
			GroupPremises(complex, cochain_complex.CohomologyClassOperations.At(R, Q, b.Ctx().Nat(1))),
			"classes add as their cocycles do",
			"classes negate as their cocycles do",
			"classes scale as their cocycles do")
		leftClosed := GroupPremises(
			complex,
			scalar,
			left[0],
			left[1],
			cochain_complex.CocycleOperations.At(R, Q, b.Ctx().Nat(1), a, p, q))
		rightClosed := GroupPremises(
			complex,
			scalar,
			right[0],
			right[1],
			cochain_complex.CocycleOperations.At(R, Q, b.Ctx().Nat(1), a, r, s))
		b.Show(
			"the operations on the common cover descend to classes",
			SplitConjAll(
				Case(
					"the sums have one class",
					Derive(func(e *Argument) {
						coset := e.Have(
							"the sums have one coset",
							"«coset»(W,«cech»(W).add(site_cech_refinement(C,F,W,ρ,c),site_cech_refinement(C,F,W,ρ,d)))=«coset»( "+
								"    W,«cech»(W).add(site_cech_refinement(C,F,W,σ,x),site_cech_refinement(C,F,W,σ,y)))",
							By(left[0], left[1], right[0], right[1], scalar, first, second, ops[0].At(p, q), ops[0].At(r, s)))
						e.Show(
							"return to the original classes",
							By(
								given,
								w[0],
								left[4],
								right[4],
								coset,
								leftClosed,
								rightClosed,
								At(
									firstCechClassOfEqualCosets,
									R,
									C,
									J,
									F,
									res,
									U,
									W,
									e.TermAs[Co]("«cech»(W).add(site_cech_refinement(C,F,W,ρ,c),site_cech_refinement(C,F,W,ρ,d))"),
									e.TermAs[Co]("«cech»(W).add(site_cech_refinement(C,F,W,σ,x),site_cech_refinement(C,F,W,σ,y))"))))
					})),
				Case(
					"the negatives have one class",
					Derive(func(e *Argument) {
						coset := e.Have(
							"the negatives have one coset",
							"«coset»(W,«cech»(W).neg(site_cech_refinement(C,F,W,ρ,c)))=«coset»(W,«cech»(W).neg( "+
								"        site_cech_refinement(C,F,W,σ,x)))",
							By(left[0], left[1], right[0], right[1], scalar, first, second, ops[1].At(p), ops[1].At(r)))
						e.Show(
							"return to the original classes",
							By(
								given,
								w[0],
								left[5],
								right[5],
								coset,
								leftClosed,
								rightClosed,
								At(
									firstCechClassOfEqualCosets,
									R,
									C,
									J,
									F,
									res,
									U,
									W,
									e.TermAs[Co]("«cech»(W).neg(site_cech_refinement(C,F,W,ρ,c))"),
									e.TermAs[Co]("«cech»(W).neg(site_cech_refinement(C,F,W,σ,x))"))))
					})),
				Case(
					"the scalar multiples have one class",
					Derive(func(e *Argument) {
						coset := e.Have(
							"the scalar multiples have one coset",
							"«coset»(W,«cech»(W).smul(a,site_cech_refinement(C,F,W,ρ,c)))=«coset»(W,«cech»(W).smul( "+
								"        a,site_cech_refinement(C,F,W,σ,x)))",
							By(left[0], left[1], right[0], right[1], scalar, first, second, ops[2].At(a, p), ops[2].At(a, r)))
						e.Show(
							"return to the original classes",
							By(
								given,
								w[0],
								left[6],
								right[6],
								coset,
								leftClosed,
								rightClosed,
								At(
									firstCechClassOfEqualCosets,
									R,
									C,
									J,
									F,
									res,
									U,
									W,
									e.TermAs[Co]("«cech»(W).smul(a,site_cech_refinement(C,F,W,ρ,c))"),
									e.TermAs[Co]("«cech»(W).smul(a,site_cech_refinement(C,F,W,σ,x))"))))
					}))))
	}),
})}

// FirstCechAddition — the sum of the classes of two cocycles of one
// covering family is the class of their sum.
var FirstCechAddition = firstCechAdditionThm{family.Add(registry.ProofEntry{
	Name: "FirstCechAddition",
	Key:  "prop_d304b38b5f82ecce",

	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀a:B. " +
			"∀c d:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"a∈R.carrier",
			"c∈cocycles(«cech»(S),1)",
			"d∈cocycles(«cech»(S),1)",
		},
		Conclusion: "«first».add(«class»(S,c),«class»(S,d))=«sum»(S,c,d)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "sum", Text: "λW:set(M). λu:(prod(num,num→prod(M,M))→D). λv:(prod(num,num→prod(M,M))→D). " +
				"    «class»(W,«cech»(W).add(u,v))"},
			{Name: "summand data", Text: "λY:set(M). " +
				"λu:(prod(num,num→prod(M,M))→D). " +
				"λZ:set(M). " +
				"λv:(prod(num,num→prod(M,M))→D). " +
				"λW:set(M). " +
				"λρ:(M→prod(M,M)). " +
				"λσ:(M→prod(M,M)). " +
				"    (Y,u)∈«class»(S,c) ∧ " +
				"    (Z,v)∈«class»(S,d) ∧ " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,Y,W,ρ) ∧ " +
				"    site_refinement(C,Z,W,σ)"},
			{Name: "sum family", Text: "{«sum»(W,site_cech_refinement(C,F,W,ρ,u),site_cech_refinement(C,F,W,σ,v)):set( " +
				"        prod(set(M),(prod(num,num→prod(M,M))→D))) | " +
				"    Y:set(M),u:(prod(num,num→prod(M,M))→D),Z:set(M),v:(prod(num,num→prod(M,M))→D),W:set(M),ρ:(M→prod(M,M)),σ:( " +
				"        M→prod(M,M)) | " +
				"    «summand data»(Y,u,Z,v,W,ρ,σ)}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		a *Expr[B],
		c, d *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		type Ref = Fun[M, Prod[M, M]]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the presheaf",
			"the object",
			"the common cover",
			"a scalar",
			"the first cocycle",
			"the second cocycle")
		coverage, presheaf, object, commonCover, firstCocycle, secondCocycle :=
			hypotheses[0], hypotheses[1], hypotheses[2], hypotheses[3], hypotheses[5], hypotheses[6]
		pre := presheaf
		siteCategory := b.Have(
			"the site is a category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		arrows := b.Have(
			"the original cover consists of morphisms",
			"S⊆C.morphisms",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(e *Argument) {
				f := e.FixAs[M]("f")
				e.Show(
					"the coverage supplies the stated morphism",
					By(coverage, object, commonCover, e.Assume(), site.CoverageArrows.At(C, J, U, S, f)))
			}))
		id := b.TermAs[Ref]("«identity refinement»")
		own := b.Have(
			"both original cocycles represent their classes",
			"(S,c)∈«class»(S,c) ∧ (S,d)∈«class»(S,d)",
			By(
				given,
				pre,
				FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, S, c),
				FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, S, d)))
		ref := b.Have(
			"the identities give a refinement of the original cover",
			"site_refinement(C,S,S,«identity refinement»)",
			By(siteCategory, commonCover, arrows, cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		one := b.Ctx().Nat(1)
		terms := b.Have(
			"the original cocycles are cochains in degree one",
			"c∈site_cech_terms(C,F,res,S,1) ∧ d∈site_cech_terms(C,F,res,S,1)",
			By(
				firstCocycle,
				secondCocycle,
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, c),
				cech_complex.CechCocycleTerms.At(R, C, F, res, S, one, d)))
		unchanged := b.Have(
			"pulling back by the identities keeps the original cocycles",
			"site_cech_refinement(C,F,S,«identity refinement»,c)=c ∧ "+
				"site_cech_refinement(C,F,S,«identity refinement»,d)=d",
			By(
				siteCategory,
				commonCover,
				arrows,
				terms,
				cech_refinement.CechIdentityRefinement.At(C, F, res, S)))
		sums := b.Have(
			"every candidate sum class is the class of the sum of c and d",
			"∀γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«sum family» ⇒ γ=«sum»(S,c,d)",
			Derive(func(f *Argument) {
				f.FixAs[firstCechClass[D]]("γ")
				in := f.Assume()
				Y, u, Z, v, witness := f.Obtain4As[Set[M], Co, Set[M], Co](
					"read the two representatives",
					"∃Y:set(M). ∃u:(prod(num,num→prod(M,M))→D). ∃Z:set(M). ∃v:(prod(num,num→prod(M,M))→D). "+
						"    (Y,u)∈«class»(S,c) ∧ "+
						"    (∃W:set(M). ∃ρ σ:(M→prod(M,M)). "+
						"        γ=«sum»(W,site_cech_refinement(C,F,W,ρ,u),site_cech_refinement(C,F,W,σ,v)) ∧ "+
						"        «summand data»(Y,u,Z,v,W,ρ,σ))",
					BySets(in))
				pair := f.Conjuncts(
					witness,
					"the first representative",
					"the covering refinement data")
				W, rho, sigma, data := f.Unpack3As[Set[M], Ref, Ref](pair[1], "W", "ρ", "σ")
				w := f.Conjuncts(
					data,
					"the candidate sum class",
					"the first representative",
					"the second representative",
					"the covering refinement",
					"the first refinement",
					"the second refinement")
				left := f.Have(
					"the first representative is a compatible cocycle",
					"Y∈J(U) ∧ u∈cocycles(«cech»(Y),1) ∧ «compatible»(S,c,Y,u)",
					By(w[1], FirstCechClassMembership.At(R, C, J, F, res, U, S, Y, c, u)))
				right := f.Have(
					"the second representative is a compatible cocycle",
					"Z∈J(U) ∧ v∈cocycles(«cech»(Z),1) ∧ «compatible»(S,d,Z,v)",
					By(w[2], FirstCechClassMembership.At(R, C, J, F, res, U, S, Z, d, v)))
				sourceEq := f.Have(
					"the representatives give the original classes",
					"«class»(S,c)=«class»(Y,u) ∧ «class»(S,d)=«class»(Z,v)",
					By(
						given,
						pre,
						left,
						right,
						FirstCechClassEquality.At(R, C, J, F, res, U, S, Y, c, u),
						FirstCechClassEquality.At(R, C, J, F, res, U, S, Z, d, v)))
				pulls := f.Have(
					"the pulled representatives are cocycles with the same classes",
					"site_cech_refinement(C,F,W,ρ,u)∈cocycles(«cech»(W),1) ∧ "+
						"site_cech_refinement(C,F,W,σ,v)∈cocycles(«cech»(W),1) ∧ "+
						"«class»(W,site_cech_refinement(C,F,W,ρ,u))=«class»(S,c) ∧ "+
						"«class»(W,site_cech_refinement(C,F,W,σ,v))=«class»(S,d)",
					By(
						given,
						pre,
						left,
						right,
						w[3],
						w[4],
						w[5],
						sourceEq,
						FirstCechClassRefine.At(R, C, J, F, res, U, Y, W, rho, u),
						FirstCechClassRefine.At(R, C, J, F, res, U, Z, W, sigma, v)))
				candidate := f.Have(
					"the sum of the pulled representatives has the class of the sum of c and d",
					"«sum»(W,site_cech_refinement(C,F,W,ρ,u),site_cech_refinement(C,F,W,σ,v))=«sum»(S,c,d)",
					By(
						given,
						w[3],
						pulls,
						firstCechOperationComparison.At(R, C, J, F, res, U, S, W, a, c, d,
							f.TermAs[Co]("site_cech_refinement(C,F,W,ρ,u)"), f.TermAs[Co]("site_cech_refinement(C,F,W,σ,v)"))))
				f.Show(
					"the candidate is that class",
					By(w[0], candidate))
			}))
		witnessed := b.Have(
			"the two original cocycles witness the sum class",
			"∃Y:set(M). "+
				"∃u:(prod(num,num→prod(M,M))→D). "+
				"∃Z:set(M). "+
				"∃v:(prod(num,num→prod(M,M))→D). "+
				"∃W:set(M). "+
				"∃ρ σ:(M→prod(M,M)). "+
				"    «sum»(S,c,d)=«sum»(W,site_cech_refinement(C,F,W,ρ,u),site_cech_refinement(C,F,W,σ,v)) ∧ "+
				"    «summand data»(Y,u,Z,v,W,ρ,σ)",
			Witness(S),
			Witness(c),
			Witness(S),
			Witness(d),
			Witness(S),
			Witness(id),
			Witness(id),
			BySets(own, ref, commonCover, unchanged))
		original := b.Have(
			"c and d themselves, with the identity refinements, give a candidate",
			"«sum»(S,c,d)∈«sum family»",
			BySets(witnessed))
		surface := b.Have(
			"addition is the union of all candidate sum classes",
			"«first».add(«class»(S,c),«class»(S,d))=⋃«sum family»",
			Simp(Fwd(SiteFirstCohomologyDef), Fwd(module_record.ModAddDef)),
			Basic())
		nonempty := b.Have(
			"the family of candidate sum classes is nonempty",
			"∃γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«sum family»",
			Witness(b.TermAs[firstCechClass[D]]("«sum»(S,c,d)")),
			By(original))
		b.Show(
			"a nonempty family of one class has that class as union",
			By(
				surface,
				GroupPremises(nonempty, sums, At(
					set_algebra.UnionOfConstantFamily,
					b.TermAs[Set[firstCechClass[D]]]("«sum family»"),
					b.TermAs[firstCechClass[D]]("«sum»(S,c,d)")))))
	}),
})}

// FirstCechUnaryOperations — the negative and a scalar multiple of the
// class of a covering cocycle are the classes of its negative and scalar
// multiple.
var FirstCechUnaryOperations = firstCechUnaryOperationsThm{family.Add(registry.ProofEntry{
	Name: "FirstCechUnaryOperations",
	Key:  "prop_fe46845200456ecf",

	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀a:B. " +
			"∀c:(prod(num,num→prod(M,M))→D).",
		Hypotheses: []string{
			"coverage(C,J)",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"S∈J(U)",
			"a∈R.carrier",
			"c∈cocycles(«cech»(S),1)",
		},
		Conclusion: "«first».neg(«class»(S,c))=«negative»(S,c) ∧ " +
			"«first».smul(a,«class»(S,c))=«scaled»(S,c)",
		Abbrev: Abbrev{

			{Name: "compatible", Text: "λS:set(M). " +
				"λc:(prod(num,num→prod(M,M))→D). " +
				"λT:set(M). " +
				"λd:(prod(num,num→prod(M,M))→D). " +
				"∃W:set(M). " +
				"∃ρ σ:(M→prod(M,M)). " +
				"    W∈J(U) ∧ " +
				"    site_refinement(C,S,W,ρ) ∧ " +
				"    site_refinement(C,T,W,σ) ∧ " +
				"    «cech»(W).add(site_cech_refinement(C,F,W,ρ,c),«cech»(W).neg(site_cech_refinement(C,F,W,σ,d)))∈coboundaries( " +
				"        «cech»(W),1)"},
			{Name: "negative", Text: "λW:set(M). λu:(prod(num,num→prod(M,M))→D). «class»(W,«cech»(W).neg(u))"},
			{Name: "scaled", Text: "λW:set(M). λu:(prod(num,num→prod(M,M))→D). «class»(W,«cech»(W).smul(a,u))"},
			{Name: "represented", Text: "λW:set(M). λu:(prod(num,num→prod(M,M))→D). (W,u)∈«class»(S,c)"},
			{Name: "negative family", Text: "{«negative»(W,u):set( " +
				"        prod(set(M),(prod(num,num→prod(M,M))→D))) | " +
				"    W:set(M),u:(prod(num,num→prod(M,M))→D) | " +
				"    «represented»(W,u)}"},
			{Name: "scaled family", Text: "{«scaled»(W,u):set(prod(set(M),(prod(num,num→prod(M,M))→D))) | " +
				"    W:set(M),u:(prod(num,num→prod(M,M))→D) | " +
				"    «represented»(W,u)}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		a *Expr[B],
		c *Arrow[overlapTuple, D],
		given Fact,
	) {
		type Co = Fun[overlapTuple, D]
		hypotheses := b.Conjuncts(
			given,
			"the coverage",
			"the presheaf",
			"the base object",
			"the given cover",
			"the scalar",
			"the given cocycle")
		presheaf := hypotheses[1]
		pre := presheaf
		own := b.Have(
			"the chosen cocycle represents its class",
			"«represented»(S,c)",
			By(given, pre, FirstCechClassOwnRepresentative.At(R, C, J, F, res, U, S, c)))
		agrees := b.Have(
			"each representative gives the same negative and scalar multiple",
			Statement{
				Binders: "∀W:set(M). ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"«represented»(W, u)",
				},
				Conclusion: "«negative»(W, u) = «negative»(S, c) ∧ «scaled»(W, u) = «scaled»(S, c)",
			},
			Derive(func(e *Argument) {
				W := e.FixAs[Set[M]]("W")
				u := e.FixAs[Co]("u")
				in := e.Assume()
				rep := e.Have(
					"the representative is a compatible covering cocycle",
					"W∈J(U) ∧ u∈cocycles(«cech»(W),1) ∧ «compatible»(S,c,W,u)",
					By(in, FirstCechClassMembership.At(R, C, J, F, res, U, S, W, c, u)))
				eq := e.Have(
					"the representatives define the same class",
					"«class»(S,c)=«class»(W,u)",
					By(given, pre, rep, FirstCechClassEquality.At(R, C, J, F, res, U, S, W, c, u)))
				e.Show(
					"use independence of the two operations on representative cocycles",
					By(given, rep, eq, firstCechOperationComparison.At(R, C, J, F, res, U, S, W, a, c, c, u, u)))
			}))
		negatives := b.Have(
			"every class of the negative family is the negative class of c",
			"∀γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«negative family» ⇒ γ=«negative»(S,c)",
			Derive(func(e *Argument) {
				e.FixAs[firstCechClass[D]]("γ")
				W, u, data := e.Obtain2As[Set[M], Co](
					"choose a representative giving the class",
					"∃W:set(M). ∃u:(prod(num,num→prod(M,M))→D). γ=«negative»(W,u) ∧ «represented»(W,u)",
					BySets(e.Assume()))
				e.Show(
					"the negative does not depend on the representative",
					BySets(data, agrees.At(W, u)))
			}))
		multiples := b.Have(
			"every class of the scaled family is the scaled class of c",
			"∀γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«scaled family» ⇒ γ=«scaled»(S,c)",
			Derive(func(e *Argument) {
				e.FixAs[firstCechClass[D]]("γ")
				W, u, data := e.Obtain2As[Set[M], Co](
					"choose a representative giving the class",
					"∃W:set(M). ∃u:(prod(num,num→prod(M,M))→D). γ=«scaled»(W,u) ∧ «represented»(W,u)",
					BySets(e.Assume()))
				e.Show(
					"the scalar multiple does not depend on the representative",
					BySets(data, agrees.At(W, u)))
			}))
		ownNegative := b.Have(
			"the negative family is nonempty",
			"∃γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«negative family»",
			Witness(b.TermAs[firstCechClass[D]]("«negative»(S,c)")),
			BySets(own))
		ownMultiple := b.Have(
			"the scaled family is nonempty",
			"∃γ:set(prod(set(M),(prod(num,num→prod(M,M))→D))). γ∈«scaled family»",
			Witness(b.TermAs[firstCechClass[D]]("«scaled»(S,c)")),
			BySets(own))
		b.Show(
			"each operation is the union of a nonempty family of one class",
			SplitConj(
				Case(
					"negation",
					Simp(Fwd(SiteFirstCohomologyDef), Fwd(module_record.ModNegDef)),
					By(GroupPremises(ownNegative, negatives, At(
						set_algebra.UnionOfConstantFamily,
						b.TermAs[Set[firstCechClass[D]]]("«negative family»"),
						b.TermAs[firstCechClass[D]]("«negative»(S,c)"))))),
				Case(
					"scalar multiplication",
					Simp(Fwd(SiteFirstCohomologyDef), Fwd(module_record.ModSmulDef)),
					By(GroupPremises(ownMultiple, multiples, At(
						set_algebra.UnionOfConstantFamily,
						b.TermAs[Set[firstCechClass[D]]]("«scaled family»"),
						b.TermAs[firstCechClass[D]]("«scaled»(S,c)")))))))
	}),
})}

// FirstCechSubtractBoundary — subtracting a coboundary from a cocycle of a
// covering family leaves a cocycle with the same class.
var FirstCechSubtractBoundary = firstCechSubtractBoundaryThm{family.Add(registry.ProofEntry{
	Name: "FirstCechSubtractBoundary",
	Key:  "prop_65a22e91654dbff7",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c d:(prod(num, num → prod(M, M)) → D).",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"c ∈ cocycles(«cech»(S), 1)",
			"d ∈ coboundaries(«cech»(S), 1)",
		},
		Conclusion: "«difference» ∈ cocycles(«cech»(S), 1) ∧ «class»(S, «difference») = «class»(S, c)",
		Abbrev: Abbrev{

			{Name: "difference", Text: "«cech»(S).add(c, «cech»(S).neg(d))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		c, d *Arrow[overlapTuple, D],
		coverage, presheaf, object, cover, cocycle, boundary Fact,
	) {
		type Co = Fun[overlapTuple, D]
		one := b.Ctx().Nat(1)
		arrows := b.Have(
			"the cover consists of morphisms",
			"S ⊆ C.morphisms ∧ (∀f:M. f ∈ S ⇒ C.target(f) = U)",
			By(coverage, object, cover, site.CoveringFamilyArrows.At(C, J, U, S)))
		complex := b.Have(
			"the cover gives a cochain complex",
			"cochain_complex(R, «cech»(S))",
			By(presheaf, arrows, cech_complex.SiteCechComplex.At(R, C, F, res, S)))
		closed := b.Have(
			"a coboundary is a cocycle",
			"d ∈ cocycles(«cech»(S), 1)",
			BySets(boundary, cochain_complex.CoboundariesSubsetCocycles.Read(complex).AsFact().At(one)))
		cycles := b.Have(
			"the cocycles are a submodule",
			"submodule(R, complex_module(«cech»(S), 1), cocycles(«cech»(S), 1))",
			By(cochain_complex.CocyclesSubmodule.Read(complex).AsFact().At(one)))
		difference := b.Have(
			"the difference is a cocycle",
			"«difference» ∈ cocycles(«cech»(S), 1)",
			By(cocycle, closed, submodule.SubmoduleSub.Read(cycles).AsFact().At(c, d)))
		boundaries := b.Have(
			"the coboundaries are a submodule of the cocycles",
			"submodule(R, "+
				"    restrict_module(complex_module(«cech»(S), 1), cocycles(«cech»(S), 1)), "+
				"    coboundaries(«cech»(S), 1))",
			By(cochain_complex.CoboundariesSubmodule.Read(complex).AsFact().At(one)))
		negative := b.Have(
			"the negative of d is a coboundary",
			"«cech»(S).neg(d) ∈ coboundaries(«cech»(S), 1)",
			By(boundary, submodule.SubmoduleNeg.Read(boundaries).AsFact().At(d)))
		adding := b.Conjuncts(
			cochain_complex.CohomologyClassEq.Read(complex).AsFact().At(one),
			"a class is zero exactly for a coboundary",
			"adding a coboundary keeps the class",
			"two classes agree exactly when the cocycles differ by a coboundary")[1]
		cosets := b.Have(
			"adding a coboundary keeps the coset",
			"left_coset(«cech»(S).add, «difference», coboundaries(«cech»(S), 1)) = "+
				"left_coset(«cech»(S).add, c, coboundaries(«cech»(S), 1))",
			By(cocycle, negative, adding.At(c, b.TermAs[Co]("«cech»(S).neg(d)"))))
		b.Show(
			"equal cosets on one family give one class",
			By(
				coverage,
				presheaf,
				object,
				cover,
				difference,
				cocycle,
				cosets,
				firstCechClassOfEqualCosets.At(R, C, J, F, res, U, S, b.TermAs[Co]("«difference»"), c)))
	}),
})}

// FirstCechModuleOn — the first Čech cohomology over an object is a module:
// any three classes have cocycle representatives on one covering family,
// whose cocycle module the class map carries operation for operation.
var FirstCechModuleOn = firstCechModuleOnThm{family.Add(registry.ProofEntry{
	Name: "FirstCechModuleOn",
	Key:  "prop_fdb2a238b394ffca",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_on(R, «first»)",
		Abbrev: Abbrev{

			{Name: "cycles", Text: "λW:set(M). " +
				"    restrict_module(complex_module(«cech»(W), 1), cocycles(«cech»(W), 1))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		coverage, presheaf, object Fact,
	) {
		type Cochain = Fun[overlapTuple, D]
		// operations reads, on a covering family W, the cocycle module and the
		// class map's agreement with its operations.
		operations := func(b *Argument, W *Expr[Set[M]], cover Fact) []Fact {
			return b.Conjuncts(
				GroupPremises(
					coverage, presheaf, object, cover, FirstCechCoverOperations.At(R, C, J, F, res, U, W)),
				"the cocycles of W are a module",
				"the zero class is the class of the zero cocycle",
				"a cocycle of W has a class",
				"classes add as their cocycles do",
				"classes negate as their cocycles do",
				"classes scale as their cocycles do")
		}
		identities := a.Conjuncts(
			a.Unfolded(coverage, site.CoverageDef),
			"C is a category",
			"covering families consist of arrows into their object",
			"an identity covers",
			"covering families pull back",
			"covering families compose")[2]
		some := a.Have(
			"U has a covering family",
			"∃W:set(M). W ∈ J(U)",
			Witness(a.TermAs[Set[M]]("{C.identity(U)}")),
			By(object, identities.At(U)))
		modules := a.Have(
			"the cocycles of a covering family are a module",
			"∀W:set(M). W ∈ J(U) ⇒ module_on(R, «cycles»(W))",
			Derive(func(b *Argument) {
				W := b.FixAs[Set[M]]("W")
				b.Show(
					"read it off W",
					By(coverage, presheaf, object, b.Assume(), FirstCechCoverOperations.At(R, C, J, F, res, U, W)))
			}))
		classes := a.Have(
			"a cocycle of a covering family has a class",
			Statement{
				Binders: "∀W:set(M). ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"W ∈ J(U)",
					"u ∈ «cycles»(W).carrier",
				},
				Conclusion: "«class»(W, u) ∈ «first».carrier",
			},
			Derive(func(b *Argument) {
				W, u := b.FixAs[Set[M]]("W"), b.FixAs[Cochain]("u")
				given := b.Conjuncts(
					b.Assume(),
					"W covers U",
					"u is a cocycle of W")
				b.Show(
					"read it off W",
					By(given[1], operations(b, W, given[0])[2].At(u)))
			}))
		zero := a.Have(
			"the class map sends the zero cocycle to the zero class",
			"∀W:set(M). W ∈ J(U) ⇒ «class»(W, «cycles»(W).zero) = «first».zero",
			Derive(func(b *Argument) {
				W := b.FixAs[Set[M]]("W")
				b.Show(
					"read it off W",
					By(operations(b, W, b.Assume())[1]))
			}))
		sums := a.Have(
			"the class map carries sums to sums",
			Statement{
				Binders: "∀W:set(M). ∀u v:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"W ∈ J(U)",
					"u ∈ «cycles»(W).carrier",
					"v ∈ «cycles»(W).carrier",
				},
				Conclusion: "«class»(W, «cycles»(W).add(u, v)) = «first».add(«class»(W, u), «class»(W, v))",
			},
			Derive(func(b *Argument) {
				W, u, v := b.FixAs[Set[M]]("W"), b.FixAs[Cochain]("u"), b.FixAs[Cochain]("v")
				given := b.Conjuncts(
					b.Assume(),
					"W covers U",
					"u is a cocycle of W",
					"v is a cocycle of W")
				b.Show(
					"read it off W",
					By(given[1], given[2], operations(b, W, given[0])[3].At(u, v)))
			}))
		negatives := a.Have(
			"the class map carries negatives to negatives",
			Statement{
				Binders: "∀W:set(M). ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"W ∈ J(U)",
					"u ∈ «cycles»(W).carrier",
				},
				Conclusion: "«class»(W, «cycles»(W).neg(u)) = «first».neg(«class»(W, u))",
			},
			Derive(func(b *Argument) {
				W, u := b.FixAs[Set[M]]("W"), b.FixAs[Cochain]("u")
				given := b.Conjuncts(
					b.Assume(),
					"W covers U",
					"u is a cocycle of W")
				b.Show(
					"read it off W",
					By(given[1], operations(b, W, given[0])[4].At(u)))
			}))
		multiples := a.Have(
			"the class map carries scalar multiples to scalar multiples",
			Statement{
				Binders: "∀W:set(M). ∀c:B. ∀u:(prod(num, num → prod(M, M)) → D).",
				Hypotheses: []string{
					"W ∈ J(U)",
					"c ∈ R.carrier",
					"u ∈ «cycles»(W).carrier",
				},
				Conclusion: "«class»(W, «cycles»(W).smul(c, u)) = «first».smul(c, «class»(W, u))",
			},
			Derive(func(b *Argument) {
				W, c, u := b.FixAs[Set[M]]("W"), b.FixAs[B]("c"), b.FixAs[Cochain]("u")
				given := b.Conjuncts(
					b.Assume(),
					"W covers U",
					"c is a scalar",
					"u is a cocycle of W")
				b.Show(
					"read it off W",
					By(given[1], given[2], operations(b, W, given[0])[5].At(c, u)))
			}))
		common := a.Have(
			"three classes have representatives on one covering family",
			Statement{
				Binders: "∀γ δ η:set(prod(set(M), prod(num, num → prod(M, M)) → D)).",
				Hypotheses: []string{
					"γ ∈ «first».carrier",
					"δ ∈ «first».carrier",
					"η ∈ «first».carrier",
				},
				Conclusion: "∃W:set(M). ∃u v w:(prod(num, num → prod(M, M)) → D). " +
					"    W ∈ J(U) ∧ " +
					"    u ∈ «cycles»(W).carrier ∧ " +
					"    v ∈ «cycles»(W).carrier ∧ " +
					"    w ∈ «cycles»(W).carrier ∧ " +
					"    «class»(W, u) = γ ∧ " +
					"    «class»(W, v) = δ ∧ " +
					"    «class»(W, w) = η",
			},
			Derive(func(b *Argument) {
				type Class = Set[Prod[Set[M], Cochain]]
				γ, δ, η := b.FixAs[Class]("γ"), b.FixAs[Class]("δ"), b.FixAs[Class]("η")
				b.Show(
					"refine the three representing covers to one",
					By(
						coverage,
						presheaf,
						object,
						b.Assume(),
						FirstCechCommonRepresentatives.At(R, C, J, F, res, U, γ, δ, η)))
			}))
		a.Show(
			"the module laws hold for classes because they hold for representatives",
			By(
				some,
				modules,
				classes,
				zero,
				sums,
				negatives,
				multiples,
				common,
				At(
					module.ModuleOnFromCommonImages,
					R,
					a.TermAs[ModuleOps[B, Set[Prod[Set[M], Cochain]]]]("«first»"),
					a.TermAs[Set[Set[M]]]("J(U)"),
					a.TermAs[Fun[Set[M], ModuleOps[B, Cochain]]]("«cycles»"),
					a.TermAs[Fun2[Set[M], Cochain, Set[Prod[Set[M], Cochain]]]](
						"λW:set(M). λu:(prod(num, num → prod(M, M)) → D). «class»(W, u)"))))
	}),
})}
