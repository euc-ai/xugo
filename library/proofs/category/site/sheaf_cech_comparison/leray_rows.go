package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// lerayExactRows — a short exact row of presheaves onto on the overlap
// components of a cover gives short exact rows of Čech complexes on the cover
// and of Godement complexes over U.
var lerayExactRows = lerayExactRowsThm{family.Add(registry.ProofEntry{
	Name: "lerayExactRows", Key: "prop_fca7703331009e79",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀H:(A → module_ops(B, H)). " +
			"∀rH:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀S:set(M).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"«short»",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"∀m:num. ∃N:set(prod(num, num → prod(M, M))). " +
				"    overlap_decomposition(C, S, m, N) ∧ " +
				"    (∀t:prod(num, num → prod(M, M)). " +
				"        t ∈ N ⇒ " +
				"        image(p(overlap_source(C, t)), G(overlap_source(C, t)).carrier) = " +
				"        H(overlap_source(C, t)).carrier)",
		},
		Conclusion: "short_exact_cochain_complexes(R, «C0», «C1», «C2», «ci», «cp») ∧ " +
			"short_exact_cochain_complexes(R, «Q0», «Q1», «Q2», «qi», «qp»)",
		Abbrev: Abbrev{
			{Name: "short", Text: "site_short_exact(R, C, J, F, res, G, rest, H, rH, i, p)"},
			{Name: "C0", Text: "site_cech_complex(R, C, F, res, S)"},
			{Name: "C1", Text: "site_cech_complex(R, C, G, rest, S)"},
			{Name: "C2", Text: "site_cech_complex(R, C, H, rH, S)"},
			{Name: "ci", Text: "λn:num. site_cech_map(C, G, S, i)"},
			{Name: "cp", Text: "λn:num. site_cech_map(C, H, S, p)"},
			{Name: "Q0", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "Q1", Text: "godement_complex(R, C, X, P, a, G, rest, U)"},
			{Name: "Q2", Text: "godement_complex(R, C, X, P, a, H, rH, U)"},
			{Name: "qi", Text: "λn:num. godement_complex_map(R, C, X, P, a, G, rest, U, i)"},
			{Name: "qp", Text: "λn:num. godement_complex_map(R, C, X, P, a, H, rH, U, p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		H *Arrow[A, ModuleOps[B, site.H]],
		rH *Arrow2[M, site.H, site.H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, site.H],
		U *Expr[A],
		S *Expr[Set[M]],
		cover, points, short, obj, covers, onto Fact,
	) {
		parts := b.Conjuncts(
			b.Unfolded(short, site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"sectionwise left exactness",
			"local surjectivity")
		source := b.Have(
			"F is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(parts[0], site.ModuleSiteSheafDef)))
		middle := b.Have(
			"G is a module presheaf",
			"module_site_presheaf(R,C,G,rest)",
			By(b.Unfolded(parts[1], site.ModuleSiteSheafDef)))
		target := b.Have(
			"H is a module presheaf",
			"module_site_presheaf(R,C,H,rH)",
			By(b.Unfolded(parts[2], site.ModuleSiteSheafDef)))
		coverage := b.Conjuncts(
			b.Unfolded(cover, site.CoverageDef),
			"category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		arrows := b.Have(
			"the family consists of covering arrows",
			"S⊆C.morphisms",
			BySets(obj, covers, coverage[1]))
		b.Show(
			"the sheaf row gives the two short exact rows of cochains",
			SplitConj(
				Case(
					"only the component sections must lift for the Čech row",
					By(
						source,
						middle,
						target,
						parts[3],
						parts[4],
						parts[5],
						arrows,
						onto,
						At(cech_complex.CechPresheafShortExactOnComponents, R, C, F, res, G, rest, H, rH, i, p, S))),
				Case(
					"the Godement row is exact for the given short exact sheaves",
					By(
						cover,
						points,
						short,
						obj,
						At(sheaf_cohomology.SheafCohomologyLongExact, R, C, J, X, P, a, F, res, G, rest, H, rH, i, p, U)))))
	}),
})}

// lerayGodementComponentsOnto — where the Godement complexes are exact in
// positive degrees over the overlaps of a cover S of U, the projection of each
// Godement term onto the next cycle sheaf is onto over the components of every
// overlap decomposition of S.
var lerayGodementComponentsOnto = lerayGodementComponentsOntoThm{family.Add(registry.ProofEntry{
	Name: "lerayGodementComponentsOnto", Key: "prop_56af2260d0a30719",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀k m:num.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"S ∈ J(U)",
			"∀q n:num. ∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ overlap_tuples(C, S, q) ∧ 0 < n ⇒ " +
				"    cocycles(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n) = " +
				"    coboundaries(godement_complex(R, C, X, P, a, F, res, overlap_source(C, t)), n)",
			"site_sheaf_map(R, " +
				"    C, " +
				"    «godementTerm»(k), " +
				"    «godementRestriction»(k), " +
				"    «cycleSheaf»(k + 1), " +
				"    «godementRestriction»(k + 1), " +
				"    «godementDifferential»(k))",
		},
		Conclusion: "∃N:set(prod(num, num → prod(M, M))). " +
			"    overlap_decomposition(C, S, m, N) ∧ «ontoAt»(k, N)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "cycles", Text: "λn:num. λU:A. " +
				"    group_kernel(«godementTerm»(n + 1, U).zero, " +
				"        «godementTerm»(n, U).carrier, " +
				"        «godementDifferential»(n, U))"},
			{Name: "cycleSheaf", Text: "λn:num. λU:A. restrict_module(«godementTerm»(n, U), «cycles»(n, U))"},
			{Name: "ontoAt", Text: "λk:num. " +
				"λN:set(prod(num, num → prod(M, M))). " +
				"∀t:prod(num, num → prod(M, M)). " +
				"    t ∈ N ⇒ " +
				"    image(«godementDifferential»(k, overlap_source(C, t)), " +
				"        «godementTerm»(k, overlap_source(C, t)).carrier) = " +
				"    «cycleSheaf»(k + 1, overlap_source(C, t)).carrier"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		U *Expr[A],
		S *Expr[Set[M]],
		k, m *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"each index is a point",
			"presheaf",
			"U is an object",
			"S covers U",
			"acyclic on the overlaps",
			"term projection")
		siteData := b.Conjuncts(
			b.Unfolded(h[0], cech_complex.DecomposableCoverageDef),
			"coverage",
			"overlap decompositions")
		cover := siteData[0]
		cat := b.Have(
			"the base is a category",
			"category(C)",
			By(cover, site.CoverageDef.At(C, J)))
		mapData := b.Conjuncts(
			b.Unfolded(h[6], site.SiteSheafMapDef),
			"pointwise linearity",
			"naturality")
		succ := b.TermAs[Nat]("k+1")
		positive := b.Have(
			"the successor degree is positive",
			"0<k+1",
			ByArith())
		N, decomp := b.ObtainAs[Set[lerayOverlapTuple]](
			"choose the overlap decomposition",
			"∃N:set(prod(num,num→prod(M,M))). overlap_decomposition(C,S,m,N)",
			By(h[3], h[4], siteData[1].At(U, S, m)))
		components := b.Conjuncts(
			b.Unfolded(decomp, cech_complex.OverlapDecompositionDef),
			"the components are tuples",
			"unique factorization")
		b.Take(N)
		b.Show(
			"these components have onto section projections",
			SplitConjAll(
				Case(
					"the chosen overlap decomposition",
					By(decomp)),
				Case(
					"the projection is onto at each component object",
					Derive(func(d *Argument) {
						t := d.FixAs[lerayOverlapTuple]("t")
						in := d.Assume()
						W := d.TermAs[A]("overlap_source(C,t)")
						tuple := d.Have(
							"the component is a tuple",
							"t∈overlap_tuples(C,S,m)",
							BySets(in, components[0]))
						object := d.Have(
							"the component source is an object",
							"overlap_source(C,t)∈C.objects",
							By(cat, tuple, cech_complex.OverlapSourceObject.At(C, S, m, t)))
						complex := d.Have(
							"the Godement sections over the source form a complex",
							"cochain_complex(R,«Q»(overlap_source(C,t)))",
							By(cover, h[1], h[2], object, At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, W)))
						exact := d.Have(
							"the component source has zero cohomology in degree k plus one",
							"cocycles(«Q»(overlap_source(C,t)),k+1)=coboundaries(«Q»(overlap_source(C,t)),k+1)",
							By(tuple, positive, h[5].At(m, succ, t)))
						lifts := d.Have(
							"exactness at the component source lifts every cycle",
							"«cycles»(k+1,overlap_source(C,t))⊆image( "+
								"    «godementDifferential»(k,overlap_source(C,t)),«godementTerm»(k,overlap_source(C,t)).carrier)",
							By(complex, exact, At(godement_complex.GodementExactIffTermOnto, R, C, X, P, a, F, res, W, k)))
						carrier := d.Have(
							"the kernel sheaf has the cycles as its sections",
							"«cycleSheaf»(k+1,overlap_source(C,t)).carrier=«cycles»(k+1,overlap_source(C,t))",
							Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
							Basic())
						image := d.TermAs[Set[treeClass]](
							"image( " +
								"    «godementDifferential»(k,overlap_source(C,t)),«godementTerm»(k,overlap_source(C,t)).carrier)")
						kernel := d.TermAs[Set[treeClass]]("«cycleSheaf»(k+1,overlap_source(C,t)).carrier")
						linear := d.Have(
							"the differential over the source is linear into the kernel sheaf",
							"module_homomorphism( "+
								"    R,«godementTerm»(k,overlap_source(C,t)),«cycleSheaf»(k+1,overlap_source(C,t)),«godementDifferential»( "+
								"        k,overlap_source(C,t)))",
							By(object, mapData[0].At(W)))
						into := d.Have(
							"the differential maps into the kernel sheaf",
							"image(«godementDifferential»(k,overlap_source(C,t)),«godementTerm»(k,overlap_source(C,t)).carrier)⊆«cycleSheaf»( "+
								"    k+1,overlap_source(C,t)).carrier",
							By(
								module_homomorphism.HomIn.Read(linear),
								set_image.ImageSubsetIff.At(
									d.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(k,overlap_source(C,t))"),
									d.TermAs[Set[treeClass]]("«godementTerm»(k,overlap_source(C,t)).carrier"),
									kernel)))
						d.Show(
							"so the differential is onto the kernel sheaf",
							By(into, lifts, carrier, set_order.SubsetAntisym.At(image, kernel)))
					}))))
	}),
})}
