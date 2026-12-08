package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/sheaf_cohomology"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// cartanRowOnto — on a site with decomposable coverage and conservative
// points, a short exact sequence of sheaves 0 → F → G → H → 0 whose left sheaf
// is Čech-acyclic is onto on sections over every object: the first Godement
// cohomology of F vanishes, so the long exact sequence makes the degree-zero
// map onto, and degree zero is the sections.
var cartanRowOnto = cartanRowOntoThm{family.Add(registry.ProofEntry{
	Name: "cartanRowOnto", Key: "prop_4dcd03f6508edd78",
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
			"∀U:A.",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"site_short_exact(R, C, J, F, res, G, rest, H, rH, i, p)",
			"cech_acyclic(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "image(p(U), G(U).carrier) = H(U).carrier",
		Abbrev: Abbrev{
			{Name: "Q0", Text: "λU:A. godement_complex(R, C, X, P, a, F, res, U)"},
			{Name: "Q1", Text: "λU:A. godement_complex(R, C, X, P, a, G, rest, U)"},
			{Name: "Q2", Text: "λU:A. godement_complex(R, C, X, P, a, H, rH, U)"},
			{Name: "qi", Text: "λU:A. λn:num. godement_complex_map(R, C, X, P, a, G, rest, U, i)"},
			{Name: "qp", Text: "λU:A. λn:num. godement_complex_map(R, C, X, P, a, H, rH, U, p)"},
			{Name: "u1", Text: "λU:A. λs:E. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, G, rest, U, s), " +
				"        godement_module(R, C, X, P, a, G, rest, m, U).zero)"},
			{Name: "u2", Text: "λU:A. λs:H. λm:num. " +
				"    COND(m = 0, " +
				"        godement_unit(R, C, X, P, a, H, rH, U, s), " +
				"        godement_module(R, C, X, P, a, H, rH, m, U).zero)"},
			{Name: "cmp1", Text: "λU:A. coset_map(«Q1»(U).add, coboundaries(«Q1»(U), 0)) ∘ «u1»(U)"},
			{Name: "cmp2", Text: "λU:A. coset_map(«Q2»(U).add, coboundaries(«Q2»(U), 0)) ∘ «u2»(U)"},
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
		given Fact,
	) {
		type Q1 = leraySheafCochain[E]
		type Q2 = leraySheafCochain[site.H]
		h := b.Conjuncts(
			given,
			"decomposable coverage",
			"conservative points",
			"the short exact row",
			"Čech acyclicity on the left",
			"the object")
		eachPoint := site_points.ConservativePointsArePoints.Read(h[1]).AsFact()
		cover := b.Have(
			"the site has coverage",
			"coverage(C,J)",
			By(h[0], cech_complex.DecomposableCoverageDef.At(C, J)))
		row := b.Conjuncts(
			b.Unfolded(h[2], site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"left exactness",
			"local onto")
		object := h[4]
		q1, q2 :=
			b.TermAs[chain_complex.ComplexOps[B, Q1]]("«Q1»(U)"),
			b.TermAs[chain_complex.ComplexOps[B, Q2]]("«Q2»(U)")
		cmp1, cmp2 := b.TermAs[Fun[E, Set[Q1]]]("«cmp1»(U)"), b.TermAs[Fun[site.H, Set[Q2]]]("«cmp2»(U)")
		section := b.TermAs[Fun[E, site.H]]("p(U)")
		exact := b.Have(
			"the Godement resolutions give a short exact row of section complexes",
			"short_exact_cochain_complexes(R,«Q0»(U),«Q1»(U),«Q2»(U),«qi»(U),«qp»(U))",
			By(
				cover,
				eachPoint,
				h[2],
				object,
				At(sheaf_cohomology.SheafCohomologyLongExact, R, C, J, X, P, a, F, res, G, rest, H, rH, i, p, U)))
		firstVanishes := b.Have(
			"the left sheaf has no first cohomology",
			"cocycles(«Q0»(U),1)=coboundaries(«Q0»(U),1)",
			By(h[0], h[1], row[0], h[3], object, At(cechAcyclicFirstExact, R, C, J, X, P, a, F, res, U)))
		classesOnto := b.Have(
			"so the projection is onto the degree-zero classes of the last complex",
			"image(cohomology_map(«Q2»(U),«qp»(U),0),cohomology_module(«Q1»(U),0).carrier)=cohomology_module( "+
				"    «Q2»(U),0).carrier",
			By(
				firstVanishes,
				cochain_complex.CohomologyClassCarrier.At(q1, b.TermAs[Nat]("0")),
				cochain_complex.CohomologyClassCarrier.At(q2, b.TermAs[Nat]("0")),
				cohomology_long_exact.CohomologyProjectionOnto.Read(exact).At(b.TermAs[Nat]("0"))))
		linear := b.Have(
			"the section projection is linear",
			"module_homomorphism(R,G(U),H(U),p(U))",
			By(object, b.Unfolded(row[4], site.SiteSheafMapDef)))
		degreeZeroMiddle := b.Have(
			"degree zero of the middle complex identifies with its sections",
			"module_isomorphism(R,G(U),cohomology_module(«Q1»(U),0),«cmp1»(U))",
			By(
				cover,
				h[1],
				row[1],
				object,
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, a, G, rest, U)))
		degreeZeroLast := b.Have(
			"degree zero of the last complex identifies with its sections",
			"module_isomorphism(R,H(U),cohomology_module(«Q2»(U),0),«cmp2»(U))",
			By(
				cover,
				h[1],
				row[2],
				object,
				At(sheaf_cohomology.GodementZeroSections, R, C, J, X, P, a, H, rH, U)))
		square := b.Have(
			"the induced degree-zero map identifies with the section projection",
			"∀s:E. s∈G(U).carrier ⇒ «cmp2»(U,p(U,s))=cohomology_map(«Q2»(U),«qp»(U),0,«cmp1»(U,s))",
			By(
				cover,
				h[1],
				row[1],
				row[2],
				row[4],
				object,
				At(sheaf_cohomology.GodementZeroSectionsNaturality, R, C, J, X, P, a, G, rest, H, rH, p, U)))
		b.Show(
			"the section projection is onto, as its degree-zero classes are",
			By(
				linear,
				degreeZeroMiddle,
				degreeZeroLast,
				square,
				classesOnto,
				At(
					module_homomorphism.OntoAcrossIsomorphisms,
					R,
					G.Apply(U),
					H.Apply(U),
					b.Term("cohomology_module(«Q1»(U),0)"),
					b.Term("cohomology_module(«Q2»(U),0)"),
					section,
					b.Term("cohomology_map(«Q2»(U),«qp»(U),0)"),
					cmp1,
					cmp2)))
	}),
})}

// cartanCechRowStep — in a short exact sequence of sheaves 0 → F → G → H → 0
// that is onto on sections, with F and G Čech-acyclic, the quotient H is Čech-
// acyclic: the Čech rows are short exact on every cover, and the long exact
// sequence carries the vanishing to H.
var cartanCechRowStep = cartanCechRowStepThm{family.Add(registry.ProofEntry{
	Name: "cartanCechRowStep", Key: "prop_8b9f2b68f4cb4ce6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀rest:(M → E → E). " +
			"∀H:(A → module_ops(B, H)). " +
			"∀rH:(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H).",
		Hypotheses: []string{
			"decomposable_coverage(C, J)",
			"site_short_exact(R, C, J, F, res, G, rest, H, rH, i, p)",
			"∀U:A. U ∈ C.objects ⇒ image(p(U), G(U).carrier) = H(U).carrier",
			"cech_acyclic(R, C, J, F, res)",
			"cech_acyclic(R, C, J, G, rest)",
		},
		Conclusion: "cech_acyclic(R, C, J, H, rH)",
		Abbrev: Abbrev{
			{Name: "Q0", Text: "site_cech_complex(R, C, F, res)"},
			{Name: "Q1", Text: "site_cech_complex(R, C, G, rest)"},
			{Name: "Q2", Text: "site_cech_complex(R, C, H, rH)"},
			{Name: "qi", Text: "λS:set(M). λm:num. site_cech_map(C, G, S, i)"},
			{Name: "qp", Text: "λS:set(M). λm:num. site_cech_map(C, H, S, p)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		G *Arrow[A, ModuleOps[B, E]],
		rest *Arrow2[M, E, E],
		H *Arrow[A, ModuleOps[B, site.H]],
		rH *Arrow2[M, site.H, site.H],
		i *Arrow2[A, D, E],
		p *Arrow2[A, E, site.H],
		decomposable, short, onto, left, middle Fact,
	) {
		data := b.Conjuncts(
			b.Unfolded(decomposable, cech_complex.DecomposableCoverageDef),
			"coverage",
			"overlap decompositions")
		coverage := b.Conjuncts(
			b.Unfolded(data[0], site.CoverageDef),
			"category",
			"covering arrows",
			"identities",
			"pullbacks",
			"composition")
		row := b.Conjuncts(
			b.Unfolded(short, site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"left exactness",
			"local onto")
		pre0 := b.Have(
			"the first sheaf is a module presheaf",
			"module_site_presheaf(R,C,F,res)",
			By(b.Unfolded(row[0], site.ModuleSiteSheafDef)))
		pre1 := b.Have(
			"the middle sheaf is a module presheaf",
			"module_site_presheaf(R,C,G,rest)",
			By(b.Unfolded(row[1], site.ModuleSiteSheafDef)))
		pre2 := b.Have(
			"the last sheaf is a module presheaf",
			"module_site_presheaf(R,C,H,rH)",
			By(b.Unfolded(row[2], site.ModuleSiteSheafDef)))
		inclusion := b.Unfolded(row[3], site.SiteSheafMapDef)
		projection := b.Unfolded(row[4], site.SiteSheafMapDef)
		objectwise := b.Have(
			"the row is short exact over each object",
			"∀W:A. W ∈ C.objects ⇒ short_exact_modules(R, F(W), G(W), H(W), i(W), p(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"the maps are homomorphisms over W, left exact there and onto",
					By(
						c.Assume(),
						inclusion,
						projection,
						row[5].At(W),
						onto.At(W),
						module_homomorphism.ShortExactModules.At(
							R,
							F.Apply(W),
							G.Apply(W),
							H.Apply(W),
							c.TermAs[Fun[D, E]]("i(W)"),
							c.TermAs[Fun[E, site.H]]("p(W)"))))
			}))
		leftAcyclic := b.Unfolded(left, godement_germ_families.CechAcyclicDef)
		middleAcyclic := b.Unfolded(middle, godement_germ_families.CechAcyclicDef)
		b.Show(
			"the right-hand Čech cohomology vanishes on each cover",
			Simp(Fwd(godement_germ_families.CechAcyclicDef)),
			Derive(func(c *Argument) {
				U := c.FixAs[A]("U")
				S := c.FixAs[Set[M]]("S")
				m := c.FixAs[Nat]("m")
				guards := c.Conjuncts(
					c.Assume(),
					"U is an object",
					"the family covers U",
					"the degree is positive")
				arrows := c.Have(
					"the cover consists of morphisms",
					"S⊆C.morphisms",
					BySets(guards[0], guards[1], coverage[1]))
				components := c.Have(
					"there is an overlap decomposition in every degree",
					"∀n:num. ∃N:set(prod(num,num→prod(M,M))). overlap_decomposition(C,S,n,N)",
					Derive(func(d *Argument) {
						n := d.FixAs[Nat]("n")
						d.Show(
							"choose an overlap decomposition in this degree",
							By(guards[0], guards[1], data[1].At(U, S, n)))
					}))
				exact := c.Have(
					"the Čech row is short exact since the section projection is onto",
					"short_exact_cochain_complexes(R,«Q0»(S),«Q1»(S),«Q2»(S),«qi»(S),«qp»(S))",
					By(
						pre0,
						pre1,
						pre2,
						row[3],
						row[4],
						objectwise,
						arrows,
						components,
						At(cech_complex.CechPresheafShortExact, R, C, F, res, G, rest, H, rH, i, p, S)))
				positive := c.Have(
					"the successor degree is positive",
					"0<m+1",
					ByArith())
				c.Show(
					"the connecting map is one-to-one into the vanishing cohomology of the next degree",
					By(
						guards[0],
						guards[1],
						guards[2],
						positive,
						middleAcyclic.At(U, S, m),
						leftAcyclic.At(U, S, c.TermAs[Nat]("m+1")),
						cohomology_long_exact.CoconnectingVanishing.Read(exact).At(m)))
			}))
	}),
})}
