package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/first_cech_sequence"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

// cartanRowOnto — if the kernel of a short exact sequence of sheaves is
// Čech-acyclic, the projection is onto on sections. Degree one on covers
// of the given object suffices to correct and glue local lifts.
var cartanRowOnto = cartanRowOntoThm{family.Add(registry.ProofEntry{
	Name: "cartanRowOnto",
	Key:  "prop_1eb3c5741f5cb9c",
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
			"∀p:(A → E → H). " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C, J)",
			"site_short_exact(R, C, J, F, res, G, rest, H, rH, i, p)",
			"cech_acyclic(R, C, J, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "image(p(U), G(U).carrier) = H(U).carrier",
		Abbrev: Abbrev{
			{Name: "Q", Text: "site_cech_complex(R, C, F, res)"},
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
		U *Expr[A],
		coverage, short, acyclic, object Fact,
	) {
		vanishing := b.Unfolded(acyclic, godement_germ_families.CechAcyclicDef)
		first := b.Have(
			"the kernel has vanishing first Čech cohomology on every cover of U",
			"∀S:set(M). S ∈ J(U) ⇒ cocycles(«Q»(S), 1) = coboundaries(«Q»(S), 1)",
			Derive(func(c *Argument) {
				S := c.FixAs[Set[M]]("S")
				c.Show(
					"apply acyclicity in degree one",
					By(object, c.Assume(), vanishing.At(U, S, c.Ctx().Nat(1))))
			}))
		b.Show(
			"each quotient section lifts over U",
			By(
				coverage,
				short,
				object,
				first,
				first_cech_sequence.CechFirstVanishingSectionsOnto.At(R, C, J, F, res, G, rest, H, rH, i, p, U)))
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
		coveringArrows := site.CoverageArrows.Read(data[0])
		row := b.Conjuncts(
			b.Unfolded(short, site.SiteShortExactDef),
			"first sheaf",
			"middle sheaf",
			"last sheaf",
			"inclusion",
			"projection",
			"left exactness",
			"local onto")
		pre0 := site.ModuleSheafPresheaf.Read(row[0])
		pre1 := site.ModuleSheafPresheaf.Read(row[1])
		pre2 := site.ModuleSheafPresheaf.Read(row[2])
		linearInclusion := site.SheafMapLinear.Read(row[3]).AsFact()
		linearProjection := site.SheafMapLinear.Read(row[4]).AsFact()
		objectwise := b.Have(
			"the row is short exact over each object",
			"∀W:A. W ∈ C.objects ⇒ short_exact_modules(R, F(W), G(W), H(W), i(W), p(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"the maps are homomorphisms over W, left exact there and onto",
					By(
						c.Assume(),
						linearInclusion.At(W),
						linearProjection.At(W),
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
					BySets(guards[0], guards[1], coveringArrows))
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
						c.Unfolded(
							cohomology_long_exact.CoconnectingVanishing.Read(exact).At(m),
							cochain_complex.CochainExactAtDef)))
			}))
	}),
})}
