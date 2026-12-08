// Local exactness of the Godement complex. A cocycle of positive degree is a
// class killed by the differential, padded with zero (godementCocycleEntries).
// At a lift q of a point, the germ of a cocycle of degree n + 1 is the germ of
// the differential of its subtree class at the first neighbourhood of q
// (godementCocycleGerm): read at q, the cofaces of the cocycle are its own germ
// and, shifted by one, the germs of the cofaces of the subtree class, and the
// cocycle equation makes the first the alternating sum of the rest. So at any
// lift of any point the cocycle is the differential of a class over a pointed
// neighbourhood (godementGermLocalBoundary, godementLocalClassBoundaries), and
// over such an arrow the restricted cocycle is a coboundary
// (godementGoodArrowCoboundary). The complex is exact at every point
// (GodementLocallyExact) and, for a conservative family of points, on a
// covering family (GodementExactOnCover).

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_germ_families"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// godementCocycleEntries — a cocycle of degree n + 1 of the complex of sections is a class of degree
// n + 1 killed by the differential, padded with zero in every other degree.
var godementCocycleEntries = godementCocycleEntriesThm{family.Add(registry.ProofEntry{
	Name: "godementCocycleEntries",
	Key:  "prop_23d783db520ab11e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{"σ ∈ cocycles(«complex»(U), n + 1)"},
		Conclusion: "σ(n + 1) ∈ «godementTerm»(n + 1, U).carrier ∧ " +
			"«godementDifferential»(n + 1, U, σ(n + 1)) = «godementTerm»(n + 1 + 1, U).zero ∧ " +
			"(∀m:num. m ≠ n + 1 ⇒ σ(m) = «godementTerm»(m, U).zero)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[godementCochain],
		cocycle Fact,
	) {
		next, twice := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("n + 1 + 1")
		q := b.TermAs[chain_complex.ComplexOps[B, godementCochain]]("«complex»(U)")
		cycle := b.Have(
			"the cochain lies in its term and its differential is zero",
			"σ ∈ «complex»(U).terms(n + 1) ∧ «complex»(U).d(n + 1, σ) = «complex»(U).zero",
			BySets(cocycle, cochain_complex.CocyclesDef.At(q, next)))
		cycleData := b.Conjuncts(
			cycle,
			"the cochain is in its term",
			"its differential is zero")
		coord := b.Conjuncts(
			At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, next, σ),
			"the cochains of the term",
			"the zero is coordinatewise",
			"the differential is supported")
		entries := b.Have(
			"the cochain has a class in its degree and zero in all others",
			"σ(n + 1) ∈ «godementTerm»(n + 1, U).carrier ∧ "+
				"(∀m:num. m ≠ n + 1 ⇒ σ(m) = «godementTerm»(m, U).zero)",
			By(cycleData[0], coord[0]))
		zeroEval := b.Have(
			"the cocycle equation holds at the next coordinate",
			"«complex»(U).d(n + 1, σ, n + 1 + 1) = «complex»(U).zero(n + 1 + 1)",
			cycleData[1].CongrArg(
				b.Term("λv:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). v(n + 1 + 1)")),
			Basic())
		killed := b.Have(
			"the class is killed by the differential",
			"«godementDifferential»(n + 1, U, σ(n + 1)) = «godementTerm»(n + 1 + 1, U).zero",
			By(zeroEval, coord[1].At(twice), At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, next, σ)))
		b.Show(
			"the entries of the cocycle",
			By(entries, killed))
	}),
})}

// godementGoodArrowCoboundary — over an arrow on which the class of a cocycle of degree n + 1 is the
// differential of a class of degree n, the restricted cocycle is a coboundary: the class of degree n,
// padded with zero, is a cochain of degree n with that differential.
var godementGoodArrowCoboundary = godementGoodArrowCoboundaryThm{family.Add(registry.ProofEntry{
	Name: "godementGoodArrowCoboundary",
	Key:  "prop_bda965ef12f4c5f4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀f:M. " +
			"∀w:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"σ ∈ cocycles(«complex»(U), n + 1)",
			"f ∈ C.morphisms",
			"C.target(f) = U",
			"w ∈ «godementTerm»(n, C.source(f)).carrier",
			"«godementDifferential»(n, C.source(f), w) = «godementRestriction»(n + 1, f, σ(n + 1))",
		},
		Conclusion: "(λm:num. «godementRestriction»(m, f, σ(m))) ∈ " +
			"coboundaries(«complex»(C.source(f)), n + 1)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			{Name: "preimage", Text: "λm:num. COND(m = n, w, «godementTerm»(m, C.source(f)).zero)"},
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
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[godementCochain],
		f *Expr[M],
		w *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf",
			"the cocycle",
			"the arrow",
			"its target",
			"the class over its source",
			"its differential")
		cat := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(h[0], site.CoverageCategory.At(C, J)))
		entries := b.Conjuncts(
			GroupPremises(h[3], At(godementCocycleEntries, R, C, X, P, a, F, res, n, U, σ)),
			"the class of the cocycle",
			"the class is killed by the differential",
			"the other entries vanish")
		allZero := b.Have(
			"each restriction preserves the zero of its degree",
			Statement{
				Binders:    "∀m:num. ∀g:M.",
				Hypotheses: []string{"g ∈ C.morphisms"},
				Conclusion: "«godementRestriction»(m, g, «godementTerm»(m, C.target(g)).zero) = " +
					"«godementTerm»(m, C.source(g)).zero",
			},
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				c.FixAs[M]("g")
				morphism := c.Assume()
				sheaf := c.Have(
					"the degree is a sheaf of modules",
					"module_site_sheaf(R, C, J, «godementTerm»(m), «godementRestriction»(m))",
					By(h[0], h[1], h[2], At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, m)))
				modules := c.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(m)")
				r := c.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(m)")
				presheaf := c.Have(
					"the sheaf is a module presheaf",
					"module_site_presheaf(R, C, «godementTerm»(m), «godementRestriction»(m))",
					By(sheaf, site.ModuleSiteSheafDef.At(R, C, J, modules, r)))
				linear := c.Have(
					"the restriction is linear",
					"module_homomorphism(R, "+
						"    «godementTerm»(m, C.target(g)), "+
						"    «godementTerm»(m, C.source(g)), "+
						"    «godementRestriction»(m, g))",
					By(morphism, presheaf, site.ModuleSitePresheafDef.At(R, C, modules, r)))
				c.Show(
					"a linear restriction preserves zero",
					By(module_homomorphism.HomZero.Read(linear)))
			}))
		V := b.TermAs[A]("C.source(f)")
		u := b.TermAs[godementCochain]("«preimage»")
		coords := b.Conjuncts(
			At(GodementCochainCoordinates, R, C, X, P, a, F, res, V, n, u),
			"the cochains of the term",
			"zero in each degree",
			"the packed differential")
		uIn := b.Have(
			"the class embeds as a cochain of degree n",
			"«preimage» ∈ «complex»(C.source(f)).terms(n)",
			By(h[6], coords[0]))
		uD := b.Have(
			"the cochain has the restricted cocycle as its differential",
			"«complex»(C.source(f)).d(n, «preimage») = (λm:num. «godementRestriction»(m, f, σ(m)))",
			Funext(),
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				formula := c.Have(
					"the packed differential is supported in the next degree",
					"«complex»(C.source(f)).d(n, «preimage», m) = "+
						"COND(m = n + 1, «godementDifferential»(n, C.source(f), w), «godementTerm»(m, C.source(f)).zero)",
					By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, V, n, u)))
				c.Cases(c.Term("m = n + 1"))
				c.When(
					"in the next degree it is the given differential",
					func(d *Argument, active Fact) {
						d.Show(
							"read the local differential equation at the active coordinate",
							Simp(Fwd(formula), Fwd(active)),
							By(h[7]))
					})
				c.Otherwise(
					"both cochains vanish in the other degrees",
					func(d *Argument, off Fact) {
						d.Show(
							"restriction preserves the zero of the other degrees",
							Simp(Fwd(formula), Fwd(off)),
							By(off, h[4], h[5], entries[2].At(m), allZero.At(m, f)))
					})
			}))
		object := b.Have(
			"the source of the arrow is an object",
			"C.source(f) ∈ C.objects",
			By(h[4], category.MorphismEnds.Read(cat).AsFact().At(f)))
		complex := b.Have(
			"the sections over the source form a cochain complex",
			"cochain_complex(R, «complex»(C.source(f)))",
			By(h[0], h[1], h[2], object, At(GodementComplexes, R, C, J, X, P, a, F, res, V)))
		image := set_image.FunInImage.At(
			b.TermAs[Fun[godementCochain, godementCochain]]("«complex»(C.source(f)).d(n)"),
			b.TermAs[Set[godementCochain]]("«complex»(C.source(f)).terms(n)"),
			u)
		b.Show(
			"the restricted cocycle lies in the image of the differential",
			By(uIn, uD, image, cochain_complex.CoboundariesSucc.Read(complex).AsFact().At(n)))
	}),
})}

// GodementLocallyExact — the complex of sections of the Godement resolution is exact at every point:
// over a pointed neighbourhood of any lift of a point, a cocycle of positive degree restricts to a
// coboundary.
var GodementLocallyExact = godementLocallyExactThm{family.Add(registry.ProofEntry{
	Name: "GodementLocallyExact",
	Key:  "prop_5023ba844292e3b1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀i:I. " +
			"∀x:Z.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"σ ∈ cocycles(«complex»(U), n + 1)",
			"i ∈ X",
			"x ∈ P(i, U)",
		},
		Conclusion: "∃f:M. ∃y:Z. " +
			"    site_point_arrow(C, P(i), a(i), U, x, f, y) ∧ " +
			"    (λm:num. «godementRestriction»(m, f, σ(m))) ∈ coboundaries(«complex»(C.source(f)), n + 1)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res)"},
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
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[godementCochain],
		i *Expr[I],
		x *Expr[Z],
		coverage, points, presheaf, object, cocycle, index, lift Fact,
	) {
		entries := b.Conjuncts(
			GroupPremises(cocycle, At(godementCocycleEntries, R, C, X, P, a, F, res, n, U, σ)),
			"the class of the cocycle",
			"the class is killed by the differential",
			"the other entries vanish")
		f, y, local := b.Obtain2As[M, Z](
			"over a pointed neighbourhood of the lift the class is a differential",
			"∃f:M. ∃y:Z. "+
				"    f ∈ C.morphisms ∧ "+
				"    C.target(f) = U ∧ "+
				"    y ∈ P(i, C.source(f)) ∧ "+
				"    a(i, f, y) = x ∧ "+
				"    (∃w:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
				"        w ∈ «godementTerm»(n, C.source(f)).carrier ∧ "+
				"        «godementDifferential»(n, C.source(f), w) = «godementRestriction»(n + 1, f, σ(n + 1)))",
			By(
				coverage,
				points,
				presheaf,
				object,
				entries[0],
				entries[1],
				index,
				lift,
				At(
					godementLocalClassBoundaries,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					n,
					U,
					b.TermAs[treeClass]("σ(n + 1)"),
					i,
					x)))
		parts := b.Conjuncts(
			local,
			"the arrow",
			"its target",
			"the lift over its source",
			"it lifts x",
			"a preimage of the class")
		w, preimage := b.UnpackAs[treeClass](parts[4], "w")
		pre := b.Conjuncts(
			preimage,
			"the class over the source",
			"its differential")
		boundary := b.Have(
			"the restricted cocycle is a coboundary",
			"(λm:num. «godementRestriction»(m, f, σ(m))) ∈ coboundaries(«complex»(C.source(f)), n + 1)",
			By(
				coverage,
				points,
				presheaf,
				cocycle,
				parts[0],
				parts[1],
				pre[0],
				pre[1],
				At(godementGoodArrowCoboundary, R, C, J, X, P, a, F, res, n, U, σ, f, w)))
		b.Take(f)
		b.Take(y)
		b.Show(
			"the arrow lifts the point and carries the coboundary",
			Simp(Fwd(site_points.SitePointArrowDef)),
			By(parts[0], parts[1], parts[2], parts[3], boundary))
	}),
})}

// GodementExactOnCover — for a conservative family of points, a cocycle of positive degree of the
// complex of sections is a coboundary on a covering family: the arrows over which its class is a
// differential reach every lift of every point and are stable under refinement.
var GodementExactOnCover = godementExactOnCoverThm{family.Add(registry.ProofEntry{
	Name: "GodementExactOnCover",
	Key:  "prop_189134579027a7d8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀σ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"conservative_points(C, J, X, P, a)",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"σ ∈ cocycles(«complex»(U), n + 1)",
		},
		Conclusion: "∃S:set(M). " +
			"    S ∈ J(U) ∧ " +
			"    (∀f:M. " +
			"        f ∈ S ⇒ " +
			"        (λm:num. «godementRestriction»(m, f, σ(m))) ∈ " +
			"        coboundaries(«complex»(C.source(f)), n + 1))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res)"},
			// An arrow into U over whose source the class of the cocycle is a differential.
			{Name: "good", Text: "λf:M. " +
				"    f ∈ C.morphisms ∧ " +
				"    C.target(f) = U ∧ " +
				"    (∃w:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"        w ∈ «godementTerm»(n, C.source(f)).carrier ∧ " +
				"        «godementDifferential»(n, C.source(f), w) = «godementRestriction»(n + 1, f, σ(n + 1)))"},
			{Name: "goodArrows", Text: "{f:M | «good»(f)}"},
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
		n *Expr[Nat],
		U *Expr[A],
		σ *Expr[godementCochain],
		coverage, conservative, presheaf, object, cocycle Fact,
	) {
		eachPoint := site_points.ConservativePointsArePoints.Read(conservative).AsFact()
		cat := b.Have(
			"the site has an underlying category",
			"category(C)",
			By(coverage, site.CoverageCategory.At(C, J)))
		next := b.TermAs[Nat]("n+1")
		class := b.TermAs[treeClass]("σ(n+1)")
		good := b.TermAs[Set[M]]("«goodArrows»")
		entries := b.Conjuncts(
			GroupPremises(cocycle, At(godementCocycleEntries, R, C, X, P, a, F, res, n, U, σ)),
			"the class of the cocycle",
			"the class is killed by the differential",
			"the other entries vanish")
		reach := b.Have(
			"good arrows reach every lift of every point",
			"∀i:I. ∀x:Z. i∈X ∧ x∈P(i,U) ⇒ ∃f:M. ∃y:Z. site_point_arrow(C,P(i),a(i),U,x,f,y) ∧ «good»(f)",
			Derive(func(c *Argument) {
				i, x := c.FixAs[I]("i"), c.FixAs[Z]("x")
				lift := c.Conjuncts(
					c.Assume(),
					"the index",
					"the lift")
				f, y, local := c.Obtain2As[M, Z](
					"over a pointed neighbourhood of the lift the class is a differential",
					"∃f:M. ∃y:Z. f∈C.morphisms ∧ C.target(f)=U ∧ y∈P(i,C.source(f)) ∧ a(i,f,y)=x ∧ «good»(f)",
					By(
						coverage,
						eachPoint,
						presheaf,
						object,
						entries[0],
						entries[1],
						lift[0],
						lift[1],
						At(godementLocalClassBoundaries, R, C, J, X, P, a, F, res, n, U, class, i, x)))
				c.Take(f)
				c.Take(y)
				c.Show(
					"the good arrow lifts the point",
					Simp(Fwd(site_points.SitePointArrowDef)),
					By(local))
			}))
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		lo, hi :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, r :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		carriers := b.Have(
			"the adjacent degrees have presheaves of section carriers",
			"site_presheaf(C,λW:A. «godementTerm»(n,W).carrier,«godementRestriction»(n)) ∧ "+
				"site_presheaf(C,λW:A. «godementTerm»(n+1,W).carrier,«godementRestriction»(n+1))",
			By(
				coverage,
				eachPoint,
				presheaf,
				levels.At(n),
				levels.At(next),
				site.ModuleSiteSheafDef.At(R, C, J, lo, s),
				site.ModuleSiteSheafDef.At(R, C, J, hi, r),
				site.ModuleSitePresheafDef.At(R, C, lo, s),
				site.ModuleSitePresheafDef.At(R, C, hi, r)))
		carrierPresheaves := b.Conjuncts(
			carriers,
			"the lower section presheaf",
			"the upper section presheaf")
		lowerLaws := b.Conjuncts(
			b.Unfolded(carrierPresheaves[0], site.SitePresheafDef),
			"the lower category",
			"lower restriction preserves sections",
			"lower identity restrictions",
			"lower composite restrictions")
		upperLaws := b.Conjuncts(
			b.Unfolded(carrierPresheaves[1], site.SitePresheafDef),
			"the upper category",
			"upper restriction preserves sections",
			"upper identity restrictions",
			"upper composite restrictions")
		naturality := b.Have(
			"each restriction commutes with the lower differential",
			Statement{
				Binders: "∀f:M. ∀w:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
				Hypotheses: []string{
					"f∈C.morphisms",
					"w∈«godementTerm»(n,C.target(f)).carrier",
				},
				Conclusion: "«godementDifferential»(n,C.source(f),«godementRestriction»(n,f,w))=«godementRestriction»( " +
					"    n+1,f,«godementDifferential»(n,C.target(f),w))",
			},
			By(
				coverage,
				eachPoint,
				presheaf,
				At(godementDifferentialIsSheafMap, R, C, J, X, P, a, F, res, n),
				site.SiteSheafMapDef.At(
					R, C, lo, s, hi, r, b.TermAs[Fun2[A, treeClass, treeClass]]("«godementDifferential»(n)"))))
		refines := b.Have(
			"a further restriction of a good arrow is good",
			Statement{
				Binders: "∀f k:M.",
				Hypotheses: []string{
					"f∈C.morphisms",
					"C.target(f)=U",
					"k∈C.morphisms",
					"C.target(k)=C.source(f)",
					"«good»(f)",
				},
				Conclusion: "«good»(C.compose(f,k))",
			},
			Derive(func(c *Argument) {
				f, k := c.FixAs[M]("f"), c.FixAs[M]("k")
				in := c.Assume()
				w, old := c.ObtainAs[treeClass](
					"choose the local preimage on the good arrow's source",
					"∃w:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
						"    w∈«godementTerm»(n,C.source(f)).carrier ∧ "+
						"    «godementDifferential»(n,C.source(f),w)=«godementRestriction»(n+1,f,σ(n+1))",
					By(in))
				oldData := c.Conjuncts(
					old,
					"the original preimage is a section",
					"its boundary is the original restriction")
				incident := c.Have(
					"the refinement lands over the source of the covering arrow",
					"C.target(k)=C.source(f)",
					By(in))
				inDomain := c.Have(
					"the old vector is a section over the target of the refinement",
					"w∈«godementTerm»(n,C.target(k)).carrier",
					Simp(Fwd(incident)),
					By(oldData[0]))
				arrow := c.Have(
					"the refinement is a morphism",
					"k∈C.morphisms",
					By(in))
				newIn := c.Have(
					"the restricted preimage is a section over the refined neighbourhood",
					"«godementRestriction»(n,k,w)∈«godementTerm»(n,C.source(k)).carrier",
					By(arrow, inDomain, lowerLaws[1].At(k, w)))
				compose := c.Have(
					"restricting the original cocycle in two steps is the composite restriction",
					"«godementRestriction»(n+1,C.compose(f,k),σ(n+1))=«godementRestriction»( "+
						"    n+1,k,«godementRestriction»(n+1,f,σ(n+1)))",
					By(in, entries[0], upperLaws[3].At(k, f, class)))
				commutes := c.Have(
					"the differential of the restricted preimage is the restriction of its differential",
					"«godementDifferential»(n,C.source(k),«godementRestriction»(n,k,w))=«godementRestriction»( "+
						"    n+1,k,«godementDifferential»(n,C.target(k),w))",
					By(arrow, inDomain, naturality.At(k, w)))
				newEq := c.Have(
					"its differential is the composite restriction of the cocycle",
					"«godementDifferential»(n,C.source(k),«godementRestriction»(n,k,w))=«godementRestriction»( "+
						"    n+1,C.compose(f,k),σ(n+1))",
					Simp(Fwd(commutes), Fwd(incident), Fwd(oldData[1]), Fwd(compose)),
					Basic())
				comp := c.Have(
					"the composite has the same target and the refined source",
					"C.compose(f,k)∈C.morphisms ∧ C.target(C.compose(f,k))=U ∧ C.source(C.compose(f,k))=C.source(k)",
					By(Normalized, in, category.CompositeMorphism.Read(cat).AsFact().At(k, f)))
				c.Show(
					"the restricted preimage demonstrates the composite is good",
					SplitConjAll(
						Case(
							"the composite is an arrow",
							By(comp)),
						Case(
							"the composite lands in the base object",
							By(comp)),
						Case(
							"there is a preimage over the refined neighbourhood",
							Derive(func(d *Argument) {
								d.Take(d.TermAs[treeClass]("«godementRestriction»(n,k,w)"))
								d.Show(
									"the restricted preimage has the required boundary",
									By(comp, newIn, newEq))
							})),
					))
			}))
		stable := b.Have(
			"the good arrows are stable under refinement",
			Statement{
				Binders: "∀f k:M.",
				Hypotheses: []string{
					"f∈«goodArrows»",
					"f∈C.morphisms",
					"C.target(f)=U",
					"k∈C.morphisms",
					"C.target(k)=C.source(f)",
				},
				Conclusion: "C.compose(f,k)∈«goodArrows»",
			},
			BySets(refines))
		reaching := b.Have(
			"the good arrows reach every lift of every point",
			"∀i:I. ∀x:Z. i∈X ∧ x∈P(i,U) ⇒ ∃f:M. ∃y:Z. f∈«goodArrows» ∧ site_point_arrow(C,P(i),a(i),U,x,f,y)",
			BySets(reach))
		S, cover := b.ObtainAs[Set[M]](
			"conservativity refines the good arrows to a covering family",
			"∃S:set(M). S∈J(U) ∧ S⊆«goodArrows»",
			BySets(
				conservative,
				object,
				stable,
				reaching,
				At(site_points.ConservativePointCover, C, J, X, P, a, U, good)))
		coverData := b.Conjuncts(
			cover,
			"the covering family",
			"its arrows are good")
		b.Take(S)
		b.Show(
			"the covering family presents the restricted cocycle as a coboundary",
			SplitConj(
				Case(
					"the family covers the object",
					By(coverData[0])),
				Case(
					"over every arrow of the family the restricted cocycle is a coboundary",
					Derive(func(c *Argument) {
						f := c.FixAs[M]("f")
						onCover := c.Assume()
						data := c.Have(
							"the covering arrow is good",
							"«good»(f)",
							BySets(onCover, coverData[1]))
						parts := c.Conjuncts(
							data,
							"the arrow",
							"its target",
							"a preimage of the class")
						w, preimage := c.UnpackAs[treeClass](parts[2], "w")
						pre := c.Conjuncts(
							preimage,
							"the class over the source",
							"its differential")
						c.Show(
							"over a good arrow the restricted cocycle is a coboundary",
							By(
								coverage,
								eachPoint,
								presheaf,
								cocycle,
								parts[0],
								parts[1],
								pre[0],
								pre[1],
								At(godementGoodArrowCoboundary, R, C, J, X, P, a, F, res, n, U, σ, f, w)))
					})),
			))
	}),
})}

// godementCocycleGerm — for a cocycle of degree n + 1 represented by a tree τ over U, the germ of
// its class at a lift q to U is the germ, at the first neighbourhood (W, x) of q in τ, of the
// differential of the class of the subtree of τ at q. Read through the identification of the
// degree n + 2 with the families of subtree germs, the cofaces of the cocycle are, at q, its own
// germ (the first) and the germs of the cofaces of the subtree class (the later ones, shifted by
// one); the cocycle equation says their alternating sum vanishes, so the first is the alternating
// sum of the rest — the germ of the differential of the subtree class.
var godementCocycleGerm = godementCocycleGermThm{family.Add(registry.ProofEntry{
	Name: "godementCocycleGerm",
	Key:  "prop_6359f08bac1619f2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀q:prod(I,Z).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
			"τ∈«godementTrees»(n+1,U)",
			"q∈godement_lifts(X,P, U)",
			"«godementDifferential»(n+1,U,«cycleClass»)=«godementTerm»(n+1+1,U).zero",
		},
		Conclusion: "«germ»(U,snd(q),«cycleClass»)=«germ»(«W»,«x»,«godementDifferential»( " +
			"        n,«W»,«lowerSection»))",
		Abbrev: Abbrev{
			{Name: "pointStalk", Text: "λk:num. λq:prod(I,Z). " +
				"    site_stalk(C,P(fst(q)),a(fst(q)),«godementTerm»(k),«godementRestriction»(k))"},
			{Name: "rootGerm", Text: "λk:num. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λq:prod(I,Z). " +
				"    site_germ( " +
				"        C,P(fst(q)),a(fst(q)),λW:A. «godementTerm»(k,W).carrier,«godementRestriction»(k),fst(t(«singlePath»(q))),fst(snd(t(«singlePath»(q)))),«godementClass»(k,fst(t(«singlePath»(q))),«subtree»(t,q)))"},
			{Name: "rootFamily", Text: "λk:num. " +
				"λV:A. " +
				"λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λq:prod(I,Z). " +
				"    COND(q∈godement_lifts(X,P, V),«rootGerm»(k,t,q),«pointStalk»(k,q).zero)"},
			{Name: "cycleClass", Text: "«godementClass»(n+1,U,τ)"},
			{Name: "W", Text: "fst(τ(«singlePath»(q)))"},
			{Name: "x", Text: "fst(snd(τ(«singlePath»(q))))"},
			{Name: "lowerTree", Text: "«subtree»(τ,q)"},
			{Name: "lowerSection", Text: "«godementClass»(n,«W»,«lowerTree»)"},
			{Name: "germ", Text: "site_germ( " +
				"    C,P(fst(q)),a(fst(q)),λV:A. «godementTerm»(n+1,V).carrier,«godementRestriction»(n+1))"},
			{Name: "stalk", Text: "«pointStalk»(n+1,q)"},
			{Name: "comparisonAt", Text: "λV:A. " +
				"λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr:prod(I,Z). " +
				"    COND( " +
				"        r∈godement_lifts(X,P, V),⋃{«rootGerm»(n+1,t,r):set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))))) | t:prod(num,num→prod(I,Z))→prod(A,prod(Z,D)) | t∈γ},«pointStalk»( " +
				"            n+1,r).zero)"},
			{Name: "comparison", Text: "«comparisonAt»(U)"},
			{Name: "evaluate", Text: "λγ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). «comparison»(γ,q)"},
			{Name: "headTerms", Text: "λj:num. «evaluate»(«classCoface»(n+1,j,U,«cycleClass»))"},
			{Name: "tailTerms", Text: "λj:num. «germ»(«W»,«x»,«classCoface»(n,j,«W»,«lowerSection»))"},
			{Name: "tailSum", Text: "module_sum( " +
				"    «stalk».add,«stalk».zero,0..n+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«tailTerms»(j)))"},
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
		n *Expr[Nat],
		U *Expr[A],
		τ *Expr[germTree],
		q *Expr[pointLift],
		coverage, points, presheaf, object, tree, lift, cocycle Fact,
	) {
		zero, next, top := b.TermAs[Nat]("0"), b.TermAs[Nat]("n+1"), b.TermAs[Nat]("n+1+1")
		W, x := b.TermAs[A]("«W»"), b.TermAs[Z]("«x»")
		gamma, lower := b.TermAs[treeClass]("«cycleClass»"), b.TermAs[treeClass]("«lowerSection»")
		S, T :=
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1+1,U)"),
			b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,«W»)")
		stalk := b.TermAs[ModuleOps[B, subtreeGerm]]("«stalk»")
		local := b.Have(
			"the first neighbourhood of q is pointed, with a subtree of degree n over it",
			"«W»∈C.objects ∧ «x»∈P(fst(q),«W») ∧ «lowerTree»∈«godementTrees»(n,«W»)",
			By(tree, lift, godement_trees.GodementSuccessorTrees.At(C, X, P, F, n, U, τ)))
		gIn := b.Have(
			"the cocycle is a class of degree n + 1",
			"«cycleClass»∈«godementTerm»(n+1,U).carrier",
			By(tree, godement_trees.GodementClassCarrier.At(R, C, X, P, a, F, res, next, U, gamma)))
		lIn := b.Have(
			"the subtree class is a class of degree n",
			"«lowerSection»∈«godementTerm»(n,«W»).carrier",
			By(local, godement_trees.GodementClassCarrier.At(R, C, X, P, a, F, res, n, W, lower)))
		index := b.Have(
			"q is a lift of an index of the family",
			"fst(q)∈X",
			BySets(lift, godement_trees.GodementLiftsDef.At(X, P, U)))
		point := b.Have(
			"so its index is a point",
			"site_point(C,J,P(fst(q)),a(fst(q)))",
			By(points, index))
		nextTerm, nextRes :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		middle := b.Have(
			"degree n + 1 is a presheaf of modules",
			"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				coverage,
				points,
				presheaf,
				godement_terms.GodementLevels.At(R, C, J, X, P, a, F, res, next),
				site.ModuleSiteSheafDef.At(R, C, J, nextTerm, nextRes)))
		germAt := b.Have(
			"taking germs of degree n + 1 at the point of q is linear",
			Statement{
				Binders: "∀V:A. ∀z:Z.",
				Hypotheses: []string{
					"V ∈ C.objects",
					"z ∈ P(fst(q), V)",
				},
				Conclusion: "module_homomorphism(R, «godementTerm»(n + 1, V), «stalk», «germ»(V, z))",
			},
			By(
				site_points.SitePointFiltering.Read(point),
				middle,
				site_points.StalkModule.At[B, A, M, Z, treeClass, treeClass](
					R,
					C,
					b.TermAs[Fun[A, Set[Z]]]("P(fst(q))"),
					b.TermAs[Fun2[M, Z, Z]]("a(fst(q))"),
					nextTerm,
					nextRes)))
		localGerm := b.Have(
			"in particular at the first neighbourhood",
			"module_homomorphism(R,«godementTerm»(n+1,«W»),«stalk»,«germ»(«W»,«x»))",
			By(local, germAt.At(W, x)))
		comparisonLaws := b.Conjuncts(
			b.Simplified(
				GroupPremises(
					coverage,
					points,
					presheaf,
					godement_terms.GodementSuccessorSheafIdentification.At(R, C, J, X, P, a, F, res, next)),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(carrier.SingleEntry)),
			"degree n + 2 is the module of families of subtree germs",
			"the identification is natural",
			"it reads a class from its subtree germs")
		families := b.TermAs[ModuleOps[B, subtreeFamily]](
			"godement_sheaf(C,X,P,a,«godementTerm»(n+1),«godementRestriction»(n+1),U)")
		read := b.TermAs[Fun[treeClass, subtreeFamily]]("«comparison»")
		readLinear := b.Have(
			"the identification over U is linear",
			"module_homomorphism( "+
				"    R,«godementTerm»(n+1+1,U),godement_sheaf(C,X,P,a,«godementTerm»(n+1),«godementRestriction»(n+1),U),«comparison»)",
			By(
				object,
				comparisonLaws[0].At(U),
				module_homomorphism.ModuleIsomorphismDef.At(R, S, families, read)))
		project := b.TermAs[Fun[subtreeFamily, subtreeGerm]](
			"λv:(prod(I,Z)→set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). v(q)")
		projectLinear := b.Have(
			"reading a family at q is linear",
			"module_homomorphism( "+
				"    R,godement_sheaf(C,X,P,a,«godementTerm»(n+1),«godementRestriction»(n+1),U),«stalk»,λv:(prod(I,Z)→set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). v(q))",
			By(
				coverage,
				points,
				middle,
				object,
				lift,
				godement_germ_families.GodementFamilyProjection.At(R, C, J, X, P, a, nextTerm, nextRes, U, q)))
		eval := b.TermAs[Fun[treeClass, subtreeGerm]]("«evaluate»")
		evaluation := b.Have(
			"reading a class of degree n + 2 at q is linear",
			"module_homomorphism(R,«godementTerm»(n+1+1,U),«stalk»,«evaluate»)",
			By(
				lift,
				b.Simplified(
					GroupPremises(
						readLinear, projectLinear, module_homomorphism.HomCompose.At(R, S, families, stalk, read, project)),
					Fwd(functions.ComposeApply))))
		reads := b.Have(
			"at q a class of degree n + 2 reads the germ of the subtree of its representative",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"t ∈ «godementTrees»(n + 1 + 1, U)",
				},
				Conclusion: "«evaluate»(«godementClass»(n + 1 + 1, U, t)) = «rootGerm»(n + 1, t, q)",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[germTree]("t")
				reading := c.Have(
					"the class is identified by its family of subtree germs",
					"«comparisonAt»(U,«godementClass»(n+1+1,U,t))=«rootFamily»(n+1,U,t)",
					By(object, c.Assume(), comparisonLaws[2].At(U, t)))
				atQ := c.Have(
					"the two families agree at q",
					"«evaluate»(«godementClass»(n+1+1,U,t))=«rootFamily»(n+1,U,t,q)",
					reading.CongrArg(
						c.Term("λw:(prod(I,Z)→set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). w(q)")),
					Basic())
				c.Show(
					"q is a lift to U",
					By(lift, atQ))
			}))
		faces := GodementCofaces.At(R, C, J, X, P, a, F, res, next, zero)
		head := b.Have(
			"the first coface of the cocycle reads, at q, its own germ",
			"«headTerms»(0)=«germ»(U,snd(q),«cycleClass»)",
			Derive(func(c *Argument) {
				first := c.TermAs[germTree]("godement_coface(U,0,τ)")
				bound := c.Have(
					"the first coface is admissible",
					"0≤n+1+1",
					ByArith())
				valid := c.Have(
					"the first coface of τ is a tree of degree n + 2",
					"godement_coface(U,0,τ)∈«godementTrees»(n+1+1,U)",
					By(object, tree, bound, godement_trees.GodementCofaceTrees.At(C, X, P, F, U, next, zero, τ)))
				represented := c.Have(
					"the first coface of the class is the class of the first coface of τ",
					"«classCoface»(n+1,0,U,«cycleClass»)=«godementClass»(n+1+1,U,godement_coface(U,0,τ))",
					By(coverage, points, presheaf, object, tree, bound, faces))
				germs := c.Have(
					"the first coface of τ has the germs of the cocycle as its subtree germs",
					"«rootFamily»(n+1,U,godement_coface(U,0,τ))=λr:prod(I,Z). COND(r∈godement_lifts(X,P, U),site_germ(C,P(fst(r)),a(fst(r)),λV:A. «godementTerm»(n+1,V).carrier,«godementRestriction»(n+1),U,snd(r),«cycleClass»),«pointStalk»(n+1,r).zero)",
					By(
						object,
						tree,
						c.Simplified(
							GroupPremises(object, tree, GodementFirstCofaceGerms.At(R, C, X, P, a, F, res, next, U, τ)),
							Fwd(pairs.Fst),
							Fwd(pairs.Snd),
							Fwd(carrier.SingleEntry))))
				family := c.Have(
					"the two families agree at q",
					"«rootFamily»(n+1,U,godement_coface(U,0,τ),q)=COND( "+
						"    q∈godement_lifts(X,P, U),«germ»(U,snd(q),«cycleClass»),«stalk».zero)",
					germs.CongrArg(
						c.Term("λw:(prod(I,Z)→set(prod(A,prod(Z,set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))))). w(q)")),
					Basic())
				atQ := c.Have(
					"q is a lift to U",
					"«rootGerm»(n+1,godement_coface(U,0,τ),q)=«germ»(U,snd(q),«cycleClass»)",
					By(lift, family))
				reading := c.Have(
					"the first coface of τ reads, at q, its subtree germ",
					"«evaluate»(«godementClass»(n+1+1,U,godement_coface(U,0,τ)))=«rootGerm»( "+
						"    n+1,godement_coface(U,0,τ),q)",
					By(valid, reads.At(first)))
				c.Show(
					"the reading of the first coface",
					Simp(Fwd(represented), Fwd(reading), Fwd(atQ)),
					Basic())
			}))
		shift := b.Have(
			"each later coface of the cocycle reads, at q, the "+
				"germ of the coface before it of the subtree class",
			"∀j:num. j∈0..n+1 ⇒ «headTerms»(j+1)=«tailTerms»(j)",
			Simp(Fwd(num_segment.MembershipFromZero)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				j1 := c.TermAs[Nat]("j+1")
				bounds := c.Have(
					"both indices are admissible",
					"j≤n+1 ∧ j+1≤n+1+1 ∧ 0<n+1",
					ByArith(c.Assume()))
				later := c.TermAs[germTree]("godement_coface(U,j+1,τ)")
				valid := c.Have(
					"the coface j + 1 of τ is a tree of degree n + 2",
					"godement_coface(U,j+1,τ)∈«godementTrees»(n+1+1,U)",
					By(object, tree, bounds, godement_trees.GodementCofaceTrees.At(C, X, P, F, U, next, j1, τ)))
				larger := c.Have(
					"the coface j + 1 of the class is the class of the coface j + 1 of τ",
					"«classCoface»(n+1,j+1,U,«cycleClass»)=«godementClass»(n+1+1,U,godement_coface(U,j+1,τ))",
					By(
						coverage,
						points,
						presheaf,
						object,
						tree,
						bounds,
						GodementCofaces.At(R, C, J, X, P, a, F, res, next, j1)))
				smaller := c.Have(
					"the coface j of the subtree class is the class of the coface j of the subtree",
					"«classCoface»(n,j,«W»,«lowerSection»)=«godementClass»(n+1,«W»,godement_coface(«W»,j,«lowerTree»))",
					By(coverage, points, presheaf, local, bounds, GodementCofaces.At(R, C, J, X, P, a, F, res, n, j)))
				subtree := c.Conjuncts(
					GroupPremises(
						bounds, godementPositiveCofaceSubtreeClass.At(R, C, X, P, a, F, res, next, j, U, τ, q)),
					"a later coface keeps the first neighbourhood",
					"and its subtree at q is the earlier coface of the subtree")
				germ := c.Have(
					"so its subtree germ at q is the germ of the earlier coface of the subtree class",
					"«rootGerm»(n+1,godement_coface(U,j+1,τ),q)=«germ»(«W»,«x»,«classCoface»(n,j,«W»,«lowerSection»))",
					Simp(Fwd(subtree[0]), Fwd(subtree[1]), Fwd(smaller)),
					Basic())
				reading := c.Have(
					"the coface j + 1 of τ reads, at q, its subtree germ",
					"«evaluate»(«godementClass»(n+1+1,U,godement_coface(U,j+1,τ)))=«rootGerm»( "+
						"    n+1,godement_coface(U,j+1,τ),q)",
					By(valid, reads.At(later)))
				c.Show(
					"the reading of the coface j + 1",
					CalcEq(
						Leg(
							c.TermAs[subtreeGerm]("«evaluate»(«godementClass»(n+1+1,U,godement_coface(U,j+1,τ)))"),
							"the coface j + 1 of the class is the class of the coface j + 1 of τ",
							By(lift, larger)),
						Leg(
							c.TermAs[subtreeGerm]("«rootGerm»(n+1,godement_coface(U,j+1,τ),q)"),
							"read at q",
							By(reading)),
						FinalLeg(
							"the subtree germ of the coface j + 1",
							By(germ)),
					))
			}))
		outerFaces := b.Have(
			"the cofaces of the cocycle are classes of degree n + 2",
			"∀j:num. j∈0..n+1+1 ⇒ «classCoface»(n+1,j,U,«cycleClass»)∈«godementTerm»(n+1+1,U).carrier",
			Simp(Fwd(num_segment.MembershipFromZero)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				bound := c.Assume()
				natural := c.Have(
					"the coface j is a map of presheaves of modules",
					"site_sheaf_map( "+
						"    R,C,«godementTerm»(n+1),«godementRestriction»(n+1),«godementTerm»(n+1+1),«godementRestriction»(n+1+1),«classCoface»( "+
						"        n+1,j))",
					By(coverage, points, presheaf, bound, GodementCofaces.At(R, C, J, X, P, a, F, res, next, j)))
				linear := c.Have(
					"its component over U is linear",
					"module_homomorphism(R,«godementTerm»(n+1,U),«godementTerm»(n+1+1,U),«classCoface»(n+1,j,U))",
					By(object, c.Unfolded(natural, site.SiteSheafMapDef)))
				c.Show(
					"so it carries the cocycle into degree n + 2",
					By(gIn, module_homomorphism.HomIn.Read(linear).AsFact().At(gamma)))
			}))
		innerFaces := b.Have(
			"the cofaces of the subtree class are classes of degree n + 1",
			"∀j:num. j∈0..n+1 ⇒ «classCoface»(n,j,«W»,«lowerSection»)∈«godementTerm»(n+1,«W»).carrier",
			Simp(Fwd(num_segment.MembershipFromZero)),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				bound := c.Assume()
				natural := c.Have(
					"the coface j is a map of presheaves of modules",
					"site_sheaf_map( "+
						"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«classCoface»( "+
						"        n,j))",
					By(coverage, points, presheaf, bound, GodementCofaces.At(R, C, J, X, P, a, F, res, n, j)))
				linear := c.Have(
					"its component over W is linear",
					"module_homomorphism(R,«godementTerm»(n,«W»),«godementTerm»(n+1,«W»),«classCoface»(n,j,«W»))",
					By(local, c.Unfolded(natural, site.SiteSheafMapDef)))
				c.Show(
					"so it carries the subtree class into degree n + 1",
					By(lIn, module_homomorphism.HomIn.Read(linear).AsFact().At(lower)))
			}))
		stalkOn := b.Have(
			"the stalk is a module",
			"module_on(R,«stalk»)",
			By(module_homomorphism.HomTarget.Read(evaluation)))
		signs := comm_ring.AlternatingSignIn.Read(module.RingOn.Read(stalkOn))
		headSum := b.Have(
			"read at q, the differential of the cocycle is the alternating sum of the readings of its cofaces",
			"«evaluate»(«godementDifferential»(n+1,U,«cycleClass»))=module_sum( "+
				"    «stalk».add,«stalk».zero,0..n+1+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j)))",
			CalcEq(
				Leg(
					b.TermAs[subtreeGerm](
						"«evaluate»(module_sum( "+
							"        «godementTerm»(n+1+1,U).add,«godementTerm»(n+1+1,U).zero,0..n+1+1,λj:num. «godementTerm»(n+1+1,U).smul(alternating_sign(R.one,R.neg,j),«classCoface»(n+1,j,U,«cycleClass»))))"),
					"the differential is the alternating sum of the cofaces",
					By(
						coverage,
						points,
						presheaf,
						object,
						gIn,
						GodementDifferentialValues.At(R, C, J, X, P, a, F, res, next, U))),
				FinalLeg(
					"reading at q is linear",
					By(
						evaluation,
						outerFaces,
						signs,
						num_segment.Finite.At(zero, top),
						module_homomorphism.HomCombination.At(R, S, stalk, eval, b.TermAs[Set[Nat]]("0..n+1+1"),
							b.TermAs[Fun[Nat, B]]("alternating_sign(R.one,R.neg)"),
							b.TermAs[Fun[Nat, treeClass]]("λj:num. «classCoface»(n+1,j,U,«cycleClass»)")))),
			))
		tailSum := b.Have(
			"the germ of the differential of the subtree class "+
				"is the alternating sum of the germs of its cofaces",
			"«germ»(«W»,«x»,«godementDifferential»(n,«W»,«lowerSection»))=«tailSum»",
			CalcEq(
				Leg(
					b.TermAs[subtreeGerm](
						"«germ»(«W»,«x»,module_sum( "+
							"        «godementTerm»(n+1,«W»).add,«godementTerm»(n+1,«W»).zero,0..n+1,λj:num. «godementTerm»(n+1,«W»).smul(alternating_sign(R.one,R.neg,j),«classCoface»(n,j,«W»,«lowerSection»))))"),
					"the differential is the alternating sum of the cofaces",
					By(
						coverage,
						points,
						presheaf,
						local,
						lIn,
						GodementDifferentialValues.At(R, C, J, X, P, a, F, res, n, W))),
				FinalLeg(
					"taking germs is linear",
					By(
						localGerm,
						innerFaces,
						signs,
						num_segment.Finite.At(zero, next),
						module_homomorphism.HomCombination.At(
							R,
							T,
							stalk,
							b.TermAs[Fun[treeClass, subtreeGerm]]("«germ»(«W»,«x»)"),
							b.TermAs[Set[Nat]]("0..n+1"),
							b.TermAs[Fun[Nat, B]]("alternating_sign(R.one,R.neg)"),
							b.TermAs[Fun[Nat, treeClass]]("λj:num. «classCoface»(n,j,«W»,«lowerSection»)")))),
			))
		readings := b.Have(
			"the readings of the cofaces of the cocycle lie in the stalk",
			"∀j:num. j≤n+1+1 ⇒ «headTerms»(j)∈«stalk».carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inRange := c.Have(
					"j is a coface index",
					"j∈0..n+1+1",
					By(c.Assume(), num_segment.MembershipFromZero.At(j, top)))
				c.Show(
					"reading at q carries classes into the stalk",
					By(
						inRange,
						outerFaces,
						module_homomorphism.HomIn.Read(evaluation).AsFact().At(
							c.TermAs[treeClass]("«classCoface»(n+1,j,U,«cycleClass»)"))))
			}))
		first := b.Have(
			"the alternating sum is the first reading minus the alternating sum of the later ones",
			"module_sum(«stalk».add,«stalk».zero,0..n+1+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j)))=«stalk».add( "+
				"    «headTerms»(0),«stalk».neg(module_sum( "+
				"            «stalk».add,«stalk».zero,0..n+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j+1)))))",
			By(
				readings,
				module.ModuleSumAlternatingFirst.Read(stalkOn).At(
					next, b.TermAs[Fun[Nat, subtreeGerm]]("«headTerms»"))))
		termwise := b.Have(
			"term by term, the signed later readings are the signed germs",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ 0 .. n + 1",
				},
				Conclusion: "«stalk».smul(alternating_sign(R.one, R.neg, j), «headTerms»(j + 1)) = " +
					"«stalk».smul(alternating_sign(R.one, R.neg, j), «tailTerms»(j))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				reading := c.Have(
					"the reading j + 1 is the germ j",
					"«headTerms»(j+1)=«tailTerms»(j)",
					By(c.Assume(), shift.At(j)))
				c.Show(
					"so are their multiples by the sign",
					Simp(Fwd(reading)),
					Basic())
			}))
		later := b.Have(
			"and the later readings are the germs",
			"module_sum(«stalk».add,«stalk».zero,0..n+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j+1)))=«tailSum»",
			By(
				termwise,
				finite_sum.ModuleSumCongruence.At(
					b.TermAs[Op[subtreeGerm]]("«stalk».add"),
					b.TermAs[subtreeGerm]("«stalk».zero"),
					b.TermAs[Set[Nat]]("0..n+1"),
					b.TermAs[Fun[Nat, subtreeGerm]](
						"λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j+1))"),
					b.TermAs[Fun[Nat, subtreeGerm]](
						"λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«tailTerms»(j))"))))
		vanishes := b.Have(
			"the cocycle equation read at q: the first reading minus the alternating sum of the germs is zero",
			"«stalk».add(«headTerms»(0),«stalk».neg(«tailSum»))=«stalk».zero",
			CalcEq(
				Leg(
					b.TermAs[subtreeGerm]("module_sum( "+
						"    «stalk».add,«stalk».zero,0..n+1+1,λj:num. «stalk».smul(alternating_sign(R.one,R.neg,j),«headTerms»(j)))"),
					"split off the first reading",
					first.Rw(),
					later.Rw(),
					Basic()),
				Leg(
					b.TermAs[subtreeGerm]("«evaluate»(«godementDifferential»(n+1,U,«cycleClass»))"),
					"the alternating sum of the readings",
					By(headSum)),
				Leg(
					b.TermAs[subtreeGerm]("«evaluate»(«godementTerm»(n+1+1,U).zero)"),
					"the cocycle equation",
					cocycle.CongrArg(eval),
					Basic()),
				FinalLeg(
					"reading at q keeps zero",
					By(module_homomorphism.HomZero.Read(evaluation))),
			))
		additive := module.AddGroupOn.Read(stalkOn)
		lowerDifferential := b.Have(
			"the differential over W is linear",
			"module_homomorphism(R,«godementTerm»(n,«W»),«godementTerm»(n+1,«W»),«godementDifferential»( "+
				"        n,«W»))",
			By(
				coverage,
				points,
				presheaf,
				local,
				GodementDifferentialValues.At(R, C, J, X, P, a, F, res, n, W)))
		boundary := b.TermAs[treeClass]("«godementDifferential»(n,«W»,«lowerSection»)")
		germs := b.TermAs[subtreeGerm]("«tailSum»")
		germsIn := b.Have(
			"the alternating sum of the germs lies in the stalk",
			"«tailSum»∈«stalk».carrier",
			By(
				tailSum,
				lIn,
				module_homomorphism.HomIn.Read(lowerDifferential).AsFact().At(lower),
				module_homomorphism.HomIn.Read(localGerm).AsFact().At(boundary)))
		firstIndex := b.Have(
			"0 is a coface index",
			"0≤n+1+1",
			ByArith())
		headIn := b.Have(
			"the first reading lies in the stalk",
			"«headTerms»(0)∈«stalk».carrier",
			By(firstIndex, readings.At(zero)))
		negIn := b.Have(
			"so does the negative of the alternating sum of the germs",
			"«stalk».neg(«tailSum»)∈«stalk».carrier",
			By(germsIn, module_record.ModuleAdditiveGroupDef, group.InvIn.Read(additive).AsFact().At(germs)))
		equal := b.Have(
			"the first reading is the alternating sum of the germs",
			"«headTerms»(0)=«tailSum»",
			By(
				vanishes,
				headIn,
				negIn,
				germsIn,
				module_record.ModuleAdditiveGroupDef,
				group.InvUniqueOn.Read(additive).AsFact().At(
					b.TermAs[subtreeGerm]("«headTerms»(0)"), b.TermAs[subtreeGerm]("«stalk».neg(«tailSum»)")),
				group.InvInvOn.Read(additive).AsFact().At(germs)))
		b.Show(
			"the germ of the cocycle is the germ of the differential of the subtree class",
			By(head, equal, tailSum))
	}),
})}

// godementGermLocalBoundary — when the germ of a class γ of degree n + 1 at a lift x equals the
// germ of a boundary, γ becomes a boundary after restriction along some arrow through which x lifts.
var godementGermLocalBoundary = godementGermLocalBoundaryThm{family.Add(registry.ProofEntry{
	Name: "godementGermLocalBoundary",
	Key:  "prop_4543313b943ae234",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀i:I. " +
			"∀U V:A. " +
			"∀x y:Z. " +
			"∀γ δ:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R,C,F,res)",
			"i∈X",
			"U∈C.objects",
			"V∈C.objects",
			"x∈P(i,U)",
			"y∈P(i,V)",
			"γ∈«godementTerm»(n+1,U).carrier",
			"δ∈«godementTerm»(n,V).carrier",
			"«germ»(U,x,γ)=«germ»(V,y,«godementDifferential»(n,V,δ))",
		},
		Conclusion: "∃f:M. ∃z:Z. ∃w:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"    f∈C.morphisms ∧ " +
			"    C.target(f)=U ∧ " +
			"    z∈P(i,C.source(f)) ∧ " +
			"    a(i,f,z)=x ∧ " +
			"    w∈«godementTerm»(n,C.source(f)).carrier ∧ " +
			"    «godementDifferential»(n,C.source(f),w)=«godementRestriction»(n+1,f,γ)",
		Abbrev: Abbrev{
			{Name: "germ", Text: "site_germ( " +
				"    C,P(i),a(i),λW:A. «godementTerm»(n+1,W).carrier,«godementRestriction»(n+1))"},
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
		n *Expr[Nat],
		i *Expr[I],
		U, V *Expr[A],
		x, y *Expr[Z],
		γ, δ *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf",
			"the point index",
			"the initial object",
			"the other neighbourhood",
			"the initial lift",
			"the other lift",
			"the cocycle vector",
			"the proposed preimage",
			"the common germ")
		point := b.Have(
			"the indexed point is a site point",
			"site_point(C,J,P(i),a(i))",
			By(h[1], h[3]))
		next := b.TermAs[Nat]("n+1")
		lower, upper :=
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n)"),
			b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«godementTerm»(n+1)")
		s, t :=
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n)"),
			b.TermAs[Fun2[M, treeClass, treeClass]]("«godementRestriction»(n+1)")
		levels := At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res)
		sheaves := b.Have(
			"the two degrees are presheaves of modules",
			"module_site_presheaf(R,C,«godementTerm»(n),«godementRestriction»(n)) ∧ "+
				"module_site_presheaf(R,C,«godementTerm»(n+1),«godementRestriction»(n+1))",
			By(
				h[0],
				h[1],
				h[2],
				levels.At(n),
				levels.At(next),
				site.ModuleSiteSheafDef.At(R, C, J, lower, s),
				site.ModuleSiteSheafDef.At(R, C, J, upper, t)))
		linear := b.Have(
			"the differential is linear over the neighbourhood of the proposed preimage",
			"module_homomorphism(R,«godementTerm»(n,V),«godementTerm»(n+1,V),«godementDifferential»(n,V))",
			By(h[0], h[1], h[2], h[5], At(GodementDifferentialValues, R, C, J, X, P, a, F, res, n, V)))
		deltaImage := b.Have(
			"the proposed boundary is a vector",
			"«godementDifferential»(n,V,δ)∈«godementTerm»(n+1,V).carrier",
			By(h[9], module_homomorphism.HomIn.Read(linear).AsFact().At(δ)))
		p, action := b.TermAs[Fun[A, Set[Z]]]("P(i)"), b.TermAs[Fun2[M, Z, Z]]("a(i)")
		common := b.Have(
			"equality of germs is equality on a pointed span",
			Statement{
				Binders: "∀W W':A. ∀r r':Z. ∀u u':set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"W ∈ C.objects",
					"W' ∈ C.objects",
					"r ∈ P(i, W)",
					"r' ∈ P(i, W')",
					"u ∈ «godementTerm»(n + 1, W).carrier",
					"u' ∈ «godementTerm»(n + 1, W').carrier",
				},
				Conclusion: "«germ»(W, r, u) = «germ»(W', r', u') ⇔ " +
					"∃f g:M. ∃z:Z. " +
					"    site_point_span(C, P(i), a(i), W, r, W', r', f, g, z) ∧ " +
					"    «godementRestriction»(n + 1, f, u) = «godementRestriction»(n + 1, g, u')",
			},
			By(
				site_points.SitePointFiltering.Read(point),
				sheaves,
				site_points.StalkModule.At[B, A, M, Z, treeClass, treeClass](R, C, p, action, upper, t)))
		boundary := b.TermAs[treeClass]("«godementDifferential»(n,V,δ)")
		f, g, z, span := b.Obtain3As[M, M, Z](
			"choose a pointed span on which the two germs agree",
			"∃f g:M. ∃z:Z. "+
				"    site_point_span(C,P(i),a(i),U,x,V,y,f,g,z) ∧ "+
				"    «godementRestriction»(n+1,f,γ)=«godementRestriction»(n+1,g,«godementDifferential»(n,V,δ))",
			By(h[4], h[5], h[6], h[7], h[8], h[10], deltaImage, common.At(U, V, x, y, γ, boundary)))
		spanData := b.Have(
			"the span refines the original lift and the other neighbourhood",
			"f∈C.morphisms ∧ "+
				"g∈C.morphisms ∧ "+
				"C.source(f)=C.source(g) ∧ "+
				"C.target(f)=U ∧ "+
				"C.target(g)=V ∧ "+
				"z∈P(i,C.source(f)) ∧ "+
				"a(i,f,z)=x",
			By(span, site_points.SitePointSpanDef.At(C, p, action, U, x, V, y, f, g, z)))
		gLinear := b.Have(
			"restricting the proposed preimage is linear in the lower degree",
			"module_homomorphism( "+
				"    R,«godementTerm»(n,C.target(g)),«godementTerm»(n,C.source(g)),«godementRestriction»(n,g))",
			By(spanData, sheaves, site.ModuleSitePresheafDef.At(R, C, lower, s)))
		inDomain := b.Have(
			"the proposed preimage belongs to the target module of this restriction",
			"δ∈«godementTerm»(n,C.target(g)).carrier",
			By(Normalized, h[9], spanData))
		preimage := b.Have(
			"the restriction of the proposed preimage to the common source is a vector",
			"«godementRestriction»(n,g,δ)∈«godementTerm»(n,C.source(f)).carrier",
			By(inDomain, spanData, module_homomorphism.HomIn.Read(gLinear).AsFact().At(δ)))
		dMap := b.Have(
			"the differential commutes with all restrictions",
			"site_sheaf_map( "+
				"    R,C,«godementTerm»(n),«godementRestriction»(n),«godementTerm»(n+1),«godementRestriction»(n+1),«godementDifferential»( "+
				"        n))",
			By(h[0], h[1], h[2], At(godementDifferentialIsSheafMap, R, C, J, X, P, a, F, res, n)))
		dNaturality := b.Conjuncts(
			b.Unfolded(dMap, site.SiteSheafMapDef),
			"the component differentials are linear",
			"the component differentials commute with restriction")[1]
		recovered := b.Have(
			"the restricted proposed preimage has the required boundary",
			"«godementDifferential»(n,C.source(f),«godementRestriction»(n,g,δ))=«godementRestriction»(n+1,f,γ)",
			By(spanData, span, inDomain, dNaturality.At(g, δ)))
		b.Take(f)
		b.Take(z)
		b.Take(b.TermAs[treeClass]("«godementRestriction»(n,g,δ)"))
		b.Show(
			"the pointed common refinement gives the local boundary",
			By(spanData, preimage, recovered))
	}),
})}

// godementLocalClassBoundaries — a cycle of degree n + 1 over U becomes a boundary after
// restriction along some arrow f with target U through which a given lift u over U factors.
var godementLocalClassBoundaries = godementLocalClassBoundariesThm{family.Add(registry.ProofEntry{
	Name: "godementLocalClassBoundaries",
	Key:  "prop_78676809cdb4228",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀i:I. " +
			"∀u:Z.",
		Hypotheses: []string{
			"coverage(C, J)",
			"∀k:I. k ∈ X ⇒ site_point(C, J, P(k), a(k))",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"γ ∈ «godementTerm»(n + 1, U).carrier",
			"«godementDifferential»(n + 1, U, γ) = «godementTerm»(n + 1 + 1, U).zero",
			"i ∈ X",
			"u ∈ P(i, U)",
		},
		Conclusion: "∃f:M. ∃z:Z. " +
			"    f ∈ C.morphisms ∧ C.target(f) = U ∧ z ∈ P(i, C.source(f)) ∧ a(i, f, z) = u ∧ «good»(f)",
		Abbrev: Abbrev{
			{Name: "good", Text: "λf:M. " +
				"    f∈C.morphisms ∧ " +
				"    C.target(f)=U ∧ " +
				"    (∃w:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"        w∈«godementTerm»(n,C.source(f)).carrier ∧ " +
				"        «godementDifferential»(n,C.source(f),w)=«godementRestriction»(n+1,f,γ))"},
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
		n *Expr[Nat],
		U *Expr[A],
		γ *Expr[treeClass],
		i *Expr[I],
		u *Expr[Z],
		coverage, points, presheaf, object, class, cocycleEquation, index, lift Fact,
	) {
		next := b.TermAs[Nat]("n+1")
		representatives := At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, next, U, γ)
		tau, rep := b.ObtainAs[germTree](
			"choose a valid representative of the positive degree class",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    τ∈«godementTrees»(n+1,U) ∧ «godementClass»(n+1,U,τ)=γ",
			By(class, representatives))
		q := b.TermAs[pointLift]("(i,u)")
		active := b.Have(
			"the pair of the point index and lift is an active coordinate",
			"(i,u)∈godement_lifts(X,P, U)",
			BySets(index, lift, godement_trees.GodementLiftsDef.At(X, P, U), pairs.Fst, pairs.Snd))
		W := b.TermAs[A]("fst(τ(«singlePath»((i,u))))")
		x := b.TermAs[Z]("fst(snd(τ(«singlePath»((i,u)))))")
		delta := b.TermAs[treeClass]("«godementClass»(n,fst(τ(«singlePath»((i,u)))),«subtree»(τ,(i,u)))")
		tree := b.Have(
			"the chosen representative is a valid successor tree",
			"τ∈«godementTrees»(n+1,U)",
			By(rep))
		subtrees := b.Have(
			"every first lift has a pointed neighbourhood and a valid subtree",
			Statement{
				Binders: "∀r:prod(I, Z).",
				Hypotheses: []string{
					"r ∈ godement_lifts(X,P, U)",
				},
				Conclusion: "fst(τ(«singlePath»(r))) ∈ C.objects ∧ " +
					"fst(snd(τ(«singlePath»(r)))) ∈ P(fst(r), fst(τ(«singlePath»(r)))) ∧ " +
					"«subtree»(τ, r) ∈ «godementTrees»(n, fst(τ(«singlePath»(r))))",
			},
			By(tree, At(godement_trees.GodementSuccessorTrees, C, X, P, F, n, U, tau)))
		local := b.Simplified(GroupPremises(active, subtrees.At(q)), Fwd(pairs.Fst))
		valid := b.Have(
			"the lower class belongs to the module over that neighbourhood",
			"«godementClass»(n,fst(τ(«singlePath»((i,u)))),«subtree»(τ,(i,u)))∈«godementTerm»(n,fst( "+
				"        τ(«singlePath»((i,u))))).carrier",
			By(local, At(godement_trees.GodementClassCarrier, R, C, X, P, a, F, res, n, W, delta)))
		cocycle := b.Have(
			"the represented class is killed by the differential",
			"«godementDifferential»(n+1,U,«godementClass»(n+1,U,τ))=«godementTerm»(n+1+1,U).zero",
			By(cocycleEquation, rep))
		germEq := b.Have(
			"the cocycle germ is the germ of the lower differential at this point",
			"site_germ(C,P(i),a(i),λV:A. «godementTerm»(n+1,V).carrier,«godementRestriction»(n+1),U,u,γ)=site_germ( "+
				"    C,P(i),a(i),λV:A. «godementTerm»(n+1,V).carrier,«godementRestriction»(n+1),fst(τ(«singlePath»((i,u)))),fst(snd(τ(«singlePath»((i,u))))),«godementDifferential»(n,fst(τ(«singlePath»((i,u)))),«godementClass»(n,fst(τ(«singlePath»((i,u)))),«subtree»(τ,(i,u)))))",
			By(
				rep,
				b.Simplified(
					GroupPremises(
						coverage,
						points,
						presheaf,
						object,
						tree,
						active,
						cocycle,
						At(godementCocycleGerm, R, C, J, X, P, a, F, res, n, U, tau, q)),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd))))
		f, z, w, witness := b.Obtain3As[M, Z, treeClass](
			"refine the two pointed neighbourhoods to obtain a local preimage",
			"∃f:M. ∃z:Z. ∃w:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    f∈C.morphisms ∧ "+
				"    C.target(f)=U ∧ "+
				"    z∈P(i,C.source(f)) ∧ "+
				"    a(i,f,z)=u ∧ "+
				"    w∈«godementTerm»(n,C.source(f)).carrier ∧ "+
				"    «godementDifferential»(n,C.source(f),w)=«godementRestriction»(n+1,f,γ)",
			By(
				coverage,
				points,
				presheaf,
				object,
				class,
				index,
				lift,
				local,
				valid,
				germEq,
				At(godementGermLocalBoundary, R, C, J, X, P, a, F, res, n, i, U, W, u, x, γ, delta)))
		parts := b.Conjuncts(
			witness,
			"the refinement arrow",
			"the original target",
			"the refined lift",
			"its image",
			"the preimage vector",
			"its boundary")
		preimage := b.Have(
			"a preimage exists over the refinement arrow",
			"∃v:set(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). "+
				"    v∈«godementTerm»(n,C.source(f)).carrier ∧ "+
				"    «godementDifferential»(n,C.source(f),v)=«godementRestriction»(n+1,f,γ)",
			Derive(func(c *Argument) {
				c.Take(w)
				c.Show(
					"use the constructed local preimage",
					By(parts[4], parts[5]))
			}))
		b.Take(f)
		b.Take(z)
		b.Show(
			"the refinement arrow is good and carries the specified lift",
			By(parts[0], parts[1], parts[2], parts[3], preimage))
	}),
})}
