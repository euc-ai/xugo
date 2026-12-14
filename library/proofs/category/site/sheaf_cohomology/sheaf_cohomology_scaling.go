// The cohomology modules and the scalar maps on them: the cohomology over an
// object is a module in every degree, and the map that multiplies every
// section of a presheaf of modules by a scalar r induces multiplication by r
// on every cohomology module.

package sheaf_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/registry"
)

// SheafCohomologyModuleOn — over a site with a family of its points, the
// cohomology of a presheaf of modules over an object is a module over the
// ring in every degree: the sections of the Godement resolution over the
// object form a cochain complex, and the cohomology of a cochain complex is a
// module.
var SheafCohomologyModuleOn = sheafCohomologyModuleOnThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyModuleOn",
	Key:  "prop_695a5aa6d2f39cb3",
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
			"∀n:num.",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
		},
		Conclusion: "module_on(R, sheaf_cohomology(R, C, X, P, a, F, res, U, n))",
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
		n *Expr[Nat],
		coverage, points, presheaf, object Fact,
	) {
		complex := b.Have(
			"the Godement sections over U form a cochain complex",
			"cochain_complex(R, godement_complex(R, C, X, P, a, F, res, U))",
			By(
				coverage,
				points,
				presheaf,
				object,
				godement_complex.GodementComplexes.At(R, C, J, X, P, a, F, res, U)))
		b.Show(
			"its cohomology in degree n is a module",
			Simp(Fwd(SheafCohomologyDef)),
			By(cochain_complex.CohomologyModuleOn.Read(complex).At(n)))
	}),
})}

// SheafCohomologyScaling — on a presheaf of modules over a commutative ring,
// the map that multiplies every section by a scalar r induces multiplication
// by r on every Godement cohomology module. The map multiplies
// the leaf sections of each tree by r, and along the identity refinement the
// tree so obtained is r times the tree plus zero times it, so its class is r
// times the class; in the support degree of a cocycle the map is therefore
// multiplication by r, and r times a cocycle represents r times its class.
var SheafCohomologyScaling = sheafCohomologyScalingThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyScaling",
	Key:  "prop_73efe064b007a069",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀φ:(A → D → D). " +
			"∀r:B. " +
			"∀U:A. " +
			"∀n:num. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"r ∈ R.carrier",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = F(V).smul(r, s)",
			"U ∈ C.objects",
			"κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, n).carrier",
		},
		Conclusion: "cohomology_map(«complex», " +
			"    λm:num. godement_complex_map(R, C, X, P, a, F, res, U, φ), " +
			"    n, " +
			"    κ) = " +
			"sheaf_cohomology(R, C, X, P, a, F, res, U, n).smul(r, κ)",
		Abbrev: Abbrev{
			{Name: "complex", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A tree with its leaf sections multiplied by r is, along the identity
		// refinement, r times the tree plus zero times it.
		scaledTree := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). " +
				"∀C:category_ops(A, M). " +
				"∀J:(A → set(set(M))). " +
				"∀X:set(I). " +
				"∀P:(I → A → set(Z)). " +
				"∀a:(I → M → Z → Z). " +
				"∀F:(A → module_ops(B, D)). " +
				"∀res:(M → D → D). " +
				"∀φ:(A → D → D). " +
				"∀r:B. " +
				"∀n:num. " +
				"∀U:A. " +
				"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
			Hypotheses: []string{
				"«sitePoints»",
				"module_site_presheaf(R, C, F, res)",
				"r ∈ R.carrier",
				"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = F(V).smul(r, s)",
				"τ ∈ «godementTrees»(n, U)",
			},
			Conclusion: "godement_combination(C, X, P, a, F, res, n, U, r, τ, R.zero, τ, «treeImage»(τ))",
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
			φ *Arrow2[A, D, D],
			r *Expr[B],
			n *Expr[Nat],
			U *Expr[A],
			τ *Expr[germTree],
			points, presheaf, scalar, scaling, tree Fact,
		) {
			sections := site.ModulePresheafSets.Read(presheaf)
			cat := site.PresheafCategory.Read(sections)
			lifts := b.Have(
				"the lift actions are copresheaves",
				"∀i:I. i ∈ X ⇒ site_copresheaf(C, P(i), a(i))",
				Derive(func(c *Argument) {
					c.FixAs[I]("i")
					Pi := c.TermAs[Fun[A, Set[Z]]]("P(i)")
					ai := c.TermAs[Fun2[M, Z, Z]]("a(i)")
					c.Show(
						"each index of the family is a point",
						By(
							c.Assume(),
							points,
							site_points.SitePointDef.At(C, J, Pi, ai),
							site_points.FilteringCopresheaf.At(C, Pi, ai)))
				}))
			o := b.TermAs[Fun[liftPath, A]]("λc:prod(num, num → prod(I, Z)). fst(τ(c))")
			z := b.TermAs[Fun[liftPath, Z]]("λc:prod(num, num → prod(I, Z)). fst(snd(τ(c)))")
			g := b.TermAs[Fun[liftPath, M]]("λc:prod(num, num → prod(I, Z)). C.identity(fst(τ(c)))")
			b.Show(
				"the identity refinement carries the tree, its scaling and the tree again",
				Unfold(godement_trees.GodementCombinationDef),
				Derive(func(c *Argument) {
					c.Take(o)
					c.Take(z)
					c.Take(g)
					c.Take(g)
					c.Take(g)
					path := c.FixAs[liftPath]("c")
					ell := c.FixAs[Nat]("L")
					given := c.Assume()
					neighbourhood := c.Have(
						"the tree chooses an object and a lift, and a section on a full path",
						"fst(τ(c)) ∈ C.objects ∧ "+
							"fst(snd(τ(c))) ∈ P(fst(snd(c, L - 1)), fst(τ(c))) ∧ "+
							"(L = n + 1 ⇒ snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier)",
						By(given, tree, godement_trees.GodementTreeMembership.At(C, X, P, F, n, U, τ)))
					local := c.Conjuncts(
						neighbourhood,
						"the neighbourhood is an object",
						"the point lifts there",
						"the full path has a section")
					valid := c.Have(
						"all nonempty strict prefixes choose objects",
						"∀m:num. m < L ∧ m ≠ 0 ⇒ fst(τ(godement_chain_prefix(c, m))) ∈ C.objects",
						Derive(func(d *Argument) {
							m := d.FixAs[Nat]("m")
							within := d.Assume()
							bounds := d.Have(
								"the prefix is nonempty and no longer than the tree",
								"0 < m ∧ m ≤ L ∧ m ≤ n + 1",
								ByArith(within, given))
							prefix := d.Have(
								"the prefix is a path of the tree",
								"godement_chain_prefix(c, m) ∈ "+
									"godement_paths(X, P, U, λc:prod(num, num → prod(I, Z)). fst(τ(c)), m)",
								By(given, bounds, godement_trees.GodementPrefixIsPath.At(X, P, U, o, ell, path, m)))
							d.Show(
								"tree validity applies at the prefix",
								By(bounds, prefix, tree, godement_trees.GodementTreeMembership.At(C, X, P, F, n, U, τ)))
						}))
					unchanged := c.Have(
						"the identity arrows keep the path",
						"godement_chain_push(a, λc:prod(num, num → prod(I, Z)). C.identity(fst(τ(c))), c) = c",
						By(given, lifts, valid, godement_trees.GodementIdentityPush.At(C, X, P, a, U, o, ell, path)))
					V := c.TermAs[A]("fst(τ(c))")
					s := c.TermAs[D]("snd(snd(τ(c)))")
					idx := c.TermAs[I]("fst(snd(c, L - 1))")
					last := c.Have(
						"the last index belongs to the family of points",
						"fst(snd(c, L - 1)) ∈ X",
						Derive(func(d *Argument) {
							before := d.Have(
								"the last entry is inside the path",
								"L - 1 < L",
								ByArith(given))
							d.Show(
								"apply the lift membership at the last entry",
								By(before, given, godement_trees.GodementPathMembership.At(X, P, U, o, ell, path)))
						}))
					identityOnLift := c.Have(
						"the identity arrow fixes the lift",
						"a(fst(snd(c, L - 1)), C.identity(fst(τ(c))), fst(snd(τ(c)))) = fst(snd(τ(c)))",
						By(
							last,
							local[0],
							local[1],
							lifts.At(idx),
							site_points.CopresheafIdentity.At(
								C,
								c.TermAs[Fun[A, Set[Z]]]("P(fst(snd(c, L - 1)))"),
								c.TermAs[Fun2[M, Z, Z]]("a(fst(snd(c, L - 1)))"),
								V,
								c.TermAs[Z]("fst(snd(τ(c)))"))))
					identityOnSection := c.Have(
						"at full length the scaled leaf is r times the leaf plus zero times it",
						Statement{
							Hypotheses: []string{
								"L = n + 1",
							},
							Conclusion: "res(C.identity(fst(τ(c))), φ(fst(τ(c)), snd(snd(τ(c))))) = " +
								"F(fst(τ(c))).add(F(fst(τ(c))).smul(r, res(C.identity(fst(τ(c))), snd(snd(τ(c))))), " +
								"    F(fst(τ(c))).smul(R.zero, res(C.identity(fst(τ(c))), snd(snd(τ(c))))))",
						},
						Derive(func(d *Argument) {
							full := d.Assume()
							section := d.Have(
								"the leaf section lies in the carrier",
								"snd(snd(τ(c))) ∈ F(fst(τ(c))).carrier",
								By(full, local[2]))
							mod := d.Have(
								"the sections at the leaf form a module",
								"module_on(R, F(fst(τ(c))))",
								By(local[0], site.ModulePresheafModule.Read(presheaf).AsFact().At(V)))
							scaled := d.TermAs[D]("F(fst(τ(c))).smul(r, snd(snd(τ(c))))")
							d.Show(
								"restriction along the identity fixes both sections, and zero times a section vanishes",
								By(
									scaling.At(V, s),
									local[0],
									section,
									site.PresheafIdentity.Read(sections).AsFact().At(V, s),
									site.PresheafIdentity.Read(sections).AsFact().At(V, scaled),
									scalar,
									module.SmulIn.Read(mod).AsFact().At(r, s),
									module.ZeroSmul.Read(mod).AsFact().At(s),
									group.RightIdentityOn.Read(module.AddGroupOn.Read(mod)).AsFact().At(scaled),
									module_record.ModuleAdditiveGroupFields))
						}))
					c.Do(unchanged.Rw())
					c.Show(
						"all three refinements have the tree's object and lift, the scaled leaf r times the leaf",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
						By(
							local[0],
							local[1],
							identityOnLift,
							identityOnSection,
							category.IdentityMorphism.Read(cat).AsFact().At(V)))
				}))
		})

		// In each degree the map multiplies a class by r.
		scaledClass := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(B). " +
				"∀C:category_ops(A, M). " +
				"∀J:(A → set(set(M))). " +
				"∀X:set(I). " +
				"∀P:(I → A → set(Z)). " +
				"∀a:(I → M → Z → Z). " +
				"∀F:(A → module_ops(B, D)). " +
				"∀res:(M → D → D). " +
				"∀φ:(A → D → D). " +
				"∀r:B. " +
				"∀n:num. " +
				"∀U:A. " +
				"∀σ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
			Hypotheses: []string{
				"coverage(C, J)",
				"«sitePoints»",
				"module_site_presheaf(R, C, F, res)",
				"site_sheaf_map(R, C, F, res, F, res, φ)",
				"r ∈ R.carrier",
				"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ φ(V, s) = F(V).smul(r, s)",
				"U ∈ C.objects",
				"σ ∈ «godementTerm»(n, U).carrier",
			},
			Conclusion: "godement_complex_map(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    F, " +
				"    res, " +
				"    U, " +
				"    φ, " +
				"    λm:num. COND(m = n, σ, «godementTerm»(m, U).zero), " +
				"    n) = " +
				"«godementTerm»(n, U).smul(r, σ)",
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
			φ *Arrow2[A, D, D],
			r *Expr[B],
			n *Expr[Nat],
			U *Expr[A],
			σ *Expr[treeClass],
			coverage, points, presheaf, sheafMap, scalar, scaling, obj, class Fact,
		) {
			classes := b.Conjuncts(
				GroupPremises(
					coverage,
					points,
					presheaf,
					obj,
					At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U)),
				"every tree lies in its class",
				"every class has a member",
				"a member of a class is a tree whose class it is")
			t, member := b.UnpackAs[germTree](GroupPremises(class, classes[1].At(σ)), "t")
			rep := b.Conjuncts(
				GroupPremises(class, member, classes[2].At(σ, t)),
				"t is a tree",
				"σ is the class of t")
			image := b.Have(
				"the map sends σ to the class of the scaled tree",
				"godement_complex_map(R, "+
					"    C, "+
					"    X, "+
					"    P, "+
					"    a, "+
					"    F, "+
					"    res, "+
					"    U, "+
					"    φ, "+
					"    λm:num. COND(m = n, σ, «godementTerm»(m, U).zero), "+
					"    n) = "+
					"«godementClass»(n, U, «treeImage»(t))",
				By(
					coverage,
					points,
					presheaf,
					sheafMap,
					obj,
					class,
					member,
					At(godement_coefficients.GodementCoefficientTermAt, R, C, X, P, a, F, res, F, res, φ, J, n, U)))
			levels := b.Conjuncts(
				GroupPremises(
					coverage, points, presheaf, At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, n)),
				"the term of degree n is a sheaf",
				"restriction pulls trees back",
				"a combination of trees is the combination of their classes")
			combination := b.Have(
				"the scaled tree is r times t plus zero times t",
				"«godementClass»(n, U, «treeImage»(t)) = "+
					"«godementTerm»(n, U).add(«godementTerm»(n, U).smul(r, «godementClass»(n, U, t)), "+
					"    «godementTerm»(n, U).smul(R.zero, «godementClass»(n, U, t)))",
				By(
					levels[2].At(U, r, b.TermAs[B]("R.zero"), t, t, b.TermAs[germTree]("«treeImage»(t)")),
					obj,
					scalar,
					rep[0],
					At(godement_coefficients.GodementCoefficientTree, R, C, X, P, F, res, F, res, φ, n, U, t),
					sheafMap,
					At(scaledTree, R, C, J, X, P, a, F, res, φ, r, n, U, t),
					points,
					presheaf,
					scaling,
					comm_ring.ZeroIn.Read(site.ModulePresheafRing.Read(presheaf))))
			mod := b.Have(
				"the term over U is a module",
				"module_on(R, «godementTerm»(n, U))",
				By(obj, site.ModulePresheafModule.Read(site.ModuleSheafPresheaf.Read(levels[0])).AsFact().At(U)))
			zeroActs := b.Have(
				"zero times σ is zero",
				"«godementTerm»(n, U).smul(R.zero, σ) = «godementTerm»(n, U).zero",
				By(class, module.ZeroSmul.Read(mod).AsFact().At(σ)))
			scaledIn := b.Have(
				"r times σ lies in the term",
				"«godementTerm»(n, U).smul(r, σ) ∈ «godementTerm»(n, U).carrier",
				By(scalar, class, module.SmulIn.Read(mod).AsFact().At(r, σ)))
			plusZero := b.Have(
				"adding zero times σ changes nothing",
				"«godementTerm»(n, U).add(«godementTerm»(n, U).smul(r, σ), "+
					"    «godementTerm»(n, U).smul(R.zero, σ)) = "+
					"«godementTerm»(n, U).smul(r, σ)",
				By(
					zeroActs,
					scaledIn,
					module_record.ModuleAdditiveGroupDef,
					group.RightIdentityOn.Read(module.AddGroupOn.Read(mod)).AsFact().At(
						b.TermAs[treeClass]("«godementTerm»(n, U).smul(r, σ)"))))
			b.Show(
				"hence the map multiplies σ by r",
				By(image, combination, rep[1], plusZero))
		})

		return ctx.Theorem(headline, func(
			b *Argument,
			R *Expr[RingOps[B]],
			C *Expr[CategoryOps[A, M]],
			J *Arrow2[A, Set[M], Bool],
			X *Expr[Set[I]],
			P *Expr[Fun3[I, A, Z, Bool]],
			a *Expr[Fun3[I, M, Z, Z]],
			F *Arrow[A, ModuleOps[B, D]],
			res *Arrow2[M, D, D],
			φ *Arrow2[A, D, D],
			r *Expr[B],
			U *Expr[A],
			n *Expr[Nat],
			κ *Expr[Set[cochainTreeFamily]],
			coverage, points, presheaf, scalar, scaling, obj, class Fact,
		) {
			scalingMap := b.Have(
				"multiplication by r is a map of sheaves",
				"site_sheaf_map(R, C, F, res, F, res, λV:A. λs:D. F(V).smul(r, s))",
				By(presheaf, scalar, site.ScalingSheafMap.At(R, C, F, res, r)))
			linear := b.Have(
				"φ is linear over every object, agreeing there with multiplication by r",
				"∀V:A. V ∈ C.objects ⇒ module_homomorphism(R, F(V), F(V), φ(V))",
				Derive(func(c *Argument) {
					V := c.FixAs[A]("V")
					inC := c.Assume()
					FV := c.TermAs[ModuleOps[B, D]]("F(V)")
					c.Show(
						"a map agreeing with a linear map on the carrier is linear",
						By(
							inC,
							scaling,
							site.SheafMapLinear.Read(scalingMap).AsFact().At(V),
							module_homomorphism.HomCongruence.At(
								R, FV, FV, c.TermAs[Fun[D, D]]("F(V).smul(r)"), c.TermAs[Fun[D, D]]("φ(V)"))))
				}))
			natural := b.Have(
				"φ commutes with restriction, as multiplication by r does",
				Statement{
					Binders: "∀f:M. ∀s:D.",
					Hypotheses: []string{
						"f ∈ C.morphisms",
						"s ∈ F(C.target(f)).carrier",
					},
					Conclusion: "φ(C.source(f), res(f, s)) = res(f, φ(C.target(f), s))",
				},
				Derive(func(c *Argument) {
					f := c.FixAs[M]("f")
					s := c.FixAs[D]("s")
					given := c.Assume()
					sections := site.ModulePresheafSets.Read(presheaf)
					c.Show(
						"both sides are r times the restricted section",
						By(
							given,
							scaling,
							site.SheafMapNatural.Read(scalingMap).AsFact().At(f, s),
							site.PresheafRestricts.Read(sections).AsFact().At(f, s),
							category.MorphismEnds.Read(site.PresheafCategory.Read(sections)).AsFact().At(f)))
				}))
			sheafMap := b.Have(
				"φ is a map of sheaves",
				"site_sheaf_map(R, C, F, res, F, res, φ)",
				By(linear, natural, site.SiteSheafMapDef.At(R, C, F, res, F, res, φ)))
			Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«complex»")
			complex := b.Have(
				"the Godement sections form a cochain complex",
				"cochain_complex(R, «complex»)",
				By(
					coverage,
					points,
					presheaf,
					obj,
					At(godement_complex.GodementComplexes, R, C, J, X, P, a, F, res, U)))
			maps := b.TermAs[Fun2[Nat, cochainTreeFamily, cochainTreeFamily]](
				"λm:num. godement_complex_map(R, C, X, P, a, F, res, U, φ)")
			cochainMap := b.Have(
				"φ induces a cochain map of the Godement complex",
				"cochain_map(R, «complex», «complex», λm:num. godement_complex_map(R, C, X, P, a, F, res, U, φ))",
				By(
					coverage,
					points,
					presheaf,
					sheafMap,
					obj,
					At(godement_coefficients.GodementCoefficientMap, R, C, J, X, P, a, F, res, F, res, φ, U)))
			inCohomology := b.Have(
				"κ is a class of cocycles of degree n",
				"κ ∈ cohomology(«complex», n)",
				By(
					class,
					SheafCohomologyDef.At(R, C, X, P, a, F, res, U, n),
					cochain_complex.CohomologyClassCarrier.At(Q, n)))
			u, representative := b.ObtainAs[cochainTreeFamily](
				"a cocycle u represents κ",
				"∃u:num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
					"    κ = left_coset(«complex».add, u, coboundaries(«complex», n)) ∧ u ∈ cocycles(«complex», n)",
				By(inCohomology, cochain_complex.InCohomology.Read(complex)),
				Named("u"))
			rep := b.Conjuncts(
				representative,
				"κ is the class of u",
				"u is a cocycle")
			scaled := b.Have(
				"the cochain map multiplies u by r",
				"godement_complex_map(R, C, X, P, a, F, res, U, φ, u) = «complex».smul(r, u)",
				Derive(func(c *Argument) {
					term := c.Have(
						"u is a cochain of degree n",
						"u ∈ «complex».terms(n)",
						BySets(rep[1], cochain_complex.CocyclesDef.At(Q, n)))
					support := c.Have(
						"u is its class of degree n put in degree n",
						"u(n) ∈ «godementTerm»(n, U).carrier ∧ (λk:num. COND(k = n, u(n), «godementTerm»(k, U).zero)) = u",
						By(term, At(godement_complex.GodementSupportedFamily, R, C, X, P, a, F, res, n, U, u)))
					degree := c.Have(
						"in degree n the cochain map is linear",
						"module_homomorphism(R, "+
							"    complex_module(«complex», n), "+
							"    complex_module(«complex», n), "+
							"    godement_complex_map(R, C, X, P, a, F, res, U, φ))",
						By(cochainMap, cochain_complex.CochainMapHom.At(R, Q, Q, maps, n)))
					mappedTerm := c.Have(
						"the image of u is a cochain of degree n",
						"godement_complex_map(R, C, X, P, a, F, res, U, φ, u) ∈ «complex».terms(n)",
						By(term, module_homomorphism.HomIn.Read(degree).AsFact().At(u), chain_complex.ComplexModuleDef))
					termModule := c.Have(
						"the cochains of degree n form a module",
						"module_on(R, complex_module(«complex», n))",
						By(cochain_complex.CochainModules.Read(complex).AsFact().At(n)))
					scaledTerm := c.Have(
						"r times u is a cochain of degree n",
						"«complex».smul(r, u) ∈ «complex».terms(n)",
						By(term, scalar, module.SmulIn.Read(termModule).AsFact().At(r, u), chain_complex.ComplexModuleDef))
					supports := c.Have(
						"each is its class of degree n put in degree n",
						"(λk:num. "+
							"    COND(k = n, "+
							"        godement_complex_map(R, C, X, P, a, F, res, U, φ, u, n), "+
							"        «godementTerm»(k, U).zero)) = "+
							"godement_complex_map(R, C, X, P, a, F, res, U, φ, u) ∧ "+
							"(λk:num. COND(k = n, «complex».smul(r, u, n), «godementTerm»(k, U).zero)) = «complex».smul(r, u)",
						By(
							mappedTerm,
							scaledTerm,
							At(godement_complex.GodementSupportedFamily, R, C, X, P, a, F, res, n, U,
								c.TermAs[cochainTreeFamily]("godement_complex_map(R, C, X, P, a, F, res, U, φ, u)")),
							At(
								godement_complex.GodementSupportedFamily,
								R,
								C,
								X,
								P,
								a,
								F,
								res,
								n,
								U,
								c.TermAs[cochainTreeFamily]("«complex».smul(r, u)"))))
					component := c.Have(
						"in degree n the map multiplies the class u(n) by r",
						"godement_complex_map(R, C, X, P, a, F, res, U, φ, u, n) = «godementTerm»(n, U).smul(r, u(n))",
						By(
							support,
							coverage,
							points,
							presheaf,
							sheafMap,
							scalar,
							scaling,
							obj,
							At(scaledClass, R, C, J, X, P, a, F, res, φ, r, n, U, c.TermAs[treeClass]("u(n)"))))
					scaledComponent := c.Have(
						"the complex multiplies by r degree by degree",
						"«complex».smul(r, u, n) = «godementTerm»(n, U).smul(r, u(n))",
						Simp(
							Fwd(godement_complex.GodementComplexDef),
							Fwd(cochain_complex.SupportedComplexDef),
							Fwd(chain_complex.ComplexSmulDef)),
						Refl())
					c.Show(
						"two cochains of degree n with one class in degree n are equal",
						By(supports, component, scaledComponent))
				}))
			mapped := b.Have(
				"the induced map sends the class of u to the class of r times u",
				"cohomology_map(«complex», λm:num. godement_complex_map(R, C, X, P, a, F, res, U, φ), n, κ) = "+
					"left_coset(«complex».add, «complex».smul(r, u), coboundaries(«complex», n))",
				By(
					rep[0],
					scaled,
					cochainMap,
					rep[1],
					cochain_complex.CohomologyMapCoset.Read(complex).AsFact().At(Q, maps, n, u)))
			operations := b.Conjuncts(
				cochain_complex.CohomologyClassOperations.Read(complex).AsFact().At(n),
				"classes add as their cocycles",
				"classes negate as their cocycles",
				"classes scale as their cocycles")
			b.Show(
				"r times the class of u is the class of r times u",
				By(
					mapped,
					rep[0],
					operations[2].At(r, u),
					scalar,
					rep[1],
					SheafCohomologyDef.At(R, C, X, P, a, F, res, U, n)))
		})
	}),
})}

// SheafCohomologyTorsion — on a presheaf of modules over a commutative ring, a
// scalar that kills every section kills every Godement cohomology module. The
// zero map agrees on sections both with multiplication by r and with
// multiplication by zero, so it induces on cohomology both r times and zero
// times each class (SheafCohomologyScaling).
var SheafCohomologyTorsion = sheafCohomologyTorsionThm{family.Add(registry.ProofEntry{
	Name: "SheafCohomologyTorsion",
	Key:  "prop_104c926a3f125dfe",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀r:B. " +
			"∀U:A. " +
			"∀n:num. " +
			"∀κ:set(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"r ∈ R.carrier",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ F(V).smul(r, s) = F(V).zero",
			"U ∈ C.objects",
			"κ ∈ sheaf_cohomology(R, C, X, P, a, F, res, U, n).carrier",
		},
		Conclusion: "sheaf_cohomology(R, C, X, P, a, F, res, U, n).smul(r, κ) = " +
			"sheaf_cohomology(R, C, X, P, a, F, res, U, n).zero",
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
		r *Expr[B],
		U *Expr[A],
		n *Expr[Nat],
		κ *Expr[Set[cochainTreeFamily]],
		coverage, points, presheaf, scalar, killed, obj, class Fact,
	) {
		zeroMap := b.TermAs[Fun2[A, D, D]]("λV:A. λs:D. F(V).zero")
		zero := b.TermAs[B]("R.zero")
		modules := site.ModulePresheafModule.Read(presheaf).AsFact()
		vanishes := b.Have(
			"zero times a section is zero",
			"∀V:A. ∀s:D. V ∈ C.objects ∧ s ∈ F(V).carrier ⇒ F(V).smul(R.zero, s) = F(V).zero",
			Derive(func(c *Argument) {
				V := c.FixAs[A]("V")
				c.FixAs[D]("s")
				given := c.Assume()
				mod := c.Have(
					"the sections over V form a module",
					"module_on(R, F(V))",
					By(given, modules.At(V)))
				c.Show(
					"the zero scalar acts as zero",
					By(given, module.ZeroSmul.Read(mod)))
			}))
		viaR := b.Have(
			"the zero map induces r times each class, agreeing with multiplication by r on sections",
			"cohomology_map(godement_complex(R, C, X, P, a, F, res, U), "+
				"    λm:num. godement_complex_map(R, C, X, P, a, F, res, U, λV:A. λs:D. F(V).zero), "+
				"    n, "+
				"    κ) = "+
				"sheaf_cohomology(R, C, X, P, a, F, res, U, n).smul(r, κ)",
			By(
				coverage,
				points,
				presheaf,
				scalar,
				killed,
				obj,
				class,
				SheafCohomologyScaling.At(R, C, J, X, P, a, F, res, zeroMap, r, U, n, κ)))
		viaZero := b.Have(
			"and zero times each class, agreeing with multiplication by zero",
			"cohomology_map(godement_complex(R, C, X, P, a, F, res, U), "+
				"    λm:num. godement_complex_map(R, C, X, P, a, F, res, U, λV:A. λs:D. F(V).zero), "+
				"    n, "+
				"    κ) = "+
				"sheaf_cohomology(R, C, X, P, a, F, res, U, n).smul(R.zero, κ)",
			By(
				coverage,
				points,
				presheaf,
				comm_ring.ZeroIn.Read(site.ModulePresheafRing.Read(presheaf)),
				vanishes,
				obj,
				class,
				SheafCohomologyScaling.At(R, C, J, X, P, a, F, res, zeroMap, zero, U, n, κ)))
		cohomology := b.Have(
			"the cohomology is a module",
			"module_on(R, sheaf_cohomology(R, C, X, P, a, F, res, U, n))",
			By(coverage, points, presheaf, obj, SheafCohomologyModuleOn.At(R, C, J, X, P, a, F, res, U, n)))
		b.Show(
			"so r times κ is zero times κ, which is zero",
			By(viaR, viaZero, class, module.ZeroSmul.Read(cohomology)))
	}),
})}
