// transport_trees.go — the transport of trees along an isomorphism of sites
// with points.
//
// A tree τ' over the image of U is a transport of a tree τ over U
// («treeTransport») when it takes the image of each path of τ to the image
// of the node of τ there. Every tree has a transport, the paths of a
// transport are exactly the images of the paths of the tree, and a transport
// of a tree is a tree. Transports compose, commute with restricting a tree
// along a morphism, with the cofaces and with maps of coefficients, carry
// the tree of germs of a section to that of its image, and carry a common
// refinement of three trees, so a combination of trees, to the transports.

package godement_tree_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTransportTreePaths — for a transport τ' of a tree τ over U, the
// images of the paths of τ are paths of τ', and every path of τ' is the
// image of a path of τ: τ' chooses at the image of each path the image of
// the object τ chooses there.
var godementTransportTreePaths = godementTransportTreePathsThm{family.Add(registry.ProofEntry{
	Name: "godementTransportTreePaths",
	Key:  "prop_c2b5f4931948d999",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Hypotheses: []string{
			"«pointTransport»",
			"U ∈ C.objects",
			"τ ∈ «godementTrees»(n, U)",
			"«treeTransport»(τ, τ')",
		},
		Conclusion: "(∀L:num. ∀p:prod(num, num → prod(I, Z)). " +
			"    L ≤ n + 1 ∧ p ∈ «paths»(L) ⇒ «image»(p) ∈ «image paths»(L)) ∧ " +
			"(∀L:num. ∀q:prod(num, num → prod(I, Z)). " +
			"    L ≤ n + 1 ∧ q ∈ «image paths»(L) ⇒ " +
			"    ∃p:prod(num, num → prod(I, Z)). p ∈ «paths»(L) ∧ «image»(p) = q)",
		Abbrev: Abbrev{
			{Name: "paths", Text: "godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)))"},
			{Name: "image paths", Text: "godement_paths(X', " +
				"    P', " +
				"    Θ.obj(U), " +
				"    λw:prod(num, num → prod(I, Z)). fst(τ'(w)))"},
			{Name: "image", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    «pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), p)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		τ *Expr[germTree],
		_ *Expr[targetGermTree],
		transport, root, tree, transported Fact,
	) {
		o := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ(w))")
		o2 := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ'(w))")
		height := b.TermAs[Nat]("n + 1")
		objects := b.Have(
			"τ chooses an object of C at each of its paths of positive length",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)). ∀K:num.",
				Hypotheses: []string{
					"0 < K",
					"K ≤ n + 1",
					"q ∈ «paths»(K)",
				},
				Conclusion: "fst(τ(q)) ∈ C.objects",
			},
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("q")
				c.FixAs[Nat]("K")
				c.Show(
					"τ is a tree",
					By(tree, c.Assume(), At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
			}))
		choices := b.Have(
			"at the image of each path of τ, τ' chooses the image of the object τ chooses",
			Statement{
				Binders: "∀r:prod(num, num → prod(I, Z)). ∀K:num.",
				Hypotheses: []string{
					"0 < K",
					"K ≤ n + 1",
					"r ∈ «paths»(K)",
				},
				Conclusion: "fst(τ(r)) ∈ C.objects ∧ fst(τ'(«image»(r))) = Θ.obj(fst(τ(r)))",
			},
			Derive(func(c *Argument) {
				r, K := c.FixAs[liftPath]("r"), c.FixAs[Nat]("K")
				in := c.Assume()
				at := c.Have(
					"τ' takes the image of r to the image of the node of τ at r",
					"τ'(«image»(r)) = «nodeImage»(Θ, μ, θ, τ, r)",
					By(in, transported.At(r, K)))
				projected := c.Have(
					"so its object is the image of the object of τ at r",
					"fst(τ'(«image»(r))) = fst(«nodeImage»(Θ, μ, θ, τ, r))",
					at.CongrArg(c.Term("λx:prod(A, prod(Z, E)). fst(x)")),
					Basic())
				c.Show(
					"read the two objects",
					By(in, objects.At(r, K), c.Simplified(projected, Fwd(pairs.Fst))))
			}))
		b.Show(
			"the images of the paths of τ are exactly the paths of τ'",
			SplitConj(
				Case(
					"the image of a path of τ is a path of τ'",
					Derive(func(c *Argument) {
						L, p := c.FixAs[Nat]("L"), c.FixAs[liftPath]("p")
						in := c.Conjuncts(
							c.Assume(),
							"L is at most n + 1",
							"p is a path of τ")
						pred := c.Have(
							"each entry of p lifts to an object of C",
							"∀j:num. j < L ⇒ COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))) ∈ C.objects",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								bound := d.Have(
									"j is at most L",
									"j ≤ L",
									ByArith(d.Assume()))
								d.Show(
									"the object at the prefix",
									By(
										root,
										objects,
										in[0],
										in[1],
										bound,
										At(GodementPredecessorObject, C, X, P, U, o, height, L, p, j)))
							}))
						match := c.Have(
							"each entry of the image lifts to the image of the object of the entry",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"j < L",
								},
								Conclusion: "COND(j = 0, Θ.obj(U), fst(τ'(godement_chain_prefix(«image»(p), j)))) = " +
									"Θ.obj(COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))))",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								before := d.Assume()
								d.Cases(d.Term("j = 0"))
								d.When(
									"the first entries lift to U and its image",
									func(e *Argument, zero Fact) {
										e.Show(
											"read the roots",
											Simp(Fwd(zero)),
											Basic())
									})
								d.Otherwise(
									"a later entry lifts to the object at its prefix",
									func(e *Argument, later Fact) {
										bounds := e.Have(
											"the prefix has positive length at most L",
											"0 < j ∧ j ≤ L ∧ j ≤ n + 1",
											ByArith(before, later, in[0]))
										prefix := e.Have(
											"the prefix at j is a path of τ",
											"godement_chain_prefix(p, j) ∈ «paths»(j)",
											By(in[1], bounds, At(godement_trees.GodementPrefixIsPath, X, P, U, o, L, p, j)))
										length := e.Have(
											"p has length L",
											"fst(p) = L",
											By(in[1], At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
										image := e.Have(
											"the prefix of the image is the image of the prefix",
											"godement_chain_prefix(«image»(p), j) = «image»(godement_chain_prefix(p, j))",
											By(bounds, length, At(godementPathTransportPrefix, β, μ, U, o, p, j)))
										e.Show(
											"τ' chooses the image of the object at the prefix",
											Simp(Fwd(later), Fwd(image)),
											By(bounds, prefix, choices.At(e.TermAs[liftPath]("godement_chain_prefix(p, j)"), j)))
									})
							}))
						c.Show(
							"the entries of the image lift to the objects τ' chooses",
							By(
								transport,
								in[1],
								pred,
								match,
								At(godementPathTransportMembership, C, X, P, a, X2, P2, a2, Θ, β, μ, U, o, o2, L, p)))
					})),
				Case(
					"every path of τ' is the image of a path of τ",
					Derive(func(c *Argument) {
						L, q := c.FixAs[Nat]("L"), c.FixAs[liftPath]("q")
						in := c.Conjuncts(
							c.Assume(),
							"L is at most n + 1",
							"q is a path of τ'")
						c.Show(
							"lift q path by path",
							By(
								transport,
								root,
								choices,
								in[0],
								in[1],
								At(godementPathTransportOnto, C, X, P, a, X2, P2, a2, Θ, β, μ, U, o, o2, height, L, q)))
					})),
			))
	}),
})}

// GodementTransportTreeValid — a transport τ' of a tree τ of degree n over U
// is a tree of degree n over the image of U: each path of τ' is the image of
// a path of τ, where τ' has the image of the node of τ, an object, a lift
// of the last point and, on a leaf, a section.
var GodementTransportTreeValid = godementTransportTreeValidThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportTreeValid",
	Key:  "prop_6f1980b080ce374b",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U ∈ C.objects",
			"τ ∈ «godementTrees»(n, U)",
			"«treeTransport»(τ, τ')",
		},
		Conclusion: "τ' ∈ godement_trees(C', X', P', F', n, Θ.obj(U))",
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		C2 *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		_ *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		τ *Expr[germTree],
		τ2 *Expr[targetGermTree],
		siteTransport, transport, root, tree, transported Fact,
	) {
		objectsOnto := category.IsomorphismOfCategoriesObjectsOnto.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(
				site_isomorphism.SiteTransportSites.Read(siteTransport)))
		sections := site_isomorphism.SiteTransportSections.Read(siteTransport)
		lifts := Read(site_isomorphism.SitePointsTransportLifts, transport)
		onto := b.Conjuncts(
			b.Simplified(GroupPremises(
				transport,
				root,
				tree,
				transported,
				At(godementTransportTreePaths, C, X, P, a, F, X2, P2, a2, Θ, θ, β, μ, U, n, τ, τ2))),
			"the images of paths of τ are paths of τ'",
			"every path of τ' is an image")[1]
		o := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ(w))")
		nodes := b.Have(
			"at each path of τ' the node is an object, a lift of the last point and, on a leaf, a section",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"q ∈ godement_paths(X', P', Θ.obj(U), λw:prod(num, num → prod(I, Z)). fst(τ'(w)), L)",
				},
				Conclusion: "fst(τ'(q)) ∈ C'.objects ∧ " +
					"fst(snd(τ'(q))) ∈ P'(fst(snd(q, L - 1)), fst(τ'(q))) ∧ " +
					"(L = n + 1 ⇒ snd(snd(τ'(q))) ∈ F'(fst(τ'(q))).carrier)",
			},
			Derive(func(c *Argument) {
				q, L := c.FixAs[liftPath]("q"), c.FixAs[Nat]("L")
				in := c.Assume()
				p, source := c.ObtainAs[liftPath](
					"q is the image of a path p of τ",
					"∃p:prod(num, num → prod(I, Z)). "+
						"    p ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), L) ∧ "+
						"    «pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), p) = q",
					By(in, onto.At(L, q)))
				match := c.Conjuncts(
					source,
					"p is a path of τ",
					"its image is q")
				old := c.Have(
					"the node of τ at p is an object, a lift of the last point and, on a leaf, a section",
					"fst(τ(p)) ∈ C.objects ∧ "+
						"fst(snd(τ(p))) ∈ P(fst(snd(p, L - 1)), fst(τ(p))) ∧ "+
						"(L = n + 1 ⇒ snd(snd(τ(p))) ∈ F(fst(τ(p))).carrier)",
					By(in, match[0], tree, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
				V := c.TermAs[A]("fst(τ(p))")
				i := c.TermAs[I]("fst(snd(p, L - 1))")
				z := c.TermAs[Z]("fst(snd(τ(p)))")
				active := c.Have(
					"the last entry is an entry of p",
					"L - 1 < L",
					ByArith(in))
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(match[0], At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				point := c.Have(
					"the last index of p is in X",
					"fst(snd(p, L - 1)) ∈ X",
					By(match[0], active, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				imageObject := c.Have(
					"the image of the object is an object of C'",
					"Θ.obj(fst(τ(p))) ∈ C'.objects",
					By(
						Normalized,
						old,
						objectsOnto,
						set_image.FunInImage.At(c.TermAs[Fun[A, A]]("Θ.obj"), c.TermAs[Set[A]]("C.objects"), V)))
				imageLift := c.Have(
					"the image of the lift is a lift of the image index to the image object",
					"μ(fst(snd(p, L - 1)), fst(τ(p)), fst(snd(τ(p)))) ∈ P'(β(fst(snd(p, L - 1))), Θ.obj(fst(τ(p))))",
					By(
						old,
						point,
						lifts.At(i, V),
						set_image.FunInImage.At(
							c.TermAs[Fun[Z, Z]]("μ(fst(snd(p, L - 1)), fst(τ(p)))"),
							c.TermAs[Set[Z]]("P(fst(snd(p, L - 1)), fst(τ(p)))"),
							z)))
				linear := c.Have(
					"θ at the object is linear",
					"module_homomorphism(R, F(fst(τ(p))), F'(Θ.obj(fst(τ(p)))), θ(fst(τ(p))))",
					By(
						old,
						sections.AsFact().At(V),
						module_homomorphism.ModuleIsomorphismDef.At(
							R, F.Apply(V), F2.Apply(c.TermAs[A]("Θ.obj(fst(τ(p)))")), c.TermAs[Fun[D, E]]("θ(fst(τ(p)))"))))
				imageSection := c.Have(
					"on a leaf the image of the section is a section over the image object",
					"L = n + 1 ⇒ θ(fst(τ(p)), snd(snd(τ(p)))) ∈ F'(Θ.obj(fst(τ(p)))).carrier",
					By(old, module_homomorphism.HomIn.Read(linear).AsFact().At(c.TermAs[D]("snd(snd(τ(p)))"))))
				node := c.Have(
					"τ' has at q the image of the node of τ at p",
					"τ'(q) = «nodeImage»(Θ, μ, θ, τ, p)",
					By(Normalized, in, source, transported.At(p, L)))
				atIndex := c.Have(
					"q ends at the image of the last index of p",
					"fst(snd(q, L - 1)) = β(fst(snd(p, L - 1)))",
					Simp(Rev(match[1]), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(length), Fwd(active)),
					Basic())
				c.Show(
					"read the image node",
					Simp(Fwd(node), Fwd(atIndex), Fwd(length), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(imageObject, imageLift, imageSection))
			}))
		b.Show(
			"so τ' is a tree",
			By(nodes, godement_trees.GodementTreeMembership.At(C2, X2, P2, F2, n, b.TermAs[A]("Θ.obj(U)"), τ2)))
	}),
})}

// GodementTransportTreeWitness — every tree over U has a transport over the
// image of U: the image map of paths is one-to-one on the paths of τ, so
// the image of the node of τ can be put at the image of each path.
var GodementTransportTreeWitness = godementTransportTreeWitnessThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportTreeWitness",
	Key:  "prop_c9a0e0a05cc8c8d6",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"«pointTransport»",
			"U ∈ C.objects",
			"τ ∈ «godementTrees»(n, U)",
		},
		Conclusion: "∃τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). «treeTransport»(τ, τ')",
		Abbrev: Abbrev{
			{Name: "domain paths", Text: "{p:prod(num, num → prod(I, Z)) | " +
				"    0 < fst(p) ∧ " +
				"    fst(p) ≤ n + 1 ∧ " +
				"    p ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), fst(p))}"},
			{Name: "image", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    «pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), p)"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		τ *Expr[germTree],
		transport, root, tree Fact,
	) {
		o := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ(w))")
		choices := b.Have(
			"τ chooses an object of C at each of its paths of positive length",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)). ∀K:num.",
				Hypotheses: []string{
					"0 < K",
					"K ≤ n + 1",
					"q ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), K)",
				},
				Conclusion: "fst(τ(q)) ∈ C.objects",
			},
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("q")
				c.FixAs[Nat]("K")
				c.Show(
					"τ is a tree",
					By(tree, c.Assume(), At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
			}))
		injective := b.Have(
			"the image map is one-to-one on the paths of τ",
			"injective_on(«domain paths», «image»)",
			By(
				transport,
				root,
				choices,
				At(godementPathTransportInjective, C, X, P, a, X2, P2, a2, Θ, β, μ, U, o, b.TermAs[Nat]("n + 1"))))
		b.Take(b.TermAs[targetGermTree]("λq:prod(num, num → prod(I, Z)). " +
			"    «nodeImage»(Θ, μ, θ, τ, inverse_on(«domain paths», «image», q))"))
		p, L := b.FixAs[liftPath]("p"), b.FixAs[Nat]("L")
		in := b.Assume()
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(in, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		member := b.Have(
			"p is a path of τ of positive length",
			"p ∈ «domain paths»",
			BySets(in, length))
		back := b.Have(
			"the inverse carries the image of p back to p",
			"inverse_on(«domain paths», «image», «image»(p)) = p",
			By(
				member,
				injective,
				functions.InverseOnLeft.At(
					b.TermAs[Set[liftPath]]("«domain paths»"), b.TermAs[Fun[liftPath, liftPath]]("«image»"), p)))
		b.Show(
			"so the image of the node of τ at p sits at the image of p",
			back.Rw(),
			Basic())
	}),
})}

type thirdGermTree = Fun[liftPath, Prod[A, Prod[Z, H]]]

// GodementTransportTreesCompose — a transport τ” along a second transport of
// a transport τ' of a tree τ is a transport of τ along the composite: the
// image of a path by the second transport, along the objects of τ', is its
// image by the composite, and the image of the image of a node is the image
// of the node by the composite.
var GodementTransportTreesCompose = godementTransportTreesComposeThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportTreesCompose",
	Key:  "prop_23287a7a5f3788ad",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀τ'':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H). " +
			"∀β':(I → I). " +
			"∀μ':(I → A → Z → Z). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀L:num.",
		Hypotheses: []string{
			"«pointTransport»",
			"U ∈ C.objects",
			"τ ∈ «godementTrees»(n, U)",
			"«treeTransport»(τ, τ')",
			"∀q:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ n + 1 ∧ q ∈ godement_paths(X', P', Θ.obj(U), «image objects», K) ⇒ " +
				"    τ''(«pathImage»(β', μ', Θ.obj(U), «image objects», q)) = «nodeImage»(Θ', μ', θ', τ', q)",
			"0 < L",
			"L ≤ n + 1",
			"p ∈ godement_paths(X, P, U, «tree objects», L)",
		},
		Conclusion: "τ''(«pathImage»(λi:I. β'(β(i)), «composite components», U, «tree objects», p)) = " +
			"«nodeImage»(functor_compose(C, Θ', Θ), " +
			"    «composite components», " +
			"    λW:A. λs:D. θ'(Θ.obj(W), θ(W, s)), " +
			"    τ, " +
			"    p)",
		Abbrev: Abbrev{
			{Name: "tree objects", Text: "λw:prod(num, num → prod(I, Z)). fst(τ(w))"},
			{Name: "image objects", Text: "λw:prod(num, num → prod(I, Z)). fst(τ'(w))"},
			{Name: "composite components", Text: "λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		τ *Expr[germTree],
		τ2 *Expr[targetGermTree],
		_ *Expr[thirdGermTree],
		Θ2 *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, E, H],
		β2 *Arrow[I, I],
		μ2 *Expr[Fun3[I, A, Z, Z]],
		p *Expr[liftPath],
		L *Expr[Nat],
		transport, root, tree, transported, second, positive, height, path Fact,
	) {
		o := b.TermAs[Fun[liftPath, A]]("«tree objects»")
		o2 := b.TermAs[Fun[liftPath, A]]("«image objects»")
		image := b.TermAs[liftPath]("«pathImage»(β, μ, U, «tree objects», p)")
		paths := b.Conjuncts(
			b.Simplified(GroupPremises(
				transport,
				root,
				tree,
				transported,
				At(godementTransportTreePaths, C, X, P, a, F, X2, P2, a2, Θ, θ, β, μ, U, n, τ, τ2))),
			"the images of paths of τ are paths of τ'",
			"every path of τ' is an image")[0]
		imagePath := b.Have(
			"the image of p is a path of τ'",
			"«pathImage»(β, μ, U, «tree objects», p) ∈ godement_paths(X', P', Θ.obj(U), «image objects», L)",
			By(height, path, paths.At(L, p)))
		node := b.Have(
			"τ' takes the image of p to the image of the node of τ at p",
			"τ'(«pathImage»(β, μ, U, «tree objects», p)) = «nodeImage»(Θ, μ, θ, τ, p)",
			By(positive, height, path, transported.At(p, L)))
		object := b.Have(
			"τ chooses an object at p",
			"fst(τ(p)) ∈ C.objects",
			By(positive, height, path, tree, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(path, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		objects := b.Have(
			"τ' chooses at the prefixes of the image of p the "+
				"images of the objects τ chooses at the prefixes of p",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"0 < j",
					"j < fst(p)",
				},
				Conclusion: "«image objects»( " +
					"    godement_chain_prefix(«pathImage»(β, μ, U, «tree objects», p), j)) = " +
					"Θ.obj(«tree objects»(godement_chain_prefix(p, j)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				in := c.Assume()
				bounds := c.Have(
					"the prefix has positive length at most L and n + 1",
					"0 < j ∧ j ≤ L ∧ j ≤ n + 1 ∧ j ≤ fst(p)",
					ByArith(in, length, height))
				prefix := c.TermAs[liftPath]("godement_chain_prefix(p, j)")
				short := c.Have(
					"the prefix of p is a path of τ",
					"godement_chain_prefix(p, j) ∈ godement_paths(X, P, U, «tree objects», j)",
					By(path, bounds, At(godement_trees.GodementPrefixIsPath, X, P, U, o, L, p, j)))
				imagePrefix := c.Have(
					"the prefix of the image is the image of the prefix",
					"godement_chain_prefix(«pathImage»(β, μ, U, «tree objects», p), j) = "+
						"«pathImage»(β, μ, U, «tree objects», godement_chain_prefix(p, j))",
					By(bounds, At(godementPathTransportPrefix, β, μ, U, o, p, j)))
				at := c.Have(
					"τ' takes the image of the prefix to the image of the node of τ there",
					"τ'(«pathImage»(β, μ, U, «tree objects», godement_chain_prefix(p, j))) = "+
						"«nodeImage»(Θ, μ, θ, τ, godement_chain_prefix(p, j))",
					By(bounds, short, transported.At(prefix, j)))
				projected := c.Have(
					"so its object is the image of the object of τ there",
					"fst(τ'(«pathImage»(β, μ, U, «tree objects», godement_chain_prefix(p, j)))) = "+
						"fst(«nodeImage»(Θ, μ, θ, τ, godement_chain_prefix(p, j)))",
					at.CongrArg(c.Term("λx:prod(A, prod(Z, E)). fst(x)")),
					Basic())
				c.Show(
					"read the objects",
					Simp(Fwd(imagePrefix)),
					By(c.Simplified(projected, Fwd(pairs.Fst))))
			}))
		composite := b.Have(
			"the image by the second transport of the image of p is its image by the composite",
			"«pathImage»(β', μ', Θ.obj(U), «image objects», «pathImage»(β, μ, U, «tree objects», p)) = "+
				"«pathImage»(λi:I. β'(β(i)), «composite components», U, «tree objects», p)",
			By(objects, At(godementPathTransportCompose, Θ, β, β2, μ, μ2, U, o, o2, p)))
		twice := b.Have(
			"τ'' takes it to the image by the second transport of the node of τ' there",
			"τ''(«pathImage»(β', μ', Θ.obj(U), «image objects», «pathImage»(β, μ, U, «tree objects», p))) = "+
				"«nodeImage»(Θ', μ', θ', τ', «pathImage»(β, μ, U, «tree objects», p))",
			By(positive, height, imagePath, second.At(image, L)))
		apply := b.Conjuncts(
			category.FunctorComposeApply.At(C, Θ2, Θ),
			"the composite on objects",
			"the composite on morphisms")[0]
		objectImage := b.Have(
			"the composite carries the object of τ at p to its image under Θ'",
			"functor_compose(C, Θ', Θ).obj(fst(τ(p))) = Θ'.obj(Θ.obj(fst(τ(p))))",
			By(object, apply.At(b.TermAs[A]("fst(τ(p))"))))
		active := b.Have(
			"the last entry is an entry of p",
			"fst(p) - 1 < fst(p)",
			ByArith(positive, length))
		read := b.Simplified(twice, Fwd(node), Fwd(composite), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(active))
		b.Show(
			"the image of the image of the node is the image of the node by the composite",
			Simp(Fwd(objectImage)),
			By(read))
	}),
})}

// godementTransportRootPush — pushing the first entry of the image of a path
// over the source of f forward along the image of f is taking the image of
// the path with its first entry pushed forward along f, over the target of
// f: the components commute with pushing forward, and the later entries lift
// to the same objects.
var godementTransportRootPush = godementTransportRootPushThm{family.Add(registry.ProofEntry{
	Name: "godementTransportRootPush",
	Key:  "prop_1c56b896a8e4713a",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀f:M. " +
			"∀o o':(prod(num, num → prod(I, Z)) → A). " +
			"∀p:prod(num, num → prod(I, Z)).",
		Hypotheses: []string{
			"«pointTransport»",
			"f ∈ C.morphisms",
			"0 < fst(p)",
			"fst(snd(p, 0)) ∈ X",
			"snd(snd(p, 0)) ∈ P(fst(snd(p, 0)), C.source(f))",
			"∀j:num. " +
				"    0 < j ∧ j < fst(p) ⇒ " +
				"    o(godement_chain_prefix(p, j)) = o'(godement_chain_prefix(«root push»(p), j))",
		},
		Conclusion: "«root image push»(«pathImage»(β, μ, C.source(f), o, p)) = " +
			"«pathImage»(β, μ, C.target(f), o', «root push»(p))",
		Abbrev: Abbrev{
			{Name: "root push", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    (fst(p), " +
				"        λj:num. " +
				"            COND(j = 0 ∧ 0 < fst(p), " +
				"                (fst(snd(p, 0)), a(fst(snd(p, 0)), f, snd(snd(p, 0)))), " +
				"                snd(p, j)))"},
			{Name: "root image push", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    (fst(p), " +
				"        λj:num. " +
				"            COND(j = 0 ∧ 0 < fst(p), " +
				"                (fst(snd(p, 0)), a'(fst(snd(p, 0)), Θ.map(f), snd(snd(p, 0)))), " +
				"                snd(p, j)))"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		f *Expr[M],
		_, _ *Arrow[liftPath, A],
		_ *Expr[liftPath],
		transport, arrow, positive, index, lift, objects Fact,
	) {
		natural := Read(site_isomorphism.SitePointsTransportNatural, transport)
		commutes := b.Have(
			"pushing the image of the first entry along the image of f is taking the image of its push along f",
			"a'(β(fst(snd(p, 0))), Θ.map(f), μ(fst(snd(p, 0)), C.source(f), snd(snd(p, 0)))) = "+
				"μ(fst(snd(p, 0)), C.target(f), a(fst(snd(p, 0)), f, snd(snd(p, 0))))",
			By(arrow, index, lift, natural.At(b.TermAs[I]("fst(snd(p, 0))"), f, b.TermAs[Z]("snd(snd(p, 0))"))))
		b.Show(
			"both keep the length and have the same entries",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Congr(),
			Funext(),
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Cases(c.Term("j = 0"))
				c.When(
					"the first entry is pushed forward",
					func(d *Argument, zero Fact) {
						d.Show(
							"both orders give the same first entry",
							Simp(Fwd(zero), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(positive), Fwd(commutes)),
							Basic())
					})
				c.Otherwise(
					"a later entry is left alone and lifts to the same object",
					func(d *Argument, later Fact) {
						d.Cases(d.Term("j < fst(p)"))
						d.When(
							"an entry of p",
							func(e *Argument, in Fact) {
								positiveJ := e.Have(
									"the entry is a later one",
									"0 < j",
									ByArith(later))
								e.Show(
									"the objects at the prefix agree",
									Simp(Fwd(later), Fwd(in), Fwd(e.Simplified(GroupPremises(positiveJ, in, objects.At(j))))),
									Basic())
							})
						d.Otherwise(
							"past p",
							func(e *Argument, off Fact) {
								e.Show(
									"both are junk",
									Simp(Fwd(later), Fwd(off)),
									Basic())
							})
					})
			}))
	}),
})}

// GodementTransportPulledTree — restricting a tree τ over U = C.target(f)
// along f commutes with transport: the restriction of a transport τ' of τ
// along the image of f takes the image of each path of the restriction of τ
// to the image of its node.
var GodementTransportPulledTree = godementTransportPulledTreeThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportPulledTree",
	Key:  "prop_1300d1d85ddf9d17",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀f:M. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀L:num.",
		Hypotheses: []string{
			"«pointTransport»",
			"«sitePoints»",
			"f ∈ C.morphisms",
			"U = C.target(f)",
			"«treeTransport»(τ, τ')",
			"0 < L",
			"L ≤ n + 1",
			"p ∈ godement_paths(X, P, C.source(f), «pulled objects», L)",
		},
		Conclusion: "godement_tree_pull(a', " +
			"    Θ.map(f), " +
			"    τ', " +
			"    «pathImage»(β, μ, C.source(f), «pulled objects», p)) = " +
			"«nodeImage»(Θ, μ, θ, godement_tree_pull(a, f, τ), p)",
		Abbrev: Abbrev{
			{Name: "pulled objects", Text: "λw:prod(num, num → prod(I, Z)). " +
				"    fst(godement_tree_pull(a, f, τ, w))"},
			{Name: "root push", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    (fst(p), " +
				"        λj:num. " +
				"            COND(j = 0 ∧ 0 < fst(p), " +
				"                (fst(snd(p, 0)), a(fst(snd(p, 0)), f, snd(snd(p, 0)))), " +
				"                snd(p, j)))"},
			{Name: "root image push", Text: "λp:prod(num, num → prod(I, Z)). " +
				"    (fst(p), " +
				"        λj:num. " +
				"            COND(j = 0 ∧ 0 < fst(p), " +
				"                (fst(snd(p, 0)), a'(fst(snd(p, 0)), Θ.map(f), snd(snd(p, 0)))), " +
				"                snd(p, j)))"},
		},
	}, func(
		b *Argument,
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		Θ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		_ *Expr[A],
		_ *Expr[Nat],
		f *Expr[M],
		τ *Expr[germTree],
		_ *Expr[targetGermTree],
		p *Expr[liftPath],
		L *Expr[Nat],
		transport, points, arrow, root, transported, positive, height, path Fact,
	) {
		pulled := b.TermAs[Fun[liftPath, A]]("«pulled objects»")
		objects := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ(w))")
		original := b.Have(
			"p with its first entry pushed along f is a path of τ",
			"«root push»(p) ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), L)",
			By(points, arrow, root, path, At(godementPullSourcePath, C, J, X, P, a, f, τ, L, p)))
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(path, At(godement_trees.GodementPathMembership, X, P, b.TermAs[A]("C.source(f)"), pulled, L, p)))
		start := b.Have(
			"p has a first entry, a lift of a point of X to the source of f",
			"0 < fst(p) ∧ fst(snd(p, 0)) ∈ X ∧ snd(snd(p, 0)) ∈ P(fst(snd(p, 0)), C.source(f))",
			By(
				positive,
				length,
				path,
				At(godement_trees.GodementPathMembership, X, P, b.TermAs[A]("C.source(f)"), pulled, L, p)))
		prefixes := b.Have(
			"below the length of p, pushing the first entry commutes with taking a prefix",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"0 < j",
					"j < fst(p)",
				},
				Conclusion: "«pulled objects»(godement_chain_prefix(p, j)) = " +
					"fst(τ(godement_chain_prefix(«root push»(p), j)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("j")
				in := c.Assume()
				bounds := c.Have(
					"j is a positive length within p",
					"0 < j ∧ ¬(j = 0) ∧ 0 < fst(p)",
					ByArith(in))
				pushed := c.Have(
					"the prefix of the pushed path is the pushed prefix",
					"godement_chain_prefix(«root push»(p), j) = «root push»(godement_chain_prefix(p, j))",
					Simp(
						Fwd(godement_trees.GodementChainPrefixDef),
						Fwd(pairs.Fst),
						Fwd(pairs.Snd),
						Fwd(carrier.TupleTakeDef)),
					Congr(),
					Funext(),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("m")
						d.Cases(d.Term("m = 0"))
						d.When(
							"the first entry is pushed in both",
							func(e *Argument, zero Fact) {
								e.Show(
									"read the pushed first entry",
									Simp(Fwd(zero), Fwd(bounds)),
									Basic())
							})
						d.Otherwise(
							"a later entry is the entry of p in both",
							func(e *Argument, later Fact) {
								e.Show(
									"read the entry",
									Simp(Fwd(later)),
									Basic())
							})
					}))
				c.Show(
					"the restriction of τ reads τ at the pushed path",
					Simp(Fwd(godement_trees.GodementTreePullDef), Fwd(pushed)),
					Basic())
			}))
		commutes := b.Have(
			"pushing the image of the first entry along the image of f is taking the image of the pushed path",
			"«root image push»(«pathImage»(β, μ, C.source(f), «pulled objects», p)) = "+
				"«pathImage»(β, μ, C.target(f), λw:prod(num, num → prod(I, Z)). fst(τ(w)), «root push»(p))",
			By(
				transport,
				arrow,
				start,
				prefixes,
				At(godementTransportRootPush, C, X, P, a, X2, P2, a2, Θ, β, μ, f, pulled, objects, p)))
		index := b.Have(
			"pushing the first entry keeps the last index",
			"fst(snd(«root push»(p), fst(«root push»(p)) - 1)) = fst(snd(p, fst(p) - 1))",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(start)),
			Derive(func(c *Argument) {
				c.Cases(c.Term("fst(p) - 1 = 0"))
				c.When(
					"the last entry is the first",
					func(d *Argument, zero Fact) {
						d.Show(
							"only the lift is changed",
							Simp(Fwd(zero), Fwd(pairs.Fst)),
							Basic())
					})
				c.Otherwise(
					"the last entry is a later one",
					func(d *Argument, later Fact) {
						d.Show(
							"it is unchanged",
							Simp(Fwd(later)),
							Basic())
					})
			}))
		mapped := b.Have(
			"τ' takes the image of the pushed path to the image of the node of τ there",
			"τ'(«pathImage»(β, μ, C.target(f), λw:prod(num, num → prod(I, Z)). fst(τ(w)), «root push»(p))) = "+
				"«nodeImage»(Θ, μ, θ, τ, «root push»(p))",
			By(positive, height, root, original, transported.At(b.TermAs[liftPath]("«root push»(p)"), L)))
		pulledImage := b.Have(
			"the restriction of τ' reads τ' at the image path with its first entry pushed",
			"godement_tree_pull(a', Θ.map(f), τ', «pathImage»(β, μ, C.source(f), «pulled objects», p)) = "+
				"τ'(«root image push»(«pathImage»(β, μ, C.source(f), «pulled objects», p)))",
			Simp(Fwd(godement_trees.GodementTreePullDef)),
			Basic())
		pulledNode := b.Have(
			"the restriction of τ reads τ at p with its first entry pushed",
			"godement_tree_pull(a, f, τ, p) = τ(«root push»(p))",
			Simp(Fwd(godement_trees.GodementTreePullDef)),
			Basic())
		b.Show(
			"the restrictions read τ and τ' at the pushed paths",
			Simp(Fwd(pulledImage), Fwd(pulledNode)),
			Simp(Fwd(commutes)),
			Simp(Fwd(mapped)),
			Simp(Fwd(index)),
			Basic())
	}),
})}

// GodementTransportCofaceTrees — the coface at j of a transport τ' of a tree
// τ takes the image of each path of the coface of τ to the image of the node
// of the coface there; at the new node of the first coface it puts θ(U,
// junk) for the section, which a class never reads (GodementTransportCofaceClass):
// θ does not carry junk to junk.
var GodementTransportCofaceTrees = godementTransportCofaceTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportCofaceTrees",
	Key:  "prop_3fff8e69b952886c",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n j:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀L:num.",
		Hypotheses: []string{
			"j ≤ n + 1",
			"«treeTransport»(τ, τ')",
			"0 < L",
			"L ≤ n + 1 + 1",
			"p ∈ godement_paths(X, P, U, «coface objects», L)",
		},
		Conclusion: "«adjusted coface»(«pathImage»(β, μ, U, «coface objects», p)) = " +
			"«nodeImage»(Θ, μ, θ, godement_coface(U, j, τ), p)",
		Abbrev: Abbrev{
			{Name: "coface objects", Text: "λw:prod(num, num → prod(I, Z)). fst(godement_coface(U, j, τ, w))"},
			{Name: "tree objects", Text: "λw:prod(num, num → prod(I, Z)). fst(τ(w))"},
			{Name: "image coface", Text: "godement_coface(Θ.obj(U), j, τ')"},
			{Name: "adjusted coface", Text: "λq:prod(num, num → prod(I, Z)). " +
				"    COND(j = 0 ∧ fst(q) = 1, " +
				"        (fst(«image coface»(q)), fst(snd(«image coface»(q))), θ(U, junk)), " +
				"        «image coface»(q))"},
		},
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		_, j *Expr[Nat],
		τ *Expr[germTree],
		_ *Expr[targetGermTree],
		p *Expr[liftPath],
		L *Expr[Nat],
		bound, transported, positive, height, path Fact,
	) {
		cofaceObjects := b.TermAs[Fun[liftPath, A]]("«coface objects»")
		treeObjects := b.TermAs[Fun[liftPath, A]]("«tree objects»")
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(path, At(godement_trees.GodementPathMembership, X, P, U, cofaceObjects, L, p)))
		below := b.Have(
			"up to length j the coface chooses the objects τ chooses",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"0 < k",
					"k ≤ j",
				},
				Conclusion: "«coface objects»(godement_chain_prefix(p, k)) = " +
					"«tree objects»(godement_chain_prefix(p, k))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Nat]("k")
				in := c.Assume()
				short := c.Have(
					"the prefix has length at most j",
					"fst(godement_chain_prefix(p, k)) ≤ j",
					Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst)),
					ByArith(in))
				c.Show(
					"the coface reads τ there",
					Simp(Fwd(godement_trees.GodementCofaceDef), Fwd(short)),
					Basic())
			}))
		b.Cases(b.Term("L ≤ j"))
		b.When(
			"p stops before the new level",
			func(c *Argument, before Fact) {
				limits := c.Have(
					"p is short enough for τ and the adjustment is inactive",
					"L ≤ n + 1 ∧ fst(p) ≤ j ∧ ¬(j = 0 ∧ fst(p) = 1)",
					ByArith(before, length, bound, positive))
				parts := c.Conjuncts(
					limits,
					"L is at most n + 1",
					"the coface keeps the node of τ",
					"the section is not adjusted")
				old := c.Have(
					"p is a path of τ",
					"p ∈ godement_paths(X, P, U, «tree objects», L)",
					By(path, before, At(godement_trees.GodementBeforeCofacePaths, X, P, U, τ, j, L)))
				same := c.Have(
					"the image of p is the same along the objects of τ",
					"«pathImage»(β, μ, U, «coface objects», p) = «pathImage»(β, μ, U, «tree objects», p)",
					By(
						c.Have(
							"below the length of p the coface chooses the objects τ chooses",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"0 < k",
									"k < fst(p)",
								},
								Conclusion: "«coface objects»(godement_chain_prefix(p, k)) = " +
									"«tree objects»(godement_chain_prefix(p, k))",
							},
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								bound := d.Have(
									"k is positive and at most j",
									"0 < k ∧ k ≤ j",
									ByArith(d.Assume(), length, before))
								d.Show(
									"the coface reads τ there",
									By(bound, below.At(k)))
							})),
						At(godementPathImageCongruence, β, μ, U, cofaceObjects, treeObjects, p)))
				mapped := c.Have(
					"τ' takes the image of p to the image of the node of τ there",
					"τ'(«pathImage»(β, μ, U, «tree objects», p)) = «nodeImage»(Θ, μ, θ, τ, p)",
					By(positive, parts[0], old, transported.At(p, L)))
				c.Show(
					"both cofaces keep the nodes",
					Simp(
						Fwd(same),
						Fwd(pairs.Fst),
						Fwd(parts[2]),
						Fwd(godement_trees.GodementCofaceDef),
						Fwd(parts[1]),
						Fwd(mapped)),
					Basic())
			})
		b.Otherwise(
			"p reaches the new level",
			func(c *Argument, past Fact) {
				reach := c.Have(
					"p is longer than j",
					"¬(fst(p) ≤ j)",
					ByArith(length, past))
				c.Cases(c.Term("L = j + 1"))
				c.When(
					"the last entry of p is the new one",
					func(d *Argument, here Fact) {
						indices := d.Have(
							"the new entry is the last, at j",
							"fst(p) = j + 1 ∧ fst(p) - 1 = j ∧ j < fst(p) ∧ j ≤ fst(p) ∧ j ≤ L",
							ByArith(length, here))
						point := d.Conjuncts(
							indices,
							"p has length j + 1",
							"its last entry is at j",
							"j is an entry of p",
							"the prefix at j is within p",
							"j is at most L")
						d.Cases(d.Term("j = 0"))
						d.When(
							"the first coface puts U and the lift of the single entry",
							func(e *Argument, zero Fact) {
								first := e.Have(
									"the adjustment is active",
									"j = 0 ∧ fst(p) = 1",
									ByArith(point[0], zero))
								numerals := e.Have(
									"the branches of length one",
									"0 + 1 = 1 ∧ ¬(1 ≤ 0) ∧ 0 < 1 ∧ 1 - 1 = 0",
									ByArith())
								root := e.Conjuncts(
									numerals,
									"one is the successor of zero",
									"length one is past zero",
									"zero is an entry",
									"the last entry is at zero")
								e.Show(
									"the new node is U with the image of the single lift",
									Simp(
										Fwd(godement_trees.GodementCofaceDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(first),
										Fwd(zero),
										Fwd(point[0]),
										Fwd(root[0]),
										Fwd(root[1]),
										Fwd(root[2]),
										Fwd(root[3])),
									Basic())
							})
						d.Otherwise(
							"a later coface puts the object τ chooses before the last entry, and its lift",
							func(e *Argument, later Fact) {
								positiveJ := e.Have(
									"j is positive and the adjustment inactive",
									"0 < j ∧ ¬(j = 0 ∧ fst(p) = 1)",
									ByArith(later))
								pieces := e.Conjuncts(
									positiveJ,
									"j is positive",
									"the section is not adjusted")
								prefix := e.TermAs[liftPath]("godement_chain_prefix(p, j)")
								old := e.Have(
									"the prefix of p at j is a path of τ",
									"godement_chain_prefix(p, j) ∈ godement_paths(X, P, U, «tree objects», j)",
									By(
										path,
										point[3],
										point[4],
										nat_order.LessEqRefl.At(j),
										At(godement_trees.GodementPrefixIsPath, X, P, U, cofaceObjects, L, p, j),
										At(godement_trees.GodementBeforeCofacePaths, X, P, U, τ, j, j)))
								wholeSame := e.Have(
									"the image of p is the same along the objects of τ",
									"«pathImage»(β, μ, U, «coface objects», p) = «pathImage»(β, μ, U, «tree objects», p)",
									By(
										e.Have(
											"below its length the coface chooses at the prefixes of p the objects τ chooses",
											Statement{
												Binders: "∀k:num.",
												Hypotheses: []string{
													"0 < k",
													"k < fst(p)",
												},
												Conclusion: "«coface objects»(godement_chain_prefix(p, k)) = " +
													"«tree objects»(godement_chain_prefix(p, k))",
											},
											Derive(func(f *Argument) {
												k := f.FixAs[Nat]("k")
												bound := f.Have(
													"k is positive and at most j",
													"0 < k ∧ k ≤ j",
													ByArith(f.Assume(), point[0]))
												f.Show(
													"the coface reads τ there",
													By(bound, below.At(k)))
											})),
										At(godementPathImageCongruence, β, μ, U, cofaceObjects, treeObjects, p)))
								mapped := e.Have(
									"τ' takes the image of the prefix to the image of the node of τ there",
									"τ'(«pathImage»(β, μ, U, «tree objects», godement_chain_prefix(p, j))) = "+
										"«nodeImage»(Θ, μ, θ, τ, godement_chain_prefix(p, j))",
									By(pieces[0], old, bound, transported.At(prefix, j)))
								imagePrefix := e.Have(
									"the prefix of the image is the image of the prefix",
									"godement_chain_prefix(«pathImage»(β, μ, U, «tree objects», p), j) = "+
										"«pathImage»(β, μ, U, «tree objects», godement_chain_prefix(p, j))",
									By(point[3], At(godementPathTransportPrefix, β, μ, U, treeObjects, p, j)))
								last := e.Have(
									"the last entry is at j",
									"¬(j + 1 ≤ j) ∧ j < j + 1 ∧ (j + 1) - 1 = j",
									ByArith())
								steps := e.Conjuncts(
									last,
									"the branch before the new level fails",
									"the new entry is an entry",
									"it is the last")
								entry := e.Have(
									"the new entry lifts to the object τ chooses at the prefix",
									"«coface objects»(godement_chain_prefix(p, j)) = fst(τ(godement_chain_prefix(p, j)))",
									By(pieces[0], nat_order.LessEqRefl.At(j), below.At(j)))
								e.Show(
									"the new node of the image coface is the image of the new node of the coface",
									Simp(Fwd(wholeSame)),
									Simp(
										Fwd(godement_trees.GodementCofaceDef),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd),
										Fwd(pieces[1]),
										Fwd(later),
										Fwd(point[0]),
										Fwd(steps[0]),
										Fwd(steps[1]),
										Fwd(steps[2])),
									Simp(
										Fwd(e.Simplified(imagePrefix, Fwd(point[0]))),
										Fwd(mapped),
										Fwd(entry),
										Fwd(pairs.Fst),
										Fwd(pairs.Snd)),
									Basic())
							})
					})
				c.Otherwise(
					"p continues past the new entry",
					func(d *Argument, longer Fact) {
						ranges := d.Have(
							"the deleted entry is inside p and the last entry after it",
							"j + 1 < L ∧ fst(p) ≠ j + 1 ∧ ¬(j = 0 ∧ fst(p) = 1) ∧ 0 < L - 1 ∧ L - 1 ≤ n + 1 ∧ j < fst(p)",
							ByArith(longer, length, past, positive, height))
						data := d.Conjuncts(
							ranges,
							"the deletion is inside",
							"the last entry is past the new one",
							"the section is not adjusted",
							"the shorter length is positive",
							"the shorter length is at most n + 1",
							"j is an entry of p")
						deleted := d.TermAs[liftPath]("godement_chain_delete(p, j)")
						shorter := d.TermAs[Nat]("L - 1")
						old := d.Have(
							"p with the entry at j deleted is a path of τ",
							"godement_chain_delete(p, j) ∈ godement_paths(X, P, U, «tree objects», L - 1)",
							By(path, ranges, At(godement_trees.GodementAfterCofacePaths, X, P, U, τ, j, L, p)))
						mapped := d.Have(
							"τ' takes its image to the image of the node of τ there",
							"τ'(«pathImage»(β, μ, U, «tree objects», godement_chain_delete(p, j))) = "+
								"«nodeImage»(Θ, μ, θ, τ, godement_chain_delete(p, j))",
							By(ranges, old, transported.At(deleted, shorter)))
						lastIndex := d.Have(
							"the shorter path ends at the last entry of p",
							"snd(godement_chain_delete(p, j), fst(godement_chain_delete(p, j)) - 1) = snd(p, fst(p) - 1)",
							Simp(
								Fwd(godement_trees.GodementChainDeleteDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(carrier.TupleTakeDef),
								Fwd(carrier.TupleDeleteDef)),
							Derive(func(e *Argument) {
								position := e.Have(
									"the last position moves down by one",
									"(fst(p) - 1) - 1 < fst(p) - 1 ∧ ¬((fst(p) - 1) - 1 < j) ∧ (fst(p) - 1) - 1 + 1 = fst(p) - 1",
									ByArith(ranges, length))
								k := e.Conjuncts(
									position,
									"the shorter last position is an entry",
									"it is past j",
									"it moves to the last position of p")
								e.Show(
									"read the moved entry",
									Simp(Fwd(k[0]), Fwd(k[1]), Fwd(k[2])),
									Basic())
							}))
						objects := d.Have(
							"each entry of the shorter path lifts to the object the coface chose for it in p",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < fst(p) - 1",
								},
								Conclusion: "COND(k = 0, " +
									"    U, " +
									"    «tree objects»(godement_chain_prefix(godement_chain_delete(p, j), k))) = " +
									"COND(COND(k < j, k, k + 1) = 0, " +
									"    U, " +
									"    «coface objects»(godement_chain_prefix(p, COND(k < j, k, k + 1))))",
							},
							Derive(func(e *Argument) {
								k := e.FixAs[Nat]("k")
								inside := e.Assume()
								e.Cases(e.Term("k < j"))
								e.When(
									"before j the prefixes are those of p",
									func(f *Argument, before Fact) {
										bounds := f.Have(
											"k is at most j and j an entry of p",
											"k ≤ j ∧ j < fst(p)",
											ByArith(before, data[5]))
										prefix := f.Have(
											"the prefix of the shorter path is the prefix of p",
											"godement_chain_prefix(godement_chain_delete(p, j), k) = godement_chain_prefix(p, k)",
											By(bounds, At(godement_trees.GodementPrefixBeforeDelete, p, j, k)))
										f.Cases(f.Term("k = 0"))
										f.When(
											"the first entry lifts to U",
											func(g *Argument, zero Fact) {
												g.Show(
													"both read U",
													Simp(Fwd(before), Fwd(zero)),
													Basic())
											})
										f.Otherwise(
											"a later entry lifts to the object τ chooses at the prefix",
											func(g *Argument, nonzero Fact) {
												positiveK := g.Have(
													"k is positive",
													"0 < k ∧ k ≤ j",
													ByArith(nonzero, before))
												g.Show(
													"the coface reads τ there",
													Simp(Fwd(before), Fwd(nonzero), Fwd(prefix)),
													By(positiveK, below.At(k)))
											})
									})
								e.Otherwise(
									"from j on the entry is the next entry of p",
									func(f *Argument, after Fact) {
										e2 := f.Have(
											"k + 1 is a positive entry of p",
											"¬(k + 1 = 0) ∧ k + 1 ≤ fst(p) ∧ j ≤ k",
											ByArith(after, inside))
										f.Cases(f.Term("k = j"))
										f.When(
											"the entry moved to j lifts to the object before j",
											func(g *Argument, at Fact) {
												short := g.Have(
													"the prefix of the shorter path at j is the prefix of p",
													"godement_chain_prefix(godement_chain_delete(p, j), j) = godement_chain_prefix(p, j)",
													By(data[5], nat_order.LessEqRefl.At(j), At(godement_trees.GodementPrefixBeforeDelete, p, j, j)))
												nested := g.Have(
													"the prefix at j of the prefix at j + 1 is the prefix at j",
													"godement_chain_prefix(godement_chain_prefix(p, j + 1), j) = godement_chain_prefix(p, j)",
													By(
														g.Have(
															"j is at most j + 1",
															"j ≤ j + 1",
															ByArith()),
														At(godement_trees.GodementNestedPrefix, p, j, b.TermAs[Nat]("j + 1"))))
												lengthAt := g.Have(
													"the prefix at j + 1 has length j + 1",
													"fst(godement_chain_prefix(p, j + 1)) = j + 1 ∧ ¬(j + 1 ≤ j)",
													Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst)),
													ByArith())
												fresh := g.Have(
													"the new level is not the first",
													"¬(0 = j + 1)",
													ByArith())
												g.Show(
													"the coface puts the object before j at the new level",
													Simp(
														Fwd(after),
														Fwd(at),
														Fwd(e2),
														Fwd(short),
														Fwd(godement_trees.GodementCofaceDef),
														Fwd(lengthAt),
														Fwd(nested),
														Fwd(fresh),
														Fwd(pairs.Fst)),
													Basic())
											})
										f.Otherwise(
											"a later entry lifts to the object τ chooses at the shorter prefix",
											func(g *Argument, later Fact) {
												bounds := g.Have(
													"j is below k and k + 1 is within p",
													"j ≤ k ∧ k + 1 ≤ fst(p) ∧ ¬(k = 0) ∧ ¬(k + 1 ≤ j) ∧ k + 1 ≠ j + 1 ∧ ¬(0 = k + 1)",
													ByArith(after, later, inside))
												deletePrefix := g.Have(
													"deleting j from the prefix at k + 1 is the prefix at k of the shorter path",
													"godement_chain_delete(godement_chain_prefix(p, k + 1), j) = "+
														"godement_chain_prefix(godement_chain_delete(p, j), k)",
													By(bounds, At(godement_trees.GodementDeletePrefix, p, j, k)))
												lengthAt := g.Have(
													"the prefix at k + 1 has length k + 1",
													"fst(godement_chain_prefix(p, k + 1)) = k + 1",
													Simp(Fwd(godement_trees.GodementChainPrefixDef), Fwd(pairs.Fst)),
													Basic())
												g.Show(
													"the coface reads τ at the prefix with j deleted",
													Simp(
														Fwd(after),
														Fwd(e2),
														Fwd(bounds),
														Fwd(godement_trees.GodementCofaceDef),
														Fwd(lengthAt),
														Fwd(deletePrefix)),
													Basic())
											})
									})
							}))
						deletion := d.Have(
							"deleting j from the image is the image of the shorter path",
							"godement_chain_delete(«pathImage»(β, μ, U, «coface objects», p), j) = "+
								"«pathImage»(β, μ, U, «tree objects», godement_chain_delete(p, j))",
							By(objects, At(godementPathTransportDelete, β, μ, U, cofaceObjects, treeObjects, p, j)))
						_, imageDef := d.LetAs[liftPath]("q", "«pathImage»(β, μ, U, «coface objects», p)")
						imageLength := d.Have(
							"the image has the length of p",
							"fst(q) = fst(p)",
							Simp(Fwd(imageDef), Fwd(pairs.Fst)),
							Basic())
						d.Show(
							"both cofaces read the shorter paths",
							Simp(
								Fwd(godement_trees.GodementCofaceDef),
								Fwd(imageLength),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(reach),
								Fwd(data[1]),
								Fwd(data[2]),
								Fwd(lastIndex)),
							Simp(Fwd(deletion), Fwd(mapped), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Basic())
					})
			})
	}),
})}

// GodementTransportCoefficientTrees carries the coefficient square to trees whose node sections lie in the carrier.
var GodementTransportCoefficientTrees = godementTransportCoefficientTreesThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportCoefficientTrees",
	Key:  "prop_3c92401e0508e344",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀χ:(A→N→G). " +
			"∀φ:(A→D→N). " +
			"∀φ':(A→E→G). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
			"∀t':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))).",
		Hypotheses: []string{
			"«treeTransport»(t,t')",
			"«carrier nodes»(t)",
			"∀W:A. ∀s:D. W∈C.objects ∧ s∈F(W).carrier ⇒ χ(W,φ(W,s))=φ'(Θ.obj(W),θ(W,s))",
		},
		Conclusion: "«coefficient tree transport»( " +
			"    «source coefficient tree»(t),«target coefficient tree»(t'))",
		Abbrev: Abbrev{
			{Name: "source objects", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(τ(w))"},
			{Name: "source paths", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_paths(X,P,U,«source objects»(τ))"},
			{Name: "node objects", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(t(w))"},
			{Name: "carrier nodes", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"∀c:prod(num,num→prod(I,Z)). " +
				"∀ℓ:num. " +
				"    0<ℓ ∧ ℓ≤n+1 ∧ c∈godement_paths(X,P,U,«node objects»(t),ℓ) ⇒ " +
				"    fst(t(c))∈C.objects ∧ snd(snd(t(c)))∈F(fst(t(c))).carrier"},
			{Name: "source coefficient tree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    (fst(t(w)),fst(snd(t(w))),φ(fst(t(w)),snd(snd(t(w)))))"},
			{Name: "target coefficient tree", Text: "λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    (fst(t'(w)),fst(snd(t'(w))),φ'(fst(t'(w)),snd(snd(t'(w)))))"},
			{Name: "coefficient objects", Text: "λt:prod(num,num→prod(I,Z))→prod(A,prod(Z,N)). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(t(w))"},
			{Name: "coefficient tree transport", Text: "λt:prod(num,num→prod(I,Z))→prod(A,prod(Z,N)). " +
				"λt':prod(num,num→prod(I,Z))→prod(A,prod(Z,G)). " +
				"∀p:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤n+1 ∧ p∈godement_paths(X,P,U,«coefficient objects»(t),L) ⇒ " +
				"    t'(«pathImage»(β, μ, U, «coefficient objects»(t), p)) = «nodeImage»(Θ, μ, χ, t, p)"},
		},
	}, func(
		b *Argument,
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Expr[category.FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		_ *Arrow2[A, N, G],
		_ *Arrow2[A, D, N],
		_ *Arrow2[A, E, G],
		_ *Expr[A],
		_ *Expr[Nat],
		_ *Expr[germTree],
		_ *Expr[targetGermTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the original trees transport into each other",
			"all source nodes use carrier sections",
			"the coefficient transport square")
		objects := b.Have(
			"the coefficient map keeps the source object choices",
			"«coefficient objects»(«source coefficient tree»(t))=«source objects»(t)",
			Funext(),
			Simp(Fwd(pairs.Fst)),
			Basic())
		p, L := b.FixAs[liftPath]("p"), b.FixAs[Nat]("L")
		in := b.Assume()
		path := b.Have(
			"the path follows the original source object choices",
			"0<L ∧ L≤n+1 ∧ p∈«source paths»(t,L)",
			By(in, objects))
		raw := b.Have(
			"t' takes the image of p to the image of the node of t there",
			"t'(«pathImage»(β, μ, U, «source objects»(t), p)) = «nodeImage»(Θ, μ, θ, t, p)",
			By(path, h[0].At(p, L)))
		square := b.Have(
			"the two maps commute on the section at this node",
			"χ(fst(t(p)),φ(fst(t(p)),snd(snd(t(p)))))=φ'(Θ.obj(fst(t(p))),θ(fst(t(p)),snd(snd(t(p)))))",
			By(path, h[1].At(p, L), h[2].At(b.TermAs[A]("fst(t(p))"), b.TermAs[D]("snd(snd(t(p)))"))))
		b.Show(
			"keep the transported neighbourhood and lift and apply the coefficient square",
			Simp(Fwd(objects)),
			Simp(Fwd(raw), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(square)),
			Basic())
	}),
})}

// GodementTransportAugmentationTree — the tree of germs of a section s over
// U is carried to the tree of germs of its image θ(U, s): at the image of
// each path, a single lift to U, the second tree has the image of the node
// of the first.
var GodementTransportAugmentationTree = godementTransportAugmentationTreeThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportAugmentationTree",
	Key:  "prop_dde89fec785ad9a4",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀s:D. " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀L:num.",
		Hypotheses: []string{
			"0 < L",
			"L ≤ 0 + 1",
			"p ∈ godement_paths(X, P, U, «unit objects», L)",
		},
		Conclusion: "«image unit tree»(«pathImage»(β, μ, U, «unit objects», p)) = " +
			"«nodeImage»(Θ, μ, θ, «unit tree», p)",
		Abbrev: Abbrev{
			{Name: "unit tree", Text: "λp:prod(num, num → prod(I, Z)). (U, snd(snd(p, 0)), s)"},
			{Name: "unit objects", Text: "λw:prod(num, num → prod(I, Z)). fst(«unit tree»(w))"},
			{Name: "image unit tree", Text: "λq:prod(num, num → prod(I, Z)). " +
				"    (Θ.obj(U), snd(snd(q, 0)), θ(U, s))"},
		},
	}, func(
		b *Argument,
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		_ *Arrow[I, I],
		_ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		_ *Expr[D],
		p *Expr[liftPath],
		L *Expr[Nat],
		positive, height, path Fact,
	) {
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(
				path,
				At(
					godement_trees.GodementPathMembership,
					X,
					P,
					U,
					b.TermAs[Fun[liftPath, A]]("«unit objects»"),
					L,
					p)))
		last := b.Have(
			"the single entry of p is its last, at zero",
			"0 < fst(p) ∧ fst(p) - 1 = 0",
			ByArith(positive, height, length))
		positions := b.Conjuncts(
			last,
			"p has an entry",
			"its last entry is at zero")
		b.Show(
			"the image of the single lift at U, the image of U and the image of s",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(positions[0]), Fwd(positions[1])),
			Basic())
	}),
})}

// GodementTransportCofaceClass — patching the section of the coface of a
// tree at the new node of the first coface, which no class reads, keeps its
// class.
var GodementTransportCofaceClass = godementTransportCofaceClassThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportCofaceClass",
	Key:  "prop_38f9fb09c9bed047",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C':category_ops(A, M). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A. " +
			"∀n j:num. " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Conclusion: "godement_class(R, C', X', P', a', F', res', n + 1, Θ.obj(U), «adjusted coface») = " +
			"godement_class(R, C', X', P', a', F', res', n + 1, Θ.obj(U), «image coface»)",
		Abbrev: Abbrev{
			{Name: "image coface", Text: "godement_coface(Θ.obj(U), j, τ')"},
			{Name: "adjusted coface", Text: "λq:prod(num, num → prod(I, Z)). " +
				"    COND(j = 0 ∧ fst(q) = 1, " +
				"        (fst(«image coface»(q)), fst(snd(«image coface»(q))), θ(U, junk)), " +
				"        «image coface»(q))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C2 *Expr[CategoryOps[A, M]],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		_ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		_ *Expr[A],
		_, _ *Expr[Nat],
		_ *Expr[targetGermTree],
	) {
		same := b.Have(
			"the two agree in the objects and lifts everywhere and in the sections on the leaves",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)).",
				Hypotheses: []string{
					"«nonemptyChain»(q)",
				},
				Conclusion: "fst(«adjusted coface»(q)) = fst(«image coface»(q)) ∧ " +
					"fst(snd(«adjusted coface»(q))) = fst(snd(«image coface»(q))) ∧ " +
					"(fst(q) = n + 1 + 1 ⇒ snd(snd(«adjusted coface»(q))) = snd(snd(«image coface»(q))))",
			},
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("q")
				c.Assume()
				c.Cases(c.Term("j = 0 ∧ fst(q) = 1"))
				c.When(
					"only the section of a node of length one changes, and it is no leaf",
					func(d *Argument, change Fact) {
						inner := d.Have(
							"length one is short of the leaves",
							"fst(q) ≠ n + 1 + 1",
							ByArith(change))
						d.Show(
							"compare the parts the class reads",
							Simp(Fwd(change), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(inner)),
							Basic())
					})
				c.Otherwise(
					"nothing is patched",
					func(d *Argument, unchanged Fact) {
						d.Show(
							"the two agree",
							Simp(Fwd(unchanged)),
							Basic())
					})
			}))
		b.Show(
			"a class reads the sections on the leaves only",
			By(
				same,
				godement_trees.GodementClassIgnoresInteriorPayload.At(
					R,
					C2,
					X2,
					P2,
					a2,
					F2,
					r2,
					b.TermAs[Nat]("n + 1"),
					b.TermAs[A]("Θ.obj(U)"),
					b.TermAs[targetGermTree]("«adjusted coface»"),
					b.TermAs[targetGermTree]("«image coface»"))))
	}),
})}

// GodementTransportNormalizedTree fills the interior section fields with zero without changing the represented class.
var GodementTransportNormalizedTree = godementTransportNormalizedTreeThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportNormalizedTree",
	Key:  "prop_77c26ff21db149ce",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"module_site_presheaf(R,C,F,res)", "t∈godement_trees(C,X,P,F,n,U)"},
		Conclusion: "«normalized tree»(t)∈godement_trees(C,X,P,F,n,U) ∧ " +
			"«normalize class»(«normalized tree»(t))=«normalize class»(t) ∧ " +
			"«carrier nodes»(«normalized tree»(t))",
		Abbrev: Abbrev{
			{Name: "node objects", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    fst(t(p))"},
			{Name: "normalized tree", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λp:prod(num,num→prod(I,Z)). " +
				"    (fst(t(p)),fst(snd(t(p))),COND(fst(p)=n+1,snd(snd(t(p))),F(fst(t(p))).zero))"},
			{Name: "normalize fields", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"∀p:prod(num,num→prod(I,Z)). " +
				"    fst(«normalized tree»(t,p))=fst(t(p)) ∧ " +
				"    fst(snd(«normalized tree»(t,p)))=fst(snd(t(p))) ∧ " +
				"    (fst(p)=n+1 ⇒ snd(snd(«normalized tree»(t,p)))=snd(snd(t(p))))"},
			{Name: "carrier nodes", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"∀p:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤n+1 ∧ p∈godement_paths(X,P,U,«node objects»(t),L) ⇒ " +
				"    fst(t(p))∈C.objects ∧ snd(snd(t(p)))∈F(fst(t(p))).carrier"},
			{Name: "normalize class", Text: "godement_class(R,C,X,P,a,F,res,n,U)"},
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
		t *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the coefficient presheaf",
			"the original tree is valid")
		normalized := b.TermAs[germTree]("«normalized tree»(t)")
		objects := b.Have(
			"normalization preserves the neighbourhood assignment",
			"«node objects»(«normalized tree»(t))=«node objects»(t)",
			Funext(),
			Simp(Fwd(pairs.Fst)),
			Basic())
		fields := b.Have(
			"normalization preserves pointed neighbourhoods and leaf sections",
			"«normalize fields»(t)",
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("p")
				c.Show(
					"project the unchanged coordinates and simplify the full-length section",
					SplitConjAll(
						Case(
							"the neighbourhood is kept",
							Simp(Fwd(pairs.Fst)),
							Basic()),
						Case(
							"the lift is kept",
							Simp(Fwd(pairs.Snd), Fwd(pairs.Fst)),
							Basic()),
						Case(
							"the section at full length is kept",
							Derive(func(d *Argument) {
								full := d.Assume()
								d.Show(
									"read the full-length branch",
									Simp(Fwd(pairs.Snd), Fwd(full)),
									Basic())
							}))))
			}))
		origChecks := b.Have(
			"the original tree obeys the path tests",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, «node objects»(t), L)",
				},
				Conclusion: "fst(t(p)) ∈ C.objects ∧ " +
					"fst(snd(t(p))) ∈ P(fst(snd(p, L - 1)), fst(t(p))) ∧ " +
					"(L = n + 1 ⇒ snd(snd(t(p))) ∈ F(fst(t(p))).carrier)",
			},
			By(h[1], At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, t)))
		carry := b.Have(
			"the new tree has a carrier section at every checked node",
			"«carrier nodes»(«normalized tree»(t))",
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				origPath := c.Have(
					"the normalized path is a path of the original tree",
					"p∈godement_paths(X,P,U,«node objects»(t),L)",
					By(in, objects))
				node := c.Have(
					"this path has the original valid node",
					"fst(t(p))∈C.objects ∧ "+
						"fst(snd(t(p)))∈P(fst(snd(p,L-1)),fst(t(p))) ∧ "+
						"(L=n+1 ⇒ snd(snd(t(p)))∈F(fst(t(p))).carrier)",
					By(in, origPath, origChecks.At(p, L)))
				orig := c.Conjuncts(
					node,
					"the original neighbourhood is an object",
					"the original lift is valid",
					"the original leaf section is valid")
				length := c.Have(
					"the path stores its length",
					"fst(p)=L",
					By(
						origPath,
						At(
							godement_trees.GodementPathMembership,
							X,
							P,
							U,
							c.TermAs[Fun[liftPath, A]]("«node objects»(t)"),
							L,
							p)))
				zero := c.Have(
					"zero belongs to the module over the neighbourhood",
					"F(fst(t(p))).zero∈F(fst(t(p))).carrier",
					Derive(func(d *Argument) {
						on := d.Have(
							"the neighbourhood has a module",
							"module_on(R,F(fst(t(p))))",
							By(orig[0], site.ModulePresheafModule.Read(h[0]).AsFact().At(d.TermAs[A]("fst(t(p))"))))
						d.Show(
							"apply the zero membership law",
							By(group.OneIn.Read(module.AddGroupOn.Read(on))))
					}))
				c.Show(
					"use the original section at full length and zero earlier",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(length)),
					By(orig[0], orig[2], zero))
			}))
		checks := b.Have(
			"all tree membership tests hold on the normalized tree",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, «node objects»(«normalized tree»(t)), L)",
				},
				Conclusion: "fst(«normalized tree»(t, p)) ∈ C.objects ∧ " +
					"fst(snd(«normalized tree»(t, p))) ∈ P(fst(snd(p, L - 1)), fst(«normalized tree»(t, p))) ∧ " +
					"(L = n + 1 ⇒ snd(snd(«normalized tree»(t, p))) ∈ F(fst(«normalized tree»(t, p))).carrier)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				origPath := c.Have(
					"the normalized path is a path of the original tree",
					"p∈godement_paths(X,P,U,«node objects»(t),L)",
					By(in, objects))
				lifts := c.Have(
					"the two trees select the same valid lift",
					"fst(snd(«normalized tree»(t,p)))∈P(fst(snd(p,L-1)),fst(«normalized tree»(t,p)))",
					By(in, origPath, fields.At(p), origChecks.At(p, L)))
				c.Show(
					"combine the lift and module membership conditions",
					By(in, lifts, carry.At(p, L)))
			}))
		valid := b.Have(
			"the normalized tree remains valid",
			"«normalized tree»(t)∈godement_trees(C,X,P,F,n,U)",
			By(checks, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, normalized)))
		agree := b.Have(
			"the trees have the same read fields on padded paths",
			"«agreeAtDegree»(«normalized tree»(t),t)",
			Derive(func(c *Argument) {
				p := c.FixAs[liftPath]("p")
				c.Assume()
				c.Show(
					"use the projection identities at this path",
					By(fields.At(p)))
			}))
		same := b.Have(
			"the normalized tree generates the original class",
			"«normalize class»(«normalized tree»(t))=«normalize class»(t)",
			By(
				agree,
				At(godement_trees.GodementClassIgnoresInteriorPayload, R, C, X, P, a, F, res, n, U, normalized, t)))
		b.Show(
			"record validity, class agreement and all carrier sections",
			By(valid, same, carry))
	}),
})}

// godementTransportRefinementArrow — the images of the legs g of a
// refinement of a tree τ, through objects o with lifts z, are legs of the
// corresponding refinement of a transport τ' of τ: at the image of each
// refined path the image leg runs from the image of the object to the
// object τ' chooses at the pushed image path, carries the image of the lift
// to the lift τ' chooses there, and on a leaf restricts the transported
// section to the image of the restricted section. pull undoes the image map
// on the refined paths.
var godementTransportRefinementArrow = godementTransportRefinementArrowThm{family.Add(registry.ProofEntry{
	Name: "godementTransportRefinementArrow",
	Key:  "prop_f529414f0607eac8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
			"∀o:(prod(num, num → prod(I, Z)) → A). " +
			"∀z:(prod(num, num → prod(I, Z)) → Z). " +
			"∀g:(prod(num, num → prod(I, Z)) → M). " +
			"∀pull:(prod(num, num → prod(I, Z)) → prod(num, num → prod(I, Z))). " +
			"∀p:prod(num, num → prod(I, Z)). " +
			"∀L:num.",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"«sitePoints»",
			"τ ∈ «godementTrees»(n, U)",
			"«treeTransport»(τ, τ')",
			"∀q:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ n + 1 ∧ q ∈ godement_paths(X, P, U, o, K) ⇒ «arrow conditions»(q)",
			"∀q:prod(num, num → prod(I, Z)). ∀K:num. " +
				"    0 < K ∧ K ≤ n + 1 ∧ q ∈ godement_paths(X, P, U, o, K) ⇒ pull(«pathImage»(β, μ, U, o, q)) = q",
			"module_site_presheaf(R, C, F, res)",
			"0 < L",
			"L ≤ n + 1",
			"p ∈ godement_paths(X, P, U, o, L)",
		},
		Conclusion: "Θ.map(g(p)) ∈ C'.morphisms ∧ " +
			"C'.source(Θ.map(g(p))) = Θ.obj(o(p)) ∧ " +
			"C'.target(Θ.map(g(p))) = fst(τ'(«new result path»(«pathImage»(β, μ, U, o, p)))) ∧ " +
			"a'(β(«last index»(p)), Θ.map(g(p)), μ(«last index»(p), o(p), z(p))) = " +
			"fst(snd(τ'(«new result path»(«pathImage»(β, μ, U, o, p))))) ∧ " +
			"(L = n + 1 ⇒ " +
			"    res(g(p), snd(snd(τ(godement_chain_push(a, g, p))))) ∈ F(o(p)).carrier ∧ " +
			"    res'(Θ.map(g(p)), snd(snd(τ'(«new result path»(«pathImage»(β, μ, U, o, p)))))) = " +
			"    θ(o(p), res(g(p), snd(snd(τ(godement_chain_push(a, g, p)))))))",
		Abbrev: Abbrev{
			{Name: "new result path", Text: "λq:prod(num, num → prod(I, Z)). " +
				"    godement_chain_push(a', λr:prod(num, num → prod(I, Z)). Θ.map(g(pull(r))), q)"},
			{Name: "last index", Text: "λq:prod(num, num → prod(I, Z)). fst(snd(q, fst(q) - 1))"},
			{Name: "arrow conditions", Text: "λq:prod(num, num → prod(I, Z)). " +
				"    o(q) ∈ C.objects ∧ " +
				"    z(q) ∈ P(«last index»(q), o(q)) ∧ " +
				"    g(q) ∈ C.morphisms ∧ " +
				"    C.source(g(q)) = o(q) ∧ " +
				"    C.target(g(q)) = fst(τ(godement_chain_push(a, g, q))) ∧ " +
				"    a(«last index»(q), g(q), z(q)) = fst(snd(τ(godement_chain_push(a, g, q))))"},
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
		C2 *Expr[CategoryOps[A, M]],
		_ *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, E]],
		_ *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		_ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		τ *Expr[germTree],
		_ *Expr[targetGermTree],
		o *Arrow[liftPath, A],
		_ *Arrow[liftPath, Z],
		g *Arrow[liftPath, M],
		_ *Arrow[liftPath, liftPath],
		p *Expr[liftPath],
		L *Expr[Nat],
		siteTransport, transport, points, tree, transported, arrows, inverse, presheaf, positive, height, path Fact,
	) {
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(
				site_isomorphism.SiteTransportSites.Read(siteTransport)))
		natural := site_isomorphism.SiteTransportNatural.Read(siteTransport)
		pointNatural := Read(site_isomorphism.SitePointsTransportNatural, transport)
		copresheaves := b.Have(
			"the points are copresheaves",
			"∀i:I. i ∈ X ⇒ site_copresheaf(C, P(i), a(i))",
			Derive(func(c *Argument) {
				c.FixAs[I]("i")
				point := c.Have(
					"the index names a point of the site",
					"site_point(C, J, P(i), a(i))",
					By(c.Assume(), points))
				c.Show(
					"its lifts are a copresheaf",
					By(site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point))))
			}))
		source := b.Conjuncts(
			b.Simplified(GroupPremises(positive, height, path, arrows.At(p, L))),
			"the object is one of C",
			"the lift is a lift of the last point to it",
			"the leg is a morphism of C",
			"it starts at the object",
			"it ends at the object τ chooses at the pushed path",
			"it carries the lift to the lift τ chooses there")
		stored := b.Have(
			"p has length L",
			"fst(p) = L",
			By(path, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		inside := b.Have(
			"the last entry is an entry of p",
			"fst(p) - 1 < L",
			ByArith(positive, stored))
		index := b.Have(
			"the last index is in X",
			"«last index»(p) ∈ X",
			By(path, inside, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		oTau := b.TermAs[Fun[liftPath, A]]("λw:prod(num, num → prod(I, Z)). fst(τ(w))")
		legs := b.Have(
			"below L every refined path has a leg from its object to the object τ chooses at its push",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)). ∀k:num.",
				Hypotheses: []string{
					"0 < k",
					"k < L",
					"q ∈ godement_paths(X, P, U, o, k)",
				},
				Conclusion: "g(q) ∈ C.morphisms ∧ " +
					"C.source(g(q)) = o(q) ∧ " +
					"C.target(g(q)) = fst(τ(godement_chain_push(a, g, q)))",
			},
			Derive(func(c *Argument) {
				q, k := c.FixAs[liftPath]("q"), c.FixAs[Nat]("k")
				short := c.Assume()
				bounds := c.Have(
					"k is at most the height",
					"k ≤ n + 1",
					ByArith(short, height))
				c.Show(
					"read the leg off the refinement",
					By(short, bounds, arrows.At(q, k)))
			}))
		pushed := b.Have(
			"the pushed path is a path of τ",
			"godement_chain_push(a, g, p) ∈ "+
				"godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), L)",
			By(path, copresheaves, legs, At(godementPushedPathValid, C, X, P, a, U, o, oTau, g, L, p)))
		commutes := b.Have(
			"every later entry of p is pushed along a leg from its object, whose image is the image leg",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"0 < j",
					"j < fst(p)",
				},
				Conclusion: "fst(snd(p, j)) ∈ X ∧ " +
					"g(godement_chain_prefix(p, j)) ∈ C.morphisms ∧ " +
					"C.source(g(godement_chain_prefix(p, j))) = o(godement_chain_prefix(p, j)) ∧ " +
					"fst(τ(godement_chain_prefix(godement_chain_push(a, g, p), j))) = " +
					"C.target(g(godement_chain_prefix(p, j))) ∧ " +
					"snd(snd(p, j)) ∈ P(fst(snd(p, j)), o(godement_chain_prefix(p, j))) ∧ " +
					"Θ.map(g(pull(godement_chain_prefix(«pathImage»(β, μ, U, o, p), j)))) = " +
					"Θ.map(g(godement_chain_prefix(p, j)))",
			},
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				bounds := c.Have(
					"the prefix at j is a refined path of positive length below L",
					"0 < j ∧ j < L ∧ j ≤ L ∧ j ≤ n + 1 ∧ j ≤ fst(p) ∧ j ≠ 0",
					ByArith(c.Assume(), stored, height))
				prefix := c.TermAs[liftPath]("godement_chain_prefix(p, j)")
				shorter := c.Have(
					"the prefix is a refined path of length j",
					"godement_chain_prefix(p, j) ∈ godement_paths(X, P, U, o, j)",
					By(path, bounds, At(godement_trees.GodementPrefixIsPath, X, P, U, o, L, p, j)))
				leg := c.Have(
					"the leg at the prefix runs from its object to the object τ chooses at its push",
					"g(godement_chain_prefix(p, j)) ∈ C.morphisms ∧ "+
						"C.source(g(godement_chain_prefix(p, j))) = o(godement_chain_prefix(p, j)) ∧ "+
						"C.target(g(godement_chain_prefix(p, j))) = "+
						"fst(τ(godement_chain_push(a, g, godement_chain_prefix(p, j))))",
					By(bounds, shorter, legs.At(prefix, j)))
				pushPrefix := c.Have(
					"pushing commutes with the prefix",
					"godement_chain_prefix(godement_chain_push(a, g, p), j) = "+
						"godement_chain_push(a, g, godement_chain_prefix(p, j))",
					By(bounds, At(godementPrefixPush, a, g, p, j)))
				entry := c.Have(
					"the entry at j lifts a point of X to the object at its prefix",
					"fst(snd(p, j)) ∈ X ∧ snd(snd(p, j)) ∈ P(fst(snd(p, j)), o(godement_chain_prefix(p, j)))",
					By(bounds, path, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				imagePrefix := c.Have(
					"the prefix of the image is the image of the prefix",
					"godement_chain_prefix(«pathImage»(β, μ, U, o, p), j) = "+
						"«pathImage»(β, μ, U, o, godement_chain_prefix(p, j))",
					By(bounds, At(godementPathTransportPrefix, β, μ, U, o, p, j)))
				back := c.Have(
					"pull undoes the image of the prefix",
					"pull(«pathImage»(β, μ, U, o, godement_chain_prefix(p, j))) = godement_chain_prefix(p, j)",
					By(bounds, shorter, inverse.At(prefix, j)))
				c.Show(
					"collect the entry, the leg and its image",
					By(entry, leg, pushPrefix, imagePrefix, back))
			}))
		pushMap := b.Have(
			"pushing the image path along the image legs gives the image of the pushed path",
			"«new result path»(«pathImage»(β, μ, U, o, p)) = "+
				"«pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), godement_chain_push(a, g, p))",
			By(
				transport,
				commutes,
				At(
					godementTransportPush,
					C,
					X,
					P,
					a,
					X2,
					P2,
					a2,
					Θ,
					β,
					μ,
					U,
					o,
					oTau,
					g,
					b.TermAs[Fun[liftPath, M]]("λr:prod(num, num → prod(I, Z)). Θ.map(g(pull(r)))"),
					p)))
		pushedLength := b.Have(
			"the pushed path has the length of p",
			"fst(godement_chain_push(a, g, p)) = fst(p)",
			Simp(Fwd(godement_trees.GodementChainPushDef), Fwd(pairs.Fst)),
			Basic())
		pushedIndex := b.Have(
			"pushing keeps the last index",
			"«last index»(godement_chain_push(a, g, p)) = «last index»(p)",
			Derive(func(c *Argument) {
				last := c.Have(
					"the last entry is an entry of p",
					"fst(p) - 1 < fst(p)",
					ByArith(positive, stored))
				c.Cases(c.Term("fst(p) - 1 = 0"))
				c.When(
					"the last entry is the first, which is not pushed",
					func(d *Argument, zero Fact) {
						at := d.Have(
							"the first entry is active",
							"0 < fst(p)",
							ByArith(last, zero))
						d.Show(
							"both read the first index",
							Simp(
								Fwd(pushedLength),
								Fwd(godement_trees.GodementChainPushDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(last),
								Fwd(zero),
								Fwd(at)),
							Basic())
					})
				c.Otherwise(
					"a pushed entry keeps its index",
					func(d *Argument, later Fact) {
						swapped := d.Have(
							"zero is not the last position",
							"0 ≠ fst(p) - 1",
							ByArith(later))
						d.Show(
							"read the index of the pushed entry",
							Simp(
								Fwd(pushedLength),
								Fwd(godement_trees.GodementChainPushDef),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd),
								Fwd(last),
								Fwd(later),
								Fwd(swapped)),
							Basic())
					})
			}))
		t := b.TermAs[liftPath]("godement_chain_push(a, g, p)")
		node := b.Have(
			"τ' takes the pushed image path to the image of the node τ takes at the pushed path",
			"τ'(«new result path»(«pathImage»(β, μ, U, o, p))) = "+
				"(Θ.obj(fst(τ(godement_chain_push(a, g, p)))), "+
				"    μ(«last index»(p), "+
				"        fst(τ(godement_chain_push(a, g, p))), "+
				"        fst(snd(τ(godement_chain_push(a, g, p))))), "+
				"    θ(fst(τ(godement_chain_push(a, g, p))), snd(snd(τ(godement_chain_push(a, g, p))))))",
			Simp(Fwd(pushMap)),
			By(positive, height, pushed, pushedIndex, pushedLength, transported.At(t, L)))
		f := b.TermAs[M]("g(p)")
		edges := b.Have(
			"the image leg runs from the image of the object to the image of the object τ chooses",
			"Θ.map(g(p)) ∈ C'.morphisms ∧ "+
				"C'.source(Θ.map(g(p))) = Θ.obj(o(p)) ∧ "+
				"C'.target(Θ.map(g(p))) = Θ.obj(fst(τ(godement_chain_push(a, g, p))))",
			By(Normalized, source[2], source[3], source[4], functor, category.FunctorDef.At(C, C2, Θ)))
		compatible := b.Have(
			"the image leg carries the image of the lift to the image of the lift τ chooses",
			"a'(β(«last index»(p)), Θ.map(g(p)), μ(«last index»(p), o(p), z(p))) = "+
				"μ(«last index»(p), "+
				"    fst(τ(godement_chain_push(a, g, p))), "+
				"    fst(snd(τ(godement_chain_push(a, g, p)))))",
			By(
				index,
				source[1],
				source[2],
				source[3],
				source[4],
				source[5],
				pointNatural.At(b.TermAs[I]("«last index»(p)"), f, b.TermAs[Z]("z(p)"))))
		leaf := b.Have(
			"on a leaf τ has a section over the end of the leg",
			"L = n + 1 ⇒ snd(snd(τ(godement_chain_push(a, g, p)))) ∈ F(C.target(g(p))).carrier",
			Simp(Fwd(source[4])),
			By(positive, height, pushed, tree, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
		linear := b.Have(
			"restriction along the leg is linear",
			"module_homomorphism(R, F(C.target(g(p))), F(o(p)), res(g(p)))",
			By(
				Normalized,
				source[2],
				source[3],
				site.ModulePresheafLinear.Read(presheaf).AsFact().At(b.TermAs[M]("g(p)"))))
		carrier := b.Have(
			"on a leaf the section restricts to a section over the object",
			"L = n + 1 ⇒ res(g(p), snd(snd(τ(godement_chain_push(a, g, p))))) ∈ F(o(p)).carrier",
			By(
				leaf,
				module_homomorphism.HomIn.Read(linear).AsFact().At(
					b.TermAs[D]("snd(snd(τ(godement_chain_push(a, g, p))))"))))
		commutation := b.Have(
			"on a leaf restricting the transported section is transporting the restricted section",
			Statement{
				Hypotheses: []string{
					"L = n + 1",
				},
				Conclusion: "res'(Θ.map(g(p)), " +
					"    θ(fst(τ(godement_chain_push(a, g, p))), snd(snd(τ(godement_chain_push(a, g, p)))))) = " +
					"θ(o(p), res(g(p), snd(snd(τ(godement_chain_push(a, g, p))))))",
			},
			Derive(func(c *Argument) {
				on := c.Assume()
				section := c.TermAs[D]("snd(snd(τ(godement_chain_push(a, g, p))))")
				guard := c.Have(
					"the section lies over the end of the leg",
					"snd(snd(τ(godement_chain_push(a, g, p)))) ∈ F(C.target(g(p))).carrier",
					By(on, leaf))
				law := c.Simplified(GroupPremises(source[2], guard, natural.AsFact().At(f, section)))
				c.Show(
					"the site transport commutes with restriction",
					By(source[3], source[4], law))
			}))
		b.Show(
			"read the image leg at the transported node",
			Simp(Fwd(node), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(edges, compatible, carrier, commutation))
	}),
})}

// GodementTransportCombination — transport preserves combinations of trees:
// if ρ is the combination u·σ + v·τ, the transport ρ' of ρ is the
// combination of the transports σ' and τ'. The common refinement w of the
// source combination is carried over: at the image of a refined path the
// image of its object, the image of its lift, and the images of its three
// legs.
var GodementTransportCombination = godementTransportCombinationThm{family.Add(registry.ProofEntry{
	Name: "GodementTransportCombination",
	Key:  "prop_744a5c5a98b80842",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I → A → set(Z)). " +
			"∀a':(I → M → Z → Z). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀u v:B. " +
			"∀σ τ ρ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀σ' τ' ρ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"U ∈ C.objects",
			"u ∈ R.carrier",
			"v ∈ R.carrier",
			"σ ∈ «godementTrees»(n, U)",
			"τ ∈ «godementTrees»(n, U)",
			"ρ ∈ «godementTrees»(n, U)",
			"«treeTransport»(σ, σ')",
			"«treeTransport»(τ, τ')",
			"«treeTransport»(ρ, ρ')",
			"godement_combination(C, X, P, a, F, res, n, U, u, σ, v, τ, ρ)",
		},
		Conclusion: "godement_combination(C', X', P', a', F', res', n, Θ.obj(U), u, σ', v, τ', ρ')",
		Abbrev: Abbrev{
			{Name: "wObject", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(w)"},
			{Name: "wLift", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(w))"},
			{Name: "wLeft", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(w)))"},
			{Name: "wRight", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    fst(snd(snd(snd(w))))"},
			{Name: "wResult", Text: "λw:prod((prod(num,num→prod(I,Z))→A),prod( " +
				"            (prod(num,num→prod(I,Z))→Z),prod((prod(num,num→prod(I,Z))→M),prod( " +
				"                    (prod(num,num→prod(I,Z))→M),(prod(num,num→prod(I,Z))→M))))). " +
				"    snd(snd(snd(snd(w))))"},
			{Name: "refinementChecks", Text: "λm:num. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"λL:num. " +
				"    «wObject»(w,c) ∈ C.objects ∧ " +
				"    «wLift»(w,c) ∈ P(fst(snd(c, L - 1)), «wObject»(w,c)) ∧ " +
				"    «wLeft»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wLeft»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wLeft»(w,c)) = fst(s'(godement_chain_push(a, «wLeft»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wLeft»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(s'(godement_chain_push(a, «wLeft»(w), c)))) ∧ " +
				"    «wRight»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wRight»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wRight»(w,c)) = fst(t'(godement_chain_push(a, «wRight»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wRight»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(t'(godement_chain_push(a, «wRight»(w), c)))) ∧ " +
				"    «wResult»(w,c) ∈ C.morphisms ∧ " +
				"    C.source(«wResult»(w,c)) = «wObject»(w,c) ∧ " +
				"    C.target(«wResult»(w,c)) = fst(r'(godement_chain_push(a, «wResult»(w), c))) ∧ " +
				"    a(fst(snd(c, L - 1)), «wResult»(w,c), «wLift»(w,c)) = " +
				"    fst(snd(r'(godement_chain_push(a, «wResult»(w), c)))) ∧ " +
				"    (L = m + 1 ⇒ " +
				"        res(«wResult»(w,c), snd(snd(r'(godement_chain_push(a, «wResult»(w), c))))) = " +
				"        F(«wObject»(w,c)).add(F(«wObject»(w,c)).smul(u, " +
				"                res(«wLeft»(w,c), snd(snd(s'(godement_chain_push(a, «wLeft»(w), c)))))), " +
				"            F(«wObject»(w,c)).smul(v, " +
				"                res(«wRight»(w,c), snd(snd(t'(godement_chain_push(a, «wRight»(w), c))))))))"},
			{Name: "validRefinement", Text: "λm:num. " +
				"λV:A. " +
				"λs':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λt':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λr':(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( " +
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( " +
				"                        prod(num,num→prod(I,Z))→M))))). " +
				"∀c:prod(num,num→prod(I,Z)). " +
				"∀L:num. " +
				"    0<L ∧ L≤m+1 ∧ c∈godement_paths(X,P,V,«wObject»(w),L) ⇒ «refinementChecks»(m,s',t',r',w,c,L)"},
			{Name: "last index", Text: "λp:prod(num, num → prod(I, Z)). fst(snd(p, fst(p) - 1))"},
			{Name: "image object", Text: "λw:prod((prod(num, num → prod(I, Z)) → A), " +
				"        prod((prod(num, num → prod(I, Z)) → Z), " +
				"            prod((prod(num, num → prod(I, Z)) → M), " +
				"                prod((prod(num, num → prod(I, Z)) → M), (prod(num, num → prod(I, Z)) → M))))). " +
				"λpull:(prod(num, num → prod(I, Z)) → prod(num, num → prod(I, Z))). " +
				"λq:prod(num, num → prod(I, Z)). " +
				"    Θ.obj(«wObject»(w, pull(q)))"},
			{Name: "image lift", Text: "λw:prod((prod(num, num → prod(I, Z)) → A), " +
				"        prod((prod(num, num → prod(I, Z)) → Z), " +
				"            prod((prod(num, num → prod(I, Z)) → M), " +
				"                prod((prod(num, num → prod(I, Z)) → M), (prod(num, num → prod(I, Z)) → M))))). " +
				"λpull:(prod(num, num → prod(I, Z)) → prod(num, num → prod(I, Z))). " +
				"λq:prod(num, num → prod(I, Z)). " +
				"    μ(«last index»(pull(q)), «wObject»(w, pull(q)), «wLift»(w, pull(q)))"},
			{Name: "image leg", Text: "λpull:(prod(num, num → prod(I, Z)) → prod(num, num → prod(I, Z))). " +
				"λg:(prod(num, num → prod(I, Z)) → M). " +
				"λq:prod(num, num → prod(I, Z)). " +
				"    Θ.map(g(pull(q)))"},
			{Name: "leg data", Text: "λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λw:prod((prod(num, num → prod(I, Z)) → A), " +
				"        prod((prod(num, num → prod(I, Z)) → Z), " +
				"            prod((prod(num, num → prod(I, Z)) → M), " +
				"                prod((prod(num, num → prod(I, Z)) → M), (prod(num, num → prod(I, Z)) → M))))). " +
				"λg:(prod(num, num → prod(I, Z)) → M). " +
				"λp:prod(num, num → prod(I, Z)). " +
				"    «wObject»(w, p) ∈ C.objects ∧ " +
				"    «wLift»(w, p) ∈ P(«last index»(p), «wObject»(w, p)) ∧ " +
				"    g(p) ∈ C.morphisms ∧ " +
				"    C.source(g(p)) = «wObject»(w, p) ∧ " +
				"    C.target(g(p)) = fst(t(godement_chain_push(a, g, p))) ∧ " +
				"    a(«last index»(p), g(p), «wLift»(w, p)) = fst(snd(t(godement_chain_push(a, g, p))))"},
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
		C2 *Expr[CategoryOps[A, M]],
		J2 *Arrow2[A, Set[M], Bool],
		X2 *Expr[Set[I]],
		P2 *Expr[Fun3[I, A, Z, Bool]],
		a2 *Expr[Fun3[I, M, Z, Z]],
		F2 *Arrow[A, ModuleOps[B, E]],
		r2 *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		u, v *Expr[B],
		σ, τ, ρ *Expr[germTree],
		σ2, τ2, ρ2 *Expr[targetGermTree],
		siteTransport, transport, points, presheaf, root, left, right Fact,
		σTree, τTree, ρTree, σImage, τImage, ρImage, combination Fact,
	) {
		objectsOnto := category.IsomorphismOfCategoriesObjectsOnto.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(
				site_isomorphism.SiteTransportSites.Read(siteTransport)))
		sections := site_isomorphism.SiteTransportSections.Read(siteTransport)
		lifts := Read(site_isomorphism.SitePointsTransportLifts, transport)
		_, valid := b.ObtainAs[refinementChoice](
			"a common refinement w of the source combination",
			"∃w:prod((prod(num,num→prod(I,Z))→A),prod((prod(num,num→prod(I,Z))→Z),prod( "+
				"                (prod(num,num→prod(I,Z))→M),prod((prod(num,num→prod(I,Z))→M),( "+
				"                        prod(num,num→prod(I,Z))→M))))). "+
				"    «validRefinement»(n,U,σ,τ,ρ,w)",
			By(
				combination,
				At(godement_trees.GodementCombinationWitness, C, X, P, a, F, res, n, U, u, v, σ, τ, ρ)))
		o := b.TermAs[Fun[liftPath, A]]("«wObject»(w)")
		z := b.TermAs[Fun[liftPath, Z]]("«wLift»(w)")
		height := b.TermAs[Nat]("n + 1")
		objects := b.Have(
			"w chooses an object of C at every refined path",
			Statement{
				Binders: "∀q:prod(num, num → prod(I, Z)). ∀K:num.",
				Hypotheses: []string{
					"0 < K",
					"K ≤ n + 1",
					"q ∈ godement_paths(X, P, U, «wObject»(w), K)",
				},
				Conclusion: "«wObject»(w, q) ∈ C.objects",
			},
			Derive(func(c *Argument) {
				q, K := c.FixAs[liftPath]("q"), c.FixAs[Nat]("K")
				c.Show(
					"the first refinement check",
					By(c.Assume(), valid.At(q, K)))
			}))
		injective := b.Have(
			"the image map is one-to-one on the refined paths",
			"injective_on({p:prod(num, num → prod(I, Z)) | "+
				"        0 < fst(p) ∧ fst(p) ≤ n + 1 ∧ p ∈ godement_paths(X, P, U, «wObject»(w), fst(p))}, "+
				"    λp:prod(num, num → prod(I, Z)). «pathImage»(β, μ, U, «wObject»(w), p))",
			By(
				transport,
				root,
				objects,
				At(godementPathTransportInjective, C, X, P, a, X2, P2, a2, Θ, β, μ, U, o, height)))
		pull, back := b.ObtainAs[Fun[liftPath, liftPath]](
			"a left inverse pull of the image map on the refined paths",
			"∃pull:(prod(num, num → prod(I, Z)) → prod(num, num → prod(I, Z))). "+
				"∀p:prod(num, num → prod(I, Z)). "+
				"∀L:num. "+
				"    0 < L ∧ L ≤ n + 1 ∧ p ∈ godement_paths(X, P, U, «wObject»(w), L) ⇒ "+
				"    pull(«pathImage»(β, μ, U, «wObject»(w), p)) = p",
			Derive(func(c *Argument) {
				domain := c.TermAs[Set[liftPath]]("{p:prod(num, num → prod(I, Z)) | " +
					"    0 < fst(p) ∧ fst(p) ≤ n + 1 ∧ p ∈ godement_paths(X, P, U, «wObject»(w), fst(p))}")
				image := c.TermAs[Fun[liftPath, liftPath]](
					"λp:prod(num, num → prod(I, Z)). «pathImage»(β, μ, U, «wObject»(w), p)")
				c.Take(c.TermAs[Fun[liftPath, liftPath]]("inverse_on({p:prod(num, num → prod(I, Z)) | " +
					"        0 < fst(p) ∧ fst(p) ≤ n + 1 ∧ p ∈ godement_paths(X, P, U, «wObject»(w), fst(p))}, " +
					"    λp:prod(num, num → prod(I, Z)). «pathImage»(β, μ, U, «wObject»(w), p))"))
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(in, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				member := c.Have(
					"p is a refined path of positive length at most n + 1",
					"p ∈ "+
						"{p:prod(num, num → prod(I, Z)) | "+
						"    0 < fst(p) ∧ fst(p) ≤ n + 1 ∧ p ∈ godement_paths(X, P, U, «wObject»(w), fst(p))}",
					BySets(in, length))
				c.Show(
					"the inverse undoes a one-to-one map",
					By(member, injective, functions.InverseOnLeft.At(domain, image, p)))
			}))
		images := b.TermAs[Fun[liftPath, A]]("«image object»(w, pull)")
		compatible := b.Have(
			"at the image of a refined path the image object is the image of the refined object",
			Statement{
				Binders: "∀r:prod(num, num → prod(I, Z)). ∀K:num.",
				Hypotheses: []string{
					"0 < K",
					"K ≤ n + 1",
					"r ∈ godement_paths(X, P, U, «wObject»(w), K)",
				},
				Conclusion: "«wObject»(w, r) ∈ C.objects ∧ " +
					"«image object»(w, pull, «pathImage»(β, μ, U, «wObject»(w), r)) = Θ.obj(«wObject»(w, r))",
			},
			Derive(func(c *Argument) {
				r, K := c.FixAs[liftPath]("r"), c.FixAs[Nat]("K")
				in := c.Assume()
				c.Show(
					"pull returns the refined path before its object is read",
					By(in, objects.At(r, K), back.At(r, K)))
			}))
		leftLaw := b.Have(
			"the left leg of w is a refinement leg of σ",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, «wObject»(w), L)",
				},
				Conclusion: "«leg data»(σ, w, «wLeft»(w), p)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(in, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				c.Show(
					"the checks of the left leg",
					Simp(Fwd(length)),
					By(in, valid.At(p, L)))
			}))
		rightLaw := b.Have(
			"the right leg of w is a refinement leg of τ",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, «wObject»(w), L)",
				},
				Conclusion: "«leg data»(τ, w, «wRight»(w), p)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(in, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				c.Show(
					"the checks of the right leg",
					Simp(Fwd(length)),
					By(in, valid.At(p, L)))
			}))
		resultLaw := b.Have(
			"the result leg of w is a refinement leg of ρ",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, «wObject»(w), L)",
				},
				Conclusion: "«leg data»(ρ, w, «wResult»(w), p)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Assume()
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(in, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				c.Show(
					"the checks of the result leg",
					Simp(Fwd(length)),
					By(in, valid.At(p, L)))
			}))
		gLeft := b.TermAs[Fun[liftPath, M]]("«wLeft»(w)")
		gRight := b.TermAs[Fun[liftPath, M]]("«wRight»(w)")
		gResult := b.TermAs[Fun[liftPath, M]]("«wResult»(w)")
		b.Do(Unfold(godement_trees.GodementCombinationDef))
		b.Take(images)
		b.Take(b.TermAs[Fun[liftPath, Z]]("«image lift»(w, pull)"))
		b.Take(b.TermAs[Fun[liftPath, M]]("«image leg»(pull, «wLeft»(w))"))
		b.Take(b.TermAs[Fun[liftPath, M]]("«image leg»(pull, «wRight»(w))"))
		b.Take(b.TermAs[Fun[liftPath, M]]("«image leg»(pull, «wResult»(w))"))
		q, L := b.FixAs[liftPath]("q"), b.FixAs[Nat]("L")
		in := b.Conjuncts(
			b.Assume(),
			"L is positive",
			"L is at most n + 1",
			"q is a path through the image objects")
		p, pre := b.ObtainAs[liftPath](
			"q is the image of a refined path p",
			"∃p:prod(num, num → prod(I, Z)). "+
				"    p ∈ godement_paths(X, P, U, «wObject»(w), L) ∧ «pathImage»(β, μ, U, «wObject»(w), p) = q",
			By(
				transport,
				root,
				compatible,
				in[1],
				in[2],
				At(godementPathTransportOnto, C, X, P, a, X2, P2, a2, Θ, β, μ, U, o, images, height, L, q)))
		match := b.Conjuncts(
			pre,
			"p is a refined path",
			"its image is q")
		recovered := b.Have(
			"pull carries q back to p",
			"pull(q) = p",
			By(Normalized, in[0], in[1], match[0], match[1], back.At(p, L)))
		checks := b.Conjuncts(
			b.Simplified(GroupPremises(in[0], in[1], match[0], valid.At(p, L))),
			"the object of w",
			"the lift of w",
			"the left leg",
			"it starts at the object",
			"it ends at the object σ chooses",
			"it carries the lift to the lift σ chooses",
			"the right leg",
			"it starts at the object",
			"it ends at the object τ chooses",
			"it carries the lift to the lift τ chooses",
			"the result leg",
			"it starts at the object",
			"it ends at the object ρ chooses",
			"it carries the lift to the lift ρ chooses",
			"the leaf equation")
		length := b.Have(
			"p has length L",
			"fst(p) = L",
			By(match[0], At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		active := b.Have(
			"the last entry is active",
			"L - 1 < L",
			ByArith(in[0]))
		lastIndex := b.Have(
			"q ends at the image of the last index of p",
			"fst(snd(q, L - 1)) = β(«last index»(p))",
			Simp(Rev(match[1]), Fwd(pairs.Snd), Fwd(pairs.Fst), Fwd(length), Fwd(active)),
			Basic())
		i := b.TermAs[I]("«last index»(p)")
		W := b.TermAs[A]("«wObject»(w, p)")
		lift := b.TermAs[Z]("«wLift»(w, p)")
		index := b.Have(
			"the last index of p is in X",
			"«last index»(p) ∈ X",
			Simp(Fwd(length)),
			By(match[0], active, At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
		imageObject := b.Have(
			"the image of the object is an object of C'",
			"Θ.obj(«wObject»(w, p)) ∈ C'.objects",
			By(
				Normalized,
				checks[0],
				objectsOnto,
				set_image.FunInImage.At(b.TermAs[Fun[A, A]]("Θ.obj"), b.TermAs[Set[A]]("C.objects"), W)))
		imageLift := b.Have(
			"the image of the lift is a lift of the image index to the image of the object",
			"μ(«last index»(p), «wObject»(w, p), «wLift»(w, p)) ∈ "+
				"P'(β(«last index»(p)), Θ.obj(«wObject»(w, p)))",
			By(
				checks[0],
				checks[1],
				index,
				length,
				lifts.At(i, W),
				set_image.FunInImage.At(
					b.TermAs[Fun[Z, Z]]("μ(«last index»(p), «wObject»(w, p))"),
					b.TermAs[Set[Z]]("P(«last index»(p), «wObject»(w, p))"),
					lift)))
		legAt := func(
			tree, image, law Fact,
			t *Expr[germTree],
			t2 *Expr[targetGermTree],
			g *Expr[Fun[liftPath, M]],
		) Fact {
			return b.Simplified(GroupPremises(
				siteTransport,
				transport,
				points,
				tree,
				image,
				law,
				back,
				presheaf,
				in[0],
				in[1],
				match[0],
				At(
					godementTransportRefinementArrow,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					C2,
					J2,
					X2,
					P2,
					a2,
					F2,
					r2,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					t,
					t2,
					o,
					z,
					g,
					pull,
					p,
					L)))
		}
		leftLeg := legAt(σTree, σImage, leftLaw, σ, σ2, gLeft)
		rightLeg := legAt(τTree, τImage, rightLaw, τ, τ2, gRight)
		resultLeg := legAt(ρTree, ρImage, resultLaw, ρ, ρ2, gResult)
		linear := b.Have(
			"θ at the object is linear",
			"module_homomorphism(R, F(«wObject»(w, p)), F'(Θ.obj(«wObject»(w, p))), θ(«wObject»(w, p)))",
			By(
				checks[0],
				sections.AsFact().At(W),
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					F.Apply(W),
					F2.Apply(b.TermAs[A]("Θ.obj(«wObject»(w, p))")),
					b.TermAs[Fun[D, E]]("θ(«wObject»(w, p))"))))
		combined := b.Have(
			"on a leaf the image legs restrict the transported sections to the combination of the images",
			Statement{
				Hypotheses: []string{
					"L = n + 1",
				},
				Conclusion: "res'(Θ.map(«wResult»(w, p)), " +
					"    snd(snd(ρ'(godement_chain_push(a', «image leg»(pull, «wResult»(w)), q))))) = " +
					"F'(Θ.obj(«wObject»(w, p))).add(F'(Θ.obj(«wObject»(w, p))).smul(u, " +
					"        res'(Θ.map(«wLeft»(w, p)), " +
					"            snd(snd(σ'(godement_chain_push(a', «image leg»(pull, «wLeft»(w)), q)))))), " +
					"    F'(Θ.obj(«wObject»(w, p))).smul(v, " +
					"        res'(Θ.map(«wRight»(w, p)), " +
					"            snd(snd(τ'(godement_chain_push(a', «image leg»(pull, «wRight»(w)), q)))))))",
			},
			Derive(func(c *Argument) {
				leaf := c.Assume()
				sσ := c.TermAs[D]("res(«wLeft»(w, p), snd(snd(σ(godement_chain_push(a, «wLeft»(w), p)))))")
				sτ := c.TermAs[D]("res(«wRight»(w, p), snd(snd(τ(godement_chain_push(a, «wRight»(w), p)))))")
				memberσ := c.Have(
					"the restricted section of σ lies over the object",
					"res(«wLeft»(w, p), snd(snd(σ(godement_chain_push(a, «wLeft»(w), p))))) ∈ "+
						"F(«wObject»(w, p)).carrier",
					By(leaf, leftLeg))
				memberτ := c.Have(
					"the restricted section of τ lies over the object",
					"res(«wRight»(w, p), snd(snd(τ(godement_chain_push(a, «wRight»(w), p))))) ∈ "+
						"F(«wObject»(w, p)).carrier",
					By(leaf, rightLeg))
				imageσ := c.Have(
					"the image leg of σ restricts its transport to the image of the restricted section",
					"res'(Θ.map(«wLeft»(w, p)), "+
						"    snd(snd(σ'(godement_chain_push(a', «image leg»(pull, «wLeft»(w)), q))))) = "+
						"θ(«wObject»(w, p), res(«wLeft»(w, p), snd(snd(σ(godement_chain_push(a, «wLeft»(w), p))))))",
					Simp(Fwd(recovered), Rev(match[1])),
					By(leaf, leftLeg))
				imageτ := c.Have(
					"the image leg of τ restricts its transport to the image of the restricted section",
					"res'(Θ.map(«wRight»(w, p)), "+
						"    snd(snd(τ'(godement_chain_push(a', «image leg»(pull, «wRight»(w)), q))))) = "+
						"θ(«wObject»(w, p), res(«wRight»(w, p), snd(snd(τ(godement_chain_push(a, «wRight»(w), p))))))",
					Simp(Fwd(recovered), Rev(match[1])),
					By(leaf, rightLeg))
				imageρ := c.Have(
					"the image leg of ρ restricts its transport to the image of the restricted section",
					"res'(Θ.map(«wResult»(w, p)), "+
						"    snd(snd(ρ'(godement_chain_push(a', «image leg»(pull, «wResult»(w)), q))))) = "+
						"θ(«wObject»(w, p), res(«wResult»(w, p), snd(snd(ρ(godement_chain_push(a, «wResult»(w), p))))))",
					Simp(Fwd(recovered), Rev(match[1])),
					By(leaf, resultLeg))
				scaled := c.Have(
					"both scalar multiples are sections over the object",
					"F(«wObject»(w, p)).smul(u, "+
						"    res(«wLeft»(w, p), snd(snd(σ(godement_chain_push(a, «wLeft»(w), p)))))) ∈ "+
						"F(«wObject»(w, p)).carrier ∧ "+
						"F(«wObject»(w, p)).smul(v, "+
						"    res(«wRight»(w, p), snd(snd(τ(godement_chain_push(a, «wRight»(w), p)))))) ∈ "+
						"F(«wObject»(w, p)).carrier",
					By(
						left,
						right,
						memberσ,
						memberτ,
						module.SmulIn.Read(module_homomorphism.HomSource.Read(linear)).AsFact().At(u, sσ),
						module.SmulIn.Read(module_homomorphism.HomSource.Read(linear)).AsFact().At(v, sτ)))
				first := c.TermAs[D]("F(«wObject»(w, p)).smul(u, " +
					"    res(«wLeft»(w, p), snd(snd(σ(godement_chain_push(a, «wLeft»(w), p))))))")
				second := c.TermAs[D]("F(«wObject»(w, p)).smul(v, " +
					"    res(«wRight»(w, p), snd(snd(τ(godement_chain_push(a, «wRight»(w), p))))))")
				c.Show(
					"θ at the object carries the source leaf equation over",
					Simp(Fwd(imageσ), Fwd(imageτ), Fwd(imageρ)),
					By(
						leaf,
						checks[14],
						scaled,
						left,
						right,
						memberσ,
						memberτ,
						module_homomorphism.HomAdd.Read(linear).AsFact().At(first, second),
						module_homomorphism.HomSmul.Read(linear).AsFact().At(u, sσ),
						module_homomorphism.HomSmul.Read(linear).AsFact().At(v, sτ)))
			}))
		b.Show(
			"the carried refinement passes every check of the target combination",
			Simp(Fwd(recovered), Fwd(lastIndex), Rev(match[1])),
			By(
				imageObject,
				imageLift,
				leftLeg,
				rightLeg,
				resultLeg,
				b.Simplified(combined, Fwd(recovered), Rev(match[1]))))
	}),
})}
