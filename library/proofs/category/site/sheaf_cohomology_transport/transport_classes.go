// transport_classes.go — the transport of classes of trees along an
// isomorphism of sites with points.
//
// The transport of a cochain in degree n is the class of the transport of
// any tree of its class there; it is linear in each degree, commutes with
// restriction and with the cofaces, composes along composite transports and
// fixes the classes along a transport that fixes the site, its sections,
// indices and lifts. So the transport of classes is an isomorphism of the
// modules of classes, the transport along the inverse being its inverse.

package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_tree_transport"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_isomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// godementTransportClassValue — the transport of a cochain whose class in
// degree n is a class over U is, in that degree, the class of any transport
// of any tree of the class, and a class over the image of U: transports of
// trees of one class are combinations of one transport by the unit.
var godementTransportClassValue = godementTransportClassValueThm{family.Add(registry.ProofEntry{
	Name: "godementTransportClassValue",
	Key:  "prop_5aa1ae2239cdc198",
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
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U ∈ C.objects",
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"γ(n) ∈ «godementTerm»(n, U).carrier",
			"τ ∈ γ(n)",
			"«treeTransport»(τ, τ')",
		},
		Conclusion: "«cochainTransport»(U, γ, n) = «image class»(τ') ∧ " +
			"«cochainTransport»(U, γ, n) ∈ godement_module(R, C', X', P', a', F', res', n, Θ.obj(U)).carrier",
		Abbrev: Abbrev{
			{Name: "image class", Text: "godement_class(R, C', X', P', a', F', res', n, Θ.obj(U))"},
			{Name: "image trees", Text: "godement_trees(C', X', P', F', n, Θ.obj(U))"},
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
		γ *Expr[cochainTreeFamily],
		τ *Expr[germTree],
		τ2 *Expr[targetGermTree],
		siteTransport, transport, root, coverage, points, presheaf Fact,
		carrier, member, transported Fact,
	) {
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(siteTransport, transport, coverage, points, presheaf, site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		coverage2, points2, presheaf2 := target[0], target[1], target[2]
		V := b.TermAs[A]("Θ.obj(U)")
		imageRoot := b.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(
				root,
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(siteTransport)))).AsFact().At(
					U)))
		sourceClasses := b.Conjuncts(
			b.Simplified(GroupPremises(
				coverage,
				points,
				presheaf,
				root,
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U))),
			"trees lie in their classes",
			"classes are inhabited",
			"a tree of a class is a tree with that class")[2]
		class := b.TermAs[treeClass]("γ(n)")
		valid := b.Have(
			"τ is a tree and its class is the class of γ in degree n",
			"τ ∈ «godementTrees»(n, U) ∧ γ(n) = «godementClass»(n, U, τ)",
			By(carrier, member, sourceClasses.At(class, τ)))
		image := b.Have(
			"τ' is a tree over the image of U",
			"τ' ∈ «image trees»",
			By(
				siteTransport,
				transport,
				root,
				valid,
				transported,
				At(
					godement_tree_transport.GodementTransportTreeValid,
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
					τ,
					τ2)))
		imageClasses := b.Conjuncts(
			b.Simplified(GroupPremises(
				coverage2,
				points2,
				presheaf2,
				imageRoot,
				godement_terms.GodementLevelClassRepresented.At(R, C2, J2, X2, P2, a2, F2, r2, n, V))),
			"trees over the image lie in their classes",
			"classes over the image are inhabited",
			"a tree of a class over the image is a tree with that class")[2]
		inCarrier := godement_trees.GodementClassRepresentatives.At(R, C2, X2, P2, a2, F2, r2, n, V)
		imageCarrier := b.Have(
			"the class of τ' is a class over the image of U",
			"«image class»(τ') ∈ godement_module(R, C', X', P', a', F', res', n, Θ.obj(U)).carrier",
			By(
				image,
				b.Conjuncts(
					inCarrier,
					"a tree has a class",
					"a class has a tree",
					"a tree of a class is a tree")[0].At(τ2)))
		ring := b.Have(
			"the ring of coefficients is a commutative ring",
			"comm_ring_on(R)",
			By(presheaf, site.ModuleSitePresheafDef.At(R, C, F, res)))
		scalars := b.Have(
			"one and zero are scalars",
			"R.one ∈ R.carrier ∧ R.zero ∈ R.carrier",
			By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring)))
		one, zero := b.TermAs[B]("R.one"), b.TermAs[B]("R.zero")
		unique := b.Have(
			"every transport of every tree of the class has the class of τ'",
			Statement{
				Binders: "∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∀y:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
				Hypotheses: []string{
					"t ∈ γ(n)",
					"«treeTransport»(t, y)",
				},
				Conclusion: "«image class»(y) = «image class»(τ')",
			},
			Derive(func(c *Argument) {
				t, y := c.FixAs[germTree]("t"), c.FixAs[targetGermTree]("y")
				in := c.Assume()
				tree := c.Have(
					"t is a tree",
					"t ∈ «godementTrees»(n, U)",
					By(carrier, in, sourceClasses.At(class, t)))
				imageTree := c.Have(
					"y is a tree over the image of U",
					"y ∈ «image trees»",
					By(
						siteTransport,
						transport,
						root,
						tree,
						in,
						At(
							godement_tree_transport.GodementTransportTreeValid,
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
							y)))
				unit := c.Have(
					"t is the combination of τ by the unit",
					"godement_combination(C, X, P, a, F, res, n, U, R.one, τ, R.zero, τ, t)",
					BySets(in, valid, godement_trees.GodementClassDef.At(R, C, X, P, a, F, res, n, U, τ)))
				combination := c.Have(
					"so y is the combination of τ' by the unit",
					"godement_combination(C', X', P', a', F', res', n, Θ.obj(U), R.one, τ', R.zero, τ', y)",
					By(
						siteTransport,
						transport,
						points,
						presheaf,
						root,
						scalars,
						valid,
						tree,
						transported,
						in,
						unit,
						At(
							godement_tree_transport.GodementTransportCombination,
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
							one,
							zero,
							τ,
							τ,
							t,
							τ2,
							τ2,
							y)))
				inside := c.Have(
					"y lies in the class of τ'",
					"y ∈ «image class»(τ')",
					BySets(
						imageTree,
						combination,
						godement_trees.GodementClassDef.At(R, C2, X2, P2, a2, F2, r2, n, V, τ2)))
				c.Show(
					"a tree of a class has that class",
					By(imageCarrier, inside, imageClasses.At(c.TermAs[targetTreeClass]("«image class»(τ')"), y)))
			}))
		b.Show(
			"the union of the classes of the transports is the class of τ'",
			By(
				member,
				transported,
				unique,
				imageCarrier,
				At(godementTransportUnionValue, R, X, P, C2, X2, P2, a2, F2, r2, Θ, θ, β, μ, U, n, γ, τ, τ2)))
	}),
})}

// sourceGodementCochain is a cochain of the Godement complex: a class of
// trees in each degree.
type sourceGodementCochain = Fun[Nat, treeClass]

// godementTransportUnionValue — the transport of a cochain in degree n is
// the union of the classes of the transports of the trees of its class in
// that degree; when all of them have the class of one transport τ' of one of
// its trees, it is that class.
var godementTransportUnionValue = godementTransportUnionValueThm{family.Add(registry.ProofEntry{
	Name: "godementTransportUnionValue",
	Key:  "prop_a56c0ecddaf1868c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀C':category_ops(A, M). " +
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
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
			"∀τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
			"∀τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
		Hypotheses: []string{
			"τ ∈ γ(n)",
			"«treeTransport»(τ, τ')",
			"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"∀y:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    t ∈ γ(n) ∧ «treeTransport»(t, y) ⇒ «image class»(y) = «image class»(τ')",
		},
		Conclusion: "«cochainTransport»(U, γ, n) = «image class»(τ')",
		Abbrev: Abbrev{
			{Name: "image class", Text: "godement_class(R, C', X', P', a', F', res', n, Θ.obj(U))"},
			{Name: "classes of transports", Text: "λs:set( " +
				"        prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"    {«image class»(y):set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))) | " +
				"        t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)), " +
				"        y:prod(num, num → prod(I, Z)) → prod(A, prod(Z, E)) | " +
				"        t ∈ s ∧ «treeTransport»(t, y)}"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		C2 *Expr[CategoryOps[A, M]],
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
		γ *Expr[cochainTreeFamily],
		_ *Expr[germTree],
		_ *Expr[targetGermTree],
		tree, transported, unique Fact,
	) {
		pointwise := b.Have(
			"the classes of the transports are the class of τ' alone",
			"∀κ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). "+
				"    (∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). "+
				"    ∃y:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). "+
				"        t ∈ γ(n) ∧ «treeTransport»(t, y) ∧ κ = «image class»(y)) ⇔ "+
				"    κ = «image class»(τ')",
			Derive(func(c *Argument) {
				c.FixAs[targetTreeClass]("κ")
				c.Iff()
				c.Forward(
					"every transport of every tree has the class of τ'",
					func(d *Argument, exists Fact) {
						t, y, facts := d.Unpack2(exists, "t", "y")
						d.Show(
							"by the hypothesis",
							By(facts, unique.At(t, y)))
					})
				c.Backward(
					"τ and τ' give the class of τ'",
					func(d *Argument, equal Fact) {
						d.Take(d.TermAs[germTree]("τ"))
						d.Take(d.TermAs[targetGermTree]("τ'"))
						d.Show(
							"τ is a tree of the class and τ' a transport of it",
							By(tree, transported, equal))
					})
			}))
		single := b.Have(
			"so the set of these classes is the singleton of the class of τ'",
			"«classes of transports»(γ(n)) = {«image class»(τ')}",
			Funext(),
			Derive(func(c *Argument) {
				value := c.FixAs[targetTreeClass]("κ")
				c.Show(
					"read the members of both sets",
					Simp(
						Fwd(set_basic.SetComprehensionDef),
						Fwd(set_basic.ComprehensionSpecDef),
						Fwd(set_basic.InsertDef),
						Fwd(set_basic.EmptySetDef),
						Fwd(set_basic.SetMemberDef)),
					By(c.Simplified(pointwise.At(value), Fwd(set_basic.SetMemberDef))))
			}))
		b.Show(
			"the union of a singleton is its member",
			By(
				single,
				At(GodementComplexTransportDef, R, C2, X2, P2, a2, F2, r2, X, P, Θ, θ, β, μ, U, γ, n),
				set_algebra.UnionsSing.At(b.TermAs[targetTreeClass]("«image class»(τ')"))))
	}),
})}

// godementTransportClassLinearity — the transport of classes of trees of
// degree n is linear: it carries a combination of two classes to the same
// combination of their images.
var godementTransportClassLinearity = godementTransportClassLinearityThm{family.Add(registry.ProofEntry{
	Name: "godementTransportClassLinearity",
	Key:  "prop_b52df2b0a5113aa2",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
		},
		Conclusion: "module_homomorphism(R,«source term»(n),«target term»(n),«transport class»)",
		Abbrev: Abbrev{
			{Name: "source objects", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(τ(w))"},
			{Name: "source paths", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_paths(X,P,U,«source objects»(τ))"},
			{Name: "target trees", Text: "godement_trees(C',X',P',F',n,Θ.obj(U))"},
			{Name: "target class at", Text: "λτ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"    godement_class(R,C',X',P',a',F',res',n,Θ.obj(U),τ')"},
			{Name: "transport at", Text: "λγ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
				"    godement_complex_transport(R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U,γ,n)"},
			{Name: "source class at", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n,U,τ)"},
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "target term", Text: "λm:num. godement_module(R,C',X',P',a',F',res',m,Θ.obj(U))"},
			{Name: "transport class", Text: "λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «transport at»(λm:num. δ)"},
			{Name: "source combine", Text: "λu:B. " +
				"λv:B. " +
				"λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"λy:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «source term»(n).add(«source term»(n).smul(u,x),«source term»(n).smul(v,y))"},
			{Name: "target combine", Text: "λu:B. " +
				"λv:B. " +
				"λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"λy:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"    «target term»(n).add(«target term»(n).smul(u,x),«target term»(n).smul(v,y))"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"site transport",
			"point transport",
			"the original base object",
			"source coverage",
			"each source index is a point",
			"source module presheaf")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[3], h[4], h[5], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		V := b.TermAs[A]("Θ.obj(U)")
		targetObj := b.Have(
			"the original object maps into the target category",
			"Θ.obj(U)∈C'.objects",
			By(
				h[2],
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(h[0])))).AsFact().At(
					U)))
		original := b.Conjuncts(
			b.Simplified(
				GroupPremises(h[3], h[4], h[5], At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, n))),
			"the source term sheaf",
			"its restriction formula",
			"its source combination law")
		image := b.Conjuncts(
			b.Simplified(
				GroupPremises(
					target[0],
					target[1],
					target[2],
					godement_terms.GodementLevels.At(R, Cp, Jp, Y, Q, ap, Fp, rp, n))),
			"the target term sheaf",
			"its restriction formula",
			"its target combination law")
		sourceModules := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("godement_module(R,C,X,P,a,F,res,n)")
		sourceRestr := b.TermAs[Fun2[M, treeClass, treeClass]]("godement_restriction(R,C,X,P,a,F,res,n)")
		targetModules := b.TermAs[Fun[A, ModuleOps[B, targetTreeClass]]](
			"godement_module(R,C',X',P',a',F',res',n)")
		targetRestr := b.TermAs[Fun2[M, targetTreeClass, targetTreeClass]](
			"godement_restriction(R,C',X',P',a',F',res',n)")
		sourceOn := b.Have(
			"the source term is a module",
			"module_on(R,«source term»(n))",
			By(
				h[2],
				original[0],
				site.ModuleSiteSheafDef.At(R, C, J, sourceModules, sourceRestr),
				site.ModuleSitePresheafDef.At(R, C, sourceModules, sourceRestr)))
		targetOn := b.Have(
			"the target term is a module",
			"module_on(R,«target term»(n))",
			By(
				targetObj,
				image[0],
				site.ModuleSiteSheafDef.At(R, Cp, Jp, targetModules, targetRestr),
				site.ModuleSitePresheafDef.At(R, Cp, targetModules, targetRestr)))
		rep := b.Conjuncts(
			b.Simplified(GroupPremises(
				h[3],
				h[4],
				h[5],
				h[2],
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U))),
			"trees belong to their classes",
			"classes are inhabited",
			"each member determines the class")
		imageLaw := b.Have(
			"each source carrier class has a transported representative and image in the target carrier",
			Statement{
				Binders: "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"δ ∈ «source term»(n).carrier",
				},
				Conclusion: "∃t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
					"∃t':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
					"    t ∈ «godementTrees»(n, U) ∧ " +
					"    δ = «source class at»(t) ∧ " +
					"    t' ∈ «target trees» ∧ " +
					"    «treeTransport»(t, t') ∧ " +
					"    «transport class»(δ) = «target class at»(t') ∧ " +
					"    «transport class»(δ) ∈ «target term»(n).carrier",
			},
			Derive(func(c *Argument) {
				δ := c.FixAs[treeClass]("δ")
				in := c.Assume()
				t, exists := c.ObtainAs[germTree](
					"choose an element of the source class",
					"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). t∈δ",
					By(in, rep[1].At(δ)))
				valid := c.Have(
					"the chosen source representative determines this class",
					"t∈«godementTrees»(n, U) ∧ δ=«source class at»(t)",
					By(in, exists, rep[2].At(δ, t)))
				tp, match := c.ObtainAs[targetGermTree](
					"choose a transported representative",
					"∃t':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). «treeTransport»(t,t')",
					By(
						h[1],
						h[2],
						valid,
						At(
							godement_tree_transport.GodementTransportTreeWitness,
							C,
							X,
							P,
							a,
							F,
							Y,
							Q,
							ap,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							t)))
				validImage := c.Have(
					"the transported representative is a valid target tree",
					"t'∈«target trees»",
					By(
						h[0],
						h[1],
						h[2],
						valid,
						match,
						At(
							godement_tree_transport.GodementTransportTreeValid,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							t,
							tp)))
				value := c.Have(
					"the transported class is given by the image representative",
					"«transport class»(δ)=«target class at»(t') ∧ «transport class»(δ)∈«target term»(n).carrier",
					By(
						h[0],
						h[1],
						h[2],
						h[3],
						h[4],
						h[5],
						target[0],
						target[1],
						target[2],
						in,
						exists,
						match,
						At(
							godementTransportClassValue,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							c.TermAs[sourceGodementCochain]("λm:num. δ"),
							t,
							tp)))
				c.Take(t)
				c.Take(tp)
				c.Show(
					"record the representatives and their classes",
					By(valid, validImage, match, value))
			}))
		into := b.Have(
			"transport maps carrier elements into the target carrier",
			Statement{
				Binders: "∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"δ ∈ «source term»(n).carrier",
				},
				Conclusion: "«transport class»(δ) ∈ «target term»(n).carrier",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[treeClass]("δ")
				c.Show(
					"read the carrier of the transported representative",
					By(c.Assume(), imageLaw.At(d)))
			}))
		combination := b.Have(
			"the map preserves every two-term linear combination",
			Statement{
				Binders: "∀u v:B. ∀x y:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{
					"u ∈ R.carrier",
					"v ∈ R.carrier",
					"x ∈ «source term»(n).carrier",
					"y ∈ «source term»(n).carrier",
				},
				Conclusion: "«transport class»(«source combine»(u, v, x, y)) = " +
					"«target combine»(u, v, «transport class»(x), «transport class»(y))",
			},
			Derive(func(c *Argument) {
				u, v := c.FixAs[B]("u"), c.FixAs[B]("v")
				x, y := c.FixAs[treeClass]("x"), c.FixAs[treeClass]("y")
				in := c.Assume()
				left := c.TermAs[treeClass]("«source term»(n).smul(u,x)")
				right := c.TermAs[treeClass]("«source term»(n).smul(v,y)")
				scaled := c.Have(
					"the scaled source vectors are in their carrier",
					"«source term»(n).smul(u,x)∈«source term»(n).carrier ∧ "+
						"«source term»(n).smul(v,y)∈«source term»(n).carrier",
					By(
						in,
						module.SmulIn.Read(sourceOn).AsFact().At(u, x),
						module.SmulIn.Read(sourceOn).AsFact().At(v, y)))
				sum := c.Have(
					"the source combination is a carrier element",
					"«source combine»(u,v,x,y)∈«source term»(n).carrier",
					By(
						scaled,
						module_record.ModuleAdditiveGroupDef,
						group.MulIn.Read(module.AddGroupOn.Read(sourceOn)).AsFact().At(left, right)))
				names := []string{"x", "y", "«source combine»(u,v,x,y)"}
				classes := []*Expr[treeClass]{x, y, c.TermAs[treeClass](names[2])}
				oldNames := []string{"s", "t", "w"}
				newNames := []string{"s'", "t'", "w'"}
				raw := make([]*Expr[germTree], 3)
				mapped := make([]*Expr[targetGermTree], 3)
				data := make([]Fact, 3)
				for k, name := range names {
					raw[k], mapped[k], data[k] = c.Obtain2As[germTree, targetGermTree](
						"choose matching representatives of "+name,
						"∃"+oldNames[k]+":"+"(prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))"+". ∃"+newNames[k]+":"+"(prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))"+". "+oldNames[k]+"∈«godementTrees»(n, U) ∧ "+name+"=«source class at»("+oldNames[k]+") ∧ "+
							newNames[k]+"∈«target trees» ∧ «treeTransport»("+oldNames[k]+","+newNames[k]+") ∧ "+
							"«transport class»("+name+")=«target class at»("+newNames[k]+") ∧ «transport class»("+name+")∈«target term»(n).carrier",
						By(in, sum, imageLaw.At(classes[k])))
				}
				linear := c.Have(
					"the three representatives witness the source combination",
					"godement_combination(C,X,P,a,F,res,n,U,u,s,v,t,w)",
					By(h[2], in, data[0], data[1], data[2], original[2].At(U, u, v, raw[0], raw[1], raw[2])))
				transported := c.Have(
					"the image trees witness the target combination",
					"godement_combination(C',X',P',a',F',res',n,Θ.obj(U),u,s',v,t',w')",
					By(
						h[0],
						h[1],
						h[2],
						h[4],
						h[5],
						in,
						data[0],
						data[1],
						data[2],
						linear,
						At(
							godement_tree_transport.GodementTransportCombination,
							R,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							Cp,
							Jp,
							Y,
							Q,
							ap,
							Fp,
							rp,
							Θ,
							θ,
							β,
							μ,
							U,
							n,
							u,
							v,
							raw[0],
							raw[1],
							raw[2],
							mapped[0],
							mapped[1],
							mapped[2])))
				c.Show(
					"the target operations give the class of the transported result tree",
					By(
						targetObj,
						in,
						data[0],
						data[1],
						data[2],
						transported,
						image[2].At(V, u, v, mapped[0], mapped[1], mapped[2])))
			}))
		b.Show(
			"carrier preservation and the two-term combination law give linearity",
			By(
				sourceOn,
				targetOn,
				into,
				combination,
				At(
					module_homomorphism.HomFromCombinations,
					R,
					b.TermAs[ModuleOps[B, treeClass]]("«source term»(n)"),
					b.TermAs[ModuleOps[B, targetTreeClass]]("«target term»(n)"),
					b.TermAs[Fun[treeClass, targetTreeClass]]("«transport class»"))))
	}),
})}

// godementTransportClassRestriction commutes with restriction by pulling back a pair of corresponding representatives.
var godementTransportClassRestriction = godementTransportClassRestrictionThm{family.Add(registry.ProofEntry{
	Name: "godementTransportClassRestriction",
	Key:  "prop_6a4e0f52bd619ca4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀n:num. " +
			"∀f:M. " +
			"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"f∈C.morphisms",
			"s∈«source carrier»(C.target(f))",
		},
		Conclusion: "«class transport»(C.source(f),«restricted»)=«target restrict»( " +
			"    Θ.map(f),«class transport»(C.target(f),s))",
		Abbrev: Abbrev{
			{Name: "source objects", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(τ(w))"},
			{Name: "source carrier", Text: "λW:A. godement_module(R,C,X,P,a,F,res,n,W).carrier"},
			{Name: "source classes", Text: "godement_class(R,C,X,P,a,F,res,n)"},
			{Name: "target classes", Text: "godement_class(R,C',X',P',a',F',res',n)"},
			{Name: "source restrict", Text: "godement_restriction(R,C,X,P,a,F,res,n)"},
			{Name: "target restrict", Text: "godement_restriction(R,C',X',P',a',F',res',n)"},
			{Name: "class transport", Text: "λW:A. λv:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    godement_complex_transport(R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,W,λm:num. v,n)"},
			{Name: "image target", Text: "Θ.obj(C.target(f))"},
			{Name: "image root", Text: "Θ.obj(C.source(f))"},
			{Name: "pulled target", Text: "godement_tree_pull(a',Θ.map(f),τ')"},
			{Name: "restricted", Text: "«source restrict»(f,s)"},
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
		n *Expr[Nat],
		f *Expr[M],
		s *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the site transport",
			"the point transport",
			"the source coverage",
			"each source index is a point",
			"the source presheaf",
			"the morphism",
			"the section class")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[2], h[3], h[4], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(site_isomorphism.SiteTransportSites.Read(h[0])))
		cat := b.Have(
			"the original site is a category",
			"category(C)",
			By(h[2], site.CoverageDef.At(C, J)))
		ends := b.Conjuncts(
			GroupPremises(h[5], category.MorphismEnds.Read(cat).AsFact().At(f)),
			"the source is an object",
			"the target is an object")
		imageEnds := b.Conjuncts(
			GroupPremises(h[5], category.FunctorMapEnds.Read(functor).AsFact().At(f)),
			"the image arrow",
			"its source is the image of the source",
			"its target is the image of the target")
		U, V := b.TermAs[A]("C.source(f)"), b.TermAs[A]("C.target(f)")
		f2 := b.TermAs[M]("Θ.map(f)")
		representatives := func(W *Expr[A], obj Fact) []Fact {
			return b.Conjuncts(
				GroupPremises(
					h[2],
					h[3],
					h[4],
					obj,
					At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, W)),
				"a valid tree belongs to its own class",
				"each class has a representative",
				"a representative is valid and generates the class")
		}
		sourceRep := representatives(V, ends[1])
		τ, rep := b.ObtainAs[germTree](
			"choose a tree in the original section class",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈s",
			By(h[6], sourceRep[1].At(s)))
		valid := b.Conjuncts(
			GroupPremises(h[6], rep, sourceRep[2].At(s, τ)),
			"the representative is a valid tree",
			"its class is the original section")
		taup, maps := b.ObtainAs[targetGermTree](
			"choose a tree with the transported node values",
			"∃τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). "+
				"∀p:prod(num, num → prod(I, Z)). "+
				"∀L:num. "+
				"    0 < L ∧ L ≤ n + 1 ∧ p ∈ godement_paths(X, P, C.target(f), «source objects»(τ), L) ⇒ "+
				"    τ'(«pathImage»(β, μ, C.target(f), «source objects»(τ), p)) = «nodeImage»(Θ, μ, θ, τ, p)",
			By(
				h[1],
				ends[1],
				valid[0],
				At(
					godement_tree_transport.GodementTransportTreeWitness,
					C,
					X,
					P,
					a,
					F,
					X2,
					P2,
					a2,
					Θ,
					θ,
					β,
					μ,
					V,
					n,
					τ)))
		targetTree := b.Have(
			"the image representative is a valid target tree",
			"τ'∈godement_trees(C',X',P',F',n,«image target»)",
			By(
				h[0],
				h[1],
				ends[1],
				valid[0],
				maps,
				At(
					godement_tree_transport.GodementTransportTreeValid,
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
					V,
					n,
					τ,
					taup)))
		classValue := func(
			W *Expr[A],
			γ *Expr[cochainTreeFamily],
			t *Expr[germTree],
			tp *Expr[targetGermTree],
		) Fact {
			return At(
				godementTransportClassValue,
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
				W,
				n,
				γ,
				t,
				tp)
		}
		value := b.Have(
			"the transport of the section is the class of the corresponding tree",
			"«class transport»(C.target(f),s)=«target classes»(«image target»,τ')",
			By(
				h[0],
				h[1],
				ends[1],
				h[2],
				h[3],
				h[4],
				target[0],
				target[1],
				target[2],
				h[6],
				rep,
				maps,
				classValue(V, b.TermAs[cochainTreeFamily]("λm:num. s"), τ, taup)))
		sourceLaw := b.Conjuncts(
			GroupPremises(h[2], h[3], h[4], At(godement_terms.GodementLevels, R, C, J, X, P, a, F, res, n)),
			"the source term sheaf",
			"restriction of a representative",
			"the source combination law")[1]
		targetLaw := b.Conjuncts(
			GroupPremises(
				target[0],
				target[1],
				target[2],
				godement_terms.GodementLevels.At(R, C2, J2, X2, P2, a2, F2, r2, n)),
			"the target term sheaf",
			"restriction of a target representative",
			"the target combination law")[1]
		sourcePull := b.Have(
			"restriction of the source section is generated by the pulled tree",
			"«restricted»=«source classes»(C.source(f),godement_tree_pull(a,f,τ))",
			By(h[5], valid[0], valid[1], sourceLaw.At(f, τ)))
		targetPull := b.Have(
			"restriction of the transported section is generated by its pulled tree",
			"«target restrict»(Θ.map(f),«class transport»(C.target(f),s))=«target classes»( "+
				"    «image root»,«pulled target»)",
			By(value, targetTree, imageEnds[0], imageEnds[1], imageEnds[2], targetLaw.At(f2, taup)))
		pulled, pulled2 :=
			b.TermAs[germTree]("godement_tree_pull(a,f,τ)"), b.TermAs[targetGermTree]("«pulled target»")
		pullValid := b.Have(
			"the pulled original tree is valid over the source",
			"godement_tree_pull(a,f,τ)∈godement_trees(C,X,P,F,n,C.source(f))",
			By(cat, h[3], h[5], valid[0], At(godement_trees.GodementPullTrees, C, J, X, P, a, F, n, f, τ)))
		classes := b.Conjuncts(
			At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, U),
			"the class of a valid tree is a section",
			"each section has a generator",
			"membership implies validity")[0]
		pullCarrier := b.Have(
			"the restricted section has the pulled tree as a representative",
			"«restricted»∈«source carrier»(C.source(f)) ∧ godement_tree_pull(a,f,τ)∈«restricted»",
			By(pullValid, sourcePull, classes.At(pulled), representatives(U, ends[0])[0].At(pulled)))
		pullMaps := b.Have(
			"the restriction of τ' along the image of f is a transport of the restriction of τ",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, C.source(f), «source objects»(godement_tree_pull(a, f, τ)), L)",
				},
				Conclusion: "«pulled target»( " +
					"    «pathImage»(β, μ, C.source(f), «source objects»(godement_tree_pull(a, f, τ)), p)) = " +
					"«nodeImage»(Θ, μ, θ, godement_tree_pull(a, f, τ), p)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				c.Show(
					"the restrictions read τ and τ' at the pushed paths",
					By(
						c.Assume(),
						h[1],
						h[3],
						h[5],
						maps,
						At(
							godement_tree_transport.GodementTransportPulledTree,
							C,
							J,
							X,
							P,
							a,
							X2,
							P2,
							a2,
							Θ,
							θ,
							β,
							μ,
							V,
							n,
							f,
							τ,
							taup,
							p,
							L)))
			}))
		sourceImage := b.Have(
			"transport after restriction gives the class of the pulled target tree",
			"«class transport»(C.source(f),«restricted»)=«target classes»(«image root»,«pulled target»)",
			By(
				h[0],
				h[1],
				ends[0],
				h[2],
				h[3],
				h[4],
				target[0],
				target[1],
				target[2],
				pullCarrier,
				pullMaps,
				classValue(U, b.TermAs[cochainTreeFamily]("λm:num. «restricted»"), pulled, pulled2)))
		b.Show(
			"both orders give the same class of the pulled image tree",
			By(targetPull, sourceImage))
	}),
})}

// godementTransportCofaceClasses — the transport of classes commutes with
// each coface.
var godementTransportCofaceClasses = godementTransportCofaceClassesThm{family.Add(registry.ProofEntry{
	Name: "godementTransportCofaceClasses",
	Key:  "prop_a5d60c376dc1613d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀C':category_ops(A,M). " +
			"∀J':(A→set(set(M))). " +
			"∀X':set(I). " +
			"∀P':(I→A→set(Z)). " +
			"∀a':(I→M→Z→Z). " +
			"∀F':(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀Θ:functor_ops(A,M,A,M). " +
			"∀θ:(A→D→E). " +
			"∀β:(I→I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n j:num. " +
			"∀δ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U∈C.objects",
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"j≤n+1",
			"δ∈«source term»(n).carrier",
		},
		Conclusion: "«term transport»(n+1,«source faces»(n,j,δ))=«target faces»(n,j,«term transport»(n,δ))",
		Abbrev: Abbrev{
			{Name: "source objects", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λw:prod(num,num→prod(I,Z)). " +
				"    fst(τ(w))"},
			{Name: "source paths", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_paths(X,P,U,«source objects»(τ))"},
			{Name: "target trees", Text: "godement_trees(C',X',P',F',n,Θ.obj(U))"},
			{Name: "target class at", Text: "λτ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). " +
				"    godement_class(R,C',X',P',a',F',res',n,Θ.obj(U),τ')"},
			{Name: "source class at", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,F,res,n,U,τ)"},
			{Name: "source term", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "site cochain transport", Text: "godement_complex_transport( " +
				"    R,C',X',P',a',F',res',X,P,Θ,θ,β,μ,U)"},
			{Name: "term transport", Text: "λm:num. λx:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    «site cochain transport»(λk:num. x,m)"},
			{Name: "source classes", Text: "godement_class(R,C,X,P,a,F,res)"},
			{Name: "target classes", Text: "godement_class(R,C',X',P',a',F',res')"},
			{Name: "source faces", Text: "λk:num. " +
				"λj:num. " +
				"λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    ⋃{«source classes»(k+1,U,godement_coface(U,j,t)):set( " +
				"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))) | " +
				"        t∈δ}"},
			{Name: "target faces", Text: "λk:num. " +
				"λj:num. " +
				"λδ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))). " +
				"    ⋃{«target classes»(k+1,Θ.obj(U),godement_coface(Θ.obj(U),j,t)):set( " +
				"            (prod(num,num→prod(I,Z))→prod(A,prod(Z,E)))) | " +
				"        t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))) | " +
				"        t∈δ}"},
			{Name: "image coface", Text: "λq:prod(num,num→prod(I,Z)). godement_coface(Θ.obj(U),j,τ',q)"},
			{Name: "adjusted image coface", Text: "λq:prod(num,num→prod(I,Z)). " +
				"    COND( " +
				"        j=0 ∧ fst(q)=1,(fst(«image coface»(q)),fst(snd(«image coface»(q))),θ(U,junk)),«image coface»(q))"},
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
		Cp *Expr[CategoryOps[A, M]],
		Jp *Arrow2[A, Set[M], Bool],
		Y *Expr[Set[I]],
		Q *Expr[Fun3[I, A, Z, Bool]],
		ap *Expr[Fun3[I, M, Z, Z]],
		Fp *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, E],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n, j *Expr[Nat],
		δ *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the site transport",
			"the point transport",
			"the source object",
			"source coverage",
			"each source index is a point",
			"source module presheaf",
			"the coface bound",
			"the source carrier class")
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(h[0], h[1], h[3], h[4], h[5], site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		V, next := b.TermAs[A]("Θ.obj(U)"), b.TermAs[Nat]("n+1")
		imageObject := b.Have(
			"the image of the source object is a target object",
			"Θ.obj(U)∈C'.objects",
			By(
				h[2],
				category.FunctorObjectImage.Read(category.IsomorphismOfCategoriesFunctor.Read(
					site_isomorphism.IsomorphismOfSitesCategories.Read(
						site_isomorphism.SiteTransportSites.Read(h[0])))).AsFact().At(
					U)))
		sourceRep := b.Conjuncts(
			b.Simplified(GroupPremises(
				h[3],
				h[4],
				h[5],
				h[2],
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U))),
			"trees belong to their classes",
			"the carrier classes are inhabited",
			"each member is a valid representative")
		t, mem := b.ObtainAs[germTree](
			"choose a source representative of the coface input",
			"∃τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). τ∈δ",
			By(h[7], sourceRep[1].At(δ)))
		old := b.Have(
			"the chosen tree is a valid representative of the source class",
			"τ∈«godementTrees»(n, U) ∧ δ=«source class at»(τ)",
			By(h[7], mem, sourceRep[2].At(δ, t)))
		tp, paired := b.ObtainAs[targetGermTree](
			"choose a transported representative",
			"∃τ':(prod(num,num→prod(I,Z))→prod(A,prod(Z,E))). «treeTransport»(τ,τ')",
			By(
				h[1],
				h[2],
				old,
				At(
					godement_tree_transport.GodementTransportTreeWitness,
					C,
					X,
					P,
					a,
					F,
					Y,
					Q,
					ap,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					t)))
		image := b.Have(
			"the transported representative is valid",
			"τ'∈«target trees»",
			By(
				h[0],
				h[1],
				h[2],
				old,
				paired,
				At(
					godement_tree_transport.GodementTransportTreeValid,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					t,
					tp)))
		classValue := b.Have(
			"the class map reads the class of the transported representative",
			"«term transport»(n,δ)=«target class at»(τ')",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				target[0],
				target[1],
				target[2],
				h[7],
				mem,
				paired,
				At(
					godementTransportClassValue,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					b.TermAs[sourceGodementCochain]("λm:num. δ"),
					t,
					tp)))
		srcLaw := b.Conjuncts(
			b.Simplified(
				GroupPremises(
					h[3], h[4], h[5], h[6], At(godement_complex.GodementCofaces, R, C, J, X, P, a, F, res, n, j))),
			"the source coface is a morphism of sheaves",
			"its representative formula")[1]
		dstLaw := b.Conjuncts(
			b.Simplified(GroupPremises(
				target[0],
				target[1],
				target[2],
				h[6],
				godement_complex.GodementCofaces.At(R, Cp, Jp, Y, Q, ap, Fp, rp, n, j))),
			"the target coface is a morphism of sheaves",
			"its representative formula")[1]
		srcFace := b.Have(
			"the source coface is the class of the original coface tree",
			"«source faces»(n,j,δ)=«source classes»(n+1,U,godement_coface(U,j,τ))",
			By(h[2], old, srcLaw.At(U, t)))
		dstFace := b.Have(
			"the target coface is the class of the transported coface tree",
			"«target faces»(n,j,«term transport»(n,δ))=«target classes»(n+1,Θ.obj(U),«image coface»)",
			By(imageObject, image, classValue, dstLaw.At(V, tp)))
		f := b.TermAs[germTree]("godement_coface(U,j,τ)")
		fp := b.TermAs[targetGermTree]("«adjusted image coface»")
		good := b.Have(
			"the source coface is a valid successor tree",
			"godement_coface(U,j,τ)∈godement_trees(C,X,P,F,n+1,U)",
			By(h[2], h[6], old, At(godement_trees.GodementCofaceTrees, C, X, P, F, U, n, j, t)))
		membership := b.Have(
			"the source coface class has the indicated representative in its carrier",
			"godement_coface(U,j,τ)∈«source faces»(n,j,δ) ∧ «source faces»(n,j,δ)∈«source term»(n+1).carrier",
			By(
				h[4],
				h[5],
				good,
				srcFace,
				At(godement_trees.GodementTreeOwnClass, R, C, J, X, P, a, F, res, next, U, f),
				At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, next, U)))
		nodeLaw := At(
			godement_tree_transport.GodementTransportCofaceTrees, X, P, Θ, θ, β, μ, U, n, j, t, tp)
		left := b.Have(
			"the class of the adjusted image tree is the transport of the source coface class",
			"«term transport»(n+1,«source faces»(n,j,δ))=«target classes»( "+
				"    n+1,Θ.obj(U),«adjusted image coface»)",
			By(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				target[0],
				target[1],
				target[2],
				h[6],
				paired,
				membership,
				nodeLaw,
				At(
					godementTransportClassValue,
					R,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					Cp,
					Jp,
					Y,
					Q,
					ap,
					Fp,
					rp,
					Θ,
					θ,
					β,
					μ,
					U,
					next,
					b.TermAs[sourceGodementCochain]("λm:num. «source faces»(n,j,δ)"),
					f,
					fp)))
		b.Show(
			"the adjustment of the initial dummy payload does not change the coface class",
			By(
				left,
				dstFace,
				At(
					godement_tree_transport.GodementTransportCofaceClass, R, Cp, Y, Q, ap, Fp, rp, Θ, θ, U, n, j, tp)))
	}),
})}

// godementCochainCoefficientRepresentative reads the coefficient map at a representative of one cochain coordinate.
var godementCochainCoefficientRepresentative = godementCochainCoefficientRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "godementCochainCoefficientRepresentative",
	Key:  "prop_88fd7b97db81cd0c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀G:(A→module_ops(B,E)). " +
			"∀res':(M→E→E). " +
			"∀φ:(A→D→E). " +
			"∀J:(A→set(set(M))). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). " +
			"∀t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"module_site_presheaf(R,C,G,res')",
			"site_sheaf_map(R,C,F,res,G,res',φ)",
			"U∈C.objects",
			"γ(n)∈«sourceDegree»(n,U).carrier",
			"t∈γ(n)",
		},
		Conclusion: "«coefficientCochain»(γ,n)=«mappedClassAt»(n,U,t) ∧ " +
			"«coefficientCochain»(γ,n)∈«targetDegree»(n,U).carrier ∧ " +
			"«mapTree»(t)∈«coefficientCochain»(γ,n)",
		Abbrev: Abbrev{
			{Name: "mapTree", Text: "λτ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"λc:prod(num,num→prod(I,Z)). " +
				"    (fst(τ(c)),fst(snd(τ(c))),φ(fst(τ(c)),snd(snd(τ(c)))))"},
			{Name: "sourceDegree", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "targetDegree", Text: "godement_module(R,C,X,P,a,G,res')"},
			{Name: "mappedClassAt", Text: "λk:num. λW:A. λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    godement_class(R,C,X,P,a,G,res',k,W,«mapTree»(t))"},
			{Name: "coefficientCochain", Text: "godement_complex_map(R,C,X,P,a,G,res',U,φ)"},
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
		G *Arrow[A, ModuleOps[B, E]],
		rp *Arrow2[M, E, E],
		φ *Arrow2[A, D, E],
		J *Arrow2[A, Set[M], Bool],
		n *Expr[Nat],
		U *Expr[A],
		γ *Expr[cochainTreeFamily],
		t *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"coverage",
			"each index is a point",
			"the source presheaf",
			"the target presheaf",
			"the coefficient map",
			"the object",
			"the carrier class",
			"the representative")
		laws := b.Conjuncts(
			GroupPremises(
				h[0],
				h[1],
				h[2],
				h[3],
				h[4],
				h[5],
				At(godement_coefficients.GodementCoefficientTermAt, R, C, X, P, a, F, res, G, rp, φ, J, n, U)),
			"the degreewise coefficient map is linear",
			"the coefficient map sends a represented class to the class of its mapped tree")
		sigma := b.TermAs[treeClass]("γ(n)")
		read := At(godement_coefficients.GodementCoefficientRead, R, C, X, P, a, F, res, G, rp, φ, U).At(
			γ, n)
		equal := b.Have(
			"the mapped cochain entry represents the mapped tree",
			"«coefficientCochain»(γ,n)=«mappedClassAt»(n,U,t)",
			By(h[6], h[7], read, laws[1].At(sigma, t)))
		carrierLaws := b.Conjuncts(
			At(godement_trees.GodementClassRepresentatives, R, C, X, P, a, F, res, n, U),
			"a valid tree gives a carrier class",
			"a carrier class has a generator",
			"a member of a carrier class is valid")
		valid := b.Have(
			"the original representative is a valid tree",
			"t∈godement_trees(C,X,P,F,n,U)",
			By(h[6], h[7], carrierLaws[2].At(sigma, t)))
		mapped := b.Have(
			"the coefficient image is a valid representative",
			"«mapTree»(t)∈godement_trees(C,X,P,G,n,U)",
			By(
				h[4],
				valid,
				At(godement_coefficients.GodementCoefficientTree, R, C, X, P, F, res, G, rp, φ, n, U, t)))
		own := b.Have(
			"the mapped tree belongs to its class",
			"«mapTree»(t)∈«mappedClassAt»(n,U,t)",
			By(
				h[1],
				h[3],
				mapped,
				At(
					godement_trees.GodementTreeOwnClass,
					R,
					C,
					J,
					X,
					P,
					a,
					G,
					rp,
					n,
					U,
					b.TermAs[targetGermTree]("«mapTree»(t)"))))
		b.Show(
			"the mapped class is in the carrier and contains the mapped tree",
			By(h[6], read, equal, own, module_homomorphism.HomIn.Read(laws[0]).AsFact().At(sigma)))
	}),
})}

// godementTransportComposition — transporting a cochain along two transports
// in succession is transporting it along their composite, in each degree
// where its class is a class over U: a tree of the class, a transport of it
// and a transport of that are a tree and a transport along the composite.
var godementTransportComposition = godementTransportCompositionThm{family.Add(registry.ProofEntry{
	Name: "godementTransportComposition",
	Key:  "prop_58d4417f0f9d6bb8",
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
			"∀C'':category_ops(A, M). " +
			"∀J'':(A → set(set(M))). " +
			"∀X'':set(I). " +
			"∀P'':(I → A → set(Z)). " +
			"∀a'':(I → M → Z → Z). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀Θ':functor_ops(A, M, A, M). " +
			"∀θ':(A → E → H). " +
			"∀β':(I → I). " +
			"∀μ':(I → A → Z → Z). " +
			"∀n:num. " +
			"∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U ∈ C.objects",
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"site_transport(R, C', J', F', res', C'', J'', F'', res'', Θ', θ')",
			"site_points_transport(C', X', P', a', X'', P'', a'', Θ', β', μ')",
			"coverage(C'', J'')",
			"∀i:I. i ∈ X'' ⇒ site_point(C'', J'', P''(i), a''(i))",
			"module_site_presheaf(R, C'', F'', res'')",
			"γ(n) ∈ «godementTerm»(n, U).carrier",
		},
		Conclusion: "«composite transport»(U, γ, n) = " +
			"«second transport»(Θ.obj(U), «cochainTransport»(U, γ), n)",
		Abbrev: Abbrev{
			{Name: "composite sections", Text: "λW:A. λx:D. θ'(Θ.obj(W), θ(W, x))"},
			{Name: "composite components", Text: "λi:I. λW:A. λx:Z. μ'(β(i), Θ.obj(W), μ(i, W, x))"},
			{Name: "second transport", Text: "godement_complex_transport(R, " +
				"    C'', " +
				"    X'', " +
				"    P'', " +
				"    a'', " +
				"    F'', " +
				"    res'', " +
				"    X', " +
				"    P', " +
				"    Θ', " +
				"    θ', " +
				"    β', " +
				"    μ')"},
			{Name: "composite transport", Text: "godement_complex_transport(R, " +
				"    C'', " +
				"    X'', " +
				"    P'', " +
				"    a'', " +
				"    F'', " +
				"    res'', " +
				"    X, " +
				"    P, " +
				"    functor_compose(C, Θ', Θ), " +
				"    «composite sections», " +
				"    λi:I. β'(β(i)), " +
				"    «composite components»)"},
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
		C3 *Expr[CategoryOps[A, M]],
		J3 *Arrow2[A, Set[M], Bool],
		X3 *Expr[Set[I]],
		P3 *Expr[Fun3[I, A, Z, Bool]],
		a3 *Expr[Fun3[I, M, Z, Z]],
		F3 *Arrow[A, ModuleOps[B, H]],
		r3 *Arrow2[M, H, H],
		Θ2 *Expr[FunctorOps[A, M, A, M]],
		θ2 *Arrow2[A, E, H],
		β2 *Arrow[I, I],
		μ2 *Expr[Fun3[I, A, Z, Z]],
		n *Expr[Nat],
		γ *Expr[cochainTreeFamily],
		siteTransport, transport, root, coverage, points, presheaf Fact,
		siteTransport2, transport2, coverage3, points3, presheaf3, carrier Fact,
	) {
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(siteTransport, transport, coverage, points, presheaf, site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		coverage2, points2, presheaf2 := target[0], target[1], target[2]
		functor := category.IsomorphismOfCategoriesFunctor.Read(
			site_isomorphism.IsomorphismOfSitesCategories.Read(
				site_isomorphism.SiteTransportSites.Read(siteTransport)))
		V := b.TermAs[A]("Θ.obj(U)")
		imageRoot := b.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(root, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		Φ := b.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C, Θ', Θ)")
		φ := b.TermAs[Fun2[A, D, H]]("«composite sections»")
		indices := b.TermAs[Fun[I, I]]("λi:I. β'(β(i))")
		components := b.TermAs[Fun3[I, A, Z, Z]]("«composite components»")
		final := b.Have(
			"the composite carries U to the image of the image of U",
			"functor_compose(C, Θ', Θ).obj(U) = Θ'.obj(Θ.obj(U))",
			By(
				root,
				b.Conjuncts(
					category.FunctorComposeApply.At(C, Θ2, Θ),
					"the composite on objects",
					"the composite on morphisms")[0].At(U)))
		compositeSite := b.Have(
			"the composite of the site transports is a site transport",
			"site_transport(R, "+
				"    C, "+
				"    J, "+
				"    F, "+
				"    res, "+
				"    C'', "+
				"    J'', "+
				"    F'', "+
				"    res'', "+
				"    functor_compose(C, Θ', Θ), "+
				"    «composite sections»)",
			By(
				siteTransport,
				coverage,
				siteTransport2,
				site_isomorphism.TransportSiteCompose.At(
					R, C, J, F, res, C2, J2, F2, r2, Θ, θ, C3, J3, F3, r3, Θ2, θ2)))
		compositePoints := b.Have(
			"the composite of the points transports is a points transport",
			"site_points_transport(C, "+
				"    X, "+
				"    P, "+
				"    a, "+
				"    X'', "+
				"    P'', "+
				"    a'', "+
				"    functor_compose(C, Θ', Θ), "+
				"    λi:I. β'(β(i)), "+
				"    «composite components»)",
			By(
				functor,
				transport,
				transport2,
				At(
					site_isomorphism.SitePointsTransportCompose,
					C,
					C2,
					X,
					X2,
					X3,
					P,
					P2,
					P3,
					a,
					a2,
					a3,
					Θ,
					Θ2,
					β,
					β2,
					μ,
					μ2)))
		classes := b.Conjuncts(
			b.Simplified(GroupPremises(
				root,
				coverage,
				points,
				presheaf,
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U))),
			"trees lie in their classes",
			"classes are inhabited",
			"a tree of a class is a tree with that class")
		class := b.TermAs[treeClass]("γ(n)")
		τ, member := b.ObtainAs[germTree](
			"a tree τ of the class of γ in degree n",
			"∃τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). τ ∈ γ(n)",
			By(carrier, classes[1].At(class)))
		tree := b.Have(
			"τ is a tree",
			"τ ∈ «godementTrees»(n, U)",
			By(carrier, member, classes[2].At(class, τ)))
		τ2, first := b.ObtainAs[targetGermTree](
			"a transport τ' of τ",
			"∃τ':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). «treeTransport»(τ, τ')",
			By(
				transport,
				root,
				tree,
				At(
					godement_tree_transport.GodementTransportTreeWitness,
					C,
					X,
					P,
					a,
					F,
					X2,
					P2,
					a2,
					Θ,
					θ,
					β,
					μ,
					U,
					n,
					τ)))
		imageTree := b.Have(
			"τ' is a tree over the image of U",
			"τ' ∈ godement_trees(C', X', P', F', n, Θ.obj(U))",
			By(
				siteTransport,
				transport,
				root,
				tree,
				first,
				At(
					godement_tree_transport.GodementTransportTreeValid,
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
					τ,
					τ2)))
		firstValue := b.Have(
			"the first transport has in degree n the class of τ'",
			"«cochainTransport»(U, γ, n) = godement_class(R, C', X', P', a', F', res', n, Θ.obj(U), τ') ∧ "+
				"«cochainTransport»(U, γ, n) ∈ godement_module(R, C', X', P', a', F', res', n, Θ.obj(U)).carrier",
			By(
				siteTransport,
				transport,
				root,
				coverage,
				points,
				presheaf,
				coverage2,
				points2,
				presheaf2,
				carrier,
				member,
				first,
				At(
					godementTransportClassValue,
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
					γ,
					τ,
					τ2)))
		own := b.Have(
			"τ' is a tree of that class",
			"τ' ∈ «cochainTransport»(U, γ, n)",
			By(
				coverage2,
				points2,
				presheaf2,
				imageRoot,
				imageTree,
				firstValue,
				godement_trees.GodementTreeOwnClass.At(
					R, C2, J2, X2, P2, a2, F2, r2, n, V, τ2)))
		intermediate := b.TermAs[targetCochainTreeFamily]("«cochainTransport»(U, γ)")
		τ3, second := b.ObtainAs[thirdGermTree](
			"a transport τ'' of τ' along the second transport",
			"∃τ'':(prod(num, num → prod(I, Z)) → prod(A, prod(Z, H))). "+
				"∀q:prod(num, num → prod(I, Z)). "+
				"∀K:num. "+
				"    0 < K ∧ "+
				"    K ≤ n + 1 ∧ "+
				"    q ∈ godement_paths(X', P', Θ.obj(U), λw:prod(num, num → prod(I, Z)). fst(τ'(w)), K) ⇒ "+
				"    τ''(«pathImage»(β', μ', Θ.obj(U), λw:prod(num, num → prod(I, Z)). fst(τ'(w)), q)) = "+
				"    «nodeImage»(Θ', μ', θ', τ', q)",
			By(
				transport2,
				imageRoot,
				imageTree,
				At(
					godement_tree_transport.GodementTransportTreeWitness,
					C2,
					X2,
					P2,
					a2,
					F2,
					X3,
					P3,
					a3,
					Θ2,
					θ2,
					β2,
					μ2,
					V,
					n,
					τ2)))
		twice := b.Have(
			"the second transport has in degree n the class of τ''",
			"«second transport»(Θ.obj(U), «cochainTransport»(U, γ), n) = "+
				"godement_class(R, C'', X'', P'', a'', F'', res'', n, Θ'.obj(Θ.obj(U)), τ'')",
			By(
				siteTransport2,
				transport2,
				imageRoot,
				coverage2,
				points2,
				presheaf2,
				coverage3,
				points3,
				presheaf3,
				firstValue,
				own,
				second,
				At(
					godementTransportClassValue,
					R,
					C2,
					J2,
					X2,
					P2,
					a2,
					F2,
					r2,
					C3,
					J3,
					X3,
					P3,
					a3,
					F3,
					r3,
					Θ2,
					θ2,
					β2,
					μ2,
					V,
					n,
					intermediate,
					τ2,
					τ3)))
		composed := b.Have(
			"τ'' is a transport of τ along the composite",
			Statement{
				Binders: "∀p:prod(num, num → prod(I, Z)). ∀L:num.",
				Hypotheses: []string{
					"0 < L",
					"L ≤ n + 1",
					"p ∈ godement_paths(X, P, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), L)",
				},
				Conclusion: "τ''(«pathImage»(λi:I. β'(β(i)), " +
					"        «composite components», " +
					"        U, " +
					"        λw:prod(num, num → prod(I, Z)). fst(τ(w)), " +
					"        p)) = " +
					"«nodeImage»(functor_compose(C, Θ', Θ), «composite components», «composite sections», τ, p)",
			},
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				c.Show(
					"compose the two transports of trees",
					By(
						c.Assume(),
						transport,
						root,
						tree,
						first,
						second,
						At(godement_tree_transport.GodementTransportTreesCompose,
							C, X, P, a, F, X2, P2, a2, Θ, θ, β, μ, U, n, τ, τ2, τ3, Θ2, θ2, β2, μ2, p, L)))
			}))
		once := b.Have(
			"the composite transport has in degree n the class of τ''",
			"«composite transport»(U, γ, n) = "+
				"godement_class(R, C'', X'', P'', a'', F'', res'', n, functor_compose(C, Θ', Θ).obj(U), τ'')",
			By(
				compositeSite,
				compositePoints,
				root,
				coverage,
				points,
				presheaf,
				coverage3,
				points3,
				presheaf3,
				carrier,
				member,
				composed,
				At(godementTransportClassValue,
					R, C, J, X, P, a, F, res, C3, J3, X3, P3, a3, F3, r3, Φ, φ, indices, components, U, n, γ, τ, τ3)))
		b.Show(
			"the two classes are the class of τ'' over one object",
			By(once, twice, final))
	}),
})}

// godementTransportFixesClasses — a transport of a site to itself that fixes
// its objects, its sections, its indices and its lifts fixes every class:
// a tree of the class, with the sections off the leaves replaced by their
// images, is a transport of itself and represents the class.
var godementTransportFixesClasses = godementTransportFixesClassesThm{family.Add(registry.ProofEntry{
	Name: "godementTransportFixesClasses",
	Key:  "prop_f768a712ddbc17f",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → D). " +
			"∀β:(I → I). " +
			"∀μ:(I → A → Z → Z). " +
			"∀U:A. " +
			"∀n:num. " +
			"∀δ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
		Hypotheses: []string{
			"site_transport(R, C, J, F, res, C, J, F, res, Θ, θ)",
			"site_points_transport(C, X, P, a, X, P, a, Θ, β, μ)",
			"U ∈ C.objects",
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
			"∀W:A. W ∈ C.objects ⇒ Θ.obj(W) = W",
			"∀W:A. ∀s:D. W ∈ C.objects ∧ s ∈ F(W).carrier ⇒ θ(W, s) = s",
			"∀i:I. i ∈ X ⇒ β(i) = i",
			"∀i:I. ∀W:A. ∀z:Z. i ∈ X ∧ W ∈ C.objects ∧ z ∈ P(i, W) ⇒ μ(i, W, z) = z",
			"δ ∈ «godementTerm»(n, U).carrier",
		},
		Conclusion: "godement_complex_transport(R, " +
			"    C, " +
			"    X, " +
			"    P, " +
			"    a, " +
			"    F, " +
			"    res, " +
			"    X, " +
			"    P, " +
			"    Θ, " +
			"    θ, " +
			"    β, " +
			"    μ, " +
			"    U, " +
			"    λm:num. δ, " +
			"    n) = " +
			"δ",
		Abbrev: Abbrev{
			{Name: "fixed tree", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
				"λq:prod(num, num → prod(I, Z)). " +
				"    (fst(τ(q)), " +
				"        fst(snd(τ(q))), " +
				"        COND(fst(q) = n + 1, snd(snd(τ(q))), θ(fst(τ(q)), snd(snd(τ(q))))))"},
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
		Θ *Expr[FunctorOps[A, M, A, M]],
		θ *Arrow2[A, D, D],
		β *Arrow[I, I],
		μ *Expr[Fun3[I, A, Z, Z]],
		U *Expr[A],
		n *Expr[Nat],
		δ *Expr[treeClass],
		siteTransport, transport, root, coverage, points, presheaf Fact,
		objects, sections, indices, lifts, inTerm Fact,
	) {
		classes := b.Conjuncts(
			b.Simplified(GroupPremises(
				root,
				coverage,
				points,
				presheaf,
				At(godement_terms.GodementLevelClassRepresented, R, C, J, X, P, a, F, res, n, U))),
			"trees lie in their classes",
			"classes are inhabited",
			"a tree of a class is a tree with that class")
		τ, member := b.ObtainAs[germTree](
			"a tree τ of δ",
			"∃τ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). τ ∈ δ",
			By(inTerm, classes[1].At(δ)))
		tree := b.Have(
			"τ is a tree and δ its class",
			"τ ∈ «godementTrees»(n, U) ∧ δ = «godementClass»(n, U, τ)",
			By(inTerm, member, classes[2].At(δ, τ)))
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
		self := b.Have(
			"the tree τ with its inner sections replaced by their images is a transport of τ",
			"«treeTransport»(τ, «fixed tree»(τ))",
			Derive(func(c *Argument) {
				p, L := c.FixAs[liftPath]("p"), c.FixAs[Nat]("L")
				in := c.Conjuncts(
					c.Assume(),
					"L is positive",
					"L is at most n + 1",
					"p is a path of τ")
				length := c.Have(
					"p has length L",
					"fst(p) = L",
					By(in[2], At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				entries := c.Have(
					"the entries of p lift points of X to the objects before them",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < L",
						},
						Conclusion: "fst(snd(p, j)) ∈ X ∧ " +
							"snd(snd(p, j)) ∈ P(fst(snd(p, j)), COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))))",
					},
					By(in[2], At(godement_trees.GodementPathMembership, X, P, U, o, L, p)))
				tail := c.Have(
					"p is junk past L",
					"∀j:num. L ≤ j ⇒ snd(p, j) = junk",
					By(
						in[2],
						At(godement_trees.GodementPathMembership, X, P, U, o, L, p),
						carrier.TupleDef.At(c.TermAs[Nat]("fst(p)"), c.TermAs[Fun[Nat, pointLift]]("snd(p)")),
						nat_order.NotLessThan))
				fixed := c.Have(
					"the image of p is p",
					"«pathImage»(β, μ, U, λw:prod(num, num → prod(I, Z)). fst(τ(w)), p) = p",
					Derive(func(d *Argument) {
						image := d.Have(
							"entry by entry the image of p is p",
							"(λj:num. "+
								"    COND(j < fst(p), "+
								"        (β(fst(snd(p, j))), "+
								"            μ(fst(snd(p, j)), "+
								"                COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))), "+
								"                snd(snd(p, j)))), "+
								"        junk)) = "+
								"snd(p)",
							Funext(),
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								e.Cases(e.Term("j < fst(p)"))
								e.When(
									"an entry of p is fixed",
									func(f *Argument, active Fact) {
										below := f.Have(
											"the entry is below L and at most L",
											"j < L ∧ j ≤ L",
											ByArith(active, length))
										object := f.Have(
											"the entry lifts to an object of C",
											"COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))) ∈ C.objects",
											By(
												root,
												choices,
												in[1],
												in[2],
												below,
												At(
													godement_tree_transport.GodementPredecessorObject, C, X, P, U, o, b.TermAs[Nat]("n + 1"), L, p, j)))
										entry := f.Have(
											"its index is in X and its lift a lift to that object",
											"fst(snd(p, j)) ∈ X ∧ "+
												"snd(snd(p, j)) ∈ P(fst(snd(p, j)), COND(j = 0, U, fst(τ(godement_chain_prefix(p, j)))))",
											By(below, entries.At(j)))
										f.Show(
											"β and the component there fix it",
											Simp(Fwd(active)),
											By(
												entry,
												object,
												indices.At(f.TermAs[I]("fst(snd(p, j))")),
												lifts.At(
													f.TermAs[I]("fst(snd(p, j))"),
													f.TermAs[A]("COND(j = 0, U, fst(τ(godement_chain_prefix(p, j))))"),
													f.TermAs[Z]("snd(snd(p, j))")),
												pairs.PairEta.At(f.TermAs[pointLift]("snd(p, j)"))))
									})
								e.Otherwise(
									"past p both are junk",
									func(f *Argument, off Fact) {
										past := f.Have(
											"j is at least L",
											"L ≤ j",
											ByArith(off, length))
										f.Show(
											"p is junk there",
											Simp(Fwd(off)),
											By(past, tail.At(j)))
									})
							}))
						d.Show(
							"so the image of p is p",
							Simp(Fwd(image)),
							By(pairs.PairEta.At(p)))
					}))
				node := c.Have(
					"the node of τ at p is an object, a lift of the last point and, on a leaf, a section",
					"fst(τ(p)) ∈ C.objects ∧ "+
						"fst(snd(τ(p))) ∈ P(fst(snd(p, L - 1)), fst(τ(p))) ∧ "+
						"(L = n + 1 ⇒ snd(snd(τ(p))) ∈ F(fst(τ(p))).carrier)",
					By(in[0], in[1], in[2], tree, At(godement_trees.GodementTreeMembership, C, X, P, F, n, U, τ)))
				active := c.Have(
					"the last entry is an entry of p",
					"L - 1 < L",
					ByArith(in[0]))
				last := c.Have(
					"the last index of p is in X",
					"fst(snd(p, L - 1)) ∈ X",
					By(active, entries.At(c.TermAs[Nat]("L - 1"))))
				parts := c.Conjuncts(
					node,
					"the object",
					"the lift",
					"the leaf section")
				W := c.TermAs[A]("fst(τ(p))")
				c.Show(
					"Θ, the component and, on a leaf, θ fix the node",
					Simp(Fwd(fixed), Fwd(length), Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(
						parts[0],
						parts[1],
						parts[2],
						last,
						objects.At(W),
						lifts.At(c.TermAs[I]("fst(snd(p, L - 1))"), W, c.TermAs[Z]("fst(snd(τ(p)))")),
						sections.At(W, c.TermAs[D]("snd(snd(τ(p)))"))))
			}))
		fixedTree := b.TermAs[germTree]("«fixed tree»(τ)")
		image := b.Have(
			"the transport of δ is the class of the fixed tree over the image of U",
			"godement_complex_transport(R, C, X, P, a, F, res, X, P, Θ, θ, β, μ, U, λm:num. δ, n) = "+
				"godement_class(R, C, X, P, a, F, res, n, Θ.obj(U), «fixed tree»(τ))",
			By(
				siteTransport,
				transport,
				root,
				coverage,
				points,
				presheaf,
				inTerm,
				member,
				self,
				At(godementTransportClassValue,
					R, C, J, X, P, a, F, res, C, J, X, P, a, F, res, Θ, θ, β, μ, U, n,
					b.TermAs[cochainTreeFamily]("λm:num. δ"), τ, fixedTree)))
		leaves := b.Have(
			"the fixed tree has the nodes of τ and, on its leaves, the sections of τ",
			"∀c:prod(num, num → prod(I, Z)). "+
				"    fst(«fixed tree»(τ, c)) = fst(τ(c)) ∧ "+
				"    fst(snd(«fixed tree»(τ, c))) = fst(snd(τ(c))) ∧ "+
				"    (fst(c) = n + 1 ⇒ snd(snd(«fixed tree»(τ, c))) = snd(snd(τ(c))))",
			Derive(func(c *Argument) {
				c.FixAs[liftPath]("c")
				c.Cases(c.Term("fst(c) = n + 1"))
				c.When(
					"on a leaf the fixed tree keeps the section of τ",
					func(d *Argument, leaf Fact) {
						d.Show(
							"the node of the fixed tree is that of τ",
							Simp(Fwd(leaf), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Basic())
					})
				c.Otherwise(
					"inside the tree only the section changes",
					func(d *Argument, inner Fact) {
						d.Show(
							"the object and the lift are those of τ",
							Simp(Fwd(inner), Fwd(pairs.Fst), Fwd(pairs.Snd)),
							Basic())
					})
			}))
		same := b.Have(
			"the fixed tree has the class of τ",
			"«godementClass»(n, U, «fixed tree»(τ)) = «godementClass»(n, U, τ)",
			By(leaves, At(godement_trees.GodementClassLeafData, R, C, X, P, a, F, res, n, U, fixedTree, τ)))
		b.Show(
			"Θ fixes U, and the class of τ is δ",
			By(image, same, tree, objects.At(U), root))
	}),
})}

// godementTransportClassIsomorphism — the transport of classes of trees of
// degree n over U is an isomorphism of the modules of classes over U and
// over its image: it is linear, and the transport along the inverse is a
// two-sided inverse, since transporting there and back is transporting
// along a round trip, which fixes the classes.
var godementTransportClassIsomorphism = godementTransportClassIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "godementTransportClassIsomorphism",
	Key:  "prop_eb4fa38490aa4b07",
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
			"∀n:num.",
		Hypotheses: []string{
			"«siteTransport»",
			"«pointTransport»",
			"U ∈ C.objects",
			"coverage(C, J)",
			"«sitePoints»",
			"module_site_presheaf(R, C, F, res)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    «godementTerm»(n, U), " +
			"    «image term»(n, Θ.obj(U)), " +
			"    «classTransport»(n, U))",
		Abbrev: Abbrev{
			{Name: "image term", Text: "godement_module(R, C', X', P', a', F', res')"},
			{Name: "inverse", Text: "mk_functor(inverse_on(C.objects, Θ.obj), inverse_on(C.morphisms, Θ.map))"},
			{Name: "inverse sections", Text: "λV:A. " +
				"    inverse_on(F(inverse_on(C.objects, Θ.obj, V)).carrier, θ(inverse_on(C.objects, Θ.obj, V)))"},
			{Name: "inverse lifts", Text: "λj:I. λV:A. " +
				"    inverse_on(P(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)), " +
				"        μ(inverse_on(X, β, j), inverse_on(C.objects, Θ.obj, V)))"},
			{Name: "inverse transport", Text: "godement_complex_transport(R, " +
				"    C, " +
				"    X, " +
				"    P, " +
				"    a, " +
				"    F, " +
				"    res, " +
				"    X', " +
				"    P', " +
				"    «inverse», " +
				"    «inverse sections», " +
				"    inverse_on(X, β), " +
				"    «inverse lifts»)"},
			{Name: "back", Text: "λη:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))). " +
				"    «inverse transport»(Θ.obj(U), λm:num. η, n)"},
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
		siteTransport, transport, root, coverage, points, presheaf Fact,
	) {
		target := b.Conjuncts(
			b.Have(
				"the target has a coverage, a family of points and a presheaf of modules",
				"coverage(C', J') ∧ «targetSitePoints» ∧ module_site_presheaf(R, C', F', res')",
				By(siteTransport, transport, coverage, points, presheaf, site_isomorphism.SiteTransportTarget)),
			"the target coverage",
			"each target index is a point",
			"the target presheaf")
		coverage2, points2, presheaf2 := target[0], target[1], target[2]
		type Class = Set[germTree]
		type ImageClass = Set[targetGermTree]
		sites := site_isomorphism.SiteTransportSites.Read(siteTransport)
		iso := site_isomorphism.IsomorphismOfSitesCategories.Read(sites)
		functor := category.IsomorphismOfCategoriesFunctor.Read(iso)
		V := b.TermAs[A]("Θ.obj(U)")
		inverse := b.TermAs[FunctorOps[A, M, A, M]]("«inverse»")
		inverseSections := b.TermAs[Fun2[A, E, D]]("«inverse sections»")
		inverseIndices := b.TermAs[Fun[I, I]]("inverse_on(X, β)")
		inverseLifts := b.TermAs[Fun3[I, A, Z, Z]]("«inverse lifts»")
		imageRoot := b.Have(
			"the image of U is an object of C'",
			"Θ.obj(U) ∈ C'.objects",
			By(root, category.FunctorObjectImage.Read(functor).AsFact().At(U)))
		back := b.Have(
			"the inverse carries the image of U back to U",
			"«inverse».obj(Θ.obj(U)) = U",
			Simp(Fwd(category.FunctorObjDef)),
			By(
				root,
				category.IsomorphismOfCategoriesObjects.Read(iso),
				functions.InverseOnLeft.At(b.TermAs[Set[A]]("C.objects"), b.TermAs[Fun[A, A]]("Θ.obj"), U)))
		copresheaves := b.Have(
			"the points of X are copresheaves",
			"∀i:I. i ∈ X ⇒ site_copresheaf(C, P(i), a(i))",
			Derive(func(c *Argument) {
				c.FixAs[I]("i")
				point := c.Have(
					"i names a point of C",
					"site_point(C, J, P(i), a(i))",
					By(c.Assume(), points))
				c.Show(
					"its lifts are a copresheaf",
					By(site_points.FilteringFunctor.Read(site_points.SitePointFiltering.Read(point))))
			}))
		inverseSite := b.Have(
			"the inverse is a site transport back",
			"site_transport(R, C', J', F', res', C, J, F, res, «inverse», «inverse sections»)",
			By(
				coverage,
				presheaf,
				siteTransport,
				At(site_isomorphism.TransportSiteInverse, R, C, J, F, res, C2, J2, F2, r2, Θ, θ)))
		inversePoints := b.Have(
			"the inverse is a points transport back",
			"site_points_transport(C', X', P', a', X, P, a, «inverse», inverse_on(X, β), «inverse lifts»)",
			By(
				iso,
				copresheaves,
				transport,
				At(site_isomorphism.SitePointsTransportInverse, C, C2, X, P, a, X2, P2, a2, Θ, β, μ)))
		siteTrips := b.Conjuncts(
			GroupPremises(
				siteTransport, At(site_isomorphism.TransportRoundTrip, R, C, J, F, res, C2, J2, F2, r2, Θ, θ)),
			"there and back fixes the objects of C",
			"there and back fixes the morphisms of C",
			"there and back fixes the sections of F",
			"back and there fixes the objects of C'",
			"back and there fixes the morphisms of C'",
			"back and there fixes the sections of F'")
		pointTrips := b.Conjuncts(
			GroupPremises(
				iso,
				transport,
				At(site_isomorphism.SitePointsTransportRoundTrip, C, C2, X, P, a, X2, P2, a2, Θ, β, μ)),
			"there and back fixes the indices of X",
			"there and back fixes the lifts of X",
			"back and there fixes the indices of X'",
			"back and there fixes the lifts of X'")
		forward := b.Have(
			"the transport of classes is linear",
			"module_homomorphism(R, «godementTerm»(n, U), «image term»(n, Θ.obj(U)), «classTransport»(n, U))",
			By(
				siteTransport,
				transport,
				root,
				coverage,
				points,
				presheaf,
				coverage2,
				points2,
				presheaf2,
				At(
					godementTransportClassLinearity,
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
					n)))
		backward := b.Have(
			"the transport of classes along the inverse is linear",
			"module_homomorphism(R, «image term»(n, Θ.obj(U)), «godementTerm»(n, U), «back»)",
			By(
				inverseSite,
				inversePoints,
				imageRoot,
				coverage2,
				points2,
				presheaf2,
				coverage,
				points,
				presheaf,
				back,
				At(
					godementTransportClassLinearity,
					R,
					C2,
					J2,
					X2,
					P2,
					a2,
					F2,
					r2,
					C,
					J,
					X,
					P,
					a,
					F,
					res,
					inverse,
					inverseSections,
					inverseIndices,
					inverseLifts,
					V,
					n)))
		leftInverse := b.Have(
			"the inverse undoes the transport of a class over U",
			Statement{
				Binders:    "∀κ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))).",
				Hypotheses: []string{"κ ∈ «godementTerm»(n, U).carrier"},
				Conclusion: "«back»(«classTransport»(n, U, κ)) = κ",
			},
			Derive(func(c *Argument) {
				κ := c.FixAs[Class]("κ")
				member := c.Assume()
				constant := c.TermAs[cochainTreeFamily]("λm:num. κ")
				composite := c.Have(
					"the two transports compose to the transport along the round trip on C",
					"godement_complex_transport(R, "+
						"    C, "+
						"    X, "+
						"    P, "+
						"    a, "+
						"    F, "+
						"    res, "+
						"    X, "+
						"    P, "+
						"    functor_compose(C, «inverse», Θ), "+
						"    λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x)), "+
						"    λi:I. inverse_on(X, β, β(i)), "+
						"    λi:I. λW:A. λx:Z. «inverse lifts»(β(i), Θ.obj(W), μ(i, W, x)), "+
						"    U, "+
						"    λm:num. κ, "+
						"    n) = "+
						"«inverse transport»(Θ.obj(U), «cochainTransport»(U, λm:num. κ), n)",
					By(
						siteTransport,
						transport,
						root,
						coverage,
						points,
						presheaf,
						coverage2,
						points2,
						presheaf2,
						inverseSite,
						inversePoints,
						coverage,
						points,
						presheaf,
						member,
						At(godementTransportComposition,
							R, C, J, X, P, a, F, res, C2, J2, X2, P2, a2, F2, r2, Θ, θ, β, μ, U,
							C, J, X, P, a, F, res, inverse, inverseSections, inverseIndices, inverseLifts, n, constant)))
				coordinate := c.Have(
					"the inverse transport reads the transport only in degree n",
					"«inverse transport»(Θ.obj(U), «cochainTransport»(U, λm:num. κ), n) = "+
						"«back»(«classTransport»(n, U, κ))",
					By(At(godementTransportCoordinate,
						R, X2, P2, C, X, P, a, F, res, inverse, inverseSections, inverseIndices, inverseLifts, V, n,
						c.TermAs[targetCochainTreeFamily]("«cochainTransport»(U, λm:num. κ)"))))
				trip := c.Have(
					"the round trip on C is a site transport and a points transport of C to itself",
					"site_transport(R, "+
						"    C, "+
						"    J, "+
						"    F, "+
						"    res, "+
						"    C, "+
						"    J, "+
						"    F, "+
						"    res, "+
						"    functor_compose(C, «inverse», Θ), "+
						"    λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x))) ∧ "+
						"site_points_transport(C, "+
						"    X, "+
						"    P, "+
						"    a, "+
						"    X, "+
						"    P, "+
						"    a, "+
						"    functor_compose(C, «inverse», Θ), "+
						"    λi:I. inverse_on(X, β, β(i)), "+
						"    λi:I. λW:A. λx:Z. «inverse lifts»(β(i), Θ.obj(W), μ(i, W, x)))",
					By(
						coverage,
						siteTransport,
						inverseSite,
						functor,
						transport,
						inversePoints,
						site_isomorphism.TransportSiteCompose.At(
							R, C, J, F, res, C2, J2, F2, r2, Θ, θ, C, J, F, res, inverse, inverseSections),
						At(
							site_isomorphism.SitePointsTransportCompose,
							C,
							C2,
							X,
							X2,
							X,
							P,
							P2,
							P,
							a,
							a2,
							a,
							Θ,
							inverse,
							β,
							inverseIndices,
							μ,
							inverseLifts)))
				fixes := c.Have(
					"so it fixes κ",
					"godement_complex_transport(R, "+
						"    C, "+
						"    X, "+
						"    P, "+
						"    a, "+
						"    F, "+
						"    res, "+
						"    X, "+
						"    P, "+
						"    functor_compose(C, «inverse», Θ), "+
						"    λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x)), "+
						"    λi:I. inverse_on(X, β, β(i)), "+
						"    λi:I. λW:A. λx:Z. «inverse lifts»(β(i), Θ.obj(W), μ(i, W, x)), "+
						"    U, "+
						"    λm:num. κ, "+
						"    n) = "+
						"κ",
					By(
						trip,
						root,
						coverage,
						points,
						presheaf,
						siteTrips[0],
						siteTrips[2],
						pointTrips[0],
						pointTrips[1],
						member,
						At(godementTransportFixesClasses,
							R, C, J, X, P, a, F, res,
							c.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C, «inverse», Θ)"),
							c.TermAs[Fun2[A, D, D]]("λW:A. λx:D. «inverse sections»(Θ.obj(W), θ(W, x))"),
							c.TermAs[Fun[I, I]]("λi:I. inverse_on(X, β, β(i))"),
							c.TermAs[Fun3[I, A, Z, Z]]("λi:I. λW:A. λx:Z. «inverse lifts»(β(i), Θ.obj(W), μ(i, W, x))"),
							U, n, κ)))
				c.Show(
					"back after there is the round trip",
					By(Normalized, composite, coordinate, fixes))
			}))
		rightInverse := b.Have(
			"the transport undoes the inverse on a class over the image of U",
			Statement{
				Binders:    "∀η:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, E))).",
				Hypotheses: []string{"η ∈ «image term»(n, Θ.obj(U)).carrier"},
				Conclusion: "«classTransport»(n, U, «back»(η)) = η",
			},
			Derive(func(c *Argument) {
				η := c.FixAs[ImageClass]("η")
				member := c.Assume()
				constant := c.TermAs[targetCochainTreeFamily]("λm:num. η")
				composite := c.Have(
					"the two transports compose to the transport along the round trip on C'",
					"godement_complex_transport(R, "+
						"    C', "+
						"    X', "+
						"    P', "+
						"    a', "+
						"    F', "+
						"    res', "+
						"    X', "+
						"    P', "+
						"    functor_compose(C', Θ, «inverse»), "+
						"    λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y)), "+
						"    λj:I. β(inverse_on(X, β, j)), "+
						"    λj:I. λV:A. λy:Z. μ(inverse_on(X, β, j), «inverse».obj(V), «inverse lifts»(j, V, y)), "+
						"    Θ.obj(U), "+
						"    λm:num. η, "+
						"    n) = "+
						"«cochainTransport»(«inverse».obj(Θ.obj(U)), «inverse transport»(Θ.obj(U), λm:num. η), n)",
					By(
						inverseSite,
						inversePoints,
						imageRoot,
						coverage2,
						points2,
						presheaf2,
						coverage,
						points,
						presheaf,
						siteTransport,
						transport,
						coverage2,
						points2,
						presheaf2,
						member,
						At(
							godementTransportComposition,
							R,
							C2,
							J2,
							X2,
							P2,
							a2,
							F2,
							r2,
							C,
							J,
							X,
							P,
							a,
							F,
							res,
							inverse,
							inverseSections,
							inverseIndices,
							inverseLifts,
							V,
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
							n,
							constant)))
				coordinate := c.Have(
					"the transport reads the inverse transport only in degree n",
					"«cochainTransport»(U, «inverse transport»(Θ.obj(U), λm:num. η), n) = "+
						"«classTransport»(n, U, «back»(η))",
					By(At(godementTransportCoordinate,
						R, X, P, C2, X2, P2, a2, F2, r2, Θ, θ, β, μ, U, n,
						c.TermAs[cochainTreeFamily]("«inverse transport»(Θ.obj(U), λm:num. η)"))))
				trip := c.Have(
					"the round trip on C' is a site transport and a points transport of C' to itself",
					"site_transport(R, "+
						"    C', "+
						"    J', "+
						"    F', "+
						"    res', "+
						"    C', "+
						"    J', "+
						"    F', "+
						"    res', "+
						"    functor_compose(C', Θ, «inverse»), "+
						"    λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y))) ∧ "+
						"site_points_transport(C', "+
						"    X', "+
						"    P', "+
						"    a', "+
						"    X', "+
						"    P', "+
						"    a', "+
						"    functor_compose(C', Θ, «inverse»), "+
						"    λj:I. β(inverse_on(X, β, j)), "+
						"    λj:I. λV:A. λy:Z. μ(inverse_on(X, β, j), «inverse».obj(V), «inverse lifts»(j, V, y)))",
					By(
						coverage2,
						inverseSite,
						siteTransport,
						inversePoints,
						transport,
						category.IsomorphismOfCategoriesFunctor.Read(site_isomorphism.IsomorphismOfSitesCategories.Read(
							site_isomorphism.SiteTransportSites.Read(inverseSite))),
						site_isomorphism.TransportSiteCompose.At(
							R, C2, J2, F2, r2, C, J, F, res, inverse, inverseSections, C2, J2, F2, r2, Θ, θ),
						At(
							site_isomorphism.SitePointsTransportCompose,
							C2,
							C,
							X2,
							X,
							X2,
							P2,
							P,
							P2,
							a2,
							a,
							a2,
							inverse,
							Θ,
							inverseIndices,
							β,
							inverseLifts,
							μ)))
				fixes := c.Have(
					"so it fixes η",
					"godement_complex_transport(R, "+
						"    C', "+
						"    X', "+
						"    P', "+
						"    a', "+
						"    F', "+
						"    res', "+
						"    X', "+
						"    P', "+
						"    functor_compose(C', Θ, «inverse»), "+
						"    λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y)), "+
						"    λj:I. β(inverse_on(X, β, j)), "+
						"    λj:I. λV:A. λy:Z. μ(inverse_on(X, β, j), «inverse».obj(V), «inverse lifts»(j, V, y)), "+
						"    Θ.obj(U), "+
						"    λm:num. η, "+
						"    n) = "+
						"η",
					By(
						trip,
						imageRoot,
						coverage2,
						points2,
						presheaf2,
						siteTrips[3],
						siteTrips[5],
						pointTrips[2],
						pointTrips[3],
						member,
						godementTransportFixesClasses.At(
							R, C2, J2, X2, P2, a2, F2, r2,
							c.TermAs[FunctorOps[A, M, A, M]]("functor_compose(C', Θ, «inverse»)"),
							c.TermAs[Fun2[A, E, E]]("λV:A. λy:E. θ(«inverse».obj(V), «inverse sections»(V, y))"),
							c.TermAs[Fun[I, I]]("λj:I. β(inverse_on(X, β, j))"),
							c.TermAs[Fun3[I, A, Z, Z]](
								"λj:I. λV:A. λy:Z. μ(inverse_on(X, β, j), «inverse».obj(V), «inverse lifts»(j, V, y))"),
							V, n, η)))
				c.Show(
					"there after back is the round trip",
					By(composite, coordinate, fixes, back))
			}))
		transportClass := b.TermAs[Fun[Class, ImageClass]]("«classTransport»(n, U)")
		bijective := b.Have(
			"the two transports are inverse bijections of the modules of classes",
			"injective_on(«godementTerm»(n, U).carrier, «classTransport»(n, U)) ∧ "+
				"image(«classTransport»(n, U), «godementTerm»(n, U).carrier) = «image term»(n, Θ.obj(U)).carrier",
			By(
				leftInverse,
				rightInverse,
				module_homomorphism.HomIn.Read(forward),
				module_homomorphism.HomIn.Read(backward),
				functions.TwoSidedInverseBijection.At(
					b.TermAs[Set[Class]]("«godementTerm»(n, U).carrier"),
					b.TermAs[Set[ImageClass]]("«image term»(n, Θ.obj(U)).carrier"),
					transportClass,
					b.TermAs[Fun[ImageClass, Class]]("«back»"))))
		b.Show(
			"a linear bijection is an isomorphism",
			By(
				forward,
				bijective,
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					b.TermAs[ModuleOps[B, Class]]("«godementTerm»(n, U)"),
					b.TermAs[ModuleOps[B, ImageClass]]("«image term»(n, Θ.obj(U))"),
					transportClass)))
	}),
})}
