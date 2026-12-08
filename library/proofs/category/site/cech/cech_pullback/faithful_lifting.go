// faithful_lifting.go — Čech cochains pulled back along a faithful functor Θ
// that lifts tuples over U, on a family of morphisms into U: how a cochain of
// the pulled-back presheaf restricts and where it takes one value, and the
// comparison of Čech complexes pulling back gives, an isomorphism in every
// degree where Θ is one-to-one on the family and a cochain homotopy
// equivalence on any family.

package cech_pullback

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_refinement"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// pulledCochainRestricts — let Θ from C to D be a faithful functor that
// lifts tuples over U, S a family of morphisms into U, and β a cochain of G
// pulled back along Θ. If two tuples c and c' of S have the same members and
// the image of c' is the image of c pulled back along h, then β at c' is β
// at c restricted along h. The composites of c and c' are morphisms into U
// along whose images h and the identity of the image of the object of c'
// agree, so the two lift together to legs k and k' from one object
// (liftedLegs). Then c pulled back along k and c' pulled back along k' have
// the same members and legs with one image, so they are one, Θ being
// faithful, and β restricts along Θ(k) = h and along Θ(k'), an identity.
var pulledCochainRestricts = pulledCochainRestrictsThm{family.Add(registry.ProofEntry{
	Name: "pulledCochainRestricts",
	Key:  "prop_f92f0eebf86e8cfe",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀U:A. " +
			"∀p:num. " +
			"∀β:(prod(num, num → prod(M, M)) → E). " +
			"∀c c':prod(num, num → prod(M, M)). " +
			"∀h:N.",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"site_presheaf(D, λV:B. G(V).carrier, res)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"β ∈ «pulled terms»(p)",
			"c ∈ overlap_tuples(C, S, p)",
			"c' ∈ overlap_tuples(C, S, p)",
			"∀j:num. j ≤ p ⇒ fst(snd(c', j)) = fst(snd(c, j))",
			"h ∈ D.morphisms",
			"D.target(h) = Θ.obj(overlap_source(C, c))",
			"overlap_image(Θ, c') = overlap_pull(D, overlap_image(Θ, c), h)",
		},
		Conclusion: "β(c') = res(h, β(c))",
		Abbrev: Abbrev{
			{Name: "composite", Text: "C.compose(fst(snd(c, 0)), snd(snd(c, 0)))"},
			{Name: "composite'", Text: "C.compose(fst(snd(c, 0)), snd(snd(c', 0)))"},
			{Name: "unit'", Text: "D.identity(Θ.obj(overlap_source(C, c')))"},
		},
	}, func(
		arg *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		U *Expr[A],
		p *Expr[Nat],
		β *Arrow[overlapTuple, E],
		c, cPrime *Expr[overlapTuple],
		h *Expr[N],
		given Fact,
	) {
		assumptions := arg.Conjuncts(
			given,
			"Θ is a functor",
			"Θ is faithful",
			"Θ lifts tuples over U",
			"G is a presheaf on D",
			"S is a family of morphisms into U",
			"β is a cochain of degree p",
			"c is a tuple",
			"c' is a tuple",
			"with the members of c",
			"h is a morphism of D",
			"into the image of the object of c",
			"the image of c' is the image of c pulled back along h")
		sourceCategory := category.FunctorSourceCategory.Read(assumptions[0])
		targetCategory := category.FunctorTargetCategory.Read(assumptions[0])
		ends := category.FunctorMapEnds.Read(assumptions[0]).AsFact()
		composite := category.FunctorPreservesComposite.Read(assumptions[0]).AsFact()
		zero := arg.TermAs[Nat]("0")
		f0 := arg.TermAs[M]("fst(snd(c, 0))")
		g0, g0Prime := arg.TermAs[M]("snd(snd(c, 0))"), arg.TermAs[M]("snd(snd(c', 0))")
		θg0 := arg.TermAs[N]("Θ.map(snd(snd(c, 0)))")
		object := arg.TermAs[B]("Θ.obj(overlap_source(C, c'))")
		unit := arg.TermAs[N]("«unit'»")
		morphisms := arg.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(assumptions[4], set_basic.SubsetDef))
		degrees := arg.Have(
			"c and c' have degree p",
			"fst(c) = p ∧ fst(c') = p",
			By(
				assumptions[6],
				assumptions[7],
				cech_complex.InOverlapTuples.At(C, S, p, c),
				cech_complex.InOverlapTuples.At(C, S, p, cPrime)))
		legs := arg.Have(
			"Θ sends each leg of c' to Θ of the leg of c after h",
			"∀j:num. j ≤ p ⇒ Θ.map(snd(snd(c', j))) = D.compose(Θ.map(snd(snd(c, j))), h)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Show(
					"read the leg of the image of c' as a leg of the image of c pulled back",
					By(
						b.Assume(),
						assumptions[11],
						degrees,
						GroupPremises(
							assumptions[0], morphisms, assumptions[6], cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, p, c)),
						GroupPremises(
							assumptions[0],
							morphisms,
							assumptions[7],
							cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, p, cPrime)),
						cech_complex.OverlapPullIff.At(
							D,
							b.TermAs[Set[N]]("image(Θ.map, S)"),
							p,
							b.TermAs[imageTuple]("overlap_image(Θ, c')"),
							b.TermAs[imageTuple]("overlap_image(Θ, c)"),
							h),
						cech_complex.OverlapImageEntry.At(Θ, c, p, j),
						cech_complex.OverlapImageEntry.At(Θ, cPrime, p, j),
						pairs.Snd))
			}))
		first := arg.Have(
			"the first entries of c and c' have one member of S and legs from the objects of c and c'",
			"fst(snd(c', 0)) = fst(snd(c, 0)) ∧ "+
				"fst(snd(c, 0)) ∈ S ∧ "+
				"snd(snd(c, 0)) ∈ C.morphisms ∧ "+
				"snd(snd(c', 0)) ∈ C.morphisms ∧ "+
				"C.target(snd(snd(c, 0))) = C.source(fst(snd(c, 0))) ∧ "+
				"C.target(snd(snd(c', 0))) = C.source(fst(snd(c, 0))) ∧ "+
				"overlap_source(C, c) = C.source(snd(snd(c, 0))) ∧ "+
				"overlap_source(C, c') = C.source(snd(snd(c', 0)))",
			By(
				assumptions[8].At(zero),
				assumptions[6],
				assumptions[7],
				nat_order.ZeroLessEq.At(p),
				cech_complex.InOverlapTuples.At(C, S, p, c),
				cech_complex.InOverlapTuples.At(C, S, p, cPrime),
				cech_complex.OverlapSourceDef.At(C, c),
				cech_complex.OverlapSourceDef.At(C, cPrime)))
		square := arg.Have(
			"h starts at the image of the object of c', and carries "+
				"Θ of the composite of c to Θ of the composite of c'",
			"D.source(h) = Θ.obj(overlap_source(C, c')) ∧ "+
				"D.compose(Θ.map(«composite»), h) = Θ.map(«composite'»)",
			By(
				legs.At(zero),
				nat_order.ZeroLessEq.At(p),
				assumptions[9],
				assumptions[10],
				first,
				assumptions[4].At(f0),
				ends.At(g0),
				ends.At(g0Prime),
				ends.At(f0),
				composite.At(g0, f0),
				composite.At(g0Prime, f0),
				category.CompositeMorphism.Read(targetCategory).AsFact().At(h, θg0),
				category.Assoc.Read(targetCategory).AsFact().At(h, θg0, arg.TermAs[N]("Θ.map(fst(snd(c, 0)))"))))
		composites := arg.Have(
			"the composites of c and c' are morphisms into U from the objects of c and c'",
			"«composite» ∈ C.morphisms ∧ "+
				"C.source(«composite») = overlap_source(C, c) ∧ "+
				"C.target(«composite») = U ∧ "+
				"«composite'» ∈ C.morphisms ∧ "+
				"C.source(«composite'») = overlap_source(C, c') ∧ "+
				"C.target(«composite'») = U",
			By(
				first,
				assumptions[4].At(f0),
				category.CompositeMorphism.Read(sourceCategory).AsFact().At(g0, f0),
				category.CompositeMorphism.Read(sourceCategory).AsFact().At(g0Prime, f0)))
		objectIn := arg.Have(
			"the image of the object of c' is an object of D",
			"Θ.obj(overlap_source(C, c')) ∈ D.objects",
			By(
				GroupPremises(sourceCategory, assumptions[7], cech_complex.OverlapSourceObject.At(C, S, p, cPrime)),
				category.FunctorObjectImage.Read(assumptions[0]).AsFact().At(
					arg.TermAs[A]("overlap_source(C, c')"))))
		identity := arg.Conjuncts(
			GroupPremises(objectIn, category.IdentityMorphism.Read(targetCategory).AsFact().At(object)),
			"the identity of that image is a morphism of D",
			"from it",
			"to it")
		unitOf := arg.Have(
			"the identity there is a right unit for Θ of the composite of c'",
			"D.compose(Θ.map(«composite'»), «unit'») = Θ.map(«composite'»)",
			By(
				composites,
				ends.At(arg.TermAs[M]("«composite'»")),
				category.RightUnit.Read(targetCategory).AsFact().At(arg.TermAs[N]("Θ.map(«composite'»)"))))
		legsMeet := arg.Have(
			"h and that identity are legs from one object along which Θ of the two composites agree",
			"D.source(h) = D.source(«unit'») ∧ "+
				"D.target(h) = Θ.obj(C.source(«composite»)) ∧ "+
				"D.target(«unit'») = Θ.obj(C.source(«composite'»)) ∧ "+
				"D.compose(Θ.map(«composite»), h) = D.compose(Θ.map(«composite'»), «unit'»)",
			By(square, composites, identity[1], identity[2], assumptions[10], unitOf))
		k, kPrime, lifted := arg.Obtain2As[M, M](
			"Θ lifts h and the identity of the image of the object of c' to legs k and k' from one object",
			"∃k k':M. "+
				"    k ∈ C.morphisms ∧ "+
				"    k' ∈ C.morphisms ∧ "+
				"    C.source(k) = C.source(k') ∧ "+
				"    C.target(k) = overlap_source(C, c) ∧ "+
				"    C.target(k') = overlap_source(C, c') ∧ "+
				"    Θ.map(k) = h ∧ "+
				"    Θ.map(k') = «unit'»",
			By(
				Normalized,
				assumptions[0],
				assumptions[2],
				assumptions[9],
				identity[0],
				composites,
				legsMeet,
				liftedLegs.At(
					C,
					D,
					Θ,
					U,
					arg.TermAs[M]("«composite»"),
					arg.TermAs[M]("«composite'»"),
					h,
					unit)))
		agree := arg.Have(
			"after k and k' the legs of c and c' agree, Θ being faithful",
			"∀j:num. j ≤ p ⇒ C.compose(snd(snd(c', j)), k') = C.compose(snd(snd(c, j)), k)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				g, gPrime := b.TermAs[M]("snd(snd(c, j))"), b.TermAs[M]("snd(snd(c', j))")
				entry := b.Have(
					"the legs of c and c' at j are morphisms from their objects into the source of one member",
					"snd(snd(c, j)) ∈ C.morphisms ∧ "+
						"snd(snd(c', j)) ∈ C.morphisms ∧ "+
						"C.target(snd(snd(c, j))) = C.source(fst(snd(c, j))) ∧ "+
						"C.target(snd(snd(c', j))) = C.source(fst(snd(c, j))) ∧ "+
						"C.source(snd(snd(c, j))) = overlap_source(C, c) ∧ "+
						"C.source(snd(snd(c', j))) = overlap_source(C, c')",
					By(
						bound,
						assumptions[8].At(j),
						assumptions[6],
						assumptions[7],
						first,
						cech_complex.InOverlapTuples.At(C, S, p, c),
						cech_complex.InOverlapTuples.At(C, S, p, cPrime)))
				b.Show(
					"both composites have the image of the leg of c after h",
					By(
						legs.At(j),
						bound,
						entry,
						lifted,
						category.FaithfulFunctorDef.At(C, D, Θ),
						assumptions[1],
						category.CompositeMorphism.Read(sourceCategory).AsFact().At(k, g),
						category.CompositeMorphism.Read(sourceCategory).AsFact().At(kPrime, gPrime),
						composite.At(k, g),
						composite.At(kPrime, gPrime),
						ends.At(gPrime),
						category.RightUnit.Read(targetCategory).AsFact().At(b.TermAs[N]("Θ.map(snd(snd(c', j)))"))))
			}))
		pullTuple := arg.Have(
			"c' pulled back along k' is a tuple of degree p over the object of k'",
			"overlap_pull(C, c', k') ∈ overlap_tuples(C, S, p) ∧ "+
				"overlap_source(C, overlap_pull(C, c', k')) = C.source(k')",
			By(
				sourceCategory,
				morphisms,
				assumptions[7],
				lifted,
				cech_complex.OverlapPullTuple.At(C, S, p, cPrime, kPrime)))
		pulled := arg.Have(
			"c pulled back along k is c' pulled back along k'",
			"overlap_pull(C, c, k) = overlap_pull(C, c', k')",
			By(
				pullTuple,
				assumptions[6],
				assumptions[7],
				assumptions[8],
				agree,
				cech_complex.OverlapPullIff.At(
					C, S, p, arg.TermAs[overlapTuple]("overlap_pull(C, c', k')"), cPrime, kPrime),
				cech_complex.OverlapPullIff.At(C, S, p, arg.TermAs[overlapTuple]("overlap_pull(C, c', k')"), c, k)))
		cochain := arg.Conjuncts(
			arg.Simplified(assumptions[5], Fwd(cech_complex.InSiteCechTerms)),
			"β takes a section over each tuple",
			"β is the coordinate zero off them",
			"β commutes with pulling back")
		presheaf := arg.Conjuncts(
			arg.Unfolded(assumptions[3], site.SitePresheafDef),
			"D is a category",
			"restriction carries sections to sections",
			"restriction along an identity fixes a section",
			"restriction along a composite restricts twice")
		arg.Show(
			"β at c' is β at c restricted along Θ(k) = h, and restricted along Θ(k'), an identity",
			By(
				pulled,
				lifted,
				assumptions[6],
				assumptions[7],
				cochain[0].At(cPrime),
				cochain[2].At(c, k),
				cochain[2].At(cPrime, kPrime),
				objectIn,
				presheaf[2].At(object, arg.TermAs[E]("β(c')"))))
	}),
})}

// pulledCochainOneValue — along a faithful functor Θ that lifts tuples over
// U, a cochain β of G pulled back to a family S of morphisms into U takes one
// value on two tuples of S with the same members and the same image: the
// image of c' is the image of c pulled back along the identity of the image
// of the object of c, so β at c' is β at c restricted along that identity
// (pulledCochainRestricts), which fixes it.
var pulledCochainOneValue = pulledCochainOneValueThm{family.Add(registry.ProofEntry{
	Name: "pulledCochainOneValue",
	Key:  "prop_469b8c19e52ea47",
	Build: family.Theorem(Statement{
		Binders: "∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀U:A. " +
			"∀p:num. " +
			"∀β:(prod(num, num → prod(M, M)) → E). " +
			"∀c c':prod(num, num → prod(M, M)).",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"site_presheaf(D, λV:B. G(V).carrier, res)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"β ∈ «pulled terms»(p)",
			"c ∈ overlap_tuples(C, S, p)",
			"c' ∈ overlap_tuples(C, S, p)",
			"∀j:num. j ≤ p ⇒ fst(snd(c', j)) = fst(snd(c, j))",
			"overlap_image(Θ, c') = overlap_image(Θ, c)",
		},
		Conclusion: "β(c') = β(c)",
	}, func(
		arg *Argument,
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		U *Expr[A],
		p *Expr[Nat],
		β *Arrow[overlapTuple, E],
		c, cPrime *Expr[overlapTuple],
		given Fact,
	) {
		assumptions := arg.Conjuncts(
			given,
			"Θ is a functor",
			"Θ is faithful",
			"Θ lifts tuples over U",
			"G is a presheaf on D",
			"S is a family of morphisms into U",
			"β is a cochain of degree p",
			"c is a tuple",
			"c' is a tuple",
			"with the members of c",
			"and the image of c")
		sourceCategory := category.FunctorSourceCategory.Read(assumptions[0])
		targetCategory := category.FunctorTargetCategory.Read(assumptions[0])
		object := arg.TermAs[B]("Θ.obj(overlap_source(C, c))")
		unit := arg.TermAs[N]("D.identity(Θ.obj(overlap_source(C, c)))")
		morphisms := arg.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(assumptions[4], set_basic.SubsetDef))
		imageOfC := arg.Conjuncts(
			GroupPremises(
				assumptions[0], morphisms, assumptions[6], cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, p, c)),
			"the image of c is a tuple of the image family",
			"over the image of the object of c")
		objectIn := arg.Have(
			"the image of the object of c is an object of D",
			"Θ.obj(overlap_source(C, c)) ∈ D.objects",
			By(
				GroupPremises(sourceCategory, assumptions[6], cech_complex.OverlapSourceObject.At(C, S, p, c)),
				category.FunctorObjectImage.Read(assumptions[0]).AsFact().At(
					arg.TermAs[A]("overlap_source(C, c)"))))
		identity := arg.Conjuncts(
			GroupPremises(objectIn, category.IdentityMorphism.Read(targetCategory).AsFact().At(object)),
			"the identity of that object is a morphism of D",
			"from it",
			"to it")
		pulledBack := arg.Have(
			"the image of c' is the image of c pulled back along the identity",
			"overlap_image(Θ, c') = "+
				"overlap_pull(D, overlap_image(Θ, c), D.identity(Θ.obj(overlap_source(C, c))))",
			By(
				assumptions[9],
				imageOfC[1],
				GroupPremises(
					targetCategory,
					imageOfC[0],
					cech_complex.OverlapPullIdentity.At(
						D,
						arg.TermAs[Set[N]]("image(Θ.map, S)"),
						p,
						arg.TermAs[imageTuple]("overlap_image(Θ, c)")))))
		restricts := arg.Have(
			"β at c' is β at c restricted along the identity",
			"β(c') = res(D.identity(Θ.obj(overlap_source(C, c))), β(c))",
			By(
				GroupPremises(
					given,
					identity[0],
					identity[2],
					pulledBack,
					pulledCochainRestricts.At(C, D, Θ, G, res, S, U, p, β, c, cPrime, unit))))
		presheaf := arg.Conjuncts(
			arg.Unfolded(assumptions[3], site.SitePresheafDef),
			"D is a category",
			"restriction carries sections to sections",
			"restriction along an identity fixes a section",
			"restriction along a composite restricts twice")
		arg.Show(
			"restricting along an identity fixes a section",
			By(
				restricts,
				objectIn,
				assumptions[5],
				assumptions[6],
				cech_complex.InSiteCechTerms.At(
					C,
					arg.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»"),
					arg.TermAs[Fun2[M, E, E]]("«pulled restriction»"),
					S,
					p,
					β),
				presheaf[2].At(object, arg.TermAs[E]("β(c)"))))
	}),
})}

// CechPullbackIsomorphism — let Θ from C to D be a faithful functor that
// lifts tuples over U, one-to-one on a family S of morphisms into U, and G a
// presheaf of modules on D. Then in every degree, pulling Čech cochains back
// along Θ is an isomorphism from the cochains of G on the image of S onto
// those of G pulled back to S. Its inverse g reads a cochain of the
// pulled-back presheaf at a lift of each tuple of the image family. Two
// tuples of S with members of one image have the same members, Θ being
// one-to-one on S, so the cochain restricts along h from the lift of a tuple
// to the lift of that tuple pulled back along h (pulledCochainRestricts): g(β)
// is a cochain. A tuple t and the lift of its image have the same members and
// the same image, so a cochain takes one value on them
// (pulledCochainOneValue), and g is inverse to the pullback on both sides.
var CechPullbackIsomorphism = cechPullbackIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CechPullbackIsomorphism",
	Key:  "prop_661ee197ecb11269",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(H). " +
			"∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀U:A. " +
			"∀n:num.",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"module_site_presheaf(R, D, G, res)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
			"injective_on(S, Θ.map)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    complex_module(«image cech», n), " +
			"    complex_module(«pulled cech», n), " +
			"    «cech pullback»)",
	}, func(
		arg *Argument,
		R *Expr[RingOps[H]],
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		U *Expr[A],
		n *Expr[Nat],
		given Fact,
	) {
		assumptions := arg.Conjuncts(
			given,
			"Θ is a functor",
			"Θ is faithful",
			"Θ lifts tuples over U",
			"G is a presheaf of modules on D",
			"S is a family of morphisms into U",
			"Θ is one-to-one on S")
		images := arg.TermAs[Set[N]]("image(Θ.map, S)")
		pulled := arg.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»")
		pulledRes := arg.TermAs[Fun2[M, E, E]]("«pulled restriction»")
		sets := site.ModulePresheafSets.Read(assumptions[3])
		targetCategory := category.FunctorTargetCategory.Read(assumptions[0])
		injective := arg.Unfolded(assumptions[5], functions.InjectiveOnDef)
		morphisms := arg.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(assumptions[4], set_basic.SubsetDef))
		imageMorphisms := arg.Have(
			"the image family consists of morphisms of D",
			"image(Θ.map, S) ⊆ D.morphisms",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(morphisms, set_basic.SubsetDef, category.FunctorMapEnds.Read(assumptions[0])))
		imagesOf := arg.Have(
			"the image of a tuple of degree n of S is a tuple of the image family over the image of its object",
			Statement{
				Binders: "∀t:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"t ∈ overlap_tuples(C, S, n)",
				},
				Conclusion: "overlap_image(Θ, t) ∈ overlap_tuples(D, image(Θ.map, S), n) ∧ " +
					"overlap_source(D, overlap_image(Θ, t)) = Θ.obj(overlap_source(C, t))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[overlapTuple]("t")
				b.Show(
					"a functor carries tuples to tuples",
					By(b.Assume(), assumptions[0], morphisms, cech_complex.FunctorOverlapTuples.At(C, D, Θ, S, n, t)))
			}))
		oneMember := arg.Have(
			"two tuples of S of degree n whose images have the same "+
				"members have the same members, Θ being one-to-one on S",
			Statement{
				Binders: "∀c c':prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"c ∈ overlap_tuples(C, S, n)",
					"c' ∈ overlap_tuples(C, S, n)",
					"∀j:num. j ≤ n ⇒ fst(snd(overlap_image(Θ, c'), j)) = fst(snd(overlap_image(Θ, c), j))",
				},
				Conclusion: "∀j:num. j ≤ n ⇒ fst(snd(c', j)) = fst(snd(c, j))",
			},
			Derive(func(b *Argument) {
				c, cPrime := b.FixAs[overlapTuple]("c"), b.FixAs[overlapTuple]("c'")
				tuples := b.Conjuncts(
					b.Assume(),
					"c is a tuple",
					"c' is a tuple",
					"their images have the same members")
				j := b.FixAs[Nat]("j")
				bound := b.Assume()
				b.Show(
					"the members lie in S and have one image",
					By(
						bound,
						tuples[0],
						tuples[1],
						tuples[2].At(j),
						cech_complex.InOverlapTuples.At(C, S, n, c),
						cech_complex.InOverlapTuples.At(C, S, n, cPrime),
						cech_complex.OverlapImageEntry.At(Θ, c, n, j),
						cech_complex.OverlapImageEntry.At(Θ, cPrime, n, j),
						pairs.Fst,
						injective.At(b.TermAs[M]("fst(snd(c', j))"), b.TermAs[M]("fst(snd(c, j))"))))
			}))
		liftsExist := arg.Have(
			"every tuple of degree n of the image family lifts to a tuple of S",
			Statement{
				Binders: "∀y:prod(num, num → prod(N, N)).",
				Hypotheses: []string{
					"y ∈ overlap_tuples(D, image(Θ.map, S), n)",
				},
				Conclusion: "∃c:prod(num, num → prod(M, M)). c ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, c) = y",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[imageTuple]("y")
				b.Show(
					"Θ lifts tuples over U",
					By(b.Assume(), assumptions[2], assumptions[4], imageTuplesLift.At(C, D, Θ, U, S, n, y)))
			}))
		_, lifted := arg.ObtainAs[Fun[imageTuple, overlapTuple]](
			"choose a lift of every tuple of degree n of the image family",
			"∃lift:(prod(num, num → prod(N, N)) → prod(num, num → prod(M, M))). "+
				"∀y:prod(num, num → prod(N, N)). "+
				"    y ∈ overlap_tuples(D, image(Θ.map, S), n) ⇒ "+
				"    lift(y) ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, lift(y)) = y",
			By(liftsExist))
		_, gDef := arg.LetAs[Fun2[Fun[overlapTuple, E], imageTuple, E]](
			"g",
			"λβ:(prod(num, num → prod(M, M)) → E). λy:prod(num, num → prod(N, N)). "+
				"    COND(y ∈ overlap_tuples(D, image(Θ.map, S), n), β(lift(y)), G(overlap_source(D, y)).zero)")
		at := arg.Have(
			"at a tuple of degree n of the image family, g reads β at its lift",
			Statement{
				Binders: "∀β:(prod(num, num → prod(M, M)) → E). ∀y:prod(num, num → prod(N, N)).",
				Hypotheses: []string{
					"y ∈ overlap_tuples(D, image(Θ.map, S), n)",
				},
				Conclusion: "g(β, y) = β(lift(y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[overlapTuple, E]]("β")
				b.FixAs[imageTuple]("y")
				b.Show(
					"the condition of g holds",
					Simp(Fwd(gDef), Fwd(b.Assume())),
					Basic())
			}))
		off := arg.Have(
			"off the tuples of degree n, g is the coordinate zero",
			Statement{
				Binders: "∀β:(prod(num, num → prod(M, M)) → E). ∀y:prod(num, num → prod(N, N)).",
				Hypotheses: []string{
					"y ∉ overlap_tuples(D, image(Θ.map, S), n)",
				},
				Conclusion: "g(β, y) = G(overlap_source(D, y)).zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[overlapTuple, E]]("β")
				b.FixAs[imageTuple]("y")
				b.Show(
					"the condition of g fails",
					Simp(Fwd(gDef), Fwd(b.Assume())),
					Basic())
			}))
		cochains := arg.Have(
			"g carries cochains of degree n of the pulled-back presheaf to cochains of degree n of G",
			Statement{
				Binders: "∀β:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"β ∈ «pulled terms»(n)",
				},
				Conclusion: "g(β) ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
			},
			Derive(func(b *Argument) {
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				member := b.Assume()
				natural := b.Have(
					"g commutes with pulling a tuple back",
					Statement{
						Binders: "∀y:prod(num, num → prod(N, N)). ∀h:N.",
						Hypotheses: []string{
							"y ∈ overlap_tuples(D, image(Θ.map, S), n)",
							"h ∈ D.morphisms",
							"D.target(h) = overlap_source(D, y)",
						},
						Conclusion: "g(β, overlap_pull(D, y, h)) = res(h, g(β, y))",
					},
					Derive(func(c *Argument) {
						y, h := c.FixAs[imageTuple]("y"), c.FixAs[N]("h")
						in := c.Assume()
						tuple := c.Conjuncts(
							in,
							"y is a tuple of degree n",
							"h is a morphism of D",
							"h ends at the object of y")
						pulledY := c.TermAs[imageTuple]("overlap_pull(D, y, h)")
						lift, liftPrime :=
							c.TermAs[overlapTuple]("lift(y)"), c.TermAs[overlapTuple]("lift(overlap_pull(D, y, h))")
						pulledTuple := c.Have(
							"y pulled back along h is a tuple of degree n",
							"overlap_pull(D, y, h) ∈ overlap_tuples(D, image(Θ.map, S), n)",
							By(in, targetCategory, imageMorphisms, cech_complex.OverlapPullTuple.At(D, images, n, y, h)))
						liftOfY := c.Have(
							"the lift of y is a tuple of degree n with image y",
							"lift(y) ∈ overlap_tuples(C, S, n) ∧ overlap_image(Θ, lift(y)) = y",
							By(tuple[0], lifted.At(y)))
						liftOfPulled := c.Have(
							"the lift of y pulled back is a tuple of degree n with that image",
							"lift(overlap_pull(D, y, h)) ∈ overlap_tuples(C, S, n) ∧ "+
								"overlap_image(Θ, lift(overlap_pull(D, y, h))) = overlap_pull(D, y, h)",
							By(pulledTuple, lifted.At(pulledY)))
						sameMembers := c.Have(
							"the two lifts have the same members, y pulled back keeping the members of y",
							"∀j:num. j ≤ n ⇒ fst(snd(lift(overlap_pull(D, y, h)), j)) = fst(snd(lift(y), j))",
							By(
								liftOfY,
								liftOfPulled,
								pulledTuple,
								tuple[0],
								cech_complex.OverlapPullIff.At(D, images, n, pulledY, y, h),
								oneMember.At(lift, liftPrime)))
						c.Show(
							"β at the lift of y pulled back is β at the lift of y restricted along h",
							By(
								tuple[0],
								pulledTuple,
								at.At(β, y),
								at.At(β, pulledY),
								GroupPremises(
									assumptions[0],
									assumptions[1],
									assumptions[2],
									sets,
									assumptions[4],
									member,
									liftOfY,
									liftOfPulled,
									sameMembers,
									tuple[1],
									c.Have(
										"h ends at the image of the object of the lift of y",
										"D.target(h) = Θ.obj(overlap_source(C, lift(y)))",
										By(Normalized, tuple[2], liftOfY, imagesOf.At(lift))),
									c.Have(
										"the lift of y pulled back along h has as image the image of the lift of y, pulled back along h",
										"overlap_image(Θ, lift(overlap_pull(D, y, h))) = overlap_pull(D, overlap_image(Θ, lift(y)), h)",
										By(Normalized, liftOfY, liftOfPulled)),
									pulledCochainRestricts.At(C, D, Θ, G, res, S, U, n, β, lift, liftPrime, h))))
					}))
				laws := b.Conjuncts(
					b.Simplified(member, Fwd(cech_complex.InSiteCechTerms)),
					"β takes a section over each tuple",
					"β is the coordinate zero off them",
					"β commutes with pulling back")
				onTuple := b.Have(
					"at a tuple of degree n, g takes a section over its object",
					Statement{
						Binders: "∀y:prod(num, num → prod(N, N)).",
						Hypotheses: []string{
							"y ∈ overlap_tuples(D, image(Θ.map, S), n)",
						},
						Conclusion: "g(β, y) ∈ G(overlap_source(D, y)).carrier",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[imageTuple]("y")
						lift := c.TermAs[overlapTuple]("lift(y)")
						c.Show(
							"the lift is a tuple over an object whose image the tuple lives over",
							By(c.Assume(), at.At(β, y), lifted.At(y), laws[0].At(lift), imagesOf.At(lift)))
					}))
				b.Show(
					"the three laws of a cochain of degree n",
					By(
						onTuple,
						off,
						natural,
						cech_complex.InSiteCechTerms.At(D, G, res, images, n, b.TermAs[Fun[imageTuple, E]]("g(β)"))))
			}))
		left := arg.Have(
			"g undoes the pullback on the cochains of the image family",
			Statement{
				Binders: "∀α:(prod(num, num → prod(N, N)) → E).",
				Hypotheses: []string{
					"α ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
				},
				Conclusion: "g(«cech pullback»(α)) = α",
			},
			Derive(func(b *Argument) {
				α := b.FixAs[Fun[imageTuple, E]]("α")
				member := b.Assume()
				αPulled := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)")
				agree := b.Have(
					"at a tuple of degree n of the image family, g reads "+
						"the pullback of α at the lift, which is α there",
					Statement{
						Binders: "∀y:prod(num, num → prod(N, N)).",
						Hypotheses: []string{
							"y ∈ overlap_tuples(D, image(Θ.map, S), n)",
						},
						Conclusion: "g(«cech pullback»(α), y) = α(y)",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[imageTuple]("y")
						c.Show(
							"the pullback reads α at the image of the lift, which is the tuple",
							By(
								c.Assume(),
								at.At(αPulled, y),
								lifted.At(y),
								cechPullbackAt.At(C, Θ, G, S, n, α, c.TermAs[overlapTuple]("lift(y)"))))
					}))
				b.Show(
					"two cochains of degree n of the image family that agree at its tuples are one",
					By(
						member,
						agree,
						GroupPremises(
							GroupPremises(assumptions[0], morphisms, member, cechPullbackTerms.At(C, D, Θ, G, res, S, n, α)),
							cochains.At(αPulled)),
						cech_complex.CechCochainExtensionality.At(
							D, G, res, images, n, b.TermAs[Fun[imageTuple, E]]("g(«cech pullback»(α))"), α)))
			}))
		right := arg.Have(
			"the pullback undoes g on the cochains of the pulled-back presheaf",
			"∀β:(prod(num, num → prod(M, M)) → E). β ∈ «pulled terms»(n) ⇒ «cech pullback»(g(β)) = β",
			Derive(func(b *Argument) {
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				member := b.Assume()
				gβ := b.TermAs[Fun[imageTuple, E]]("g(β)")
				back := b.Have(
					"the pullback of g(β) is a cochain of degree n",
					"«cech pullback»(g(β)) ∈ «pulled terms»(n)",
					By(
						assumptions[0],
						morphisms,
						member,
						cochains.At(β),
						cechPullbackTerms.At(C, D, Θ, G, res, S, n, gβ)))
				agree := b.Have(
					"at a tuple of degree n the pullback of g(β) is β",
					"∀t:prod(num, num → prod(M, M)). t ∈ overlap_tuples(C, S, n) ⇒ «cech pullback»(g(β), t) = β(t)",
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						valid := c.Assume()
						image := c.TermAs[imageTuple]("overlap_image(Θ, t)")
						lift := c.TermAs[overlapTuple]("lift(overlap_image(Θ, t))")
						imageOfT := GroupPremises(valid, imagesOf.At(t))
						liftOfImage := c.Have(
							"the lift of the image of t is a tuple of degree n with that image",
							"lift(overlap_image(Θ, t)) ∈ overlap_tuples(C, S, n) ∧ "+
								"overlap_image(Θ, lift(overlap_image(Θ, t))) = overlap_image(Θ, t)",
							By(imageOfT, lifted.At(image)))
						sameMembers := c.Have(
							"t and the lift of its image have the same members",
							"∀j:num. j ≤ n ⇒ fst(snd(t, j)) = fst(snd(lift(overlap_image(Θ, t)), j))",
							By(liftOfImage, valid, oneMember.At(lift, t)))
						c.Show(
							"the pullback reads β at the lift of the image of t, which has the members and the image of t",
							By(
								valid,
								imageOfT,
								cechPullbackAt.At(C, Θ, G, S, n, gβ, t),
								at.At(β, image),
								GroupPremises(
									assumptions[0],
									assumptions[1],
									assumptions[2],
									sets,
									assumptions[4],
									member,
									liftOfImage,
									valid,
									sameMembers,
									pulledCochainOneValue.At(C, D, Θ, G, res, S, U, n, β, lift, t))))
					}))
				b.Show(
					"two cochains of degree n that agree at the tuples of degree n are one",
					By(
						back,
						member,
						agree,
						cech_complex.CechCochainExtensionality.At(
							C, pulled, pulledRes, S, n, b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(g(β))"), β)))
			}))
		imageCech := arg.TermAs[chain_complex.ComplexOps[H, Fun[imageTuple, E]]]("«image cech»")
		pulledCech := arg.TermAs[chain_complex.ComplexOps[H, Fun[overlapTuple, E]]]("«pulled cech»")
		carriers := arg.Have(
			"the modules of degree n of the two complexes have the Čech cochains of degree n as carriers",
			"complex_module(«image cech», n).carrier = site_cech_terms(D, G, res, image(Θ.map, S), n) ∧ "+
				"complex_module(«pulled cech», n).carrier = «pulled terms»(n)",
			By(
				cech_complex.CechDegreeOperations.At(R, D, G, res, images, n),
				cech_complex.CechDegreeOperations.At(R, C, pulled, pulledRes, S, n)))
		linear := arg.Have(
			"pulling back is linear in degree n",
			"module_homomorphism(R, "+
				"    complex_module(«image cech», n), "+
				"    complex_module(«pulled cech», n), "+
				"    «cech pullback»)",
			By(
				GroupPremises(
					assumptions[0], assumptions[3], morphisms, CechPullbackCochainMap.At(R, C, D, Θ, G, res, S)),
				cochain_complex.CochainMapHom.At(
					R,
					imageCech,
					pulledCech,
					arg.TermAs[Fun2[Nat, Fun[imageTuple, E], Fun[overlapTuple, E]]]("λm:num. «cech pullback»"),
					n)))
		oneToOne := arg.Have(
			"pulling back is one-to-one on the cochains of degree n, g undoing it",
			"injective_on(complex_module(«image cech», n).carrier, «cech pullback»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				α, αPrime := b.FixAs[Fun[imageTuple, E]]("α"), b.FixAs[Fun[imageTuple, E]]("α'")
				b.Show(
					"each is g of its pullback",
					By(b.Assume(), carriers, left.At(α), left.At(αPrime)))
			}))
		onto := arg.Have(
			"every cochain of degree n of the pulled-back presheaf is the pullback of its image under g",
			"image(«cech pullback», complex_module(«image cech», n).carrier) = "+
				"complex_module(«pulled cech», n).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				b.Iff()
				b.Forward(
					"the pullback of a cochain is a cochain",
					func(c *Argument, in Fact) {
						c.Show(
							"pulling back carries the carrier into the carrier",
							BySets(in, c.Unfolded(linear, module_homomorphism.ModuleHomomorphismDef)))
					})
				b.Backward(
					"a cochain of the pulled-back presheaf is the pullback of g of it",
					func(c *Argument, member Fact) {
						c.Show(
							"g of it is a cochain of the image family with that pullback",
							By(
								member,
								carriers,
								cochains.At(β),
								right.At(β),
								set_basic.InImage.At(
									c.TermAs[Fun[Fun[imageTuple, E], Fun[overlapTuple, E]]]("«cech pullback»"),
									c.TermAs[Set[Fun[imageTuple, E]]]("complex_module(«image cech», n).carrier"),
									β)))
					})
			}))
		arg.Show(
			"a linear bijection between the modules of degree n",
			By(
				linear,
				oneToOne,
				onto,
				module_homomorphism.ModuleIsomorphismDef.At(
					R,
					arg.TermAs[ModuleOps[H, Fun[imageTuple, E]]]("complex_module(«image cech», n)"),
					arg.TermAs[ModuleOps[H, Fun[overlapTuple, E]]]("complex_module(«pulled cech», n)"),
					arg.TermAs[Fun[Fun[imageTuple, E], Fun[overlapTuple, E]]]("«cech pullback»"))))
	}),
})}

// CechPullbackHomotopyEquivalence — let Θ from C to D be a faithful functor
// that lifts tuples over U, S a family of morphisms of C into U, and G a
// presheaf of modules on D. Then pulling Čech cochains back along Θ is a
// cochain homotopy equivalence from the Čech complex of G on the image of S
// to that of G pulled back to S, and so an isomorphism on cohomology in
// every degree. A section of Θ over S picks a subfamily T on which Θ is
// one-to-one, with the image of S; there the pullback is an isomorphism
// (CechPullbackIsomorphism). Its inverse after restriction from S to T is a
// homotopy inverse: one way round it is the identity, the other reads a
// cochain at a tuple with the image of t and members of T. The prism of two
// refinements (cechRefinementHomotopy) does not serve for the second: without
// fullness S need not refine T, so the prism is lifted tuple by tuple, and
// the prism of lifted tuples makes it homotopic to the identity
// (cechLiftedPrism).
var CechPullbackHomotopyEquivalence = cechPullbackHomotopyEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "CechPullbackHomotopyEquivalence",
	Key:  "prop_183bbd19e8cbf03a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(H). " +
			"∀C:category_ops(A, M). " +
			"∀D:category_ops(B, N). " +
			"∀Θ:functor_ops(A, M, B, N). " +
			"∀G:(B → module_ops(H, E)). " +
			"∀res:(N → E → E). " +
			"∀S:set(M). " +
			"∀U:A.",
		Hypotheses: []string{
			"functor(C, D, Θ)",
			"faithful_functor(C, D, Θ)",
			"«lifting»",
			"module_site_presheaf(R, D, G, res)",
			"∀f:M. f ∈ S ⇒ f ∈ C.morphisms ∧ C.target(f) = U",
		},
		Conclusion: "(∃g:(num → (prod(num, num → prod(M, M)) → E) → prod(num, num → prod(N, N)) → E). " +
			"    cochain_homotopy_equivalence(R, «image cech», «pulled cech», λn:num. «cech pullback», g)) ∧ " +
			"(∀n:num. " +
			"    module_isomorphism(R, " +
			"        cohomology_module(«image cech», n), " +
			"        cohomology_module(«pulled cech», n), " +
			"        cohomology_map(«pulled cech», λm:num. «cech pullback», n)))",
		Abbrev: Abbrev{
			{Name: "representative", Text: "λf:M. inverse_on(S, Θ.map, Θ.map(f))"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[H]],
		C *Expr[CategoryOps[A, M]],
		D *Expr[CategoryOps[B, N]],
		Θ *Expr[FunctorOps[A, M, B, N]],
		G *Arrow[B, ModuleOps[H, E]],
		res *Arrow2[N, E, E],
		S *Expr[Set[M]],
		U *Expr[A],
		given Fact,
	) {
		assumptions := arg.Conjuncts(
			given,
			"Θ is a functor",
			"Θ is faithful",
			"Θ lifts tuples over U",
			"G is a presheaf of modules on D",
			"S is a family of morphisms into U")
		images := arg.TermAs[Set[N]]("image(Θ.map, S)")
		pulled := arg.TermAs[Fun[A, ModuleOps[H, E]]]("«pulled presheaf»")
		pulledRes := arg.TermAs[Fun2[M, E, E]]("«pulled restriction»")
		θmap := arg.TermAs[Fun[M, N]]("Θ.map")
		identityRefinement := arg.TermAs[Fun[M, Prod[M, M]]]("«identity refinement»")
		sourceCategory := category.FunctorSourceCategory.Read(assumptions[0])
		targetCategory := category.FunctorTargetCategory.Read(assumptions[0])
		morphisms := arg.Have(
			"S consists of morphisms",
			"S ⊆ C.morphisms",
			By(assumptions[4], set_basic.SubsetDef))
		imageMorphisms := arg.Have(
			"the image family consists of morphisms of D",
			"image(Θ.map, S) ⊆ D.morphisms",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(morphisms, set_basic.SubsetDef, category.FunctorMapEnds.Read(assumptions[0])))
		pulledPresheaf := arg.Have(
			"G pulled back is a presheaf of modules on C",
			"module_site_presheaf(R, C, «pulled presheaf», «pulled restriction»)",
			By(assumptions[0], assumptions[3], site.ModulePresheafPullback.At(R, C, D, Θ, G, res)))
		chosen := arg.Have(
			"the section picks for each member of S a member of S with the same image",
			"∀f:M. f ∈ S ⇒ «representative»(f) ∈ S ∧ Θ.map(«representative»(f)) = Θ.map(f)",
			Derive(func(b *Argument) {
				f := b.FixAs[M]("f")
				image := b.TermAs[N]("Θ.map(f)")
				b.Show(
					"f is a preimage of its own image",
					By(
						b.Assume(),
						set_image.FunInImage.At(θmap, S, f),
						functions.InverseOnIn.At(S, θmap, image),
						functions.InverseOnRight.At(S, θmap, image)))
			}))
		T, TDef := arg.LetAs[Set[M]]("T", "image(«representative», S)")
		inT := arg.Have(
			"the representatives form T, inside S",
			"(∀f:M. f ∈ S ⇒ «representative»(f) ∈ T) ∧ T ⊆ S",
			TDef.Rw(),
			By(chosen, set_image.ImageSubsetIff, set_image.FunInImage))
		oneToOne := arg.Have(
			"Θ is one-to-one on T, the representative of f depending on Θ(f) alone",
			"injective_on(T, Θ.map)",
			TDef.Rw(),
			By(chosen, functions.InjectiveOnDef, set_basic.InImage))
		sameImage := arg.Have(
			"T has the image of S",
			"image(Θ.map, T) = image(Θ.map, S)",
			TDef.Rw(),
			BySets(chosen))
		tParts := arg.Conjuncts(
			inT,
			"each representative lies in T",
			"T lies in S")
		intoU := arg.Have(
			"T is a family of morphisms into U",
			"(∀f:M. f ∈ T ⇒ f ∈ C.morphisms ∧ C.target(f) = U) ∧ T ⊆ C.morphisms",
			By(tParts[1], assumptions[4], morphisms, set_basic.SubsetDef))
		tuplesOfT := arg.Have(
			"a tuple of S with its members in T is a tuple of T, and a tuple of T is one of S",
			"∀n:num. ∀t:prod(num, num → prod(M, M)). "+
				"    (t ∈ overlap_tuples(C, S, n) ∧ (∀j:num. j ≤ n ⇒ fst(snd(t, j)) ∈ T) ⇒ "+
				"        t ∈ overlap_tuples(C, T, n)) ∧ "+
				"    (t ∈ overlap_tuples(C, T, n) ⇒ t ∈ overlap_tuples(C, S, n))",
			Derive(func(b *Argument) {
				n, t := b.FixAs[Nat]("n"), b.FixAs[overlapTuple]("t")
				b.Show(
					"the conditions on a tuple differ only in the family of its members",
					By(
						tParts[1],
						set_basic.SubsetDef,
						cech_complex.InOverlapTuples.At(C, S, n, t),
						cech_complex.InOverlapTuples.At(C, T, n, t)))
			}))
		imageComplex := arg.Have(
			"the Čech cochains of G on the image family form a complex",
			"cochain_complex(R, «image cech»)",
			By(assumptions[3], imageMorphisms, cech_complex.SiteCechComplex.At(R, D, G, res, images)))
		pulledComplex := arg.Have(
			"the Čech cochains of the pulled-back presheaf on S form a complex",
			"cochain_complex(R, «pulled cech»)",
			By(pulledPresheaf, morphisms, cech_complex.SiteCechComplex.At(R, C, pulled, pulledRes, S)))
		imageCech := arg.TermAs[chain_complex.ComplexOps[H, Fun[imageTuple, E]]]("«image cech»")
		pulledCech := arg.TermAs[chain_complex.ComplexOps[H, Fun[overlapTuple, E]]]("«pulled cech»")
		cechT := arg.TermAs[chain_complex.ComplexOps[H, Fun[overlapTuple, E]]](
			"site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T)")
		pullbackT := arg.TermAs[Fun2[Nat, Fun[imageTuple, E], Fun[overlapTuple, E]]](
			"λn:num. site_cech_pullback(C, Θ, G, T)")
		termsOf := arg.Have(
			"the terms of the three complexes are the Čech cochains",
			"«image cech».terms = site_cech_terms(D, G, res, image(Θ.map, S)) ∧ "+
				"«pulled cech».terms = «pulled terms» ∧ "+
				"site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T).terms = "+
				"site_cech_terms(C, «pulled presheaf», «pulled restriction», T)",
			Simp(Fwd(cech_complex.SiteCechComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		isoT := arg.Have(
			"Θ is one-to-one on T, so in every degree pulling back to T is an isomorphism",
			"∀n:num. "+
				"    module_isomorphism(R, "+
				"        complex_module(«image cech», n), "+
				"        complex_module(site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T), n), "+
				"        site_cech_pullback(C, Θ, G, T))",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.Show(
					"pulling back to T is an isomorphism in degree n, "+
						"Θ being one-to-one on T, which has the image of S",
					sameImage.RwRev(),
					By(
						assumptions[0],
						assumptions[1],
						assumptions[2],
						assumptions[3],
						intoU,
						oneToOne,
						CechPullbackIsomorphism.At(R, C, D, Θ, G, res, T, U, n)))
			}))
		pullbackMapT := arg.Have(
			"pulling back to T is a map of complexes",
			"cochain_map(R, "+
				"    «image cech», "+
				"    site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T), "+
				"    λn:num. site_cech_pullback(C, Θ, G, T))",
			sameImage.RwRev(),
			By(assumptions[0], assumptions[3], intoU, CechPullbackCochainMap.At(R, C, D, Θ, G, res, T)))
		inverse := arg.Conjuncts(
			GroupPremises(
				imageComplex,
				pullbackMapT,
				isoT,
				cochain_complex.CochainIsomorphismInverse.At(R, imageCech, cechT, pullbackT)),
			"its inverse is a map of complexes",
			"the inverse undoes pulling back",
			"pulling back undoes the inverse")
		identityS := arg.Conjuncts(
			GroupPremises(
				sourceCategory, morphisms, cech_refinement.CechIdentityRefinement.At(C, pulled, pulledRes, S)),
			"the identity refinement refines S by itself",
			"and pulls each cochain back to itself")
		factors := arg.Unfolded(identityS[0], site.SiteRefinementDef)
		refines := arg.Have(
			"T refines S by the identities, T lying in S",
			"site_refinement(C, S, T, «identity refinement»)",
			Unfold(site.SiteRefinementDef),
			Derive(func(b *Argument) {
				h := b.FixAs[M]("h")
				b.Show(
					"a member of T lies in S, where its identity refinement factors it",
					By(b.Assume(), tParts[1], set_basic.SubsetDef, factors.At(h)))
			}))
		restrictMap := arg.Have(
			"restricting from S to T is a map of complexes",
			"cochain_map(R, "+
				"    «pulled cech», "+
				"    site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T), "+
				"    λn:num. site_cech_refinement(C, «pulled presheaf», T, «identity refinement»))",
			By(
				pulledPresheaf,
				morphisms,
				intoU,
				refines,
				cech_refinement.CechRefinement.At(R, C, pulled, pulledRes, S, T, identityRefinement)))
		g, gDef := arg.LetAs[Fun3[Nat, Fun[overlapTuple, E], imageTuple, E]](
			"g",
			"λn:num. λβ:(prod(num, num → prod(M, M)) → E). "+
				"    inverse_on(«image cech».terms(n), "+
				"        site_cech_pullback(C, Θ, G, T), "+
				"        site_cech_refinement(C, «pulled presheaf», T, «identity refinement», β))")
		gMap := arg.Have(
			"g, the inverse after restricting to T, is a map of complexes",
			"cochain_map(R, «pulled cech», «image cech», g)",
			gDef.Rw(),
			By(
				restrictMap,
				inverse[0],
				cochain_complex.CochainMapCompose.At(
					R,
					pulledCech,
					cechT,
					imageCech,
					arg.TermAs[Fun2[Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]](
						"λn:num. site_cech_refinement(C, «pulled presheaf», T, «identity refinement»)"),
					arg.TermAs[Fun2[Nat, Fun[overlapTuple, E], Fun[imageTuple, E]]](
						"λm:num. inverse_on(«image cech».terms(m), site_cech_pullback(C, Θ, G, T))"))))
		pullbackMap := arg.Have(
			"pulling back to S is a map of complexes",
			"cochain_map(R, «image cech», «pulled cech», λn:num. «cech pullback»)",
			By(assumptions[0], assumptions[3], morphisms, CechPullbackCochainMap.At(R, C, D, Θ, G, res, S)))
		restrictPullback := arg.Have(
			"restricting the pullback to S to T is the pullback to T",
			Statement{
				Binders: "∀n:num. ∀α:(prod(num, num → prod(N, N)) → E).",
				Hypotheses: []string{
					"α ∈ «image cech».terms(n)",
				},
				Conclusion: "site_cech_refinement(C, " +
					"    «pulled presheaf», " +
					"    T, " +
					"    «identity refinement», " +
					"    «cech pullback»(α)) = " +
					"site_cech_pullback(C, Θ, G, T, α)",
			},
			Derive(func(b *Argument) {
				n, α := b.FixAs[Nat]("n"), b.FixAs[Fun[imageTuple, E]]("α")
				cochain := b.Have(
					"α is a cochain of degree n of the image family",
					"α ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
					By(b.Assume(), termsOf))
				pulledBack := b.Have(
					"its pullbacks to S and to T are cochains of degree n",
					"«cech pullback»(α) ∈ «pulled terms»(n) ∧ "+
						"site_cech_pullback(C, Θ, G, T, α) ∈ "+
						"site_cech_terms(C, «pulled presheaf», «pulled restriction», T, n)",
					By(
						assumptions[0],
						morphisms,
						intoU,
						cochain,
						sameImage,
						cechPullbackTerms.At(C, D, Θ, G, res, S, n, α),
						cechPullbackTerms.At(C, D, Θ, G, res, T, n, α)))
				αPulled := b.TermAs[Fun[overlapTuple, E]]("«cech pullback»(α)")
				restricted := GroupPremises(
					sourceCategory,
					morphisms,
					intoU,
					refines,
					pulledBack,
					cech_refinement.CechRefinementTerms.At(C, pulled, pulledRes, S, T, identityRefinement, n, αPulled))
				agree := b.Have(
					"at a tuple of degree n of T, also one of S, both read α at the image of t",
					Statement{
						Binders: "∀t:prod(num, num → prod(M, M)).",
						Hypotheses: []string{
							"t ∈ overlap_tuples(C, T, n)",
						},
						Conclusion: "site_cech_refinement(C, " +
							"    «pulled presheaf», " +
							"    T, " +
							"    «identity refinement», " +
							"    «cech pullback»(α), " +
							"    t) = " +
							"site_cech_pullback(C, Θ, G, T, α, t)",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[overlapTuple]("t")
						tuple := c.Assume()
						c.Show(
							"read the refinement and the two pullbacks at t",
							By(
								tuple,
								tuplesOfT.At(n, t),
								pulledBack,
								GroupPremises(sourceCategory, morphisms, intoU, refines, pulledBack,
									cech_refinement.CechRefinementAtDegree.At(
										C, pulled, pulledRes, S, T, identityRefinement, n, αPulled, t)),
								GroupPremises(sourceCategory, tuple, cech_refinement.OverlapRefineIdentity.At(C, T, n, t)),
								cechPullbackAt.At(C, Θ, G, S, n, α, t),
								cechPullbackAt.At(C, Θ, G, T, n, α, t)))
					}))
				b.Show(
					"two cochains of degree n of T that agree at its tuples are one",
					By(
						restricted,
						pulledBack,
						agree,
						cech_complex.CechCochainExtensionality.At(
							C,
							pulled,
							pulledRes,
							T,
							n,
							b.TermAs[Fun[overlapTuple, E]](
								"site_cech_refinement(C, «pulled presheaf», T, «identity refinement», «cech pullback»(α))"),
							b.TermAs[Fun[overlapTuple, E]]("site_cech_pullback(C, Θ, G, T, α)"))))
			}))
		left := arg.Have(
			"g undoes pulling back",
			Statement{
				Binders: "∀n:num. ∀α:(prod(num, num → prod(N, N)) → E).",
				Hypotheses: []string{
					"α ∈ «image cech».terms(n)",
				},
				Conclusion: "g(n, «cech pullback»(α)) = α",
			},
			Derive(func(b *Argument) {
				n, α := b.FixAs[Nat]("n"), b.FixAs[Fun[imageTuple, E]]("α")
				member := b.Assume()
				b.Show(
					"restricted to T the pullback is the pullback to T, which the inverse undoes",
					By(gDef, member, restrictPullback.At(n, α), inverse[1].At(n, α)))
			}))
		identityD := arg.TermAs[Fun[N, Prod[N, N]]]("«image identity»")
		identityImage := arg.Conjuncts(
			GroupPremises(
				targetCategory, imageMorphisms, cech_refinement.CechIdentityRefinement.At(D, G, res, images)),
			"the identity refinement refines the image family by itself",
			"and pulls each cochain back to itself")
		k, homotopicD := arg.ObtainAs[Fun[Nat, Fun[Fun[imageTuple, E], Fun[imageTuple, E]]]](
			"the identity refinement of the image family is homotopic to itself",
			"∃k:(num → (prod(num, num → prod(N, N)) → E) → prod(num, num → prod(N, N)) → E). "+
				"    cochain_homotopy(R, "+
				"        «image cech», "+
				"        «image cech», "+
				"        λn:num. site_cech_refinement(D, G, image(Θ.map, S), «image identity»), "+
				"        λn:num. site_cech_refinement(D, G, image(Θ.map, S), «image identity»), "+
				"        k)",
			By(
				assumptions[3],
				imageMorphisms,
				identityImage[0],
				cech_refinement.CechRefinement.At(R, D, G, res, images, images, identityD)))
		firstHomotopy := arg.Have(
			"g after pulling back is homotopic to the identity, both being "+
				"the identity refinement, homotopic to itself by the prism",
			"∃k:(num → (prod(num, num → prod(N, N)) → E) → prod(num, num → prod(N, N)) → E). "+
				"    cochain_homotopy(R, "+
				"        «image cech», "+
				"        «image cech», "+
				"        λn:num. λα:(prod(num, num → prod(N, N)) → E). g(n, «cech pullback»(α)), "+
				"        λn:num. λα:(prod(num, num → prod(N, N)) → E). α, "+
				"        k)",
			Witness(k),
			By(
				homotopicD,
				arg.Have(
					"on cochains both are the identity refinement",
					Statement{
						Binders: "∀n:num. ∀u:(prod(num, num → prod(N, N)) → E).",
						Hypotheses: []string{
							"u ∈ «image cech».terms(n)",
						},
						Conclusion: "g(n, «cech pullback»(u)) = " +
							"site_cech_refinement(D, G, image(Θ.map, S), «image identity», u) ∧ " +
							"u = site_cech_refinement(D, G, image(Θ.map, S), «image identity», u)",
					},
					Derive(func(b *Argument) {
						n, u := b.FixAs[Nat]("n"), b.FixAs[Fun[imageTuple, E]]("u")
						member := b.Assume()
						b.Show(
							"g undoes pulling back, and the identity refinement fixes a cochain",
							By(member, termsOf, left.At(n, u), identityImage[1]))
					})),
				cochain_complex.CochainHomotopyCongruence))
		readsLifts := arg.Have(
			"pulling back g(β) reads β at any tuple with the image of t and the representatives of its members",
			Statement{
				Binders: "∀n:num. ∀β:(prod(num, num → prod(M, M)) → E). ∀t c:prod(num, num → prod(M, M)).",
				Hypotheses: []string{
					"β ∈ «pulled terms»(n)",
					"t ∈ overlap_tuples(C, S, n)",
					"c ∈ overlap_tuples(C, S, n)",
					"overlap_image(Θ, c) = overlap_image(Θ, t)",
					"∀j:num. j ≤ n ⇒ fst(snd(c, j)) = «representative»(fst(snd(t, j)))",
				},
				Conclusion: "«cech pullback»(g(n, β), t) = β(c)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				β := b.FixAs[Fun[overlapTuple, E]]("β")
				t, c := b.FixAs[overlapTuple]("t"), b.FixAs[overlapTuple]("c")
				hyps := b.Conjuncts(
					b.Assume(),
					"β is a cochain of degree n",
					"t is a tuple",
					"c is a tuple",
					"with the image of t",
					"with the representatives of the members of t")
				inT := b.Have(
					"c is a tuple of T",
					"c ∈ overlap_tuples(C, T, n)",
					By(
						hyps[2],
						tuplesOfT.At(n, c),
						b.Have(
							"the members of c are representatives, in T",
							"∀j:num. j ≤ n ⇒ fst(snd(c, j)) ∈ T",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Show(
									"a representative of a member of t",
									By(
										d.Assume(),
										hyps[4].At(j),
										hyps[1],
										cech_complex.InOverlapTuples.At(C, S, n, t),
										tParts[0].At(d.TermAs[M]("fst(snd(t, j))"))))
							}))))
				restricted := b.TermAs[Fun[overlapTuple, E]](
					"site_cech_refinement(C, «pulled presheaf», T, «identity refinement», β)")
				restrictedTerms := b.Have(
					"β restricted to T is a cochain of degree n of T",
					"site_cech_refinement(C, «pulled presheaf», T, «identity refinement», β) ∈ "+
						"site_cech_complex(R, C, «pulled presheaf», «pulled restriction», T).terms(n)",
					By(
						termsOf,
						GroupPremises(sourceCategory, morphisms, intoU, refines, hyps[0],
							cech_refinement.CechRefinementTerms.At(C, pulled, pulledRes, S, T, identityRefinement, n, β))))
				inverted := b.TermAs[Fun[imageTuple, E]](
					"inverse_on(«image cech».terms(n), " +
						"    site_cech_pullback(C, Θ, G, T), " +
						"    site_cech_refinement(C, «pulled presheaf», T, «identity refinement», β))")
				b.Show(
					"g(β) at the image of t is its pullback to T at c, which is β restricted to T at c",
					By(
						gDef,
						hyps[1],
						hyps[3],
						inT,
						cechPullbackAt.At(C, Θ, G, S, n, b.TermAs[Fun[imageTuple, E]]("g(n, β)"), t),
						cechPullbackAt.At(C, Θ, G, T, n, inverted, c),
						inverse[2].At(n, restricted),
						restrictedTerms,
						GroupPremises(sourceCategory, morphisms, intoU, refines, hyps[0],
							cech_refinement.CechRefinementAtDegree.At(C, pulled, pulledRes, S, T, identityRefinement, n, β, c)),
						GroupPremises(sourceCategory, inT, cech_refinement.OverlapRefineIdentity.At(C, T, n, c))))
			}))
		pulledBackTerms := arg.Have(
			"pulling back g(β) gives a cochain of degree n",
			Statement{
				Binders: "∀n:num. ∀β:(prod(num, num → prod(M, M)) → E).",
				Hypotheses: []string{
					"β ∈ «pulled terms»(n)",
				},
				Conclusion: "«cech pullback»(g(n, β)) ∈ «pulled terms»(n)",
			},
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				b.FixAs[Fun[overlapTuple, E]]("β")
				member := b.Assume()
				gβ := b.TermAs[Fun[imageTuple, E]]("g(n, β)")
				carried := b.Have(
					"g(β) is a cochain of degree n of the image family",
					"g(n, β) ∈ site_cech_terms(D, G, res, image(Θ.map, S), n)",
					By(
						member,
						termsOf,
						cech_complex.CechDegreeOperations.At(R, C, pulled, pulledRes, S, n),
						cech_complex.CechDegreeOperations.At(R, D, G, res, images, n),
						b.Unfolded(
							GroupPremises(gMap, cochain_complex.CochainMapHom.At(R, pulledCech, imageCech, g, n)),
							module_homomorphism.ModuleHomomorphismDef)))
				b.Show(
					"pulling back carries cochains to cochains",
					By(assumptions[0], morphisms, carried, cechPullbackTerms.At(C, D, Θ, G, res, S, n, gβ)))
			}))
		secondHomotopy := arg.Have(
			"pulling back after g is homotopic to the identity, by the prism of lifted tuples",
			"∃l:(num → (prod(num, num → prod(M, M)) → E) → prod(num, num → prod(M, M)) → E). "+
				"    cochain_homotopy(R, "+
				"        «pulled cech», "+
				"        «pulled cech», "+
				"        λn:num. λβ:(prod(num, num → prod(M, M)) → E). «cech pullback»(g(n, β)), "+
				"        λn:num. λβ:(prod(num, num → prod(M, M)) → E). β, "+
				"        l)",
			By(
				assumptions[0],
				assumptions[1],
				assumptions[2],
				assumptions[3],
				assumptions[4],
				chosen,
				pulledBackTerms,
				readsLifts,
				cechLiftedPrism.At(R,
					C,
					D,
					Θ,
					G,
					res,
					S,
					U,
					arg.TermAs[Fun[M, M]]("«representative»"),
					arg.TermAs[Fun2[Nat, Fun[overlapTuple, E], Fun[overlapTuple, E]]](
						"λn:num. λβ:(prod(num, num → prod(M, M)) → E). «cech pullback»(g(n, β))"))))
		equivalence := arg.Have(
			"pulling back is a cochain homotopy equivalence with homotopy inverse g",
			"cochain_homotopy_equivalence(R, «image cech», «pulled cech», λn:num. «cech pullback», g)",
			Simp(Fwd(cochain_complex.CochainHomotopyEquivalenceDef)),
			By(pullbackMap, gMap, firstHomotopy, secondHomotopy))
		arg.Show(
			"and so an isomorphism on cohomology in every degree",
			By(
				equivalence,
				arg.Have(
					"in every degree the map on cohomology is an isomorphism",
					"∀n:num. "+
						"    module_isomorphism(R, "+
						"        cohomology_module(«image cech», n), "+
						"        cohomology_module(«pulled cech», n), "+
						"        cohomology_map(«pulled cech», λm:num. «cech pullback», n))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						b.Show(
							"a cochain homotopy equivalence induces an isomorphism on cohomology",
							By(
								equivalence,
								pulledComplex,
								Read(cochain_complex.CochainHomotopyEquivalenceIsomorphism, imageComplex)))
					}))))
	}),
})}
