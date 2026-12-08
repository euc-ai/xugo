// automorphisms.go — an automorphism carried down a homomorphism onto
// another group, and restricted to a subgroup it carries onto itself.

package group_homomorphism

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// DescendAutomorphism — an automorphism f of G descends along a
// homomorphism p of G onto H to every map q of H, one-to-one on H's
// carrier, that makes the square commute, q after p being p after f: q is
// an automorphism of H. It is a homomorphism because p after f factors
// through p as q (FactorThroughSurjectionHom), and it carries H onto H
// because both ways round the square carry G onto H.
var DescendAutomorphism = descendAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "DescendAutomorphism",
	Key:  "prop_6513c0d9d0d48846",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀H:group_ops(B). ∀p:(A → B). ∀f:(A → A). ∀q:(B → B).",
		Hypotheses: []string{
			"group_homomorphism(G, H, p)",
			"image(p, G.carrier) = H.carrier",
			"group_isomorphism(G, G, f)",
			"injective_on(H.carrier, q)",
			"∀x:A. x ∈ G.carrier ⇒ q(p(x)) = p(f(x))",
		},
		Conclusion: "group_isomorphism(H, H, q)",
	},
		func(
			a *Argument,
			G *Expr[group.GroupOps[A]],
			H *Expr[group.GroupOps[B]],
			p *Arrow[A, B],
			f *Arrow[A, A],
			q *Arrow[B, B],
			hom, onto, iso, injective, square Fact,
		) {
			composite := a.Have(
				"p after f is a homomorphism of G to H",
				"group_homomorphism(G, H, p ∘ f)",
				By(iso, hom, IsomorphismHomomorphism.At(G, G, f), ComposeHom.At(G, G, f, H, p)))
			homomorphism := a.Have(
				"it factors through p as q, so q is a homomorphism",
				"group_homomorphism(H, H, q)",
				By(
					hom,
					composite,
					onto,
					square,
					functions.ComposeApply.At(p, f),
					FactorThroughSurjectionHom.At(G, H, H, p, a.TermAs[Fun[A, B]]("p ∘ f"), q)))
			surjective := a.Have(
				"q carries H onto H: both ways round the square carry G onto H",
				"image(q, H.carrier) = H.carrier",
				By(
					Normalized,
					onto,
					square,
					IsomorphismSurjective.At(G, G, f),
					iso,
					set_image.ImageSquare.At(p, q, f, p, a.TermAs[Set[A]]("G.carrier"))))
			a.Show(
				"a one-to-one homomorphism of H onto itself",
				By(homomorphism, injective, surjective, GroupIsomorphismDef.At(H, H, q)))
		}),
})}

// RestrictAutomorphism — an automorphism of G that carries a subgroup D
// onto itself restricts to an automorphism of D: on D it is still
// one-to-one and still keeps products, and it takes D into D.
var RestrictAutomorphism = restrictAutomorphismThm{family.Add(registry.ProofEntry{
	Name: "RestrictAutomorphism",
	Key:  "prop_7c721afdc9c1c508",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀D:set(A). ∀f:(A → A).",
		Hypotheses: []string{
			"group_isomorphism(G, G, f)",
			"subgroup(G, D)",
			"image(f, D) = D",
		},
		Conclusion: "group_isomorphism(restrict_group(G, D), restrict_group(G, D), f)",
	},
		func(
			a *Argument,
			G *Expr[group.GroupOps[A]],
			D *Expr[Set[A]],
			f *Arrow[A, A],
			iso, subgroup, onto Fact,
		) {
			carrier := a.TermAs[Set[A]]("G.carrier")
			restricted := a.TermAs[group.GroupOps[A]]("restrict_group(G, D)")
			injectiveHom := a.Have(
				"the automorphism is a one-to-one homomorphism",
				"group_homomorphism(G, G, f) ∧ injective_on(G.carrier, f)",
				By(iso, GroupIsomorphismDef.At(G, G, f)))
			productLaw := a.Have(
				"it keeps the products of G",
				"group_on(G) ∧ (∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ f(x * y) = f(x) * f(y))",
				By(
					injectiveHom,
					Source.At(G, G, f),
					At(MapMul.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, f)))
			subgroupLaws := a.Have(
				"D lies in G and is a group under its operations",
				"D ⊆ G.carrier ∧ group_on(restrict_group(G, D))",
				By(subgroup, productLaw, group.SubgroupGroupOn.At(G, D)))
			restrictedInjection := a.Have(
				"on D it is still one-to-one",
				"injective_on(D, f)",
				By(subgroupLaws, injectiveHom, functions.InjectiveOnSubset.At(f, D, carrier)))
			imageInSubgroup := a.Have(
				"it takes D into D",
				"∀x:A. x ∈ D ⇒ f(x) ∈ D",
				By(
					Normalized,
					onto,
					At(set_image.FunInImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), f, D)))
			restrictedProduct := a.Have(
				"and keeps the products of points of D",
				"∀x y:A. x ∈ D ∧ y ∈ D ⇒ f(x * y) = f(x) * f(y)",
				By(subgroupLaws, productLaw, set_basic.SubsetDef.At(D, carrier)))
			restrictedHom := a.Have(
				"so it is a homomorphism of D",
				"group_homomorphism(restrict_group(G, D), restrict_group(G, D), f)",
				By(
					subgroupLaws,
					imageInSubgroup,
					restrictedProduct,
					GroupHomomorphism.At(restricted, restricted, f),
					group.RestrictGroupDef.At(G, D)))
			a.Show(
				"a one-to-one homomorphism of D onto D",
				By(
					onto,
					restrictedInjection,
					restrictedHom,
					GroupIsomorphismDef.At(restricted, restricted, f),
					group.RestrictGroupDef.At(G, D)))
		}),
})}

// RestrictEndomorphism — an endomorphism of G that takes a subgroup D into
// itself restricts to an endomorphism of D: on D it still keeps products,
// and it takes D into D.
var RestrictEndomorphism = restrictEndomorphismThm{family.Add(registry.ProofEntry{
	Name: "RestrictEndomorphism",
	Key:  "prop_8a37c6b82784fbed",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀D:set(A). ∀f:(A → A).",
		Hypotheses: []string{
			"group_homomorphism(G, G, f)",
			"subgroup(G, D)",
			"∀x:A. x ∈ D ⇒ f(x) ∈ D",
		},
		Conclusion: "group_homomorphism(restrict_group(G, D), restrict_group(G, D), f)",
	},
		func(
			a *Argument,
			G *Expr[group.GroupOps[A]],
			D *Expr[Set[A]],
			f *Arrow[A, A],
			hom, subgroup, into Fact,
		) {
			carrier := a.TermAs[Set[A]]("G.carrier")
			restricted := a.TermAs[group.GroupOps[A]]("restrict_group(G, D)")
			productLaw := a.Have(
				"the endomorphism keeps the products of G",
				"group_on(G) ∧ (∀x y:A. x ∈ G.carrier ∧ y ∈ G.carrier ⇒ f(x * y) = f(x) * f(y))",
				By(hom, Source.At(G, G, f), At(MapMul.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), G, G, f)))
			subgroupLaws := a.Have(
				"D lies in G and is a group under its operations",
				"D ⊆ G.carrier ∧ group_on(restrict_group(G, D))",
				By(subgroup, productLaw, group.SubgroupGroupOn.At(G, D)))
			restrictedProduct := a.Have(
				"it keeps the products of points of D",
				"∀x y:A. x ∈ D ∧ y ∈ D ⇒ f(x * y) = f(x) * f(y)",
				By(subgroupLaws, productLaw, set_basic.SubsetDef.At(D, carrier)))
			a.Show(
				"so it is a homomorphism of D",
				By(
					subgroupLaws,
					into,
					restrictedProduct,
					GroupHomomorphism.At(restricted, restricted, f),
					group.RestrictGroupDef.At(G, D)))
		}),
})}
