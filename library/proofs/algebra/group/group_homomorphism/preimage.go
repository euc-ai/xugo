// preimage.go — the preimage of a subgroup along a homomorphism: the points
// of the source the map sends into the subgroup form a subgroup of the
// source, as the kernel does, which is the preimage of the trivial subgroup.
// A homomorphism with finite kernel has finite fibres, each in a translate of
// the kernel, and so finite preimages of finite sets.

package group_homomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PreimageSubgroup — the points of the source that a homomorphism sends into
// a subgroup of the target form a subgroup of the source: the map sends the
// identity, products and inverses to the identity, products and inverses of
// the images, and the subgroup holds those.
var PreimageSubgroup = preimageSubgroupThm{family.Add(registry.ProofEntry{
	Name: "PreimageSubgroup",
	Key:  "prop_aceaf6bb27a59c2f",
	Build: GroupHomomorphism.Law(Statement{
		Binders: "∀N:set(B).",
		Hypotheses: []string{
			"subgroup(H, N)",
		},
		Conclusion: "subgroup(G, {x:A | x ∈ G.carrier ∧ f(x) ∈ N})",
	},
		func(a *Argument, hom GroupHomomorphismFact[on.G, on.H], N *Expr[Set[B]], sub Fact) {
			source := a.Have(
				"the source is a group on G.carrier",
				"group_on(G)",
				By(Source, hom))
			closure := a.Conjuncts(
				a.Unfolded(sub, group.SubgroupDef),
				"N lies in H.carrier",
				"N holds H.one",
				"N holds the product of two of its points",
				"N holds the inverse of each of its points")
			a.Do(Unfold(group.SubgroupDef), SplitConjAll(
				Case(
					"the preimage lies in G.carrier",
					BySets()),
				Case(
					"it holds G.one, which the map sends to H.one",
					By(
						Normalized,
						group.OneIn.Read(source),
						MapOne.At(
							a.TermAs[group.GroupOps[A]]("G"), a.TermAs[group.GroupOps[B]]("H"), a.TermAs[Fun[A, B]]("f")),
						hom,
						closure[1])),
				Case(
					"it holds the product of two of its points, sent to the product of their images",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						b.Show(
							"the product lies in G.carrier and its image in N",
							By(
								Normalized,
								b.Assume(),
								group.MulIn.Read(source).AsFact().At(x, y),
								MapMul.At(
									b.TermAs[group.GroupOps[A]]("G"), b.TermAs[group.GroupOps[B]]("H"), b.TermAs[Fun[A, B]]("f"), x, y),
								hom,
								closure[2].At(b.TermAs[B]("f(x)"), b.TermAs[B]("f(y)"))))
					})),
				Case(
					"it holds the inverse of each of its points, sent to the inverse of its image",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						b.Show(
							"the inverse lies in G.carrier and its image in N",
							By(
								Normalized,
								b.Assume(),
								group.InvIn.Read(source).AsFact().At(x),
								MapInv.At(
									b.TermAs[group.GroupOps[A]]("G"), b.TermAs[group.GroupOps[B]]("H"), b.TermAs[Fun[A, B]]("f"), x),
								hom,
								closure[3].At(b.TermAs[B]("f(x)"))))
					}))))
		}),
})}

// FibreFinite — a homomorphism with finite kernel has finite fibres: a
// nonempty fibre, the points over b, lies in the left coset of the kernel
// at any of its points (EqIffInLeftCoset), a translate of the finite
// kernel.
var FibreFinite = fibreFiniteThm{family.Add(registry.ProofEntry{
	Name: "FibreFinite",
	Key:  "prop_17d5c5901265b509",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀b:B.",
		Hypotheses: []string{
			"group_homomorphism(G, H, f)",
			"finite(group_kernel(H.one, G.carrier, f))",
		},
		Conclusion: "finite({x:A | x ∈ G.carrier ∧ f(x) = b})",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		b *Expr[B],
		given Fact,
	) {
		K := a.TermAs[Set[A]]("group_kernel(H.one,G.carrier,f)")
		fibre := a.TermAs[Set[A]]("{x:A | x ∈ G.carrier ∧ f(x) = b}")
		a.Cases(a.Term("∃u:A. u ∈ G.carrier ∧ f(u) = b"))
		a.When(
			"the fibre contains a point",
			func(c *Argument, exists Fact) {
				u, atU := c.UnpackAs[A](exists, "u")
				atPoint := c.Conjuncts(
					atU,
					"u is in the source",
					"u lies over b")
				hom := c.Conjuncts(
					given,
					"f is a homomorphism",
					"the kernel is finite")[0]
				coset := c.TermAs[Set[A]]("left_coset(G.mul,u,group_kernel(H.one,G.carrier,f))")
				contained := c.Have(
					"the fibre lies in the kernel coset of u",
					"{x:A | x ∈ G.carrier ∧ f(x) = b} ⊆ left_coset(G.mul,u,group_kernel(H.one,G.carrier,f))",
					Derive(func(d *Argument) {
						d.Do(Unfold(set_basic.SubsetDef))
						x := d.FixAs[A]("x")
						inside := d.Assume()
						d.Show(
							"a point has the same image as u exactly on this coset",
							BySets(inside, atPoint[0], atPoint[1], hom, EqIffInLeftCoset.At(G, H, f, u, x)))
					}))
				c.Show(
					"a translate of the finite kernel is finite",
					By(
						contained,
						given,
						group.LeftCosetDef.At(c.TermAs[Fun2[A, A, A]]("G.mul"), u, K),
						finite_set.FiniteImage.At(c.TermAs[Fun[A, A]]("λx:A. G.mul(u,x)"), K),
						finite_set.FiniteSubset.At(fibre, coset)))
			})
		a.Otherwise(
			"the empty fibre is finite",
			func(c *Argument, empty Fact) {
				equals := c.Have(
					"the fibre has no elements",
					"{x:A | x ∈ G.carrier ∧ f(x) = b} = ∅",
					BySets(empty))
				c.Show(
					"the empty set is finite",
					By(equals, finite_set.FiniteRules.Inst[A]()))
			})
	}),
})}

// PreimageFinite — a homomorphism with finite kernel has finite preimages
// of finite sets: the preimage of T is the union of the fibres over the
// points of T, finitely many finite sets (FibreFinite).
var PreimageFinite = preimageFiniteThm{family.Add(registry.ProofEntry{
	Name: "PreimageFinite",
	Key:  "prop_cf36da1e00ae244e",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀T:set(B).",
		Hypotheses: []string{
			"group_homomorphism(G, H, f)",
			"finite(group_kernel(H.one, G.carrier, f))",
			"finite(T)",
		},
		Conclusion: "finite({x:A | x ∈ G.carrier ∧ f(x) ∈ T})",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		T *Expr[Set[B]],
		given Fact,
	) {
		F, fDef := a.LetAs[Fun[B, Set[A]]]("F", "λb:B. {x:A | x ∈ G.carrier ∧ f(x) = b}")
		fibres := a.Have(
			"the kernel controls every fibre",
			"∀b:B. finite(F(b))",
			Derive(func(c *Argument) {
				b := c.FixAs[B]("b")
				c.Show(
					"each fibre is finite",
					By(given, fDef, FibreFinite.At(G, H, f, b)))
			}))
		finiteTerms := a.Have(
			"every set in the family of fibres is finite",
			"∀S:set(A). S ∈ image(F,T) ⇒ finite(S)",
			BySets(fibres))
		cover := a.Have(
			"the inverse image is the union of its fibres",
			"{x:A | x ∈ G.carrier ∧ f(x) ∈ T} = ⋃(image(F,T))",
			BySets(fDef))
		a.Show(
			"there are finitely many finite fibres over T",
			By(
				finiteTerms,
				cover,
				given,
				finite_set.FiniteImage.At(F, T),
				finite_set.FiniteUnions.At(a.TermAs[Set[Set[A]]]("image(F,T)"))))
	}),
})}
