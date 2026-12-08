// finite_torsion.go — finite ℓ-torsion makes every ℓ^k-torsion finite (FiniteTorsionLayers): the ℓ-th power
// is an endomorphism whose kernel is the ℓ-torsion, a homomorphism with finite kernel has finite preimages of
// finite sets (group_homomorphism.PreimageFinite), and the ℓ^(k+1)-torsion is the preimage of the ℓ^k-torsion
// under the ℓ-th power.

package abelian_torsion

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteTorsionLayers — if the l-torsion of an abelian group is finite, so is the l^k-torsion for every k.
var FiniteTorsionLayers = finiteTorsionLayersThm{family.Add(registry.ProofEntry{
	Name: "FiniteTorsionLayers", Key: "prop_e76021a2c9b16ef7",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l k:num.",
		Hypotheses: []string{"abelian_group_on(G)", "finite(group_torsion(G,l))"},
		Conclusion: "finite(group_torsion(G,l ^ k))",
	}, func(a *Argument, G *Expr[GroupOps[A]], l, k *Expr[Nat], given Fact) {
		f, fDef := a.LetAs[Fun[A, A]]("f", "λx:A. monoid_pow(G.mul,G.one,x,l)")
		a.Induct(k)
		a.Base(
			"the first torsion group is trivial",
			func(b *Argument) {
				trivial := b.Have(
					"the zeroth level consists only of the identity",
					"group_torsion(G,l ^ 0) = {G.one}",
					BySets(
						given,
						GroupTorsionDef.At(G, b.TermAs[Nat]("l ^ 0")),
						nat_arith.NatPow,
						group.PowOne.Inst[A]().At(G),
						abelian_group.GroupOn.At(G),
						group.OneIn.At(G)))
				b.Show(
					"a singleton is finite",
					By(Normalized, trivial, finite_set.FiniteSing.At(b.TermAs[A]("G.one"))))
			})
		a.Step(
			"the next level is the inverse image of the current one",
			func(b *Argument, ih Fact) {
				order, next := b.TermAs[Nat]("l ^ k"), b.TermAs[Nat]("l ^ suc(k)")
				identity := b.Have(
					"taking one power lowers the torsion level",
					"group_torsion(G,l ^ suc(k)) = {x:A | x ∈ G.carrier ∧ f(x) ∈ group_torsion(G,l ^ k)}",
					Derive(func(c *Argument) {
						iterated := c.Have(
							"the two successive powers give the next exponent",
							Statement{
								Binders: "∀x:A.",
								Hypotheses: []string{
									"x ∈ G.carrier",
								},
								Conclusion: "f(x) ∈ G.carrier ∧ " +
									"monoid_pow(G.mul, G.one, f(x), l ^ k) = monoid_pow(G.mul, G.one, x, l ^ suc(k))",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[A]("x")
								inside := d.Assume()
								d.Show(
									"the exponents multiply",
									By(
										Normalized,
										fDef,
										inside,
										given,
										nat_arith.NatPow,
										abelian_group.GroupOn.At(G),
										group.PowIn.At(G, x, l),
										group.PowPow.At(G, x, l, order)))
							}))
						c.Show(
							"read the two torsion groups through their defining equations",
							BySets(iterated, GroupTorsionDef.At(G, next), GroupTorsionDef.At(G, order)))
					}))
				b.Show(
					"the inverse image of a finite layer under this finite-kernel map is finite",
					By(
						ih,
						identity,
						given,
						fDef,
						group_homomorphism.PowerHomomorphism.At(G, l),
						GroupTorsionKernel.At(G, l),
						group_homomorphism.PreimageFinite.At(G, G, f, b.TermAs[Set[A]]("group_torsion(G,l ^ k)"))))
			})
	}),
	Reading: "The l-th power map has finite kernel by hypothesis. Each " +
		"nonempty fibre lies in a translate of that kernel. The next torsion group " +
		"is a union of finitely many such fibres over the preceding torsion group.",
})}
