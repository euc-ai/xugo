// torsion_order.go — the order of the p^k-torsion of a finite abelian group for a prime p is a power of p
// dividing the order of the group (PrimePowerTorsionUpperBound): the layer is a subgroup, and a finite group
// whose members p^k kills has order a power of p, Cauchy's theorem ruling out every other prime divisor.

package abelian_torsion

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimePowerTorsionUpperBound — the p^k-torsion of a finite abelian group has order p^e for some e no
// larger than the multiplicity of p in the order of the group: the layer is a subgroup, whose order divides
// the group's (Lagrange), and p^k kills each of its members, so p is its only prime divisor.
var PrimePowerTorsionUpperBound = primePowerTorsionUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerTorsionUpperBound", Key: "prop_da1d12a233f6381a",
	Build: family.Sections(Statement{
		Binders:    "∀G:group_ops(A). ∀p k:num.",
		Hypotheses: []string{"abelian_group_on(G)", "finite(G.carrier)", "nat_prime(p)"},
		Conclusion: "∃e:num. e≤nat_multiplicity(p,card(G.carrier)) ∧ card(group_torsion(G,p^k))=p^e",
	}, func(ctx *Script, head string) *GoalStackNode {
		pure := groupOfPrimePowerExponent(ctx)
		return ctx.Theorem(head, func(a *Argument, G *Expr[GroupOps[A]], p, k *Expr[Nat], h Fact) {
			S, sDef := a.LetAs[Set[A]]("S", "group_torsion(G,p^k)")
			H, hDef := a.LetAs[GroupOps[A]]("H", "restrict_group(G,S)")
			on := a.Have(
				"the ambient group satisfies the group axioms",
				"group_on(G)",
				By(h, abelian_group.GroupOn.At(G)))
			pk := a.TermAs[Nat]("p^k")
			sub := a.Have(
				"the torsion layer is a subgroup, the kernel of the p^k-th power",
				"subgroup(G,S)",
				By(h, sDef, GroupTorsionSubgroup.At(G, pk)))
			ops := a.Have(
				"the torsion group inherits the ambient multiplication and unit",
				"group_on(H) ∧ H.carrier=S ∧ H.one=G.one ∧ H.mul=G.mul",
				By(Normalized, hDef, sub, on, group.SubgroupGroupOn.At(G, S), group.RestrictGroupDef.At(G, S)))
			fs := a.Have(
				"the subgroup of the finite group is finite",
				"finite(S)",
				By(sub, h, on, finite_group.SubgroupFinite.At(G, S)))
			fh := a.Have(
				"the restricted group is finite",
				"finite(H.carrier)",
				By(Normalized, fs, ops))
			killed := a.Have(
				"the specified power kills every member of the restricted group",
				"∀x:A. x∈H.carrier ⇒ monoid_pow(H.mul,H.one,x,p^k)=H.one",
				BySets(ops, sDef, GroupTorsionDef.At(G, pk)))
			pow := a.Have(
				"the subgroup order is a pure prime power",
				"card(H.carrier)=p^nat_multiplicity(p,card(H.carrier))",
				By(h, ops, fh, killed, At(pure, H, p, k)))
			div := a.Have(
				"Lagrange's theorem gives divisibility by the subgroup order",
				"card(S)∣card(G.carrier)",
				By(h, on, sub, finite_group.LagrangeDividesOn.At(G, S)))
			pd := a.Have(
				"this prime power divides the ambient group order",
				"p^nat_multiplicity(p,card(H.carrier)) ∣ card(G.carrier)",
				By(Normalized, pow, ops, div))
			size := a.TermAs[Nat]("card(G.carrier)")
			nz := a.Have(
				"the ambient group has positive order",
				"card(G.carrier)≠0",
				ByArith(on, h, finite_group.CarrierCardPositive.At(G)))
			prime := a.Have(
				"the prime is at least two",
				"2≤p",
				By(h, nat_prime.PrimeAtLeastTwo.At(p)))
			e := a.TermAs[Nat]("nat_multiplicity(p,card(H.carrier))")
			a.Take(e)
			a.Show(
				"the multiplicity in the ambient group order bounds the exponent",
				By(ops, pow, pd, nz, prime, nat_multiplicity.DividesIff.At(p, size, e)))
		})
	}),
})}

func groupOfPrimePowerExponent(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀p k:num.",
		Hypotheses: []string{
			"group_on(G)",
			"finite(G.carrier)",
			"nat_prime(p)",
			"∀x:A. x∈G.carrier ⇒ monoid_pow(G.mul,G.one,x,p^k)=G.one",
		},
		Conclusion: "card(G.carrier)=p^nat_multiplicity(p,card(G.carrier))",
	}, func(a *Argument, G *Expr[GroupOps[A]], p, k *Expr[Nat], h Fact) {
		size := a.TermAs[Nat]("card(G.carrier)")
		nonzero := a.Have(
			"a finite group has positive order",
			"card(G.carrier)≠0",
			ByArith(h, finite_group.CarrierCardPositive.At(G)))
		unique := a.Have(
			"every prime divisor of the order is p",
			"∀q:num. nat_prime(q) ∧ q∣card(G.carrier) ⇒ q=p",
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				d := b.Assume()
				x, ord := b.ObtainAs[A](
					"Cauchy's theorem supplies an element of order q",
					"∃x:A. x∈G.carrier ∧ group_element_order(G,x)=q",
					By(h, d, group_action.Cauchy.At(G, q)))
				killed := b.Have(
					"the exponent kills the chosen element",
					"monoid_pow(G.mul,G.one,x,p^k)=G.one",
					By(h, ord))
				div := b.Have(
					"the element order divides the exponent",
					"q∣p^k",
					By(h, ord, killed, cyclic_group.OrderDividesIff.At(G, x, b.TermAs[Nat]("p^k"))))
				base := b.Have(
					"a prime dividing a prime power divides its base",
					"q∣p",
					By(d, div, nat_prime.PrimeDividesPower.At(q, p, k)))
				b.Show(
					"two primes with one dividing the other coincide",
					By(h, d, base, nat_prime.PrimeDividesPrime.At(q, p)))
			}))
		a.Show(
			"the group order has no prime factors other than p",
			By(
				h,
				nonzero,
				unique,
				nat_prime.PrimeAtLeastTwo.At(p),
				nat_multiplicity.SolePrimeDivisorPower.At(p, size)))
	})
}
