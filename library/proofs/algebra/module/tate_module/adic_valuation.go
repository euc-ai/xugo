// adic_valuation.go — the ℓ-adic valuation of an ℓ-adic integer read off the order of a torsion layer
// (AdicValuationFromTorsionOrder), and the residue test it runs on: at level j the residue of an ℓ-adic
// integer congruent at level k to an integer z vanishes exactly when ℓ^j divides |z|, and the order the
// valuation is read against: the p^k-torsion of a finite abelian group has order p^v once k ≥ v, v the
// multiplicity of p in the order of the group.

package tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/sylow"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

func vanishingResidueDividesOrder(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p k j d:num. ∀a:(num→int). ∀z:int.",
		Hypotheses: []string{
			"nat_prime(p)",
			"j≤k",
			"a∈adic_integer_ring(p).carrier",
			"a(k)=rem(z,int_pow(int_of_num(p),k))",
			"int_of_num(d)=int_abs(z)",
		},
		Conclusion: "a(j)=0 ⇔ p^j∣d",
	}, func(s *Argument, p, k, j, d *Expr[Nat], a *Arrow[Nat, Int], z *Expr[Int], h Fact) {
		R := s.TermAs[module_record.RingOps[Fun[Nat, Int]]]("adic_integer_ring(p)")
		b, bDef := s.LetAs[Fun[Nat, Int]]("b", "integer_map(adic_integer_ring(p),z)")
		hom := s.Have(
			"integers embed with their ordinary residues",
			"ring_homomorphism(int_ring,adic_integer_ring(p),integer_map(adic_integer_ring(p))) ∧ "+
				"(∀z:int. ∀k:num. integer_map(adic_integer_ring(p),z,k)=rem(z,int_pow(int_of_num(p),k)))",
			By(h, adic_integers.AdicIntegerRing.At(p)))
		ring := s.Have(
			"the adic target is a commutative ring",
			"comm_ring_on(adic_integer_ring(p))",
			By(
				hom,
				ring_homomorphism.Target.At(
					s.TermAs[module_record.RingOps[Int]]("int_ring"),
					R,
					s.TermAs[Fun[Int, Fun[Nat, Int]]]("integer_map(adic_integer_ring(p))"))))
		member := s.Have(
			"the embedded integer belongs to the ring",
			"b∈adic_integer_ring(p).carrier",
			By(ring, bDef, characteristic_zero.IntegerMapInCarrier.At(R, z)))
		index := s.Have(
			"the difference of indices reaches the given layer",
			"j+(k-j)=k",
			ByArith(h))
		high := s.Have(
			"the two adic integers agree in the given layer",
			"a(k)=b(k)",
			By(h, bDef, hom))
		pos := s.Have(
			"the prime is positive",
			"0<p",
			ByArith(h, nat_prime.PrimeAtLeastTwo.At(p)))
		shift := s.TermAs[Nat]("k-j")
		eq := s.Have(
			"compatibility carries equality down to the smaller layer",
			"a(j)=b(j)",
			By(
				h,
				pos,
				index,
				high,
				member,
				adic_integers.AdicIntegerCompatibility.At(p, j, shift, a),
				adic_integers.AdicIntegerCompatibility.At(p, j, shift, b)))
		res := s.Have(
			"the smaller residue is the ordinary integer remainder",
			"a(j)=rem(z,int_pow(int_of_num(p),j))",
			By(eq, bDef, hom))
		power := s.TermAs[Int]("int_pow(int_of_num(p),j)")
		div := s.Have(
			"zero remainder detects integer divisibility",
			"a(j)=0 ⇔ int_divides(int_pow(int_of_num(p),j),z)",
			By(res, int_div_rem.DividesIffRemZero.At(z, power)))
		s.Show(
			"taking absolute values expresses divisibility in the natural numbers",
			By(
				h,
				div,
				int_divides.AbsDividend.At(power, z),
				int_divides.OfNumDivides.At(s.TermAs[Nat]("p^j"), d),
				int_pow.OfNumPow.At(p, j)))
	})
}

// AdicValuationFromTorsionOrder — when the ℓ^k-torsion of a finite abelian group has fewer than ℓ^k members, it
// has ℓ^v members for v the ℓ-adic valuation of an ℓ-adic integer a whose residue at k is that of an integer z
// with |z| the order of the group: the residue of a vanishes at v and not at v + 1.
var AdicValuationFromTorsionOrder = adicValuationFromTorsionOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicValuationFromTorsionOrder", Key: "prop_1d4cad0fe91dc3b8",
	Build: family.Sections(Statement{
		Binders: "∀C:group_ops(A). ∀l k N:num. ∀a:(num→int). ∀z:int.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(C)",
			"finite(C.carrier)",
			"a∈adic_integer_ring(l).carrier",
			"a(k)=rem(z,int_pow(int_of_num(l),k))",
			"int_of_num(card(C.carrier))=int_abs(z)",
			"N=card(group_torsion(C,l^k))",
			"N<l^k",
		},
		Conclusion: "∃v:num. a(v)=0 ∧ a(v+1)≠0 ∧ N=l^v",
	}, func(ctx *Script, head string) *GoalStackNode {
		digits := vanishingResidueDividesOrder(ctx)
		full := fullPrimaryTorsionOrder(ctx)
		return ctx.Theorem(head, func(
			s *Argument,
			C *Expr[GroupOps[A]],
			l, k, N *Expr[Nat],
			a *Arrow[Nat, Int],
			z *Expr[Int],
			h Fact,
		) {
			v, vDef := s.LetAs[Nat]("v", "nat_multiplicity(l,card(C.carrier))")
			n := s.TermAs[Nat]("card(C.carrier)")
			group := s.Have(
				"the ambient group satisfies the group axioms",
				"group_on(C)",
				By(h, abelian_group.GroupOn.At(C)))
			base := s.Have(
				"the prime is at least two",
				"2≤l",
				By(h, nat_prime.PrimeAtLeastTwo.At(l)))
			nz := s.Have(
				"the group order is positive",
				"card(C.carrier)≠0",
				ByArith(h, group, finite_group.CarrierCardPositive.At(C)))
			div := s.Have(
				"divisibility by the modulus is detected by the multiplicity",
				"l^k∣card(C.carrier) ⇔ k≤v",
				By(vDef, base, nz, nat_multiplicity.DividesIff.At(l, n, k)))
			large := s.Have(
				"a multiplicity reaching the modulus forces at least that many torsion points",
				"k≤v ⇒ l^k≤card(group_torsion(C,l^k))",
				By(h, group, div, nat_order.LessEqRefl.At(k), sylow.PrimePowerTorsionLowerBound.At(C, l, k, k)))
			next := s.Have(
				"the next residue is still visible in the given layer",
				"v+1≤k",
				ByArith(h, large))
			le := s.Have(
				"the detected exponent lies in the given layer",
				"v≤k",
				ByArith(next))
			order := s.Have(
				"the finite layer realizes the full primary part",
				"card(group_torsion(C,l^k))=l^v",
				By(h, vDef, le, At(full, C, l, k, v)))
			exact := s.Have(
				"the primary power divides the order exactly",
				"l^v∣card(C.carrier) ∧ ¬(l^(v+1)∣card(C.carrier))",
				By(vDef, base, nz, nat_multiplicity.MultiplicitySpec.At(l, n)))
			zero := s.Have(
				"the residue at the multiplicity vanishes",
				"a(v)=0",
				By(h, le, exact, At(digits, l, k, v, n, a, z)))
			nonzero := s.Have(
				"the next residue survives",
				"a(v+1)≠0",
				By(h, next, exact, At(digits, l, k, s.TermAs[Nat]("v+1"), n, a, z)))
			s.Take(v)
			s.Show(
				"the two residues detect the exponent of the kernel order",
				By(h, zero, nonzero, order))
		})
	}),
})}

// The p^k-torsion of a finite abelian group has order p^v, v the multiplicity of p in the order of the group,
// once k ≥ v: at least p^v (sylow.PrimePowerTorsionLowerBound), and a power of p no larger than p^v
// (abelian_torsion.PrimePowerTorsionUpperBound).
func fullPrimaryTorsionOrder(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀G:group_ops(A). ∀p k v:num.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"nat_prime(p)",
			"nat_multiplicity(p,card(G.carrier))=v",
			"v≤k",
		},
		Conclusion: "card(group_torsion(G,p^k))=p^v",
	}, func(s *Argument, G *Expr[GroupOps[A]], p, k, v *Expr[Nat], h Fact) {
		group := s.Have(
			"the ambient group satisfies the group axioms",
			"group_on(G)",
			By(h, abelian_group.GroupOn.At(G)))
		base := s.Have(
			"the prime is at least two",
			"2≤p",
			By(h, nat_prime.PrimeAtLeastTwo.At(p)))
		n := s.TermAs[Nat]("card(G.carrier)")
		nz := s.Have(
			"the finite group has positive order",
			"card(G.carrier)≠0",
			ByArith(h, group, finite_group.CarrierCardPositive.At(G)))
		div := s.Have(
			"the full primary power divides the order",
			"p^v∣card(G.carrier)",
			By(h, base, nz, nat_multiplicity.MultiplicitySpec.At(p, n)))
		lo := s.Have(
			"the torsion layer contains a subgroup of the full primary order",
			"p^v≤card(group_torsion(G,p^k))",
			By(h, group, div, sylow.PrimePowerTorsionLowerBound.At(G, p, v, k)))
		e, order := s.ObtainAs[Nat](
			"the layer itself has prime-power order",
			"∃e:num. e≤v ∧ card(group_torsion(G,p^k))=p^e",
			By(h, abelian_torsion.PrimePowerTorsionUpperBound.At(G, p, k)))
		ge := s.Have(
			"strict growth rules out a smaller exponent",
			"¬(e<v)",
			ByArith(order, lo, base, nat_order.LessThanPow.At(p, e, v)))
		eq := s.Have(
			"the two exponents coincide",
			"e=v",
			ByArith(order, ge))
		s.Show(
			"the full primary power is the order of this layer",
			By(order, eq))
	})
}
