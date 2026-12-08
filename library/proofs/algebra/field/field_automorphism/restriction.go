// restriction.go — an automorphism read on less than its subfield: on a
// subring inside it, as a ring homomorphism into the field; and through its
// powers, whose fixed points are its own.

package field_automorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AutomorphismSubringHomomorphism — an automorphism of a subfield M is a
// ring homomorphism into L from every subring of L inside M: it is a ring
// endomorphism of M (AutomorphismRingHomomorphism), the inclusion carries M
// into L, and the composite restricts to the subring.
var AutomorphismSubringHomomorphism = automorphismSubringHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismSubringHomomorphism",
	Key:  "prop_a95e0ce5899569c9",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K M T:set(A). ∀q:permutation(A).",
		Hypotheses: []string{
			"subfield(L, M)",
			"q ∈ field_automorphisms(L, K, M)",
			"subring(field_ring(L), T)",
			"T ⊆ M",
		},
		Conclusion: "ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(L), permutation_map(q))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, M, T *Expr[Set[A]],
		q *Expr[Permutation[A]],
		subfield, automorphism, ringT, inM Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		source := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), M)")
		f := a.TermAs[Fun[A, A]]("permutation_map(q)")
		identity := a.TermAs[Fun[A, A]]("λx:A. x")
		endomorphism := a.Have(
			"q is a ring endomorphism of M",
			"ring_homomorphism(restrict_ring(field_ring(L), M), "+
				"    restrict_ring(field_ring(L), M), "+
				"    permutation_map(q))",
			By(
				Normalized,
				L,
				subfield,
				automorphism,
				AutomorphismRingHomomorphism.Read(L).At(K, M, q),
				field.RestrictFieldRing.At(ops, M)))
		inclusion := a.Have(
			"the inclusion of M is a ring homomorphism",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), λx:A. x)",
			By(subfield, ring_homomorphism.SubfieldInclusionHom.Read(L).At(M)))
		hom := a.Have(
			"compose q with the inclusion",
			"ring_homomorphism(restrict_ring(field_ring(L), M), field_ring(L), permutation_map(q))",
			By(endomorphism, inclusion, ring_homomorphism.RingHomCompose.At(source, source, R, f, identity)))
		within := a.Have(
			"T is a subring of M",
			"subring(restrict_ring(field_ring(L), M), T)",
			By(ringT, inM, comm_ring.SubringRestrict.At(R, T, M)))
		a.Show(
			"restrict the source of the composite to T",
			By(
				Normalized,
				within,
				hom,
				ring_homomorphism.RingHomRestrictSource.At(source, R, f, T),
				module_record.RestrictRingTwice.At(R, M, T)))
	}),
})}

// AutomorphismsAgreeOnAdjoin — two automorphisms over K, of two subfields
// that both hold K and S, agree on K(S) where they agree on S: on K(S), a
// subring of both subfields, each is a ring homomorphism into L
// (AutomorphismSubringHomomorphism), and two of these that agree on K and
// on S agree on the field they generate.
var AutomorphismsAgreeOnAdjoin = automorphismsAgreeOnAdjoinThm{family.Add(registry.ProofEntry{
	Name: "AutomorphismsAgreeOnAdjoin",
	Key:  "prop_611b51e87321c921",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K S M N:set(A). ∀p q:permutation(A). ∀x:A.",
		Hypotheses: []string{
			"subfield(L, M)",
			"subfield(L, N)",
			"K ⊆ M ∩ N",
			"S ⊆ M ∩ N",
			"p ∈ field_automorphisms(L, K, M)",
			"q ∈ field_automorphisms(L, K, N)",
			"∀y:A. y ∈ S ⇒ permutation_map(p, y) = permutation_map(q, y)",
			"x ∈ field_adjoin(L, K, S)",
		},
		Conclusion: "permutation_map(p, x) = permutation_map(q, x)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, S, M, N *Expr[Set[A]],
		p, q *Expr[Permutation[A]],
		x *Expr[A],
		subM, subN, baseIn, generatorsIn, pAut, qAut, onS, inAdjoin Fact,
	) {
		ops := a.TermAs[FieldOps[A]]("L")
		adjoined := a.TermAs[Set[A]]("field_adjoin(L, K, S)")
		inside := a.Have(
			"K and S lie in M, in N and in L",
			"K ⊆ M ∧ K ⊆ N ∧ S ⊆ M ∧ S ⊆ N ∧ K ⊆ L.carrier ∧ S ⊆ L.carrier",
			BySets(baseIn, generatorsIn, subM, field.SubfieldSubset.At(ops, M)))
		adjoin := a.Have(
			"K(S) is a subfield holding K and S, inside both subfields",
			"subfield(L, field_adjoin(L, K, S)) ∧ "+
				"K ⊆ field_adjoin(L, K, S) ∧ "+
				"S ⊆ field_adjoin(L, K, S) ∧ "+
				"field_adjoin(L, K, S) ⊆ M ∧ "+
				"field_adjoin(L, K, S) ⊆ N",
			By(
				subM,
				subN,
				inside,
				algebraic_element.AdjoinSubfield.Read(L).At(K, S),
				algebraic_element.AdjoinLeast.Read(L).At(K, S, M),
				algebraic_element.AdjoinLeast.Read(L).At(K, S, N)))
		ring := a.Have(
			"K(S) is a subring of L",
			"subring(field_ring(L), field_adjoin(L, K, S))",
			By(adjoin, field.SubfieldSubring.Read(L).At(adjoined)))
		maps := a.Have(
			"p and q are ring homomorphisms from K(S) into L",
			"ring_homomorphism(restrict_ring(field_ring(L), field_adjoin(L, K, S)), "+
				"    field_ring(L), "+
				"    permutation_map(p)) ∧ "+
				"ring_homomorphism(restrict_ring(field_ring(L), field_adjoin(L, K, S)), "+
				"    field_ring(L), "+
				"    permutation_map(q))",
			By(
				subM,
				subN,
				pAut,
				qAut,
				ring,
				adjoin,
				AutomorphismSubringHomomorphism.Read(L).At(K, M, adjoined, p),
				AutomorphismSubringHomomorphism.Read(L).At(K, N, adjoined, q)))
		fixes := a.Have(
			"both fix K",
			"∀y:A. y ∈ K ⇒ permutation_map(p, y) = y ∧ permutation_map(q, y) = y",
			BySets(pAut, qAut, FieldAutomorphismsDef.At(ops, K, M), FieldAutomorphismsDef.At(ops, K, N)))
		a.Show(
			"two ring homomorphisms agreeing on K and on S agree on K(S)",
			By(
				adjoin,
				maps,
				fixes,
				onS,
				inAdjoin,
				algebraic_element.SubfieldMapsAgreeOnAdjoin.Read(L).At(
					ops,
					adjoined,
					K,
					S,
					a.TermAs[Fun[A, A]]("permutation_map(p)"),
					a.TermAs[Fun[A, A]]("permutation_map(q)"),
					x)))
	}),
})}

// FixedFieldOfGenerator — a set H of permutations whose members are powers
// of its member p fixes what p fixes: a point p fixes is fixed by every
// power of p, and a point H fixes is fixed by p.
var FixedFieldOfGenerator = fixedFieldOfGeneratorThm{family.Add(registry.ProofEntry{
	Name: "FixedFieldOfGenerator",
	Key:  "prop_8fafeec5a54b2a91",
	Build: family.Theorem(Statement{
		Binders: "∀M:set(A). ∀p:permutation(A). ∀H:set(permutation(A)).",
		Hypotheses: []string{
			"p ∈ H",
			"∀h:permutation(A). h ∈ H ⇒ ∃j:num. h = permutation_pow(p, j)",
		},
		Conclusion: "fixed_field(M, {p}) = fixed_field(M, H)",
	}, func(
		a *Argument,
		M *Expr[Set[A]],
		p *Expr[Permutation[A]],
		H *Expr[Set[Permutation[A]]],
		generator, powers Fact,
	) {
		a.Show(
			"a point fixed by p is fixed by its powers, and p lies in H",
			Simp(Fwd(set_basic.Extension), Fwd(FixedFieldDef)),
			BySets(generator, powers, symmetric_group.PermutationPowerFixes))
	}),
})}
