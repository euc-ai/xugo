// cosets.go — the cosets of an ideal partition the ring, and a ring
// homomorphism has as many values as its kernel has cosets.

package quotient_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// IdealCosetsPartition — the cosets of an ideal partition the ring: each is
// nonempty, and two that meet are equal.
var IdealCosetsPartition = idealCosetsPartitionThm{family.Add(registry.ProofEntry{
	Name: "IdealCosetsPartition",
	Key:  "prop_d9bf8bc772f96cfa",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀I:set(A).",
		Hypotheses: []string{
			"ring_ideal(R, I)",
		},
		Conclusion: "(∀s:set(A). s ∈ left_cosets(R.add, R.carrier, I) ⇒ ∃x:A. x ∈ s) ∧ " +
			"(∀s t:set(A). ∀x:A. " +
			"    s ∈ left_cosets(R.add, R.carrier, I) ∧ " +
			"    t ∈ left_cosets(R.add, R.carrier, I) ∧ " +
			"    x ∈ s ∧ " +
			"    x ∈ t ⇒ " +
			"    s = t)",
	},
		func(a *Argument, R comm_ring.CommRingFact[on.R], I *Expr[Set[A]], ideal Fact) {
			groups := a.Conjuncts(
				a.Have(
					"R is an additive group, and I a subgroup of it",
					"group_on(additive_group(R)) ∧ subgroup(additive_group(R), I)",
					By(abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(R)), ideal, At(IdealSubgroup.Read(R), I))),
				"R is an additive group",
				"I is a subgroup")
			relation := a.Have(
				"lying in one coset of I is an equivalence on R",
				"equivalence_on(R.carrier, λx:A. λy:A. y ∈ left_coset(R.add, x, I))",
				By(groups[1], At(group.CosetEquivalenceOn.Read(groups[0]), I), module_record.AdditiveGroupDef))
			a.Show(
				"the cosets are the classes of that equivalence",
				Simp(Fwd(quotient_group.LeftCosetsDef)),
				SplitConj(
					Case(
						"each class holds its representative",
						Derive(func(b *Argument) {
							b.FixAs[Set[A]]("s")
							_, class := b.Unpack(b.Simplified(b.Assume(), Fwd(equivalence.InQuotientOn)), "r")
							b.Show(
								"r lies in its own class",
								By(equivalence.ClassOwnOn.Read(relation), class))
						})),
					Case(
						"two classes that meet are equal",
						Derive(func(b *Argument) {
							b.FixAs[Set[A]]("s")
							b.FixAs[Set[A]]("t")
							b.FixAs[A]("x")
							parts := b.Conjuncts(
								b.Assume(),
								"s is a class",
								"t is a class",
								"x lies in s",
								"x lies in t")
							b.Show(
								"classes are disjoint or equal",
								BySets(
									equivalence.QuotientOnDisjointOrEqual.Read(relation),
									parts[0],
									parts[1],
									parts[2],
									parts[3],
									set_basic.DisjointDef))
						}))))
		}),
})}

// ImageCountByKernel — a ring homomorphism φ whose zeros on R are exactly
// m has as many values on R as R has classes modulo m, where those are
// finitely many: R modulo its kernel m is isomorphic to the image, by the
// map taking the class of r to φ(r), one to one on the classes.
var ImageCountByKernel = imageCountByKernelThm{family.Add(registry.ProofEntry{
	Name: "ImageCountByKernel",
	Key:  "prop_9bc44ecd84b38d1c",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(B). ∀φ:(A → B). ∀m:set(A).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, φ)",
			"m ⊆ R.carrier",
			"∀x:A. x ∈ R.carrier ⇒ (φ(x) = T.zero ⇔ x ∈ m)",
			"finite(left_cosets(R.add, R.carrier, m))",
		},
		Conclusion: "finite(image(φ, R.carrier)) ∧ " +
			"card(image(φ, R.carrier)) = card(left_cosets(R.add, R.carrier, m))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		T *Expr[RingOps[B]],
		φ *Arrow[A, B],
		m *Expr[Set[A]],
		hom, within, zeros, finitely Fact,
	) {
		kernel := a.Have(
			"the zeros of φ on R are m",
			"ring_kernel(T.zero, R.carrier, φ) = m",
			BySets(within, zeros, ring_homomorphism.RingKernelDef))
		iso := a.Conjuncts(
			a.Simplified(GroupPremises(hom, KernelQuotientImage.At(R, T, φ)), Fwd(kernel)),
			"the image is a subring",
			"R modulo m is isomorphic to the image",
			"the isomorphism takes the class of r to φ(r)")
		bijection := a.Conjuncts(
			a.Simplified(
				iso[1],
				Fwd(ring_homomorphism.RingIsomorphismDef),
				Fwd(IdealQuotientRingDef),
				Fwd(module_record.RestrictRingDef)),
			"it is a homomorphism",
			"it is one to one on the classes",
			"it carries the classes onto the image")
		induced := a.TermAs[Fun[Set[A], B]]("induced_map(φ)")
		cosets := a.TermAs[Set[Set[A]]]("left_cosets(R.add, R.carrier, m)")
		a.Show(
			"so the image has as many points as there are classes",
			By(
				finitely,
				bijection[1],
				bijection[2],
				cardinality.CardImageInj.At(induced, cosets),
				finite_set.FiniteImage.At(induced, cosets)))
	}),
})}
