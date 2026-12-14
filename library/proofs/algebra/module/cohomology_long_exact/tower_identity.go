// tower_identity.go — the dimension shift that carries an endomorphism of a
// tower of short exact sequences with acyclic middles from the identity in
// degree zero to the identity in every degree.

package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CohomologyTowerIdentity — if the middle complexes are acyclic in
// positive degrees, a tower endomorphism fixing degree-zero cohomology
// of F and the quotients fixes every class of F. In positive degree,
// lift a class through the composite of connecting maps and use
// naturality of that composite.
var CohomologyTowerIdentity = cohomologyTowerIdentityThm{family.Add(registry.ProofEntry{
	Name: "CohomologyTowerIdentity",
	Key:  "prop_27029bd8a0af9728",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀S:(num → E → E). " +
			"∀T V:(num → num → B → B). " +
			"∀n:num. " +
			"∀s:set(E).",
		Hypotheses: []string{
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, p(0))",
			"∀k m:num. cochain_exact_at(G(k), m + 1)",
			"cochain_tower_map(R, F, Z, G, i, p, ι, F, Z, G, i, p, ι, S, T, V)",
			"∀t:set(E). t ∈ cohomology(F, 0) ⇒ cohomology_map(F, S, 0, t) = t",
			"∀k:num. ∀t:set(B). 0 < k ∧ t ∈ cohomology(Z(k), 0) ⇒ cohomology_map(Z(k), T(k), 0, t) = t",
			"s ∈ cohomology(F, n)",
		},
		Conclusion: "cohomology_map(F, S, n, s) = s",
		Abbrev: Abbrev{
			{Name: "tower", Text: "coconnecting_tower(F, Z, G, i, p, ι, m, 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		F *Expr[ComplexOps[A, E]],
		Z, G *Arrow[Nat, ComplexOps[A, B]],
		i, p *Expr[Fun3[Nat, Nat, B, B]],
		ι *Arrow2[Nat, E, B],
		S *Arrow2[Nat, E, E],
		T, V *Expr[Fun3[Nat, Nat, B, B]],
		n *Expr[Nat],
		s *Expr[Set[E]],
		rows, foot, acyclic, endomorphism, fixesFoot, fixesQuotients, class Fact,
	) {
		positive := a.Unless(
			a.Term("n = 0"),
			"in degree zero S fixes every class by hypothesis",
			Given(func(b *Argument, zero Fact) {
				b.Show(
					"s is a class at the foot in degree zero",
					Simp(Fwd(zero)),
					By(b.Simplified(class, Fwd(zero)), fixesFoot))
			}))
		m, successor := a.ObtainAs[Nat](
			"n is the successor of some m",
			"∃m:num. n = m + 1",
			By(positive, nat_arith.NonzeroIsSucc.At(n)))
		shift := a.Conjuncts(
			GroupPremises(rows, foot, acyclic, CoconnectingTowerIsomorphism.At(R, F, Z, G, i, p, ι, m)),
			"the tower is a homomorphism on classes",
			"it maps the degree-zero classes of Z(m + 1) onto the classes of degree m + 1 of F",
			"its kernel is the image of the last projection")
		next := a.TermAs[Nat]("m + 1")
		u, preimage := a.ObtainAs[Set[B]](
			"lift s through the tower to a class u of degree zero",
			"∃u:set(B). s = «tower»(u) ∧ u ∈ cohomology(Z(m + 1), 0)",
			By(
				a.Simplified(class, Fwd(successor)),
				shift[1],
				cochain_complex.CohomologyDef.At(F, next),
				cochain_complex.CohomologyDef.At(Z.Apply(next), a.Ctx().Nat(0)),
				set_basic.InImage.At(
					a.TermAs[Fun[Set[B], Set[E]]]("«tower»"), a.TermAs[Set[Set[B]]]("cohomology(Z(m + 1), 0)"), s)))
		lift := a.Conjuncts(
			preimage,
			"s is the image of u",
			"u is a class of Z(m + 1)")
		fixed := a.Have(
			"the quotient map T(m + 1) fixes u",
			"cohomology_map(Z(m + 1), T(m + 1), 0, u) = u",
			ByArith(lift[1], fixesQuotients.At(next, u)))
		a.Show(
			"naturality carries the fixed class u to a fixed class at the foot",
			successor.Rw(),
			lift[0].Rw(),
			By(rows, foot, lift[1], fixed, CoconnectingTowerNaturality.Read(endomorphism).At(m, u)))
	}),
})}
