// tower_identity.go — the dimension shift that carries an endomorphism of a
// tower of short exact sequences with acyclic middles from the identity in
// degree zero to the identity in every degree.

package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CohomologyTowerIdentity — an endomorphism of a tower of short exact
// sequences of cochain complexes 0 → Z(k) → G(k) → Z(k + 1) → 0, with
// 0 → F → G(0) → Z(1) → 0 at its foot, whose middle complexes have no
// cohomology in positive degrees, and which is the identity on the
// classes of degree zero of F and of every Z(k), is the identity on the
// classes of F in every degree: a class of degree m + 1 is the connecting
// image of a class of degree m one row up (CoconnectingOnto), and the
// endomorphism commutes with the connecting maps (CoconnectingNaturality).
var CohomologyTowerIdentity = cohomologyTowerIdentityThm{family.Add(registry.ProofEntry{
	Name: "CohomologyTowerIdentity",
	Key:  "prop_22e32d78f6e9ae78",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀π:(num → B → B). " +
			"∀S:(num → E → E). " +
			"∀T V:(num → num → B → B). " +
			"∀n:num. " +
			"∀s:set(E).",
		Hypotheses: []string{
			"∀k:num. short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, π)",
			"∀k m:num. cocycles(G(k), m + 1) = coboundaries(G(k), m + 1)",
			"cochain_map(R, F, F, S)",
			"∀k:num. cochain_map(R, Z(k), Z(k), T(k)) ∧ cochain_map(R, G(k), G(k), V(k))",
			"∀k m:num. ∀x:B. x ∈ Z(k).terms(m) ⇒ V(k)(m)(i(k)(m)(x)) = i(k)(m)(T(k)(m)(x))",
			"∀k m:num. ∀y:B. y ∈ G(k).terms(m) ⇒ T(k + 1)(m)(p(k)(m)(y)) = p(k)(m)(V(k)(m)(y))",
			"∀m:num. ∀x:E. x ∈ F.terms(m) ⇒ V(0)(m)(ι(m)(x)) = ι(m)(S(m)(x))",
			"∀m:num. ∀y:B. y ∈ G(0).terms(m) ⇒ T(1)(m)(π(m)(y)) = π(m)(V(0)(m)(y))",
			"∀t:set(E). t ∈ cohomology(F, 0) ⇒ cohomology_map(F, S, 0, t) = t",
			"∀k:num. ∀t:set(B). t ∈ cohomology(Z(k), 0) ⇒ cohomology_map(Z(k), T(k), 0, t) = t",
			"s ∈ cohomology(F, n)",
		},
		Conclusion: "cohomology_map(F, S, n, s) = s",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		F *Expr[ComplexOps[A, E]],
		Z, G *Arrow[Nat, ComplexOps[A, B]],
		_, _ *Expr[Fun3[Nat, Nat, B, B]],
		ι *Arrow2[Nat, E, B],
		π *Arrow2[Nat, B, B],
		S *Arrow2[Nat, E, E],
		_, _ *Expr[Fun3[Nat, Nat, B, B]],
		n *Expr[Nat],
		s *Expr[Set[E]],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the rows of the tower are short exact",
			"its foot is short exact",
			"the middle complexes are acyclic in positive degrees",
			"S is a cochain map",
			"T and V are cochain maps",
			"V and T commute with the inclusions",
			"T commutes with the projections",
			"V and S commute with the inclusion of the foot",
			"T and V commute with its projection",
			"S is the identity on the classes of degree zero",
			"each T(k) is the identity on the classes of degree zero",
			"s is a class of degree n")
		tower := a.Have(
			"each T(k) is the identity on the classes of every degree",
			"∀m k:num. ∀t:set(B). t ∈ cohomology(Z(k), m) ⇒ cohomology_map(Z(k), T(k), m, t) = t",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.Induct(m)
				b.Base(
					"in degree zero by hypothesis",
					By(h[10]))
				b.Step(
					"a class of degree m + 1 of row k is the connecting image of a class of degree m of row k + 1",
					func(c *Argument, below Fact) {
						c.Do(Simp(Fwd(nat_arith.Add1)))
						k, t := c.FixAs[Nat]("k"), c.FixAs[Set[B]]("t")
						class := c.Assume()
						up := c.TermAs[Nat]("k + 1")
						ik, pk := c.TermAs[Fun2[Nat, B, B]]("i(k)"), c.TermAs[Fun2[Nat, B, B]]("p(k)")
						Tk, Vk, Tup :=
							c.TermAs[Fun2[Nat, B, B]]("T(k)"),
							c.TermAs[Fun2[Nat, B, B]]("V(k)"),
							c.TermAs[Fun2[Nat, B, B]]("T(k + 1)")
						δ := c.TermAs[Fun[Set[B], Set[B]]]("coconnecting_hom(Z(k), G(k), i(k), p(k), m)")
						onto := c.Have(
							"the connecting map of row k out of degree m is onto",
							"image(coconnecting_hom(Z(k), G(k), i(k), p(k), m), cohomology(Z(k + 1), m)) = "+
								"cohomology(Z(k), m + 1)",
							By(h[0].At(k), h[2].At(k, m), CoconnectingOnto))
						u, preimage := c.ObtainAs[Set[B]](
							"t is the connecting image of a class u of degree m of row k + 1",
							"∃u:set(B). t = coconnecting_hom(Z(k), G(k), i(k), p(k), m, u) ∧ u ∈ cohomology(Z(k + 1), m)",
							By(class, onto, set_basic.InImage.At(δ, c.TermAs[Set[Set[B]]]("cohomology(Z(k + 1), m)"), t)))
						parts := c.Conjuncts(
							preimage,
							"t is the connecting image of u",
							"u is a class of row k + 1")
						c.Show(
							"T(k) commutes with the connecting map, and T(k + 1) fixes u",
							parts[0].Rw(),
							By(
								h[0].At(k),
								h[4].At(k),
								h[4].At(up),
								h[5].At(k),
								h[6].At(k),
								parts[1],
								below.At(up, u),
								CoconnectingNaturality.At(
									R,
									Z.Apply(k),
									G.Apply(k),
									Z.Apply(up),
									ik,
									pk,
									Z.Apply(k),
									G.Apply(k),
									Z.Apply(up),
									ik,
									pk,
									Tk,
									Vk,
									Tup,
									m,
									u)))
					})
			}))
		a.Cases(a.Term("n = 0"))
		a.When(
			"in degree zero by hypothesis",
			func(b *Argument, zero Fact) {
				b.Show(
					"S is the identity on the classes of degree zero",
					Simp(Fwd(zero)),
					By(b.Simplified(h[11], Fwd(zero)), h[9]))
			})
		a.Otherwise(
			"a class of positive degree is the connecting image of a class of the first row",
			func(b *Argument, positive Fact) {
				m, successor := b.ObtainAs[Nat](
					"n is the successor of some m",
					"∃m:num. n = m + 1",
					By(positive, nat_arith.NonzeroIsSucc.At(n)))
				one, zero := b.Ctx().Nat(1), b.Ctx().Nat(0)
				V0, T1 := b.TermAs[Fun2[Nat, B, B]]("V(0)"), b.TermAs[Fun2[Nat, B, B]]("T(1)")
				δ := b.TermAs[Fun[Set[B], Set[E]]]("coconnecting_hom(F, G(0), ι, π, m)")
				onto := b.Have(
					"the connecting map of the foot out of degree m is onto",
					"image(coconnecting_hom(F, G(0), ι, π, m), cohomology(Z(1), m)) = cohomology(F, m + 1)",
					By(h[1], h[2].At(zero, m), CoconnectingOnto))
				class := b.Have(
					"s is a class of degree m + 1",
					"s ∈ cohomology(F, m + 1)",
					By(Normalized, h[11], successor))
				u, preimage := b.ObtainAs[Set[B]](
					"s is the connecting image of a class u of degree m of Z(1)",
					"∃u:set(B). s = coconnecting_hom(F, G(0), ι, π, m, u) ∧ u ∈ cohomology(Z(1), m)",
					By(class, onto, set_basic.InImage.At(δ, b.TermAs[Set[Set[B]]]("cohomology(Z(1), m)"), s)))
				parts := b.Conjuncts(
					preimage,
					"s is the connecting image of u",
					"u is a class of Z(1)")
				b.Show(
					"S commutes with the connecting map, and T(1) fixes u",
					successor.Rw(),
					parts[0].Rw(),
					By(
						h[1],
						h[3],
						h[4].At(zero),
						h[4].At(one),
						h[7],
						h[8],
						parts[1],
						tower.At(m, one, u),
						CoconnectingNaturality.At(
							R,
							F,
							G.Apply(zero),
							Z.Apply(one),
							ι,
							π,
							F,
							G.Apply(zero),
							Z.Apply(one),
							ι,
							π,
							S,
							V0,
							T1,
							m,
							u)))
			})
	}),
})}
