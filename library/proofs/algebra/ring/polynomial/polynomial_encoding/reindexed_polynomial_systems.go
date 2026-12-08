package polynomial_encoding

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// ReindexedPolynomialSystems combines finitely many systems of polynomial
// equations after assigning the local coordinates of each system to global slots.
var ReindexedPolynomialSystems = reindexedPolynomialSystemsThm{family.Add(registry.ProofEntry{
	Name: "ReindexedPolynomialSystems",
	Key:  "prop_c5e9e606b7c50df2",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "move", Text: "λb:B. λp:((num → num) → A). " +
				"    polynomial_algebra_eval(R, " +
				"        polynomial_algebra_ring(R, S), " +
				"        polynomial_algebra_const(R), " +
				"        λi:num. polynomial_algebra_var(R, j(b, i)), " +
				"        p)"},
			{Name: "system", Text: "{«move»(b, p) | b:B, p:(num → num) → A | b ∈ I ∧ p ∈ D(b)}"},
		}, Binders: "∀R:ring_ops(A). " +
			"∀I:set(B). " +
			"∀T S:set(num). " +
			"∀j:(B → num → num). " +
			"∀D:(B → set((num → num) → A)).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"finite(I)",
				"∀b:B. b ∈ I ⇒ ∀i:num. i ∈ T ⇒ j(b, i) ∈ S",
				"∀b:B. b ∈ I ⇒ finite(D(b))",
				"∀b:B. b ∈ I ⇒ D(b) ⊆ polynomial_algebra(R, T)",
			},
			Conclusion: "∃E:set((num → num) → A). " +
				"    finite(E) ∧ " +
				"    E ⊆ polynomial_algebra(R, S) ∧ " +
				"    (∀ρ:(num → A). " +
				"        (∀i:num. ρ(i) ∈ R.carrier) ⇒ " +
				"        ((∀p:((num → num) → A). p ∈ E ⇒ polynomial_value(R, p, ρ) = R.zero) ⇔ " +
				"            ∀b:B. " +
				"                b ∈ I ⇒ " +
				"                ∀p:((num → num) → A). " +
				"                    p ∈ D(b) ⇒ polynomial_value(R, p, λi:num. ρ(j(b, i))) = R.zero))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			I *Expr[Set[B]],
			T, S *Expr[Set[Nat]],
			j *Expr[Fun[B, Fun[Nat, Nat]]],
			D *Expr[Fun[B, Set[Fun[Fun[Nat, Nat], A]]]],
			h Fact,
		) {
			type poly = Fun[Fun[Nat, Nat], A]
			hs := a.Conjuncts(
				h,
				"the coefficient ring is commutative",
				"there are finitely many systems",
				"the coordinates map into the global slots",
				"each local system contains finitely many equations",
				"the local equations are polynomials in the local slots")
			system := a.TermAs[Set[poly]]("«system»")
			move := a.TermAs[Fun[B, Fun[poly, poly]]]("«move»")
			finite := a.Have(
				"there are only finitely many reindexed equations",
				"finite(«system»)",
				By(hs[1], hs[3], finite_set.FiniteProductDependent.At(move, I, D)))
			renamed := a.Have(
				"renaming preserves the polynomial and reads its value at the local coordinates",
				Statement{
					Binders: "∀b:B. ∀p:((num → num) → A).",
					Hypotheses: []string{
						"b ∈ I",
						"p ∈ D(b)",
					},
					Conclusion: "«move»(b, p) ∈ polynomial_algebra(R, S) ∧ " +
						"(∀ρ:(num → A). " +
						"    (∀i:num. ρ(i) ∈ R.carrier) ⇒ " +
						"    polynomial_value(R, «move»(b, p), ρ) = polynomial_value(R, p, λi:num. ρ(j(b, i))))",
				},
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					p := z.FixAs[poly]("p")
					active := z.Conjuncts(
						z.Assume(),
						"the system is active",
						"the polynomial is an equation of that system")
					inside := z.Have(
						"this local equation uses the stated slots",
						"p ∈ polynomial_algebra(R, T)",
						BySets(active[0], active[1], hs[4].At(b)))
					z.Show(
						"rename the variables in this local equation",
						By(
							hs[0],
							active[0],
							hs[2].At(b),
							inside,
							RenameParameters.At(R, T, S, z.TermAs[Fun[Nat, Nat]]("j(b)"), p)))
				}))
			sub := a.Have(
				"every global equation lies in the destination polynomial algebra",
				"«system» ⊆ polynomial_algebra(R, S)",
				BySets(renamed))
			indexed := a.Have(
				"simultaneous vanishing is the vanishing of the original equations on their reindexed inputs",
				Statement{
					Binders: "∀ρ:(num → A).",
					Hypotheses: []string{
						"∀i:num. ρ(i) ∈ R.carrier",
					},
					Conclusion: "(∀p:((num → num) → A). p ∈ «system» ⇒ polynomial_value(R, p, ρ) = R.zero) ⇔ " +
						"∀b:B. " +
						"    b ∈ I ⇒ ∀p:((num → num) → A). p ∈ D(b) ⇒ polynomial_value(R, p, λi:num. ρ(j(b, i))) = R.zero",
				},
				Derive(func(z *Argument) {
					rho := z.FixAs[Fun[Nat, A]]("ρ")
					valid := z.Assume()
					eq := z.Have(
						"every active equation has its original value on the reindexed assignment",
						Statement{
							Binders: "∀b:B. ∀p:((num → num) → A).",
							Hypotheses: []string{
								"b ∈ I",
								"p ∈ D(b)",
							},
							Conclusion: "polynomial_value(R, «move»(b, p), ρ) = polynomial_value(R, p, λi:num. ρ(j(b, i)))",
						},
						Derive(func(y *Argument) {
							b := y.FixAs[B]("b")
							p := y.FixAs[poly]("p")
							active := y.Assume()
							gp := y.Conjuncts(
								GroupPremises(active, renamed.At(b, p)),
								"the renamed equation is a polynomial",
								"its evaluation reads the original slots")
							y.Show(
								"evaluate at the given ring-valued parameters",
								By(valid, gp[1].At(rho)))
						}))
					z.Iff()
					z.Forward(
						"each indexed equation belongs to the collected system",
						func(y *Argument, all Fact) {
							b := y.FixAs[B]("b")
							bi := y.Assume()
							p := y.FixAs[poly]("p")
							pi := y.Assume()
							member := y.Have(
								"this renamed local equation occurs in the global system",
								"«move»(b, p) ∈ «system»",
								BySets(bi, pi))
							y.Show(
								"read the vanishing of this equation",
								By(member, all.At(y.TermAs[poly]("«move»(b, p)")), bi, pi, eq.At(b, p)))
						})
					z.Backward(
						"take the indices of any global equation",
						func(y *Argument, all Fact) {
							y.FixAs[poly]("q")
							member := y.Assume()
							b, p, data := y.Obtain2As[B, poly](
								"a global equation comes from a local system and an equation in it",
								"∃b:B. ∃p:((num → num) → A). b ∈ I ∧ p ∈ D(b) ∧ q = «move»(b, p)",
								BySets(member))
							cond := y.Conjuncts(
								data,
								"the local system is active",
								"the local polynomial is among its equations",
								"renaming it gives the global equation")
							local := y.Simplified(GroupPremises(cond[0], all.At(b)))
							y.Show(
								"read the vanishing of the local equation at the reindexed inputs",
								By(Normalized, cond[0], cond[1], cond[2], local.At(p), eq.At(b, p)))
						})
				}))
			a.Show(
				"take all the reindexed equations",
				Witness(system),
				By(finite, sub, indexed))
		}),
})}
