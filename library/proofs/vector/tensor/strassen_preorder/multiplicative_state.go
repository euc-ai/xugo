// multiplicative_state.go — a multiplicative state: the states form a
// closed convex cone, bounded coordinatewise and invariant under the
// translations x ↦ w·x, and the commuting cone eigenvector theorem gives a
// state normalized at the unit that is multiplicative.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/analysis/cone_eigenvector"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// MultiplicativeState — on a Strassen preorder S, when a relation r holds
// at zero, adds, absorbs no copies of the unit, is carried by every
// multiplication w·, and puts every x of the carrier between 0 and K(x)
// copies of the unit, some state q for r has q(1) = 1 and q(x·y) =
// q(x)·q(y) on the carrier. The states form a closed cone, translation
// invariant, with the coordinate bound f(x) ≤ K(x)·f(1); a normalized state
// exists, so the translations have a common normalized eigenvector, which is
// multiplicative.
var MultiplicativeState = multiplicativeStateThm{family.Add(registry.ProofEntry{
	Name: "MultiplicativeState",
	Key:  "prop_35cfc4352e08fe13",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀r:(A → A → bool). ∀K:(A → num).",
		Hypotheses: []string{
			"r(S.zero, S.zero)",
			"∀x₁ y₁ x₂ y₂:A. " +
				"    x₁ ∈ S.carrier ∧ y₁ ∈ S.carrier ∧ x₂ ∈ S.carrier ∧ y₂ ∈ S.carrier ∧ r(x₁, y₁) ∧ r(x₂, y₂) ⇒ " +
				"    r(x₁ + x₂, y₁ + y₂)",
			"∀h:A. ∀k:num. h ∈ S.carrier ∧ 0 < k ⇒ ¬r(monoid_pow(S.add, S.zero, S.one, k) + h, h)",
			"∀x:A. x ∈ S.carrier ⇒ r(S.zero, x) ∧ r(x, monoid_pow(S.add, S.zero, S.one, K(x))) ∧ r(x, x)",
			"∀x:A. x ∉ S.carrier ⇒ K(x) = 0",
			"∀w x y:A. w ∈ S.carrier ∧ x ∈ S.carrier ∧ y ∈ S.carrier ∧ r(x, y) ⇒ r(w * x, w * y)",
		},
		Conclusion: "∃q:(A → real). " +
			"    q ∈ strassen_states(S.carrier, S.add, S.zero, r) ∧ " +
			"    q(S.one) = &1 ∧ " +
			"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ q(x * y) = q(x) * q(y))",
		Abbrev: Abbrev{
			{Name: "stateLaws", Text: "λR:(A → A → bool). λg:(A → real). " +
				"    g(S.zero) = &0 ∧ " +
				"    (∀x:A. x ∉ S.carrier ⇒ g(x) = &0) ∧ " +
				"    (∀x:A. x ∈ S.carrier ⇒ &0 ≤ g(x)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ g(x + y) = g(x) + g(y)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ∧ R(x, y) ⇒ g(x) ≤ g(y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		copiesValue := additiveOnCopies(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact, r *Arrow2[A, A, Bool],
			K *Arrow[A, Nat],
			reflexiveZero, additive, unabsorbed, bounds, boundsOff, carried Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			carrier := arg.TermAs[Set[A]]("S.carrier")
			add := arg.TermAs[Fun2[A, A, A]]("S.add")
			mul := arg.TermAs[Fun2[A, A, A]]("S.mul")
			zero := arg.TermAs[A]("S.zero")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			zeroFunction := arg.TermAs[Fun[A, Real]]("λx:A. real_of_num(0)")
			states := arg.TermAs[Set[Fun[A, Real]]]("strassen_states(S.carrier, S.add, S.zero, r)")
			zeroIn := arg.Have(
				"zero lies in the carrier",
				"S.zero ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.addition)))
			unitIn := arg.Have(
				"the unit lies in the carrier",
				"S.one ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.multiplication)))
			p, normalized := arg.ObtainAs[Fun[A, Real]](
				"a normalized state p",
				"∃p:(A → real). p ∈ strassen_states(S.carrier, S.add, S.zero, r) ∧ p(S.one) = &1",
				Named("p"),
				By(
					laws.addition,
					unitIn,
					zeroIn,
					reflexiveZero,
					additive,
					unabsorbed,
					bounds,
					boundsOff,
					NormalizedState.At(carrier, add, zero, one, r, K)))
			pParts := arg.Conjuncts(
				normalized,
				"p is a state",
				"p(u) = 1")
			closed := arg.Have(
				"the states form a closed set",
				"closed_in(indexed_product_topology(𝕌, λx:A. real_of_num(0), λx:A. real_topology), "+
					"    strassen_states(S.carrier, S.add, S.zero, r))",
				Simp(Fwd(StrassenStatesDef)),
				By(StatesClosed.At(zeroFunction, carrier, carrier, add, zero, r)))
			cone := arg.Conjuncts(
				GroupPremises(laws.addition, StatesFormCone.At(carrier, add, zero, r)),
				"the zero function is a state",
				"t·f + g is a state for states f, g and t ≥ 0")
			translates := arg.Have(
				"the states are invariant under the translations x ↦ w·x",
				Statement{
					Binders:    "∀w:A. ∀f:(A → real).",
					Hypotheses: []string{"w ∈ S.carrier", "f ∈ strassen_states(S.carrier, S.add, S.zero, r)"},
					Conclusion: "(λx:A. COND(x ∈ S.carrier, f(w * x), &0)) ∈ " +
						"strassen_states(S.carrier, S.add, S.zero, r)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[A]("w")
					f := b.FixAs[Fun[A, Real]]("f")
					given := b.Conjuncts(
						b.Assume(),
						"w lies in M",
						"f is a state")
					b.Show(
						"translation invariance",
						By(order, carried, given[0], given[1], StatesTranslationInvariant.At(S, r, w, f)))
				}))
			coordinateBounds := arg.Have(
				"each coordinate of a state is at most K(x)·f(u), and zero off the carrier",
				"∀x:A. ∃k:real. ∀f:(A → real). "+
					"    f ∈ strassen_states(S.carrier, S.add, S.zero, r) ⇒ "+
					"    &0 ≤ f(x) ∧ f(x) ≤ k * f(S.one) ∧ (x ∉ S.carrier ⇒ f(x) = &0)",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.Take(b.TermAs[Real]("real_of_num(K(x))"))
					f := b.FixAs[Fun[A, Real]]("f")
					state := b.Assume()
					fState := b.Have(
						"f satisfies the state laws",
						"«stateLaws»(r, f)",
						By(state, laws.addition, StateSpaceMembership.At(carrier, add, zero, r, f)))
					fLaws := b.Conjuncts(
						fState,
						"f vanishes at zero",
						"f vanishes off M",
						"f is nonnegative on M",
						"f is additive on M",
						"f is monotone on M")
					b.Cases(b.TermAs[Bool]("x ∈ S.carrier"))
					b.When(
						"on the carrier, f(x) ≤ f(K(x)·u) = K(x)·f(u)",
						func(c *Argument, xIn Fact) {
							copies := c.TermAs[A]("monoid_pow(S.add, S.zero, S.one, K(x))")
							copiesIn := c.Have(
								"K(x) copies of the unit lie in the carrier",
								"monoid_pow(S.add, S.zero, S.one, K(x)) ∈ S.carrier",
								By(order, CopiesIn.At(S, K.Apply(x))))
							below := c.Have(
								"f(x) ≤ f(K(x)·u)",
								"f(x) ≤ f(monoid_pow(S.add, S.zero, S.one, K(x)))",
								By(xIn, copiesIn, bounds.At(x), fLaws[4].At(x, copies)))
							value := c.Have(
								"f(K(x)·u) = K(x)·f(u)",
								"f(monoid_pow(S.add, S.zero, S.one, K(x))) = real_of_num(K(x)) * f(S.one)",
								By(
									laws.addition,
									unitIn,
									fLaws[0],
									fLaws[3],
									At(copiesValue, carrier, add, zero, one, f, K.Apply(x))))
							c.Show(
								"the bounds at x",
								ByArith(below, value, xIn, fLaws[2].At(x)))
						})
					b.Otherwise(
						"off the carrier f(x) = 0 = K(x)",
						func(c *Argument, notIn Fact) {
							c.Show(
								"both sides vanish",
								ByArith(notIn, fLaws[1].At(x), boundsOff.At(x)))
						})
				}))
			arg.Show(
				"a common normalized eigenvector of the translations is a multiplicative state",
				By(
					laws.multiplication,
					unitIn,
					pParts[0],
					pParts[1],
					cone[0],
					closed,
					coordinateBounds,
					translates,
					cone[1],
					cone_eigenvector.CommutingConeEigenvector.At(carrier, mul, one, one, states, p)))
		})
	}),
})}

// additiveOnCopies — an additive function vanishing at zero takes n copies
// of x to n times its value at x, by induction on n.
func additiveOnCopies(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:set(A). ∀a:(A → A → A). ∀z x:A. ∀f:(A → real). ∀n:num.",
		Hypotheses: []string{
			"comm_monoid_on(M, a, z)",
			"x ∈ M",
			"f(z) = &0",
			"∀v w:A. v ∈ M ∧ w ∈ M ⇒ f(a(v, w)) = f(v) + f(w)",
		},
		Conclusion: "f(monoid_pow(a, z, x, n)) = real_of_num(n) * f(x)",
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z, x *Expr[A],
		f *Arrow[A, Real],
		n *Expr[Nat],
		monoid, xIn, atZero, additive Fact,
	) {
		arg.Induct(n)
		arg.Base(
			"no copies: f(0) = 0",
			func(b *Argument) {
				b.Show(
					"zero copies are zero",
					ByArith(atZero, comm_monoid.MonoidPowDef))
			})
		arg.Step(
			"one more copy adds f(x)",
			func(b *Argument, previous Fact) {
				k := b.StepArgs("k")[0]
				copies := b.TermAs[A]("monoid_pow(a, z, x, k)")
				copiesIn := b.Have(
					"k copies of x lie in the carrier",
					"monoid_pow(a, z, x, k) ∈ M",
					By(xIn, At(comm_monoid.PowIn.Read(monoid), x, k)))
				split := b.Have(
					"f(x + k·x) = f(x) + f(k·x)",
					"f(a(x, monoid_pow(a, z, x, k))) = f(x) + f(monoid_pow(a, z, x, k))",
					By(xIn, copiesIn, additive.At(x, copies)))
				b.Show(
					"so f((k + 1)·x) = (k + 1)·f(x)",
					ByArith(split, previous, comm_monoid.MonoidPowDef, At(real_ring.OfNumSuc, k)))
			})
	})
}
