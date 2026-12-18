// states.go — the states of a preordered monoid: real functions vanishing at
// zero and off the carrier, nonnegative, additive and monotone on the
// carrier. They form a convex cone, translation by a multiplier keeps them,
// and a multiplicative state normalized at the unit that reverses a strict
// gap is a separating character.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// StateSpaceMembership — a function is a state for a relation r exactly
// when it vanishes at zero and off the carrier, is nonnegative on the
// carrier, adds over sums of the carrier and is monotone for r on the
// carrier: the five sets cut out the five laws one by one.
var StateSpaceMembership = stateSpaceMembershipThm{family.Add(registry.ProofEntry{
	Name: "StateSpaceMembership",
	Key:  "prop_efe382bb9a63276",
	Build: family.Theorem(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool). ∀f:(A → real).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)"},
		Conclusion: "f ∈ strassen_states(M, a, z, r) ⇔ «stateLaws»(r, f)",
		Abbrev: Abbrev{
			{Name: "stateLaws", Text: "λR:(A → A → bool). λg:(A → real). " +
				"    g(z) = &0 ∧ " +
				"    (∀x:A. x ∉ M ⇒ g(x) = &0) ∧ " +
				"    (∀x:A. x ∈ M ⇒ &0 ≤ g(x)) ∧ " +
				"    (∀x y:A. x ∈ M ∧ y ∈ M ⇒ g(a(x, y)) = g(x) + g(y)) ∧ " +
				"    (∀x y:A. x ∈ M ∧ y ∈ M ∧ R(x, y) ⇒ g(x) ≤ g(y))"},
		},
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		r *Arrow2[A, A, Bool],
		f *Arrow[A, Real],
		monoid Fact,
	) {
		arg.Iff()
		arg.Forward(
			"a state satisfies the five laws",
			func(b *Argument, stateFact Fact) {
				state := b.Simplified(stateFact, Fwd(StrassenStatesDef))
				additivePanel := b.Have(
					"f adds over every pair of M whose sum lies in M",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ a(fst(p), snd(p)) ∈ M}"},
						Conclusion: "f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))",
					},
					BySets(state))
				monotonePanel := b.Have(
					"f is monotone over every pair of M compared by r",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ r(fst(p), snd(p))}"},
						Conclusion: "f(fst(p)) ≤ f(snd(p))",
					},
					BySets(state))
				b.Show(
					"read the five panels",
					SplitConjAll(
						Case(
							"f vanishes at zero",
							BySets(state)),
						Case(
							"f vanishes off M",
							BySets(state)),
						Case(
							"f is nonnegative on M",
							BySets(state)),
						Case(
							"f is additive on M",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								y := c.FixAs[A]("y")
								inM := c.Conjuncts(
									c.Assume(),
									"x lies in M",
									"y lies in M")
								pair := c.Have(
									"the pair (x, y) has its sum in M",
									"(x, y) ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ a(fst(p), snd(p)) ∈ M}",
									BySets(
										inM[0],
										inM[1],
										At(comm_monoid.OpIn.Read(monoid), x, y),
										pairs.Fst.At(x, y),
										pairs.Snd.At(x, y)))
								c.Show(
									"additivity at the pair",
									By(pair, additivePanel.At(c.Term("(x, y)")), pairs.Fst.At(x, y), pairs.Snd.At(x, y)))
							})),
						Case(
							"f is monotone for r on M",
							Derive(func(c *Argument) {
								x := c.FixAs[A]("x")
								y := c.FixAs[A]("y")
								given := c.Conjuncts(
									c.Assume(),
									"x lies in M",
									"y lies in M",
									"r(x, y)")
								pair := c.Have(
									"the pair (x, y) is compared by r",
									"(x, y) ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ r(fst(p), snd(p))}",
									BySets(given[0], given[1], given[2], pairs.Fst.At(x, y), pairs.Snd.At(x, y)))
								c.Show(
									"monotonicity at the pair",
									By(pair, monotonePanel.At(c.Term("(x, y)")), pairs.Fst.At(x, y), pairs.Snd.At(x, y)))
							}))))
			})
		arg.Backward(
			"the five laws place f in each panel",
			func(b *Argument, stateLaws Fact) {
				laws := b.Conjuncts(
					stateLaws,
					"f vanishes at zero",
					"f vanishes off M",
					"f is nonnegative on M",
					"f is additive on M",
					"f is monotone for r on M")
				additivePanel := b.Have(
					"f adds over every pair of M whose sum lies in M",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ a(fst(p), snd(p)) ∈ M}"},
						Conclusion: "f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[A, A]]("p")
						inPanel := c.Conjuncts(
							c.Assume(),
							"the first coordinate lies in M",
							"the second coordinate lies in M",
							"their sum lies in M")
						c.Show(
							"additivity at the coordinates",
							By(inPanel[0], inPanel[1], laws[3].At(c.Term("fst(p)"), c.Term("snd(p)"))))
					}))
				monotonePanel := b.Have(
					"f is monotone over every pair of M compared by r",
					Statement{
						Binders:    "∀p:prod(A, A).",
						Hypotheses: []string{"p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ r(fst(p), snd(p))}"},
						Conclusion: "f(fst(p)) ≤ f(snd(p))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[A, A]]("p")
						inPanel := c.Conjuncts(
							c.Assume(),
							"the first coordinate lies in M",
							"the second coordinate lies in M",
							"r compares them")
						c.Show(
							"monotonicity at the coordinates",
							By(inPanel[0], inPanel[1], inPanel[2], laws[4].At(c.Term("fst(p)"), c.Term("snd(p)"))))
					}))
				b.Show(
					"f lies in each of the five sets",
					Simp(Fwd(StrassenStatesDef)),
					BySets(laws[0], laws[1], laws[2], additivePanel, monotonePanel))
			})
	}),
})}

// StatesFormCone — the states form a convex cone: the zero function is a
// state, and t·f + g is a state for states f, g and t ≥ 0, each law being
// linear in the function.
var StatesFormCone = statesFormConeThm{family.Add(registry.ProofEntry{
	Name: "StatesFormCone",
	Key:  "prop_ef02dc232f9cf986",
	Build: family.Theorem(Statement{
		Binders:    "∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool).",
		Hypotheses: []string{"comm_monoid_on(M, a, z)"},
		Conclusion: "(λx:A. real_of_num(0)) ∈ strassen_states(M, a, z, r) ∧ " +
			"(∀f g:(A → real). ∀t:real. " +
			"    f ∈ strassen_states(M, a, z, r) ∧ g ∈ strassen_states(M, a, z, r) ∧ &0 ≤ t ⇒ " +
			"    (λx:A. t * f(x) + g(x)) ∈ strassen_states(M, a, z, r))",
		Abbrev: Abbrev{
			{Name: "stateLaws", Text: "λR:(A → A → bool). λg:(A → real). " +
				"    g(z) = &0 ∧ " +
				"    (∀x:A. x ∉ M ⇒ g(x) = &0) ∧ " +
				"    (∀x:A. x ∈ M ⇒ &0 ≤ g(x)) ∧ " +
				"    (∀x y:A. x ∈ M ∧ y ∈ M ⇒ g(a(x, y)) = g(x) + g(y)) ∧ " +
				"    (∀x y:A. x ∈ M ∧ y ∈ M ∧ R(x, y) ⇒ g(x) ≤ g(y))"},
		},
	}, func(
		arg *Argument,
		M *Expr[Set[A]],
		a *Arrow2[A, A, A],
		z *Expr[A],
		r *Arrow2[A, A, Bool],
		monoid Fact,
	) {
		zero := arg.TermAs[Fun[A, Real]]("λx:A. real_of_num(0)")
		zeroLaws := arg.Have(
			"the zero function satisfies the state laws",
			"«stateLaws»(r, λx:A. real_of_num(0))",
			ByArith())
		arg.Show(
			"the zero function and the combinations t·f + g are states",
			SplitConj(
				Case(
					"the zero function is a state",
					By(zeroLaws, monoid, StateSpaceMembership.At(M, a, z, r, zero))),
				Case(
					"t·f + g is a state",
					Derive(func(b *Argument) {
						f := b.FixAs[Fun[A, Real]]("f")
						g := b.FixAs[Fun[A, Real]]("g")
						t := b.FixAs[Real]("t")
						given := b.Conjuncts(
							b.Assume(),
							"f is a state",
							"g is a state",
							"t is nonnegative")
						fState := b.Have(
							"f satisfies the state laws",
							"«stateLaws»(r, f)",
							By(given[0], monoid, StateSpaceMembership.At(M, a, z, r, f)))
						gState := b.Have(
							"g satisfies the state laws",
							"«stateLaws»(r, g)",
							By(given[1], monoid, StateSpaceMembership.At(M, a, z, r, g)))
						fLaws := b.Conjuncts(
							fState,
							"f vanishes at zero",
							"f vanishes off M",
							"f is nonnegative on M",
							"f is additive on M",
							"f is monotone on M")
						gLaws := b.Conjuncts(
							gState,
							"g vanishes at zero",
							"g vanishes off M",
							"g is nonnegative on M",
							"g is additive on M",
							"g is monotone on M")
						combined := b.Have(
							"each law is linear, so t·f + g satisfies it",
							"«stateLaws»(r, λx:A. t * f(x) + g(x))",
							SplitConjAll(
								Case(
									"t·f + g vanishes at zero",
									ByArith(fLaws[0], gLaws[0])),
								Case(
									"t·f + g vanishes off M",
									Derive(func(c *Argument) {
										v := c.FixAs[A]("v")
										outside := c.Assume()
										c.Show(
											"both vanish at v",
											ByArith(outside, fLaws[1].At(v), gLaws[1].At(v)))
									})),
								Case(
									"t·f + g is nonnegative on M",
									Derive(func(c *Argument) {
										v := c.FixAs[A]("v")
										inM := c.Assume()
										c.Show(
											"a nonnegative multiple plus a nonnegative value",
											ByArith(inM, given[2], fLaws[2].At(v), gLaws[2].At(v)))
									})),
								Case(
									"t·f + g is additive on M",
									Derive(func(c *Argument) {
										v := c.FixAs[A]("v")
										w := c.FixAs[A]("w")
										inM := c.Conjuncts(
											c.Assume(),
											"v lies in M",
											"w lies in M")
										fAdditive := c.Have(
											"f(v + w) = f(v) + f(w)",
											"f(a(v, w)) = f(v) + f(w)",
											By(inM[0], inM[1], fLaws[3].At(v, w)))
										gAdditive := c.Have(
											"g(v + w) = g(v) + g(w)",
											"g(a(v, w)) = g(v) + g(w)",
											By(inM[0], inM[1], gLaws[3].At(v, w)))
										c.Show(
											"add the two additivity laws, the first scaled by t",
											ByArith(Scaled(t, fAdditive), gAdditive))
									})),
								Case(
									"t·f + g is monotone on M",
									Derive(func(c *Argument) {
										v := c.FixAs[A]("v")
										w := c.FixAs[A]("w")
										compared := c.Conjuncts(
											c.Assume(),
											"v lies in M",
											"w lies in M",
											"r(v, w)")
										fBelow := c.Have(
											"f(v) ≤ f(w)",
											"f(v) ≤ f(w)",
											By(compared[0], compared[1], compared[2], fLaws[4].At(v, w)))
										c.Show(
											"a nonnegative multiple keeps the comparison",
											ByArith(
												fBelow,
												given[2],
												compared[0],
												compared[1],
												compared[2],
												gLaws[4].At(v, w),
												real_order_ring.LessEqMulLeft.At(t, c.TermAs[Real]("f(v)"), c.TermAs[Real]("f(w)"))))
									}))))
						b.Show(
							"so t·f + g is a state",
							By(
								combined,
								monoid,
								StateSpaceMembership.At(M, a, z, r, b.TermAs[Fun[A, Real]]("λx:A. t * f(x) + g(x)"))))
					}))))
	}),
})}

// StatesTranslationInvariant — when multiplication keeps r, the translate
// x ↦ f(w·x) of a state f by an element w of the carrier, cut off outside
// the carrier, is again a state: w·0 = 0, w·(x + y) = w·x + w·y, and r is
// carried by w.
var StatesTranslationInvariant = statesTranslationInvariantThm{family.Add(registry.ProofEntry{
	Name: "StatesTranslationInvariant",
	Key:  "prop_2ca75f78bdadcd08",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀r:(A → A → bool). ∀w:A. ∀f:(A → real).",
		Hypotheses: []string{
			"∀v x y:A. v ∈ S.carrier ∧ x ∈ S.carrier ∧ y ∈ S.carrier ∧ r(x, y) ⇒ r(v * x, v * y)",
			"w ∈ S.carrier",
			"f ∈ strassen_states(S.carrier, S.add, S.zero, r)",
		},
		Conclusion: "(λx:A. COND(x ∈ S.carrier, f(w * x), &0)) ∈ " +
			"strassen_states(S.carrier, S.add, S.zero, r)",
		Abbrev: Abbrev{
			{Name: "stateLaws", Text: "λR:(A → A → bool). λg:(A → real). " +
				"    g(S.zero) = &0 ∧ " +
				"    (∀x:A. x ∉ S.carrier ⇒ g(x) = &0) ∧ " +
				"    (∀x:A. x ∈ S.carrier ⇒ &0 ≤ g(x)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ g(x + y) = g(x) + g(y)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ∧ R(x, y) ⇒ g(x) ≤ g(y))"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact, r *Arrow2[A, A, Bool],
		w *Expr[A],
		f *Arrow[A, Real],
		carried, wIn, state Fact,
	) {
		carrier := arg.TermAs[Set[A]]("S.carrier")
		add := arg.TermAs[Fun2[A, A, A]]("S.add")
		zero := arg.TermAs[A]("S.zero")
		laws := readStrassenOrder(arg, order)
		fState := arg.Have(
			"f satisfies the state laws",
			"«stateLaws»(r, f)",
			By(state, laws.addition, StateSpaceMembership.At(carrier, add, zero, r, f)))
		fLaws := arg.Conjuncts(
			fState,
			"f vanishes at zero",
			"f vanishes off M",
			"f is nonnegative on M",
			"f is additive on M",
			"f is monotone on M")
		zeroIn := arg.Have(
			"zero lies in the carrier",
			"S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.addition)))
		wZero := arg.Have(
			"w·0 = 0",
			"w * S.zero = S.zero",
			By(wIn, laws.elements.At(w)))
		translatedLaws := arg.Have(
			"the translate satisfies the state laws",
			"«stateLaws»(r, λx:A. COND(x ∈ S.carrier, f(w * x), &0))",
			SplitConjAll(
				Case(
					"it vanishes at zero, as w·0 = 0",
					By(Normalized, zeroIn, wZero, fLaws[0])),
				Case(
					"it vanishes off M by its cut-off",
					Derive(func(b *Argument) {
						b.FixAs[A]("x")
						outside := b.Assume()
						b.Show(
							"the cut-off value",
							By(outside))
					})),
				Case(
					"it is nonnegative on M",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						xIn := b.Assume()
						productIn := b.Have(
							"w·x lies in the carrier",
							"w * x ∈ S.carrier",
							By(wIn, xIn, At(comm_monoid.OpIn.Read(laws.multiplication), w, x)))
						b.Show(
							"f is nonnegative at w·x",
							By(xIn, productIn, fLaws[2].At(b.TermAs[A]("w * x"))))
					})),
				Case(
					"it is additive on M, as w distributes over sums",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						inM := b.Conjuncts(
							b.Assume(),
							"x lies in M",
							"y lies in M")
						productsIn := b.Have(
							"w·x and w·y lie in the carrier",
							"w * x ∈ S.carrier ∧ w * y ∈ S.carrier",
							By(
								wIn,
								inM[0],
								inM[1],
								At(comm_monoid.OpIn.Read(laws.multiplication), w, x),
								At(comm_monoid.OpIn.Read(laws.multiplication), w, y)))
						sumIn := b.Have(
							"x + y lies in the carrier",
							"x + y ∈ S.carrier",
							By(inM[0], inM[1], At(comm_monoid.OpIn.Read(laws.addition), x, y)))
						distribute := b.Have(
							"w·(x + y) = w·x + w·y",
							"w * (x + y) = w * x + w * y",
							By(wIn, inM[0], inM[1], laws.operations.At(w, x, y)))
						b.Show(
							"f is additive at w·x and w·y",
							By(
								inM[0],
								inM[1],
								sumIn,
								productsIn,
								distribute,
								fLaws[3].At(b.TermAs[A]("w * x"), b.TermAs[A]("w * y"))))
					})),
				Case(
					"it is monotone on M, as w carries r",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						compared := b.Conjuncts(
							b.Assume(),
							"x lies in M",
							"y lies in M",
							"r(x, y)")
						productsIn := b.Have(
							"w·x and w·y lie in the carrier",
							"w * x ∈ S.carrier ∧ w * y ∈ S.carrier",
							By(
								wIn,
								compared[0],
								compared[1],
								At(comm_monoid.OpIn.Read(laws.multiplication), w, x),
								At(comm_monoid.OpIn.Read(laws.multiplication), w, y)))
						b.Show(
							"f is monotone at w·x ≤ w·y",
							By(
								wIn,
								compared[0],
								compared[1],
								compared[2],
								productsIn,
								carried.At(w, x, y),
								fLaws[4].At(b.TermAs[A]("w * x"), b.TermAs[A]("w * y"))))
					}))))
		arg.Show(
			"so the translate is a state",
			By(
				translatedLaws,
				laws.addition,
				StateSpaceMembership.At(
					carrier,
					add,
					zero,
					r,
					arg.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ S.carrier, f(w * x), &0)"))))
	}),
})}

// CharacterFromState — a state f for a relation R containing r, normalized
// at the unit and multiplicative on the carrier, is a Strassen character;
// if R puts n·y + 1 below n·x, then f(n)·f(y) + 1 ≤ f(n)·f(x) forces
// f(y) < f(x).
var CharacterFromState = characterFromStateThm{family.Add(registry.ProofEntry{
	Name: "CharacterFromState",
	Key:  "prop_ba8229e65a5c5d55",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀R:(A → A → bool). ∀x y:A. ∀n:num. ∀f:(A → real).",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"∀v w:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ v ≤ w ⇒ R(v, w)",
			"f ∈ strassen_states(S.carrier, S.add, S.zero, R)",
			"f(S.one) = &1",
			"∀v w:A. v ∈ S.carrier ∧ w ∈ S.carrier ⇒ f(v * w) = f(v) * f(w)",
			"R(«copies»(n) * y + S.one, «copies»(n) * x)",
		},
		Conclusion: "strassen_character(S, f) ∧ f(y) < f(x)",
		Abbrev: Abbrev{
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
			{Name: "stateLaws", Text: "λR:(A → A → bool). λg:(A → real). " +
				"    g(S.zero) = &0 ∧ " +
				"    (∀x:A. x ∉ S.carrier ⇒ g(x) = &0) ∧ " +
				"    (∀x:A. x ∈ S.carrier ⇒ &0 ≤ g(x)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ⇒ g(x + y) = g(x) + g(y)) ∧ " +
				"    (∀x y:A. x ∈ S.carrier ∧ y ∈ S.carrier ∧ R(x, y) ⇒ g(x) ≤ g(y))"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact, R *Arrow2[A, A, Bool],
		x, y *Expr[A],
		n *Expr[Nat],
		f *Arrow[A, Real],
		xIn, yIn, contained, state, unit, multiplicative, reversed Fact,
	) {
		carrier := arg.TermAs[Set[A]]("S.carrier")
		add := arg.TermAs[Fun2[A, A, A]]("S.add")
		zero := arg.TermAs[A]("S.zero")
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		copies := arg.TermAs[A]("«copies»(n)")
		scaledY := arg.TermAs[A]("«copies»(n) * y")
		fState := arg.Have(
			"f satisfies the state laws for R",
			"«stateLaws»(R, f)",
			By(state, laws.addition, StateSpaceMembership.At(carrier, add, zero, R, f)))
		fLaws := arg.Conjuncts(
			fState,
			"f vanishes at zero",
			"f vanishes off M",
			"f is nonnegative on M",
			"f is additive on M",
			"f is monotone for R on M")
		unitIn := arg.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		copiesIn := arg.Have(
			"n copies of the unit lie in the carrier",
			"«copies»(n) ∈ S.carrier",
			By(order, CopiesIn.At(S, n)))
		scaledIn := arg.Have(
			"n·x and n·y lie in the carrier",
			"«copies»(n) * x ∈ S.carrier ∧ «copies»(n) * y ∈ S.carrier",
			By(order, xIn, yIn, ScaledIn.At(S, x, n), ScaledIn.At(S, y, n)))
		targetIn := arg.Have(
			"n·y + 1 lies in the carrier",
			"«copies»(n) * y + S.one ∈ S.carrier",
			By(scaledIn, unitIn, At(comm_monoid.OpIn.Read(laws.addition), scaledY, one)))
		arg.Show(
			"f is a character with f(y) < f(x)",
			SplitConj(
				Case(
					"f is a character",
					Unfold(StrassenCharacterDef),
					SplitConjAll(
						Case(
							"f vanishes at zero",
							By(fLaws[0])),
						Case(
							"f is one at the unit",
							By(unit)),
						Case(
							"on the carrier f is nonnegative, additive, multiplicative and monotone",
							Derive(func(b *Argument) {
								v := b.FixAs[A]("v")
								w := b.FixAs[A]("w")
								inM := b.Conjuncts(
									b.Assume(),
									"v lies in M",
									"w lies in M")
								b.Show(
									"each law at v and w",
									SplitConjAll(
										Case(
											"f(v) is nonnegative",
											By(inM[0], fLaws[2].At(v))),
										Case(
											"f(v + w) = f(v) + f(w)",
											By(inM[0], inM[1], fLaws[3].At(v, w))),
										Case(
											"f(v·w) = f(v)·f(w)",
											By(inM[0], inM[1], multiplicative.At(v, w))),
										Case(
											"r(v, w) gives R(v, w), so f(v) ≤ f(w)",
											Derive(func(c *Argument) {
												below := c.Assume()
												c.Show(
													"f is monotone for R",
													By(inM[0], inM[1], below, contained.At(v, w), fLaws[4].At(v, w)))
											}))))
							})))),
				Case(
					"f(y) < f(x)",
					Derive(func(b *Argument) {
						bounded := b.Have(
							"f(n·y + 1) ≤ f(n·x)",
							"f(«copies»(n) * y + S.one) ≤ f(«copies»(n) * x)",
							By(
								targetIn,
								scaledIn,
								reversed,
								fLaws[4].At(b.TermAs[A]("«copies»(n) * y + S.one"), b.TermAs[A]("«copies»(n) * x"))))
						sum := b.Have(
							"f(n·y + 1) = f(n·y) + f(1)",
							"f(«copies»(n) * y + S.one) = f(«copies»(n) * y) + f(S.one)",
							By(scaledIn, unitIn, fLaws[3].At(scaledY, one)))
						products := b.Have(
							"f(n·x) = f(n)·f(x) and f(n·y) = f(n)·f(y)",
							"f(«copies»(n) * x) = f(«copies»(n)) * f(x) ∧ f(«copies»(n) * y) = f(«copies»(n)) * f(y)",
							By(copiesIn, xIn, yIn, multiplicative.At(copies, x), multiplicative.At(copies, y)))
						copiesNonnegative := b.Have(
							"f(n) is nonnegative",
							"&0 ≤ f(«copies»(n))",
							By(copiesIn, fLaws[2].At(copies)))
						notBelow := b.SupposeNot()
						b.Show(
							"f(x) ≤ f(y) would give f(n)·f(x) ≤ f(n)·f(y), against the gap of one",
							ByArith(
								notBelow,
								bounded,
								sum,
								products,
								copiesNonnegative,
								unit,
								real_order_ring.LessEqMulLeft.At(f.Apply(copies), f.Apply(x), f.Apply(y))))
					}))))
	}),
})}
