package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// CharacterPower — a Strassen character sends the n-th power of an element
// of the carrier to the n-th power of its value: by induction on n, the
// character being multiplicative and one at the unit.
var CharacterPower = characterPowerThm{family.Add(registry.ProofEntry{
	Name: "CharacterPower",
	Key:  "prop_dea55a654395180e",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀f:(A → real). ∀x:A. ∀n:num.",
		Hypotheses: []string{"strassen_character(S, f)", "x ∈ S.carrier"},
		Conclusion: "f(«power»(x, n)) = f(x) ^ n",
		Abbrev:     Abbrev{{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"}},
	}, func(
		a *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		f *Arrow[A, Real],
		x *Expr[A],
		n *Expr[Nat],
		character, xIn Fact,
	) {
		_, one, operations := readStrassenCharacter(a, character)
		a.Induct(n)
		a.Base(
			"the zeroth power is the unit, which the character sends to one",
			Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(real_pow.PowExpZeroClause)),
			By(one))
		a.Step(
			"the character carries one more factor x to one more factor f(x)",
			func(b *Argument, previous Fact) {
				b.StepArgs("j")
				j := b.TermAs[Nat]("j")
				b.Show(
					"apply multiplicativity and the induction hypothesis",
					Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(real_pow.PowExpSucClause)),
					By(xIn, order, PowerIn.At(S, x, j), operations.At(x, b.TermAs[A]("«power»(x, j)")), previous))
			})
	}),
})}

// CharacterCopies — a Strassen character sends k copies of the unit to k: by
// induction on k, each copy adding the unit, which the character sends to
// one.
var CharacterCopies = characterCopiesThm{family.Add(registry.ProofEntry{
	Name: "CharacterCopies",
	Key:  "prop_832ce4a3f8aa8cf5",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀f:(A → real). ∀k:num.",
		Hypotheses: []string{"strassen_character(S, f)"},
		Conclusion: "f(«copies»(k)) = &k",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(
		a *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		f *Arrow[A, Real],
		k *Expr[Nat],
		character Fact,
	) {
		unit := a.TermAs[A]("S.one")
		laws := readStrassenOrder(a, order)
		zero, one, operations := readStrassenCharacter(a, character)
		unitIn := a.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		a.Induct(k)
		a.Base(
			"zero copies are zero, which the character sends to zero",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			By(zero))
		a.Step(
			"one more copy adds one to the value",
			func(b *Argument, previous Fact) {
				b.StepArgs("j")
				j := b.TermAs[Nat]("j")
				sum := b.Have(
					"the character adds the values of the unit and of j copies",
					"f(S.one + «copies»(j)) = &1 + &j",
					By(
						unitIn,
						order,
						CopiesIn.At(S, j),
						operations.At(unit, b.TermAs[A]("«copies»(j)")),
						one,
						previous))
				b.Show(
					"the sum is the real number j + 1",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(sum, real_construction.OfNumAdd.At(b.TermAs[Nat]("1"), j)))
			})
	}),
})}

// StrassenPreorder characterizes subexponential power comparison by monotone characters.
var StrassenPreorder = strassenPreorderThm{family.Add(registry.ProofEntry{
	Name: "StrassenPreorder",
	Key:  "prop_c20d7b8dcd1dacd7",
	Reading: "For a Strassen preorder on a commutative semiring, comparison by every monotone " +
		"character is equivalent to power comparison with a subexponential number of copies.",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
		},
		Conclusion: "subexp_copies(S, x, y) ⇔ ∀f:(A → real). strassen_character(S, f) ⇒ f(x) ≤ f(y)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
			{Name: "scaled", Text: "λv:A. λn k:num. «copies»(k) * «power»(v, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		compareCharacterPowers := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀f:(A → real). ∀x y:A. ∀n k:num.",
			Hypotheses: []string{
				"strassen_character(S, f)",
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"«power»(x, n) ≤ «scaled»(y, n, k)",
			},
			Conclusion: "f(x) ^ n ≤ &k * f(y) ^ n",
		}, func(
			arg *Argument,
			order Fact,
			f *Arrow[A, Real],
			x, y *Expr[A],
			n, k *Expr[Nat],
			character, xIn, yIn, compared Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			one := arg.TermAs[A]("S.one")
			monoids := readStrassenOrder(arg, order)
			_, _, operations := readStrassenCharacter(arg, character)
			source := arg.TermAs[A]("«power»(x, n)")
			target := arg.TermAs[A]("«power»(y, n)")
			copies := arg.TermAs[A]("«copies»(k)")
			scaled := arg.TermAs[A]("«scaled»(y, n, k)")
			sourceIn := arg.Have(
				"the source power lies in the carrier",
				"«power»(x, n) ∈ S.carrier",
				By(xIn, At(comm_monoid.PowIn.Read(monoids.multiplication), x, n)))
			targetIn := arg.Have(
				"the target power lies in the carrier",
				"«power»(y, n) ∈ S.carrier",
				By(yIn, At(comm_monoid.PowIn.Read(monoids.multiplication), y, n)))
			copiesIn := arg.Have(
				"the sum of copies of the unit lies in the carrier",
				"«copies»(k) ∈ S.carrier",
				By(
					comm_monoid.IdentityIn.Read(monoids.multiplication),
					At(comm_monoid.PowIn.Read(monoids.addition), one, k)))
			scaledIn := arg.Have(
				"the scaled target lies in the carrier",
				"«scaled»(y, n, k) ∈ S.carrier",
				By(copiesIn, targetIn, At(comm_monoid.OpIn.Read(monoids.multiplication), copies, target)))
			mappedComparison := arg.Have(
				"the character preserves the power comparison",
				"f(«power»(x, n)) ≤ f(«scaled»(y, n, k))",
				By(sourceIn, scaledIn, compared, operations.At(source, scaled)))
			mappedProduct := arg.Have(
				"the character sends the scaled target to a product",
				"f(«scaled»(y, n, k)) = f(«copies»(k)) * f(«power»(y, n))",
				By(copiesIn, targetIn, operations.At(copies, target)))
			arg.Show(
				"evaluate the character on both powers and the copy count",
				By(
					mappedComparison,
					mappedProduct,
					order,
					character,
					xIn,
					yIn,
					CharacterPower.At(S, f, x, n),
					CharacterPower.At(S, f, y, n),
					CharacterCopies.At(S, f, k)))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y *Expr[A],
			xIn, yIn Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			arg.Iff()
			arg.Forward(
				"subexponential copies imply comparison by every character",
				func(forward *Argument, subexponential Fact) {
					f := forward.FixAs[Fun[A, Real]]("f")
					character := forward.Assume()
					_, _, operations := readStrassenCharacter(forward, character)
					targetNonnegative := forward.Have(
						"the character takes a nonnegative value on the target",
						"&0 ≤ f(y)",
						By(yIn, operations.At(y, y)))
					copyBounds := forward.Unfolded(subexponential, SubexpCopiesDef)
					valueBounds := forward.Have(
						"each copy rate bounds the powers of the character values",
						Statement{
							Binders:    "∀e:real.",
							Hypotheses: []string{"&0 < e"},
							Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ f(x) ^ n ≤ &k * f(y) ^ n",
						},
						Derive(func(rate *Argument) {
							e := rate.FixAs[Real]("e")
							positive := rate.Assume()
							N, eventual := rate.ObtainAs[Nat](
								"use the threshold for the copies at this rate",
								"∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ «power»(x, n) ≤ «scaled»(y, n, k)",
								By(positive, copyBounds.At(e)))
							rate.Take(N)
							n := rate.FixAs[Nat]("n")
							late := rate.Assume()
							k, copies := rate.ObtainAs[Nat](
								"choose an admissible number of copies",
								"∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ «power»(x, n) ≤ «scaled»(y, n, k)",
								By(late, eventual.At(n)))
							rate.Take(k)
							rate.Show(
								"the character carries the copy comparison to its values",
								By(
									order,
									character,
									xIn,
									yIn,
									copies,
									At(ctx.AtTypeVars(compareCharacterPowers, TypeBinder.BindA[A]()), S, f, x, y, n, k)))
						}))
					forward.Show(
						"a subexponential count cannot reverse the order of the values",
						By(
							targetNonnegative,
							valueBounds,
							real_exp_log.SubexponentialFactorsKeepOrder.At(
								forward.TermAs[Real]("f(x)"), forward.TermAs[Real]("f(y)"))))
				})
			arg.Backward(
				"a failed power comparison produces a separating character",
				func(backward *Argument, spectralOrder Fact) {
					failed := backward.SupposeNot()
					f, separates := backward.UnpackAs[Fun[A, Real]](
						GroupPremises(order, xIn, yIn, failed, SeparatingCharacter.At(S, x, y)), "f")
					parts := backward.Conjuncts(
						separates,
						"the separator is a character",
						"the separator reverses the comparison")
					backward.Show(
						"the separating character contradicts comparison by every character",
						By(
							parts[0],
							parts[1],
							spectralOrder.At(f),
							real_order_ring.NotLessEq.At(backward.TermAs[Real]("f(y)"), backward.TermAs[Real]("f(x)"))))
				})
		})
	}),
})}

func readStrassenCharacter(arg *Argument, character Fact) (zero, one, operations Fact) {
	laws := arg.Conjuncts(
		arg.Unfolded(character, StrassenCharacterDef),
		"zero is preserved",
		"one is preserved",
		"nonnegativity, additivity, multiplicativity, and monotonicity",
	)
	return laws[0], laws[1], laws[2]
}
