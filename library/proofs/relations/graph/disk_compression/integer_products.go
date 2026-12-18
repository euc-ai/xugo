package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// IntProductZero — a finite integer product with a zero factor is zero: the
// product over S is f(x) times the product over the rest of S.
var IntProductZero = intProductZeroThm{family.Add(registry.ProofEntry{
	Name: "IntProductZero",
	Key:  "prop_89cdd284822bcc2",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀x:A. ∀f:(A → int).",
		Hypotheses: []string{
			"finite(S)",
			"x ∈ S",
			"f(x) = 0",
		},
		Conclusion: "Π_{i∈S} f(i) = 0",
	}, func(a *Argument, S *Expr[Set[A]], x *Expr[A], f *Arrow[A, Int], finiteS, xIn, vanishes Fact) {
		rest := a.Have(
			"S is x added to the rest of S, a finite set without x",
			"S = insert(x, S ∖ {x}) ∧ finite(S ∖ {x}) ∧ x ∉ S ∖ {x}",
			SplitConjAll(
				Case(
					"x is a point of S",
					BySets(xIn)),
				Case(
					"a finite set less a point is finite",
					By(finiteS, finite_set.FiniteDiff.At(S, a.TermAs[Set[A]]("{x}")))),
				Case(
					"x is not in the rest",
					BySets())))
		peeled := a.Have(
			"the product over S is f(x) times the product over the rest",
			"Π_{i∈insert(x, S ∖ {x})} f(i) = f(x) * Π_{i∈S ∖ {x}} f(i)",
			By(rest, int_product.IntProductClauses))
		a.Show(
			"and f(x) is 0",
			ByArith(rest, peeled, vanishes))
	}),
})}

// IntProductMasked — a finite product of factors masked by P is the product of
// the factors masked by whether every point passes P: one point that fails
// contributes a zero factor.
var IntProductMasked = intProductMaskedThm{family.Add(registry.ProofEntry{
	Name: "IntProductMasked",
	Key:  "prop_c0ce0e23e095a5ab",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀P:(A → bool). ∀f:(A → int).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "Π_{i∈S} COND(P(i), f(i), 0) = COND(∀i:A. i ∈ S ⇒ P(i), Π_{i∈S} f(i), 0)",
	}, func(a *Argument, S *Expr[Set[A]], P *Arrow[A, Bool], f *Arrow[A, Int], finiteS Fact) {
		masked := a.TermAs[Fun[A, Int]]("λi:A. COND(P(i), f(i), 0)")
		a.Cases(a.TermAs[Bool]("∀i:A. i ∈ S ⇒ P(i)"))
		a.When(
			"when every point of S passes P, each masked factor is f(i)",
			func(b *Argument, passes Fact) {
				unmasked := b.Have(
					"on S the mask lets every factor through",
					"∀i:A. i ∈ S ⇒ COND(P(i), f(i), 0) = f(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[A]("i")
						inS := c.Assume()
						c.Show(
							"i passes P",
							By(passes.At(i), inS))
					}))
				products := b.Have(
					"so the masked product is the product of f",
					"Π_{i∈S} COND(P(i), f(i), 0) = Π_{i∈S} f(i)",
					By(
						unmasked,
						monoidal.Congruence.At(b.TermAs[Op[Int]]("int_mul"), S, masked, f),
						int_ring.MonoidalMul,
						int_product.IntProductDef))
				b.Show(
					"which the mask on the right reads",
					By(passes, products))
			})
		a.Otherwise(
			"when some point of S fails P, its masked factor is 0",
			func(b *Argument, fails Fact) {
				i, failing := b.ObtainAs[A](
					"take a point i of S that fails P",
					"∃i:A. i ∈ S ∧ ¬P(i)",
					By(fails))
				zero := b.Have(
					"so the masked product vanishes",
					"Π_{i∈S} COND(P(i), f(i), 0) = 0",
					By(finiteS, failing, At(IntProductZero, S, i, masked)))
				b.Show(
					"as the mask on the right does",
					By(fails, zero))
			})
	}),
})}

// IntProductJointMask — a product of factors masked by P, times a product of
// indicators of Q, is the product of the factors masked by P holding on all of
// I and Q holding on all of J: each product reads its own mask, and a product
// of ones is 1.
var IntProductJointMask = intProductJointMaskThm{family.Add(registry.ProofEntry{
	Name: "IntProductJointMask",
	Key:  "prop_bc48046a061a6569",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀J:set(B). ∀P:(A → bool). ∀Q:(B → bool). ∀f:(A → int).",
		Hypotheses: []string{
			"finite(I)",
			"finite(J)",
		},
		Conclusion: "(Π_{i∈I} COND(P(i), f(i), 0)) * (Π_{j∈J} COND(Q(j), int_of_num(1), 0)) = " +
			"COND((∀i:A. i ∈ I ⇒ P(i)) ∧ (∀j:B. j ∈ J ⇒ Q(j)), Π_{i∈I} f(i), 0)",
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			J *Expr[Set[B]],
			P *Arrow[A, Bool],
			Q *Arrow[B, Bool],
			f *Arrow[A, Int],
			finiteI, finiteJ Fact,
		) {
			masked := a.Have(
				"the masked product is the product of f, masked by P holding on all of I",
				"Π_{i∈I} COND(P(i), f(i), 0) = COND(∀i:A. i ∈ I ⇒ P(i), Π_{i∈I} f(i), 0)",
				By(finiteI, At(IntProductMasked, I, P, f)))
			indicators := a.Have(
				"the product of indicators is the product of ones, masked by Q holding on all of J",
				"Π_{j∈J} COND(Q(j), int_of_num(1), 0) = COND(∀j:B. j ∈ J ⇒ Q(j), Π_{j∈J} int_of_num(1), 0)",
				By(finiteJ, At(IntProductMasked, J, Q, a.TermAs[Fun[B, Int]]("λj:B. 1"))))
			powerOfOne := a.Have(
				"a product of ones over J is a power of 1",
				"Π_{j∈J} int_of_num(1) = &1 ^ card(J)",
				By(finiteJ, int_product.IntProductConst.At(a.TermAs[Int]("1"), J)))
			ones := a.Have(
				"which is 1",
				"Π_{j∈J} int_of_num(1) = 1",
				By(Normalized, powerOfOne, int_pow.OnePow.At(a.TermAs[Nat]("card(J)"))))
			a.Cases(a.TermAs[Bool]("∀j:B. j ∈ J ⇒ Q(j)"))
			a.When(
				"where Q holds on all of J, the indicators multiply to 1",
				func(b *Argument, onJ Fact) {
					b.Cases(b.TermAs[Bool]("∀i:A. i ∈ I ⇒ P(i)"))
					b.When(
						"and where P holds on all of I, both sides are the product of f",
						func(c *Argument, onI Fact) {
							c.Show(
								"by the two masks",
								ByArith(onI, onJ, masked, ones, indicators))
						})
					b.Otherwise(
						"and where P fails somewhere on I, both sides are 0",
						func(c *Argument, offI Fact) {
							c.Show(
								"by the two masks",
								ByArith(offI, onJ, masked, ones, indicators))
						})
				})
			a.Otherwise(
				"where Q fails somewhere on J, the product of indicators is 0, and so are both sides",
				func(b *Argument, offJ Fact) {
					vanishes := b.Have(
						"the product of indicators is 0",
						"Π_{j∈J} COND(Q(j), int_of_num(1), 0) = 0",
						By(offJ, indicators))
					masksOff := b.Have(
						"the joint mask is off",
						"COND((∀i:A. i ∈ I ⇒ P(i)) ∧ (∀j:B. j ∈ J ⇒ Q(j)), Π_{i∈I} f(i), 0) = 0",
						By(offJ))
					b.Show(
						"so both sides are 0",
						ByArith(vanishes, masksOff))
				})
		}),
})}
