package indexed_functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// JointChoiceRow — the row of a joint choice is a choice: a function z on the pairs of an index
// of J and a point of its set P(i), below r at every pair and 0 off the pairs, has at every
// index i of J the row x ↦ z((i, x)), which is below r(i, ·) on P(i) and 0 off it. A point x
// lies in P(i) exactly when the pair (i, x) is one of the pairs, so the two conditions on the
// row are those on z at the pairs (i, x).
var JointChoiceRow = jointChoiceRowThm{family.Add(registry.ProofEntry{
	Name: "JointChoiceRow",
	Key:  "prop_303ee872f2cbd745",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). ∀P:(A → set(C)). ∀r:(A → C → num). ∀z:(prod(A, C) → num). ∀i:A.",
		Hypotheses: []string{
			"z ∈ indexed_functions(«pairs», λp:prod(A, C). 0, λp:prod(A, C). {j:num | j < r(fst(p), snd(p))})",
			"i ∈ J",
		},
		Conclusion: "(λx:C. z((i, x))) ∈ indexed_functions(P(i), λx:C. 0, λx:C. {j:num | j < r(i, x)})",
		Abbrev: Abbrev{
			{Name: "pairs", Text: "{p:prod(A, C) | fst(p) ∈ J ∧ snd(p) ∈ P(fst(p))}"},
		},
	},
		func(
			a *Argument,
			J *Expr[Set[A]],
			P *Arrow[A, Set[C]],
			r *Arrow2[A, C, Nat],
			z *Arrow[Prod[A, C], Nat],
			i *Expr[A],
			joint, inJ Fact,
		) {
			below := a.Have(
				"at a point x of P(i) the pair (i, x) is one of the pairs, where z is below r",
				"∀x:C. x ∈ P(i) ⇒ z((i, x)) < r(i, x)",
				BySets(joint, inJ, IndexedFunctionsCoordinate, pairs.Fst, pairs.Snd))
			zero := a.Have(
				"at a point x off P(i) the pair (i, x) is off the pairs, where z is 0",
				"∀x:C. x ∉ P(i) ⇒ z((i, x)) = 0",
				BySets(joint, inJ, IndexedFunctionsInactive, pairs.Fst, pairs.Snd))
			a.Show(
				"so the row is below r(i, ·) on P(i) and 0 off it",
				BySets(
					below,
					zero,
					IndexedFunctionsDef.At(
						P.Apply(i),
						a.TermAs[Fun[C, Nat]]("λx:C. 0"),
						a.TermAs[Fun[C, Set[Nat]]]("λx:C. {j:num | j < r(i, x)}"))))
		}),
})}

// CurriedChoices — the tuples of images are the images of the joint choices: when at every index i
// of J the set F(i) is the one-to-one image under ξ(i) of the choices of a number below r(i, x) at
// each point x of P(i), the tuples picking a member of F(i) at every index are the one-to-one image
// of the choices of a number below r at each pair of an index and a point, a joint choice z giving
// at i the image of its row x ↦ z((i, x)). A tuple of members picks a choice at every index, and
// the joint choice glued from these choices has it as its tuple; two joint choices with one tuple
// have equal rows, each ξ(i) being one-to-one, so they agree at every pair.
var CurriedChoices = curriedChoicesThm{family.Add(registry.ProofEntry{
	Name: "CurriedChoices",
	Key:  "prop_919183a3acff4116",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(A). " +
			"∀P:(A → set(C)). " +
			"∀r:(A → C → num). " +
			"∀F:(A → set(B)). " +
			"∀ξ:(A → (C → num) → B). " +
			"∀d:(A → B).",
		Hypotheses: []string{
			"∀i:A. i ∈ J ⇒ F(i) = image(ξ(i), «choices»(i)) ∧ injective_on(«choices»(i), ξ(i))",
		},
		Conclusion: "indexed_functions(J, d, F) = image(«tuple», «joint») ∧ " +
			"injective_on(«joint», «tuple») ∧ " +
			"(∀z:(prod(A, C) → num). ∀i:A. z ∈ «joint» ∧ i ∈ J ⇒ (λx:C. z((i, x))) ∈ «choices»(i))",
		Abbrev: Abbrev{
			{Name: "choices", Text: "λi:A. indexed_functions(P(i), λx:C. 0, λx:C. {j:num | j < r(i, x)})"},
			{Name: "pairs", Text: "{p:prod(A, C) | fst(p) ∈ J ∧ snd(p) ∈ P(fst(p))}"},
			{Name: "joint", Text: "indexed_functions(«pairs», " +
				"    λp:prod(A, C). 0, " +
				"    λp:prod(A, C). {j:num | j < r(fst(p), snd(p))})"},
			{Name: "tuple", Text: "λz:(prod(A, C) → num). λi:A. COND(i ∈ J, ξ(i, λx:C. z((i, x))), d(i))"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[A]],
			P *Arrow[A, Set[C]],
			r *Arrow2[A, C, Nat],
			F *Arrow[A, Set[B]],
			ξ *Arrow2[A, Fun[C, Nat], B],
			d *Arrow[A, B],
			images Fact,
		) {
			joint := arg.TermAs[Set[Fun[Prod[A, C], Nat]]]("«joint»")
			tuple := arg.TermAs[Fun2[Fun[Prod[A, C], Nat], A, B]]("«tuple»")
			pairSet := arg.TermAs[Set[Prod[A, C]]]("«pairs»")
			zeroOff := arg.TermAs[Fun[Prod[A, C], Nat]]("λp:prod(A, C). 0")
			belowR := arg.TermAs[Fun[Prod[A, C], Set[Nat]]]("λp:prod(A, C). {j:num | j < r(fst(p), snd(p))}")

			rows := arg.Have(
				"the row of a joint choice at an index of J is a choice there",
				"∀z:(prod(A, C) → num). ∀i:A. z ∈ «joint» ∧ i ∈ J ⇒ (λx:C. z((i, x))) ∈ «choices»(i)",
				By(At(JointChoiceRow, J, P, r)))
			into := arg.Have(
				"the tuple of a joint choice picks a member of F(i) at every index of J",
				"∀z:(prod(A, C) → num). z ∈ «joint» ⇒ «tuple»(z) ∈ indexed_functions(J, d, F)",
				Derive(func(sub *Argument) {
					z := sub.FixAs[Fun[Prod[A, C], Nat]]("z")
					zIn := sub.Assume()
					inF := sub.Have(
						"at an index of J the tuple is the image under ξ(i) of the row of z, a choice at i",
						"∀i:A. i ∈ J ⇒ «tuple»(z, i) ∈ F(i)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							inJ := inner.Assume()
							inner.Show(
								"and F(i) is the image under ξ(i) of the choices at i",
								By(
									inJ,
									zIn,
									rows.At(z, i),
									images.At(i),
									set_basic.InImage.At(
										inner.TermAs[Fun[Fun[C, Nat], B]]("ξ(i)"),
										inner.TermAs[Set[Fun[C, Nat]]]("«choices»(i)"),
										inner.TermAs[B]("«tuple»(z, i)"))))
						}))
					offJ := sub.Have(
						"and off J it is the default d",
						"∀i:A. i ∉ J ⇒ «tuple»(z, i) = d(i)",
						BySets())
					sub.Show(
						"so it is a tuple of members",
						BySets(inF, offJ, IndexedFunctionsDef.At(J, d, F)))
				}))
			onto := arg.Have(
				"every tuple of members is the tuple of a joint choice",
				"∀Y:(A → B). Y ∈ indexed_functions(J, d, F) ⇒ ∃z:(prod(A, C) → num). z ∈ «joint» ∧ Y = «tuple»(z)",
				Derive(func(sub *Argument) {
					Y := sub.FixAs[Fun[A, B]]("Y")
					member := sub.Assume()
					picked := sub.Have(
						"at an index of J the member Y(i) of F(i) is the image under ξ(i) of a choice at i",
						"∀i:A. i ∈ J ⇒ ∃c:(C → num). c ∈ «choices»(i) ∧ Y(i) = ξ(i, c)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							inJ := inner.Assume()
							inner.Show(
								"F(i) being the image of the choices at i",
								By(
									inJ,
									member,
									images.At(i),
									IndexedFunctionsCoordinate.At(J, d, F, i, Y),
									set_basic.InImage.At(
										inner.TermAs[Fun[Fun[C, Nat], B]]("ξ(i)"),
										inner.TermAs[Set[Fun[C, Nat]]]("«choices»(i)"),
										inner.TermAs[B]("Y(i)"))))
						}))
					_, choice := sub.ObtainAs[Fun2[A, C, Nat]](
						"pick one such choice w(i) at every index of J",
						"∃w:(A → C → num). ∀i:A. i ∈ J ⇒ w(i) ∈ «choices»(i) ∧ Y(i) = ξ(i, w(i))",
						By(picked))
					below := sub.Have(
						"at a point of P(i) the picked choice is below r",
						"∀i:A. ∀x:C. i ∈ J ∧ x ∈ P(i) ⇒ w(i, x) < r(i, x)",
						BySets(choice, IndexedFunctionsCoordinate))
					zero := sub.Have(
						"and off P(i) it is 0",
						"∀i:A. ∀x:C. i ∈ J ∧ x ∉ P(i) ⇒ w(i, x) = 0",
						BySets(choice, IndexedFunctionsInactive))
					Z, glued := sub.LetAs[Fun[Prod[A, C], Nat]](
						"Z",
						"λp:prod(A, C). COND(p ∈ «pairs», w(fst(p), snd(p)), 0)")
					onPairs := sub.Have(
						"at a pair Z is the choice picked at its index, read at its point",
						"∀p:prod(A, C). p ∈ «pairs» ⇒ Z(p) = w(fst(p), snd(p))",
						By(glued))
					offPairs := sub.Have(
						"and off the pairs Z is 0",
						"∀p:prod(A, C). p ∉ «pairs» ⇒ Z(p) = 0",
						By(glued))
					isJoint := sub.Have(
						"so Z is a joint choice: below r at every pair, as the picked choices are, and 0 off the pairs",
						"Z ∈ «joint»",
						BySets(onPairs, offPairs, below, IndexedFunctionsDef.At(pairSet, zeroOff, belowR)))
					rowsOfZ := sub.Have(
						"the row of Z at an index of J is the choice picked there",
						"∀i:A. i ∈ J ⇒ (λx:C. Z((i, x))) = w(i)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							inJ := inner.Assume()
							inner.Do(Funext())
							x := inner.FixAs[C]("x")
							pair := inner.TermAs[Prod[A, C]]("(i, x)")
							inner.Show(
								"at a point of P(i) both are w(i, x), and off P(i) both are 0",
								BySets(
									inJ,
									onPairs.At(pair),
									offPairs.At(pair),
									zero.At(i, x),
									pairs.Fst.At(i, x),
									pairs.Snd.At(i, x)))
						}))
					isTuple := sub.Have(
						"and Y is the tuple of Z",
						"Y = «tuple»(Z)",
						Derive(func(inner *Argument) {
							inner.Do(Funext())
							i := inner.FixAs[A]("i")
							inner.Cases(inner.TermAs[Bool]("i ∈ J"))
							inner.When(
								"at an index of J",
								func(yes *Argument, inJ Fact) {
									yes.Show(
										"both are ξ(i, w(i)), the row of Z at i being w(i)",
										By(Normalized, inJ, rowsOfZ.At(i), choice.At(i)))
								})
							inner.Otherwise(
								"off J",
								func(no *Argument, notInJ Fact) {
									no.Show(
										"both are d(i)",
										By(notInJ, member, IndexedFunctionsInactive.At(J, d, F, i, Y)))
								})
						}))
					sub.Take(Z)
					sub.Show(
						"so Z is a joint choice with tuple Y",
						By(isJoint, isTuple))
				}))
			injective := arg.Have(
				"two joint choices with one tuple are equal",
				"injective_on(«joint», «tuple»)",
				Derive(func(sub *Argument) {
					sub.Do(Simp(Fwd(functions.InjectiveOnDef)))
					u := sub.FixAs[Fun[Prod[A, C], Nat]]("u")
					v := sub.FixAs[Fun[Prod[A, C], Nat]]("v")
					given := sub.Conjuncts(
						sub.Assume(),
						"u is a joint choice",
						"v is a joint choice",
						"u and v have one tuple")
					uJoint, vJoint, sameTuple := given[0], given[1], given[2]
					sameImages := sub.Have(
						"at an index of J the tuples are the images of the rows, which are therefore equal",
						"∀i:A. i ∈ J ⇒ ξ(i, λx:C. u((i, x))) = ξ(i, λx:C. v((i, x)))",
						By(Normalized, sameTuple))
					sameRows := sub.Have(
						"ξ(i) is one-to-one on the choices at i, so the rows of u and v are equal",
						"∀i:A. i ∈ J ⇒ (λx:C. u((i, x))) = (λx:C. v((i, x)))",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							inJ := inner.Assume()
							inner.Show(
								"both rows being choices at i",
								By(
									inJ,
									uJoint,
									vJoint,
									sameImages.At(i),
									rows.At(u, i),
									rows.At(v, i),
									images.At(i),
									functions.InjectiveOnDef.At(
										inner.TermAs[Set[Fun[C, Nat]]]("«choices»(i)"),
										inner.TermAs[Fun[Fun[C, Nat], B]]("ξ(i)"))))
						}))
					agree := sub.Have(
						"so u and v agree at every pair",
						"∀p:prod(A, C). p ∈ «pairs» ⇒ u(p) = v(p)",
						Derive(func(inner *Argument) {
							p := inner.FixAs[Prod[A, C]]("p")
							inPairs := inner.Assume()
							inner.Show(
								"a pair p being (fst(p), snd(p)), a point of the row at fst(p)",
								BySets(inPairs, sameRows.At(inner.TermAs[A]("fst(p)")), pairs.PairEta.At(p)))
						}))
					sub.Show(
						"and joint choices that agree at every pair are equal",
						By(uJoint, vJoint, agree, IndexedFunctionsExtensional.At(pairSet, zeroOff, belowR, u, v)))
				}))
			equal := arg.Have(
				"the tuples of members are exactly the tuples of the joint choices",
				"indexed_functions(J, d, F) = image(«tuple», «joint»)",
				Derive(func(sub *Argument) {
					sub.Do(Simp(Fwd(set_basic.Extension)))
					Y := sub.FixAs[Fun[A, B]]("Y")
					sub.Iff()
					sub.Forward(
						"a tuple of members is the tuple of a joint choice",
						func(fwd *Argument, member Fact) {
							fwd.Show(
								"hence in the image",
								By(member, onto.At(Y), set_basic.InImage.At(tuple, joint, Y)))
						})
					sub.Backward(
						"the tuple of a joint choice is a tuple of members",
						func(bwd *Argument, inImage Fact) {
							z, isTuple := bwd.ObtainAs[Fun[Prod[A, C], Nat]](
								"a member of the image is the tuple of a joint choice z",
								"∃z:(prod(A, C) → num). z ∈ «joint» ∧ Y = «tuple»(z)",
								By(inImage, set_basic.InImage.At(tuple, joint, Y)))
							bwd.Show(
								"which picks a member of F(i) at every index",
								By(isTuple, into.At(z)))
						})
				}))
			arg.Show(
				"the tuples of members are the one-to-one image of the joint choices, whose rows are choices",
				By(equal, injective, rows))
		}),
})}
