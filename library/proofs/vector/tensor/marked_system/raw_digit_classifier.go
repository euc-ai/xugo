package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// digitPrefixCodes numbers the initial words of D on S. Padding by zero
// makes the entire word depend only on its first L entries.
func digitPrefixCodes(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:set(num → complex). ∀D:((num → complex) → num → complex). ∀R:set(complex). ∀L:num.",
		Hypotheses: []string{
			"finite(R)",
			"∀v:(num → complex). v ∈ S ⇒ ∀j:num. j < L ⇒ D(v, j) ∈ R",
		},
		Conclusion: "∃f:((num → complex) → num). " +
			"    finite(image(f, S)) ∧ " +
			"    (∀v w:(num → complex). v ∈ S ∧ w ∈ S ⇒ (f(v) = f(w) ⇔ «agree»(D(v), D(w))))",
	},
		func(
			a *Argument,
			S *Expr[Set[Fun[Nat, Complex]]],
			D *Arrow2[Fun[Nat, Complex], Nat, Complex],
			R *Expr[Set[Complex]],
			L *Expr[Nat],
			finite, digits Fact,
		) {
			words := a.TermAs[Set[Fun[Nat, Complex]]]("«words»")
			finiteWords := a.Have(
				"Each of the finitely many positions has a finite alphabet",
				"finite(«words»)",
				By(finite, num_segment.FiniteBelowStrict, indexed_functions.IndexedFunctionsFinite))
			c, injective := a.ObtainAs[Fun[Fun[Nat, Complex], Nat]](
				"Number the padded words without repetitions",
				"∃c:((num → complex) → num). injective_on(«words», c)",
				By(finiteWords, num_segment.FiniteNumberingFrom.At(words, a.TermAs[Nat]("0"))))
			padded := a.Have(
				"Padding sends each sequence to the finite set of words",
				"∀v:(num → complex). v ∈ S ⇒ «pad»(v) ∈ «words»",
				BySets(digits, indexed_functions.OverrideIndexedFunctions))
			a.Take(a.TermAs[Fun[Fun[Nat, Complex], Nat]]("λv:(num → complex). c(«pad»(v))"))
			a.Show(
				"Classify sequences by the number of their padded word",
				SplitConj(
					Case(
						"The codes form a subset of the finite image of the numbering",
						BySets(
							finiteWords,
							padded,
							finite_set.FiniteImage.At(c, words),
							finite_set.FiniteSubset.At(
								a.TermAs[Set[Nat]]("image(λv:(num → complex). c(«pad»(v)), S)"),
								a.TermAs[Set[Nat]]("image(c, «words»)")))),
					Case(
						"Two codes agree exactly when the prefixes agree",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Complex]]("v")
							w := b.FixAs[Fun[Nat, Complex]]("w")
							pair := b.Assume()
							same := b.Have(
								"Off the initial segment both words vanish",
								"«pad»(v) = «pad»(w) ⇔ «agree»(D(v), D(w))",
								Funext(),
								Simp(Fwd(functions.OverrideOnDef)),
								BySets())
							b.Show(
								"The numbering distinguishes these words",
								By(pair, padded.At(v), padded.At(w), same, injective, functions.InjectiveOnAlt.At(words, c)))
						}))))
		})
}

// digitPrefixCriterion compares two expansions. Only the second one
// needs the uniqueness property.
func digitPrefixCriterion(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀R:set(complex). " +
			"∀L:num. " +
			"∀v w d e:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"«expands»(v, d)",
			"«unique»(w, e)",
		},
		Conclusion: "«agree»(d, e) ⇔ «diff»(v, w) ∈ «ideal»",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N *Expr[Nat],
			δ *Expr[Complex],
			R *Expr[Set[Complex]],
			L *Expr[Nat],
			v, w, d, e *Arrow[Nat, Complex],
			host, first, second Fact,
		) {
			left := a.Conjuncts(
				first,
				"The first prefix consists of representatives",
				"The first remainder lies in the ideal")
			right := a.Conjuncts(
				second,
				"The second prefix consists of representatives",
				"The second remainder lies in the ideal",
				"Any expansion of w has this prefix")
			remainder := a.TermAs[Fun[Nat, Complex]]("«rest»(v, d)")
			a.Iff()
			a.Forward(
				"Equal prefixes give congruent vectors",
				func(b *Argument, agree Fact) {
					sums := b.Have(
						"The two sums have identical terms at every active position",
						"∀i:num. «sum»(d, i) = «sum»(e, i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"Apply congruence to this coordinate",
								BySets(
									agree,
									finite_sum.ModuleSumCongruence.At(
										c.TermAs[Op[Complex]]("complex_add"),
										c.TermAs[Complex]("&0"),
										c.TermAs[Set[Nat]]("«range»"),
										c.TermAs[Fun[Nat, Complex]]("«terms»(d, i)"),
										c.TermAs[Fun[Nat, Complex]]("«terms»(e, i)"))))
						}))
					cancel := b.Have(
						"Subtracting the remainders cancels the common sum",
						"«diff»(v, w) = «diff»(«rest»(v, d), «rest»(w, e))",
						Funext(),
						StripQuant(),
						ByArith(sums))
					b.Show(
						"The ideal is closed under subtraction",
						cancel.Rw(),
						By(
							host,
							left[1],
							right[1],
							BatchDigitIdealAdditive.At(E, P, N, L, remainder, b.TermAs[Fun[Nat, Complex]]("«rest»(w, e)"))))
				})
			a.Backward(
				"The same digits also expand a congruent vector",
				func(b *Argument, congruent Fact) {
					change := b.Have(
						"Subtract the vector difference from the first remainder",
						"«rest»(w, d) = «diff»(«rest»(v, d), «diff»(v, w))",
						Funext(),
						StripQuant(),
						ByArith())
					valid := b.Have(
						"The new remainder stays in the ideal",
						"«rest»(w, d) ∈ «ideal»",
						change.Rw(),
						By(
							host,
							congruent,
							left[1],
							BatchDigitIdealAdditive.At(E, P, N, L, remainder, b.TermAs[Fun[Nat, Complex]]("«diff»(v, w)"))))
					b.Show(
						"Uniqueness for w identifies its prefix with d",
						By(left[0], valid, right[2].At(d)))
				})
		})
}

// BatchDigitClassifier assigns finitely many natural numbers to batch
// vectors. Two vectors receive the same number exactly when they are
// congruent modulo the level L ideal.
var BatchDigitClassifier = batchDigitClassifierThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitClassifier",
	Key:  "prop_3078c0875419c455",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N:num. ∀δ:complex. ∀R:set(complex). ∀L:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"∀c:complex. c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. «digit»(z) ∧ c - z ∈ P",
			"finite(R)",
		},
		Conclusion: "∃f:((num → complex) → num). " +
			"    finite(image(f, batch_vectors(E, N))) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
			"        (f(v) = f(w) ⇔ «diff»(v, w) ∈ «ideal»))",
		Abbrev: Abbrev{
			{Name: "range", Text: "{j:num | j < L}"},
			{Name: "words", Text: "indexed_functions(«range», λj:num. complex_of_real(&0), λj:num. R)"},
			{Name: "pad", Text: "λv:(num → complex). override_on(«range», D(v), λj:num. complex_of_real(&0))"},
			{Name: "lift", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "terms", Text: "λd:(num → complex). λi j:num. «lift»(j, d(j), i)"},
			{Name: "sum", Text: "λd:(num → complex). λi:num. " +
				"    module_sum(complex_add, &0, «range», «terms»(d, i))"},
			{Name: "diff", Text: "λv w:(num → complex). λi:num. v(i) - w(i)"},
			{Name: "rest", Text: "λv d:(num → complex). «diff»(v, «sum»(d))"},
			{Name: "ideal", Text: "batch_digit_ideal(E, P, N, L)"},
			{Name: "digit", Text: "λz:complex. z ∈ R ∧ z ∈ nf_integers(E).carrier"},
			{Name: "prefix", Text: "λd:(num → complex). ∀j:num. j < L ⇒ «digit»(d(j))"},
			{Name: "expands", Text: "λv d:(num → complex). «prefix»(d) ∧ «rest»(v, d) ∈ «ideal»"},
			{Name: "agree", Text: "λd e:(num → complex). ∀j:num. j < L ⇒ d(j) = e(j)"},
			{Name: "unique", Text: "λv d:(num → complex). " +
				"    «expands»(v, d) ∧ (∀e:(num → complex). «expands»(v, e) ⇒ «agree»(e, d))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			codes := digitPrefixCodes(ctx)
			criterion := digitPrefixCriterion(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					N *Expr[Nat],
					δ *Expr[Complex],
					R *Expr[Set[Complex]],
					L *Expr[Nat],
					host, prime, width, integral, nonzero, order, residues, finite Fact,
				) {
					vectors := a.TermAs[Set[Fun[Nat, Complex]]]("batch_vectors(E, N)")
					existence := a.Have(
						"Each batch vector has a unique prefix of length L",
						"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ ∃d:(num → complex). «unique»(v, d)",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Complex]]("v")
							vector := b.Assume()
							b.Show(
								"Expand the vector in the given representatives",
								By(
									host,
									prime,
									width,
									integral,
									nonzero,
									order,
									residues,
									vector,
									BatchDigitExpansion.At(E, P, N, δ, R, v, L)))
						}))
					D, expansion := a.UnpackAs[Fun2[Fun[Nat, Complex], Nat, Complex]](
						GroupPremises(
							existence,
							functions.ChooseOn.At(
								a.TermAs[Fun2[Fun[Nat, Complex], Fun[Nat, Complex], Bool]]("«unique»"), vectors)),
						"D")
					digits := a.Have(
						"The chosen prefixes use the finite alphabet R",
						"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ ∀j:num. j < L ⇒ D(v, j) ∈ R",
						By(expansion))
					f, coding := a.UnpackAs[Fun[Fun[Nat, Complex], Nat]](
						GroupPremises(finite, digits, At(codes, vectors, D, R, L)), "f")
					properties := a.Conjuncts(
						coding,
						"Only finitely many codes occur",
						"Equality of codes is agreement of the chosen prefixes")
					a.Take(f)
					a.Show(
						"Use the code of the chosen prefix",
						SplitConj(
							Case(
								"The range is finite",
								By(properties[0])),
							Case(
								"The codes distinguish exactly the cosets",
								Derive(func(b *Argument) {
									v := b.FixAs[Fun[Nat, Complex]]("v")
									w := b.FixAs[Fun[Nat, Complex]]("w")
									pair := b.Assume()
									both := b.Have(
										"Read the expansions and retain uniqueness for w",
										"«expands»(v, D(v)) ∧ «unique»(w, D(w))",
										By(pair, expansion.At(v), expansion.At(w)))
									congruence := b.Have(
										"The chosen prefixes agree exactly for congruent vectors",
										"«agree»(D(v), D(w)) ⇔ «diff»(v, w) ∈ «ideal»",
										By(
											host,
											both,
											At(
												criterion,
												E,
												P,
												N,
												δ,
												R,
												L,
												v,
												w,
												b.TermAs[Fun[Nat, Complex]]("D(v)"),
												b.TermAs[Fun[Nat, Complex]]("D(w)"))))
									b.Show(
										"Read agreement through the code",
										By(pair, properties[1].At(v, w), congruence))
								}))))
				})
		}),
})}
