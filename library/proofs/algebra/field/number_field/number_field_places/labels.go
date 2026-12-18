package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_cardinality"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

var IntegralLabelCode = integralLabelCodeThm{family.Add(registry.ProofEntry{
	Name: "IntegralLabelCode",
	Key:  "prop_5cbbe72c9397d693",
	Reading: "A fixed integral basis gives an injection of 𝒪_K " +
		"into natural-number sequences preserving finite alphabet sizes.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "∃f:(complex → num → num). ∃e:(int → num). " +
			"    injective_on(𝕌, e) ∧ " +
			"    (∀x:complex. ∀i:num. " +
			"        x ∈ nf_integers(K).carrier ⇒ f(x, i) = e(nf_coordinates(K, b, x, i))) ∧ " +
			"    injective_on(nf_integers(K).carrier, f) ∧ " +
			"    (∀T:set(complex). finite(T) ∧ T ⊆ nf_integers(K).carrier ⇒ card(image(f, T)) = card(T))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			integerCode := ctx.Lemma("∃e:(int → num). injective_on(𝕌, e)", func(a *Argument) {
				countable := a.Unfolded(real_cardinality.CountableInteger, cardinal.CountableDef)
				_, realLabels := a.UnpackAs[Fun[Real, Nat]](a.Unfolded(countable, cardinal.CardLeDef), "q")
				realCode := a.Conjuncts(
					realLabels,
					"the integer points have natural labels",
					"distinct integer points have distinct labels")[1]
				a.Show(
					"label an integer by the label of its real image",
					Witness(a.TermAs[Fun[Int, Nat]]("λz:int. q(real_of_int(z))")),
					Derive(func(b *Argument) {
						b.Do(Unfold(functions.InjectiveOnDef))
						x := b.FixAs[Int]("x")
						y := b.FixAs[Int]("y")
						sameLabel := b.Assume()
						sameImage := b.Have(
							"the real integer labels are injective",
							"real_of_int(x) = real_of_int(y)",
							BySets(
								sameLabel,
								realCode,
								real_int.RepresentativeIsInteger.At(x),
								real_int.RepresentativeIsInteger.At(y)))
						b.Show(
							"the real embedding separates integers",
							By(sameImage, real_int.RepresentativeInjective.At(x, y)))
					}))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[Complex]],
				b *Arrow[Nat, Complex],
				host, basis Fact,
			) {
				e, code := a.ObtainAs[Fun[Int, Nat]](
					"choose an injective label for each integer",
					"∃e:(int → num). injective_on(𝕌, e)",
					By(integerCode))
				f, labels := a.LetAs[Fun2[Complex, Nat, Nat]]("f",
					"λx:complex. λi:num. e(nf_coordinates(K, b, x, i))")
				_, carrier := a.LetAs[Set[Complex]]("O", "nf_integers(K).carrier")
				coordinateInj := a.Have(
					"the basis coordinates separate algebraic integers",
					"injective_on(O, nf_coordinates(K, b))",
					By(Normalized, host, basis, carrier, CoordinateInjective.At(K, b)))
				labelledInj := a.Have(
					"equality of labels forces equality of every coordinate",
					"injective_on(O, f)",
					Derive(func(step *Argument) {
						step.Do(Unfold(functions.InjectiveOnDef))
						x := step.FixAs[Complex]("x")
						y := step.FixAs[Complex]("y")
						equalOnCarrier := step.Assume()
						points := step.Conjuncts(
							equalOnCarrier,
							"x is an algebraic integer",
							"y is an algebraic integer",
							"x and y have the same labels")
						equalCoordinates := step.Have(
							"decode the two coordinate sequences",
							"nf_coordinates(K, b, x) = nf_coordinates(K, b, y)",
							Derive(func(each *Argument) {
								each.Do(Funext())
								each.FixAs[Nat]("i")
								equalCodes := each.Have(
									"compare the labels at index i",
									"e(nf_coordinates(K, b, x, i)) = e(nf_coordinates(K, b, y, i))",
									By(Normalized, points[2], labels))
								each.Show(
									"read injectivity of the integer code",
									By(equalCodes, code, functions.InjectiveOnDef, set_basic.InUniv))
							}))
						step.Show(
							"the coordinate expansion recovers the field element",
							By(points[0], points[1], equalCoordinates, coordinateInj.At(x, y)))
					}))
				a.Show(
					"the coordinate labels preserve the size of finite subsets",
					Witness(f),
					Witness(e),
					By(code, labels, carrier, labelledInj, functions.InjectiveOnSubset, cardinality.CardImageInj))
			})
		}),
})}
