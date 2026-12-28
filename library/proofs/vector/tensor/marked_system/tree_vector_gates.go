package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeVectorGates supplies the finite abelian groups and biadditive gates
// of a coded convolution tree. Uniqueness of codes transfers additivity,
// and divisibility by the deepest power of two makes every split exact.
var TreeVectorGates = treeVectorGatesThm{family.Add(registry.ProofEntry{
	Name: "TreeVectorGates",
	Key:  "prop_cd6b655c3b30bd36",
	Build: family.Sections(Statement{
		Binders: "∀n:num. " +
			"∀F:field_ops(num). " +
			"∀k:num. " +
			"∀Y B:group_ops(num). " +
			"∀υ χ:(num → num → num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀ψ:(num → num → num → num → num). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num).",
		Hypotheses: []string{
			"field_on(F)",
			"finite(F.carrier)",
			"0 < k",
			"2 ^ (n + 1) ∣ k",
			"vector_coding(F, k, Y, υ)",
			"vector_coding(F, div(k, 2), B, χ)",
			"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ vector_coding(F, div(k, 2 ^ (a + 1)), X(a, i), ψ(a, i))",
			"∀a b:num. " +
				"    a ∈ B.carrier ∧ b ∈ X(0, 0).carrier ⇒ " +
				"    γ(a, b) ∈ Y.carrier ∧ υ(γ(a, b)) = field_convolution(F, div(k, 2), χ(a), ψ(0, 0, b))",
			"∀a i q r:num. " +
				"    a < n ∧ i < 2 ^ a ∧ q ∈ X(suc(a), 2 * i).carrier ∧ r ∈ X(suc(a), 2 * i + 1).carrier ⇒ " +
				"    β(a, i, q, r) ∈ X(a, i).carrier ∧ " +
				"    ψ(a, i, β(a, i, q, r)) = " +
				"    field_convolution(F, div(k, 2 ^ (a + 2)), ψ(suc(a), 2 * i, q), ψ(suc(a), 2 * i + 1, r))",
		},
		Conclusion: "(abelian_group_on(Y) ∧ finite(Y.carrier)) ∧ " +
			"(abelian_group_on(B) ∧ finite(B.carrier)) ∧ " +
			"(∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)) ∧ " +
			"gate_biadditive(B, X(0, 0), Y, γ) ∧ " +
			"(∀a i:num. " +
			"    a < n ∧ i < 2 ^ a ⇒ " +
			"    gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))) ∧ " +
			"0 < div(k, 2) ∧ " +
			"2 * div(k, 2) = k ∧ " +
			"(∀a:num. " +
			"    a < n ⇒ " +
			"    0 < div(k, 2 ^ (a + 2)) ∧ " +
			"    2 * div(k, 2 ^ (a + 2)) = div(k, 2 ^ (a + 1)) ∧ " +
			"    2 * div(k, 2 ^ (a + 2)) ≤ k)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			codedGate := ctx.Lemma(Statement{
				Binders: "∀F:field_on(num). ∀N:num. ∀X Y Z:group_ops(num). ∀χ ψ υ β:(num → num → num).",
				Hypotheses: []string{
					"vector_coding(F, N, X, χ)",
					"vector_coding(F, N, Y, ψ)",
					"vector_coding(F, 2 * N, Z, υ)",
					"∀a b:num. " +
						"    a ∈ X.carrier ∧ b ∈ Y.carrier ⇒ " +
						"    β(a, b) ∈ Z.carrier ∧ υ(β(a, b)) = field_convolution(F, N, χ(a), ψ(b))",
				},
				Conclusion: "gate_biadditive(X, Y, Z, β)",
			},
				func(
					a *Argument,
					F field.FieldFact[on.F],
					N *Expr[Nat],
					X, Y, Z *Expr[GroupOps[Nat]],
					χ, ψ, υ, β *Arrow2[Nat, Nat, Nat],
					left, right, output, convolution Fact,
				) {
					_, model := a.UnpackAs[Op[Nat]](
						GroupPremises(left, right, output, VectorConvolutionGate.Read(F).At(N, X, Y, Z, χ, ψ, υ)), "δ")
					gate := a.Conjuncts(
						model,
						"The chosen gate is biadditive",
						"It realizes the same convolution")
					unique := readVectorCoding(a, output).unique
					agree := a.Have(
						"The output vector determines the gate on all input pairs",
						"∀x y:num. x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ β(x, y) = δ(x, y)",
						Derive(func(b *Argument) {
							x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
							inputs := b.Assume()
							b.Show(
								"Both output codes represent the same vector",
								By(
									inputs,
									convolution.At(x, y),
									gate[1].At(x, y),
									unique.At(b.TermAs[Nat]("β(x, y)"), b.TermAs[Nat]("δ(x, y)"))))
						}))
					laws := a.Conjuncts(
						a.Unfolded(gate[0], term_circuit.GateBiadditiveDef),
						"The output lies in the target",
						"The first input is additive",
						"The second input is additive")
					first := abelian_group.GroupOn.Read(readVectorCoding(a, left).group)
					second := abelian_group.GroupOn.Read(readVectorCoding(a, right).group)
					a.Show(
						"Agreement on the carriers transfers both addition laws",
						Unfold(term_circuit.GateBiadditiveDef),
						SplitConjAll(
							Case(
								"The convolution hypothesis includes membership",
								By(convolution)),
							Case(
								"The sum of the first inputs stays in the first group",
								Derive(func(b *Argument) {
									x, z, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("z"), b.FixAs[Nat]("y")
									inputs := b.Assume()
									b.Show(
										"Compare the two summands and their sum in the first input",
										By(
											inputs,
											laws[1].At(x, z, y),
											agree.At(x, y),
											agree.At(z, y),
											agree.At(b.TermAs[Nat]("X.mul(x, z)"), y),
											group.MulIn.Read(first).AsFact().At(x, z)))
								})),
							Case(
								"The sum of the second inputs stays in the second group",
								Derive(func(b *Argument) {
									x, y, z := b.FixAs[Nat]("x"), b.FixAs[Nat]("y"), b.FixAs[Nat]("z")
									inputs := b.Assume()
									b.Show(
										"Compare the two summands and their sum in the second input",
										By(
											inputs,
											laws[2].At(x, y, z),
											agree.At(x, y),
											agree.At(x, z),
											agree.At(x, b.TermAs[Nat]("Y.mul(y, z)")),
											group.MulIn.Read(second).AsFact().At(y, z)))
								}))))
				})
			splitLength := ctx.Lemma(Statement{
				Abbrev:  Abbrev{{Name: "child", Text: "div(k, 2 ^ (a + 2))"}},
				Binders: "∀n k a:num.",
				Hypotheses: []string{
					"0 < k",
					"2 ^ (n + 1) ∣ k",
					"a < n",
				},
				Conclusion: "0 < «child» ∧ 2 * «child» = div(k, 2 ^ (a + 1)) ∧ 2 * «child» ≤ k",
			},
				func(arg *Argument, n, k, a *Expr[Nat], positive, divisible, internal Fact) {
					depth := arg.Have(
						"The child divisor has exponent at most n + 1",
						"a + 2 ≤ n + 1",
						ByArith(internal))
					divisor := arg.TermAs[Nat]("2 ^ (a + 2)")
					divides := arg.Have(
						"The number of child blocks divides the full length",
						"2 ^ (a + 2) ∣ k",
						By(
							depth,
							divisible,
							nat_divides.PowDividesPow.At(
								arg.TermAs[Nat]("2"), arg.TermAs[Nat]("a + 2"), arg.TermAs[Nat]("n + 1")),
							nat_divides.DividesTrans.At(divisor, arg.TermAs[Nat]("2 ^ (n + 1)"), k)))
					exact := arg.Have(
						"The child blocks have positive length and fill the vector",
						"0 < «child» ∧ 2 ^ (a + 2) * «child» = k",
						By(positive, divides, nat_divides.DivisorQuotient.At(divisor, k)))
					paired := arg.Have(
						"Pair consecutive children into parent blocks",
						"k = 2 ^ (a + 1) * (2 * «child»)",
						ByArith(exact))
					nonzero := arg.Have(
						"There is at least one parent block",
						"2 ^ (a + 1) ≠ 0",
						ByArith())
					parents := arg.TermAs[Nat]("2 ^ (a + 1)")
					double := arg.Have(
						"The parent quotient is twice the child length",
						"2 * «child» = div(k, 2 ^ (a + 1))",
						By(nonzero, paired, nat_div_mod.DivMult.At(parents, arg.TermAs[Nat]("2 * «child»"))))
					arg.Show(
						"A parent block fits in the full length",
						By(double, exact, nat_div_mod.DivLessEq.At(k, parents)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					n *Expr[Nat],
					F *Expr[FieldOps[Nat]],
					k *Expr[Nat],
					Y, B *Expr[GroupOps[Nat]],
					υ, χ *Arrow2[Nat, Nat, Nat],
					X *Arrow2[Nat, Nat, GroupOps[Nat]],
					ψ Term,
					γ *Arrow2[Nat, Nat, Nat],
					β Term,
					isField, finite, positive, divisible, output, base, codes, root, nodes Fact,
				) {
					two := a.TermAs[Nat]("2")
					even := a.Have(
						"The first split is exact",
						"2 ∣ k",
						Derive(func(b *Argument) {
							depth := b.Have(
								"The first split is within the depth bound",
								"1 ≤ n + 1",
								ByArith())
							first := b.Have(
								"One split gives two blocks",
								"2 ^ 1 = 2",
								ByArith())
							b.Show(
								"The first power of two divides the deepest one",
								By(
									first,
									depth,
									divisible,
									nat_divides.PowDividesPow.At(two, b.TermAs[Nat]("1"), b.TermAs[Nat]("n + 1")),
									nat_divides.DividesTrans.At(two, b.TermAs[Nat]("2 ^ (n + 1)"), k)))
						}))
					halves := a.Have(
						"Both root inputs have half the positive output length",
						"0 < div(k, 2) ∧ 2 * div(k, 2) = k",
						By(positive, even, nat_divides.DivisorQuotient.At(two, k)))
					lengths := a.Have(
						"Each internal split halves the current length",
						Statement{
							Binders:    "∀a:num.",
							Hypotheses: []string{"a < n"},
							Conclusion: "0 < div(k, 2 ^ (a + 2)) ∧ " +
								"2 * div(k, 2 ^ (a + 2)) = div(k, 2 ^ (a + 1)) ∧ " +
								"2 * div(k, 2 ^ (a + 2)) ≤ k",
						},
						By(positive, divisible, At(splitLength, n, k)))
					projections := VectorCodingProjections.Read(isField)
					half := a.TermAs[Nat]("div(k, 2)")
					target := a.Have(
						"The output code gives a finite abelian group",
						"abelian_group_on(Y) ∧ finite(Y.carrier)",
						By(finite, output, projections.At(k, Y, υ)))
					input := a.Have(
						"The fixed input code gives a finite abelian group",
						"abelian_group_on(B) ∧ finite(B.carrier)",
						By(finite, base, projections.At(half, B, χ)))
					groups := a.Have(
						"Every node carries a finite abelian group",
						"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)",
						Derive(func(b *Argument) {
							level, i := b.FixAs[Nat]("a"), b.FixAs[Nat]("i")
							node := b.Assume()
							b.Show(
								"Apply the coding projections at this node",
								By(
									finite,
									node,
									codes.At(level, i),
									projections.At(
										b.TermAs[Nat]("div(k, 2 ^ (a + 1))"),
										b.TermAs[GroupOps[Nat]]("X(a, i)"),
										b.TermAs[Op[Nat]]("ψ(a, i)"))))
						}))
					rootGate := a.Have(
						"The final convolution is biadditive",
						"gate_biadditive(B, X(0, 0), Y, γ)",
						Derive(func(b *Argument) {
							top := b.Have(
								"The root index is valid and its length divisor is two",
								"0 ≤ n ∧ 0 < 2 ^ 0 ∧ 2 ^ (0 + 1) = 2",
								ByArith())
							zero := b.TermAs[Nat]("0")
							b.Show(
								"Use the level zero code together with the fixed input",
								By(
									isField,
									top,
									codes.At(zero, zero),
									halves,
									output,
									base,
									root,
									At(
										codedGate,
										F,
										half,
										B,
										b.TermAs[GroupOps[Nat]]("X(0, 0)"),
										Y,
										χ,
										b.TermAs[Op[Nat]]("ψ(0, 0)"),
										υ,
										γ)))
						}))
					internal := a.Have(
						"Each internal convolution is biadditive",
						Statement{
							Binders:    "∀a i:num.",
							Hypotheses: []string{"a < n", "i < 2 ^ a"},
							Conclusion: "gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))",
						},
						Derive(func(b *Argument) {
							level, i := b.FixAs[Nat]("a"), b.FixAs[Nat]("i")
							node := b.Assume()
							bounds := b.Have(
								"Both children lie in the next level",
								"a ≤ n ∧ suc(a) ≤ n ∧ 2 * i < 2 ^ suc(a) ∧ 2 * i + 1 < 2 ^ suc(a) ∧ suc(a) + 1 = a + 2",
								ByArith(node))
							next := b.TermAs[Nat]("suc(a)")
							b.Show(
								"The two child codes convolve into the parent code",
								By(
									isField,
									node,
									bounds,
									lengths.At(level),
									codes.At(level, i),
									codes.At(next, b.TermAs[Nat]("2 * i")),
									codes.At(next, b.TermAs[Nat]("2 * i + 1")),
									nodes.At(level, i),
									At(
										codedGate,
										F,
										b.TermAs[Nat]("div(k, 2 ^ (a + 2))"),
										b.TermAs[GroupOps[Nat]]("X(suc(a), 2 * i)"),
										b.TermAs[GroupOps[Nat]]("X(suc(a), 2 * i + 1)"),
										b.TermAs[GroupOps[Nat]]("X(a, i)"),
										b.TermAs[Op[Nat]]("ψ(suc(a), 2 * i)"),
										b.TermAs[Op[Nat]]("ψ(suc(a), 2 * i + 1)"),
										b.TermAs[Op[Nat]]("ψ(a, i)"),
										b.TermAs[Op[Nat]]("β(a, i)"))))
						}))
					a.Show(
						"The groups, gates and lengths satisfy the tree conditions",
						By(target, input, groups, rootGate, internal, halves, lengths))
				})
		}),
})}
