package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

type vectorCodingLaws struct {
	group, values, onto, unique, addition Fact
}

func readVectorCoding(a *Argument, coding Fact) vectorCodingLaws {
	laws := a.Conjuncts(
		a.Unfolded(coding, VectorCodingDef),
		"The code group is abelian",
		"Each letter represents a vector with zero tail",
		"Every padded vector has a code",
		"The vector determines its code",
		"The group law adds the coordinates")
	return vectorCodingLaws{laws[0], laws[1], laws[2], laws[3], laws[4]}
}

// VectorConvolutionGate realizes convolution on letters. Choose the code
// of each product vector and use uniqueness of codes to transfer the
// two distributive laws from coefficients to letters.
var VectorConvolutionGate = vectorConvolutionGateThm{family.Add(registry.ProofEntry{
	Name: "VectorConvolutionGate",
	Key:  "prop_3b49f25d6a935062",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(num). ∀N:num. ∀X Y Z:group_ops(num). ∀χ ψ υ:(num → num → num).",
		Hypotheses: []string{
			"vector_coding(F, N, X, χ)",
			"vector_coding(F, N, Y, ψ)",
			"vector_coding(F, 2 * N, Z, υ)",
		},
		Conclusion: "∃β:(num → num → num). " +
			"    gate_biadditive(X, Y, Z, β) ∧ " +
			"    (∀a b:num. " +
			"        a ∈ X.carrier ∧ b ∈ Y.carrier ⇒ " +
			"        β(a, b) ∈ Z.carrier ∧ υ(β(a, b)) = field_convolution(F, N, χ(a), ψ(b)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {

			finitePairs := ctx.Lemma("∀N m:num. finite({i:num | i < N ∧ i ≤ m ∧ m - i < N})",
				func(a *Argument, N, m *Expr[Nat]) {
					a.Show(
						"Each pair is determined by its first index below N",
						BySets(
							num_segment.FiniteBelowStrict.At(N),
							finite_set.FiniteSubset.At(
								a.TermAs[Set[Nat]]("{i:num | i < N ∧ i ≤ m ∧ m - i < N}"), a.TermAs[Set[Nat]]("{i:num | i < N}"))))
				})
			padded := ctx.Lemma(Statement{
				Binders: "∀F:field_on(num). ∀N:num. ∀v w:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < N ⇒ v(i) ∈ F.carrier",
					"∀i:num. i < N ⇒ w(i) ∈ F.carrier",
				},
				Conclusion: "(∀m:num. m < 2 * N ⇒ field_convolution(F, N, v, w, m) ∈ F.carrier) ∧ " +
					"(∀m:num. 2 * N ≤ m ⇒ field_convolution(F, N, v, w, m) = F.zero)",
			}, func(a *Argument, F field.FieldFact[on.F], N *Expr[Nat], v, w *Arrow[Nat, Nat], vIn, wIn Fact) {
				ring := field.RingOn.Read(F)
				a.Show(
					"The product is a padded vector of length twice N",
					SplitConj(
						Case(
							"Each coefficient is a finite sum of products in the field",
							Derive(func(b *Argument) {
								m := b.FixAs[Nat]()
								b.Assume()
								b.Show(
									"Both indices in each pair lie below N",
									Unfold(FieldConvolutionDef),
									ByModuleSum(
										comm_ring.AddMonoidOn.Read(ring),
										At(finitePairs, N, m),
										vIn,
										wIn,
										comm_ring.MulIn.Read(ring)))
							})),
						Case(
							"Beyond the output range there are no pairs",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("m")
								outside := b.Assume()
								gap := b.Have(
									"A first index below N forces the other index to be at least N",
									"∀i:num. i < N ⇒ N ≤ m - i",
									ByArith(outside))
								empty := b.Have(
									"No term can contribute to this coefficient",
									"{i:num | i < N ∧ i ≤ m ∧ m - i < N} = ∅",
									BySets(gap, nat_order.NotLessThan))
								b.Show(
									"The empty sum is zero",
									Simp(Fwd(FieldConvolutionDef)),
									empty.Rw(),
									ByModuleSum())
							}))))
			})
			distribute := ctx.Lemma(Statement{
				Binders: "∀F:field_on(num). ∀N:num. ∀v w z:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < N ⇒ v(i) ∈ F.carrier",
					"∀i:num. i < N ⇒ w(i) ∈ F.carrier",
					"∀i:num. i < N ⇒ z(i) ∈ F.carrier",
				},
				Conclusion: "field_convolution(F, N, λi:num. F.add(v(i), w(i)), z) = " +
					"(λm:num. F.add(field_convolution(F, N, v, z, m), field_convolution(F, N, w, z, m))) ∧ " +
					"field_convolution(F, N, v, λi:num. F.add(w(i), z(i))) = " +
					"λm:num. F.add(field_convolution(F, N, v, w, m), field_convolution(F, N, v, z, m))",
			}, func(
				a *Argument,
				F field.FieldFact[on.F],
				N *Expr[Nat],
				v, w, z *Arrow[Nat, Nat],
				vIn, wIn, zIn Fact,
			) {
				ring := field.RingOn.Read(F)
				addition := comm_ring.AddMonoidOn.Read(ring)
				products := comm_ring.MulIn.Read(ring)
				a.Show(
					"Convolution distributes over coordinatewise addition",
					SplitConj(
						Case(
							"Hold the second vector fixed",
							Derive(func(b *Argument) {
								b.Do(Funext())
								m := b.FixAs[Nat]()
								b.Show(
									"Distribute each product over the sum of the first factors",
									Unfold(FieldConvolutionDef),
									ByModuleSum(
										addition,
										At(finitePairs, N, m),
										vIn,
										wIn,
										zIn,
										products,
										comm_ring.RightDistribOn.Read(ring)))
							})),
						Case(
							"Hold the first vector fixed",
							Derive(func(b *Argument) {
								b.Do(Funext())
								m := b.FixAs[Nat]()
								b.Show(
									"Distribute each product over the sum of the second factors",
									Unfold(FieldConvolutionDef),
									ByModuleSum(
										addition,
										At(finitePairs, N, m),
										vIn,
										wIn,
										zIn,
										products,
										comm_ring.LeftDistribOn.Read(ring)))
							}))))
			})
			reflectSum := ctx.Lemma(Statement{
				Binders:    "∀F:field_ops(num). ∀N:num. ∀Z:group_ops(num). ∀υ:(num → num → num).",
				Hypotheses: []string{"vector_coding(F, N, Z, υ)"},
				Conclusion: "∀x y z:num. " +
					"    x ∈ Z.carrier ∧ y ∈ Z.carrier ∧ z ∈ Z.carrier ∧ υ(z) = (λm:num. F.add(υ(x, m), υ(y, m))) ⇒ " +
					"    z = Z.mul(x, y)",
			}, func(
				a *Argument,
				F *Expr[FieldOps[Nat]],
				N *Expr[Nat],
				Z *Expr[GroupOps[Nat]],
				υ *Arrow2[Nat, Nat, Nat],
				coding Fact,
				x, y, z *Expr[Nat],
				sum Fact,
			) {
				code := readVectorCoding(a, coding)
				a.Show(
					"The group product encodes the same sum as z, so the two letters agree",
					By(
						sum,
						code.addition.At(x, y),
						code.unique.At(z, a.TermAs[Nat]("Z.mul(x, y)")),
						group.MulIn.Read(abelian_group.GroupOn.Read(code.group)).AsFact().At(x, y)))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				F field.FieldFact[on.F],
				N *Expr[Nat],
				X, Y, Z *Expr[GroupOps[Nat]],
				χ, ψ, υ *Arrow2[Nat, Nat, Nat],
				first, second, output Fact,
			) {
				left := readVectorCoding(a, first)
				right := readVectorCoding(a, second)
				target := readVectorCoding(a, output)
				fieldOps := a.TermAs[FieldOps[Nat]]("F")
				length := a.TermAs[Nat]("2 * N")
				pointwise := a.Have(
					"Each pair of letters has a product code",
					Statement{
						Binders:    "∀a b:num.",
						Hypotheses: []string{"a ∈ X.carrier", "b ∈ Y.carrier"},
						Conclusion: "∃t:num. t ∈ Z.carrier ∧ υ(t) = field_convolution(F, N, χ(a), ψ(b))",
					},
					Derive(func(b *Argument) {
						x, y := b.FixAs[Nat]("a"), b.FixAs[Nat]("b")
						inputs := b.Assume()
						b.Show(
							"The convolution has the required padding for surjectivity of the output coding",
							By(
								F,
								inputs,
								left.values.At(x),
								right.values.At(y),
								At(padded, fieldOps, N, b.TermAs[Fun[Nat, Nat]]("χ(a)"), b.TermAs[Fun[Nat, Nat]]("ψ(b)")),
								target.onto.At(b.TermAs[Fun[Nat, Nat]]("field_convolution(F, N, χ(a), ψ(b))"))))
					}))
				β, product := a.ObtainAs[Fun2[Nat, Nat, Nat]](
					"Choose these codes simultaneously",
					"∃β:(num → num → num). ∀a b:num. "+
						"    a ∈ X.carrier ∧ b ∈ Y.carrier ⇒ "+
						"    β(a, b) ∈ Z.carrier ∧ υ(β(a, b)) = field_convolution(F, N, χ(a), ψ(b))",
					By(pointwise))
				a.Take(β)
				a.Show(
					"This choice computes convolution and preserves both group laws",
					Simp(Fwd(term_circuit.GateBiadditiveDef)),
					SplitConjAll(
						Case(
							"Every value at a pair of letters is an output letter",
							By(product)),
						Case(
							"Addition in the first group passes through the gate",
							Derive(func(b *Argument) {
								x, z, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("z"), b.FixAs[Nat]("y")
								inputs := b.Assume()
								split := b.Have(
									"Decode the sum in the first input and distribute convolution",
									"field_convolution(F, N, χ(X.mul(x, z)), ψ(y)) = "+
										"λm:num. F.add(field_convolution(F, N, χ(x), ψ(y), m), field_convolution(F, N, χ(z), ψ(y), m))",
									By(
										F,
										inputs,
										left.values.At(x),
										left.values.At(z),
										right.values.At(y),
										left.addition.At(x, z),
										At(
											distribute,
											fieldOps,
											N,
											b.TermAs[Fun[Nat, Nat]]("χ(x)"),
											b.TermAs[Fun[Nat, Nat]]("χ(z)"),
											b.TermAs[Fun[Nat, Nat]]("ψ(y)"))))
								b.Show(
									"The three output vectors identify their codes as a sum",
									By(
										split,
										inputs,
										output,
										product.At(x, y),
										product.At(z, y),
										product.At(b.TermAs[Nat]("X.mul(x, z)"), y),
										group.MulIn.Read(abelian_group.GroupOn.Read(left.group)).AsFact().At(x, z),
										At(
											reflectSum,
											fieldOps,
											length,
											Z,
											υ,
											b.TermAs[Nat]("β(x, y)"),
											b.TermAs[Nat]("β(z, y)"),
											b.TermAs[Nat]("β(X.mul(x, z), y)"))))
							})),
						Case(
							"Addition in the second group passes through the gate",
							Derive(func(b *Argument) {
								x, y, z := b.FixAs[Nat]("x"), b.FixAs[Nat]("y"), b.FixAs[Nat]("z")
								inputs := b.Assume()
								split := b.Have(
									"Decode the sum in the second input and distribute convolution",
									"field_convolution(F, N, χ(x), ψ(Y.mul(y, z))) = "+
										"λm:num. F.add(field_convolution(F, N, χ(x), ψ(y), m), field_convolution(F, N, χ(x), ψ(z), m))",
									By(
										F,
										inputs,
										left.values.At(x),
										right.values.At(y),
										right.values.At(z),
										right.addition.At(y, z),
										At(
											distribute,
											fieldOps,
											N,
											b.TermAs[Fun[Nat, Nat]]("χ(x)"),
											b.TermAs[Fun[Nat, Nat]]("ψ(y)"),
											b.TermAs[Fun[Nat, Nat]]("ψ(z)"))))
								b.Show(
									"The three output vectors identify their codes as a sum",
									By(
										split,
										inputs,
										output,
										product.At(x, y),
										product.At(x, z),
										product.At(x, b.TermAs[Nat]("Y.mul(y, z)")),
										group.MulIn.Read(abelian_group.GroupOn.Read(right.group)).AsFact().At(y, z),
										At(
											reflectSum,
											fieldOps,
											length,
											Z,
											υ,
											b.TermAs[Nat]("β(x, y)"),
											b.TermAs[Nat]("β(x, z)"),
											b.TermAs[Nat]("β(x, Y.mul(y, z))"))))
							})),
						Case(
							"The selected code decodes to convolution",
							By(product))))
			})
		}),
})}
