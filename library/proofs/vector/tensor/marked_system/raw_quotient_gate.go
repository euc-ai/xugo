package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchQuotientProductGate gives multiplication on an additive quotient.
// Multiply chosen representatives and take their class. Congruence makes
// the choice immaterial, so both distributive laws pass to the quotient.
var BatchQuotientProductGate = batchQuotientProductGateThm{family.Add(registry.ProofEntry{
	Name: "BatchQuotientProductGate",
	Key:  "prop_bf7f47381d8c92c2",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀J:set(num → complex). " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀X:group_ops(num).",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ nf_integers(E).carrier",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			"X.carrier = image(f, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ (f(v) = f(w) ⇔ «diff»(v, w) ∈ J)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«sum»(v, w)) = X.mul(f(v), f(w))",
			"∀v v' w w':(num → complex). " +
				"    v' ∈ batch_vectors(E, N) ∧ " +
				"    w ∈ batch_vectors(E, N) ∧ " +
				"    «diff»(v, v') ∈ J ∧ " +
				"    «diff»(w, w') ∈ J ⇒ " +
				"    «diff»(«mul»(v, w), «mul»(v', w')) ∈ J",
		},
		Conclusion: "∃β:(num → num → num). " +
			"    gate_biadditive(X, X, X, β) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«mul»(v, w)) = β(f(v), f(w)))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λu z:(num → complex). λi:num. u(i) + z(i)"},
			{Name: "mul", Text: "λu z:(num → complex). batch_product(N, δ, u, z)"},
			{Name: "diff", Text: "λu z:(num → complex). λi:num. u(i) - z(i)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			distributivity := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). " +
					"∀N:num. " +
					"∀δ:complex. " +
					"∀f:((num → complex) → num). " +
					"∀X:group_ops(num). " +
					"∀r:(num → num → complex). " +
					"∀β:(num → num → num).",
				Hypotheses: []string{
					"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ f(v) ∈ X.carrier",
					"∀x:num. x ∈ X.carrier ⇒ r(x) ∈ batch_vectors(E, N) ∧ f(r(x)) = x",
					"∀v w:(num → complex). " +
						"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ «sum»(v, w) ∈ batch_vectors(E, N)",
					"∀v w:(num → complex). " +
						"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ «mul»(v, w) ∈ batch_vectors(E, N)",
					"∀v w:(num → complex). " +
						"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«sum»(v, w)) = X.mul(f(v), f(w))",
					"∀v w:(num → complex). " +
						"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«mul»(v, w)) = β(f(v), f(w))",
				},
				Conclusion: "gate_biadditive(X, X, X, β)",
			}, func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				N *Expr[Nat],
				δ *Expr[Complex],
				f *Arrow[Fun[Nat, Complex], Nat],
				X *Expr[GroupOps[Nat]],
				r *Arrow[Nat, Fun[Nat, Complex]],
				β *Arrow2[Nat, Nat, Nat],
				into, lift, sumIn, productIn, add, multiply Fact,
			) {
				laws := a.Have(
					"Both distributive laws hold on classes of integral batches",
					Statement{
						Binders: "∀v w z:(num → complex).",
						Hypotheses: []string{
							"v ∈ batch_vectors(E, N)",
							"w ∈ batch_vectors(E, N)",
							"z ∈ batch_vectors(E, N)",
						},
						Conclusion: "β(X.mul(f(v), f(w)), f(z)) = X.mul(β(f(v), f(z)), β(f(w), f(z))) ∧ " +
							"β(f(v), X.mul(f(w), f(z))) = X.mul(β(f(v), f(w)), β(f(v), f(z)))",
					},
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Nat, Complex]]("v")
						w := b.FixAs[Fun[Nat, Complex]]("w")
						z := b.FixAs[Fun[Nat, Complex]]("z")
						batches := b.Assume()
						vw := b.TermAs[Fun[Nat, Complex]]("«mul»(v, w)")
						vz := b.TermAs[Fun[Nat, Complex]]("«mul»(v, z)")
						wz := b.TermAs[Fun[Nat, Complex]]("«mul»(w, z)")
						expand := BatchProductAdditive.At(N, δ, v, w, z)
						b.Show(
							"Expand each product before passing to classes",
							SplitConj(
								Case(
									"The first sum contributes vz and wz",
									By(
										batches,
										sumIn.At(v, w),
										add.At(v, w),
										multiply.At(b.TermAs[Fun[Nat, Complex]]("«sum»(v, w)"), z),
										productIn.At(v, z),
										productIn.At(w, z),
										multiply.At(v, z),
										multiply.At(w, z),
										add.At(vz, wz),
										expand)),
								Case(
									"The second sum contributes vw and vz",
									By(
										batches,
										sumIn.At(w, z),
										add.At(w, z),
										multiply.At(v, b.TermAs[Fun[Nat, Complex]]("«sum»(w, z)")),
										productIn.At(v, w),
										productIn.At(v, z),
										multiply.At(v, w),
										multiply.At(v, z),
										add.At(vw, vz),
										expand))))
					}))
				a.Show(
					"Lift the inputs to check closure and both distributive laws",
					Unfold(term_circuit.GateBiadditiveDef),
					SplitConjAll(
						Case(
							"The product of the representatives gives an output in X",
							Derive(func(b *Argument) {
								x := b.FixAs[Nat]("x")
								y := b.FixAs[Nat]("y")
								inputs := b.Assume()
								v, w := r.Apply(x), r.Apply(y)
								b.Show(
									"The product is integral and its class is the gate value",
									By(
										inputs,
										lift.At(x),
										lift.At(y),
										productIn.At(v, w),
										into.At(b.TermAs[Fun[Nat, Complex]]("«mul»(r(x), r(y))")),
										multiply.At(v, w)))
							})),
						Case(
							"Addition in the first input distributes",
							Derive(func(b *Argument) {
								x := b.FixAs[Nat]("x")
								z := b.FixAs[Nat]("z")
								y := b.FixAs[Nat]("y")
								inputs := b.Assume()
								b.Show(
									"Apply the first law to the three representatives",
									By(
										Normalized,
										inputs,
										lift.At(x),
										lift.At(z),
										lift.At(y),
										laws.At(r.Apply(x), r.Apply(z), r.Apply(y))))
							})),
						Case(
							"Addition in the second input distributes",
							Derive(func(b *Argument) {
								x := b.FixAs[Nat]("x")
								y := b.FixAs[Nat]("y")
								z := b.FixAs[Nat]("z")
								inputs := b.Assume()
								b.Show(
									"Apply the second law to the three representatives",
									By(
										Normalized,
										inputs,
										lift.At(x),
										lift.At(y),
										lift.At(z),
										laws.At(r.Apply(x), r.Apply(y), r.Apply(z))))
							}))))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				N *Expr[Nat], J *Expr[Set[Fun[Nat, Complex]]],
				δ *Expr[Complex],
				f *Arrow[Fun[Nat, Complex], Nat],
				X *Expr[GroupOps[Nat]],
				host, integral, shift, image, classes, add, congruent Fact,
			) {
				levelZero := a.Have(
					"The zeroth level consists of all integral batches",
					"batch_digit_ideal(E, P, N, 0) = batch_vectors(E, N)",
					By(host, BatchDigitIdealZero))
				zero := a.TermAs[Nat]("0")
				sumIn := a.Have(
					"Integral batches are closed under addition",
					Statement{
						Binders:    "∀v w:(num → complex).",
						Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
						Conclusion: "«sum»(v, w) ∈ batch_vectors(E, N)",
					},
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Nat, Complex]]("v")
						w := b.FixAs[Fun[Nat, Complex]]("w")
						inputs := b.Assume()
						b.Show(
							"Add at level zero",
							By(Normalized, host, levelZero, inputs, BatchDigitIdealAdditive.At(E, P, N, zero, v, w)))
					}))
				productIn := a.Have(
					"Integral batches are closed under multiplication",
					Statement{
						Binders:    "∀v w:(num → complex).",
						Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
						Conclusion: "«mul»(v, w) ∈ batch_vectors(E, N)",
					},
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Nat, Complex]]("v")
						w := b.FixAs[Fun[Nat, Complex]]("w")
						inputs := b.Assume()
						b.Show(
							"Multiplication preserves level zero",
							By(host, integral, shift, levelZero, inputs, BatchDigitIdealMul.At(E, P, N, zero, δ, v, w)))
					}))
				into := a.Have(
					"Every integral batch gives a class in X",
					"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ f(v) ∈ X.carrier",
					BySets(image))
				onto := a.Have(
					"Every class has an integral representative",
					"∀x:num. x ∈ X.carrier ⇒ ∃v:(num → complex). v ∈ batch_vectors(E, N) ∧ f(v) = x",
					BySets(image))
				r, lift := a.ObtainAs[Fun2[Nat, Nat, Complex]](
					"Choose one representative per class",
					"∃r:(num → num → complex). ∀x:num. x ∈ X.carrier ⇒ r(x) ∈ batch_vectors(E, N) ∧ f(r(x)) = x",
					By(onto))
				g, definition := a.LetAs[Fun2[Nat, Nat, Nat]]("g", "λx y:num. f(«mul»(r(x), r(y)))")
				multiply := a.Have(
					"The product class is independent of the chosen representatives",
					Statement{
						Binders:    "∀v w:(num → complex).",
						Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
						Conclusion: "f(«mul»(v, w)) = g(f(v), f(w))",
					},
					Derive(func(b *Argument) {
						v := b.FixAs[Fun[Nat, Complex]]("v")
						w := b.FixAs[Fun[Nat, Complex]]("w")
						inputs := b.Assume()
						equivalent := b.Have(
							"A batch and its chosen representative differ by an element of J",
							Statement{
								Binders:    "∀u:(num → complex).",
								Hypotheses: []string{"u ∈ batch_vectors(E, N)"},
								Conclusion: "r(f(u)) ∈ batch_vectors(E, N) ∧ «diff»(u, r(f(u))) ∈ J",
							},
							Derive(func(c *Argument) {
								u := c.FixAs[Fun[Nat, Complex]]("u")
								batch := c.Assume()
								c.Show(
									"The representative has the original class",
									By(batch, into.At(u), lift.At(f.Apply(u)), classes.At(u, c.TermAs[Fun[Nat, Complex]]("r(f(u))"))))
							}))
						vPrime := b.TermAs[Fun[Nat, Complex]]("r(f(v))")
						wPrime := b.TermAs[Fun[Nat, Complex]]("r(f(w))")
						change := b.Have(
							"Changing both factors keeps the product difference in J",
							"«diff»(«mul»(v, w), «mul»(r(f(v)), r(f(w)))) ∈ J",
							By(inputs, equivalent.At(v), equivalent.At(w), congruent.At(v, vPrime, w, wPrime)))
						b.Show(
							"The two integral products therefore have the same class",
							definition.Rw(),
							By(
								change,
								inputs,
								equivalent.At(v),
								equivalent.At(w),
								productIn.At(v, w),
								productIn.At(vPrime, wPrime),
								classes.At(
									b.TermAs[Fun[Nat, Complex]]("«mul»(v, w)"),
									b.TermAs[Fun[Nat, Complex]]("«mul»(r(f(v)), r(f(w)))"))))
					}))
				a.Take(g)
				a.Show(
					"The induced multiplication inherits both distributive laws",
					By(into, lift, sumIn, productIn, add, multiply, At(distributivity, E, N, δ, f, X, r, g)))
			})
		}),
})}

// BatchDigitQuotient realizes a truncation by a finite abelian group
// on natural numbers. Its product is a biadditive gate, and equality
// of codes detects the prescribed number of vanishing digits.
var BatchDigitQuotient = batchDigitQuotientThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitQuotient",
	Key:  "prop_efd44b6284672b25",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N L:num. ∀δ:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
		},
		Conclusion: "∃X:group_ops(num). ∃f:((num → complex) → num). ∃β:(num → num → num). " +
			"    abelian_group_on(X) ∧ " +
			"    finite(X.carrier) ∧ " +
			"    X.carrier = image(f, batch_vectors(E, N)) ∧ " +
			"    «kernel»(f) ∧ " +
			"    «addition»(X, f) ∧ " +
			"    gate_biadditive(X, X, X, β) ∧ " +
			"    «product»(f, β)",
		Abbrev: Abbrev{
			{Name: "I", Text: "batch_digit_ideal(E, P, N, L)"},
			{Name: "kernel", Text: "λf:((num → complex) → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    (f(v) = f(w) ⇔ (λi:num. v(i) - w(i)) ∈ «I»)"},
			{Name: "addition", Text: "λX:group_ops(num). λf:((num → complex) → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(λi:num. v(i) + w(i)) = X.mul(f(v), f(w))"},
			{Name: "product", Text: "λf:((num → complex) → num). λβ:(num → num → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(batch_product(N, δ, v, w)) = β(f(v), f(w))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, L *Expr[Nat],
		δ *Expr[Complex],
		host, prime, width, integral, nonzero, order Fact,
	) {
		R, residues := a.ObtainAs[Set[Complex]](
			"Choose a finite set of representatives of the residue field",
			"∃R:set(complex). "+
				"    finite(R) ∧ "+
				"    (∀c:complex. "+
				"        c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. z ∈ R ∧ z ∈ nf_integers(E).carrier ∧ c - z ∈ P)",
			By(host, prime, number_field_places.ResidueRepresentatives.At(E, P)))
		f, classes := a.ObtainAs[Fun[Fun[Nat, Complex], Nat]](
			"Number the distinct digit strings",
			"∃f:((num → complex) → num). finite(image(f, batch_vectors(E, N))) ∧ «kernel»(f)",
			By(
				host,
				prime,
				width,
				integral,
				nonzero,
				order,
				residues,
				BatchDigitClassifier.At(E, P, N, δ, R, L)))
		I := a.TermAs[Set[Fun[Nat, Complex]]]("«I»")
		X, addition := a.ObtainAs[GroupOps[Nat]](
			"Transport addition to the set of classes, the digit ideal being closed under sums",
			"∃X:group_ops(num). "+
				"    abelian_group_on(X) ∧ X.carrier = image(f, batch_vectors(E, N)) ∧ «addition»(X, f)",
			By(host, classes, BatchDigitIdealAdditive, BatchAdditiveQuotient.At(E, N, I, f)))
		weight := a.Have(
			"The shift has the weight of N digits",
			"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
			ByArith(order, real_int.OfNumBridge.At(a.Ctx().Nat(1))))
		β, product := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"Multiplication descends to a biadditive gate, the "+
				"digit ideal respecting products in both arguments",
			"∃β:(num → num → num). gate_biadditive(X, X, X, β) ∧ «product»(f, β)",
			By(
				host,
				integral,
				weight,
				classes,
				addition,
				BatchProductCongruence,
				BatchQuotientProductGate.At(E, P, N, I, δ, f, X)))
		a.Take(X)
		a.Take(f)
		a.Take(β)
		a.Show(
			"The carrier is finite because the set of codes is finite",
			By(classes, addition, product))
	}),
})}
