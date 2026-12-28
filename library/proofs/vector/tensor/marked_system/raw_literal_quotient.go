package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchLiteralReduction — to read a quotient in integer coordinates,
// first expand the input in the basis, then take its class. Expansion
// is a left inverse on integral batches, so the composite remains onto.
var BatchLiteralReduction = batchLiteralReductionThm{family.Add(registry.ProofEntry{
	Name: "BatchLiteralReduction",
	Key:  "prop_11d6b1de2abbbce7",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀X:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀β:(num → num → num). " +
			"∀D:((num → int) → num → complex).",
		Hypotheses: []string{
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"X.carrier = image(f, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(λi:num. v(i) + w(i)) = X.mul(f(v), f(w))",
			"gate_biadditive(X, X, X, β)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(batch_product(N, δ, v, w)) = β(f(v), f(w))",
			"∀x:(num → int). D(x) ∈ batch_vectors(E, N)",
			"∀x y:(num → int). D(λc:num. x(c) + y(c)) = (λi:num. D(x, i) + D(y, i))",
			"∀x y:(num → int). (∀c:num. c < «rank» ⇒ x(c) = y(c)) ⇒ D(x) = D(y)",
			"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ D(batch_coordinates(E, v)) = v",
			"∀x y:(num → int). " +
				"    D(literal_product(batch_structure(E, N, δ), «rank», x, y)) = batch_product(N, δ, D(x), D(y))",
		},
		Conclusion: "literal_quotient(batch_structure(E, N, δ), «rank», X, «φ», β)",
		Abbrev: Abbrev{
			{Name: "rank", Text: "N * nf_degree(E)"},
			{Name: "φ", Text: "λx:(num → int). f(D(x))"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		N *Expr[Nat],
		δ *Expr[Complex],
		X *Expr[GroupOps[Nat]],
		f *Arrow[Fun[Nat, Complex], Nat],
		β *Arrow2[Nat, Nat, Nat],
		D *Arrow2[Fun[Nat, Int], Nat, Complex],
		abelian, finite, image, sum, gate, product, integral, add, prefix, decode, multiply Fact,
	) {
		values := a.Have(
			"The decoded classes lie in the quotient",
			"∀x:(num → int). «φ»(x) ∈ X.carrier",
			BySets(image, integral))
		additive := a.Have(
			"Both maps preserve sums and the decoder ignores the tail",
			"literal_additive(«rank», X, «φ»)",
			Unfold(term_circuit.LiteralAdditiveDef),
			By(abelian, finite, values, integral, sum, add, prefix))
		onto := a.Have(
			"The coordinates of any representative give its class",
			"∀z:num. z ∈ X.carrier ⇒ ∃x:(num → int). «φ»(x) = z",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("z")
				in := b.Assume()
				v, maps := b.ObtainAs[Fun[Nat, Complex]](
					"Choose an integral representative",
					"∃v:(num → complex). v ∈ batch_vectors(E, N) ∧ f(v) = z",
					BySets(in, image))
				b.Take(b.TermAs[Fun[Nat, Int]]("batch_coordinates(E, v)"))
				b.Show(
					"Expansion recovers the representative",
					By(Normalized, maps, decode.At(v)))
			}))
		respects := a.Have(
			"Expansion and passage to classes each preserve multiplication",
			"∀x y:(num → int). "+
				"    «φ»(literal_product(batch_structure(E, N, δ), «rank», x, y)) = β(«φ»(x), «φ»(y))",
			By(integral, product, multiply))
		a.Show(
			"The composite realizes the given gate in coordinates",
			Unfold(term_circuit.LiteralQuotientDef),
			By(additive, onto, gate, respects))
	}),
})}

// BatchLiteralClassMap keeps the group, the product and the class
// map of a chosen quotient. On the coordinates of an integral batch,
// its value is exactly the original class of that batch.
var BatchLiteralClassMap = batchLiteralClassMapThm{family.Add(registry.ProofEntry{
	Name: "BatchLiteralClassMap",
	Key:  "prop_87b87464e8971221",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀X:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀β:(num → num → num).",
		Hypotheses: []string{"nf_host(E)", "δ ∈ nf_integers(E).carrier",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"X.carrier = image(f, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(λi:num. v(i) + w(i)) = X.mul(f(v), f(w))",
			"gate_biadditive(X, X, X, β)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    f(batch_product(N, δ, v, w)) = β(f(v), f(w))",
		},
		Conclusion: "∃φ:((num → int) → num). " +
			"    literal_quotient(batch_structure(E, N, δ), «rank», X, φ, β) ∧ " +
			"    (∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ φ(batch_coordinates(E, v)) = f(v))",
		Abbrev: Abbrev{
			{Name: "rank", Text: "N * nf_degree(E)"},
			{Name: "decode", Text: "λx:(num → int). λi:num. " +
				"    COND(i < N, " +
				"        module_sum(complex_add, " +
				"            &0, " +
				"            {j:num | j < nf_degree(E)}, " +
				"            λj:num. &real_of_int(x(i * nf_degree(E) + j)) * batch_basis(E, j)), " +
				"        &0)"},
			{Name: "unit", Text: "λa k:num. COND(k = a, int_of_num(1), int_of_num(0))"},
		},
	}, func(a *Argument, E *Expr[FieldOps[Complex]], N *Expr[Nat], δ *Expr[Complex],
		X *Expr[GroupOps[Nat]], f *Arrow[Fun[Nat, Complex], Nat], β *Arrow2[Nat, Nat, Nat],
		host, integral, abelian, finite, image, sum, gate, product Fact) {
		decoding := GroupPremises(host, BatchCoordinateDecoding.At(E, N))
		rank := a.TermAs[Nat]("«rank»")
		D := a.TermAs[Fun2[Fun[Nat, Int], Nat, Complex]]("«decode»")
		constants := a.TermAs[Fun3[Nat, Nat, Nat, Int]]("batch_structure(E, N, δ)")
		generators := a.Have(
			"The structure constants decode to the products of basis vectors",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < «rank»", "j < «rank»"},
				Conclusion: "«decode»(batch_structure(E, N, δ, i, j)) = " +
					"batch_product(N, δ, «decode»(«unit»(i)), «decode»(«unit»(j)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Show(
					"Multiply the corresponding monomials",
					By(host, integral, inside, BatchStructureOnBasis.At(E, N, δ, i, j)))
			}))
		multiply := a.Have(
			"Bilinearity extends the multiplication identity to all integer vectors",
			"∀x y:(num → int). "+
				"    «decode»(literal_product(batch_structure(E, N, δ), «rank», x, y)) = "+
				"    batch_product(N, δ, «decode»(x), «decode»(y))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Int]]("x")
				y := b.FixAs[Fun[Nat, Int]]("y")
				b.Show(
					"Extend from the unit vectors in each argument",
					By(decoding, generators, BatchProductByBasis.At(N, rank, δ, constants, D, x, y)))
			}))

		a.Take(a.TermAs[Fun[Fun[Nat, Int], Nat]]("λx:(num → int). f(«decode»(x))"))
		a.Show(
			"The coordinate map uses the given multiplication and preserves every class",
			SplitConj(
				Case(
					"Expansion followed by reduction yields a literal quotient",
					By(
						abelian,
						finite,
						image,
						sum,
						gate,
						product,
						decoding,
						multiply,
						BatchLiteralReduction.At(E, N, δ, X, f, β, D))),
				Case(
					"The input batch is recovered before its class is taken",
					By(decoding))))
	}),
})}

// BatchDigitLiteralQuotient realizes every digit truncation as a literal
// quotient with the prescribed kernel on integral batches.
var BatchDigitLiteralQuotient = batchDigitLiteralQuotientThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLiteralQuotient",
	Key:  "prop_f2d8690eb1e15a28",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N L:num. ∀δ:complex.",
		Hypotheses: []string{
			"nf_host(E)", "nf_prime(E, P)", "N ≠ 0", "δ ∈ nf_integers(E).carrier",
			"δ ≠ &0", "nf_order(E, P, δ) = 1",
		},
		Conclusion: "∃X:group_ops(num). ∃φ:((num → int) → num). ∃β:(num → num → num). " +
			"    literal_quotient(batch_structure(E, N, δ), «rank», X, φ, β) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
			"        (φ(batch_coordinates(E, v)) = φ(batch_coordinates(E, w)) ⇔ " +
			"            (λi:num. v(i) - w(i)) ∈ batch_digit_ideal(E, P, N, L)))",
		Abbrev: Abbrev{
			{Name: "rank", Text: "N * nf_degree(E)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, L *Expr[Nat],
		δ *Expr[Complex],
		host, prime, width, integral, nonzero, order Fact,
	) {
		X, f, β, quotient := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Complex], Nat], Fun2[Nat, Nat, Nat]](
			GroupPremises(host, prime, width, integral, nonzero, order, BatchDigitQuotient.At(E, P, N, L, δ)),
			"X",
			"f",
			"β")
		φ, coordinates := a.UnpackAs[Fun[Fun[Nat, Int], Nat]](
			GroupPremises(host, integral, quotient, BatchLiteralClassMap.At(E, N, δ, X, f, β)), "φ")
		a.Take(X)
		a.Take(φ)
		a.Take(β)
		a.Show(
			"Coordinate reduction preserves the equality criterion for digit classes",
			By(coordinates, quotient))
	}),
})}

// BatchLiteralSeparatesFinite — choose enough digits at one prime to
// distinguish the coordinates of all the batches in a finite set.
var BatchLiteralSeparatesFinite = batchLiteralSeparatesFiniteThm{family.Add(registry.ProofEntry{
	Name: "BatchLiteralSeparatesFinite",
	Key:  "prop_40f40e898bb939bf",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N:num. ∀δ:complex. ∀S:set(num → complex).",
		Hypotheses: []string{
			"nf_host(E)", "nf_prime(E, P)", "N ≠ 0", "δ ∈ nf_integers(E).carrier",
			"δ ≠ &0", "nf_order(E, P, δ) = 1", "finite(S)", "S ⊆ batch_vectors(E, N)",
		},
		Conclusion: "∃X:group_ops(num). ∃φ:((num → int) → num). ∃β:(num → num → num). " +
			"    literal_quotient(batch_structure(E, N, δ), N * nf_degree(E), X, φ, β) ∧ " +
			"    injective_on(S, λv:(num → complex). φ(batch_coordinates(E, v)))",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N *Expr[Nat],
		δ *Expr[Complex],
		S *Expr[Set[Fun[Nat, Complex]]],
		host, prime, width, integral, nonzero, order, finite, batches Fact,
	) {
		L, separate := a.UnpackAs[Nat](GroupPremises(finite, BatchDigitSeparatesFinite.At(E, P, N, S)), "L")
		X, φ, β, quotient := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Int], Nat], Fun2[Nat, Nat, Nat]](
			GroupPremises(
				host, prime, width, integral, nonzero, order, BatchDigitLiteralQuotient.At(E, P, N, L, δ)),
			"X",
			"φ",
			"β")
		a.Take(X)
		a.Take(φ)
		a.Take(β)
		a.Show(
			"Two elements in the same class have difference in the separating ideal",
			Simp(Fwd(functions.InjectiveOnDef)),
			BySets(batches, quotient, separate))
	}),
})}
