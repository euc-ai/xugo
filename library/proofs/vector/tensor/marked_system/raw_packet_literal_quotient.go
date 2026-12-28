package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitLatticeCongruence — addition preserves the digit lattice and
// batch multiplication respects congruence modulo it. Test the prescribed
// ideals on S and the zeroth ideal at P₀, which checks integrality even
// when S is empty.
var BatchDigitLatticeCongruence = batchDigitLatticeCongruenceThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLatticeCongruence",
	Key:  "prop_332433dec064e5da",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀S:set(set(complex)). " +
			"∀κ:(set(complex) → num). " +
			"∀P₀:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ nf_integers(E).carrier",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P) ∧ nf_order(E, P, δ) = 1",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ κ(P) = 0",
			"nf_order(E, P₀, δ) = 1",
		},
		Conclusion: "(∀u v:(num → complex). " +
			"    u ∈ digit_lattice(E, N, κ) ∧ v ∈ digit_lattice(E, N, κ) ⇒ " +
			"    «sum»(u, v) ∈ digit_lattice(E, N, κ)) ∧ " +
			"(∀v v' w w':(num → complex). " +
			"    v' ∈ batch_vectors(E, N) ∧ " +
			"    w ∈ batch_vectors(E, N) ∧ " +
			"    «diff»(v, v') ∈ digit_lattice(E, N, κ) ∧ " +
			"    «diff»(w, w') ∈ digit_lattice(E, N, κ) ⇒ " +
			"    «diff»(«mul»(v, w), «mul»(v', w')) ∈ digit_lattice(E, N, κ))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λu v:(num → complex). λi:num. u(i) + v(i)"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "mul", Text: "λu v:(num → complex). batch_product(N, δ, u, v)"},
			{Name: "ideal", Text: "λP:set(complex). λj:num. batch_digit_ideal(E, P, N, j)"},
			{Name: "level", Text: "λP:set(complex). λj:num. P ∈ S ∧ j = κ(P) ∨ P = P₀ ∧ j = 0"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			δ *Expr[Complex],
			S *Expr[Set[Set[Complex]]],
			κ *Arrow[Set[Complex], Nat],
			P0 *Expr[Set[Complex]],
			host, integral, primes, outside, anchor Fact,
		) {
			tests := a.Have(
				"The supported levels and one zeroth level characterize the lattice",
				"∀u:(num → complex). "+
					"    u ∈ digit_lattice(E, N, κ) ⇔ (∀P:set(complex). ∀j:num. «level»(P, j) ⇒ u ∈ «ideal»(P, j))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Complex]]("u")
					b.Iff()
					b.Forward(
						"Every lattice vector passes the tests",
						func(c *Argument, lattice Fact) {
							P := c.FixAs[Set[Complex]]("P")
							c.FixAs[Nat]("j")
							level := c.Assume()
							c.Do(level.SplitDisj(
								LeftHolds(
									"At a prime in S the lattice imposes precisely this bound",
									Given(func(d *Argument, active Fact) {
										d.Show(
											"Read the coefficient bounds at this prime",
											Simp(Fwd(BatchDigitIdealDef)),
											BySets(lattice, active, primes.At(P), DigitLatticeDef.At(E, N, κ)))
									})),
								RightHolds(
									"The additional test has level zero",
									Given(func(d *Argument, zero Fact) {
										d.Show(
											"Membership in the batch suffices",
											BySets(host, lattice, zero, BatchDigitIdealZero.At(E, P, N), DigitLatticeDef.At(E, N, κ)))
									})),
							))
						})
					b.Backward(
						"The tests give the required precision at every prime",
						func(c *Argument, local Fact) {
							vector := c.Have(
								"The test at P₀ gives an integral batch vector",
								"u ∈ batch_vectors(E, N)",
								By(Normalized, host, local.At(P0, c.Ctx().Nat(0)), BatchDigitIdealZero.At(E, P0, N)))
							all := c.Have(
								"Extend the prescribed bounds to all primes",
								"∀P:set(complex). nf_prime(E, P) ⇒ u ∈ «ideal»(P, κ(P))",
								Derive(func(d *Argument) {
									P := d.FixAs[Set[Complex]]("P")
									prime := d.Assume()
									d.Cases(d.TermAs[Bool]("P ∈ S"))
									d.When(
										"The prime lies in the support",
										func(e *Argument, active Fact) {
											e.Show(
												"Use its prescribed test",
												By(active, local.At(P, e.TermAs[Nat]("κ(P)"))))
										})
									d.Otherwise(
										"The precision vanishes off the support",
										func(e *Argument, inactive Fact) {
											e.Show(
												"The zeroth ideal contains every batch vector",
												By(Normalized, host, prime, inactive, outside.At(P), vector, BatchDigitIdealZero.At(E, P, N)))
										})
								}))
							c.Show(
								"Combine the primewise bounds",
								BySets(vector, c.Simplified(all, Fwd(BatchDigitIdealDef)), DigitLatticeDef.At(E, N, κ)))
						})
				}))
			a.Show(
				"Check each operation in the local ideals",
				SplitConj(
					Case(
						"The lattice is closed under addition",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Nat, Complex]]("u")
							v := b.FixAs[Fun[Nat, Complex]]("v")
							inputs := b.Assume()
							b.Do(Simp(Fwd(tests)))
							P := b.FixAs[Set[Complex]]("P")
							j := b.FixAs[Nat]("j")
							level := b.Assume()
							b.Show(
								"Both summands belong to this additive ideal",
								By(host, inputs, level, tests.At(u), tests.At(v), BatchDigitIdealAdditive.At(E, P, N, j, u, v)))
						})),
					Case(
						"Congruent factors have congruent products",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Complex]]("v")
							vPrime := b.FixAs[Fun[Nat, Complex]]("v'")
							w := b.FixAs[Fun[Nat, Complex]]("w")
							wPrime := b.FixAs[Fun[Nat, Complex]]("w'")
							inputs := b.Assume()
							b.Do(Simp(Fwd(tests)))
							P := b.FixAs[Set[Complex]]("P")
							j := b.FixAs[Nat]("j")
							level := b.Assume()
							order := b.Have(
								"The shift has order one at every test",
								"nf_order(E, P, δ) = 1",
								By(primes.At(P), anchor, level))
							weight := b.Have(
								"The shift compensates for a full batch of indices",
								"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ))",
								ByArith(order, real_int.OfNumBridge.At(b.Ctx().Nat(1))))
							b.Show(
								"Apply local product congruence to the two differences",
								By(
									host,
									integral,
									weight,
									inputs,
									level,
									tests.At(b.TermAs[Fun[Nat, Complex]]("«diff»(v, v')")),
									tests.At(b.TermAs[Fun[Nat, Complex]]("«diff»(w, w')")),
									BatchProductCongruence.At(E, P, N, j, δ, v, vPrime, w, wPrime)))
						})),
				))
		}),
})}

// BatchDigitLatticeFiniteImage bounds the image of a map constant on lattice classes.
// The local quotient codes determine the value of the map and only finitely
// many tuples of codes occur.
var BatchDigitLatticeFiniteImage = batchDigitLatticeFiniteImageThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLatticeFiniteImage",
	Key:  "prop_7334daa4d0422474",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀S:set(set(complex)). " +
			"∀κ:(set(complex) → num). " +
			"∀f:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"0 < N",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"finite(S)",
			"∀P:set(complex). P ∈ S ⇒ nf_prime(E, P) ∧ nf_order(E, P, δ) = 1",
			"∀P:set(complex). nf_prime(E, P) ∧ P ∉ S ⇒ κ(P) = 0",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ∧ «diff»(v, w) ∈ digit_lattice(E, N, κ) ⇒ " +
				"    f(v) = f(w)",
		},
		Conclusion: "finite(image(f, batch_vectors(E, N)))",
		Abbrev: Abbrev{
			{Name: "diff", Text: "λv w:(num → complex). λi:num. v(i) - w(i)"},
			{Name: "I", Text: "λP:set(complex). batch_digit_ideal(E, P, N, κ(P))"},
			{Name: "local", Text: "λP:set(complex). λg:((num → complex) → num). " +
				"    finite(image(g, batch_vectors(E, N))) ∧ " +
				"    (∀v w:(num → complex). " +
				"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"        (g(v) = g(w) ⇔ «diff»(v, w) ∈ «I»(P)))"},
			{Name: "values", Text: "λP:set(complex). image(D(P), batch_vectors(E, N))"},
			{Name: "words", Text: "indexed_functions(S, λP:set(complex). 0, «values»)"},
			{Name: "code", Text: "λv:(num → complex). " +
				"    override_on(S, λP:set(complex). D(P, v), λP:set(complex). 0)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		N *Expr[Nat],
		δ *Expr[Complex],
		S *Expr[Set[Set[Complex]]],
		κ *Arrow[Set[Complex], Nat],
		f *Arrow[Fun[Nat, Complex], Nat],
		host, positive, integral, nonzero, finite, primes, outside, classes Fact,
	) {
		existence := a.Have(
			"At each prime in the support, the truncated digits admit finitely many codes",
			"∀P:set(complex). P ∈ S ⇒ ∃g:((num → complex) → num). «local»(P, g)",
			Derive(func(b *Argument) {
				P := b.FixAs[Set[Complex]]("P")
				active := b.Assume()
				width := b.Have(
					"The batch width is nonzero",
					"N ≠ 0",
					ByArith(positive))
				b.Show(
					"Use the quotient at the prescribed precision",
					By(
						host,
						nonzero,
						width,
						primes.At(P),
						integral,
						active,
						BatchDigitQuotient.At(E, P, N, b.TermAs[Nat]("κ(P)"), δ)))
			}))
		_, local := a.UnpackAs[Fun2[Set[Complex], Fun[Nat, Complex], Nat]](
			GroupPremises(
				existence,
				functions.ChooseOn.At(
					a.TermAs[Fun2[Set[Complex], Fun[Fun[Nat, Complex], Nat], Bool]]("«local»"), S)),
			"D")
		words := a.TermAs[Set[Fun[Set[Complex], Nat]]]("«words»")
		finiteWords := a.Have(
			"The product of the local code sets is finite",
			"finite(«words»)",
			By(
				finite,
				local,
				indexed_functions.IndexedFunctionsFinite.At(
					S,
					a.TermAs[Fun[Set[Complex], Nat]]("λP:set(complex). 0"),
					a.TermAs[Fun[Set[Complex], Set[Nat]]]("«values»"))))
		padded := a.Have(
			"Extend the tuple by zero off the support",
			"∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ «code»(v) ∈ «words»",
			BySets(indexed_functions.OverrideIndexedFunctions, set_image.FunInImage))
		determines := a.Have(
			"Equal tuples give the same lattice class",
			Statement{
				Binders:    "∀v w:(num → complex).",
				Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)", "«code»(v) = «code»(w)"},
				Conclusion: "f(v) = f(w)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Complex]]("v")
				w := b.FixAs[Fun[Nat, Complex]]("w")
				pair := b.Assume()
				agree := b.Have(
					"Read the tuples on the support",
					"∀P:set(complex). P ∈ S ⇒ D(P, v) = D(P, w)",
					BySets(pair, functions.OverrideOnDef))
				matches := b.Have(
					"Both vectors realize the local digits prescribed by w",
					"∀P:set(complex). P ∈ S ⇒ «diff»(v, w) ∈ «I»(P) ∧ «diff»(w, w) ∈ «I»(P)",
					By(local, agree, pair))
				congruent := b.Have(
					"The solutions of these local conditions form a single coset",
					"«diff»(v, w) ∈ digit_lattice(E, N, κ)",
					By(
						finite,
						host,
						primes,
						matches,
						outside,
						pair,
						BatchDigitClasses.At(E, N, S, κ, b.TermAs[Fun2[Set[Complex], Nat, Complex]]("λP:set(complex). w"))))
				b.Show(
					"The class map identifies the two vectors",
					By(classes.At(v, w), congruent, pair))
			}))
		h, factor := a.ObtainAs[Fun[Fun[Set[Complex], Nat], Nat]](
			"Factor the class map through the tuple of local codes",
			"∃h:((set(complex) → num) → num). ∀v:(num → complex). "+
				"    v ∈ batch_vectors(E, N) ⇒ f(v) = h(«code»(v))",
			By(
				determines,
				functions.FactorsLeftGen.At(
					a.TermAs[Fun[Fun[Nat, Complex], Bool]]("λv:(num → complex). v ∈ batch_vectors(E, N)"),
					f,
					a.TermAs[Fun2[Fun[Nat, Complex], Set[Complex], Nat]]("«code»"))))
		covered := a.Have(
			"Every class occurs among the values of h on the finite product",
			"image(f, batch_vectors(E, N)) ⊆ image(h, «words»)",
			BySets(factor, padded))
		a.Show(
			"A subset of this finite image is finite",
			By(
				finiteWords,
				covered,
				finite_set.FiniteImage.At(h, words),
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Nat]]("image(f, batch_vectors(E, N))"), a.TermAs[Set[Nat]]("image(h, «words»)"))))
	}),
})}

// RawPacketLiteralQuotient uses the packet label itself to number the
// simultaneous digit classes. The quotient thus reads f on every integral
// batch, including the transformed leaves as well as the output.
var RawPacketLiteralQuotient = rawPacketLiteralQuotientThm{family.Add(registry.ProofEntry{
	Name: "RawPacketLiteralQuotient",
	Key:  "prop_f13c45ab52becbc0",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂ n:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"δ ∈ nf_integers(E).carrier",
			"∀v w:(num → complex). " +
				"    v ∈ «batches» ∧ w ∈ «batches» ⇒ (f(v) = f(w) ⇔ (λi:num. v(i) - w(i)) ∈ «lattice»)",
		},
		Conclusion: "∃X:group_ops(num). ∃φ:((num → int) → num). ∃β:(num → num → num). " +
			"    literal_quotient(batch_structure(E, calibration_batch(G), δ), " +
			"        calibration_batch(G) * nf_degree(E), " +
			"        X, " +
			"        φ, " +
			"        β) ∧ " +
			"    X.carrier = image(f, «batches») ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ «batches» ∧ w ∈ «batches» ⇒ f(λi:num. v(i) + w(i)) = X.mul(f(v), f(w))) ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ «batches» ∧ w ∈ «batches» ⇒ " +
			"        f(batch_product(calibration_batch(G), δ, v, w)) = β(f(v), f(w))) ∧ " +
			"    (∀v:(num → complex). v ∈ «batches» ⇒ φ(batch_coordinates(E, v)) = f(v))",
		Abbrev: Abbrev{
			{Name: "batches", Text: "batch_vectors(E, calibration_batch(G))"},
			{Name: "κ", Text: "raw_digits(E, G, p, d, raw_modulus(x, F, p, a₁, a₂, n))"},
			{Name: "S", Text: "{P:set(complex) | nf_prime(E, P) ∧ 0 < «κ»(P)}"},
			{Name: "lattice", Text: "digit_lattice(E, calibration_batch(G), «κ»)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		x *Expr[Real],
		G *Expr[Nat],
		F *Expr[Set[Nat]],
		p, d, a1, a2, n *Expr[Nat],
		δ *Expr[Complex],
		f *Arrow[Fun[Nat, Complex], Nat],
		host, frame, integral, classes Fact,
	) {
		N := a.TermAs[Nat]("calibration_batch(G)")
		κ := a.TermAs[Fun[Set[Complex], Nat]]("«κ»")
		S := a.TermAs[Set[Set[Complex]]]("«S»")
		J := a.TermAs[Set[Fun[Nat, Complex]]]("«lattice»")
		data := a.Have(
			"The frame supplies a nonzero shift and a prime at which its order is one",
			"calibration_batch(G) ≠ 0 ∧ "+
				"δ ≠ &0 ∧ "+
				"(∃P:set(complex). nf_prime(E, P) ∧ complex_of_real(&p) ∈ P ∧ nf_order(E, P, δ) = 1)",
			By(host, frame, DigitFramePrime.At(E, x, G, F, p, d, a1, a2, δ)))
		P, order := a.ObtainAs[Set[Complex]](
			"Choose a prime to check integrality of the batch product",
			"∃P₀:set(complex). nf_order(E, P₀, δ) = 1",
			By(data))
		weight := a.Have(
			"The shift has the weight of one complete batch at this prime",
			"δ = &0 ∨ &calibration_batch(G) ≤ &calibration_batch(G) * real_of_int(nf_order(E, P₀, δ))",
			ByArith(order, real_int.OfNumBridge.At(a.Ctx().Nat(1))))
		active := a.Have(
			"Only finitely many primes contribute digits and each has shift order one",
			"finite(«S») ∧ (∀P:set(complex). P ∈ «S» ⇒ nf_prime(E, P) ∧ nf_order(E, P, δ) = 1)",
			BySets(host, frame, RawActivePrimes.At(E, x, G, F, p, d, a1, a2, n, δ)))
		outside := a.Have(
			"All other primes contribute zero digits",
			"∀Q:set(complex). nf_prime(E, Q) ∧ Q ∉ «S» ⇒ «κ»(Q) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("Q")
				inactive := b.Assume()
				small := b.Have(
					"The digit count is not positive",
					"¬(0 < «κ»(Q))",
					BySets(inactive))
				b.Show(
					"The count is a natural number",
					ByArith(small))
			}))
		size := a.Have(
			"The batch has positive length",
			"0 < calibration_batch(G)",
			ByArith(data))
		finite := a.Have(
			"The full tuple of digit classes determines the packet label",
			"finite(image(f, «batches»))",
			By(
				host,
				size,
				integral,
				data,
				active,
				outside,
				classes,
				BatchDigitLatticeFiniteImage.At(E, N, δ, S, κ, f)))
		stable := GroupPremises(
			host, integral, active, outside, order, BatchDigitLatticeCongruence.At(E, N, δ, S, κ, P))
		X, addition := a.UnpackAs[GroupOps[Nat]](
			GroupPremises(
				stable, classes, BatchAdditiveQuotient.At(E, N, J, f)),
			"X")
		β, product := a.UnpackAs[Fun2[Nat, Nat, Nat]](
			GroupPremises(
				stable,
				weight,
				addition,
				classes,
				BatchQuotientProductGate.At(E, P, N, J, δ, f, X)),
			"β")
		carrier := a.Have(
			"The quotient carrier is the finite image of the label",
			"finite(X.carrier)",
			By(Normalized, addition, finite))
		φ, coordinates := a.UnpackAs[Fun[Fun[Nat, Int], Nat]](
			GroupPremises(
				host, integral, addition, carrier, product, BatchLiteralClassMap.At(E, N, δ, X, f, β)),
			"φ")
		a.Take(X)
		a.Take(φ)
		a.Take(β)
		a.Show(
			"The label numbers the carrier and respects addition and the batch product",
			By(addition, product, coordinates))
	}),
})}
