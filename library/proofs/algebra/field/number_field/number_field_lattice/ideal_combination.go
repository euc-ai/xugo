// ideal_combination.go — for elements of a fractional ideal and integer
// coefficients, an element of the ideal whose real and imaginary parts at every
// embedding are the combinations of theirs.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// IdealCombination — for elements b(0), …, b(n − 1) of an invertible fractional
// ideal I of the host number field and integers k(0), …, k(n − 1), some x in I
// has, at every embedding u, real and imaginary parts of u(x) equal to
// Σ k(j)·re(u(b(j))) and Σ k(j)·im(u(b(j))). The witness is Σ k(j)·b(j), built by
// induction on n: I is a module over the integers of K, so it holds 0 and is
// closed under adding an integer multiple; an embedding is additive and
// multiplicative on K and fixes the integers, and real and imaginary parts are
// real-linear.
var IdealCombination = idealCombinationThm{family.Add(registry.ProofEntry{
	Name: "IdealCombination",
	Key:  "prop_d1cc526c6a4acf84",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀b:(num → complex). ∀k:(num → int). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, I)",
			"∀j:num. j < n ⇒ b(j) ∈ I",
		},
		Conclusion: "∃x:complex. " +
			"    x ∈ I ∧ " +
			"    (∀u:(complex → complex). " +
			"        u ∈ nf_embeddings(K) ⇒ " +
			"        re(u(x)) = Σ_{j<n} re(u(b(j))) * real_of_int(k(j)) ∧ " +
			"        im(u(x)) = Σ_{j<n} im(u(b(j))) * real_of_int(k(j)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		b *Arrow[Nat, Complex],
		k *Arrow[Nat, Int],
		host, invertibleI Fact,
	) {
		type place = Fun[Complex, Complex]
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		ops := GroupPremises(host, number_field_places.HostOperations.At(K))
		module := a.Have(
			"I is a module over the integers of K inside K",
			"submodule(restrict_ring(field_ring(K), nf_integers(K).carrier), regular_module(field_ring(K)), I)",
			By(invertibleI, fractional_ideal.InvertibleFractionalDef))
		integerMap := a.Have(
			"the integer z of K is the complex number z",
			"∀z:int. integer_map(field_ring(K), z) = complex_of_real(real_of_int(z))",
			By(ops))
		subset := a.Have(
			"the integers of ℚ are integers of K",
			"integer_image(field_ring(K)) ⊆ ring_of_integers(field_ring(K))",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		scalars := a.Have(
			"the scalars of I are the integers of K",
			"restrict_ring(field_ring(K), nf_integers(K).carrier).carrier = ring_of_integers(field_ring(K))",
			By(number_field_places.NfIntegersDef, module_record.RestrictRingDef, module_record.RingCarrierDef))
		integersIn := a.Have(
			"so every integer is a scalar of I",
			"∀z:int. "+
				"    complex_of_real(real_of_int(z)) ∈ "+
				"    restrict_ring(field_ring(K), nf_integers(K).carrier).carrier",
			BySets(integerMap, scalars, subset, characteristic_zero.IntegerImageDef))
		moduleOps := a.Have(
			"K as a module over itself adds and scales as ℂ does, with zero 0, on K",
			"regular_module(field_ring(K)).add = complex_add ∧ "+
				"regular_module(field_ring(K)).smul = complex_mul ∧ "+
				"regular_module(field_ring(K)).zero = complex_of_real(&0) ∧ "+
				"regular_module(field_ring(K)).carrier = K.carrier",
			By(ops, module_record.RegularModuleDef, field.FieldRingDef))
		scalarRing := a.TermAs[module_record.RingOps[Complex]](
			"restrict_ring(field_ring(K), nf_integers(K).carrier)")
		regular := a.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))")
		inK := a.Have(
			"I lies in K",
			"I ⊆ K.carrier",
			By(
				invertibleI,
				fractional_ideal.InvertibleFractionalInField.At(
					K,
					a.TermAs[Set[Complex]]("nf_integers(K).carrier"),
					I)))
		zeroIn := a.Have(
			"I holds 0",
			"complex_of_real(&0) ∈ I",
			By(Normalized, moduleOps, module, submodule.SubmoduleZero.At(scalarRing, regular, I)))
		closed := a.Have(
			"I is closed under adding an integer multiple of one of its elements",
			"∀x y:complex. ∀z:int. x ∈ I ∧ y ∈ I ⇒ x + complex_of_real(real_of_int(z)) * y ∈ I",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				y := b.FixAs[Complex]("y")
				z := b.FixAs[Int]("z")
				members := b.Assume()
				integer := b.TermAs[Complex]("complex_of_real(real_of_int(z))")
				b.Show(
					"the multiple of y lies in I, and so does its sum with x",
					By(
						integersIn.At(z),
						members,
						moduleOps,
						module,
						submodule.SubmoduleAdd.At(
							scalarRing, regular, I, x, b.TermAs[Complex]("complex_of_real(real_of_int(z)) * y")),
						submodule.SubmoduleSmul.At(scalarRing, regular, I, integer, y)))
			}))
		ringK := field.RingOn.Read(fieldK)
		integersInK := a.Have(
			"the integers lie in K",
			"∀z:int. complex_of_real(real_of_int(z)) ∈ K.carrier",
			By(integerMap, field.FieldRingDef, characteristic_zero.IntegerMapInCarrier.Read(ringK)))
		embeddings := a.Have(
			"an embedding is additive and multiplicative on K, keeps 0, and fixes the integers",
			Statement{
				Binders: "∀u:(complex → complex).",
				Hypotheses: []string{
					"u ∈ nf_embeddings(K)",
				},
				Conclusion: "u(complex_of_real(&0)) = complex_of_real(&0) ∧ " +
					"(∀x y:complex. " +
					"    x ∈ K.carrier ∧ y ∈ K.carrier ⇒ u(x + y) = u(x) + u(y) ∧ u(x * y) = u(x) * u(y)) ∧ " +
					"(∀z:int. u(complex_of_real(real_of_int(z))) = complex_of_real(real_of_int(z)))",
			},
			Derive(func(c *Argument) {
				c.FixAs[place]("u")
				embedding := c.Assume()
				hom := c.Have(
					"u is a ring homomorphism from K to ℂ",
					"ring_homomorphism(field_ring(K), complex_ring, u)",
					BySets(embedding, number_field_places.NfEmbeddingsDef))
				laws := c.Have(
					"so it keeps 0 and 1, sums and products on K",
					"u(complex_of_real(&0)) = complex_of_real(&0) ∧ "+
						"u(complex_of_real(&1)) = complex_of_real(&1) ∧ "+
						"(∀x y:complex. x ∈ K.carrier ∧ y ∈ K.carrier ⇒ u(x + y) = u(x) + u(y) ∧ u(x * y) = u(x) * u(y))",
					By(
						ops,
						field.FieldRingDef,
						complex_field.ComplexRingDef,
						ring_homomorphism.MapZero.Read(hom),
						ring_homomorphism.MapOne.Read(hom),
						ring_homomorphism.MapAdd.Read(hom),
						ring_homomorphism.MapMul.Read(hom)))
				additive := c.Have(
					"u after the integers is additive",
					"∀p q:int. "+
						"    u(complex_of_real(real_of_int(p + q))) = "+
						"    u(complex_of_real(real_of_int(p))) + u(complex_of_real(real_of_int(q)))",
					Derive(func(d *Argument) {
						x := d.FixAs[Int]("p")
						y := d.FixAs[Int]("q")
						d.Show(
							"the integers add in ℂ, and u adds on K",
							By(
								laws,
								integersInK.At(x),
								integersInK.At(y),
								real_int.AddBridge.At(x, y),
								complex_field.OfRealAdd.At(d.TermAs[Real]("real_of_int(p)"), d.TermAs[Real]("real_of_int(q)"))))
					}))
				only := c.Conjuncts(
					characteristic_zero.IntegerMapHom.Read(complex_field.CommRingOn),
					"ℂ's integer map lands in ℂ",
					"it sends 0 to 0",
					"and 1 to 1",
					"it keeps sums and products",
					"and negatives",
					"and it is the only additive map sending 1 to 1")[5]
				transported := c.Have(
					"so u after the integers is ℂ's integer map",
					"(λz:int. u(complex_of_real(real_of_int(z)))) = integer_map(complex_ring)",
					By(
						additive,
						laws,
						real_int.OfNumBridge.At(c.TermAs[Nat]("1")),
						set_order.SubsetUniv,
						only.At(c.TermAs[Fun[Int, Complex]]("λz:int. u(complex_of_real(real_of_int(z)))"))))
				own := c.Have(
					"and so is the inclusion of the integers in ℂ",
					"(λz:int. complex_of_real(real_of_int(z))) = integer_map(complex_ring)",
					By(
						real_int.AddBridge,
						complex_field.OfRealAdd,
						real_int.OfNumBridge.At(c.TermAs[Nat]("1")),
						set_order.SubsetUniv,
						only.At(c.TermAs[Fun[Int, Complex]]("λz:int. complex_of_real(real_of_int(z))"))))
				c.Show(
					"these are the three assertions",
					By(Normalized, laws, transported, own))
			}))

		a.Induct("n")
		a.Base(
			"the empty combination is 0, read as 0 by every embedding",
			func(c *Argument) {
				c.Assume()
				c.Take(c.TermAs[Complex]("complex_of_real(&0)"))
				c.Show(
					"0 lies in I, and u(0) = 0 has parts 0",
					By(zeroIn, embeddings, complex_field.PartsOfReal, real_sum.BelowClauses))
			})
		a.Step(
			"one more term adds k(n)·b(n)",
			func(c *Argument, ih Fact) {
				n := c.TermAs[Nat]("n")
				given := c.Assume()
				firstN := c.Have(
					"the first n elements lie in I",
					"∀j:num. j < n ⇒ b(j) ∈ I",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						below := d.Assume()
						d.Show(
							"j < n + 1",
							By(
								given.At(j),
								d.Have(
									"j lies below n + 1",
									"j < suc(n)",
									ByArith(below))))
					}))
				last := c.Have(
					"and so does b(n)",
					"b(n) ∈ I",
					By(
						given.At(n),
						c.Have(
							"n lies below n + 1",
							"n < suc(n)",
							ByArith())))
				previous := c.Have(
					"the combination of the first n terms has the property",
					"∃x:complex. "+
						"    x ∈ I ∧ "+
						"    (∀u:(complex → complex). "+
						"        u ∈ nf_embeddings(K) ⇒ "+
						"        re(u(x)) = Σ_{j<n} re(u(b(j))) * real_of_int(k(j)) ∧ "+
						"        im(u(x)) = Σ_{j<n} im(u(b(j))) * real_of_int(k(j)))",
					By(ih, firstN))
				x, combination := c.UnpackAs[Complex](previous, "x")
				scaled := c.TermAs[Complex]("complex_of_real(real_of_int(k(n)))")
				multipleIn := c.Have(
					"k(n)·b(n) lies in I",
					"complex_of_real(real_of_int(k(n))) * b(n) ∈ I",
					By(
						Normalized,
						integersIn.At(k.Apply(n)),
						last,
						moduleOps,
						module,
						submodule.SubmoduleSmul.At(scalarRing, regular, I, scaled, b.Apply(n))))
				earlier := c.Conjuncts(
					combination,
					"x lies in I",
					"every embedding reads the parts of x as the combination of the first n")
				parts := c.Have(
					"every embedding reads the parts of x + k(n)·b(n) as the combination of the first n + 1",
					Statement{
						Binders: "∀u:(complex → complex).",
						Hypotheses: []string{
							"u ∈ nf_embeddings(K)",
						},
						Conclusion: "re(u(x + complex_of_real(real_of_int(k(n))) * b(n))) = " +
							"Σ_{j<suc(n)} re(u(b(j))) * real_of_int(k(j)) ∧ " +
							"im(u(x + complex_of_real(real_of_int(k(n))) * b(n))) = " +
							"Σ_{j<suc(n)} im(u(b(j))) * real_of_int(k(j))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[place]("u")
						embedding := d.Assume()
						laws := d.Conjuncts(
							GroupPremises(embedding, embeddings.At(u)),
							"u keeps 0",
							"u keeps sums and products on K",
							"u fixes the integers")
						inside := d.Have(
							"x, b(n), k(n) and k(n)·b(n) lie in K",
							"x ∈ K.carrier ∧ "+
								"b(n) ∈ K.carrier ∧ "+
								"complex_of_real(real_of_int(k(n))) ∈ K.carrier ∧ "+
								"complex_of_real(real_of_int(k(n))) * b(n) ∈ K.carrier",
							BySets(earlier[0], last, multipleIn, inK, integersInK))
						value := d.Have(
							"u(x + k(n)·b(n)) = u(x) + k(n)·u(b(n))",
							"u(x + complex_of_real(real_of_int(k(n))) * b(n)) = "+
								"u(x) + complex_of_real(real_of_int(k(n))) * u(b(n))",
							By(laws[1], laws[2], inside, ops, field.FieldRingDef))
						image := d.TermAs[Complex]("u(b(n))")
						d.Show(
							"real and imaginary parts are real-linear, and each sum gains its term at n",
							ByArith(
								value,
								GroupPremises(embedding, earlier[1].At(u)),
								complex_field.PartsAdd.At(
									d.TermAs[Complex]("u(x)"), d.TermAs[Complex]("complex_of_real(real_of_int(k(n))) * u(b(n))")),
								complex_field.PartsMul.At(d.TermAs[Complex]("complex_of_real(real_of_int(k(n)))"), image),
								complex_field.PartsOfReal.At(d.TermAs[Real]("real_of_int(k(n))")),
								real_sum.BelowClauses.At(d.TermAs[Fun[Nat, Real]]("λj:num. re(u(b(j))) * real_of_int(k(j))")),
								real_sum.BelowClauses.At(d.TermAs[Fun[Nat, Real]]("λj:num. im(u(b(j))) * real_of_int(k(j))"))))
					}))
				c.Take(c.TermAs[Complex]("x + complex_of_real(real_of_int(k(n))) * b(n)"))
				c.Show(
					"x + k(n)·b(n) lies in I, and the embeddings read it term by term",
					By(parts, GroupPremises(earlier[0], last, closed.At(x, b.Apply(n), k.Apply(n)))))
			})
	}),
})}
