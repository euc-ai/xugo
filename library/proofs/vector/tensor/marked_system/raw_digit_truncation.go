package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitTruncation sends each class of length L to its prefix of
// length j. The digit ideals are nested, so the shorter class depends
// only on the longer one. Addition of representatives gives a surjective
// group homomorphism.
var BatchDigitTruncation = batchDigitTruncationThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitTruncation",
	Key:  "prop_eb5dd86e740ed06e",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N L j:num. " +
			"∀X Y:group_ops(num). " +
			"∀f g:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"j ≤ L",
			"group_on(X)",
			"group_on(Y)",
			"X.carrier = image(f, batch_vectors(E, N))",
			"Y.carrier = image(g, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ∧ f(v) = f(w) ⇒ " +
				"    «diff»(v, w) ∈ batch_digit_ideal(E, P, N, L)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ " +
				"    w ∈ batch_vectors(E, N) ∧ " +
				"    «diff»(v, w) ∈ batch_digit_ideal(E, P, N, j) ⇒ " +
				"    g(v) = g(w)",
			"«addition»(X, f)",
			"«addition»(Y, g)",
		},
		Conclusion: "∃τ:(num → num). " +
			"    group_homomorphism(X, Y, τ) ∧ " +
			"    (∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ τ(f(v)) = g(v)) ∧ " +
			"    image(τ, X.carrier) = Y.carrier",
		Abbrev: Abbrev{
			{Name: "diff", Text: "λu z:(num → complex). λi:num. u(i) - z(i)"},
			{Name: "sum", Text: "λu z:(num → complex). λi:num. u(i) + z(i)"},
			{Name: "addition", Text: "λH:group_ops(num). λh:((num → complex) → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ h(«sum»(v, w)) = H.mul(h(v), h(w))"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, L, j *Expr[Nat],
			X, Y *Expr[GroupOps[Nat]],
			f, g *Arrow[Fun[Nat, Complex], Nat],
			host, order, groupX, groupY, imageX, imageY, kernelL, kernelJ, addL, addJ Fact,
		) {
			samePrefix := a.Have(
				"Equal classes of length L have equal prefixes of length j",
				Statement{
					Binders: "∀v w:(num → complex).",
					Hypotheses: []string{
						"v ∈ batch_vectors(E, N)",
						"w ∈ batch_vectors(E, N)",
						"f(v) = f(w)",
					},
					Conclusion: "g(v) = g(w)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Complex]]("v")
					w := b.FixAs[Fun[Nat, Complex]]("w")
					sameClass := b.Assume()
					difference := b.TermAs[Fun[Nat, Complex]]("«diff»(v, w)")
					b.Show(
						"The difference vanishes through level L and hence through level j",
						By(
							sameClass,
							order,
							kernelL.At(v, w),
							kernelJ.At(v, w),
							BatchDigitIdealAntitone.At(E, P, N, j, L, difference)))
				}))
			τ, truncate := a.ObtainAs[Fun[Nat, Nat]](
				"Factor the shorter class map through the longer one",
				"∃τ:(num → num). ∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ τ(f(v)) = g(v)",
				By(
					Normalized,
					samePrefix,
					functions.FactorsLeftGen.At(
						a.TermAs[Set[Fun[Nat, Complex]]]("λv:(num → complex). v ∈ batch_vectors(E, N)"),
						g,
						f)))
			a.Take(τ)
			onto := a.Have(
				"Every shorter class is the prefix of the longer class of the same batch",
				"image(τ, X.carrier) = Y.carrier",
				BySets(imageX, imageY, truncate))
			additive := a.Have(
				"Truncation preserves the group operation",
				"∀x y:num. x ∈ X.carrier ∧ y ∈ X.carrier ⇒ τ(X.mul(x, y)) = Y.mul(τ(x), τ(y))",
				imageX.Rw(),
				Simp(Fwd(set_image.ForallInImagePair)),
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Complex]]("v")
					w := b.FixAs[Fun[Nat, Complex]]("w")
					batches := b.Assume()
					sumIn := b.Have(
						"The sum of the two representatives still belongs to the zeroth level",
						"«sum»(v, w) ∈ batch_vectors(E, N)",
						By(
							Normalized,
							host,
							batches,
							BatchDigitIdealZero.At(E, P, N),
							BatchDigitIdealAdditive.At(E, P, N, b.TermAs[Nat]("0"), v, w)))
					sum := b.TermAs[Fun[Nat, Complex]]("«sum»(v, w)")
					b.Show(
						"Take the shorter class of the sum or add the two shorter classes",
						By(batches, sumIn, addL.At(v, w), truncate.At(v), truncate.At(w), truncate.At(sum), addJ.At(v, w)))
				}))
			a.Show(
				"The image equality puts each truncated class in the target group",
				BySets(groupX, groupY, truncate, additive, onto, group_homomorphism.GroupHomomorphism.At(X, Y, τ)))
		}),
})}

// BatchDigitLayerEmbedding embeds the additive residue group in the quotient
// at level j + 1. The degree-s lift preserves sums, and its difference lies
// in the next ideal precisely when the original coefficients agree modulo P.
var BatchDigitLayerEmbedding = batchDigitLayerEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLayerEmbedding",
	Key:  "prop_1bc39a2a3b70c8c6",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N t s j:num. " +
			"∀δ:complex. " +
			"∀K Y:group_ops(num). " +
			"∀ρ:(complex → num). " +
			"∀g:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"j = t * N + s",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"group_on(K)",
			"group_on(Y)",
			"image(ρ, nf_integers(E).carrier) = K.carrier",
			"∀c d:complex. " +
				"    c ∈ nf_integers(E).carrier ∧ d ∈ nf_integers(E).carrier ⇒ " +
				"    (ρ(c) = ρ(d) ⇔ c - d ∈ P) ∧ ρ(c + d) = K.mul(ρ(c), ρ(d))",
			"image(g, batch_vectors(E, N)) ⊆ Y.carrier",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    (g(v) = g(w) ⇔ (λi:num. v(i) - w(i)) ∈ «next») ∧ g(λi:num. v(i) + w(i)) = Y.mul(g(v), g(w))",
		},
		Conclusion: "∃ι:(num → num). " +
			"    group_homomorphism(K, Y, ι) ∧ " +
			"    injective_on(K.carrier, ι) ∧ " +
			"    (∀c:complex. c ∈ nf_integers(E).carrier ⇒ ι(ρ(c)) = g(«lift»(c)))",
		Abbrev: Abbrev{
			{Name: "shiftPower", Text: "monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "lift", Text: "λz:complex. λi:num. COND(i = s, z * «shiftPower», &0)"},
			{Name: "next", Text: "batch_digit_ideal(E, P, N, j + 1)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, t, s, j *Expr[Nat],
		δ *Expr[Complex],
		K, Y *Expr[GroupOps[Nat]],
		ρ *Arrow[Complex, Nat],
		g *Arrow[Fun[Nat, Complex], Nat],
		host, prime, slot, position, integral, nonzero, order Fact,
		groupK, groupY, onto, residue, rangeG, quotient Fact,
	) {
		vectors := a.Have(
			"Every integral coefficient lifts into the domain of g",
			"∀c:complex. c ∈ nf_integers(E).carrier ⇒ «lift»(c) ∈ batch_vectors(E, N)",
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				in := b.Assume()
				b.Show(
					"The lift lies in level j, whose elements are integral batches",
					BySets(
						host,
						prime,
						slot,
						position,
						integral,
						nonzero,
						order,
						in,
						BatchDigitLift.At(E, P, N, t, s, j, δ, c),
						BatchDigitIdealDef.At(E, P, N, j)))
			}))
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
		lifted := a.Have(
			"The class of the lift is additive and has the same fibres as ρ",
			Statement{
				Binders: "∀c d:complex.",
				Hypotheses: []string{
					"c ∈ nf_integers(E).carrier",
					"d ∈ nf_integers(E).carrier",
				},
				Conclusion: "(g(«lift»(c)) = g(«lift»(d)) ⇔ ρ(c) = ρ(d)) ∧ " +
					"g(«lift»(c + d)) = Y.mul(g(«lift»(c)), g(«lift»(d)))",
			},
			Derive(func(b *Argument) {
				c := b.FixAs[Complex]("c")
				d := b.FixAs[Complex]("d")
				both := b.Assume()
				difference := b.Have(
					"The difference of the coefficients is integral",
					"c - d ∈ nf_integers(E).carrier",
					By(
						Normalized,
						host,
						both,
						number_field_places.HostComplexArithmetic.At(E),
						number_field_places.IntegersCommRing.At(E),
						comm_ring.SubIn.At(integers, c, d)))
				kernel := b.Have(
					"The lifted difference vanishes in the quotient exactly for equal residues",
					"«lift»(c - d) ∈ «next» ⇔ c - d ∈ P",
					By(
						host,
						prime,
						slot,
						position,
						integral,
						nonzero,
						order,
						difference,
						BatchDigitLift.At(E, P, N, t, s, j, δ, b.TermAs[Complex]("c - d"))))
				coordinates := b.Have(
					"Lifting commutes with subtraction and addition at each coordinate",
					"∀i:num. "+
						"    «lift»(c, i) - «lift»(d, i) = «lift»(c - d, i) ∧ "+
						"    «lift»(c, i) + «lift»(d, i) = «lift»(c + d, i)",
					Derive(func(a *Argument) {
						a.FixAs[Nat]("i")
						a.Cases(a.TermAs[Bool]("i = s"))
						a.When(
							"At degree s the coefficients share the factor δᵗ",
							func(b *Argument, here Fact) {
								b.Show(
									"Distribute the common factor",
									ByArith(here))
							})
						a.Otherwise(
							"At every other degree the lifts vanish",
							func(b *Argument, elsewhere Fact) {
								b.Show(
									"Both operations give zero",
									ByArith(elsewhere))
							})
					}))
				b.Show(
					"Apply the two quotient laws to the lifted difference and sum",
					By(
						both,
						vectors.At(c),
						vectors.At(d),
						residue.At(c, d),
						quotient.At(b.TermAs[Fun[Nat, Complex]]("«lift»(c)"), b.TermAs[Fun[Nat, Complex]]("«lift»(d)")),
						coordinates,
						kernel))
			}))
		ι, commute := a.ObtainAs[Fun[Nat, Nat]](
			"Constancy on each residue class gives a map on K",
			"∃ι:(num → num). ∀c:complex. c ∈ nf_integers(E).carrier ⇒ ι(ρ(c)) = g(«lift»(c))",
			By(
				lifted,
				functions.FactorsLeftGen.At(
					a.TermAs[Set[Complex]]("λz:complex. z ∈ nf_integers(E).carrier"),
					a.TermAs[Fun[Complex, Nat]]("λz:complex. g(«lift»(z))"), ρ)))
		a.Take(ι)
		values := a.Have(
			"Every element of K has a representative whose lift maps into Y",
			"∀x:num. x ∈ K.carrier ⇒ ι(x) ∈ Y.carrier",
			BySets(onto, commute, vectors, rangeG))
		embedding := a.Have(
			"The induced map preserves the group operation and separates elements of K",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"x ∈ K.carrier", "y ∈ K.carrier"},
				Conclusion: "ι(K.mul(x, y)) = Y.mul(ι(x), ι(y)) ∧ (ι(x) = ι(y) ⇒ x = y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				points := b.Assume()
				c, representsX := b.ObtainAs[Complex](
					"Choose a representative of x",
					"∃c:complex. c ∈ nf_integers(E).carrier ∧ ρ(c) = x",
					BySets(onto, points))
				d, representsY := b.ObtainAs[Complex](
					"Choose a representative of y",
					"∃d:complex. d ∈ nf_integers(E).carrier ∧ ρ(d) = y",
					BySets(onto, points))
				sum := b.Have(
					"The sum of the representatives is integral",
					"c + d ∈ nf_integers(E).carrier",
					By(
						Normalized,
						host,
						representsX,
						representsY,
						number_field_places.HostComplexArithmetic.At(E),
						number_field_places.IntegersCommRing.At(E),
						comm_ring.AddIn.At(integers, c, d)))
				b.Show(
					"Read the sum and the equality test on these representatives",
					By(
						representsX,
						representsY,
						sum,
						residue.At(c, d),
						lifted.At(c, d),
						commute.At(c),
						commute.At(d),
						commute.At(b.TermAs[Complex]("c + d"))))
			}))
		a.Show(
			"The induced homomorphism embeds K in Y and agrees with every lift",
			By(
				groupK,
				groupY,
				values,
				embedding,
				commute,
				group_homomorphism.GroupHomomorphism.At(K, Y, ι),
				functions.InjectiveOnDef.At(a.TermAs[Set[Nat]]("K.carrier"), ι)))
	}),
})}

// BatchDigitLeadingMap — on a group of codes from one digit level, τ
// factors through the embedding ι. The homomorphism π reads the residue
// of any coefficient representing that digit modulo the next level.
var BatchDigitLeadingMap = batchDigitLeadingMapThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLeadingMap",
	Key:  "prop_d2411c72a4e7e8b0",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N t s j:num. " +
			"∀δ:complex. " +
			"∀A K Y:group_ops(num). " +
			"∀ρ:(complex → num). " +
			"∀f g:((num → complex) → num). " +
			"∀τ ι:(num → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"j = t * N + s",
			"δ ∈ «O»",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"image(ρ, «O») ⊆ K.carrier",
			"A.carrier ⊆ image(f, «level»)",
			"group_homomorphism(A, Y, τ)",
			"group_homomorphism(K, Y, ι)",
			"injective_on(K.carrier, ι)",
			"∀v:(num → complex). v ∈ «level» ⇒ τ(f(v)) = g(v)",
			"∀c:complex. c ∈ «O» ⇒ ι(ρ(c)) = g(«lift»(c))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ∧ (λi:num. v(i) - w(i)) ∈ «next» ⇒ " +
				"    g(v) = g(w)",
		},
		Conclusion: "∃π:(num → num). " +
			"    group_homomorphism(A, K, π) ∧ " +
			"    (∀x:num. x ∈ A.carrier ⇒ τ(x) = ι(π(x))) ∧ " +
			"    (∀v:(num → complex). ∀c:complex. " +
			"        v ∈ «level» ∧ c ∈ «O» ∧ (λi:num. v(i) - «lift»(c)(i)) ∈ «next» ⇒ π(f(v)) = ρ(c))",
		Abbrev: Abbrev{
			{Name: "O", Text: "nf_integers(E).carrier"},
			{Name: "level", Text: "batch_digit_ideal(E, P, N, j)"},
			{Name: "next", Text: "batch_digit_ideal(E, P, N, j + 1)"},
			{Name: "lift", Text: "λc:complex. λi:num. COND(i = s, c * monoid_pow(complex_mul, &1, δ, t), &0)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, t, s, j *Expr[Nat],
			δ *Expr[Complex],
			layer Fact,
			A, K, Y *Expr[GroupOps[Nat]],
			ρ *Arrow[Complex, Nat],
			f, g *Arrow[Fun[Nat, Complex], Nat],
			τ, ι *Arrow[Nat, Nat],
			coefficients, presentation, projection, embedding, injective, project, liftValue, congruent Fact,
		) {
			vector := a.Have(
				"Every element of the level is a batch vector",
				"∀v:(num → complex). v ∈ «level» ⇒ v ∈ batch_vectors(E, N)",
				Simp(Fwd(BatchDigitIdealDef)),
				BySets())
			value := a.Have(
				"A representative and its single-slot lift have the same image in Y",
				Statement{
					Binders: "∀v:(num → complex). ∀c:complex.",
					Hypotheses: []string{
						"v ∈ «level»",
						"c ∈ «O»",
						"(λi:num. v(i) - «lift»(c, i)) ∈ «next»",
					},
					Conclusion: "τ(f(v)) = ι(ρ(c))",
				},
				Derive(func(a *Argument) {
					v := a.FixAs[Fun[Nat, Complex]]()
					c := a.FixAs[Complex]()
					represents := a.Assume()
					w := a.TermAs[Fun[Nat, Complex]]("«lift»(c)")
					a.Show(
						"The lift belongs to the level, so congruence applies to both vectors",
						By(
							layer,
							represents,
							BatchDigitLift.At(E, P, N, t, s, j, δ, c),
							vector.At(v),
							vector.At(w),
							project.At(v),
							congruent.At(v, w),
							liftValue.At(c)))
				}))
			inImage := a.Have(
				"Every element of A projects into the image of ι",
				"∀x:num. x ∈ A.carrier ⇒ τ(x) ∈ image(ι, K.carrier)",
				Derive(func(a *Argument) {
					a.FixAs[Nat]()
					inside := a.Assume()
					v, represents := a.ObtainAs[Fun[Nat, Complex]](
						"Choose a vector presenting x",
						"∃v:(num → complex). v ∈ «level» ∧ x = f(v)",
						BySets(presentation, inside))
					c, digit := a.ObtainAs[Complex](
						"Choose a coefficient representing its digit",
						"∃c:complex. c ∈ «O» ∧ (λi:num. v(i) - «lift»(c, i)) ∈ «next»",
						By(layer, represents, BatchDigitLayerRepresentatives.At(E, P, N, t, s, j, δ, v)))
					a.Show(
						"The residue of this coefficient is a preimage in K",
						BySets(represents, digit, value.At(v, c), coefficients))
				}))

			π, define := a.LetAs[Fun[Nat, Nat]]("π", "λx:num. inverse_on(K.carrier, ι, τ(x))")
			inK := a.Have(
				"The inverse takes values in K on this image",
				"∀x:num. x ∈ A.carrier ⇒ π(x) ∈ K.carrier",
				define.Rw(),
				By(inImage, functions.InverseOnIn))
			factor := a.Have(
				"Embedding the chosen preimage recovers the projection",
				"∀x:num. x ∈ A.carrier ⇒ τ(x) = ι(π(x))",
				define.Rw(),
				By(inImage, functions.InverseOnRight))
			groupA := group_homomorphism.Source.Read(projection)
			groupK := group_homomorphism.Source.Read(embedding)
			product := a.Have(
				"The factor preserves products",
				"∀x y:num. x ∈ A.carrier ∧ y ∈ A.carrier ⇒ π(A.mul(x, y)) = K.mul(π(x), π(y))",
				Derive(func(a *Argument) {
					x, y := a.FixAs[Nat](), a.FixAs[Nat]()
					inside := a.Assume()
					xy := a.TermAs[Nat]("A.mul(x, y)")
					u, v := a.TermAs[Nat]("π(x)"), a.TermAs[Nat]("π(y)")
					closed := group.MulIn.Read(groupA).AsFact().At(x, y)
					equal := a.Have(
						"Both sides map to the product of the projections in Y",
						"ι(π(A.mul(x, y))) = ι(K.mul(π(x), π(y)))",
						By(
							Normalized,
							inside,
							closed,
							inK.At(x),
							inK.At(y),
							factor.At(xy),
							factor.At(x),
							factor.At(y),
							group_homomorphism.MapMul.Read(projection).AsFact().At(x, y),
							group_homomorphism.MapMul.Read(embedding).AsFact().At(u, v)))
					a.Show(
						"Cancel ι on the two elements of K",
						By(
							inside,
							closed,
							inK.At(x),
							inK.At(y),
							inK.At(xy),
							group.MulIn.Read(groupK).AsFact().At(u, v),
							equal,
							injective,
							functions.InjectiveOnDef))
				}))
			a.Take(π)
			a.Show(
				"The homomorphism recovers every representative's coefficient in K",
				SplitConj(
					Case(
						"The factor is a homomorphism through which τ projects",
						By(groupA, groupK, inK, product, factor, group_homomorphism.GroupHomomorphism)),
					Case(
						"The inverse cancels ι on each residue",
						Derive(func(a *Argument) {
							v := a.FixAs[Fun[Nat, Complex]]()
							c := a.FixAs[Complex]()
							digit := a.Assume()
							a.Show(
								"The coefficient has residue in K and the prescribed image in Y",
								BySets(
									digit,
									coefficients,
									value.At(v, c),
									define,
									injective,
									functions.InverseOnLeft.At(a.TermAs[Set[Nat]]("K.carrier"), ι, ρ.Apply(c))))
						}))))
		}),
})}

// BatchDigitLayerMaps truncates a long quotient just after the chosen
// digit. On the image of that level, truncation factors through the
// residue group by reading the digit and embedding it in the short quotient.
var BatchDigitLayerMaps = batchDigitLayerMapsThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitLayerMaps",
	Key:  "prop_59e143c9205c8dbb",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N L j:num. " +
			"∀δ:complex. " +
			"∀X K:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀ρ:(complex → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"j < L",
			"δ ∈ «O»",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"X.carrier = image(f, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ∧ f(v) = f(w) ⇒ " +
				"    «diff»(v, w) ∈ batch_digit_ideal(E, P, N, L)",
			"«addition»(X, f)",
			"group_on(K)",
			"image(ρ, «O») = K.carrier",
			"∀c d:complex. c ∈ «O» ∧ d ∈ «O» ⇒ (ρ(c) = ρ(d) ⇔ c - d ∈ P) ∧ ρ(c + d) = K.mul(ρ(c), ρ(d))",
		},
		Conclusion: "∃Y:group_ops(num). ∃τ ι π:(num → num). " +
			"    abelian_group_on(Y) ∧ " +
			"    finite(Y.carrier) ∧ " +
			"    group_homomorphism(X, Y, τ) ∧ " +
			"    image(τ, X.carrier) = Y.carrier ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
			"        (τ(f(v)) = τ(f(w)) ⇔ «diff»(v, w) ∈ «next»)) ∧ " +
			"    group_homomorphism(K, Y, ι) ∧ " +
			"    injective_on(K.carrier, ι) ∧ " +
			"    group_homomorphism(«A», K, π) ∧ " +
			"    (∀x:num. x ∈ «H» ⇒ τ(x) = ι(π(x))) ∧ " +
			"    (∀v:(num → complex). ∀c:complex. " +
			"        v ∈ «level» ∧ c ∈ «O» ∧ «diff»(v, «lift»(c)) ∈ «next» ⇒ π(f(v)) = ρ(c))",
		Abbrev: Abbrev{
			{Name: "O", Text: "nf_integers(E).carrier"},
			{Name: "level", Text: "batch_digit_ideal(E, P, N, j)"},
			{Name: "next", Text: "batch_digit_ideal(E, P, N, j + 1)"},
			{Name: "H", Text: "image(f, «level»)"},
			{Name: "A", Text: "restrict_group(X, «H»)"},
			{Name: "lift", Text: "λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "diff", Text: "λu z:(num → complex). λi:num. u(i) - z(i)"},
			{Name: "addition", Text: "λZ:group_ops(num). λh:((num → complex) → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    h(λi:num. v(i) + w(i)) = Z.mul(h(v), h(w))"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, L, j *Expr[Nat],
			δ *Expr[Complex],
			X, K *Expr[GroupOps[Nat]],
			f *Arrow[Fun[Nat, Complex], Nat],
			ρ *Arrow[Complex, Nat],
			host, prime, width, below, integral, nonzero, order Fact,
			abelian, finite, rangeX, separated, additive Fact,
			groupK, rangeK, residues Fact,
		) {
			length := a.TermAs[Nat]("j + 1")
			Y, g, _, short := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Complex], Nat], Fun2[Nat, Nat, Nat]](
				GroupPremises(
					host, prime, width, integral, nonzero, order, BatchDigitQuotient.At(E, P, N, length, δ)),
				"Y", "g", "β")
			quotient := a.Conjuncts(
				short,
				"Y is abelian",
				"Y is finite",
				"Every element of Y has a representative",
				"Equal short codes are exactly those congruent modulo the next level",
				"Short codes preserve addition",
				"The induced product is biadditive",
				"Short codes preserve the batch product")
			abelianY, finiteY, rangeY, kernel, addY :=
				quotient[0], quotient[1], quotient[2], quotient[3], quotient[4]
			fits := a.Have(
				"The chosen digit fits in the long quotient",
				"j + 1 ≤ L",
				ByArith(below))
			congruent := a.Have(
				"Changing a representative by the next ideal preserves its short code",
				Statement{
					Binders:    "∀v w:(num → complex).",
					Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)", "«diff»(v, w) ∈ «next»"},
					Conclusion: "g(v) = g(w)",
				},
				By(kernel))
			groupY := abelian_group.GroupOn.Read(abelianY)
			τ, truncation := a.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(
					host,
					fits,
					abelian_group.GroupOn.Read(abelian),
					groupY,
					rangeX,
					rangeY,
					separated,
					congruent,
					additive,
					addY,
					BatchDigitTruncation.At(E, P, N, L, length, X, Y, f, g)), "τ")
			projection := a.Conjuncts(
				truncation,
				"Truncation is a homomorphism",
				"Truncation sends each long code to its short code",
				"Every short code is attained")
			hom, truncate, onto := projection[0], projection[1], projection[2]

			t, s := a.TermAs[Nat]("div(j, N)"), a.TermAs[Nat]("rem(j, N)")
			position := a.Conjuncts(
				GroupPremises(width, nat_div_mod.Division.At(j, N)),
				"The digit follows t complete blocks and s places",
				"The place is within a block")
			intoY := a.Have(
				"Each short code belongs to Y",
				"image(g, batch_vectors(E, N)) ⊆ Y.carrier",
				BySets(rangeY))
			coding := a.Have(
				"Short codes classify the next quotient additively",
				Statement{
					Binders:    "∀v w:(num → complex).",
					Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
					Conclusion: "(g(v) = g(w) ⇔ «diff»(v, w) ∈ «next») ∧ g(λi:num. v(i) + w(i)) = Y.mul(g(v), g(w))",
				},
				By(kernel, addY))
			ι, embedding := a.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(host, prime, position[1], position[0], integral, nonzero, order,
					groupK, groupY, rangeK, residues, intoY, coding,
					BatchDigitLayerEmbedding.At(E, P, N, t, s, j, δ, K, Y, ρ, g)), "ι")
			lift := a.Conjuncts(
				embedding,
				"The lift of a residue is additive",
				"Distinct residues give distinct short codes",
				"The embedding sends a residue to the code of its lift")

			A := a.TermAs[GroupOps[Nat]]("«A»")
			inclusion := a.TermAs[Fun[Nat, Nat]]("λz:num. z")
			intoX := a.Have(
				"Each long code belongs to X",
				"image(f, batch_vectors(E, N)) ⊆ X.carrier",
				BySets(rangeX))
			subgroup := a.Conjuncts(
				GroupPremises(host, abelian, finite, intoX, additive, BatchDigitSubgroup.At(E, P, N, j, X, f)),
				"The codes at the chosen level form a subgroup",
				"The subgroup inherits commutativity",
				"The subgroup is finite",
				"Inclusion in X preserves the group operation")
			restricted := a.Have(
				"Compose the inclusion with truncation to restrict it to the subgroup",
				"group_homomorphism(«A», Y, τ)",
				By(
					subgroup[3],
					hom,
					group_homomorphism.ComposeHom.At(A, X, inclusion, Y, τ),
					functions.ComposeApply.At(τ, inclusion)))
			intoK := a.Have(
				"Every residue belongs to K",
				"image(ρ, «O») ⊆ K.carrier",
				BySets(rangeK))
			onLevel := a.Have(
				"Truncation agrees with the short code on the chosen ideal",
				"∀v:(num → complex). v ∈ «level» ⇒ τ(f(v)) = g(v)",
				Simp(Fwd(BatchDigitIdealDef)),
				BySets(truncate))
			carrier := a.Have(
				"Every element of the subgroup has a representative in the ideal",
				"«A».carrier ⊆ «H»",
				Simp(Fwd(group.RestrictGroupDef), Fwd(group.GroupCarrierDef)),
				BySets())
			π, leading := a.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(host, prime, position[1], position[0], integral, nonzero, order, intoK, carrier,
					restricted, lift[0], lift[1], lift[2], onLevel, congruent,
					BatchDigitLeadingMap.At(E, P, N, t, s, j, δ, A, K, Y, ρ, f, g, τ, ι)), "π")

			criterion := a.Have(
				"Two truncated codes agree exactly when their representatives agree modulo the next level",
				Statement{
					Binders:    "∀v w:(num → complex).",
					Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
					Conclusion: "τ(f(v)) = τ(f(w)) ⇔ «diff»(v, w) ∈ «next»",
				},
				By(truncate, kernel))
			a.Take(Y)
			a.Take(τ)
			a.Take(ι)
			a.Take(π)
			a.Show(
				"On this subgroup the truncation factors through the residue of the leading coefficient",
				By(abelianY, finiteY, hom, onto, criterion, lift[0], lift[1], leading))
		}),
})}
