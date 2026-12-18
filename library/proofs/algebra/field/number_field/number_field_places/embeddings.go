// embeddings.go — the complex embeddings of a host: they fix the rationals,
// they are the separable embeddings over the rational image extending the
// identity, there are as many as the degree, and they sum to the trace.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// EmbeddingsFixRationals — a ring homomorphism from a host into ℂ fixes every
// element of the rational image: the points it fixes form a subfield, which
// holds the integers since the homomorphism and the inclusion agree on them,
// and so holds their field of fractions.
var EmbeddingsFixRationals = embeddingsFixRationalsThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingsFixRationals",
	Key:  "prop_6ce82b18a3a1b1ae",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_homomorphism(field_ring(K), field_ring(complex_field_ops), u)",
			"x ∈ rational_image(K)",
		},
		Conclusion: "u(x) = x",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		given Fact,
	) {
		rationalSubfield := a.Have(
			"the rational image is a subfield of the host, in characteristic zero",
			"field_on(K) ∧ characteristic_zero(field_ring(K)) ∧ subfield(K, rational_image(K))",
			By(given, NfHostDef.At(K), HostRationalExtension.At(K)),
		)
		inclusion := a.Have(
			"the inclusion of the host into ℂ is a ring homomorphism",
			"ring_homomorphism(field_ring(K), field_ring(complex_field_ops), λx:complex. x)",
			By(given, HostInclusion.At(K)),
		)
		fixedSubfield := a.Have(
			"the points where u agrees with the inclusion form a subfield",
			"subfield(K, {x:complex | x ∈ K.carrier ∧ u(x) = x})",
			By(
				given,
				rationalSubfield,
				inclusion,
				complex_field.FieldOn,
				At(
					ring_homomorphism.FieldMapEqualizerSubfield.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
					K,
					a.TermAs[FieldOps[Complex]]("complex_field_ops"),
					u,
					a.TermAs[Fun[Complex, Complex]]("λx:complex. x"))),
		)
		fixesIntegers := a.Have(
			"a ring homomorphism carries the integer map to the integer map, so u fixes every integer",
			"∀z:int. u(integer_map(field_ring(K), z)) = integer_map(field_ring(K), z)",
			By(
				Normalized,
				given,
				inclusion,
				At(
					characteristic_zero.IntegerMapNatural.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
					a.Term("field_ring(K)"),
					a.Term("field_ring(complex_field_ops)"),
					u),
				At(
					characteristic_zero.IntegerMapNatural.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
					a.Term("field_ring(K)"),
					a.Term("field_ring(complex_field_ops)"),
					a.TermAs[Fun[Complex, Complex]]("λx:complex. x"))),
		)
		holdsIntegers := a.Have(
			"so the fixed subfield holds the integer image",
			"integer_image(field_ring(K)) ⊆ {x:complex | x ∈ K.carrier ∧ u(x) = x}",
			BySets(
				fixesIntegers,
				rationalSubfield,
				At(characteristic_zero.IntegerImageDef.Inst[Complex](), a.Term("field_ring(K)")),
				At(field.RingOn.Inst[Complex](), K),
				At(characteristic_zero.IntegerMapInCarrier.Inst[Complex](), a.Term("field_ring(K)")),
			),
		)
		fractions := a.Have(
			"the rational image is the field of fractions of the integer image",
			"fraction_field_carrier(restrict_ring(field_ring(K), rational_image(K)), "+
				"    integer_image(field_ring(K)))",
			By(rationalSubfield, At(int_lattice.IntegerRationalImagesStructure.Inst[Complex](), K)),
		)
		holdsRationals := a.Have(
			"a subfield holding the integers holds their fractions",
			"rational_image(K) ⊆ {x:complex | x ∈ K.carrier ∧ u(x) = x}",
			By(
				fractions,
				fixedSubfield,
				holdsIntegers,
				rationalSubfield,
				At(
					field.FractionFieldInSubfield.Inst[Complex](),
					K,
					a.TermAs[Set[Complex]]("rational_image(K)"),
					a.TermAs[Set[Complex]]("{x:complex | x ∈ K.carrier ∧ u(x) = x}"),
					a.TermAs[Set[Complex]]("integer_image(field_ring(K))")),
			),
		)
		a.Show(
			"so u fixes every rational scalar",
			BySets(holdsRationals))
	}),
})}

// NormalizedEmbeddings — the embeddings of a host are its separable embeddings
// into ℂ over the rational image extending the identity: both are the ring
// homomorphisms into ℂ, the second fixing the rationals, which every ring
// homomorphism does.
var NormalizedEmbeddings = normalizedEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "NormalizedEmbeddings",
	Key:  "prop_77c108971d4ed75e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "nf_embeddings(K) = " +
			"separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			fixesRationals := a.Have(
				"every ring homomorphism into ℂ fixes the rational image",
				"∀u:(complex → complex). "+
					"    ring_homomorphism(field_ring(K), field_ring(complex_field_ops), u) ⇒ "+
					"    ∀x:complex. x ∈ rational_image(K) ⇒ u(x) = x",
				Cite(EmbeddingsFixRationals),
			)
			complexZero := a.Have(
				"the zero of the complex field is 0",
				"complex_field_ops.zero = complex_of_real(&0)",
				Simp(Fwd(complex_field.ComplexFieldOpsDef), Fwd(field.FieldZeroDef)),
				Basic(),
			)
			sameMembers := a.Have(
				"a map is an embedding exactly when it is such a separable embedding",
				"∀u:(complex → complex). "+
					"    u ∈ nf_embeddings(K) ⇔ "+
					"    u ∈ separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)",
				Derive(func(c *Argument) {
					u := c.FixAs[Fun[Complex, Complex]]("u")
					c.Show(
						"unfold both sets of embeddings",
						Simp(Fwd(NfEmbeddingsDef), Fwd(separable_trace_norm.SeparableEmbeddingsDef)),
						BySets(fixesRationals.At(u), complexZero, complex_field.ComplexFieldRing))
				}),
			)
			a.Show(
				"sets with the same members are equal",
				By(
					sameMembers,
					At(
						set_basic.Extension.Inst[Fun[Complex, Complex]](),
						a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)"),
						a.TermAs[Set[Fun[Complex, Complex]]](
							"separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)")),
				))
		}),
})}

// RationalImageInclusion — the inclusion of the rational image of a host into
// ℂ is a ring homomorphism: restrict the inclusion of the host to the subring.
var RationalImageInclusion = rationalImageInclusionThm{family.Add(registry.ProofEntry{
	Name: "RationalImageInclusion",
	Key:  "prop_de7e3ccbb7475e01",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "ring_homomorphism(restrict_ring(field_ring(K), rational_image(K)), " +
			"    field_ring(complex_field_ops), " +
			"    λx:complex. x)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			subring := a.Have(
				"the rational image is a subfield, hence a subring, of the host",
				"subring(field_ring(K), rational_image(K))",
				By(
					host,
					NfHostDef.At(K),
					HostRationalExtension.At(K),
					At(field.SubfieldSubring.Inst[Complex](), K, a.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			a.Show(
				"a ring homomorphism restricts to a subring",
				By(
					subring,
					host,
					HostInclusion.At(K),
					At(
						ring_homomorphism.RingHomRestrictSource.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("field_ring(K)"),
						a.Term("field_ring(complex_field_ops)"),
						a.TermAs[Fun[Complex, Complex]]("λx:complex. x"),
						a.TermAs[Set[Complex]]("rational_image(K)"))))
		}),
})}

// EmbeddingCount — a host of degree d has exactly d complex embeddings: they
// are the extensions of the inclusion of the rational image to the
// algebraically closed ℂ, and a finite extension in characteristic zero has as
// many as its degree.
var EmbeddingCount = embeddingCountThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingCount",
	Key:  "prop_c62b3d75ece81074",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "finite(nf_embeddings(K)) ∧ card(nf_embeddings(K)) = nf_degree(K)",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			closed := a.Have(
				"ℂ is algebraically closed",
				"algebraically_closed_field_on(complex_field_ops)",
				By(
					complex_field.FieldOn,
					complex_polynomial.AlgebraicallyClosed,
					At(
						algebraic_closure.AlgebraicallyClosedFieldOnIff.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"))),
			)
			extensions := a.Have(
				"the inclusion of the rational image has as many extensions to the host as its degree",
				"finite(separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)) ∧ "+
					"card(separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)) = "+
					"extension_degree(K, rational_image(K), K.carrier)",
				By(
					closed,
					host,
					NfHostDef.At(K),
					HostRationalExtension.At(K),
					RationalImageInclusion.At(K),
					At(
						separable_trace_norm.EmbeddingFibres.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						K,
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(K)"),
						a.TermAs[Fun[Complex, Complex]]("λx:complex. x")),
				),
			)
			a.Show(
				"those extensions are the embeddings, and that degree is the degree of the host",
				By(Normalized, host, NormalizedEmbeddings.At(K), extensions, At(NfDegreeDef.Inst[Complex](), K)))
		}),
})}

// TraceEmbeddingSum — the trace of a host element over the rationals is the sum
// of its images under the embeddings: the trace formula for separable
// embeddings, at the inclusion of the rational image into ℂ.
var TraceEmbeddingSum = traceEmbeddingSumThm{family.Add(registry.ProofEntry{
	Name: "TraceEmbeddingSum",
	Key:  "prop_21667c754e631d6f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
		},
		Conclusion: "field_trace(K, rational_image(K), x) = " +
			"module_sum(complex_add, &0, nf_embeddings(K), λu:(complex → complex). u(x))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], given Fact) {
			closed := a.Have(
				"ℂ is algebraically closed",
				"algebraically_closed_field_on(complex_field_ops)",
				By(
					complex_field.FieldOn,
					complex_polynomial.AlgebraicallyClosed,
					At(
						algebraic_closure.AlgebraicallyClosedFieldOnIff.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"))),
			)
			traceSum := a.Have(
				"the trace is the sum of the images under the extensions of the inclusion",
				"field_trace(K, rational_image(K), x) = "+
					"module_sum(complex_field_ops.add, "+
					"    complex_field_ops.zero, "+
					"    separable_embeddings(K, complex_field_ops, rational_image(K), λz:complex. z), "+
					"    λf:(complex → complex). f(x))",
				By(
					given,
					NfHostDef.At(K),
					HostRationalExtension.At(K),
					closed,
					RationalImageInclusion.At(K),
					At(
						separable_trace_norm.TraceNormEmbeddings.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						K,
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(K)"),
						a.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
						x)),
			)
			complexSum := a.Have(
				"the complex field adds as ℂ does, from 0",
				"complex_field_ops.add = complex_add ∧ complex_field_ops.zero = complex_of_real(&0)",
				Simp(Fwd(complex_field.ComplexFieldOpsDef), Fwd(field.FieldAddDef), Fwd(field.FieldZeroDef)),
				Basic(),
			)
			a.Show(
				"those extensions are the embeddings",
				By(Normalized, given, traceSum, complexSum, NormalizedEmbeddings.At(K)))
		}),
})}

// EmbeddingsFixIntegers — an embedding of a host is a ring homomorphism into ℂ
// fixing every integer, each integer lying in the rational image.
var EmbeddingsFixIntegers = embeddingsFixIntegersThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingsFixIntegers",
	Key:  "prop_f8d60025b011a417",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
		},
		Conclusion: "ring_homomorphism(field_ring(K), complex_ring, u) ∧ " +
			"(∀z:int. " +
			"    complex_of_real(real_of_int(z)) ∈ rational_image(K) ∧ u(&real_of_int(z)) = &real_of_int(z))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex], given Fact) {
			homomorphism := a.Have(
				"an embedding is a ring homomorphism into ℂ",
				"ring_homomorphism(field_ring(K), complex_ring, u)",
				BySets(given, At(NfEmbeddingsDef.Inst[Complex](), K)),
			)
			fixesIntegers := a.Have(
				"each integer is a rational scalar, which u fixes",
				"∀z:int. "+
					"    complex_of_real(real_of_int(z)) ∈ rational_image(K) ∧ "+
					"    u(complex_of_real(real_of_int(z))) = complex_of_real(real_of_int(z))",
				Derive(func(c *Argument) {
					z := c.FixAs[Int]("z")
					numberField := c.Have(
						"a host is a number field",
						"number_field(K) ∧ field_on(K)",
						By(given, NfHostDef.At(K), At(number_field.NumberFieldDef.Inst[Complex](), K)),
					)
					inIntegerImage := c.Have(
						"z is in the integer image of the host",
						"integer_map(field_ring(K), z) ∈ integer_image(field_ring(K))",
						BySets(At(characteristic_zero.IntegerImageDef.Inst[Complex](), c.Term("field_ring(K)"))),
					)
					rational := c.Have(
						"the integer image lies in the rational image, and the host's integer z is the complex z",
						"complex_of_real(real_of_int(z)) ∈ rational_image(K)",
						BySets(
							numberField,
							given,
							inIntegerImage,
							HostIntegerMap.At(K, z),
							At(number_field.NumberFieldScalars.Inst[Complex](), K)),
					)
					c.Show(
						"a ring homomorphism into ℂ fixes the rational image",
						By(
							rational,
							homomorphism,
							given,
							EmbeddingsFixRationals.At(K, u, c.TermAs[Complex]("complex_of_real(real_of_int(z))")),
							complex_field.ComplexFieldRing,
						))
				}),
			)
			a.Show(
				"both parts are shown",
				By(fixesIntegers, homomorphism))
		}),
})}

// ConjugateEmbedding — the complex conjugate of an embedding is an
// embedding: conjugation is additive and multiplicative and fixes 1 and
// 0, so composing with it keeps a ring homomorphism into ℂ that vanishes
// off the field.
var ConjugateEmbedding = conjugateEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "ConjugateEmbedding",
	Key:  "prop_2c89dbe502a9714a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). ∀u:(A → complex).",
		Hypotheses: []string{
			"u ∈ nf_embeddings(F)",
		},
		Conclusion: "(λx:A. conj(u(x))) ∈ nf_embeddings(F)",
	}, func(a *Argument, F *Expr[FieldOps[A]], u *Arrow[A, Complex], embedding Fact) {
		homomorphism := a.Simplified(
			embedding,
			Fwd(NfEmbeddingsDef),
			Fwd(ring_homomorphism.RingHomomorphism))
		a.Show(
			"conjugation keeps sums, products, one and zero",
			Simp(Fwd(NfEmbeddingsDef), Fwd(ring_homomorphism.RingHomomorphism)),
			BySets(homomorphism, complex_field.ConjAdd, complex_field.ConjMul, complex_field.ConjOfReal))
	}),
})}

// EmbeddingMultiplicative — an embedding of a host into ℂ carries a product of
// two elements of the host to the product of their images: it is a ring
// homomorphism, and the host multiplies as ℂ does.
var EmbeddingMultiplicative = embeddingMultiplicativeThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingMultiplicative",
	Key:  "prop_15c8373fd944eb1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"y ∈ K.carrier",
		},
		Conclusion: "u(x * y) = u(x) * u(y)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x, y *Expr[Complex],
		host, embedding, xIn, yIn Fact,
	) {
		hom := a.Have(
			"an embedding is a ring homomorphism from K into ℂ",
			"ring_homomorphism(field_ring(K), complex_ring, u)",
			BySets(embedding, NfEmbeddingsDef))
		a.Show(
			"a ring homomorphism keeps products, and K multiplies as ℂ does",
			By(
				Normalized,
				hom,
				xIn,
				yIn,
				host,
				HostComplexOperations.At(K),
				ring_homomorphism.MapMul.Read(hom).AsFact().At(x, y)))
	}),
})}

// EmbeddingMultiplicativeLaws — an embedding of a host into ℂ keeps 1,
// products and powers on K: it is a ring homomorphism, it keeps products
// (EmbeddingMultiplicative), and the host computes as ℂ does.
var EmbeddingMultiplicativeLaws = embeddingMultiplicativeLawsThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingMultiplicativeLaws",
	Key:  "prop_115ca0195ab207bf",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
		},
		Conclusion: "u(&1) = &1 ∧ " +
			"(∀x y:complex. x ∈ K.carrier ∧ y ∈ K.carrier ⇒ u(x * y) = u(x) * u(y)) ∧ " +
			"(∀x:complex. ∀n:num. " +
			"    x ∈ K.carrier ⇒ u(monoid_pow(complex_mul, &1, x, n)) = monoid_pow(complex_mul, &1, u(x), n))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex], host, embedding Fact) {
		hom := a.Have(
			"an embedding is a ring homomorphism from K into ℂ",
			"ring_homomorphism(field_ring(K), complex_ring, u)",
			BySets(embedding, NfEmbeddingsDef))
		one := a.Have(
			"it keeps 1, the 1 of K being that of ℂ",
			"u(&1) = &1",
			By(
				host,
				field.FieldRingDef,
				complex_field.ComplexRingDef,
				HostOperations,
				ring_homomorphism.MapOne.Read(hom)))
		products := a.Have(
			"it keeps products",
			"∀x y:complex. x ∈ K.carrier ∧ y ∈ K.carrier ⇒ u(x * y) = u(x) * u(y)",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				y := b.FixAs[Complex]("y")
				inField := b.Conjuncts(
					b.Assume(),
					"x lies in K",
					"y lies in K")
				b.Show(
					"an embedding keeps a product of two elements of K",
					By(host, embedding, inField[0], inField[1], EmbeddingMultiplicative.At(K, u, x, y)))
			}))
		powers := a.Have(
			"and powers, K multiplying as ℂ does",
			Statement{
				Binders:    "∀x:complex. ∀n:num.",
				Hypotheses: []string{"x ∈ K.carrier"},
				Conclusion: "u(monoid_pow(complex_mul, &1, x, n)) = monoid_pow(complex_mul, &1, u(x), n)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				n := b.FixAs[Nat]("n")
				inField := b.Assume()
				b.Show(
					"a ring homomorphism keeps powers",
					By(
						host,
						inField,
						hom,
						At(ring_homomorphism.RingMapPower.Read(hom), n, x),
						field.FieldRingDef,
						complex_field.ComplexRingDef,
						HostOperations))
			}))
		a.Show(
			"all three",
			By(one, products, powers))
	}),
})}
