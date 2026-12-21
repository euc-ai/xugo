// embeddings.go — the complex embeddings of a host: they fix the rationals,
// they are the separable embeddings over the rational image extending the
// identity, there are as many as the degree, they sum to the trace and
// multiply to the norm, and at a nonzero element their logarithms add over
// products and sum to the logarithm of the norm of its principal ideal.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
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
			By(given, NfHostDef.At(K), number_field.NumberFieldFiniteOverRationals.At(K)),
		)
		inclusion := GroupPremises(given, HostInclusion.At(K))
		fixedSubfield := a.Have(
			"the points where u agrees with the inclusion form a subfield",
			"subfield(K, {x:complex | x ∈ K.carrier ∧ u(x) = x})",
			By(
				rationalSubfield,
				inclusion,
				complex_field.FieldOn,
				ring_homomorphism.FieldMapEqualizerSubfield.At(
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
				characteristic_zero.IntegerImageDef.At(a.TermAs[RingOps[Complex]]("field_ring(K)")),
				field.RingOn.At(K),
				At(characteristic_zero.IntegerMapInCarrier.Inst[Complex](), a.Term("field_ring(K)")),
			),
		)
		holdsRationals := a.Have(
			"the rational image is the field of fractions of the integers, "+
				"and a subfield holding the integers holds their fractions",
			"rational_image(K) ⊆ {x:complex | x ∈ K.carrier ∧ u(x) = x}",
			By(
				int_lattice.IntegerRationalImagesStructure.At(K),
				fixedSubfield,
				holdsIntegers,
				rationalSubfield,
				field.FractionFieldInSubfield.At(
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
					set_basic.Extension.At(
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
					number_field.NumberFieldFiniteOverRationals.At(K),
					field.SubfieldSubring.At(K, a.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			a.Show(
				"a ring homomorphism restricts to a subring",
				By(
					subring,
					host,
					HostInclusion.At(K),
					ring_homomorphism.RingHomRestrictSource.At(
						a.TermAs[RingOps[Complex]]("field_ring(K)"),
						a.TermAs[RingOps[Complex]]("field_ring(complex_field_ops)"),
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
			extensions := a.Have(
				"the inclusion of the rational image has as many extensions to the host as its degree",
				"finite(separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)) ∧ "+
					"card(separable_embeddings(K, complex_field_ops, rational_image(K), λx:complex. x)) = "+
					"extension_degree(K, rational_image(K), K.carrier)",
				By(
					complex_polynomial.ComplexAlgebraicallyClosedFieldOn,
					host,
					NfHostDef.At(K),
					number_field.NumberFieldFiniteOverRationals.At(K),
					RationalImageInclusion.At(K),
					separable_trace_norm.EmbeddingFibres.At(
						K,
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("rational_image(K)"),
						a.TermAs[Fun[Complex, Complex]]("λx:complex. x")),
				),
			)
			a.Show(
				"those extensions are the embeddings, and that degree is the degree of the host",
				By(Normalized, host, NormalizedEmbeddings.At(K), extensions, NfDegreeDef.At(K)))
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
					number_field.NumberFieldFiniteOverRationals.At(K),
					complex_polynomial.ComplexAlgebraicallyClosedFieldOn,
					RationalImageInclusion.At(K),
					separable_trace_norm.TraceNormEmbeddings.At(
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

// NormOverEmbeddings — the norm of a host element over the rationals is the
// product of its images under the embeddings: the norm formula for separable
// embeddings, at the inclusion of the rational image into the algebraically
// closed ℂ, and the embeddings are finitely many.
var NormOverEmbeddings = normOverEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "NormOverEmbeddings",
	Key:  "prop_f62742f238cff2d8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ K.carrier",
		},
		Conclusion: "field_norm(field_ring(K), rational_image(K), x) = Π_{u∈nf_embeddings(K)} u(x)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, xInK Fact) {
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		overEmbeddings := a.Have(
			"the norm is the product of the images under the extensions of "+
				"the inclusion of the rational image, which are the embeddings",
			"field_norm(field_ring(K), rational_image(K), x) = "+
				"module_sum(complex_mul, &1, nf_embeddings(K), λu:(complex → complex). u(x))",
			By(
				Normalized,
				host,
				xInK,
				NfHostDef.At(K),
				number_field.NumberFieldFiniteOverRationals.At(K),
				complex_polynomial.ComplexAlgebraicallyClosedFieldOn,
				RationalImageInclusion.At(K),
				separable_trace_norm.TraceNormEmbeddings.At(
					K,
					a.TermAs[FieldOps[Complex]]("complex_field_ops"),
					a.TermAs[Set[Complex]]("rational_image(K)"),
					a.TermAs[Fun[Complex, Complex]]("λz:complex. z"),
					x),
				complex_field.ComplexFieldOpsDef,
				NormalizedEmbeddings.At(K)))
		a.Show(
			"there are finitely many embeddings, so the fold of the images is their product",
			By(
				host,
				overEmbeddings,
				EmbeddingCount.At(K),
				complex_field.ComplexProductModuleSum.At(
					a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)"),
					embeddings)))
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
			"    complex_of_real(real_of_int(z)) ∈ rational_image(K) ∧ " +
			"    u(complex_of_real(real_of_int(z))) = complex_of_real(real_of_int(z)))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], u *Arrow[Complex, Complex], given Fact) {
			homomorphism := a.Have(
				"an embedding is a ring homomorphism into ℂ",
				"ring_homomorphism(field_ring(K), complex_ring, u)",
				BySets(given, NfEmbeddingsDef.At(K)),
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
						By(given, NfHostDef.At(K), number_field.NumberFieldDef.At(K)),
					)
					rational := c.Have(
						"the integer image lies in the rational image, and the host's integer z is the complex z",
						"complex_of_real(real_of_int(z)) ∈ rational_image(K)",
						BySets(
							numberField,
							given,
							characteristic_zero.IntegerImageDef.At(c.TermAs[RingOps[Complex]]("field_ring(K)")),
							HostIntegerMap.At(K, z),
							number_field.NumberFieldScalars.At(K)),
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
				HostOperations.At(K),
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

// EmbeddingAbsPositive — an embedding of the host field into ℂ does not vanish
// at a nonzero element: a homomorphism of fields is injective.
var EmbeddingAbsPositive = embeddingAbsPositiveThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingAbsPositive",
	Key:  "prop_567558efbdf9e366",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "&0 < |u(x)|",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x *Expr[Complex],
		host, embedding, inK, nonzero Fact,
	) {
		fieldRing := a.Have(
			"a host is a field, and its field ring computes as ℂ does",
			"field_on(K) ∧ field_ring(K).carrier = K.carrier ∧ field_ring(K).zero = &0",
			By(host, NfHostDef.At(K), number_field.NumberFieldDef.At(K), HostRingOperations.At(K)),
		)
		hom := a.Have(
			"an embedding is a homomorphism to the complex field",
			"ring_homomorphism(field_ring(K), field_ring(complex_field_ops), u)",
			BySets(embedding, NfEmbeddingsDef.At(K), complex_field.ComplexFieldRing),
		)
		target := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		injective := a.Have(
			"a field homomorphism is injective",
			"injective_on(K.carrier, u)",
			By(
				fieldRing,
				hom,
				complex_field.FieldOn,
				ring_homomorphism.FieldHomomorphismInjective.At(K, target, u)),
		)
		imageNonzero := a.Have(
			"so it sends a nonzero element to a nonzero complex number",
			"u(x) ≠ &0",
			By(
				Normalized,
				inK,
				nonzero,
				fieldRing,
				hom,
				injective,
				complex_field.ComplexFieldRing,
				complex_field.ComplexRingDef,
				ring_homomorphism.ZeroIffImageZero.At(
					a.TermAs[RingOps[Complex]]("field_ring(K)"),
					a.TermAs[RingOps[Complex]]("field_ring(complex_field_ops)"),
					u,
					x)),
		)
		a.Show(
			"whose modulus is positive",
			By(imageNonzero, complex_abs.AbsPosIffNonzero.At(u.Apply(x))))
	}),
})}

// EmbeddingLogMul — at an embedding u, log|u(·)| turns a product of nonzero
// elements of the host field into a sum: u is multiplicative, and so are the
// absolute value and, on positive reals, the logarithm.
var EmbeddingLogMul = embeddingLogMulThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingLogMul",
	Key:  "prop_4fed6b0c39d338c9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀u:(complex → complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"u ∈ nf_embeddings(K)",
			"x ∈ K.carrier",
			"x ≠ &0",
			"y ∈ K.carrier",
			"y ≠ &0",
		},
		Conclusion: "log(|u(x * y)|) = log(|u(x)|) + log(|u(y)|)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		u *Arrow[Complex, Complex],
		x, y *Expr[Complex],
		host, embedding, xInK, xNonzero, yInK, yNonzero Fact,
	) {
		a.Show(
			"u(xy) = u(x) u(y), and |u(x) u(y)| = |u(x)| |u(y)|, both positive",
			By(
				EmbeddingMultiplicative.At(K, u, x, y),
				complex_abs.AbsMul.At(u.Apply(x), u.Apply(y)),
				EmbeddingAbsPositive.At(K, u, x),
				EmbeddingAbsPositive.At(K, u, y),
				host,
				embedding,
				xInK,
				xNonzero,
				yInK,
				yNonzero,
				real_exp_log.LogMul.At(a.TermAs[Real]("|u(x)|"), a.TermAs[Real]("|u(y)|"))))
	}),
})}

// PrincipalNormLogOverEmbeddings — the logarithm of the norm of the principal
// ideal x𝒪 of a nonzero algebraic integer x is the sum of log|u(x)| over the
// embeddings: the index of x𝒪 is the absolute value of the rational norm of x,
// the product of the images of x, and these are nonzero, so the logarithm turns
// the product into a sum.
var PrincipalNormLogOverEmbeddings = principalNormLogOverEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "PrincipalNormLogOverEmbeddings",
	Key:  "prop_63c3272f38cb8eed",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ &0",
		},
		Conclusion: "log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»)))) = " +
			"Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "O", Text: "nf_integers(K).carrier"},
			{Name: "absoluteNorm", Text: "field_norm(field_ring(K), rational_image(K), x)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, inIntegers, nonzero Fact) {
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		image := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)")
		absImage := a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |u(x)|")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		integers := a.Have(
			"The designated carrier is the ring of algebraic integers",
			"«O» = ring_of_integers(field_ring(K))",
			By(IntegerRingProjections.At(K)),
		)
		integral := a.Have(
			"The generator is integral",
			"x ∈ ring_of_integers(field_ring(K))",
			By(integers, inIntegers),
		)
		index := a.Have(
			"the norm of x𝒪 is the absolute value of the rational norm of x",
			"real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»))) = "+
				"|rational_value(K, «absoluteNorm»)|",
			By(
				host,
				numberField,
				integral,
				nonzero,
				HostOperations.At(K),
				integers,
				ideal_norm.PrincipalIdealIndexAbsNorm.Read(fieldK).At(x)))
		z, integer := a.ObtainAs[Int](
			"the norm of an algebraic integer is an integer",
			"∃z:int. «absoluteNorm» = integer_map(field_ring(K), z)",
			BySets(
				numberField,
				integral,
				characteristic_zero.IntegerImageDef,
				ring_of_integers.IntegralNormInInt.Read(fieldK).At(x)))
		characteristic := a.Have(
			"K has characteristic zero",
			"characteristic_zero(field_ring(K))",
			By(numberField, number_field.NumberFieldScalars.Read(fieldK)))
		zReal := a.TermAs[Real]("real_of_int(z)")
		pulledBack := a.Have(
			"The rational value of the norm is z",
			"rational_value(K, «absoluteNorm») = real_of_int(z)",
			By(
				characteristic,
				integer,
				real_int.RepresentativeIsInteger.At(z),
				rational.IntegerRational.At(zReal),
				rational_image.RationalEmbedding.Read(fieldK)),
		)
		embeddedNorm := a.Have(
			"In the host field the norm is the complex number z",
			"«absoluteNorm» = complex_of_real(real_of_int(z))",
			By(Normalized, host, integer, HostIntegerMap.At(K, z)),
		)
		rationalValue := a.Have(
			"The rational and complex readings of the norm have the same absolute value",
			"|rational_value(K, «absoluteNorm»)| = |«absoluteNorm»|",
			By(pulledBack, embeddedNorm, complex_abs.AbsOfReal.At(zReal)),
		)

		inField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(integral, integral_closure.RingOfIntegersDef))
		finite := a.Have(
			"K has finitely many embeddings",
			"finite(nf_embeddings(K))",
			By(host, EmbeddingCount.At(K)))
		positive := a.Have(
			"x is nonzero at every embedding",
			"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ &0 < |u(x)|",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Complex, Complex]]("u")
				embedding := b.Assume()
				b.Show(
					"an embedding does not vanish at a nonzero element of K",
					By(host, embedding, inField, nonzero, EmbeddingAbsPositive.At(K, u, x)))
			}))

		absProduct := a.Have(
			"the absolute value of the product of the images is the product of their absolute values",
			"|Π_{u∈nf_embeddings(K)} u(x)| = Π_{u∈nf_embeddings(K)} |u(x)|",
			By(finite, complex_abs.ComplexAbsProduct.At(embeddings, image)))
		logs := a.Have(
			"the logarithm of the product is the sum of the logarithms",
			"&0 < Π_{u∈nf_embeddings(K)} |u(x)| ∧ "+
				"log(Π_{u∈nf_embeddings(K)} |u(x)|) = Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
			By(finite, positive, real_exp_log.LogProduct.At(embeddings, absImage)))
		a.Show(
			"log N(x𝒪) = log |N(x)| = log Π_u |u(x)|",
			By(index, rationalValue, NormOverEmbeddings.At(K, x), inField, host, absProduct, logs))
	}),
})}
