// principal_norm.go — the norm of an element of the host field as the
// product of its images under the embeddings, and the norm of a principal
// ideal read at the archimedean places.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/lefschetz"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// NormOverEmbeddings — the norm from the host field K to ℚ of an element is
// the product of its images under the embeddings of K into ℂ. The norm is the
// product over the embeddings fixing ℚ, ℂ being algebraically closed; every
// embedding fixes ℚ, and there are [K:ℚ] of each, so the two sets agree.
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
		Abbrev: Abbrev{
			{Name: "overQ", Text: "separable_embeddings(K, " +
				"    complex_field_ops, " +
				"    rational_image(K), " +
				"    λz:complex. z)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, xInK Fact) {
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		identity := a.TermAs[Fun[Complex, Complex]]("λz:complex. z")
		overQ := a.TermAs[Set[Fun[Complex, Complex]]]("«overQ»")
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		inside := a.Have(
			"K is ℂ restricted to its carrier",
			"K = restrict_field(complex_field_ops, K.carrier)",
			By(host, number_field_places.NfHostDef))
		scalars := a.Have(
			"K has characteristic zero, and its rational image ℚ is a subfield",
			"characteristic_zero(field_ring(K)) ∧ subfield(K, rational_image(K))",
			By(numberField, number_field.NumberFieldScalars.Read(fieldK)))
		finite := a.Have(
			"K is a finite extension of ℚ",
			"finite_extension(K, rational_image(K), K.carrier)",
			By(
				numberField,
				number_field.NumberFieldDef.At(K),
				field_extension.FiniteExtensionDef.At(K, Q, carrierK),
				module_record.RestrictModuleCarrier.At(
					a.TermAs[module_record.ModuleOps[Complex, Complex]]("regular_module(field_ring(K))")),
				module_record.RegularModuleDef))
		subfieldK := a.Have(
			"K is a subfield of ℂ",
			"subfield(complex_field_ops, K.carrier)",
			By(
				Normalized,
				inside,
				fieldK,
				field.SubfieldFieldOn.Read(complex_field.FieldOn).At(carrierK),
				set_order.SubsetUniv.At(carrierK)))
		subfieldQ := a.Have(
			"so is ℚ",
			"subfield(complex_field_ops, rational_image(K))",
			By(Normalized, inside, subfieldK, scalars, field.SubfieldTrans.At(C, carrierK, Q)))
		inclusion := a.Have(
			"the inclusion of ℚ into ℂ is a ring homomorphism",
			"ring_homomorphism(restrict_ring(field_ring(K), rational_image(K)), "+
				"    field_ring(complex_field_ops), "+
				"    λz:complex. z)",
			By(
				Normalized,
				inside,
				subfieldQ,
				ring_homomorphism.SubfieldInclusionHom.Read(complex_field.FieldOn).At(Q),
				field.RestrictFieldRecords.At(C, carrierK, Q)))

		overEmbeddings := a.Have(
			"ℂ is algebraically closed, so the norm is the product over the embeddings fixing ℚ",
			"field_norm(field_ring(K), rational_image(K), x) = "+
				"module_sum(complex_mul, &1, «overQ», λf:(complex → complex). f(x))",
			By(
				xInK,
				fieldK,
				scalars,
				finite,
				inclusion,
				lefschetz.ComplexModel,
				separable_trace_norm.TraceNormEmbeddings.At(K, C, Q, identity, x),
				complex_field.ComplexFieldOpsDef))
		countOverQ := a.Have(
			"there are [K:ℚ] embeddings fixing ℚ",
			"finite(«overQ») ∧ card(«overQ») = nf_degree(K)",
			By(
				fieldK,
				scalars,
				finite,
				inclusion,
				lefschetz.ComplexModel,
				number_field_places.NfDegreeDef,
				separable_trace_norm.EmbeddingFibres.At(K, C, Q, identity)))
		amongEmbeddings := a.Have(
			"each of them is an embedding of K",
			"«overQ» ⊆ nf_embeddings(K)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				c.FixAs[Fun[Complex, Complex]]("f")
				fixesQ := c.Assume()
				c.Show(
					"a ring homomorphism from K into ℂ that vanishes off K",
					Simp(Fwd(number_field_places.NfEmbeddingsDef)),
					By(
						c.Simplified(fixesQ, Fwd(separable_trace_norm.SeparableEmbeddingsDef)),
						complex_field.ComplexFieldRing))
			}))
		b, integralBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
		places := a.Have(
			"K has [K:ℚ] embeddings",
			"finite(nf_embeddings(K)) ∧ card(nf_embeddings(K)) = nf_degree(K)",
			By(host, integralBasis, number_field_places.Places.At(K, b)))
		allEmbeddings := a.Have(
			"so the embeddings fixing ℚ are all of them",
			"«overQ» = nf_embeddings(K)",
			By(places, countOverQ, amongEmbeddings, cardinality.CardSubsetEq.At(overQ, embeddings)))
		a.Show(
			"the fold of the images is their product",
			By(
				Normalized,
				overEmbeddings,
				allEmbeddings,
				places,
				complex_field.ComplexProductModuleSum.At(
					a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)"),
					embeddings)))
	}),
})}

// PrincipalNormLog — the norm of the principal ideal x𝒪 of a nonzero
// algebraic integer x is the product of |u(x)| over the places, counted with
// multiplicity: in logarithms, log N(x𝒪) = Σ_u m_u log|u(x)|. The norm of x𝒪
// is |N(x)|, an integer; N(x) is the product of x's images under the
// embeddings, none of them 0, and an embedding and its conjugate give x one
// absolute value.
var PrincipalNormLog = principalNormLogThm{family.Add(registry.ProofEntry{
	Name: "PrincipalNormLog",
	Key:  "prop_1d530ee12db79db0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ «O»",
			"x ≠ &0",
		},
		Conclusion: "log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»)))) = " +
			"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(x)|)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")
		image := a.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(x)")
		absImage := a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |u(x)|")
		realMul := a.TermAs[Op[Real]]("real_mul")
		one := a.TermAs[Real]("&1")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		index := a.Have(
			"the norm of x𝒪 is the absolute value of the rational norm of x",
			"real_of_num(number_ideal_norm(field_ring(K), image(K.mul(x), «O»))) = "+
				"|rational_value(K, field_norm(field_ring(K), rational_image(K), x))|",
			By(
				host,
				numberField,
				integral,
				nonzero,
				number_field_places.HostOperations.At(K),
				ideal_norm.PrincipalIdealIndexAbsNorm.Read(fieldK).At(x)))
		z, integer := a.ObtainAs[Int](
			"the norm of an algebraic integer is an integer",
			"∃z:int. field_norm(field_ring(K), rational_image(K), x) = integer_map(field_ring(K), z)",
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
		rationalValue := a.Have(
			"in ℂ the integer z is the complex number z, whose rational value is z",
			"|rational_value(K, field_norm(field_ring(K), rational_image(K), x))| = "+
				"|field_norm(field_ring(K), rational_image(K), x)|",
			By(
				host,
				characteristic,
				integer,
				number_field_places.HostOperations.At(K),
				rational_image.RationalEmbedding.Read(fieldK),
				real_int.RepresentativeIsInteger.At(z),
				rational.IntegerRational.At(zReal),
				complex_abs.AbsOfReal.At(zReal)))

		inField := a.Have(
			"x lies in K",
			"x ∈ K.carrier",
			BySets(
				numberField,
				integral,
				integral_closure.IntegralClosureSubring.Read(fieldK),
				comm_ring.SubringSubset,
				field.FieldRingDef))
		basis, integralBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(host, number_field_places.HostIntegralBasis.At(K)), "b")
		finite := a.Have(
			"K has finitely many embeddings",
			"finite(nf_embeddings(K))",
			By(host, integralBasis, number_field_places.Places.At(K, basis)))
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
			Derive(func(b *Argument) {
				absOne := b.Have(
					"|1| = 1",
					"|complex_of_real(&1)| = &1",
					ByArith(complex_abs.AbsOfNonnegReal.At(one)))
				multiplicative := b.Have(
					"the absolute value is multiplicative",
					"∀u v:complex. u ∈ 𝕌 ∧ v ∈ 𝕌 ⇒ |u * v| = |u| * |v|",
					By(complex_abs.AbsMul))
				values := b.Have(
					"the images are complex numbers",
					"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ u(x) ∈ 𝕌",
					BySets())
				folds := b.Have(
					"so the absolute value of the fold of the images is the fold of their absolute values",
					"|module_sum(complex_mul, &1, nf_embeddings(K), λu:(complex → complex). u(x))| = "+
						"module_sum(real_mul, &1, nf_embeddings(K), λu:(complex → complex). |u(x)|)",
					By(
						absOne,
						multiplicative,
						values,
						finite,
						finite_sum.ModuleSumMonoidHomomorphism.Read(
							comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)).At(
							realMul,
							one,
							a.TermAs[Fun[Complex, Real]]("λz:complex. |z|"),
							embeddings,
							image),
						complex_field.ComplexRingDef))
				b.Show(
					"both folds are the products",
					By(
						folds,
						finite,
						complex_field.ComplexProductModuleSum.At(image, embeddings),
						real_ring.MulMonoid,
						real_product.RealProductDef,
						finite_sum.ModuleSumIteratedOp.At(realMul, one, embeddings, absImage)))
			}))
		logs := a.Have(
			"the logarithm of the product is the sum of the logarithms",
			"&0 < Π_{u∈nf_embeddings(K)} |u(x)| ∧ "+
				"log(Π_{u∈nf_embeddings(K)} |u(x)|) = Σ_{u∈nf_embeddings(K)} log(|u(x)|)",
			By(finite, positive, real_exp_log.LogProduct.At(embeddings, absImage)))
		places := a.Have(
			"read over the places, the sum over the embeddings is the weighted sum",
			"Σ_{u∈nf_embeddings(K)} log(|u(x)|) = Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(x)|)",
			By(
				host,
				number_field_lattice.ArchSum.At(
					K, a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). log(|u(x)|)")),
				complex_abs.AbsConj))
		a.Show(
			"log N(x𝒪) = log |N(x)| = log Π_u |u(x)|",
			By(index, rationalValue, NormOverEmbeddings.At(K, x), inField, host, absProduct, logs, places))
	}),
})}
