// rational_base.go — the rational subfield of a host as a host of degree
// one, and the primes of a host above a rational prime p as the primes over
// the one prime of norm p of its rational subfield.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// RationalPrimeFibre — the primes of a host K above a rational prime p are
// the primes of K over the one prime Q above p of the rational subfield F of
// K, which is unramified and has norm p. F is a host of degree one, so the
// local degrees above p sum to one; and a prime of K above p contracts to a
// prime of F above p, which can only be Q.
var RationalPrimeFibre = rationalPrimeFibreThm{family.Add(registry.ProofEntry{
	Name: "RationalPrimeFibre",
	Key:  "prop_6a022e5c18ce5b52",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "∃F:field_ops(complex). ∃Q:set(complex). " +
			"    nf_extension(F, K) ∧ " +
			"    F.carrier = rational_image(K) ∧ " +
			"    nf_prime(F, Q) ∧ " +
			"    nf_e(F, Q) = 1 ∧ " +
			"    number_ideal_norm(field_ring(F), Q) = p ∧ " +
			"    nf_fibre(F, K, Q) = nf_above(K, p)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A number field is a field of characteristic zero, finite over its
		// rationals.
		// The rational subfield of a host K, carried by the rationals of K
		// with K's operations, is a host of degree one inside K: it is its
		// own rational subfield.
		rationalHost := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex).",
			Hypotheses: []string{
				"nf_host(K)",
			},
			Conclusion: "nf_extension(restrict_field(K, rational_image(K)), K) ∧ " +
				"restrict_field(K, rational_image(K)).carrier = rational_image(K) ∧ " +
				"nf_degree(restrict_field(K, rational_image(K))) = 1",
		}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
			rationals := a.TermAs[Set[Complex]]("rational_image(K)")
			F := a.TermAs[FieldOps[Complex]]("restrict_field(K, rational_image(K))")
			base := a.TermAs[Set[Complex]]("restrict_field(K, rational_image(K)).carrier")
			extension := a.Have(
				"K is a field of characteristic zero holding its rationals as a subfield",
				"field_on(K) ∧ characteristic_zero(field_ring(K)) ∧ subfield(K, rational_image(K))",
				By(host, NfHostDef.At(K), HostRationalExtension.At(K)))
			isField := a.Have(
				"the restriction to the rationals is a field",
				"field_on(restrict_field(K, rational_image(K)))",
				By(extension, field.SubfieldFieldOn.At(K, rationals)))
			carrier := a.Have(
				"carried by the rationals",
				"restrict_field(K, rational_image(K)).carrier = rational_image(K)",
				Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef)),
				Refl())
			sameCharacteristic := a.Have(
				"restriction keeps the characteristic",
				"characteristic_zero(field_ring(restrict_field(K, rational_image(K)))) ⇔ "+
					"characteristic_zero(field_ring(K))",
				Simp(
					Fwd(ring.CharacteristicZeroDef.Inst[Complex]()),
					Fwd(field.RestrictFieldDef),
					Fwd(field.FieldCarrierDef),
					Fwd(field.FieldRingDef),
					Fwd(field.FieldOneDef),
					Fwd(field.FieldZeroDef),
					Fwd(field.FieldAddDef)),
				Basic())
			characteristicZero := a.Have(
				"so it has characteristic zero",
				"characteristic_zero(field_ring(restrict_field(K, rational_image(K))))",
				By(extension, sameCharacteristic))
			sameRationals := a.Have(
				"and the rationals of K as its rationals",
				"rational_image(restrict_field(K, rational_image(K))) = rational_image(K)",
				By(extension, rational_image.RationalImageRestrict.At(K, rationals)))
			wholeField := a.Have(
				"its carrier is a subfield of it",
				"subfield(restrict_field(K, rational_image(K)), restrict_field(K, rational_image(K)).carrier)",
				By(isField, field.CarrierSubfield.At(F)))
			selfExtension := a.Have(
				"a field is an extension of degree one of itself",
				"finite_extension(restrict_field(K, rational_image(K)), "+
					"    restrict_field(K, rational_image(K)).carrier, "+
					"    restrict_field(K, rational_image(K)).carrier) ∧ "+
					"extension_degree(restrict_field(K, rational_image(K)), "+
					"    restrict_field(K, rational_image(K)).carrier, "+
					"    restrict_field(K, rational_image(K)).carrier) = "+
					"1",
				By(isField, wholeField, field_extension.ExtensionOverItself.At(F, base)))
			degreeOne := a.Have(
				"so it has degree one over its rationals",
				"nf_degree(restrict_field(K, rational_image(K))) = 1",
				By(Normalized, carrier, sameRationals, selfExtension, NfDegreeDef.At(F)))
			numberField := a.Have(
				"so it is a number field",
				"number_field(restrict_field(K, rational_image(K)))",
				By(
					Normalized,
					isField,
					carrier,
					characteristicZero,
					sameRationals,
					selfExtension,
					NumberFieldRationalExtension.At(F)))
			complexOperations := a.Have(
				"it computes with the operations of ℂ",
				"restrict_field(K, rational_image(K)) = "+
					"restrict_field(complex_field_ops, restrict_field(K, rational_image(K)).carrier)",
				By(Normalized, carrier, host, NfHostDef.At(K), field.RestrictFieldTwice))
			baseHost := a.Have(
				"so it is a host",
				"nf_host(restrict_field(K, rational_image(K)))",
				By(numberField, complexOperations, NfHostDef.At(F)))
			a.Show(
				"a host of degree one inside K",
				By(
					host,
					baseHost,
					extension,
					carrier,
					degreeOne,
					NfExtensionDef.At(F, K),
					field.SubfieldSubset.At(K, rationals)))
		})
		// A host F of degree one has one prime above p, unramified of norm p:
		// Σ e·f over the primes above p is the degree one, and e and f are
		// positive.
		degreeOnePrime := ctx.Lemma(Statement{
			Binders: "∀F:field_ops(complex). ∀p:num.",
			Hypotheses: []string{
				"nf_host(F)",
				"nat_prime(p)",
				"nf_degree(F) = 1",
			},
			Conclusion: "∃Q:set(complex). " +
				"    nf_above(F, p) = {Q} ∧ " +
				"    nf_prime(F, Q) ∧ " +
				"    nf_e(F, Q) = 1 ∧ " +
				"    number_ideal_norm(field_ring(F), Q) = p",
		}, func(a *Argument, F *Expr[FieldOps[Complex]], p *Expr[Nat], host, prime, degreeOne Fact) {
			fibre := a.TermAs[Set[Set[Complex]]]("nf_above(F, p)")
			localDegree := a.TermAs[Fun[Set[Complex], Nat]]("λV:set(complex). nf_e(F, V) * nf_f(F, V)")
			local := a.Have(
				"each prime above p has positive e and f and norm a power of p",
				Statement{
					Binders:    "∀V:set(complex).",
					Hypotheses: []string{"V ∈ nf_above(F, p)"},
					Conclusion: "0 < nf_e(F, V) ∧ " +
						"0 < nf_f(F, V) ∧ " +
						"number_ideal_norm(field_ring(F), V) = p ^ nf_f(F, V)",
				},
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					above := b.Assume()
					primeV := b.Have(
						"V is a nonzero prime",
						"nf_prime(F, V)",
						BySets(above, NfAboveDef.At(F, p)))
					below := b.Have(
						"the rational prime below V is p",
						"nf_below(F, V) = p",
						By(host, prime, above, primeV, ResidueDegree.At(F, V)))
					b.Show(
						"read the local data at V",
						By(Normalized, host, primeV, below, FinitePlaceData.At(F, V)))
				}))
			total := a.Have(
				"the finitely many primes above p have local degrees summing to one",
				"finite(nf_above(F, p)) ∧ Σ_{V∈nf_above(F, p)} nf_e(F, V) * nf_f(F, V) = 1",
				By(host, prime, degreeOne, PrimeDegreeSum.At(F, p)))
			unit := a.Have(
				"so each has e = f = 1",
				"∀V:set(complex). V ∈ nf_above(F, p) ⇒ nf_e(F, V) = 1 ∧ nf_f(F, V) = 1",
				Derive(func(b *Argument) {
					V := b.FixAs[Set[Complex]]("V")
					above := b.Assume()
					e := b.TermAs[Nat]("nf_e(F, V)")
					f := b.TermAs[Nat]("nf_f(F, V)")
					bounded := b.Have(
						"its local degree is at most the sum",
						"nf_e(F, V) * nf_f(F, V) ≤ 1",
						By(above, total, nat_sum.TermLeSum.At(localDegree, fibre, V)))
					positive := b.Have(
						"e and f are positive",
						"0 < nf_e(F, V) ∧ 0 < nf_f(F, V)",
						By(above, local))
					factors := b.Have(
						"each positive factor is at most the product",
						"nf_e(F, V) ≤ nf_e(F, V) * nf_f(F, V) ∧ nf_f(F, V) ≤ nf_e(F, V) * nf_f(F, V)",
						ByArith(
							positive,
							nat_order.LessEqMulNonzero.At(e, f),
							nat_order.LessEqMulNonzero.At(f, e),
							nat_arith.MulSym.At(e, f)))
					b.Show(
						"so each is one",
						ByArith(positive, bounded, factors))
				}))
			one := a.Have(
				"each term is one, so the sum counts the primes above p",
				"card(nf_above(F, p)) = 1",
				By(
					total,
					unit,
					nat_sum.SumOfOnes.At(fibre),
					nat_sum.Congruence.At(fibre, localDegree, a.TermAs[Fun[Set[Complex], Nat]]("λV:set(complex). 1")),
					nat_arith.MulOne))
			Q, within := a.ObtainAs[Set[Complex]](
				"the primes above p lie in a singleton",
				"∃Q:set(complex). nf_above(F, p) ⊆ {Q}",
				By(total, one, cardinality.AtMostOneIffInSingleton.At(fibre), nat_order.LessEqRefl),
				Named("Q"))
			a.Take(Q)
			singleton := a.Have(
				"which they fill",
				"nf_above(F, p) = {Q}",
				By(
					Normalized,
					total,
					one,
					within,
					cardinality.CardSubsetEq.At(fibre, a.TermAs[Set[Set[Complex]]]("{Q}")),
					finite_set.FiniteSing,
					cardinality.CardSing))
			above := a.Have(
				"Q lies above p",
				"Q ∈ nf_above(F, p)",
				BySets(singleton))
			primeQ := a.Have(
				"Q is a nonzero prime",
				"nf_prime(F, Q)",
				BySets(above, NfAboveDef.At(F, p)))
			norm := a.Have(
				"f = 1 gives Q the norm p",
				"number_ideal_norm(field_ring(F), Q) = p",
				By(Normalized, above, local, unit, nat_arith.PowOne.At(p)))
			a.Show(
				"Q is the one prime above p, unramified of norm p",
				By(singleton, above, primeQ, norm, unit))
		})
		// Over a base with the one prime Q above p, a prime of K above p lies
		// over Q when it contracts to Q, and every prime over Q lies above p.
		fibreEquality := ctx.Lemma(Statement{
			Binders: "∀F K:field_ops(complex). ∀Q:set(complex). ∀p:num.",
			Hypotheses: []string{
				"nf_above(F, p) = {Q}",
				"∀W:set(complex). " +
					"    W ∈ nf_above(K, p) ⇒ " +
					"    nf_integers(F).carrier ∩ W ∈ nf_above(F, p) ∧ " +
					"    (W ∈ nf_fibre(F, K, Q) ⇔ nf_integers(F).carrier ∩ W = Q)",
			},
			Conclusion: "nf_fibre(F, K, Q) = nf_above(K, p)",
		}, func(
			a *Argument,
			F, K *Expr[FieldOps[Complex]],
			Q *Expr[Set[Complex]],
			p *Expr[Nat],
			single, contraction Fact,
		) {
			fromFibre := a.Have(
				"a prime over Q holds p, which Q holds",
				"∀W:set(complex). W ∈ nf_fibre(F, K, Q) ⇒ W ∈ nf_above(K, p)",
				BySets(single, NfAboveDef.At(F, p), NfAboveDef.At(K, p), NfFibreDef.At(F, K, Q)))
			fromAbove := a.Have(
				"a prime above p contracts to Q, so lies over Q",
				"∀W:set(complex). W ∈ nf_above(K, p) ⇒ W ∈ nf_fibre(F, K, Q)",
				Derive(func(b *Argument) {
					b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					contracted := b.Have(
						"its contraction is a prime of F above p",
						"nf_integers(F).carrier ∩ W ∈ {Q}",
						By(Normalized, above, single, contraction))
					isQ := b.Have(
						"which can only be Q",
						"nf_integers(F).carrier ∩ W = Q",
						BySets(contracted))
					b.Show(
						"so W lies over Q",
						By(Normalized, isQ, above, contraction))
				}))
			a.Show(
				"the two sets of primes have the same members",
				BySets(fromFibre, fromAbove))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			p *Expr[Nat],
			host, prime Fact,
		) {
			F, fDef := a.LetAs[FieldOps[Complex]]("F", "restrict_field(K, rational_image(K))")
			base := a.Have(
				"F, the rational subfield of K, is a host of degree one inside K",
				"nf_extension(F, K) ∧ F.carrier = rational_image(K) ∧ nf_degree(F) = 1",
				By(Normalized, host, fDef, At(rationalHost, K)))
			baseHost := a.Have(
				"so F is a host",
				"nf_host(F)",
				By(base, NfExtensionDef.At(F, K)))
			Q, unique := a.ObtainAs[Set[Complex]](
				"F has one prime Q above p, unramified of norm p",
				"∃Q:set(complex). "+
					"    nf_above(F, p) = {Q} ∧ "+
					"    nf_prime(F, Q) ∧ "+
					"    nf_e(F, Q) = 1 ∧ "+
					"    number_ideal_norm(field_ring(F), Q) = p",
				By(prime, base, baseHost, At(degreeOnePrime, F, p)),
				Named("Q"))
			above := a.Have(
				"Q lies above p",
				"Q ∈ nf_above(F, p)",
				BySets(unique))
			below := a.Have(
				"so p is the rational prime below Q",
				"nf_below(F, Q) = p",
				By(baseHost, prime, above, unique, ResidueDegree.At(F, Q)))
			contractions := a.Have(
				"a prime of K above p contracts to a prime of F above p, to Q exactly when it lies over Q",
				Statement{
					Binders:    "∀W:set(complex).",
					Hypotheses: []string{"W ∈ nf_above(K, p)"},
					Conclusion: "nf_integers(F).carrier ∩ W ∈ nf_above(F, p) ∧ " +
						"(W ∈ nf_fibre(F, K, Q) ⇔ nf_integers(F).carrier ∩ W = Q)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					aboveW := b.Assume()
					overBelow := b.Have(
						"W lies above the rational prime below Q",
						"W ∈ nf_above(K, nf_below(F, Q))",
						By(Normalized, aboveW, below))
					b.Show(
						"contract W to F",
						By(Normalized, base, unique, overBelow, below, PrimeContraction.At(F, K, Q, W)))
				}))
			fibre := a.Have(
				"so the primes of K above p are the primes over Q",
				"nf_fibre(F, K, Q) = nf_above(K, p)",
				By(unique, contractions, At(fibreEquality, F, K, Q, p)))
			a.Take(F)
			a.Take(Q)
			a.Show(
				"F and Q present the primes above p as a fibre",
				By(base, unique, fibre))
		})
	}),
})}
