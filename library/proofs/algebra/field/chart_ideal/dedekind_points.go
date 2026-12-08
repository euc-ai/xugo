// dedekind_points.go — the maximal ideals of a Dedekind chart: a nonzero
// element lies in only finitely many of them.

package chart_ideal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// MaximalIdealsHoldingFinite — a nonzero element x of a Dedekind chart S over
// k lies in only finitely many maximal ideals of S. The ideal xS is nonzero,
// so of finite codimension over k and of finite height, and every maximal
// ideal above it is invertible: it is the product of finitely many maximal
// ideals (ideal_factorization.IdealFactorizationExists). A maximal ideal
// holding x holds that product, so, being prime, one of its factors, which is
// then itself.
var MaximalIdealsHoldingFinite = maximalIdealsHoldingFiniteThm{family.Add(registry.ProofEntry{
	Name: "MaximalIdealsHoldingFinite",
	Key:  "prop_3fc268a37d8322a7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k S:set(A). ∀x:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"subfield(L, k)",
			"k ⊆ S",
			"dedekind_chart(L, k, S)",
			"x ∈ S",
			"x ≠ L.zero",
		},
		Conclusion: "finite({m:set(A) | maximal_ideal(«chart», m) ∧ x ∈ m})",
		Abbrev: Abbrev{
			{Name: "principal", Text: "ideal_span(«chart», {x})"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S *Expr[Set[A]],
			x *Expr[A],
			subring, subfield, kInS, dedekind, xInS, nonzero Fact,
		) {
			chartRing := a.TermAs[module_record.RingOps[A]]("«chart»")
			principal := a.TermAs[Set[A]]("«principal»")
			ring := a.Have(
				"S is a commutative ring",
				"comm_ring_on(«chart»)",
				By(subring, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)).At(S)))
			ideals := a.Unfolded(dedekind, DedekindChartDef)
			spanned := a.Conjuncts(
				a.Have(
					"xS is an ideal of S holding x",
					"ring_ideal(«chart», «principal») ∧ x ∈ «principal»",
					BySets(
						xInS,
						ring_ideal.SpanIdeal.Read(ring).At(a.TermAs[Set[A]]("{x}")),
						ring_ideal.SpanContains.At(chartRing, a.TermAs[Set[A]]("{x}")))),
				"xS is an ideal",
				"x lies in xS")
			nonzeroIdeal := a.Have(
				"xS is not zero, holding x",
				"«principal» ≠ {L.zero}",
				BySets(nonzero, spanned[1]))
			height := a.Have(
				"xS has finite codimension over k, so finite height",
				"finite_ideal_height(«chart», «principal»)",
				By(
					nonzeroIdeal,
					ideals.At(principal),
					subring,
					subfield,
					kInS,
					spanned[0],
					ideal_factorization.FiniteColengthIdealHeight.Read(L).At(S, k, principal)))
			invertible := a.Have(
				"a maximal ideal above xS holds x, so is nonzero and invertible",
				Statement{
					Binders: "∀m:set(A).",
					Hypotheses: []string{
						"maximal_ideal(«chart», m)",
						"«principal» ⊆ m",
					},
					Conclusion: "invertible_fractional(field_ring(L), S, m)",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					above := b.Assume()
					b.Show(
						"m is a nonzero ideal",
						BySets(nonzero, above, spanned[1], ideals.At(m), ring_ideal.MaximalIdealIdeal.At(chartRing, m)))
				}))
			v, factored := a.UnpackAs[Fun[Set[A], Nat]](
				GroupPremises(
					subring,
					spanned[0],
					nonzeroIdeal,
					height,
					invertible,
					ideal_factorization.IdealFactorizationExists.Read(L).At(S, principal)),
				"v")
			factors := a.Conjuncts(
				factored,
				"v has finite support",
				"each factor is a nonzero invertible maximal ideal",
				"xS is the product of the factors")
			factorIdeals := a.Have(
				"each factor is an ideal",
				"∀q:set(A). v(q) ≠ 0 ⇒ ring_ideal(«chart», q)",
				a.ForEach(func(q *Expr[Set[A]]) Action {
					return By(factors[1].At(q), ring_ideal.MaximalIdealIdeal.At(chartRing, q))
				}))
			holding := a.Have(
				"a maximal ideal holding x is a factor",
				"∀m:set(A). maximal_ideal(«chart», m) ∧ x ∈ m ⇒ v(m) ≠ 0",
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					holds := b.Assume()
					spanIn := b.Have(
						"m holds xS",
						"«principal» ⊆ m",
						BySets(
							holds,
							ring_ideal.MaximalIdealIdeal.At(chartRing, m),
							ring_ideal.SpanLeast.At(chartRing, b.TermAs[Set[A]]("{x}"), m)))
					productIn := b.Have(
						"so m holds the product of the factors",
						"ideal_exponent_product(«chart», v) ⊆ m",
						By(factors[2], spanIn))
					prime := b.Have(
						"m is prime",
						"prime_ideal(«chart», m)",
						By(holds, ring_ideal.MaximalIsPrime.Read(ring).At(m)))
					q, inside := b.UnpackAs[Set[A]](
						GroupPremises(
							prime,
							factors[0],
							factorIdeals,
							productIn,
							ideal_factorization.IdealProductSubsetPrime.Read(ring).At(m, v)),
						"q")
					b.Show(
						"the factor q is maximal and lies in the proper ideal m, so q = m",
						By(
							factors[1].At(q),
							inside,
							holds,
							ring_ideal.MaximalIdealIdeal.At(chartRing, m),
							ring_ideal.MaximalIdealMaximal.At(chartRing, q, m),
							ring_ideal.MaximalIdealProper.At(chartRing, m)))
				}))
			a.Show(
				"so the maximal ideals holding x lie in the finite support of v",
				BySets(
					factors[0],
					holding,
					finite_set.FiniteSubset.At(
						a.TermAs[Set[Set[A]]]("{m:set(A) | maximal_ideal(«chart», m) ∧ x ∈ m}"),
						a.TermAs[Set[Set[A]]]("fun_support(0, v)"))))
		}),
})}

// ZerosAndPolesFinite — a nonzero element f of the fraction field of a
// Dedekind chart S over k is a unit of the localization of S at all but
// finitely many maximal ideals: f has finitely many zeros and poles. Write
// f = a / b with a, b nonzero in S; at a maximal ideal holding neither a nor b
// both f = a / b and f⁻¹ = b / a lie in the localization, and a and b each lie
// in only finitely many maximal ideals (MaximalIdealsHoldingFinite).
var ZerosAndPolesFinite = zerosAndPolesFiniteThm{family.Add(registry.ProofEntry{
	Name: "ZerosAndPolesFinite",
	Key:  "prop_53142dde03b78733",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k S:set(A). ∀f:A.",
		Hypotheses: []string{
			"subring(field_ring(L), S)",
			"subfield(L, k)",
			"k ⊆ S",
			"fraction_field_carrier(field_ring(L), S)",
			"dedekind_chart(L, k, S)",
			"f ∈ L.carrier",
			"f ≠ L.zero",
		},
		Conclusion: "finite( " +
			"    {m:set(A) | maximal_ideal(«chart», m) ∧ (f ∉ «local»(m) ∨ L.inv(f) ∉ «local»(m))})",
		Abbrev: Abbrev{
			{Name: "local", Text: "λm:set(A). subring_localization(field_ring(L), S, m)"},
			{Name: "holding", Text: "λx:A. {m:set(A) | maximal_ideal(«chart», m) ∧ x ∈ m}"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, S *Expr[Set[A]],
			f *Expr[A],
			subring, subfield, kInS, fractions, dedekind, fInL, nonzero Fact,
		) {
			fieldRing := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			fm := a.MemberOf[on.L](f, fInL)
			num, den, fraction := a.Obtain2As[A, A](
				"f is a fraction a / b of S",
				"∃a b:A. a ∈ S ∧ b ∈ S ∧ b ≠ L.zero ∧ f * b = a",
				By(fractions, fInL, field.FractionFieldCarrierDef.At(fieldRing, S)))
			parts := a.Conjuncts(
				fraction,
				"a lies in S",
				"b lies in S",
				"b is not zero",
				"f · b = a")
			inL := a.Conjuncts(
				a.Have(
					"a and b lie in L",
					"a ∈ L.carrier ∧ b ∈ L.carrier",
					BySets(parts[0], parts[1], subring, comm_ring.SubringSubset.At(fieldRing, S))),
				"a lies in L",
				"b lies in L")
			am := a.MemberOf[on.L](num, inL[0])
			bm := a.MemberOf[on.L](den, inL[1])
			numeratorNonzero := a.Have(
				"a = f · b is not zero",
				"a ≠ L.zero",
				ByArith(L, fm, am, bm, nonzero, parts[2], parts[3]))
			units := a.Have(
				"at a maximal ideal holding neither a nor b, f = a / b and f⁻¹ = b / a lie in the localization",
				"∀m:set(A). maximal_ideal(«chart», m) ∧ a ∉ m ∧ b ∉ m ⇒ f ∈ «local»(m) ∧ L.inv(f) ∈ «local»(m)",
				Derive(func(b *Argument) {
					m := b.FixAs[Set[A]]("m")
					off := b.Assume()
					inverse := b.Have(
						"f⁻¹ · a = b",
						"L.inv(f) * a = b",
						ByArith(L, fm, am, bm, nonzero, parts[3]))
					b.Show(
						"by the fractions a / b and b / a",
						BySets(
							parts[3],
							inverse,
							parts[0],
							parts[1],
							fInL,
							off,
							field.InvIn.Read(L).At(fm),
							subring_localization.SubringLocalizationDef.At(fieldRing, S, m)))
				}))
			finitelyMany := a.Have(
				"a and b each lie in only finitely many maximal ideals",
				"finite(«holding»(a)) ∧ finite(«holding»(b))",
				By(
					subring,
					subfield,
					kInS,
					dedekind,
					parts[0],
					parts[1],
					numeratorNonzero,
					parts[2],
					MaximalIdealsHoldingFinite.Read(L).At(k, S, num),
					At(Read(MaximalIdealsHoldingFinite, L), k, S, den)))
			zerosAndPoles := a.TermAs[Set[Set[A]]](
				"{m:set(A) | maximal_ideal(«chart», m) ∧ (f ∉ «local»(m) ∨ L.inv(f) ∉ «local»(m))}")
			inside := a.Have(
				"so the zeros and poles of f are maximal ideals holding a or b",
				"{m:set(A) | maximal_ideal(«chart», m) ∧ (f ∉ «local»(m) ∨ L.inv(f) ∉ «local»(m))} ⊆ "+
					"«holding»(a) ∪ «holding»(b)",
				BySets(units))
			holdingA := a.TermAs[Set[Set[A]]]("«holding»(a)")
			holdingB := a.TermAs[Set[Set[A]]]("«holding»(b)")
			a.Show(
				"inside a union of two finite sets",
				By(
					inside,
					finitelyMany,
					finite_set.FiniteUnion.At(holdingA, holdingB),
					finite_set.FiniteSubset.At(zerosAndPoles, a.TermAs[Set[Set[A]]]("«holding»(a) ∪ «holding»(b)"))))
		}),
})}
