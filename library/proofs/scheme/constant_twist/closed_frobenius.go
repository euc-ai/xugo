// closed_frobenius.go — the Frobenius of the composite of a regular function
// field L over a finite field k with the algebraic closure of k: there is
// exactly one automorphism of the composite over L raising every closed
// constant to the card(k)-th power. It is glued from the Frobenius maps of
// the composites of L with the fields of card(k)^r constants, r > 0, whose
// union the composite is; on each of them it is that level's Frobenius, and
// the field its r-th power fixes is the composite of L with the field of
// card(k)^r constants.

package constant_twist

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_composite"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/constant_galois"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// ClosedConstantFrobeniusExists — the composite of a regular function field
// L over a finite field k with the algebraic closure of k has an
// automorphism over L raising every closed constant to the card(k)-th power.
// The composite of L with the field of card(k)^r constants, r > 0, has a
// Frobenius (ConstantFrobeniusExists). Where r divides s, the Frobenius of s
// agrees with that of r on the level r, the two agreeing on L and on the
// constants of r (field_automorphism.AutomorphismsAgreeOnAdjoin); so any two
// agree on the smaller of two nested levels, each agreeing there with the
// Frobenius of the product of the indices. The levels are directed and their
// union is the composite with the closed constants
// (constant_composite.ClosedConstantCompositeUnion), so the Frobenius maps
// glue (field_automorphism.DirectedUnionAutomorphism).
var ClosedConstantFrobeniusExists = closedConstantFrobeniusExistsThm{family.Add(registry.ProofEntry{
	Name: "ClosedConstantFrobeniusExists",
	Key:  "prop_5b26030a6d307568",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "closedComposite", Text: "constant_composite(M, L, algebraic_elements(M, k))"},
			{Name: "constants", Text: "λj:num. finite_constants(field_ring(M), card(k), j)"},
			{Name: "level", Text: "λj:num. constant_composite(M, L, «constants»(j))"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
		},
		Conclusion: "∃σ:permutation(A). " +
			"    σ ∈ field_automorphisms(M, L, «closedComposite») ∧ " +
			"    (∀c:A. " +
			"        c ∈ algebraic_elements(M, k) ⇒ " +
			"        permutation_map(σ, c) = monoid_pow(M.mul, M.one, c, card(k)))",
	}, func(a *Argument, M field.FieldFact[on.M], k, L *Expr[Set[A]], closed, regular, finiteK Fact) {
		m := a.TermAs[FieldOps[A]]("M")
		ring := field.RingOn.Read(M)
		q := a.TermAs[Nat]("card(k)")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		closedComposite := a.TermAs[Set[A]]("«closedComposite»")
		base := a.Have(
			"k and L are subfields",
			"subfield(M, k) ∧ subfield(M, L)",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		levels := a.Have(
			"each positive level is a subfield holding L and its constants",
			"∀r:num. 0 < r ⇒ subfield(M, «level»(r)) ∧ L ⊆ «level»(r) ∧ «constants»(r) ⊆ «level»(r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				positive := b.Assume()
				b.Show(
					"read the composite with the constants of the level",
					By(closed, regular, finiteK, positive, constant_galois.ConstantCompositeData.Read(M).At(L, k, r)))
			}))
		atIndex := a.Have(
			"each positive level has a Frobenius over L",
			"∀r:num. ∃p:permutation(A). "+
				"    0 < r ⇒ "+
				"    p ∈ field_automorphisms(M, L, «level»(r)) ∧ "+
				"    (∀c:A. c ∈ «constants»(r) ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k)))",
			By(M, closed, regular, finiteK, At(ConstantFrobeniusExists, m, k, L)))
		p, frobenii := a.ObtainAs[Fun[Nat, Permutation[A]]](
			"choose one at every positive level",
			"∃p:(num → permutation(A)). ∀r:num. "+
				"    0 < r ⇒ "+
				"    p(r) ∈ field_automorphisms(M, L, «level»(r)) ∧ "+
				"    (∀c:A. c ∈ «constants»(r) ⇒ permutation_map(p(r), c) = monoid_pow(M.mul, M.one, c, card(k)))",
			By(atIndex))
		grows := a.Have(
			"the constants and the levels grow along divisibility",
			"∀r s:num. r ∣ s ⇒ «constants»(r) ⊆ «constants»(s) ∧ «level»(r) ⊆ «level»(s)",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				s := b.FixAs[Nat]("s")
				divides := b.Assume()
				b.Show(
					"a composite grows with its constants",
					By(
						divides,
						finite_field.FiniteConstantsMono.Read(ring).At(q, r, s),
						constant_composite.ConstantCompositeMono.At(
							m, L, b.TermAs[Set[A]]("«constants»(r)"), b.TermAs[Set[A]]("«constants»(s)"))))
			}))
		multiple := a.Have(
			"two positive indices divide their positive product",
			"∀r s:num. 0 < r ∧ 0 < s ⇒ 0 < r * s ∧ r ∣ r * s ∧ s ∣ r * s",
			Derive(func(b *Argument) {
				r := b.FixAs[Nat]("r")
				s := b.FixAs[Nat]("s")
				positive := b.Assume()
				b.Show(
					"the product is positive and a multiple of both",
					ByArith(positive, nat_divides.DividesOwnMultiple.At(r, s), nat_divides.DividesOwnMultiple.At(s, r)))
			}))
		alongDivisibility := a.Have(
			"the Frobenius of a level agrees on it with that of a level its index divides",
			Statement{
				Binders:    "∀r s:num. ∀x:A.",
				Hypotheses: []string{"0 < r", "0 < s", "r ∣ s", "x ∈ «level»(r)"},
				Conclusion: "permutation_map(p(r), x) = permutation_map(p(s), x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.FixAs[Nat]("s")
				x := b.FixAs[A]("x")
				given := b.Assume()
				constantsR := b.TermAs[Set[A]]("«constants»(r)")
				inside := b.Have(
					"L and the constants of r lie in both levels",
					"L ⊆ «level»(r) ∩ «level»(s) ∧ "+
						"«constants»(r) ⊆ «level»(r) ∩ «level»(s) ∧ "+
						"«constants»(r) ⊆ «constants»(s)",
					BySets(given, levels, grows))
				smaller := b.Have(
					"the Frobenius of r raises its constants to the card(k)-th power",
					"∀c:A. c ∈ «constants»(r) ⇒ permutation_map(p(r), c) = monoid_pow(M.mul, M.one, c, card(k))",
					By(given, frobenii))
				larger := b.Have(
					"so does the Frobenius of s, on its own constants",
					"∀c:A. c ∈ «constants»(s) ⇒ permutation_map(p(s), c) = monoid_pow(M.mul, M.one, c, card(k))",
					By(given, frobenii))
				onConstants := b.Have(
					"the two agree on the constants of r",
					"∀c:A. c ∈ «constants»(r) ⇒ permutation_map(p(r), c) = permutation_map(p(s), c)",
					BySets(smaller, larger, inside))
				b.Show(
					"so they agree on the field L and those constants generate",
					By(
						given,
						levels,
						frobenii,
						inside,
						onConstants,
						constant_composite.ConstantCompositeDef.At(m, L, constantsR),
						field_automorphism.AutomorphismsAgreeOnAdjoin.Read(M).At(
							L,
							constantsR,
							b.TermAs[Set[A]]("«level»(r)"),
							b.TermAs[Set[A]]("«level»(s)"),
							b.TermAs[Permutation[A]]("p(r)"),
							b.TermAs[Permutation[A]]("p(s)"),
							x)))
			}))
		compatible := a.Have(
			"two of them agree on the smaller of two nested levels",
			Statement{
				Binders:    "∀r s:num. ∀x:A.",
				Hypotheses: []string{"0 < r", "0 < s", "«level»(r) ⊆ «level»(s)", "x ∈ «level»(r)"},
				Conclusion: "permutation_map(p(r), x) = permutation_map(p(s), x)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.FixAs[Nat]("s")
				b.FixAs[A]("x")
				given := b.Assume()
				product := b.Have(
					"r and s divide their positive product",
					"0 < r * s ∧ r ∣ r * s ∧ s ∣ r * s",
					By(given, multiple))
				inS := b.Have(
					"x lies in the level of s",
					"x ∈ «level»(s)",
					BySets(given))
				left := b.Have(
					"the Frobenius of r is that of r·s at x",
					"permutation_map(p(r), x) = permutation_map(p(r * s), x)",
					By(given, product, alongDivisibility))
				right := b.Have(
					"and so is the Frobenius of s",
					"permutation_map(p(s), x) = permutation_map(p(r * s), x)",
					By(given, inS, product, alongDivisibility))
				b.Show(
					"compare the two at the level of r·s",
					By(Normalized, left, right))
			}))
		directed := a.Have(
			"two levels lie in a third",
			"∀r s:num. 0 < r ∧ 0 < s ⇒ ∃w:num. 0 < w ∧ «level»(r) ⊆ «level»(w) ∧ «level»(s) ⊆ «level»(w)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("r")
				b.FixAs[Nat]("s")
				positive := b.Assume()
				b.Take(b.TermAs[Nat]("r * s"))
				b.Show(
					"the level of r·s",
					By(positive, multiple, grows))
			}))
		closedField := a.Have(
			"the composite with the closed constants is a subfield holding L",
			"subfield(M, «closedComposite») ∧ L ⊆ «closedComposite»",
			By(
				base,
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
				constant_composite.ConstantCompositeSubfield.Read(M).At(L, closure)))
		union := a.Have(
			"it is the union of the levels",
			"∀x:A. x ∈ «closedComposite» ⇔ ∃r:num. 0 < r ∧ x ∈ «level»(r)",
			BySets(closed, base, finiteK, constant_composite.ClosedConstantCompositeUnion.Read(M).At(L, k)))
		σ, glued := a.ObtainAs[Permutation[A]](
			"glue the Frobenius maps of the levels",
			"∃σ:permutation(A). "+
				"    σ ∈ field_automorphisms(M, L, «closedComposite») ∧ "+
				"    (∀r:num. ∀x:A. 0 < r ∧ x ∈ «level»(r) ⇒ permutation_map(σ, x) = permutation_map(p(r), x))",
			By(
				closedField,
				union,
				levels,
				frobenii,
				directed,
				compatible,
				field_automorphism.DirectedUnionAutomorphism.Read(M).At(
					L,
					closedComposite,
					a.TermAs[Set[Nat]]("{j:num | 0 < j}"),
					a.TermAs[Fun[Nat, Set[A]]]("λj:num. «level»(j)"),
					p)))
		onConstants := a.Have(
			"σ raises each closed constant to the card(k)-th power",
			"∀c:A. c ∈ algebraic_elements(M, k) ⇒ permutation_map(σ, c) = monoid_pow(M.mul, M.one, c, card(k))",
			Derive(func(b *Argument) {
				b.FixAs[A]("c")
				closedConstant := b.Assume()
				_, atLevel := b.ObtainAs[Nat](
					"c is a constant of some positive level r",
					"∃r:num. 0 < r ∧ c ∈ «constants»(r)",
					BySets(closedConstant, base, finiteK, finite_field.FiniteConstantsUnion.Read(M).At(k)))
				inLevel := b.Have(
					"so it lies in the level r",
					"c ∈ «level»(r)",
					BySets(atLevel, levels))
				b.Show(
					"where σ is the Frobenius of the level",
					By(atLevel, inLevel, glued, frobenii))
			}))
		a.Take(σ)
		a.Show(
			"σ is such an automorphism",
			By(glued, onConstants))
	}),
})}

// ClosedConstantFrobeniusUnique — there is at most one automorphism over L of
// the composite with the closed constants raising each of them to the
// card(k)-th power: two of them agree on L, which both fix, and on the closed
// constants, so on the field these generate
// (field_automorphism.AutomorphismsAgreeOnGenerators).
var ClosedConstantFrobeniusUnique = closedConstantFrobeniusUniqueThm{family.Add(registry.ProofEntry{
	Name: "ClosedConstantFrobeniusUnique",
	Key:  "prop_7facb2574aa3d7e9",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "closedComposite", Text: "constant_composite(M, L, algebraic_elements(M, k))"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀σ τ:permutation(A).",
		Hypotheses: []string{
			"subfield(M, L)",
			"σ ∈ field_automorphisms(M, L, «closedComposite»)",
			"τ ∈ field_automorphisms(M, L, «closedComposite»)",
			"∀c:A. c ∈ algebraic_elements(M, k) ⇒ permutation_map(σ, c) = monoid_pow(M.mul, M.one, c, card(k))",
			"∀c:A. c ∈ algebraic_elements(M, k) ⇒ permutation_map(τ, c) = monoid_pow(M.mul, M.one, c, card(k))",
		},
		Conclusion: "σ = τ",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		σ, τ *Expr[Permutation[A]],
		subL, σAutomorphism, τAutomorphism, σConstants, τConstants Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		closedComposite := a.TermAs[Set[A]]("«closedComposite»")
		inCarrier := a.Have(
			"L and the closed constants lie in M",
			"L ⊆ M.carrier ∧ algebraic_elements(M, k) ⊆ M.carrier",
			BySets(subL, field.SubfieldSubset.At(m, L), algebraic_element.AlgebraicElementsDef.At(m, k)))
		fixes := a.Have(
			"both fix L",
			"∀x:A. x ∈ L ⇒ permutation_map(σ, x) = x ∧ permutation_map(τ, x) = x",
			BySets(
				σAutomorphism,
				τAutomorphism,
				field_automorphism.FieldAutomorphismsDef.At(m, L, closedComposite)))
		a.Show(
			"so they agree on the field L and the closed constants generate",
			By(
				inCarrier,
				σAutomorphism,
				τAutomorphism,
				fixes,
				σConstants,
				τConstants,
				constant_composite.ConstantCompositeDef.At(m, L, closure),
				field_automorphism.AutomorphismsAgreeOnGenerators.Read(M).At(L, L, closure, σ, τ)))
	}),
})}

// ClosedConstantFrobeniusRestricts — such an automorphism σ maps the closed
// constants onto themselves, as the card(k)-th power does
// (finite_field.FrobeniusPermutesClosedConstants); and on the composite of L
// with the field of card(k)^s constants, s > 0, it is a Frobenius of that
// level (ConstantFrobeniusExists), the two agreeing on L and on those
// constants (field_automorphism.AutomorphismsAgreeOnAdjoin). The Frobenius of
// a level has order s and generates its Galois group
// (ConstantFrobeniusGenerator).
var ClosedConstantFrobeniusRestricts = closedConstantFrobeniusRestrictsThm{family.Add(registry.ProofEntry{
	Name: "ClosedConstantFrobeniusRestricts",
	Key:  "prop_9aedd415b34d9233",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "closedComposite", Text: "constant_composite(M, L, algebraic_elements(M, k))"},
			{Name: "constants", Text: "λj:num. finite_constants(field_ring(M), card(k), j)"},
			{Name: "level", Text: "λj:num. constant_composite(M, L, «constants»(j))"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀σ:permutation(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"σ ∈ field_automorphisms(M, L, «closedComposite»)",
			"∀c:A. c ∈ algebraic_elements(M, k) ⇒ permutation_map(σ, c) = monoid_pow(M.mul, M.one, c, card(k))",
		},
		Conclusion: "image(permutation_map(σ), algebraic_elements(M, k)) = algebraic_elements(M, k) ∧ " +
			"(∀s:num. " +
			"    0 < s ⇒ " +
			"    (∃p:permutation(A). " +
			"        p ∈ field_automorphisms(M, L, «level»(s)) ∧ " +
			"        (∀c:A. " +
			"            c ∈ «constants»(s) ⇒ " +
			"            permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))) ∧ " +
			"        (∀x:A. x ∈ «level»(s) ⇒ permutation_map(σ, x) = permutation_map(p, x))))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		σ *Expr[Permutation[A]],
		closed, regular, finiteK, σAutomorphism, σConstants Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		closedComposite := a.TermAs[Set[A]]("«closedComposite»")
		power := a.TermAs[Fun[A, A]]("frobenius_power(field_ring(M), card(k))")
		base := a.Have(
			"k and L are subfields",
			"subfield(M, k) ∧ subfield(M, L)",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		asPower := a.Have(
			"on the closed constants σ is the card(k)-th power",
			"image(permutation_map(σ), algebraic_elements(M, k)) = "+
				"image(frobenius_power(field_ring(M), card(k)), algebraic_elements(M, k))",
			By(
				σConstants,
				finite_field.FrobeniusPowerDef,
				set_image.ImageCongruence.At(a.TermAs[Fun[A, A]]("permutation_map(σ)"), power, closure)))
		permutes := a.Have(
			"which maps them onto themselves",
			"image(permutation_map(σ), algebraic_elements(M, k)) = algebraic_elements(M, k)",
			By(closed, base, finiteK, asPower, finite_field.FrobeniusPermutesClosedConstants.Read(M).At(k)))
		closedField := a.Have(
			"the composite with the closed constants is a subfield holding L",
			"subfield(M, «closedComposite») ∧ L ⊆ «closedComposite»",
			By(
				base,
				algebraic_element.AlgebraicElementsSubfield.Read(M).At(k),
				constant_composite.ConstantCompositeSubfield.Read(M).At(L, closure)))
		levels := a.Have(
			"σ is a Frobenius of each positive level",
			Statement{
				Binders:    "∀s:num.",
				Hypotheses: []string{"0 < s"},
				Conclusion: "∃p:permutation(A). " +
					"    p ∈ field_automorphisms(M, L, «level»(s)) ∧ " +
					"    (∀c:A. c ∈ «constants»(s) ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))) ∧ " +
					"    (∀x:A. x ∈ «level»(s) ⇒ permutation_map(σ, x) = permutation_map(p, x))",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Nat]("s")
				positive := b.Assume()
				constants := b.TermAs[Set[A]]("«constants»(s)")
				level := b.TermAs[Set[A]]("«level»(s)")
				p, frobenius := b.ObtainAs[Permutation[A]](
					"the level has a Frobenius p over L",
					"∃p:permutation(A). "+
						"    p ∈ field_automorphisms(M, L, «level»(s)) ∧ "+
						"    (∀c:A. c ∈ «constants»(s) ⇒ permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k)))",
					By(closed, regular, finiteK, positive, ConstantFrobeniusExists.Read(M).At(k, L, s)))
				inside := b.Have(
					"the level is a subfield, and L and its constants lie "+
						"in it and in the composite with the closed constants",
					"subfield(M, «level»(s)) ∧ "+
						"L ⊆ «closedComposite» ∩ «level»(s) ∧ "+
						"«constants»(s) ⊆ «closedComposite» ∩ «level»(s) ∧ "+
						"«constants»(s) ⊆ algebraic_elements(M, k)",
					BySets(
						closed,
						regular,
						finiteK,
						positive,
						constant_galois.ConstantCompositeData.Read(M).At(L, k, s),
						finite_field.FiniteConstantsInClosure.Read(M).At(k, s),
						constant_composite.ConstantCompositeMono.At(m, L, constants, closure)))
				onConstants := b.Have(
					"σ and p agree on the constants of the level",
					"∀c:A. c ∈ «constants»(s) ⇒ permutation_map(σ, c) = permutation_map(p, c)",
					BySets(σConstants, frobenius, inside))
				agreement := b.Have(
					"so they agree on the field L and those constants generate",
					"∀x:A. x ∈ «level»(s) ⇒ permutation_map(σ, x) = permutation_map(p, x)",
					b.ForEach(func(x *Expr[A]) Action {
						return By(
							frobenius,
							closedField,
							inside,
							σAutomorphism,
							onConstants,
							constant_composite.ConstantCompositeDef.At(m, L, constants),
							field_automorphism.AutomorphismsAgreeOnAdjoin.Read(M).At(
								L, constants, closedComposite, level, σ, p, x))
					}))
				b.Take(p)
				b.Show(
					"p is the Frobenius σ restricts to",
					By(frobenius, agreement))
			}))
		a.Show(
			"σ permutes the closed constants and is a Frobenius of each level",
			By(permutes, levels))
	}),
})}

// ClosedConstantFrobeniusFixedField — the field the r-th power of such an
// automorphism σ fixes, r > 0, is the composite of L with the field of
// card(k)^r constants. A point of the composite with the closed constants
// lies in some level r·d (constant_composite.ClosedConstantCompositeUnion).
// There σ is a Frobenius p of the level (ClosedConstantFrobeniusRestricts),
// which keeps the level, so σ^r is p^r there; and p^r fixes exactly the
// level r (ConstantFrobeniusPowerFixedField).
var ClosedConstantFrobeniusFixedField = closedConstantFrobeniusFixedFieldThm{family.Add(registry.ProofEntry{
	Name: "ClosedConstantFrobeniusFixedField",
	Key:  "prop_1fe6d20bff38cf26",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "closedComposite", Text: "constant_composite(M, L, algebraic_elements(M, k))"},
			{Name: "constants", Text: "λj:num. finite_constants(field_ring(M), card(k), j)"},
			{Name: "level", Text: "λj:num. constant_composite(M, L, «constants»(j))"},
		},
		Binders: "∀M:field_on(A). ∀k L:set(A). ∀σ:permutation(A). ∀r:num.",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"regular_function_field(M, k, L)",
			"finite(k)",
			"σ ∈ field_automorphisms(M, L, «closedComposite»)",
			"∀c:A. c ∈ algebraic_elements(M, k) ⇒ permutation_map(σ, c) = monoid_pow(M.mul, M.one, c, card(k))",
			"0 < r",
		},
		Conclusion: "fixed_field(«closedComposite», {permutation_pow(σ, r)}) = «level»(r)",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k, L *Expr[Set[A]],
		σ *Expr[Permutation[A]],
		r *Expr[Nat],
		closed, regular, finiteK, σAutomorphism, σConstants, positive Fact,
	) {
		m := a.TermAs[FieldOps[A]]("M")
		ring := field.RingOn.Read(M)
		q := a.TermAs[Nat]("card(k)")
		closure := a.TermAs[Set[A]]("algebraic_elements(M, k)")
		closedComposite := a.TermAs[Set[A]]("«closedComposite»")
		base := a.Have(
			"k and L are subfields",
			"subfield(M, k) ∧ subfield(M, L)",
			By(a.Unfolded(regular, function_field.RegularFunctionFieldDef)))
		restricts := ClosedConstantFrobeniusRestricts.Read(M).At(k, L, σ)
		atLevel := a.Have(
			"in a level r·d, the points σ^r fixes are those of the level r",
			Statement{
				Binders:    "∀d:num. ∀x:A.",
				Hypotheses: []string{"0 < d", "x ∈ «level»(r * d)"},
				Conclusion: "x ∈ «level»(r) ⇔ permutation_map(permutation_pow(σ, r), x) = x",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				x := b.FixAs[A]("x")
				given := b.Assume()
				level := b.TermAs[Set[A]]("«level»(r * d)")
				product := b.Have(
					"r·d is positive",
					"0 < r * d",
					ByArith(positive, given))
				p, frobenius := b.ObtainAs[Permutation[A]](
					"σ is a Frobenius p of the level r·d",
					"∃p:permutation(A). "+
						"    p ∈ field_automorphisms(M, L, «level»(r * d)) ∧ "+
						"    (∀c:A. "+
						"        c ∈ «constants»(r * d) ⇒ "+
						"        permutation_map(p, c) = monoid_pow(M.mul, M.one, c, card(k))) ∧ "+
						"    (∀y:A. y ∈ «level»(r * d) ⇒ permutation_map(σ, y) = permutation_map(p, y))",
					By(closed, regular, finiteK, σAutomorphism, σConstants, product, restricts))
				keeps := b.Have(
					"p keeps the level",
					"∀y:A. y ∈ «level»(r * d) ⇒ permutation_map(p, y) ∈ «level»(r * d)",
					BySets(frobenius, field_automorphism.AutomorphismMapsInto.Inst[A]().At(m, L, level, p)))
				power := b.Have(
					"so σ^r is p^r there",
					"permutation_map(permutation_pow(σ, r), x) = permutation_map(permutation_pow(p, r), x)",
					By(
						given,
						keeps,
						frobenius,
						symmetric_group.PermutationPowerAgrees.At(
							σ, b.TermAs[Fun[A, A]]("permutation_map(p)"), level, r, x),
						symmetric_group.PermutationPowerMap.At(p, r, x)))
				fixed := b.Have(
					"and p^r fixes exactly the level r",
					"fixed_field(«level»(r * d), {permutation_pow(p, r)}) = «level»(r)",
					By(
						closed,
						regular,
						finiteK,
						positive,
						given,
						frobenius,
						ConstantFrobeniusPowerFixedField.Read(M).At(k, L, r, d, p)))
				fixedPoint := b.Have(
					"x lies in the field p^r fixes exactly when p^r fixes it",
					"x ∈ fixed_field(«level»(r * d), {permutation_pow(p, r)}) ⇔ "+
						"permutation_map(permutation_pow(p, r), x) = x",
					Simp(Fwd(field_automorphism.FixedFieldDef)),
					BySets(given))
				b.Show(
					"so x lies in the level r exactly when σ^r fixes it",
					By(power, fixed, fixedPoint))
			}))
		cofinal := a.Have(
			"every point of the composite with the closed constants lies in a level r·d",
			"∀x:A. x ∈ «closedComposite» ⇒ ∃d:num. 0 < d ∧ x ∈ «level»(r * d)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				member := b.Assume()
				d, atD := b.ObtainAs[Nat](
					"x lies in some positive level d",
					"∃d:num. 0 < d ∧ x ∈ «level»(d)",
					BySets(
						closed,
						base,
						finiteK,
						member,
						constant_composite.ClosedConstantCompositeUnion.Read(M).At(L, k)))
				product := b.TermAs[Nat]("r * d")
				b.Take(d)
				grows := b.Have(
					"the level d lies in the level r·d",
					"«level»(d) ⊆ «level»(r * d)",
					By(
						nat_divides.DividesOwnMultiple.At(d, r),
						finite_field.FiniteConstantsMono.Read(ring).At(q, d, product),
						constant_composite.ConstantCompositeMono.At(
							m, L, b.TermAs[Set[A]]("«constants»(d)"), b.TermAs[Set[A]]("«constants»(r * d)"))))
				b.Show(
					"carry x into the level r·d",
					BySets(atD, grows))
			}))
		within := a.Have(
			"the level r lies in the composite with the closed constants",
			"«level»(r) ⊆ «closedComposite»",
			By(
				base,
				finiteK,
				positive,
				finite_field.FiniteConstantsInClosure.Read(M).At(k, r),
				constant_composite.ConstantCompositeMono.At(m, L, a.TermAs[Set[A]]("«constants»(r)"), closure)))
		criterion := a.Have(
			"so a point of the composite with the closed constants "+
				"lies in the level r exactly when σ^r fixes it",
			"∀x:A. x ∈ «closedComposite» ⇒ (x ∈ «level»(r) ⇔ permutation_map(permutation_pow(σ, r), x) = x)",
			By(cofinal, atLevel))
		a.Show(
			"which is to say σ^r fixes exactly the level r",
			BySets(
				within,
				criterion,
				field_automorphism.FixedFieldDef.At(
					closedComposite, a.TermAs[Set[Permutation[A]]]("{permutation_pow(σ, r)}"))))
	}),
})}
