package curve_point_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_point_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair_twist"
	"github.com/euc-ai/xugo/library/proofs/scheme/regular_point"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AffinePointCharacters — a closed point P of a curve over the line, regular
// when it is closed, lies in the chart A₀ exactly when it is the point of a
// character of A₀ fixing the constants, and its residue map is then such a
// character. A regular point is rational, a rational point on A₀ is the point
// of a character, and a rational point is a closed point of degree one.
var AffinePointCharacters = affinePointCharactersThm{family.Add(registry.ProofEntry{
	Name: "AffinePointCharacters",
	Key:  "prop_f5cff6af8f7531ce",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "rational", Text: "biaffine_rational_point(«overlap», k, A₀, A₁, P)"},
			{Name: "regular", Text: "biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)"},
			{Name: "ev", Text: "regular_point_evaluation(field_ring(L), k, A₀, A₁, P)"},
			{Name: "ker", Text: "λh:(A → A). ring_kernel(L.zero, A₀, h)"},
			{Name: "point", Text: "λh:(A → A). («ker»(h), A₁ ∩ ideal_span(«overlap», «ker»(h)))"},
			{Name: "realizes", Text: "λh:(A → A). " +
				"    chart_character(L, k, A₀, h) ∧ P = character_point(L, A₀, A₁, A₀₁, h)"},
			{Name: "unfolded", Text: "λh:(A → A). " +
				"    ring_homomorphism(«chart», «scalars», h) ∧ (∀c:A. c ∈ k ⇒ h(c) = c) ∧ P = «point»(h)"},
		},
		Binders:    "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀P:prod(set(A), set(A)).",
		Hypotheses: []string{"curve_over_line(L, k, t, A₀, A₁, A₀₁)", "«scPoint»(P) ⇒ «regular»"},
		Conclusion: "(«scPoint»(P) ∧ fst(P) ≠ A₀ ⇔ ∃h:(A → A). «realizes»(h)) ∧ " +
			"(«scPoint»(P) ∧ fst(P) ≠ A₀ ⇒ «realizes»(«ev»))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		P *Expr[Prod[Set[A], Set[A]]],
		curve, condition Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		overlap := a.TermAs[RingOps[A]]("«overlap»")
		charts := a.Have(
			"the two chart rings form the biaffine datum",
			"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		constants := a.Have(
			"the constants lie in both charts",
			"subfield(L, k) ∧ k ⊆ A₀ ∧ k ⊆ A₁",
			BySets(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		fieldK := a.Have(
			"the constants form a field in the overlap",
			"ring_subfield(«overlap», L.inv, k)",
			By(constants, field.SubfieldRingSubfield.Read(L).At(k, A01)))
		rings := a.Have(
			"the overlap ring restricted to the chart and to the constants "+
				"is the chart ring and the constant ring, and its zero is L's",
			"restrict_ring(«overlap», A₀) = «chart» ∧ "+
				"restrict_ring(«overlap», k) = «scalars» ∧ "+
				"«overlap».zero = L.zero",
			By(
				module_record.RestrictRingTwice.At(ring, A01, A0),
				module_record.RestrictRingTwice.At(ring, A01, k),
				module_record.RestrictRingDef.At(ring, A01),
				field.FieldRingDef.At(a.TermAs[FieldOps[A]]("L"))))
		rational := a.Have(
			"a regular closed point is rational",
			"«scPoint»(P) ⇒ «rational»",
			By(condition, lattice_pair_twist.BiaffineRegularPointDef.At(ring, k, A0, A1, A01, P)))
		closed := a.Have(
			"a rational point is a closed point, of degree one",
			"«rational» ⇒ «scPoint»(P)",
			By(curve, smooth_curve.DegreeOneClosedPointsRational.Read(L).At(k, A0, A1, A01, t, P)))
		equiv := a.Have(
			"rational points on the first chart are the points of characters",
			"«rational» ∧ fst(P) ≠ A₀ ⇔ ∃h:(A → A). «unfolded»(h)",
			By(
				rings,
				charts,
				fieldK,
				constants,
				biaffine_rational_point.RationalPointHomomorphism.At(
					overlap,
					A0,
					A1,
					t,
					a.TermAs[A]("L.inv(t)"),
					k,
					a.TermAs[Fun[A, A]]("L.inv"),
					P)))
		canonical := a.Have(
			"the regular residue map realizes every first-chart closed point",
			"«scPoint»(P) ∧ fst(P) ≠ A₀ ⇒ «unfolded»(«ev»)",
			Derive(func(b *Argument) {
				given := b.Assume()
				_, point := b.ObtainAs[Fun[A, A]](
					"some character realizes the point",
					"∃h:(A → A). «unfolded»(h)",
					By(given, equiv, rational),
					Named("h"))
				components := b.Have(
					"the first point ideal is its character kernel",
					"fst(P) = «ker»(h)",
					By(
						Normalized,
						point,
						pairs.Fst.At(
							b.TermAs[Set[A]]("«ker»(h)"),
							b.TermAs[Set[A]]("A₁ ∩ ideal_span(«overlap», «ker»(h))"))))
				residue := b.Have(
					"the regular evaluation is a character with that same kernel",
					"ring_homomorphism(«chart», «scalars», «ev») ∧ (∀c:A. c ∈ k ⇒ «ev»(c) = c) ∧ «ker»(«ev») = fst(P)",
					By(given, condition, curve, regular_point.AffineChartResidue.Read(L).At(k, A0, A1, A01, t, P)))
				b.Show(
					"the point pair depends only on its first kernel",
					By(point, components, residue))
			}))
		a.Show(
			"the closed points on the first chart are the rational ones "+
				"there, the points of characters, and the residue map realizes each",
			Unfold(smooth_curve.ChartCharacterDef),
			Unfold(smooth_curve.CharacterPointDef),
			By(rational, closed, equiv, canonical))
	}),
})}

// CharacterIdealPolynomialFamilies — on a curve over the line, when
// polynomials Q over k read the characters of A₀ at their residues ρ, there are
// polynomial families H on t and the basis E of A₀, and G on t⁻¹ and the basis F
// of A₁, whose values at ρ span the two ideals of the point of such a character
// h: its kernel is spanned by H at ρ, and its second ideal is A₁ when h(t) = 0
// and is spanned by G at ρ when ρ(i) inverts h(t).
var CharacterIdealPolynomialFamilies = characterIdealPolynomialFamiliesThm{family.Add(registry.ProofEntry{
	Name: "CharacterIdealPolynomialFamilies",
	Key:  "prop_32e77ee920925fe6",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "secondChart", Text: "restrict_ring(field_ring(L), A₁)"},
			{Name: "lineRing", Text: "λw:A. " +
				"    restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, w))"},
			{Name: "vectors", Text: "λT:set(A). restrict_module(regular_module(field_ring(L)), T)"},
			{Name: "firstGenerators", Text: "{z:A | z = t ∨ z ∈ E}"},
			{Name: "secondGenerators", Text: "{z:A | z = L.inv(t) ∨ z ∈ F}"},
			{Name: "valueAt", Text: "λρ:(num → A). λz:A. polynomial_value(«scalars», Q(z), ρ)"},
			{Name: "valid", Text: "λρ:(num → A). ∀j:num. j ∈ S ⇒ ρ(j) ∈ k"},
			{Name: "fixes", Text: "λh:(A → A). ∀c:A. c ∈ k ⇒ h(c) = c"},
			{Name: "input", Text: "λh:(A → A). λρ:(num → A). " +
				"    chart_character(L, k, A₀, h) ∧ «valid»(ρ) ∧ (∀z:A. z ∈ A₀ ⇒ h(z) = «valueAt»(ρ, z))"},
			{Name: "ker", Text: "λh:(A → A). ring_kernel(L.zero, A₀, h)"},
			{Name: "other", Text: "λh:(A → A). A₁ ∩ ideal_span(«overlap», «ker»(h))"},
			{Name: "polynomialFamily", Text: "λR:ring_ops(A). λJ:set(A). λH:(A → (num → num) → A). ∀z:A. " +
				"    z ∈ J ⇒ H(z) ∈ polynomial_algebra(R, S)"},
			{Name: "idealAt", Text: "λR:ring_ops(A). λJ:set(A). λH:(A → (num → num) → A). λρ:(num → A). " +
				"    ideal_span(R, image(λz:A. polynomial_value(R, H(z), ρ), J))"},
			{Name: "clear", Text: "λm:num. λz:A. " +
				"    «overlap».mul(monoid_pow(«overlap».mul, «overlap».one, t, m), z)"},
			{Name: "pow", Text: "λc:A. λm:num. monoid_pow(L.mul, L.one, c, m)"},
		},
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁ E F:set(A). " +
			"∀t:A. " +
			"∀S:set(num). " +
			"∀i:num. " +
			"∀Q:(A → (num → num) → A).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"module_on(«lineRing»(t), «vectors»(A₀))",
			"module_on(«lineRing»(L.inv(t)), «vectors»(A₁))",
			"module_basis(«lineRing»(t), «vectors»(A₀), E)",
			"module_basis(«lineRing»(L.inv(t)), «vectors»(A₁), F)",
			"i ∈ S",
			"∀z:A. z ∈ A₀ ⇒ Q(z) ∈ polynomial_algebra(«scalars», S)",
		},
		Conclusion: "∃H G:(A → (num → num) → A). " +
			"    «polynomialFamily»(«chart», «firstGenerators», H) ∧ " +
			"    «polynomialFamily»(«secondChart», «secondGenerators», G) ∧ " +
			"    (∀h:(A → A). ∀ρ:(num → A). " +
			"        «input»(h, ρ) ⇒ " +
			"        fst(character_point(L, A₀, A₁, A₀₁, h)) = «idealAt»(«chart», «firstGenerators», H, ρ) ∧ " +
			"        (h(t) = L.zero ⇒ snd(character_point(L, A₀, A₁, A₀₁, h)) = A₁) ∧ " +
			"        (h(t) ≠ L.zero ∧ L.mul(h(t), ρ(i)) = L.one ⇒ " +
			"            snd(character_point(L, A₀, A₁, A₀₁, h)) = " +
			"            «idealAt»(«secondChart», «secondGenerators», G, ρ)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01, E, F *Expr[Set[A]],
		t *Expr[A],
		S *Expr[Set[Nat]],
		i *Expr[Nat],
		Q *Arrow[A, Fun[Fun[Nat, Nat], A]],
		curve, mod0, mod1, basis0, basis1, slot, polys Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		fieldL := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		overlap := a.TermAs[RingOps[A]]("«overlap»")
		scalars := a.TermAs[RingOps[A]]("«scalars»")
		chart := a.TermAs[RingOps[A]]("«chart»")
		inverse := a.TermAs[A]("L.inv(t)")
		firstLine := a.TermAs[RingOps[A]]("«lineRing»(t)")
		secondLine := a.TermAs[RingOps[A]]("«lineRing»(L.inv(t))")
		firstVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(A₀)")
		secondVectors := a.TermAs[module_record.ModuleOps[A, A]]("«vectors»(A₁)")
		charts := a.Have(
			"the two charts form a biaffine datum over the constants",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"subring(field_ring(L), A₀₁) ∧ "+
				"biaffine(«overlap», A₀, A₁, t, L.inv(t)) ∧ "+
				"t ∈ A₀ ∧ "+
				"L.inv(t) ∈ A₁ ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁",
			BySets(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		restrictions := a.Have(
			"the overlap ring restricted to the constants and to the charts "+
				"is the constant and chart rings, with L's zero, one and product",
			"restrict_ring(«overlap», k) = «scalars» ∧ "+
				"restrict_ring(«overlap», A₀) = «chart» ∧ "+
				"restrict_ring(«overlap», A₁) = «secondChart» ∧ "+
				"«overlap».zero = L.zero ∧ "+
				"«overlap».one = L.one ∧ "+
				"«overlap».mul = L.mul ∧ "+
				"«vectors»(A₀).carrier = A₀ ∧ "+
				"«vectors»(A₁).carrier = A₁ ∧ "+
				"«chart».carrier = A₀ ∧ "+
				"«scalars».carrier = k",
			Simp(
				Fwd(module_record.RestrictRingTwice),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldRingDef)),
			Basic())
		generators := a.Have(
			"the two bases lie in and span their respective charts",
			"E ⊆ A₀ ∧ "+
				"F ⊆ A₁ ∧ "+
				"module_span(«lineRing»(t), «vectors»(A₀), E) = A₀ ∧ "+
				"module_span(«lineRing»(L.inv(t)), «vectors»(A₁), F) = A₁",
			By(
				restrictions,
				basis0,
				basis1,
				linear_independence.ModuleBasisDef.At(firstLine, firstVectors, E),
				linear_independence.ModuleBasisDef.At(secondLine, secondVectors, F),
				linear_independence.BasisInCarrier.At(firstLine, firstVectors, E),
				linear_independence.BasisInCarrier.At(secondLine, secondVectors, F)))
		inside := a.Have(
			"the two generator index sets are subsets of the corresponding charts",
			"«firstGenerators» ⊆ A₀ ∧ «secondGenerators» ⊆ A₁",
			BySets(charts, generators))
		forward := a.Have(
			"the first residue polynomials apply to its full generating family",
			"∀z:A. z ∈ «firstGenerators» ⇒ Q(z) ∈ polynomial_algebra(«scalars», S)",
			BySets(inside, polys))
		H, first := a.UnpackAs[Fun[A, poly]](
			GroupPremises(
				L,
				charts,
				mod0,
				generators,
				slot,
				forward,
				At(
					rational_point_ideal.ParametricChartIdeal,
					fieldL,
					k,
					A0,
					E,
					t,
					S,
					i,
					a.TermAs[Fun[A, Nat]]("λz:A. 0"),
					Q)),
			"H")
		firstLaws := a.Conjuncts(
			first,
			"the first generators are chart polynomials with the prescribed values",
			"their specializations generate the character kernel")
		overlapData := a.Have(
			"the overlap is a domain and the constants form a field in it",
			"integral_domain_on(«overlap») ∧ ring_subfield(«overlap», L.inv, k)",
			By(
				charts,
				L,
				integral_domain.SubringOfFieldDomain.At(fieldL, A01),
				field.SubfieldRingSubfield.Read(L).At(k, A01)))
		throughOverlap := a.Have(
			"the polynomials Q have their coefficients in the overlap's constant ring",
			"∀z:A. z ∈ A₀ ⇒ Q(z) ∈ polynomial_algebra(restrict_ring(«overlap», k), S)",
			By(Normalized, restrictions, polys))
		n, transition := a.UnpackAs[Fun[A, Nat]](
			GroupPremises(
				charts,
				overlapData,
				slot,
				throughOverlap,
				At(
					biaffine_rational_point.TransitionCoordinateRows,
					overlap,
					A0,
					A1,
					t,
					inverse,
					k,
					a.TermAs[Fun[A, A]]("L.inv"),
					S,
					i,
					Q)),
			"n")
		secondLaws := a.Conjuncts(
			transition,
			"denominator clearing gives numerator polynomials",
			"the overlap character reads their values")
		numerators := a.TermAs[Fun[A, poly]]("λz:A. Q(«clear»(n(z), z))")
		opposite := a.Have(
			"the numerator polynomials apply to the second generator family",
			"∀z:A. z ∈ «secondGenerators» ⇒ Q(«clear»(n(z), z)) ∈ polynomial_algebra(«scalars», S)",
			a.ForEach(func(z *Expr[A]) Action { return BySets(restrictions, inside, secondLaws[0].At(z)) }))
		G, second := a.UnpackAs[Fun[A, poly]](
			GroupPremises(
				L,
				charts,
				mod1,
				generators,
				slot,
				opposite,
				At(rational_point_ideal.ParametricChartIdeal, fieldL, k, A1, F, inverse, S, i, n, numerators)),
			"G")
		otherLaws := a.Conjuncts(
			second,
			"the second generators are chart polynomials with their prescribed values",
			"their specializations generate the second character kernel")
		a.Take(H)
		a.Take(G)
		both := a.Have(
			"both polynomial families use fixed chart index sets",
			"«polynomialFamily»(«chart», «firstGenerators», H) ∧ "+
				"«polynomialFamily»(«secondChart», «secondGenerators», G)",
			By(firstLaws[0], otherLaws[0]))
		laws := a.Have(
			"for every first-chart character, H and G at its residues span the two ideals of its point",
			Statement{
				Binders:    "∀h:(A → A). ∀ρ:(num → A).",
				Hypotheses: []string{"«input»(h, ρ)"},
				Conclusion: "fst(character_point(L, A₀, A₁, A₀₁, h)) = " +
					"«idealAt»(«chart», «firstGenerators», H, ρ) ∧ " +
					"(h(t) = L.zero ⇒ snd(character_point(L, A₀, A₁, A₀₁, h)) = A₁) ∧ " +
					"(h(t) ≠ L.zero ∧ L.mul(h(t), ρ(i)) = L.one ⇒ " +
					"    snd(character_point(L, A₀, A₁, A₀₁, h)) = «idealAt»(«secondChart», «secondGenerators», G, ρ))",
			},
			Derive(func(b *Argument) {
				h := b.FixAs[Fun[A, A]]("h")
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				given := b.Unfolded(b.Assume(), smooth_curve.ChartCharacterDef)
				direct := b.Have(
					"the zeroth powers leave the first residue values unchanged",
					"∀z:A. z ∈ «firstGenerators» ⇒ h(z) = L.mul(«pow»(ρ(i), 0), «valueAt»(ρ, z))",
					Derive(func(d *Argument) {
						z := d.FixAs[A]("z")
						inJ := d.Assume()
						u := d.Have(
							"the generator lies in the first chart",
							"z ∈ A₀",
							BySets(inside, inJ))
						inK := d.Have(
							"the character value lies in the constants",
							"h(z) ∈ k",
							By(given, u, restrictions, ring_homomorphism.MapIn.At(chart, scalars, h, z)))
						inL := d.Have(
							"the character value lies in the function field",
							"h(z) ∈ L.carrier",
							BySets(charts, inK, field.SubfieldDef.At(fieldL, k)))
						d.Show(
							"the empty power is one and the character value is the numerator",
							Simp(Fwd(comm_monoid.MonoidPowDef)),
							By(
								Normalized,
								u,
								given,
								inL,
								field.FieldRingDef.At(fieldL),
								comm_ring.MulMonoidOn.At(ring),
								field.RingOn.Read(L),
								comm_monoid.LeftIdentityOn.At(
									d.TermAs[Set[A]]("L.carrier"),
									d.TermAs[Op[A]]("L.mul"),
									d.TermAs[A]("L.one"),
									d.TermAs[A]("h(z)"))))
					}))
				left := b.Have(
					"the specialized first family generates the kernel",
					"«ker»(h) = «idealAt»(«chart», «firstGenerators», H, ρ)",
					By(given, direct, firstLaws[1].At(rho, h)))
				matches := b.Have(
					"the character and parameter tuple also match through the overlap",
					"ring_homomorphism(restrict_ring(«overlap», A₀), restrict_ring(«overlap», k), h) ∧ "+
						"«fixes»(h) ∧ "+
						"«valid»(ρ) ∧ "+
						"(∀u:A. u ∈ A₀ ⇒ h(u) = polynomial_value(restrict_ring(«overlap», k), Q(u), ρ))",
					By(Normalized, restrictions, given))
				cases := b.Conjuncts(
					GroupPremises(matches, secondLaws[1].At(h, rho)),
					"above zero the second ideal is the whole chart",
					"on the overlap the residues come from the numerator polynomials")
				right := b.Have(
					"away from zero the second family generates the opposite chart ideal",
					Statement{
						Hypotheses: []string{"h(t) ≠ L.zero", "L.mul(h(t), ρ(i)) = L.one"},
						Conclusion: "«other»(h) = «idealAt»(«secondChart», «secondGenerators», G, ρ)",
					},
					Derive(func(d *Argument) {
						nz := d.Assume()
						beta, character := d.ObtainAs[Fun[A, A]](
							"the character extends to the overlap and restricts to a character b of the second chart",
							"∃b:(A → A). "+
								"    ring_homomorphism(restrict_ring(«overlap», A₁), restrict_ring(«overlap», k), b) ∧ "+
								"    «fixes»(b) ∧ "+
								"    A₁ ∩ ideal_span(«overlap», ring_kernel(«overlap».zero, A₀, h)) = "+
								"    ring_kernel(«overlap».zero, A₁, b) ∧ "+
								"    (∀z:A. "+
								"        z ∈ A₁ ⇒ "+
								"        b(z) = "+
								"        «overlap».mul(monoid_pow(«overlap».mul, «overlap».one, ρ(i), n(z)), "+
								"            polynomial_value(restrict_ring(«overlap», k), Q(«clear»(n(z), z)), ρ)))",
							By(nz, restrictions, cases[1]),
							Named("b"))
						parts := d.Conjuncts(
							character,
							"restriction is a character on the opposite chart",
							"it fixes the constants",
							"its kernel is the point ideal on that chart",
							"its values are the specialized numerator polynomials")
						hom := d.Have(
							"the second chart character acts over the original constants",
							"ring_homomorphism(«secondChart», «scalars», b)",
							By(Normalized, restrictions, parts[0]))
						nums := d.Have(
							"the denominator-corrected values are the second chart residues",
							Statement{
								Binders:    "∀z:A.",
								Hypotheses: []string{"z ∈ «secondGenerators»"},
								Conclusion: "b(z) = L.mul(«pow»(ρ(i), n(z)), polynomial_value(«scalars», Q(«clear»(n(z), z)), ρ))",
							},
							d.ForEach(func(z *Expr[A]) Action { return BySets(restrictions, inside, parts[3].At(z)) }))
						ker := d.Have(
							"the opposite chart family generates this character kernel",
							"ring_kernel(L.zero, A₁, b) = «idealAt»(«secondChart», «secondGenerators», G, ρ)",
							By(given, hom, parts[1], nums, otherLaws[1].At(rho, beta)))
						d.Show(
							"so the kernel of b is the second ideal of the point",
							By(restrictions, ker, parts[2]))
					}))
				kernel := b.TermAs[Set[A]]("«ker»(h)")
				other := b.TermAs[Set[A]]("«other»(h)")
				components := b.Have(
					"the point of h is its kernel with the meet of A₁ and the kernel's span",
					"fst(character_point(L, A₀, A₁, A₀₁, h)) = «ker»(h) ∧ "+
						"snd(character_point(L, A₀, A₁, A₀₁, h)) = «other»(h)",
					By(
						smooth_curve.CharacterPointDef.At(fieldL, A0, A1, A01, h),
						pairs.Fst.At(kernel, other),
						pairs.Snd.At(kernel, other)))
				b.Show(
					"the first ideal and both cases for the second ideal follow",
					By(left, cases[0], right, components))
			}))
		a.Show(
			"these two fixed polynomial families describe the chart ideals",
			By(both, laws))
	}),
})}

// AffinePointCoordinateTuple — the residues of a regular point P in the chart
// A₀ fill a tuple of constants: the residue of t in slot 0, the residue of each
// indexed element z of A₀ in its slot, and the inverse of the residue of t in
// slot 1 when that residue is not zero.
var AffinePointCoordinateTuple = affinePointCoordinateTupleThm{family.Add(registry.ProofEntry{
	Name: "AffinePointCoordinateTuple",
	Key:  "prop_761764247de471ff",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "ev", Text: "regular_point_evaluation(field_ring(L), k, A₀, A₁, P)"},
		},
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁ E:set(A). " +
			"∀t:A. " +
			"∀slot:(A → num). " +
			"∀P:prod(set(A), set(A)).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)",
			"fst(P) ≠ A₀",
			"E ⊆ A₀",
			"injective_on(E, slot)",
			"∀z:A. z ∈ E ⇒ slot(z) ≠ 0 ∧ slot(z) ≠ 1",
		},
		Conclusion: "∃v:(num → A). " +
			"    (∀n:num. v(n) ∈ k) ∧ " +
			"    v(0) = «ev»(t) ∧ " +
			"    (∀z:A. z ∈ E ⇒ v(slot(z)) = «ev»(z)) ∧ " +
			"    (v(0) = L.zero ∨ L.mul(v(0), v(1)) = L.one)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01, E *Expr[Set[A]],
		t *Expr[A],
		slot *Arrow[A, Nat],
		P *Expr[Prod[Set[A], Set[A]]],
		data Fact,
	) {
		l := a.TermAs[FieldOps[A]]("L")
		ev := a.TermAs[Fun[A, A]]("«ev»")
		c := a.TermAs[A]("«ev»(t)")
		base := a.Have(
			"the first chart contains the coordinate and the constants form a subfield",
			"subfield(L, k) ∧ t ∈ A₀",
			By(data, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		character := a.Have(
			"the residue map is a character on the first chart",
			"ring_homomorphism(«chart», «scalars», «ev»)",
			By(data, regular_point.AffineChartResidue.Read(L).At(k, A0, A1, A01, t, P)))
		values := a.Have(
			"the coordinate and indexed elements have constant residues",
			"«ev»(t) ∈ k ∧ (∀z:A. z ∈ E ⇒ «ev»(z) ∈ k)",
			BySets(
				data,
				base,
				character,
				At(
					ring_homomorphism.MapIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
					a.TermAs[RingOps[A]]("«chart»"),
					a.TermAs[RingOps[A]]("«scalars»"),
					ev)))
		inverse := a.Have(
			"the inverse residue is a constant",
			"L.inv(«ev»(t)) ∈ k",
			By(base, values, field.SubfieldInv.At(l, k, c)))
		product := a.Have(
			"a nonzero residue times its inverse is one",
			"«ev»(t) ≠ L.zero ⇒ L.mul(«ev»(t), L.inv(«ev»(t))) = L.one",
			BySets(L, base, values, field.SubfieldDef.At(l, k), At(field.MulRightInverseOn.Inst[A](), l, c)))
		distinct := a.Have(
			"the first two slots are distinct",
			"0 ≠ 1",
			ByArith())
		_, tuple := a.Obtain(
			"a tuple of constants holds the two distinguished values "+
				"in slots 0 and 1 and the indexed residues in theirs",
			"∃v:(num → A). "+
				"    (∀n:num. v(n) ∈ k) ∧ "+
				"    v(0) = «ev»(t) ∧ "+
				"    v(1) = L.inv(«ev»(t)) ∧ "+
				"    (∀z:A. z ∈ E ⇒ v(slot(z)) = «ev»(z))",
			By(
				data,
				values,
				inverse,
				distinct,
				At(
					functions.TwoReservedTupleValues,
					E,
					k,
					slot,
					ev,
					c,
					a.TermAs[A]("L.inv(«ev»(t))"),
					a.TermAs[Nat]("0"),
					a.TermAs[Nat]("1"))))
		a.Show(
			"the residue of t is zero, or its product with slot 1 is one",
			By(tuple, product))
	}),
})}

// CharacterCoordinateDifferences — the coordinate differences of a character
// lie in the ideals of its point. A character h of A₀ fixing the constants
// kills t − h(t); and when h(t)d = 1 it extends to a character b of the
// overlap whose kernel on A₁ is the second ideal of the point of h
// (AffineCharacterTransition), b takes t⁻¹ to d, and so kills t⁻¹ − d.
var CharacterCoordinateDifferences = characterCoordinateDifferencesThm{family.Add(registry.ProofEntry{
	Name: "CharacterCoordinateDifferences",
	Key:  "prop_7a2d1f480d3caf0f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀h:(A → A). ∀d:A.",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"chart_character(L, k, A₀, h)",
			"d ∈ k",
		},
		Conclusion: "t - h(t) ∈ fst(character_point(L, A₀, A₁, A₀₁, h)) ∧ " +
			"(h(t) * d = L.one ⇒ h(t) ≠ L.zero ∧ L.inv(t) - d ∈ snd(character_point(L, A₀, A₁, A₀₁, h)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		h *Arrow[A, A],
		d *Expr[A],
		curve, chartCharacter, dIn Fact,
	) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		chart := a.TermAs[RingOps[A]]("«chart»")
		overlap := a.TermAs[RingOps[A]]("«overlap»")
		scalars := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), k)")
		inverse := a.TermAs[A]("L.inv(t)")
		value := a.TermAs[A]("h(t)")
		opened := a.Conjuncts(
			a.Unfolded(chartCharacter, smooth_curve.ChartCharacterDef),
			"h is a ring map from A₀ to the constants",
			"h fixes the constants")
		character, fixes := opened[0], opened[1]
		datum := a.Have(
			"the charts are subrings of L holding the constants, t lies "+
				"in A₀ and its inverse in A₁, a biaffine datum on the overlap",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"subring(field_ring(L), A₁) ∧ "+
				"A₁ ⊆ A₀₁ ∧ "+
				"k ⊆ A₀ ∧ "+
				"k ⊆ A₁ ∧ "+
				"t ∈ A₀ ∧ "+
				"L.inv(t) ∈ A₁ ∧ "+
				"biaffine(«overlap», A₀, A₁, t, L.inv(t))",
			BySets(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		residue := a.Have(
			"h(t) is a constant, and t, h(t) and d lie in L",
			"h(t) ∈ k ∧ t ∈ L.carrier ∧ h(t) ∈ L.carrier ∧ d ∈ L.carrier",
			BySets(
				character,
				datum,
				dIn,
				ring_homomorphism.MapIn.At(chart, scalars, h, t),
				comm_ring.SubringSubset.At(ring, A0)))
		kills := a.Have(
			"h kills t − h(t)",
			"h(t - h(t)) = L.zero",
			By(datum, character, fixes, rational_point_ideal.PointKillsDifference.Read(L).At(k, A0, h, t)))
		sub := a.Have(
			"t − h(t) is t + −h(t), the form the subring laws close",
			"t - h(t) = t + -h(t)",
			ByArith(L, residue))
		inChart := a.Have(
			"which lies in A₀",
			"t + -h(t) ∈ A₀",
			BySets(
				residue,
				datum,
				field.FieldRingDef.At(fieldL),
				comm_ring.SubringNeg.At(ring, A0, value),
				comm_ring.SubringAdd.At(ring, A0, t, a.TermAs[A]("-h(t)"))))
		first := a.Have(
			"so t − h(t) lies in the kernel of h",
			"t - h(t) ∈ ring_kernel(L.zero, A₀, h)",
			BySets(kills, sub, inChart, ring_homomorphism.RingKernelDef.At(a.TermAs[A]("L.zero"), A0, h)))
		unit := a.Have(
			"when h(t)d = 1, h(t) is nonzero and t⁻¹ − d lies in the second ideal of the point of h",
			Statement{
				Hypotheses: []string{"h(t) * d = L.one"},
				Conclusion: "h(t) ≠ L.zero ∧ L.inv(t) - d ∈ A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, h))",
			},
			Derive(func(b *Argument) {
				inverts := b.Assume()
				nonzero := b.Have(
					"h(t) has an inverse, so it is nonzero",
					"h(t) ≠ L.zero",
					By(
						residue,
						inverts,
						field.FieldRingDef.At(fieldL),
						At(comm_ring.MulLeftZeroOn.Read(field.RingOn.Read(L)), d),
						field.OneNotZeroOn.Read(L)))
				inOverlap := b.Have(
					"A₁ is a subring of the overlap, where k is a subfield",
					"subring(«overlap», A₁) ∧ ring_subfield(«overlap», L.inv, k)",
					By(
						datum,
						comm_ring.SubringRestrict.At(ring, A1, A01),
						field.SubfieldRingSubfield.Read(L).At(k, A01)))
				restricted := b.Have(
					"h is a character of A₀ read inside the overlap",
					"ring_homomorphism(restrict_ring(«overlap», A₀), restrict_ring(«overlap», k), h)",
					By(
						Normalized,
						character,
						module_record.RestrictRingTwice.At(ring, A01, A0),
						module_record.RestrictRingTwice.At(ring, A01, k)))
				transition := b.Conjuncts(
					GroupPremises(
						datum,
						inOverlap,
						restricted,
						fixes,
						biaffine_rational_point.AffineCharacterTransition.At(
							overlap,
							A0,
							A1,
							t,
							inverse,
							k,
							b.TermAs[Fun[A, A]]("L.inv"),
							h)),
					"the point of h is a rational point of the biaffine datum",
					"its kernel is not all of A₀",
					"h(t) = 0 leaves it off A₁",
					"h(t) ≠ 0 extends h to the overlap")
				extended := b.Have(
					"h extends to a character b of the overlap with h(t)b(t⁻¹) = "+
						"1, whose kernel on A₁ is the second ideal of the point of h",
					"∃b:(A → A). "+
						"    ring_homomorphism(«overlap», restrict_ring(field_ring(L), k), b) ∧ "+
						"    (∀z:A. z ∈ k ⇒ b(z) = z) ∧ "+
						"    h(t) * b(L.inv(t)) = L.one ∧ "+
						"    A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, h)) = ring_kernel(L.zero, A₁, b)",
					By(
						transition[3],
						nonzero,
						module_record.RestrictRingTwice.At(ring, A01, k),
						module_record.RestrictRingDef.At(ring, A01),
						field.FieldRingDef.At(fieldL)))
				bb, extension := b.UnpackAs[Fun[A, A]](extended, "b")
				parts := b.Conjuncts(
					extension,
					"b is a character of the overlap",
					"b fixes the constants",
					"b(t⁻¹) inverts h(t)",
					"its kernel on A₁ is the second ideal of the point of h")
				onSecond := b.Have(
					"b restricts to a character of A₁",
					"ring_homomorphism(restrict_ring(field_ring(L), A₁), restrict_ring(field_ring(L), k), b)",
					By(
						Normalized,
						inOverlap,
						parts[0],
						module_record.RestrictRingTwice.At(ring, A01, A1),
						ring_homomorphism.RingHomRestrictSource.At(overlap, scalars, bb, A1)))
				atInverse := b.Have(
					"b takes t⁻¹ to a constant",
					"b(L.inv(t)) ∈ k ∧ b(L.inv(t)) ∈ L.carrier",
					BySets(
						onSecond,
						datum,
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]]("restrict_ring(field_ring(L), A₁)"), scalars, bb, inverse),
						field.SubfieldSubset.At(fieldL, k)))
				equal := b.Have(
					"b(t⁻¹) and d both invert the nonzero h(t), so they are equal",
					"b(L.inv(t)) = d",
					By(
						L,
						residue,
						atInverse,
						parts[2],
						inverts,
						nonzero,
						field.FieldRingDef.At(fieldL),
						At(integral_domain.FieldIntegralDomain, fieldL),
						At(integral_domain.MulCancelLeft, ring, value, b.TermAs[A]("b(L.inv(t))"), d)))
				killsInverse := b.Have(
					"b kills t⁻¹ − b(t⁻¹)",
					"b(L.inv(t) - b(L.inv(t))) = L.zero",
					By(
						datum,
						onSecond,
						parts[1],
						rational_point_ideal.PointKillsDifference.Read(L).At(k, A1, bb, inverse)))
				inverseInL := b.Have(
					"t⁻¹ lies in L",
					"L.inv(t) ∈ L.carrier",
					BySets(datum, comm_ring.SubringSubset.At(ring, A1)))
				inverseSub := b.Have(
					"t⁻¹ − d is t⁻¹ + −d, the form the subring laws close",
					"L.inv(t) - d = L.inv(t) + -d",
					ByArith(L, residue, inverseInL))
				inverseIn := b.Have(
					"which lies in A₁",
					"L.inv(t) + -d ∈ A₁",
					BySets(
						residue,
						datum,
						dIn,
						field.FieldRingDef.At(fieldL),
						comm_ring.SubringNeg.At(ring, A1, d),
						comm_ring.SubringAdd.At(ring, A1, inverse, b.TermAs[A]("-d"))))
				b.Show(
					"so t⁻¹ − d lies in the kernel of b on A₁, the second ideal of the point of h",
					BySets(
						nonzero,
						equal,
						killsInverse,
						inverseSub,
						inverseIn,
						parts[3],
						ring_homomorphism.RingKernelDef.At(b.TermAs[A]("L.zero"), A1, bb)))
			}))
		kernel := a.TermAs[Set[A]]("ring_kernel(L.zero, A₀, h)")
		other := a.TermAs[Set[A]]("A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, h))")
		components := a.Have(
			"the point of h is its kernel with the meet of A₁ and the kernel's span",
			"fst(character_point(L, A₀, A₁, A₀₁, h)) = ring_kernel(L.zero, A₀, h) ∧ "+
				"snd(character_point(L, A₀, A₁, A₀₁, h)) = A₁ ∩ ideal_span(«overlap», ring_kernel(L.zero, A₀, h))",
			By(
				smooth_curve.CharacterPointDef.At(fieldL, A0, A1, A01, h),
				pairs.Fst.At(kernel, other),
				pairs.Snd.At(kernel, other)))
		a.Show(
			"t − h(t) lies in the kernel, and t⁻¹ − d in the second ideal when h(t)d = 1",
			By(first, unit, components))
	}),
})}

// AffinePointBranchRows — one finite system D₀ over k in the slots S whose
// solutions are the residue tuples ρ of the closed points in A₀, the point of
// ρ being the pair of ideals H₀ on J₀ and G₀ on J₁ span at ρ, with A₁ for its
// second ideal when ρ(0) = 0, is an affine branch presentation once split at
// the branch: the zero branch adds the equation ρ(0) = 0 and spans the whole
// second chart by 1, the unit branch adds ρ(0)ρ(i) = 1, and the residues of t
// and of t⁻¹ are read off slot 0, and slot i or 0.
var AffinePointBranchRows = affinePointBranchRowsThm{family.Add(registry.ProofEntry{
	Name: "AffinePointBranchRows",
	Key:  "prop_46788b9f5decb2ab",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "secondChart", Text: "restrict_ring(field_ring(L), A₁)"},
			{Name: "valid", Text: "λρ:(num → A). ∀j:num. j ∈ S ⇒ ρ(j) ∈ k"},
			{Name: "solves", Text: "λX:set((num → num) → A). λρ:(num → A). ∀p:((num → num) → A). " +
				"    p ∈ X ⇒ polynomial_value(«scalars», p, ρ) = L.zero"},
			{Name: "first", Text: "λρ:(num → A). " +
				"    ideal_span(«chart», image(λz:A. polynomial_value(«chart», H₀(z), ρ), J₀))"},
			{Name: "second", Text: "λρ:(num → A). " +
				"    ideal_span(«secondChart», image(λz:A. polynomial_value(«secondChart», G₀(z), ρ), J₁))"},
			{Name: "affinePoint", Text: "λP:prod(set(A), set(A)). «scPoint»(P) ∧ fst(P) ≠ A₀"},
			{Name: "residues", Text: "λP:prod(set(A), set(A)). λρ:(num → A). " +
				"    regular_point_evaluation(field_ring(L), k, A₀, A₁, P, t) = ρ(0) ∧ " +
				"    (∀z:A. z ∈ E ⇒ regular_point_evaluation(field_ring(L), k, A₀, A₁, P, z) = ρ(slot(z)))"},
			{Name: "pointAt", Text: "λP:prod(set(A), set(A)). λQ:prod(set(A), set(A)). λa:A. λb:A. " +
				"    P = Q ∧ t - a ∈ fst(P) ∧ L.inv(t) - b ∈ snd(P)"},
			{Name: "affineAt", Text: "λQ:prod(set(A), set(A)). λa:A. λb:A. " +
				"    «affinePoint»(Q) ∧ t - a ∈ fst(Q) ∧ L.inv(t) - b ∈ snd(Q)"},
			{Name: "inds", Text: "λf:bool. COND(f, J₁, {L.one})"},
			{Name: "unitRow", Text: "λf:bool. λz:A. " +
				"    COND(f, G₀(z), polynomial_algebra_const(«secondChart», L.one))"},
			{Name: "tResidue", Text: "polynomial_algebra_var(«scalars», 0)"},
			{Name: "tInverseResidue", Text: "λf:bool. " +
				"    COND(f, polynomial_algebra_var(«scalars», i), polynomial_algebra_const(«scalars», L.zero))"},
			{Name: "branch", Text: "λf:bool. λρ:(num → A). COND(f, ρ(0) * ρ(i) = L.one, ρ(0) = L.zero)"},
			{Name: "decoded", Text: "λf:bool. λρ:(num → A). " +
				"    («first»(ρ), " +
				"        ideal_span(«secondChart», " +
				"            image(λz:A. polynomial_value(«secondChart», «unitRow»(f, z), ρ), «inds»(f))))"},
			{Name: "realized", Text: "λf:bool. λρ:(num → A). " +
				"    «branch»(f, ρ) ∧ " +
				"    «affinePoint»(«decoded»(f, ρ)) ∧ " +
				"    t - polynomial_value(«scalars», «tResidue», ρ) ∈ fst(«decoded»(f, ρ)) ∧ " +
				"    L.inv(t) - polynomial_value(«scalars», «tInverseResidue»(f), ρ) ∈ snd(«decoded»(f, ρ))"},
		},
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁ E:set(A). " +
			"∀t:A. " +
			"∀S:set(num). " +
			"∀slot:(A → num). " +
			"∀i:num. " +
			"∀D₀:set((num → num) → A). " +
			"∀J₀ J₁:set(A). " +
			"∀H₀ G₀:(A → (num → num) → A).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"0 ∈ S",
			"i ∈ S",
			"finite(D₀)",
			"D₀ ⊆ polynomial_algebra(«scalars», S)",
			"finite(J₀)",
			"finite(J₁)",
			"∀z:A. z ∈ J₀ ⇒ H₀(z) ∈ polynomial_algebra(«chart», S)",
			"∀z:A. z ∈ J₁ ⇒ G₀(z) ∈ polynomial_algebra(«secondChart», S)",
			"∀ρ:(num → A). ∀P:prod(set(A), set(A)). " +
				"    «valid»(ρ) ∧ «affinePoint»(P) ∧ «residues»(P, ρ) ⇒ " +
				"    «solves»(D₀, ρ) ∧ " +
				"    (ρ(0) = L.zero ⇒ «pointAt»(P, («first»(ρ), A₁), ρ(0), L.zero)) ∧ " +
				"    (ρ(0) * ρ(i) = L.one ⇒ «pointAt»(P, («first»(ρ), «second»(ρ)), ρ(0), ρ(i)))",
			"∀ρ:(num → A). " +
				"    «valid»(ρ) ∧ «solves»(D₀, ρ) ⇒ " +
				"    (ρ(0) = L.zero ⇒ «affineAt»((«first»(ρ), A₁), ρ(0), L.zero)) ∧ " +
				"    (ρ(0) * ρ(i) = L.one ⇒ «affineAt»((«first»(ρ), «second»(ρ)), ρ(0), ρ(i)))",
		},
		Conclusion: "∃D:(bool → set((num → num) → A)). " +
			"∃N:(bool → set(A)). " +
			"∃H:(A → (num → num) → A). " +
			"∃G:(bool → A → (num → num) → A). " +
			"∃d:(bool → (num → num) → A). " +
			"    affine_branch_presentation(L, " +
			"        k, " +
			"        t, " +
			"        A₀, " +
			"        A₁, " +
			"        A₀₁, " +
			"        E, " +
			"        slot, " +
			"        i, " +
			"        S, " +
			"        D, " +
			"        J₀, " +
			"        N, " +
			"        H, " +
			"        G, " +
			"        «tResidue», " +
			"        d)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01, E *Expr[Set[A]],
		t *Expr[A],
		S *Expr[Set[Nat]],
		slot *Arrow[A, Nat],
		i *Expr[Nat],
		D0 *Expr[Set[Fun[Fun[Nat, Nat], A]]],
		J0, J1 *Expr[Set[A]],
		H0, G0 *Arrow[A, Fun[Fun[Nat, Nat], A]],
		curve, zeroSlot, inverseSlot, finiteD, polynomialD, finiteJ0, finiteJ1, polynomialH, polynomialG, points,
		recovered Fact,
	) {
		type polynomial = Fun[Fun[Nat, Nat], A]
		type pair = Prod[Set[A], Set[A]]
		fieldL := a.TermAs[FieldOps[A]]("L")
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		scalars := a.TermAs[RingOps[A]]("«scalars»")
		secondChart := a.TermAs[RingOps[A]]("«secondChart»")
		zero := a.TermAs[Nat]("0")
		unit := a.TermAs[A]("L.one")
		zeroL := a.TermAs[A]("L.zero")
		fields := a.Have(
			"the constants form a subfield and the second chart a subring",
			"subfield(L, k) ∧ subring(field_ring(L), A₁)",
			By(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		ringK := a.Have(
			"the constants form a commutative ring",
			"comm_ring_on(«scalars»)",
			By(
				L,
				fields,
				field.SubfieldSubring.At(fieldL, k),
				field.RingOn.Read(L),
				comm_ring.SubringRingOn.At(ring, k)))
		ringOne := a.Have(
			"the second chart is a commutative ring",
			"comm_ring_on(«secondChart»)",
			By(fields, field.RingOn.Read(L), comm_ring.SubringRingOn.At(ring, A1)))
		_, _, systems := a.Unpack2As[Set[polynomial], Set[polynomial]](
			GroupPremises(
				ringK,
				finiteD,
				polynomialD,
				zeroSlot,
				inverseSlot,
				polynomial_encoding.ZeroInversePolynomialSystems.At(scalars, S, D0, zero, i)),
			"Dz",
			"Di")
		sys := a.Conjuncts(
			systems,
			"the zero equations are finite",
			"they are scalar polynomials",
			"the unit equations are finite",
			"they too are scalar polynomials",
			"the equations solve D on their branch")
		consts := a.Have(
			"constant polynomials belong to the active algebra and specialize to their constant",
			Statement{
				Binders:    "∀R:ring_ops(A). ∀z:A.",
				Hypotheses: []string{"comm_ring_on(R)", "z ∈ R.carrier"},
				Conclusion: "polynomial_algebra_const(R, z) ∈ polynomial_algebra(R, S) ∧ " +
					"(∀ρ:(num → A). polynomial_value(R, polynomial_algebra_const(R, z), ρ) = z)",
			},
			Derive(func(b *Argument) {
				R := b.FixAs[RingOps[A]]("R")
				z := b.FixAs[A]("z")
				active := b.Assume()
				inside := b.Have(
					"the constant map is carrier-valued",
					"polynomial_algebra_const(R, z) ∈ polynomial_algebra(R, S)",
					By(active, polynomial_algebra.PolynomialAlgebraConstIn.At(R, S, z)))
				values := b.Have(
					"every specialization fixes the constant",
					"∀ρ:(num → A). polynomial_value(R, polynomial_algebra_const(R, z), ρ) = z",
					b.ForEach(func(rho *Expr[Fun[Nat, A]]) Action {
						return By(active, polynomial_encoding.PolynomialValueConst.At(R, rho, z))
					}))
				b.Show(
					"use both properties of the constant polynomial",
					By(inside, values))
			}))
		oneIn := a.Have(
			"the second chart contains one",
			"L.one ∈ «secondChart».carrier",
			By(ringOne, comm_ring.OneIn.At(secondChart)))
		zeroIn := a.Have(
			"the scalar ring contains zero",
			"L.zero ∈ «scalars».carrier",
			By(ringK, comm_ring.ZeroIn.At(scalars)))
		ones := a.Conjuncts(
			GroupPremises(ringOne, oneIn, consts.At(secondChart, unit)),
			"a constant chart unit is a parameter polynomial",
			"it evaluates to the chart unit")
		zeros := a.Conjuncts(
			GroupPremises(ringK, zeroIn, consts.At(scalars, zeroL)),
			"the zero residue is a scalar parameter polynomial",
			"it evaluates to zero")
		single := a.TermAs[Set[A]]("{L.one}")
		unitSpan := a.TermAs[Set[A]]("ideal_span(«secondChart», {L.one})")
		subset := a.Have(
			"the singleton unit is a set of chart elements",
			"{L.one} ⊆ «secondChart».carrier",
			BySets(oneIn))
		ideal := a.Have(
			"the singleton unit generates an ideal",
			"ring_ideal(«secondChart», ideal_span(«secondChart», {L.one}))",
			By(ringOne, subset, ring_ideal.SpanIdeal.At(secondChart, single)))
		member := a.Have(
			"the unit belongs to its generated ideal",
			"L.one ∈ ideal_span(«secondChart», {L.one})",
			BySets(ring_ideal.SpanContains.At(secondChart, single)))
		whole := a.Have(
			"the ideal generated by the unit is the second chart",
			"ideal_span(«secondChart», {L.one}) = A₁",
			By(ringOne, ideal, member, ring_ideal.IdealOneIff.At(secondChart, unitSpan)))
		unitChart := a.Have(
			"the constant unit row spans the entire second chart",
			"∀ρ:(num → A). "+
				"    ideal_span(«secondChart», "+
				"        image(λz:A. "+
				"                polynomial_value(«secondChart», "+
				"                    polynomial_algebra_const(«secondChart», L.one), "+
				"                    ρ), "+
				"            {L.one})) = "+
				"    A₁",
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				same := b.Have(
					"the specialized constant row has just the unit as value",
					"image(λz:A. polynomial_value(«secondChart», polynomial_algebra_const(«secondChart», L.one), ρ), "+
						"    {L.one}) = "+
						"{L.one}",
					BySets(ones[1].At(rho)))
				b.Show(
					"use the ideal generated by one",
					By(same, whole))
			}))
		var0 := a.Have(
			"the coordinate is a scalar parameter polynomial",
			"«tResidue» ∈ polynomial_algebra(«scalars», S)",
			By(ringK, zeroSlot, polynomial_algebra.PolynomialAlgebraVarIn.At(scalars, S, zero)))
		var1 := a.Have(
			"the inverse coordinate is a scalar parameter polynomial",
			"polynomial_algebra_var(«scalars», i) ∈ polynomial_algebra(«scalars», S)",
			By(ringK, inverseSlot, polynomial_algebra.PolynomialAlgebraVarIn.At(scalars, S, i)))
		vars := a.Have(
			"the two coordinate polynomials read their slots",
			Statement{
				Binders:    "∀ρ:(num → A).",
				Hypotheses: []string{"«valid»(ρ)"},
				Conclusion: "polynomial_value(«scalars», «tResidue», ρ) = ρ(0) ∧ " +
					"polynomial_value(«scalars», polynomial_algebra_var(«scalars», i), ρ) = ρ(i)",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				legal := b.Assume()
				b.Show(
					"evaluate the designated coordinate variables",
					By(
						ringK,
						zeroSlot,
						inverseSlot,
						legal.At(zero),
						legal.At(i),
						polynomial_encoding.PolynomialValueVar.At(scalars, rho, zero),
						polynomial_encoding.PolynomialValueVar.At(scalars, rho, i)))
			}))
		law := a.Have(
			"each branch realizes its point and recovers every matching affine point",
			Statement{
				Binders:    "∀f:bool. ∀ρ:(num → A).",
				Hypotheses: []string{"«valid»(ρ)"},
				Conclusion: "(«solves»(COND(f, Di, Dz), ρ) ⇒ «realized»(f, ρ)) ∧ " +
					"(∀P:prod(set(A), set(A)). " +
					"    «affinePoint»(P) ∧ «residues»(P, ρ) ∧ «branch»(f, ρ) ⇒ " +
					"    «solves»(COND(f, Di, Dz), ρ) ∧ «decoded»(f, ρ) = P)",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[Bool]("f")
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				legal := b.Assume()
				s := b.Conjuncts(
					GroupPremises(legal, sys[4].At(rho)),
					"the zero equations are D with t vanishing",
					"the unit equations are D with ρ(0) inverted by ρ(i)")
				x := b.Conjuncts(
					GroupPremises(legal, vars.At(rho)),
					"the first variable reads slot zero",
					"the other variable reads the inverse slot")
				b.Cases(f)
				b.When(
					"on the unit branch",
					func(c *Argument, tag Fact) {
						forward := c.Have(
							"a solution of the unit equations solves D on its "+
								"branch, so its point is affine and holds both differences",
							"«solves»(Di, ρ) ⇒ «realized»(⊤, ρ)",
							By(s[1], legal, recovered.At(rho), x[0], x[1]))
						back := c.Have(
							"each matching point on the unit branch is the decoded point",
							Statement{
								Binders:    "∀P:prod(set(A), set(A)).",
								Hypotheses: []string{"«affinePoint»(P)", "«residues»(P, ρ)", "«branch»(⊤, ρ)"},
								Conclusion: "«solves»(Di, ρ) ∧ «decoded»(⊤, ρ) = P",
							},
							c.ForEach(func(P *Expr[pair]) Action {
								return By(Normalized, s[1], legal, points.At(rho, P))
							}))
						c.Show(
							"combine realization and recovery on this branch",
							By(Normalized, tag, forward, back))
					})
				b.Otherwise(
					"on the zero branch",
					func(c *Argument, tag Fact) {
						decoded := c.Have(
							"t vanishes at the point, which lies off the second chart, so its second component is all of A₁",
							"«decoded»(⊥, ρ) = («first»(ρ), A₁)",
							By(unitChart.At(rho)))
						forward := c.Have(
							"a solution of the zero equations solves D on its "+
								"branch, so its point is affine and holds both differences",
							"«solves»(Dz, ρ) ⇒ «realized»(⊥, ρ)",
							By(s[0], legal, recovered.At(rho), x[0], zeros[1].At(rho), decoded))
						back := c.Have(
							"each matching point on the zero branch is the decoded point",
							Statement{
								Binders:    "∀P:prod(set(A), set(A)).",
								Hypotheses: []string{"«affinePoint»(P)", "«residues»(P, ρ)", "«branch»(⊥, ρ)"},
								Conclusion: "«solves»(Dz, ρ) ∧ «decoded»(⊥, ρ) = P",
							},
							c.ForEach(func(P *Expr[pair]) Action {
								return By(Normalized, s[0], legal, points.At(rho, P), decoded)
							}))
						c.Show(
							"combine realization and recovery on this branch",
							By(Normalized, tag, forward, back))
					})
			}))
		finiteOne := a.Have(
			"the zero branch has a singleton generating set in the second chart",
			"finite({L.one})",
			By(finite_set.FiniteSing.At(unit)))
		a.Take(a.TermAs[Fun[Bool, Set[polynomial]]]("λf:bool. COND(f, Di, Dz)"))
		a.Take(a.TermAs[Fun[Bool, Set[A]]]("«inds»"))
		a.Take(H0)
		a.Take(a.TermAs[Fun[Bool, Fun[A, polynomial]]]("«unitRow»"))
		a.Take(a.TermAs[Fun[Bool, polynomial]]("«tInverseResidue»"))
		a.Show(
			"the two branch systems, with H on J₀, the unit row and the "+
				"residues at slots 0 and i, present the closed points of A₀",
			Unfold(AffineBranchPresentationDef),
			SplitConj(
				Case(
					"H on J₀ is finite and polynomial, and so is the residue of t",
					By(finiteJ0, polynomialH, var0)),
				Case(
					"each branch has its finite polynomial equations, second "+
						"family and residue of t⁻¹, and realizes and recovers its points",
					Derive(func(b *Argument) {
						f := b.FixAs[Bool]("f")
						b.Cases(f)
						b.When(
							"the unit branch uses D with the product condition and the family G on J₁",
							func(c *Argument, tag Fact) {
								c.Show(
									"collect the data of the unit branch",
									By(tag, sys[2], sys[3], finiteJ1, polynomialG, var1, law.At(f)))
							})
						b.Otherwise(
							"the zero branch uses D with t vanishing and the unit row",
							func(c *Argument, tag Fact) {
								c.Show(
									"collect the data of the zero branch",
									By(tag, sys[0], sys[1], finiteOne, ones[0], zeros[0], law.At(f)))
							})
					}))))
	}),
})}

// AffinePointPolynomialBlock — when every closed point of a curve over the
// line is regular, the closed points in the chart A₀ have an affine branch
// presentation in their residues at t and at the basis E: one finite system D
// over k in the slots S is solved exactly by the residue tuples ρ of those
// points, each the pair of ideals the families H on t and E and G on t⁻¹ and F
// span at ρ, with A₁ for its second ideal when ρ(0) = 0, and splitting D at
// the branch, ρ(0) = 0 or ρ(0)ρ(i) = 1, presents them (AffinePointBranchRows).
// The characters of A₀ with prescribed values are the solutions of D
// (rational_point_ideal.ChartCharacterEquations); the kernel and second ideal
// of such a character are spanned by H and G at ρ
// (CharacterIdealPolynomialFamilies), holding the coordinate differences
// (CharacterCoordinateDifferences); and the affine closed points are the
// points of the characters, each the point of its residue map
// (AffinePointCharacters).
var AffinePointPolynomialBlock = affinePointPolynomialBlockThm{family.Add(registry.ProofEntry{
	Name: "AffinePointPolynomialBlock",
	Key:  "prop_7e44ed9226c3f112",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁ E F:set(A). ∀t:A. ∀S:set(num). ∀slot:(A → num). ∀i:num.",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"∀P:prod(set(A), set(A)). «scPoint»(P) ⇒ biaffine_regular_point(field_ring(L), k, A₀, A₁, A₀₁, P)",
			"finite(E)",
			"finite(F)",
			"module_on(«lineRing»(t), «vectors»(A₀))",
			"module_basis(«lineRing»(t), «vectors»(A₀), E)",
			"module_on(«lineRing»(L.inv(t)), «vectors»(A₁))",
			"module_basis(«lineRing»(L.inv(t)), «vectors»(A₁), F)",
			"0 ∈ S",
			"i ∈ S",
			"∀z:A. z ∈ E ⇒ slot(z) ∈ S",
		},
		Conclusion: "∃D:(bool → set((num → num) → A)). " +
			"∃N:(bool → set(A)). " +
			"∃H:(A → (num → num) → A). " +
			"∃G:(bool → A → (num → num) → A). " +
			"∃d:(bool → (num → num) → A). " +
			"    affine_branch_presentation(L, " +
			"        k, " +
			"        t, " +
			"        A₀, " +
			"        A₁, " +
			"        A₀₁, " +
			"        E, " +
			"        slot, " +
			"        i, " +
			"        S, " +
			"        D, " +
			"        «firstGenerators», " +
			"        N, " +
			"        H, " +
			"        G, " +
			"        polynomial_algebra_var(«scalars», 0), " +
			"        d)",
		Abbrev: Abbrev{
			{Name: "lineRing", Text: "λw:A. " +
				"    restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, w))"},
			{Name: "vectors", Text: "λT:set(A). restrict_module(regular_module(field_ring(L)), T)"},
			{Name: "scalars", Text: "restrict_ring(field_ring(L), k)"},
			{Name: "secondChart", Text: "restrict_ring(field_ring(L), A₁)"},
			{Name: "firstGenerators", Text: "{z:A | z = t ∨ z ∈ E}"},
			{Name: "secondGenerators", Text: "{z:A | z = L.inv(t) ∨ z ∈ F}"},
			{Name: "first", Text: "λH:(A → (num → num) → A). λρ:(num → A). " +
				"    ideal_span(«chart», image(λz:A. polynomial_value(«chart», H(z), ρ), «firstGenerators»))"},
			{Name: "second", Text: "λG:(A → (num → num) → A). λρ:(num → A). " +
				"    ideal_span(«secondChart», " +
				"        image(λz:A. polynomial_value(«secondChart», G(z), ρ), «secondGenerators»))"},
			{Name: "affinePoint", Text: "λP:prod(set(A), set(A)). «scPoint»(P) ∧ fst(P) ≠ A₀"},
			{Name: "ev", Text: "regular_point_evaluation(field_ring(L), k, A₀, A₁)"},
			{Name: "valid", Text: "λρ:(num → A). ∀j:num. j ∈ S ⇒ ρ(j) ∈ k"},
			{Name: "solves", Text: "λD:set((num → num) → A). λρ:(num → A). ∀p:((num → num) → A). " +
				"    p ∈ D ⇒ polynomial_value(«scalars», p, ρ) = L.zero"},
			{Name: "residuesAt", Text: "λP:prod(set(A), set(A)). λρ:(num → A). " +
				"    «ev»(P, t) = ρ(0) ∧ (∀z:A. z ∈ E ⇒ «ev»(P, z) = ρ(slot(z)))"},
			{Name: "pointAt", Text: "λP:prod(set(A), set(A)). λQ:prod(set(A), set(A)). λa:A. λb:A. " +
				"    P = Q ∧ t - a ∈ fst(P) ∧ L.inv(t) - b ∈ snd(P)"},
			{Name: "affineAt", Text: "λQ:prod(set(A), set(A)). λa:A. λb:A. " +
				"    «affinePoint»(Q) ∧ t - a ∈ fst(Q) ∧ L.inv(t) - b ∈ snd(Q)"},
			{Name: "character", Text: "λh:(A → A). chart_character(L, k, A₀, h)"},
			{Name: "above", Text: "λρ:(num → A). λh:(A → A). " +
				"    ring_homomorphism(«chart», «scalars», h) ∧ " +
				"    (∀c:A. c ∈ k ⇒ h(c) = c) ∧ " +
				"    h(t) = ρ(0) ∧ " +
				"    (∀z:A. z ∈ E ⇒ h(z) = ρ(slot(z)))"},
			{Name: "kernelPoint", Text: "λh:(A → A). character_point(L, A₀, A₁, A₀₁, h)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01, E, F *Expr[Set[A]],
		t *Expr[A],
		S *Expr[Set[Nat]],
		slot *Arrow[A, Nat],
		i *Expr[Nat],
		curve, regular, finiteE, finiteF, firstModule, firstBasis, secondModule, secondBasis, zeroSlot, inverseSlot,
		slots Fact,
	) {
		type polynomial = Fun[Fun[Nat, Nat], A]
		ring := a.TermAs[RingOps[A]]("field_ring(L)")
		line := a.Have(
			"the constants are a subfield of L, t is transcendental over them, and its polynomials lie in A₀",
			"subfield(L, k) ∧ "+
				"subring(field_ring(L), A₀) ∧ "+
				"t ∈ L.carrier ∧ "+
				"¬algebraic_over(L, k, t) ∧ "+
				"polynomial_image(field_ring(L), k, t) ⊆ A₀ ∧ "+
				"L.inv(t) ∈ A₁ ∧ "+
				"L.inv(t) ∈ L.carrier",
			BySets(
				curve,
				algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t),
				comm_ring.SubringSubset.At(ring, A1)))
		shift := a.Have(
			"t⁻¹ − 0 is t⁻¹",
			"L.inv(t) - L.zero = L.inv(t)",
			ByArith(L, line))
		Q, D, system := a.Unpack2As[Fun[A, polynomial], Set[polynomial]](
			GroupPremises(
				line,
				finiteE,
				firstModule,
				firstBasis,
				zeroSlot,
				slots,
				At(rational_point_ideal.ChartCharacterEquations.Read(L), k, A0, E, t, S, slot)),
			"Q",
			"D")
		equations := a.Conjuncts(
			system,
			"D is finite",
			"D consists of polynomials over k in the slots",
			"Q takes A₀ to such polynomials",
			"a character with values ρ exists exactly when ρ solves D",
			"and it takes z to Q(z) at ρ")
		H, G, families := a.Unpack2As[Fun[A, polynomial], Fun[A, polynomial]](
			GroupPremises(
				curve,
				firstModule,
				secondModule,
				firstBasis,
				secondBasis,
				inverseSlot,
				equations[2],
				CharacterIdealPolynomialFamilies.Read(L).At(k, A0, A1, A01, E, F, t, S, i, Q)),
			"H",
			"G")
		ideals := a.Conjuncts(
			families,
			"H takes t and E to polynomials over A₀",
			"G takes t⁻¹ and F to polynomials over A₁",
			"a character read by Q at ρ has kernel spanned by H at ρ, and second ideal A₁ or spanned by G at ρ")
		atValues := a.Have(
			"a character with values ρ has for its point the pair H "+
				"and G evaluate at ρ, holding the coordinate differences",
			Statement{
				Binders:    "∀ρ:(num → A). ∀h:(A → A).",
				Hypotheses: []string{"«valid»(ρ)", "«above»(ρ, h)"},
				Conclusion: "(ρ(0) = L.zero ⇒ «pointAt»(«kernelPoint»(h), («first»(H, ρ), A₁), ρ(0), L.zero)) ∧ " +
					"(ρ(0) * ρ(i) = L.one ⇒ «pointAt»(«kernelPoint»(h), («first»(H, ρ), «second»(G, ρ)), ρ(0), ρ(i)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				h := b.FixAs[Fun[A, A]]("h")
				given := b.Assume()
				character := b.Have(
					"h is a character of A₀ fixing the constants",
					"«character»(h)",
					By(given, smooth_curve.ChartCharacterDef.At(b.TermAs[FieldOps[A]]("L"), k, A0, h)))
				read := b.Have(
					"h is read by Q at ρ on all of A₀",
					"∀z:A. z ∈ A₀ ⇒ h(z) = polynomial_value(«scalars», Q(z), ρ)",
					By(given, equations[4]))
				spans := b.Have(
					"so the first ideal of its point is spanned by H at ρ, and the second is A₁ or spanned by G at ρ",
					"fst(«kernelPoint»(h)) = «first»(H, ρ) ∧ "+
						"(h(t) = L.zero ⇒ snd(«kernelPoint»(h)) = A₁) ∧ "+
						"(h(t) ≠ L.zero ∧ h(t) * ρ(i) = L.one ⇒ snd(«kernelPoint»(h)) = «second»(G, ρ))",
					By(given, character, read, ideals[2].At(h, rho)))
				slotValue := b.Have(
					"ρ(i) is a constant",
					"ρ(i) ∈ k",
					By(given, inverseSlot))
				differences := b.Have(
					"its coordinate differences lie in its point",
					"t - h(t) ∈ fst(«kernelPoint»(h)) ∧ "+
						"(h(t) * ρ(i) = L.one ⇒ h(t) ≠ L.zero ∧ L.inv(t) - ρ(i) ∈ snd(«kernelPoint»(h)))",
					By(
						L,
						curve,
						character,
						slotValue,
						At(
							CharacterCoordinateDifferences,
							b.TermAs[FieldOps[A]]("L"),
							k,
							A0,
							A1,
							A01,
							t,
							h,
							b.TermAs[A]("ρ(i)"))))
				atT := b.Have(
					"h takes t to ρ(0)",
					"h(t) = ρ(0)",
					By(given))
				components := pairs.PairEta.At(b.TermAs[Prod[Set[A], Set[A]]]("«kernelPoint»(h)"))
				atZero := b.Have(
					"when ρ(0) = 0 the point of h is the first evaluated ideal with all of A₁",
					"ρ(0) = L.zero ⇒ «pointAt»(«kernelPoint»(h), («first»(H, ρ), A₁), ρ(0), L.zero)",
					Derive(func(c *Argument) {
						zero := c.Assume()
						c.Show(
							"its kernel is the first evaluated ideal and holds t − ρ(0), and A₁ holds t⁻¹ − 0",
							By(zero, atT, spans, differences, components, line, shift))
					}))
				atUnit := b.Have(
					"when ρ(0)ρ(i) = 1 the point of h is the pair of evaluated ideals",
					"ρ(0) * ρ(i) = L.one ⇒ «pointAt»(«kernelPoint»(h), («first»(H, ρ), «second»(G, ρ)), ρ(0), ρ(i))",
					Derive(func(c *Argument) {
						unit := c.Assume()
						c.Show(
							"its kernel and second ideal are the evaluated ideals, holding t − ρ(0) and t⁻¹ − ρ(i)",
							By(unit, atT, spans, differences, components))
					}))
				b.Show(
					"the point of h is the evaluated pair on either branch, holding the coordinate differences",
					By(atZero, atUnit))
			}))
		points := a.Have(
			"an affine closed point with residues ρ solves D and is the pair H and G evaluate at ρ",
			Statement{
				Binders:    "∀ρ:(num → A). ∀P:prod(set(A), set(A)).",
				Hypotheses: []string{"«valid»(ρ)", "«affinePoint»(P)", "«residuesAt»(P, ρ)"},
				Conclusion: "«solves»(D, ρ) ∧ " +
					"(ρ(0) = L.zero ⇒ «pointAt»(P, («first»(H, ρ), A₁), ρ(0), L.zero)) ∧ " +
					"(ρ(0) * ρ(i) = L.one ⇒ «pointAt»(P, («first»(H, ρ), «second»(G, ρ)), ρ(0), ρ(i)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				P := b.FixAs[Prod[Set[A], Set[A]]]("P")
				given := b.Assume()
				residue := b.Have(
					"the residue map of P is a character whose point is P",
					"«character»(«ev»(P)) ∧ P = «kernelPoint»(«ev»(P))",
					By(curve, regular, given, AffinePointCharacters.Read(L).At(k, A0, A1, A01, t, P)))
				evaluation := b.TermAs[Fun[A, A]]("«ev»(P)")
				above := b.Have(
					"it takes the values ρ",
					"«above»(ρ, «ev»(P))",
					By(
						residue,
						given,
						smooth_curve.ChartCharacterDef.At(b.TermAs[FieldOps[A]]("L"), k, A0, evaluation)))
				solves := b.Have(
					"so ρ solves D",
					"«solves»(D, ρ)",
					By(given, above, equations[3].At(rho)))
				b.Show(
					"and P, the point of its residue map, is the evaluated pair",
					By(solves, residue, given, above, atValues.At(rho, evaluation)))
			}))
		recovered := a.Have(
			"a solution ρ of D gives an affine closed point, the pair H and G evaluate at ρ",
			Statement{
				Binders:    "∀ρ:(num → A).",
				Hypotheses: []string{"«valid»(ρ)", "«solves»(D, ρ)"},
				Conclusion: "(ρ(0) = L.zero ⇒ «affineAt»((«first»(H, ρ), A₁), ρ(0), L.zero)) ∧ " +
					"(ρ(0) * ρ(i) = L.one ⇒ «affineAt»((«first»(H, ρ), «second»(G, ρ)), ρ(0), ρ(i)))",
			},
			Derive(func(b *Argument) {
				rho := b.FixAs[Fun[Nat, A]]("ρ")
				given := b.Assume()
				h, character := b.ObtainAs[Fun[A, A]](
					"some character of A₀ takes the values ρ",
					"∃h:(A → A). «above»(ρ, h)",
					By(given, equations[3].At(rho)),
					Named("h"))
				isCharacter := b.Have(
					"h is a character of A₀ fixing the constants",
					"«character»(h)",
					By(character, smooth_curve.ChartCharacterDef.At(b.TermAs[FieldOps[A]]("L"), k, A0, h)))
				kernelPoint := b.TermAs[Prod[Set[A], Set[A]]]("«kernelPoint»(h)")
				point := b.Have(
					"its point is an affine closed point",
					"«affinePoint»(«kernelPoint»(h))",
					By(
						curve,
						isCharacter,
						regular.At(kernelPoint),
						AffinePointCharacters.Read(L).At(k, A0, A1, A01, t, kernelPoint)))
				b.Show(
					"and it is the evaluated pair",
					By(point, given, character, atValues.At(rho, h)))
			}))
		generators := a.Have(
			"the two generator families are t with E and t⁻¹ with F, each finite",
			"finite(«firstGenerators») ∧ finite(«secondGenerators»)",
			Derive(func(b *Argument) {
				inserted := b.Have(
					"each family is its coordinate inserted into the basis",
					"«firstGenerators» = insert(t, E) ∧ «secondGenerators» = insert(L.inv(t), F)",
					Simp(Fwd(set_basic.Extension)),
					BySets())
				b.Show(
					"inserting one element keeps a set finite",
					By(
						inserted,
						finiteE,
						finiteF,
						finite_set.FiniteInsert.At(t, E),
						finite_set.FiniteInsert.At(a.TermAs[A]("L.inv(t)"), F)))
			}))
		a.Show(
			"split at the branch, D with H and G presents the closed points of A₀",
			By(
				curve,
				zeroSlot,
				inverseSlot,
				equations[0],
				equations[1],
				generators,
				ideals[0],
				ideals[1],
				points,
				recovered,
				AffinePointBranchRows.Read(L).At(
					k,
					A0,
					A1,
					A01,
					E,
					t,
					S,
					slot,
					i,
					D,
					a.TermAs[Set[A]]("«firstGenerators»"),
					a.TermAs[Set[A]]("«secondGenerators»"),
					H,
					G)))
	}),
})}
