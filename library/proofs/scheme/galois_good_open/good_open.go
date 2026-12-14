package galois_good_open

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/function_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ---------------------------------------------------------------------------
// A good open read clause by clause: the structure's axioms
// ---------------------------------------------------------------------------

// GoodOpenAmbientField — the ambient field of a good open is a field: the
// projection at which the field chapter's laws read it.
var GoodOpenAmbientField = goodOpenAmbientFieldThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenAmbientField",
	Key:   "prop_978a94bdcd02a390",
	Build: GaloisGoodOpen.Axiom("field_on(U.ambient)"),
})}

// GoodOpenRegular — the function field of a good open is regular over its
// constants k.
var GoodOpenRegular = goodOpenRegularThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenRegular",
	Key:   "prop_85c92ea80cf0fed7",
	Build: GaloisGoodOpen.Axiom("regular_function_field(U.ambient, U.constants, U.functions)"),
})}

// GoodOpenConstantsFinite — the constants k of a good open are finite.
var GoodOpenConstantsFinite = goodOpenConstantsFiniteThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenConstantsFinite",
	Key:   "prop_d41d235fa88a80b4",
	Build: GaloisGoodOpen.Axiom("finite(U.constants)"),
})}

// GoodOpenParameterIn — the parameter t of a good open lies in L.
var GoodOpenParameterIn = goodOpenParameterInThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenParameterIn",
	Key:   "prop_d90638080113e0c1",
	Build: GaloisGoodOpen.Axiom("U.parameter ∈ U.functions"),
})}

// GoodOpenParameterTranscendental — the parameter t of a good open is
// transcendental over k.
var GoodOpenParameterTranscendental = goodOpenParameterTranscendentalThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenParameterTranscendental",
	Key:   "prop_246567d3b02c4baf",
	Build: GaloisGoodOpen.Axiom("¬algebraic_over(U.ambient, U.constants, U.parameter)"),
})}

// GoodOpenGalois — L is Galois over k(t).
var GoodOpenGalois = goodOpenGaloisThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenGalois",
	Key:  "prop_a9c898a61130566d",
	Build: GaloisGoodOpen.Axiom(
		"galois_over(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)"),
})}

// GoodOpenChartInField — the chart C lies in L.
var GoodOpenChartInField = goodOpenChartInFieldThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenChartInField",
	Key:   "prop_686aa6a26e7b799",
	Build: GaloisGoodOpen.Axiom("U.chart ⊆ U.functions"),
})}

// GoodOpenChartRing — the chart C is a ring under the operations of the
// ambient field.
var GoodOpenChartRing = goodOpenChartRingThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenChartRing",
	Key:   "prop_f61cf1e02bb5110a",
	Build: GaloisGoodOpen.Axiom("comm_ring_on(restrict_ring(field_ring(U.ambient), U.chart))"),
})}

// GoodOpenDenominatorOver — the polynomial a whose value at t the chart
// inverts is a polynomial over k.
var GoodOpenDenominatorOver = goodOpenDenominatorOverThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenDenominatorOver",
	Key:   "prop_82d0657e106af877",
	Build: GaloisGoodOpen.Axiom("polynomial_over(U.constants, U.denominator)"),
})}

// GoodOpenDenominatorNonzero — the polynomial a is not the zero polynomial.
var GoodOpenDenominatorNonzero = goodOpenDenominatorNonzeroThm{family.Add(registry.ProofEntry{
	Name:  "GoodOpenDenominatorNonzero",
	Key:   "prop_6e1fdfd7073f4155",
	Build: GaloisGoodOpen.Axiom("U.denominator ≠ vec_zero"),
})}

// GoodOpenChartHoldsBase — the chart holds k[t] with a(t) inverted.
var GoodOpenChartHoldsBase = goodOpenChartHoldsBaseThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenChartHoldsBase",
	Key:  "prop_6ce1b68289d95752",
	Build: GaloisGoodOpen.Axiom(
		"ring_away(field_ring(U.ambient), " +
			"    polynomial_image(field_ring(U.ambient), U.constants, U.parameter), " +
			"    polynomial_eval(U.denominator, U.parameter)) ⊆ " +
			"U.chart"),
})}

// GoodOpenChartInverts — the chart is its own localization at a(t): it
// already inverts a(t).
var GoodOpenChartInverts = goodOpenChartInvertsThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenChartInverts",
	Key:  "prop_9d8169338920bb00",
	Build: GaloisGoodOpen.Axiom(
		"U.chart = ring_away(field_ring(U.ambient), U.chart, polynomial_eval(U.denominator, U.parameter))"),
})}

// GoodOpenFractionField — L is the fraction field of the chart.
var GoodOpenFractionField = goodOpenFractionFieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenFractionField",
	Key:  "prop_3523014040dfa5e7",
	Build: GaloisGoodOpen.Axiom(
		"fraction_field_carrier(restrict_ring(field_ring(U.ambient), U.functions), U.chart)"),
})}

// GoodOpenChartFinite — the chart is a finite module over k[t] with a(t)
// inverted.
var GoodOpenChartFinite = goodOpenChartFiniteThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenChartFinite",
	Key:  "prop_fc813abcdc4d5e5c",
	Build: GaloisGoodOpen.Axiom(
		"module_finitely_generated(restrict_ring(field_ring(U.ambient), " +
			"        ring_away(field_ring(U.ambient), " +
			"            polynomial_image(field_ring(U.ambient), U.constants, U.parameter), " +
			"            polynomial_eval(U.denominator, U.parameter))), " +
			"    restrict_module(regular_module(field_ring(U.ambient)), U.chart))"),
})}

// GoodOpenAutomorphismsKeepChart — every automorphism of L over k(t) maps
// the chart onto itself.
var GoodOpenAutomorphismsKeepChart = goodOpenAutomorphismsKeepChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenAutomorphismsKeepChart",
	Key:  "prop_efce28e454eba268",
	Build: GaloisGoodOpen.Axiom(Statement{
		Binders: "∀s:permutation(A).",
		Hypotheses: []string{
			"s ∈ " +
				"field_automorphisms(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions)",
		},
		Conclusion: "image(permutation_map(s), U.chart) = U.chart",
	}),
})}

// GoodOpenFibresTorsors — over each algebraic point x with a(x) ≠ 0 the
// geometric fibre of the chart is a torsor of the group, and each subgroup's
// invariant chart reads its quotient off the fibre.
var GoodOpenFibresTorsors = goodOpenFibresTorsorsThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenFibresTorsors",
	Key:  "prop_c8f6dd9399cf76f3",
	Build: GaloisGoodOpen.Axiom(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ algebraic_elements(U.ambient, U.constants)",
			"polynomial_eval(U.denominator, x) ≠ U.ambient.zero",
		},
		Conclusion: "free_finite_action( " +
			"    galois_group(U.ambient, field_adjoin(U.ambient, U.constants, {U.parameter}), U.functions), " +
			"    geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x), " +
			"    evaluation_action(field_ring(U.ambient), U.chart)) ∧ " +
			"card(geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x)) = " +
			"card(field_automorphisms(U.ambient, " +
			"        field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"        U.functions)) ∧ " +
			"(∀ev ew:(A → A). " +
			"    ev ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ∧ " +
			"    ew ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ⇒ " +
			"    ∃s:permutation(A). " +
			"        s ∈ " +
			"        field_automorphisms(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions) ∧ " +
			"        evaluation_action(field_ring(U.ambient), U.chart, s, ev) = ew) ∧ " +
			"(∀H:set(permutation(A)). " +
			"    subgroup(galois_group(U.ambient, " +
			"            field_adjoin(U.ambient, U.constants, {U.parameter}), " +
			"            U.functions), " +
			"        H) ⇒ " +
			"    image(λev:(A → A). λy:A. COND(y ∈ invariant_chart(U.chart, H), ev(y), U.ambient.zero), " +
			"        geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x)) = " +
			"    geometric_fibre(U.ambient, U.constants, invariant_chart(U.chart, H), U.parameter, x) ∧ " +
			"    (∀ev ew:(A → A). " +
			"        ev ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ∧ " +
			"        ew ∈ geometric_fibre(U.ambient, U.constants, U.chart, U.parameter, x) ⇒ " +
			"        ((∀y:A. y ∈ invariant_chart(U.chart, H) ⇒ ev(y) = ew(y)) ⇔ " +
			"            ∃s:permutation(A). " +
			"                s ∈ H ∧ evaluation_action(field_ring(U.ambient), U.chart, s, ev) = ew)))",
	}),
})}

// ---------------------------------------------------------------------------
// The good open as a reader reads it
// ---------------------------------------------------------------------------

// GoodOpenParts is a good open U read off its structure fact
// `galois_good_open(U)`: the fact that its ambient field is a field, and its
// parts as terms. The clauses and the facts that follow from them are cited by
// their members' names.
type GoodOpenParts struct {
	// Ambient: U.ambient is a field, the fact the field chapter's laws read,
	// its carrier letter M standing for U.ambient (Argument.Carrier), so a
	// law read here takes its points as members of on.M.
	Ambient field.FieldFact[on.M]
	// Constants, Functions, Chart: the constants k, the function field L and
	// the chart C.
	Constants, Functions, Chart *Expr[Set[A]]
	// Parameter: the parameter t. Denominator: the polynomial a whose value
	// at t the chart inverts.
	Parameter   *Expr[A]
	Denominator *Expr[Fun[Nat, A]]
}

// ReadGoodOpen reads the good open, bound as U, off its structure fact,
// declaring the carrier letter M for U.ambient.
func ReadGoodOpen(a *Argument, good Fact) GoodOpenParts {
	a.Carrier[on.M]("U.ambient")
	return GoodOpenParts{
		Ambient: proof.ReadAs(
			field.FieldFact[on.M]{},
			GoodOpenAmbientField.Entry(),
			GoodOpenAmbientField.Entry().StatementProp(),
			good),
		Constants:   a.TermAs[Set[A]]("U.constants"),
		Functions:   a.TermAs[Set[A]]("U.functions"),
		Chart:       a.TermAs[Set[A]]("U.chart"),
		Parameter:   a.TermAs[A]("U.parameter"),
		Denominator: a.TermAs[Fun[Nat, A]]("U.denominator"),
	}
}

// GoodFibre is the fibre clause of a good open read at a good base point x:
// the group acts freely on the fibre over x, the fibre has as many points as
// the group, any two of its points are translates, and the subgroups read
// their quotients off it.
type GoodFibre struct {
	Free, Card, Transitive, Quotients Fact
}

// ReadGoodFibre reads GoodOpenFibresTorsors at x, the goodBase facts
// discharging x ∈ algebraic_elements(U.ambient, U.constants) and a(x) ≠ 0.
func ReadGoodFibre(a *Argument, good Fact, x *Expr[A], goodBase ...Fact) GoodFibre {
	listed := make([]any, 0, len(goodBase)+1)
	for _, f := range goodBase {
		listed = append(listed, f)
	}
	parts := a.Conjuncts(
		GroupPremises(append(listed, GoodOpenFibresTorsors.Read(good).At(x))...),
		"the group acts freely on the fibre",
		"the fibre has as many points as the group",
		"any two points of the fibre are translates",
		"the subgroups read off the fibre")
	return GoodFibre{parts[0], parts[1], parts[2], parts[3]}
}

// ---------------------------------------------------------------------------
// The derived facts of a good open
// ---------------------------------------------------------------------------

// GoodOpenConstantsSubfield — the constants k of a good open are a subfield.
var GoodOpenConstantsSubfield = goodOpenConstantsSubfieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenConstantsSubfield",
	Key:  "prop_4d4cb36f4c18cacc",
	Build: GaloisGoodOpen.Law("subfield(U.ambient, U.constants)",
		func(a *Argument, good Fact) {
			a.Show(
				"L is a regular function field over k, whose constants are a subfield",
				By(a.Unfolded(GoodOpenRegular.Read(good), function_field.RegularFunctionFieldDef)))
		}),
})}

// GoodOpenFieldSubfield — the function field L of a good open is a subfield.
var GoodOpenFieldSubfield = goodOpenFieldSubfieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenFieldSubfield",
	Key:  "prop_75761dfdca132795",
	Build: GaloisGoodOpen.Law("subfield(U.ambient, U.functions)",
		func(a *Argument, good Fact) {
			a.Show(
				"L is a regular function field over k, a subfield",
				By(a.Unfolded(GoodOpenRegular.Read(good), function_field.RegularFunctionFieldDef)))
		}),
})}

// GoodOpenConstantsInField — the constants k of a good open lie in L.
var GoodOpenConstantsInField = goodOpenConstantsInFieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenConstantsInField",
	Key:  "prop_8e6aea9e9bec943f",
	Build: GaloisGoodOpen.Law("U.constants ⊆ U.functions",
		func(a *Argument, good Fact) {
			a.Show(
				"L is a regular function field over k, holding its constants",
				By(a.Unfolded(GoodOpenRegular.Read(good), function_field.RegularFunctionFieldDef)))
		}),
})}

// GoodParameterInField reads off a good open that its parameter t is a point
// of the ambient field, the carrier letter M declared for U.ambient: t lies in
// L, a subfield of it.
func GoodParameterInField(arg *Argument, t *Expr[A], good Fact) *Member[A, on.M] {
	arg.Carrier[on.M]("U.ambient")
	return arg.MemberOf[on.M](t, arg.Have(
		"t lies in L, which lies in M",
		"U.parameter ∈ U.ambient.carrier",
		BySets(
			GoodOpenParameterIn.Read(good),
			field.SubfieldSubset.Read(GoodOpenFieldSubfield.Read(good)))))
}

// GoodOpenRationalSubfield — k(t) is a subfield on a good open: k is a
// subfield and t a point of the field.
var GoodOpenRationalSubfield = goodOpenRationalSubfieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenRationalSubfield",
	Key:  "prop_cb76b3d3a0e25ccd",
	Build: GaloisGoodOpen.Law("subfield(U.ambient, "+
		"    field_adjoin(U.ambient, U.constants, {U.parameter}))",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			tm := GoodParameterInField(a, U.Parameter, good)
			a.Show(
				"so k(t) is a subfield, k being one",
				By(
					GoodOpenConstantsSubfield.Read(good),
					tm,
					algebraic_element.AdjoinElementSubfield.Read(U.Ambient).At(U.Constants, tm)))
		}),
})}

// GoodOpenConstantsInRational — k(t) holds the constants k: k lies in every
// subfield holding k and t, so in their meet.
var GoodOpenConstantsInRational = goodOpenConstantsInRationalThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenConstantsInRational",
	Key:  "prop_3b7dbcdd7f6904e3",
	Build: GaloisGoodOpen.Law("U.constants ⊆ field_adjoin(U.ambient, U.constants, {U.parameter})",
		func(a *Argument, _ Fact) {
			a.Show(
				"k lies in every subfield holding k and t, so in their meet",
				Unfold(algebraic_element.FieldAdjoinDef),
				BySets())
		}),
})}

// GoodOpenParameterInRational — k(t) holds the parameter t: t lies in every
// subfield holding k and t, so in their meet.
var GoodOpenParameterInRational = goodOpenParameterInRationalThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenParameterInRational",
	Key:  "prop_4c6472052c8fd130",
	Build: GaloisGoodOpen.Law("U.parameter ∈ field_adjoin(U.ambient, U.constants, {U.parameter})",
		func(a *Argument, _ Fact) {
			a.Show(
				"t lies in every subfield holding k and t, so in their meet",
				Unfold(algebraic_element.FieldAdjoinDef),
				BySets())
		}),
})}

// GoodOpenRationalInField — k(t) lies in L: L is a subfield holding k and t,
// one of the subfields k(t) is the meet of.
var GoodOpenRationalInField = goodOpenRationalInFieldThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenRationalInField",
	Key:  "prop_ad00a63996352bf1",
	Build: GaloisGoodOpen.Law("field_adjoin(U.ambient, U.constants, {U.parameter}) ⊆ U.functions",
		func(a *Argument, good Fact) {
			member := a.Have(
				"L is a subfield holding k and t, one of the sets k(t) is the meet of",
				"U.functions ∈ {N:set(A) | subfield(U.ambient, N) ∧ U.constants ⊆ N ∧ {U.parameter} ⊆ N}",
				BySets(
					GoodOpenFieldSubfield.Read(good),
					GoodOpenConstantsInField.Read(good),
					GoodOpenParameterIn.Read(good)))
			a.Show(
				"and a meet lies in each of its members",
				Unfold(algebraic_element.FieldAdjoinDef),
				BySets(member))
		}),
})}

// GoodOpenFiniteExtension — L is a finite extension of k(t): it is Galois
// over k(t).
var GoodOpenFiniteExtension = goodOpenFiniteExtensionThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenFiniteExtension",
	Key:  "prop_d9e27580241f104d",
	Build: GaloisGoodOpen.Law("finite_extension(U.ambient, "+
		"    field_adjoin(U.ambient, U.constants, {U.parameter}), "+
		"    U.functions)",
		func(a *Argument, good Fact) {
			a.Show(
				"L is Galois over k(t), and a Galois extension is finite",
				By(a.Unfolded(GoodOpenGalois.Read(good), galois_correspondence.GaloisOverDef)))
		}),
})}

// GoodOpenGroupFinite — the group of L over k(t) is finite: L is a finite
// extension of k(t).
var GoodOpenGroupFinite = goodOpenGroupFiniteThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenGroupFinite",
	Key:  "prop_b0f50b4b20444ffe",
	Build: GaloisGoodOpen.Law("finite(field_automorphisms(U.ambient, "+
		"        field_adjoin(U.ambient, U.constants, {U.parameter}), "+
		"        U.functions))",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			a.Show(
				"L is a finite extension of the subfield k(t) inside it, so its group over k(t) is finite",
				By(
					Read(GoodOpenRationalSubfield, good),
					GoodOpenFieldSubfield.Read(good),
					GoodOpenRationalInField.Read(good),
					GoodOpenFiniteExtension.Read(good),
					field_automorphism.AutomorphismsBound.Read(U.Ambient).At(
						a.TermAs[Set[A]]("field_adjoin(U.ambient, U.constants, {U.parameter})"),
						U.Functions)))
		}),
})}

// GoodOpenPolynomialsSubring — k[t] is a subring on a good open: k is a
// subfield and t a point of the field.
var GoodOpenPolynomialsSubring = goodOpenPolynomialsSubringThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenPolynomialsSubring",
	Key:  "prop_749470a60942c705",
	Build: GaloisGoodOpen.Law("subring(field_ring(U.ambient), "+
		"    polynomial_image(field_ring(U.ambient), U.constants, U.parameter))",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			tm := GoodParameterInField(a, U.Parameter, good)
			a.Show(
				"so k[t] is a subring, k being a subfield",
				By(
					GoodOpenConstantsSubfield.Read(good),
					algebraic_element.PolynomialImageRing.Read(U.Ambient).At(U.Constants, tm)))
		}),
})}

// GoodOpenConstantsInPolynomials — k[t] holds the constants k.
var GoodOpenConstantsInPolynomials = goodOpenConstantsInPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenConstantsInPolynomials",
	Key:  "prop_20692abb4ba2973c",
	Build: GaloisGoodOpen.Law("U.constants ⊆ "+
		"polynomial_image(field_ring(U.ambient), U.constants, U.parameter)",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			tm := GoodParameterInField(a, U.Parameter, good)
			a.Show(
				"so k[t] holds k, the values of the constant polynomials",
				By(
					GoodOpenConstantsSubfield.Read(good),
					algebraic_element.PolynomialImageRing.Read(U.Ambient).At(U.Constants, tm)))
		}),
})}

// GoodOpenParameterInPolynomials — k[t] holds the parameter t.
var GoodOpenParameterInPolynomials = goodOpenParameterInPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenParameterInPolynomials",
	Key:  "prop_b353c98f36c508a7",
	Build: GaloisGoodOpen.Law("U.parameter ∈ "+
		"polynomial_image(field_ring(U.ambient), U.constants, U.parameter)",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			tm := GoodParameterInField(a, U.Parameter, good)
			a.Show(
				"so k[t] holds t, the value of the polynomial X",
				By(
					GoodOpenConstantsSubfield.Read(good),
					algebraic_element.PolynomialImageRing.Read(U.Ambient).At(U.Constants, tm)))
		}),
})}

// GoodOpenChartSubring — the chart C is a subring: it lies in L, inside the
// field, and is a ring under the field's operations.
var GoodOpenChartSubring = goodOpenChartSubringThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenChartSubring",
	Key:  "prop_a90fd57383f2bea",
	Build: GaloisGoodOpen.Law("subring(field_ring(U.ambient), U.chart)",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			inField := a.Have(
				"C lies in L, which lies in M",
				"U.chart ⊆ U.ambient.carrier",
				BySets(
					GoodOpenChartInField.Read(good),
					field.SubfieldSubset.Read(GoodOpenFieldSubfield.Read(good))))
			a.Show(
				"a subset of M that is a ring under M's operations is a subring",
				By(
					GoodOpenChartRing.Read(good),
					inField,
					comm_ring.SubringRingOn.Read(field.RingOn.Read(U.Ambient)).At(U.Chart)))
		}),
})}

// GoodOpenPolynomialsInChart — the chart holds k[t]: k[t] lies in k[t] with
// a(t) inverted, which the chart holds.
var GoodOpenPolynomialsInChart = goodOpenPolynomialsInChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenPolynomialsInChart",
	Key:  "prop_35329232402f9bea",
	Build: GaloisGoodOpen.Law("polynomial_image(field_ring(U.ambient), U.constants, U.parameter) ⊆ "+
		"U.chart",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			away := a.Have(
				"k[t] is a subring holding a(t), so it lies in k[t] with a(t) inverted",
				"polynomial_image(field_ring(U.ambient), U.constants, U.parameter) ⊆ "+
					"ring_away(field_ring(U.ambient), "+
					"    polynomial_image(field_ring(U.ambient), U.constants, U.parameter), "+
					"    polynomial_eval(U.denominator, U.parameter))",
				By(
					field.RingOn.Read(U.Ambient),
					Read(GoodOpenPolynomialsSubring, good),
					GoodOpenDenominatorInPolynomials.Read(good),
					ring_away.RingAwaySubring.At(
						a.TermAs[RingOps[A]]("field_ring(U.ambient)"),
						a.TermAs[Set[A]]("polynomial_image(field_ring(U.ambient), U.constants, U.parameter)"),
						a.TermAs[A]("polynomial_eval(U.denominator, U.parameter)"))))
			a.Show(
				"which the chart holds",
				BySets(away, GoodOpenChartHoldsBase.Read(good)))
		}),
})}

// GoodOpenConstantsInChart — the chart holds the constants k: they lie in
// k[t], which the chart holds.
var GoodOpenConstantsInChart = goodOpenConstantsInChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenConstantsInChart",
	Key:  "prop_6b55d637bc6d003b",
	Build: GaloisGoodOpen.Law("U.constants ⊆ U.chart",
		func(a *Argument, good Fact) {
			a.Show(
				"k lies in k[t], which lies in C",
				BySets(Read(GoodOpenConstantsInPolynomials, good), Read(GoodOpenPolynomialsInChart, good)))
		}),
})}

// GoodOpenParameterInChart — the chart holds the parameter t: it lies in
// k[t], which the chart holds.
var GoodOpenParameterInChart = goodOpenParameterInChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenParameterInChart",
	Key:  "prop_aad88ae4a1d34f3b",
	Build: GaloisGoodOpen.Law("U.parameter ∈ U.chart",
		func(a *Argument, good Fact) {
			a.Show(
				"t lies in k[t], which lies in C",
				BySets(Read(GoodOpenParameterInPolynomials, good), Read(GoodOpenPolynomialsInChart, good)))
		}),
})}

// GoodOpenDenominatorInPolynomials — a(t) lies in k[t]: a is a polynomial
// over k.
var GoodOpenDenominatorInPolynomials = goodOpenDenominatorInPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorInPolynomials",
	Key:  "prop_d44e2e8255b8d729",
	Build: GaloisGoodOpen.Law("polynomial_eval(U.denominator, U.parameter) ∈ "+
		"polynomial_image(field_ring(U.ambient), U.constants, U.parameter)",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			a.Show(
				"a(t) is the value at t of a polynomial over k",
				BySets(
					GoodOpenDenominatorOver.Read(good),
					algebraic_element.PolynomialImageDef.At(
						a.TermAs[RingOps[A]]("field_ring(U.ambient)"),
						U.Constants,
						U.Parameter)))
		}),
})}

// GoodOpenDenominatorValueNonzero — a(t) is not zero: a nonzero polynomial
// over k does not vanish at t, which is transcendental over k.
var GoodOpenDenominatorValueNonzero = goodOpenDenominatorValueNonzeroThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorValueNonzero",
	Key:  "prop_ed5407e303a623dd",
	Build: GaloisGoodOpen.Law("polynomial_eval(U.denominator, U.parameter) ≠ U.ambient.zero",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			a.Show(
				"a is a nonzero polynomial over k, and t is transcendental over k",
				By(
					GoodOpenParameterTranscendental.Read(good),
					GoodOpenDenominatorOver.Read(good),
					GoodOpenDenominatorNonzero.Read(good),
					algebraic_element.AlgebraicOverDef.At(
						a.TermAs[FieldOps[A]]("U.ambient"),
						U.Constants,
						U.Parameter)))
		}),
})}

// GoodOpenDenominatorInChart — the chart holds a(t): it lies in k[t], which
// the chart holds.
var GoodOpenDenominatorInChart = goodOpenDenominatorInChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorInChart",
	Key:  "prop_aab8f2eb05ce2ca3",
	Build: GaloisGoodOpen.Law("polynomial_eval(U.denominator, U.parameter) ∈ U.chart",
		func(a *Argument, good Fact) {
			a.Show(
				"a(t) lies in k[t], which lies in C",
				BySets(GoodOpenDenominatorInPolynomials.Read(good), Read(GoodOpenPolynomialsInChart, good)))
		}),
})}

// GoodOpenDenominatorInverseInChart — the chart holds the inverse of a(t):
// k[t] with a(t) inverted holds it, and the chart holds k[t] with a(t)
// inverted.
var GoodOpenDenominatorInverseInChart = goodOpenDenominatorInverseInChartThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorInverseInChart",
	Key:  "prop_ab43e2d7136a2a76",
	Build: GaloisGoodOpen.Law("U.ambient.inv(polynomial_eval(U.denominator, U.parameter)) ∈ U.chart",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			value := a.TermAs[A]("polynomial_eval(U.denominator, U.parameter)")
			valueIn := a.MemberOf[on.M](value, a.Have(
				"a(t) lies in C, inside L, inside M",
				"polynomial_eval(U.denominator, U.parameter) ∈ U.ambient.carrier",
				BySets(
					Read(GoodOpenDenominatorInChart, good),
					GoodOpenChartInField.Read(good),
					field.SubfieldSubset.Read(GoodOpenFieldSubfield.Read(good)))))
			inverted := a.Have(
				"a(t) is nonzero, so its inverse inverts it",
				"polynomial_eval(U.denominator, U.parameter) * "+
					"U.ambient.inv(polynomial_eval(U.denominator, U.parameter)) = "+
					"U.ambient.one",
				By(GoodOpenDenominatorValueNonzero.Read(good), field.MulRightInverseOn.Read(U.Ambient).At(valueIn)))
			away := GroupPremises(
				field.RingOn.Read(U.Ambient),
				Read(GoodOpenPolynomialsSubring, good),
				GoodOpenDenominatorInPolynomials.Read(good),
				ring_away.RingAwaySubring.At(
					a.TermAs[RingOps[A]]("field_ring(U.ambient)"),
					a.TermAs[Set[A]]("polynomial_image(field_ring(U.ambient), U.constants, U.parameter)"),
					value))
			a.Show(
				"k[t] with a(t) inverted holds the inverse of a(t), a point "+
					"of M inverting it, and the chart holds k[t] with a(t) inverted",
				BySets(GoodOpenChartHoldsBase.Read(good), inverted, field.InvIn.Read(U.Ambient).At(valueIn), away))
		}),
})}

// GoodOpenDenominatorInRational — a(t) lies in k(t): it lies in k[t], which
// lies in k(t).
var GoodOpenDenominatorInRational = goodOpenDenominatorInRationalThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorInRational",
	Key:  "prop_95891673c6737164",
	Build: GaloisGoodOpen.Law("polynomial_eval(U.denominator, U.parameter) ∈ "+
		"field_adjoin(U.ambient, U.constants, {U.parameter})",
		func(a *Argument, good Fact) {
			U := ReadGoodOpen(a, good)
			tm := GoodParameterInField(a, U.Parameter, good)
			a.Show(
				"a(t) lies in k[t], which lies in k(t), k being a subfield and t a point of M",
				BySets(
					GoodOpenDenominatorInPolynomials.Read(good),
					GroupPremises(
						GoodOpenConstantsSubfield.Read(good),
						algebraic_element.PolynomialImageRing.Read(U.Ambient).At(U.Constants, tm))))
		}),
})}

// GoodOpenDenominatorInverseInRational — k(t) holds the inverse of a(t): it
// is a subfield holding a(t).
var GoodOpenDenominatorInverseInRational = goodOpenDenominatorInverseInRationalThm{family.Add(registry.ProofEntry{
	Name: "GoodOpenDenominatorInverseInRational",
	Key:  "prop_b8527ee541ac7f7b",
	Build: GaloisGoodOpen.Law("U.ambient.inv(polynomial_eval(U.denominator, U.parameter)) ∈ "+
		"field_adjoin(U.ambient, U.constants, {U.parameter})",
		func(a *Argument, good Fact) {
			a.Show(
				"k(t) is a subfield holding a(t), so it holds its inverse",
				By(
					Read(GoodOpenRationalSubfield, good),
					Read(GoodOpenDenominatorInRational, good),
					field.SubfieldInv.At(
						a.TermAs[FieldOps[A]]("U.ambient"),
						a.TermAs[Set[A]]("field_adjoin(U.ambient, U.constants, {U.parameter})"),
						a.TermAs[A]("polynomial_eval(U.denominator, U.parameter)"))))
		}),
})}
