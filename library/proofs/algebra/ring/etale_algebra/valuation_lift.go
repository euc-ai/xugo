// valuation_lift.go — a tower of standard étale extensions over a Dedekind
// chart lifts into a valuation ring of an algebraically closed field at a
// point with the constants as residue field: the embedding of the base
// extends up the tower, one adjoined root at a time, so that the tower lands
// in the valuation ring and the point is what the non-units pull back to.

package etale_algebra

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// agreeModuloSubring — the members of a subfield G and a subring B on which a
// homomorphism w of G into T lands in a subring O and agrees, modulo an
// ideal I of O, with a homomorphism φ of B onto constants inside O, form a
// subring: w and φ keep sums, negatives and products, and
// w(x)w(y) − φ(x)φ(y) = w(x)(w(y) − φ(y)) + φ(y)(w(x) − φ(x)).
var agreeModuloSubring = agreeModuloSubringThm{family.Add(registry.ProofEntry{
	Name: "agreeModuloSubring",
	Key:  "prop_c94f7f01e209300a",
	Build: family.Theorem(Statement{
		Binders: "∀T:field_on(A). ∀O I G B k:set(A). ∀w φ:(A → A).",
		Hypotheses: []string{
			"subring(field_ring(T), O)",
			"ring_ideal(restrict_ring(field_ring(T), O), I)",
			"subfield(T, G)",
			"subring(field_ring(T), B)",
			"subfield(T, k)",
			"k ⊆ O",
			"ring_homomorphism(restrict_ring(field_ring(T), G), field_ring(T), w)",
			"ring_homomorphism(restrict_ring(field_ring(T), B), restrict_ring(field_ring(T), k), φ)",
		},
		Conclusion: "subring(field_ring(T), «agree»)",
		Abbrev: Abbrev{
			// The members on which w lands in O and agrees with φ modulo I.
			{Name: "agree", Text: "{x:A | x ∈ G ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ I}"},
		},
	}, func(
		a *Argument,
		T field.FieldFact[on.T],
		O, I, G, B, k *Expr[Set[A]],
		w, φ *Arrow[A, A],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"O is a subring",
			"I is an ideal of O",
			"G is a subfield",
			"B is a subring",
			"the constants are a subfield",
			"they lie in O",
			"w is a homomorphism from G",
			"φ is a homomorphism from B to the constants")
		ringO, ideal, fieldG, ringB, fieldK, kInO, wHom, φHom :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6], parts[7]
		ringT := a.TermAs[RingOps[A]]("field_ring(T)")
		ringOfO := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), O)")
		site := a.TermAs[FieldOps[A]]("T")
		inT := a.Have(
			"G and the constants lie in T",
			"G ⊆ T.carrier ∧ k ⊆ T.carrier",
			By(fieldG, fieldK, field.SubfieldSubset.At(site, G), field.SubfieldSubset.At(site, k)))
		commO := a.Have(
			"O is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(T), O))",
			By(ringO, comm_ring.SubringRingOn.Read(field.RingOn.Read(T)).At(O)))
		a.Show(
			"the subring laws hold of the members where w and φ agree modulo I",
			Simp(Fwd(comm_ring.SubringDef)),
			SplitConjAll(
				Case(
					"they lie in G, inside T",
					BySets(inT)),
				Case(
					"zero is one of them: w and φ keep it, and it lies in I",
					Derive(func(b *Argument) {
						values := b.Have(
							"w and φ send zero to zero, which lies in G, B, O and I",
							"w(T.zero) = T.zero ∧ φ(T.zero) = T.zero ∧ T.zero ∈ G ∧ T.zero ∈ B ∧ T.zero ∈ O ∧ T.zero ∈ I",
							By(
								ring_homomorphism.MapZero.Read(wHom),
								ring_homomorphism.MapZero.Read(φHom),
								field.SubfieldZero.At(site, G),
								comm_ring.SubringZero.At(ringT, B),
								comm_ring.SubringZero.At(ringT, O),
								ring_ideal.IdealZero.At(ringOfO, I),
								fieldG,
								ringB,
								ringO,
								ideal))
						b.Show(
							"zero minus zero is zero",
							ByArith(T, values))
					})),
				Case(
					"one is one of them: w and φ keep it, and one minus one lies in I",
					Derive(func(b *Argument) {
						values := b.Have(
							"w and φ send one to one, which lies in G, B and O, and zero lies in I",
							"w(T.one) = T.one ∧ φ(T.one) = T.one ∧ T.one ∈ G ∧ T.one ∈ B ∧ T.one ∈ O ∧ T.zero ∈ I",
							By(
								ring_homomorphism.MapOne.Read(wHom),
								ring_homomorphism.MapOne.Read(φHom),
								field.SubfieldOne.At(site, G),
								comm_ring.SubringOne.At(ringT, B),
								comm_ring.SubringOne.At(ringT, O),
								ring_ideal.IdealZero.At(ringOfO, I),
								fieldG,
								ringB,
								ringO,
								ideal))
						b.Show(
							"one minus one is zero",
							ByArith(T, values))
					})),
				Case(
					"a sum of two of them is one: w(x + y) − φ(x + y) is the sum of the two differences",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						both := b.Conjuncts(
							b.Assume(),
							"x is one of them",
							"so is y")
						xs := b.Conjuncts(
							both[0],
							"x lies in G",
							"x lies in B",
							"w(x) lies in O",
							"w(x) − φ(x) lies in I")
						ys := b.Conjuncts(
							both[1],
							"y lies in G",
							"y lies in B",
							"w(y) lies in O",
							"w(y) − φ(y) lies in I")
						values := b.Have(
							"w and φ keep the sum, which lies in G and B, and the values lie in T",
							"w(x + y) = w(x) + w(y) ∧ "+
								"φ(x + y) = φ(x) + φ(y) ∧ "+
								"x + y ∈ G ∧ "+
								"x + y ∈ B ∧ "+
								"w(x) ∈ T.carrier ∧ "+
								"w(y) ∈ T.carrier ∧ "+
								"φ(x) ∈ k ∧ "+
								"φ(y) ∈ k",
							By(
								xs[0],
								xs[1],
								ys[0],
								ys[1],
								ring_homomorphism.MapAdd.Read(wHom).AsFact().At(x, y),
								ring_homomorphism.MapAdd.Read(φHom).AsFact().At(x, y),
								ring_homomorphism.MapIn.Read(wHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(wHom).AsFact().At(y),
								ring_homomorphism.MapIn.Read(φHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(φHom).AsFact().At(y),
								field.SubfieldAdd.At(site, G, x, y),
								comm_ring.SubringAdd.At(ringT, B, x, y),
								fieldG,
								ringB))
						constants := b.Have(
							"φ(x) and φ(y) lie in T",
							"φ(x) ∈ T.carrier ∧ φ(y) ∈ T.carrier",
							BySets(values, inT))
						difference := b.Have(
							"w(x + y) − φ(x + y) is the sum of the two differences",
							"(w(x) + w(y)) - (φ(x) + φ(y)) = (w(x) - φ(x)) + (w(y) - φ(y))",
							ByArith(T, values, constants))
						b.Show(
							"so it lies in I, and w(x + y) in O",
							By(
								values,
								difference,
								xs[2],
								ys[2],
								xs[3],
								ys[3],
								comm_ring.SubringAdd.At(ringT, O, b.TermAs[A]("w(x)"), b.TermAs[A]("w(y)")),
								ring_ideal.IdealAdd.At(
									ringOfO,
									I,
									b.TermAs[A]("w(x) - φ(x)"),
									b.TermAs[A]("w(y) - φ(y)")),
								ringO,
								ideal))
					})),
				Case(
					"the negative of one of them is one: its difference is the negative of the difference",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						xs := b.Conjuncts(
							b.Assume(),
							"x lies in G",
							"x lies in B",
							"w(x) lies in O",
							"w(x) − φ(x) lies in I")
						values := b.Have(
							"w and φ keep the negative, which lies in G and B, and the values lie in T",
							"w(-x) = -w(x) ∧ φ(-x) = -φ(x) ∧ -x ∈ G ∧ -x ∈ B ∧ w(x) ∈ T.carrier ∧ φ(x) ∈ k",
							By(
								xs[0],
								xs[1],
								ring_homomorphism.MapNeg.Read(wHom).AsFact().At(x),
								ring_homomorphism.MapNeg.Read(φHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(wHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(φHom).AsFact().At(x),
								field.SubfieldNeg.At(site, G, x),
								comm_ring.SubringNeg.At(ringT, B, x),
								fieldG,
								ringB))
						constant := b.Have(
							"φ(x) lies in T",
							"φ(x) ∈ T.carrier",
							BySets(values, inT))
						difference := b.Have(
							"w(−x) − φ(−x) is the negative of w(x) − φ(x)",
							"-w(x) - -φ(x) = -(w(x) - φ(x))",
							ByArith(T, values, constant))
						b.Show(
							"so it lies in I, and w(−x) in O",
							By(
								values,
								difference,
								xs[2],
								xs[3],
								comm_ring.SubringNeg.At(ringT, O, b.TermAs[A]("w(x)")),
								commO,
								ring_ideal.IdealNeg.At(ringOfO, I, b.TermAs[A]("w(x) - φ(x)")),
								ringO,
								ideal))
					})),
				Case(
					"a product of two of them is one: w(x)w(y) − φ(x)φ(y) is w(x)(w(y) − φ(y)) + φ(y)(w(x) − φ(x))",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						y := b.FixAs[A]("y")
						both := b.Conjuncts(
							b.Assume(),
							"x is one of them",
							"so is y")
						xs := b.Conjuncts(
							both[0],
							"x lies in G",
							"x lies in B",
							"w(x) lies in O",
							"w(x) − φ(x) lies in I")
						ys := b.Conjuncts(
							both[1],
							"y lies in G",
							"y lies in B",
							"w(y) lies in O",
							"w(y) − φ(y) lies in I")
						values := b.Have(
							"w and φ keep the product, which lies in G and B, and the values lie in T",
							"w(x * y) = w(x) * w(y) ∧ "+
								"φ(x * y) = φ(x) * φ(y) ∧ "+
								"x * y ∈ G ∧ "+
								"x * y ∈ B ∧ "+
								"w(x) ∈ T.carrier ∧ "+
								"w(y) ∈ T.carrier ∧ "+
								"φ(x) ∈ k ∧ "+
								"φ(y) ∈ k",
							By(
								xs[0],
								xs[1],
								ys[0],
								ys[1],
								ring_homomorphism.MapMul.Read(wHom).AsFact().At(x, y),
								ring_homomorphism.MapMul.Read(φHom).AsFact().At(x, y),
								ring_homomorphism.MapIn.Read(wHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(wHom).AsFact().At(y),
								ring_homomorphism.MapIn.Read(φHom).AsFact().At(x),
								ring_homomorphism.MapIn.Read(φHom).AsFact().At(y),
								field.SubfieldMul.At(site, G, x, y),
								comm_ring.SubringMul.At(ringT, B, x, y),
								fieldG,
								ringB))
						constants := b.Have(
							"φ(x) and φ(y) lie in T, and φ(y) in O",
							"φ(x) ∈ T.carrier ∧ φ(y) ∈ T.carrier ∧ φ(y) ∈ O",
							BySets(values, inT, kInO))
						difference := b.Have(
							"w(xy) − φ(xy) is w(x)(w(y) − φ(y)) + φ(y)(w(x) − φ(x))",
							"w(x) * w(y) - φ(x) * φ(y) = w(x) * (w(y) - φ(y)) + φ(y) * (w(x) - φ(x))",
							ByArith(T, values, constants))
						b.Show(
							"so it lies in I, and w(xy) in O",
							By(
								values,
								difference,
								constants,
								xs[2],
								ys[2],
								xs[3],
								ys[3],
								comm_ring.SubringMul.At(ringT, O, b.TermAs[A]("w(x)"), b.TermAs[A]("w(y)")),
								ring_ideal.IdealMul.At(ringOfO, I, b.TermAs[A]("w(x)"), b.TermAs[A]("w(y) - φ(y)")),
								ring_ideal.IdealMul.At(ringOfO, I, b.TermAs[A]("φ(y)"), b.TermAs[A]("w(x) - φ(x)")),
								ring_ideal.IdealAdd.At(
									ringOfO,
									I,
									b.TermAs[A]("w(x) * (w(y) - φ(y))"),
									b.TermAs[A]("φ(y) * (w(x) - φ(x))")),
								ringO,
								ideal))
					}))))
	}),
})}

// standardEtaleStepValuationLift — one step of the lift. Y is X with a root θ
// of a monic polynomial adjoined and b inverted; y embeds the fractions of X
// in T, landing X in a valuation ring O and agreeing there, modulo the
// non-units, with a residue map φ onto the constants. The minimal polynomial g
// of θ over the fractions of X has its coefficients in X, X being integrally
// closed; g(c) has the residue of g(θ) = 0 at the residue c of θ, so the
// transported g is a non-unit at c and has a root ρ with c − ρ a non-unit.
// Sending θ to ρ extends y; the members where the extension agrees with φ
// modulo the non-units are a subring holding X and θ, so X[θ], and b, which φ
// does not kill, goes to a unit of O, whose inverse is again one of them.
var standardEtaleStepValuationLift = standardEtaleStepValuationLiftThm{family.Add(registry.ProofEntry{
	Name: "standardEtaleStepValuationLift",
	Key:  "prop_441b8450bbc2a88b",
	Build: family.Theorem(Statement{
		Binders: "∀T:field_on(A). ∀Λ k X Y B O:set(A). ∀φ y:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(T)",
			"subfield(T, Λ)",
			"subfield(T, k)",
			"k ⊆ X",
			"standard_etale_extension(restrict_field(T, Λ), X, Y)",
			"integrally_closed_in(restrict_ring(field_ring(T), X), «fracX»)",
			"Y ⊆ B",
			"subring(field_ring(T), B)",
			"ring_homomorphism(restrict_ring(field_ring(T), B), restrict_ring(field_ring(T), k), φ)",
			"∀c:A. c ∈ k ⇒ φ(c) = c",
			"subring(field_ring(T), O)",
			"∀x:A. x ∈ T.carrier ∧ x ≠ T.zero ⇒ x ∈ O ∨ T.inv(x) ∈ O",
			"ring_homomorphism(restrict_ring(field_ring(T), «fracX»), field_ring(T), y)",
			"∀c:A. c ∈ k ⇒ y(c) = c",
			"∀x:A. x ∈ X ⇒ y(x) ∈ O ∧ y(x) - φ(x) ∈ «m»",
		},
		Conclusion: "∃z:(A → A). " +
			"    ring_homomorphism(restrict_ring(field_ring(T), «fracY»), field_ring(T), z) ∧ " +
			"    (∀x:A. x ∈ X ⇒ z(x) = y(x)) ∧ " +
			"    (∀x:A. x ∈ Y ⇒ z(x) ∈ O ∧ z(x) - φ(x) ∈ «m»)",
		Abbrev: Abbrev{
			// The non-units of O.
			{Name: "m", Text: "{a:A | a ∈ O ∧ ¬ring_unit(restrict_ring(field_ring(T), O), a)}"},
			// The fractions of X and of Y in T.
			{Name: "fracX", Text: "subring_localization(field_ring(restrict_field(T, Λ)), X, {T.zero})"},
			{Name: "fracY", Text: "subring_localization(field_ring(restrict_field(T, Λ)), Y, {T.zero})"},
		},
	}, func(
		a *Argument,
		T field.FieldFact[on.T],
		Λ, k, X, Y, B, O *Expr[Set[A]],
		φ, y *Arrow[A, A],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"T is algebraically closed",
			"Λ is a subfield of T",
			"the constants are a subfield of T",
			"X holds the constants",
			"Y is a standard étale extension of X inside Λ",
			"X is integrally closed in its fractions",
			"Y lies in B",
			"B is a subring",
			"φ is a homomorphism of B to the constants",
			"φ fixes the constants",
			"O is a subring",
			"O is a valuation ring of T",
			"y is a homomorphism of the fractions of X into T",
			"y fixes the constants",
			"y lands X in O, agreeing with φ modulo the non-units")
		closed, fieldΛ, fieldK, kInX, step, intClosed, yInB, ringB :=
			parts[0],
			parts[1],
			parts[2],
			parts[3],
			parts[4],
			parts[5],
			parts[6],
			parts[7]
		φHom, φFixes, ringO, valuation, yHom, yFixes, agreeing :=
			parts[8],
			parts[9],
			parts[10],
			parts[11],
			parts[12],
			parts[13],
			parts[14]
		site := a.TermAs[FieldOps[A]]("T")
		ringT := a.TermAs[RingOps[A]]("field_ring(T)")
		ringOfO := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), O)")
		ringOfX := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), X)")
		ringOfB := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), B)")
		ringOfK := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), k)")
		ringOfFracX := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), «fracX»)")
		fieldL := a.TermAs[FieldOps[A]]("restrict_field(T, Λ)")
		ringL := a.TermAs[RingOps[A]]("field_ring(restrict_field(T, Λ))")
		fracX := a.TermAs[Set[A]]("«fracX»")
		fracY := a.TermAs[Set[A]]("«fracY»")
		nonunits := a.TermAs[Set[A]]("«m»")
		zero := a.TermAs[A]("T.zero")
		ideal := a.Have(
			"the non-units of O are an ideal of it",
			"ring_ideal(restrict_ring(field_ring(T), O), «m»)",
			By(T, ringO, valuation, At(valuation_ring.ValuationNonunitsIdeal, site, O)))
		commO := a.Have(
			"O is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(T), O))",
			By(ringO, comm_ring.SubringRingOn.Read(field.RingOn.Read(T)).At(O)))
		inner := a.Have(
			"Λ is a field, and Λ and the constants lie in T",
			"field_on(restrict_field(T, Λ)) ∧ Λ ⊆ T.carrier ∧ k ⊆ T.carrier",
			By(fieldΛ, fieldK, field.SubfieldFieldOn.Read(T).At(Λ), field.SubfieldSubset.At(site, k)))
		fieldOnL := a.Have(
			"Λ is a field",
			"field_on(restrict_field(T, Λ))",
			By(inner))
		ext := a.Conjuncts(
			a.Unfolded(step, StandardEtaleExtensionDef),
			"X is a subring of Λ",
			"Y is X with a root θ of a monic polynomial adjoined and an element b inverted")
		θ, p, bElem, datum := a.Unpack3As[A, Fun[Nat, A], A](ext[1], "θ", "p", "b")
		facts := a.Conjuncts(
			datum,
			"θ lies in Λ",
			"p has its coefficients in X",
			"p is monic",
			"θ is a root of p",
			"b lies in X[θ]",
			"b is not zero",
			"Y is X[θ] with b inverted",
			"the derivative of p at θ is a unit of Y")
		adjoinedRing := a.TermAs[Set[A]]("polynomial_image(field_ring(restrict_field(T, Λ)), X, θ)")
		ringX := a.Have(
			"X is a subring of T inside Λ",
			"subring(field_ring(T), X) ∧ X ⊆ Λ ∧ X ⊆ T.carrier",
			Derive(func(d *Argument) {
				laws := d.Simplified(ext[0], Fwd(comm_ring.SubringDef))
				d.Show(
					"the subring laws do not see where the ring is restricted",
					Simp(Fwd(comm_ring.SubringDef)),
					BySets(inner, laws))
			}))
		commX := a.Have(
			"X is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(T), X))",
			By(ringX, comm_ring.SubringRingOn.Read(field.RingOn.Read(T)).At(X)))
		frac := a.Have(
			"the fractions of X are a subfield of T holding X, inside Λ",
			"subfield(T, «fracX») ∧ X ⊆ «fracX» ∧ «fracX» ⊆ Λ",
			Derive(func(d *Argument) {
				inL := d.Have(
					"the fractions of X are a subfield of Λ holding X",
					"subfield(restrict_field(T, Λ), «fracX») ∧ X ⊆ «fracX»",
					By(
						fieldOnL,
						ext[0],
						subring_localization.SubringLocalizationAtZero.At(fieldL, X),
						integral_element.SubringFractionField.At(fieldL, X)))
				d.Show(
					"so a subfield of T inside Λ",
					By(fieldΛ, inL, field.SubfieldTrans.At(site, Λ, fracX), field.SubfieldSubset.At(fieldL, fracX)))
			}))
		adjoined := a.Conjuncts(
			GroupPremises(
				fieldOnL,
				ext[0],
				facts[0],
				algebraic_element.PolynomialImageSubring.At(fieldL, X, θ)),
			"X[θ] is a subring of Λ",
			"it holds X",
			"it holds θ")
		adjoinedIn := a.Have(
			"X[θ] lies in Λ, and b in Λ and T",
			"polynomial_image(field_ring(restrict_field(T, Λ)), X, θ) ⊆ Λ ∧ b ∈ Λ ∧ b ∈ T.carrier",
			Derive(func(d *Argument) {
				laws := d.Simplified(adjoined[0], Fwd(comm_ring.SubringDef))
				d.Show(
					"a subring of Λ lies in Λ",
					BySets(laws, facts[4], inner))
			}))
		inverse := a.Have(
			"b has an inverse in Λ",
			"T.inv(b) ∈ Λ ∧ b * T.inv(b) = T.one ∧ T.inv(b) ∈ T.carrier",
			By(
				fieldΛ,
				adjoinedIn,
				facts[5],
				inner,
				field.SubfieldInv.At(site, Λ, bElem),
				field.InvIn.Read(T).AsFact().At(bElem),
				field.MulRightInverseOn.Read(T).AsFact().At(bElem)))
		away := a.Conjuncts(
			GroupPremises(
				Read(field.RingOn, fieldOnL),
				adjoined[0],
				facts[4],
				ring_away.RingAwaySubring.At(ringL, adjoinedRing, bElem)),
			"X[θ] lies in Y",
			"Y is a subring of Λ",
			"Y holds every inverse of b")
		inY := a.Have(
			"θ, b, its inverse and X lie in Y, which lies in Λ",
			"θ ∈ Y ∧ b ∈ Y ∧ T.inv(b) ∈ Y ∧ X ⊆ Y ∧ Y ⊆ Λ",
			Derive(func(d *Argument) {
				laws := d.Simplified(away[1], Fwd(comm_ring.SubringDef))
				invIn := d.Have(
					"the inverse of b lies in X[θ] with b inverted",
					"T.inv(b) ∈ "+
						"ring_away(field_ring(restrict_field(T, Λ)), "+
						"    polynomial_image(field_ring(restrict_field(T, Λ)), X, θ), "+
						"    b)",
					By(inverse, away[2].At(d.TermAs[A]("T.inv(b)"))))
				d.Show(
					"Y holds X[θ], which holds X, θ and b, and the inverse of b, and lies in Λ",
					BySets(facts[6], adjoined[1], adjoined[2], facts[4], away[0], laws, invIn))
			}))
		inB := a.Have(
			"θ, b, its inverse and X lie in B, and θ in T",
			"θ ∈ B ∧ b ∈ B ∧ T.inv(b) ∈ B ∧ X ⊆ B ∧ θ ∈ T.carrier",
			BySets(inY, yInB, inner))
		θInT := a.Have(
			"θ lies in T",
			"θ ∈ T.carrier",
			By(inB))
		θM := a.MemberOf[on.T](θ, θInT)
		c := a.TermAs[A]("φ(θ)")
		residue := a.Have(
			"the residue c = φ(θ) of θ is a constant, so it lies "+
				"in X, in B and in T, y fixes it, and y(c) lies in O",
			"φ(θ) ∈ k ∧ φ(θ) ∈ X ∧ φ(θ) ∈ B ∧ φ(θ) ∈ T.carrier ∧ φ(θ) ∈ «fracX» ∧ y(φ(θ)) = φ(θ) ∧ φ(θ) ∈ O",
			Derive(func(d *Argument) {
				constant := d.Have(
					"φ(θ) is a constant",
					"φ(θ) ∈ k",
					By(inB, ring_homomorphism.MapIn.Read(φHom).AsFact().At(θ)))
				members := d.Have(
					"so it lies in X, B and T, and among the fractions of X",
					"φ(θ) ∈ X ∧ φ(θ) ∈ B ∧ φ(θ) ∈ T.carrier ∧ φ(θ) ∈ «fracX»",
					BySets(constant, kInX, inB, inner, frac))
				d.Show(
					"and y fixes it, landing it in O",
					By(constant, members, yFixes.At(c), agreeing.At(c)))
			}))
		positive := a.Have(
			"p, monic with a root, has positive degree",
			"0 < polynomial_degree(p)",
			Derive(func(d *Argument) {
				notPositive := d.SupposeNot()
				overT := d.Have(
					"p has its coefficients in T",
					"polynomial_over(T.carrier, p)",
					By(
						facts[1],
						ringX,
						inner,
						polynomial.PolynomialOverMono.At(zero, X, a.TermAs[Set[A]]("T.carrier"), p)))
				isOne := d.Have(
					"then p, monic of degree zero, is the one polynomial",
					"p = basis_vector(0)",
					By(
						overT,
						facts[2],
						notPositive,
						nat_order.PosIffNonzero.At(d.TermAs[Nat]("polynomial_degree(p)")),
						polynomial.MonicDegreeZero.Read(field.RingOn.Read(T)).At(p)))
				valueOne := d.Have(
					"so its value at θ is θ ^ 0 = one",
					"polynomial_eval(p, θ) = T.one",
					isOne.Rw(),
					By(
						Normalized,
						polynomial_evaluation.EvalBasisVector.Read(field.RingOn.Read(T)).At(d.TermAs[Nat]("0"), θM),
						comm_monoid.MonoidPowDef))
				d.Show(
					"but θ is a root of p, and one is not zero",
					By(valueOne, facts[3], field.OneNotZeroOn.Read(T)))
			}))
		integral := a.Have(
			"θ is integral over X",
			"integral_over(restrict_ring(field_ring(T), X), θ)",
			By(facts[1], facts[2], facts[3], positive, integral_element.IntegralOverDef))
		g := a.TermAs[Fun[Nat, A]]("minimal_polynomial(T, «fracX», θ)")
		overX := a.Have(
			"the minimal polynomial g of θ over the fractions of X has its coefficients in X",
			"polynomial_over(X, minimal_polynomial(T, «fracX», θ))",
			By(
				T,
				ringX,
				frac,
				intClosed,
				θInT,
				integral,
				algebraic_closure.MinimalPolynomialOverClosed.At(site, X, fracX, θ)))
		algebraic := a.Have(
			"θ is algebraic over the fractions of X",
			"algebraic_over(T, «fracX», θ)",
			By(
				facts[1],
				facts[2],
				facts[3],
				frac,
				field.OneNotZeroOn.Read(T),
				polynomial.PolynomialOverMono.At(zero, X, fracX, p),
				polynomial.PolynomialMonicDef,
				vec_space.VecZeroDef,
				algebraic_element.AlgebraicOverDef))
		spec := a.Conjuncts(
			GroupPremises(frac, algebraic, algebraic_element.MinimalPolynomialSpec.Read(T).At(fracX, θM)),
			"g has its coefficients in the fractions of X",
			"g is monic",
			"θ is a root of g",
			"g has the least degree of the polynomials vanishing at θ")
		overB := a.Have(
			"g has its coefficients in B and in the fractions of X",
			"polynomial_over(B, minimal_polynomial(T, «fracX», θ)) ∧ "+
				"polynomial_over(«fracX», minimal_polynomial(T, «fracX», θ))",
			By(overX, inB, spec[0], polynomial.PolynomialOverMono.At(zero, X, B, g)))
		atθ := a.Have(
			"the residues of the coefficients of g vanish at c, as g does at θ",
			"polynomial_eval(λi:num. φ(minimal_polynomial(T, «fracX», θ, i)), φ(θ)) = T.zero",
			By(
				φHom,
				overB,
				inB,
				spec[2],
				ring_homomorphism.MapZero.Read(φHom),
				polynomial_evaluation.EvalAlongHomomorphism.At(ringOfB, ringOfK, φ, g, θ)))
		atC := a.Have(
			"so g(c), a member of X, has residue zero",
			"polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ)) ∈ X ∧ "+
				"φ(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))) = T.zero",
			By(
				commX,
				φHom,
				overX,
				overB,
				residue,
				atθ,
				φFixes.At(c),
				polynomial_evaluation.EvalIn.At(ringOfX, g, c),
				polynomial_evaluation.EvalAlongHomomorphism.At(ringOfB, ringOfK, φ, g, c)))
		gc := a.TermAs[A]("polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))")
		h := a.TermAs[Fun[Nat, A]]("λi:num. y(minimal_polynomial(T, «fracX», θ, i))")
		image := a.Have(
			"y carries g(c) to the transported g at c",
			"y(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))) = "+
				"polynomial_eval(λi:num. y(minimal_polynomial(T, «fracX», θ, i)), φ(θ))",
			By(
				yHom,
				overB,
				residue,
				frac,
				polynomial_evaluation.EvalAlongHomomorphism.At(ringOfFracX, ringT, y, g, c)))
		nonunitAtC := a.Have(
			"so the transported g is a non-unit of O at c: y(g(c)) "+
				"agrees modulo the non-units with the residue zero",
			"polynomial_eval(λi:num. y(minimal_polynomial(T, «fracX», θ, i)), φ(θ)) ∈ «m»",
			Derive(func(d *Argument) {
				there := d.Conjuncts(
					GroupPremises(atC, agreeing.At(gc)),
					"y(g(c)) lies in O",
					"y(g(c)) − φ(g(c)) is a non-unit")
				inT := d.Have(
					"y(g(c)) lies in T",
					"y(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))) ∈ T.carrier",
					BySets(there[0], ringO, comm_ring.SubringDef))
				same := d.Have(
					"its residue being zero, y(g(c)) is its own difference with the residue",
					"y(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))) - "+
						"φ(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ))) = "+
						"y(polynomial_eval(minimal_polynomial(T, «fracX», θ), φ(θ)))",
					ByArith(T, atC, inT))
				d.Show(
					"as y(g(c)) is the transported g at c",
					By(there[1], same, image))
			}))
		transported := a.Have(
			"the transported g is monic over O",
			"polynomial_over(O, λi:num. y(minimal_polynomial(T, «fracX», θ, i))) ∧ "+
				"polynomial_monic(λi:num. y(minimal_polynomial(T, «fracX», θ, i)))",
			By(
				overX,
				spec[1],
				frac,
				yHom,
				agreeing,
				ring_homomorphism.MapZero.Read(yHom),
				field.SubfieldFieldOn.Read(T).At(fracX),
				field.RestrictFieldRing.At(site, fracX),
				polynomial.PolynomialOverMap.At(y, zero, zero, X, O, g),
				algebraic_element.FieldEmbeddingMonic.At(
					a.TermAs[FieldOps[A]]("restrict_field(T, «fracX»)"), site, y, X, g)))
		ρ, near := a.ObtainAs[A](
			"a root ρ of the transported g with c − ρ a non-unit of O",
			"∃ρ:A. "+
				"    ρ ∈ T.carrier ∧ "+
				"    polynomial_eval(λi:num. y(minimal_polynomial(T, «fracX», θ, i)), ρ) = T.zero ∧ "+
				"    φ(θ) - ρ ∈ O ∧ "+
				"    ¬ring_unit(restrict_ring(field_ring(T), O), φ(θ) - ρ)",
			By(
				T,
				closed,
				ringO,
				valuation,
				transported,
				residue,
				nonunitAtC,
				At(valuation_ring.ValuationRootNearResidue, site, O, h, c)),
			Named("ρ"))
		roots := a.Conjuncts(
			near,
			"ρ lies in T",
			"ρ is a root of the transported g",
			"c − ρ lies in O",
			"c − ρ is not a unit of O")
		G := a.TermAs[Set[A]]("field_adjoin(T, «fracX», {θ})")
		w, extended := a.ObtainAs[Fun[A, A]](
			"sending θ to ρ extends y to the fractions of X with θ adjoined",
			"∃w:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(T), field_adjoin(T, «fracX», {θ})), "+
				"        field_ring(T), "+
				"        w) ∧ "+
				"    (∀x:A. x ∈ «fracX» ⇒ w(x) = y(x)) ∧ "+
				"    w(θ) = ρ",
			By(
				T,
				frac,
				yHom,
				θInT,
				algebraic,
				roots[0],
				roots[1],
				algebraic_element.AdjoinEmbeddingAtRoot.At(site, site, fracX, y, θ, ρ)),
			Named("w"))
		extension := a.Conjuncts(
			extended,
			"w is a homomorphism of the fractions of X with θ adjoined",
			"w extends y",
			"w sends θ to ρ")
		singleton := a.Have(
			"θ alone lies in Λ and in T",
			"{θ} ⊆ Λ ∧ {θ} ⊆ T.carrier",
			BySets(facts[0], θInT))
		adjoinedField := a.Have(
			"the fractions of X with θ adjoined are a subfield of T, inside Λ",
			"subfield(T, field_adjoin(T, «fracX», {θ})) ∧ "+
				"«fracX» ⊆ field_adjoin(T, «fracX», {θ}) ∧ "+
				"{θ} ⊆ field_adjoin(T, «fracX», {θ}) ∧ "+
				"field_adjoin(T, «fracX», {θ}) ⊆ Λ",
			By(
				T,
				frac,
				singleton,
				fieldΛ,
				field.SubfieldSubset.At(site, fracX),
				algebraic_element.AdjoinSubfield.Read(T).At(fracX, a.TermAs[Set[A]]("{θ}")),
				algebraic_element.AdjoinLeast.Read(T).At(fracX, a.TermAs[Set[A]]("{θ}"), Λ)))
		θInG := a.Have(
			"θ lies in the adjoined field",
			"θ ∈ field_adjoin(T, «fracX», {θ})",
			BySets(adjoinedField))
		kInO := a.Have(
			"the constants lie in O, fixed by y",
			"k ⊆ O",
			BySets(kInX, yFixes, agreeing))
		agree := a.TermAs[Set[A]](
			"{x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}")
		agreeT := a.Have(
			"the members where w agrees with φ modulo the non-units are a subring",
			"subring(field_ring(T), "+
				"    {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»})",
			By(
				T,
				ringO,
				ideal,
				adjoinedField,
				ringB,
				fieldK,
				kInO,
				extension[0],
				φHom,
				At(agreeModuloSubring, site, O, nonunits, G, B, k, w, φ)))
		agreeL := a.Have(
			"of Λ too, lying in Λ",
			"subring(field_ring(restrict_field(T, Λ)), "+
				"    {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}) ∧ "+
				"comm_ring_on(restrict_ring(field_ring(restrict_field(T, Λ)), "+
				"        {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}))",
			Derive(func(d *Argument) {
				laws := d.Simplified(agreeT, Fwd(comm_ring.SubringDef))
				ofL := d.Have(
					"the subring laws do not see where the ring is restricted",
					"subring(field_ring(restrict_field(T, Λ)), "+
						"    {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»})",
					Simp(Fwd(comm_ring.SubringDef)),
					BySets(adjoinedField, laws))
				d.Show(
					"and a subring of a field is a commutative ring",
					By(ofL, comm_ring.SubringRingOn.Read(Read(field.RingOn, fieldOnL)).At(agree)))
			}))
		xIn := a.Have(
			"X lies there: w is y on X",
			"X ⊆ {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(d *Argument) {
				x := d.FixAs[A]("x")
				inX := d.Assume()
				members := d.Have(
					"x lies among the fractions of X, in the adjoined field and in B",
					"x ∈ «fracX» ∧ x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B",
					BySets(inX, frac, adjoinedField, inB))
				d.Show(
					"w(x) = y(x) lies in O and agrees with φ(x) modulo the non-units",
					By(inX, members, extension[1].At(x), agreeing.At(x)))
			}))
		θIn := a.Have(
			"θ lies there: w(θ) = ρ lies in O and ρ − c is a non-unit",
			"θ ∈ {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}",
			Derive(func(d *Argument) {
				members := d.Have(
					"ρ and c lie in T",
					"ρ ∈ T.carrier ∧ φ(θ) ∈ T.carrier",
					By(roots[0], residue))
				shifted := d.Have(
					"ρ is c less c − ρ, and ρ − c the negative of c − ρ",
					"ρ = φ(θ) + -(φ(θ) - ρ) ∧ ρ - φ(θ) = -(φ(θ) - ρ)",
					ByArith(T, members))
				negative := d.Have(
					"the negative of the non-unit c − ρ is a non-unit",
					"-(φ(θ) - ρ) ∈ «m»",
					By(
						roots[2],
						roots[3],
						commO,
						ideal,
						ring_ideal.IdealNeg.At(ringOfO, nonunits, d.TermAs[A]("φ(θ) - ρ"))))
				inO := d.Have(
					"so ρ lies in O",
					"ρ ∈ O",
					By(
						Normalized,
						shifted,
						residue,
						roots[2],
						negative,
						ringO,
						comm_ring.SubringNeg.At(ringT, O, d.TermAs[A]("φ(θ) - ρ")),
						comm_ring.SubringAdd.At(ringT, O, c, d.TermAs[A]("-(φ(θ) - ρ)"))))
				d.Show(
					"θ lies in the adjoined field and in B",
					By(θInG, inB, extension[2], inO, shifted, negative))
			}))
		polynomialsIn := a.Have(
			"so X[θ] lies there",
			"polynomial_image(field_ring(restrict_field(T, Λ)), X, θ) ⊆ "+
				"{x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}",
			By(fieldOnL, agreeL, xIn, θIn, algebraic_element.PolynomialImageLeast.At(fieldL, X, agree, θ)))
		residueB := a.Have(
			"φ does not kill b, whose inverse lies in B",
			"φ(b) ∈ k ∧ φ(b) ≠ T.zero ∧ φ(b) ∈ T.carrier",
			Derive(func(d *Argument) {
				values := d.Have(
					"φ(b) φ(b⁻¹) = φ(1) = 1, both in the constants",
					"φ(b) * φ(T.inv(b)) = T.one ∧ φ(b) ∈ k ∧ φ(T.inv(b)) ∈ k",
					By(
						inB,
						inverse,
						ring_homomorphism.MapMul.Read(φHom).AsFact().At(bElem, d.TermAs[A]("T.inv(b)")),
						ring_homomorphism.MapOne.Read(φHom),
						ring_homomorphism.MapIn.Read(φHom).AsFact().At(bElem),
						ring_homomorphism.MapIn.Read(φHom).AsFact().At(d.TermAs[A]("T.inv(b)"))))
				members := d.Have(
					"they lie in T",
					"φ(b) ∈ T.carrier ∧ φ(T.inv(b)) ∈ T.carrier",
					BySets(values, inner))
				d.Show(
					"one is not zero",
					ByArith(T, values, members))
			}))
		unitB := a.Have(
			"so w(b) is a unit of O: it agrees with the nonzero constant φ(b) modulo the non-units",
			"w(b) ∈ O ∧ w(b) - φ(b) ∈ «m» ∧ T.inv(w(b)) ∈ O ∧ w(b) * T.inv(w(b)) = T.one",
			Derive(func(d *Argument) {
				there := d.Have(
					"b lies in X[θ], so w(b) lies in O and agrees with φ(b) modulo the non-units",
					"w(b) ∈ O ∧ w(b) - φ(b) ∈ «m»",
					BySets(facts[4], polynomialsIn))
				constantInverse := d.Have(
					"φ(b) has its inverse among the constants",
					"T.inv(φ(b)) ∈ k ∧ φ(b) * T.inv(φ(b)) = T.one",
					By(
						residueB,
						fieldK,
						field.SubfieldInv.At(site, k, d.TermAs[A]("φ(b)")),
						field.MulRightInverseOn.Read(T).AsFact().At(d.TermAs[A]("φ(b)"))))
				invertible := d.Have(
					"so φ(b) is a unit of O, its inverse a constant",
					"T.inv(φ(b)) ∈ O ∧ φ(b) * T.inv(φ(b)) = T.one ∧ φ(b) ∈ O",
					BySets(constantInverse, residueB, kInO))
				unit := d.Have(
					"w(b) is a unit of O, or φ(b) = w(b) − (w(b) − φ(b)) would be a non-unit",
					"ring_unit(restrict_ring(field_ring(T), O), w(b))",
					Derive(func(e *Argument) {
						not := e.SupposeNot()
						inM := e.Have(
							"w(b) would be a non-unit",
							"w(b) ∈ «m»",
							By(there, not))
						members := e.Have(
							"w(b) and φ(b) lie in T",
							"w(b) ∈ T.carrier ∧ φ(b) ∈ T.carrier",
							BySets(there, residueB, ringO, comm_ring.SubringDef))
						difference := e.Have(
							"φ(b) is w(b) less w(b) − φ(b)",
							"φ(b) = w(b) + -(w(b) - φ(b))",
							ByArith(T, members))
						φInM := e.Have(
							"then φ(b) = w(b) − (w(b) − φ(b)) would be a non-unit",
							"φ(b) ∈ «m»",
							By(
								inM,
								there,
								difference,
								commO,
								ideal,
								ring_ideal.IdealSub.At(ringOfO, nonunits, e.TermAs[A]("w(b)"), e.TermAs[A]("w(b) - φ(b)"))))
						φUnit := e.Have(
							"but φ(b) is a unit of O, its inverse a constant",
							"ring_unit(restrict_ring(field_ring(T), O), φ(b))",
							By(invertible, At(ring_ideal.RingUnitDef.Inst[A](), ringOfO, e.TermAs[A]("φ(b)"))))
						e.Show(
							"which no member of the ideal of non-units is",
							By(φInM, φUnit))
					}))
				_, inverseOf := d.ObtainAs[A](
					"an inverse v of w(b) in O",
					"∃v:A. v ∈ O ∧ w(b) * v = T.one",
					By(unit, At(ring_ideal.RingUnitDef.Inst[A](), ringOfO, d.TermAs[A]("w(b)"))),
					Named("v"))
				members := d.Have(
					"w(b) and v lie in T",
					"w(b) ∈ T.carrier ∧ v ∈ T.carrier",
					BySets(there, inverseOf, ringO, comm_ring.SubringDef))
				same := d.Have(
					"v is the inverse of w(b) in T",
					"T.inv(w(b)) = v",
					By(
						inverseOf,
						members,
						field.InvRightUniqueOn.Read(T).AsFact().At(d.TermAs[A]("w(b)"), d.TermAs[A]("v"))))
				d.Show(
					"so the inverse of w(b) in T lies in O",
					By(Normalized, there, inverseOf, same))
			}))
		inverseIn := a.Have(
			"the inverse of b lies there: w(b⁻¹) = w(b)⁻¹ agrees with φ(b)⁻¹ = φ(b⁻¹) modulo the non-units",
			"T.inv(b) ∈ {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}",
			Derive(func(d *Argument) {
				binv := d.TermAs[A]("T.inv(b)")
				inG := d.Have(
					"b and its inverse lie in the adjoined field",
					"b ∈ field_adjoin(T, «fracX», {θ}) ∧ T.inv(b) ∈ field_adjoin(T, «fracX», {θ})",
					Derive(func(e *Argument) {
						bIn := e.Have(
							"b lies in X[θ], inside the adjoined field",
							"b ∈ field_adjoin(T, «fracX», {θ})",
							BySets(facts[4], polynomialsIn))
						e.Show(
							"a subfield holds the inverse",
							By(bIn, adjoinedField, field.SubfieldInv.At(site, G, bElem)))
					}))
				values := d.Have(
					"w and φ keep the product of b and its inverse, which is one",
					"w(b) * w(T.inv(b)) = T.one ∧ "+
						"φ(b) * φ(T.inv(b)) = T.one ∧ "+
						"w(T.inv(b)) ∈ T.carrier ∧ "+
						"φ(T.inv(b)) ∈ k",
					By(
						inG,
						inB,
						inverse,
						ring_homomorphism.MapMul.Read(extension[0]).AsFact().At(bElem, binv),
						ring_homomorphism.MapOne.Read(extension[0]),
						ring_homomorphism.MapMul.Read(φHom).AsFact().At(bElem, binv),
						ring_homomorphism.MapOne.Read(φHom),
						ring_homomorphism.MapIn.Read(extension[0]).AsFact().At(binv),
						ring_homomorphism.MapIn.Read(φHom).AsFact().At(binv)))
				members := d.Have(
					"w(b), φ(b) and their partners lie in T",
					"w(b) ∈ T.carrier ∧ φ(b) ∈ T.carrier ∧ φ(T.inv(b)) ∈ T.carrier ∧ w(T.inv(b)) ∈ T.carrier",
					BySets(values, unitB, residueB, ringO, inner, comm_ring.SubringDef))
				inverseO := d.Have(
					"so w(b⁻¹) is the inverse of w(b), which lies in O, and φ(b⁻¹) is a constant, in O",
					"w(T.inv(b)) = T.inv(w(b)) ∧ w(T.inv(b)) ∈ O ∧ φ(T.inv(b)) ∈ O",
					Derive(func(e *Argument) {
						same := e.Have(
							"w(b⁻¹) is the inverse of w(b)",
							"w(T.inv(b)) = T.inv(w(b))",
							By(
								values,
								members,
								field.InvRightUniqueOn.Read(T).AsFact().At(e.TermAs[A]("w(b)"), e.TermAs[A]("w(T.inv(b))"))))
						e.Show(
							"the inverse of w(b) lies in O, and the constants do",
							BySets(same, unitB, values, kInO))
					}))
				products := d.Conjuncts(
					values,
					"w(b) w(b⁻¹) = 1",
					"φ(b) φ(b⁻¹) = 1",
					"w(b⁻¹) lies in T",
					"φ(b⁻¹) is a constant")
				difference := d.Have(
					"w(b⁻¹) − φ(b⁻¹) is φ(b⁻¹) w(b⁻¹) (φ(b) − w(b)), as w(b) w(b⁻¹) = φ(b) φ(b⁻¹) = 1",
					"w(T.inv(b)) - φ(T.inv(b)) = φ(T.inv(b)) * (w(T.inv(b)) * -(w(b) - φ(b)))",
					ByArith(
						T,
						members,
						values,
						Scaled(d.TermAs[A]("φ(T.inv(b))"), products[0]),
						Scaled(d.TermAs[A]("w(T.inv(b))"), products[1])))
				inM := d.Have(
					"which lies in the ideal of non-units",
					"φ(T.inv(b)) * (w(T.inv(b)) * -(w(b) - φ(b))) ∈ «m»",
					By(
						unitB,
						inverseO,
						commO,
						ideal,
						ring_ideal.IdealNeg.At(ringOfO, nonunits, d.TermAs[A]("w(b) - φ(b)")),
						ring_ideal.IdealMul.At(
							ringOfO, nonunits, d.TermAs[A]("w(T.inv(b))"), d.TermAs[A]("-(w(b) - φ(b))")),
						ring_ideal.IdealMul.At(
							ringOfO,
							nonunits,
							d.TermAs[A]("φ(T.inv(b))"),
							d.TermAs[A]("w(T.inv(b)) * -(w(b) - φ(b))"))))
				d.Show(
					"the inverse of b lies in the adjoined field and in B, and w sends it into O",
					By(inG, inB, inverseO, difference, inM))
			}))
		yIn := a.Have(
			"so Y, X[θ] with b inverted, lies there",
			"Y ⊆ {x:A | x ∈ field_adjoin(T, «fracX», {θ}) ∧ x ∈ B ∧ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»}",
			By(
				fieldOnL,
				facts[6],
				agreeL,
				polynomialsIn,
				adjoinedIn,
				facts[5],
				inverseIn,
				ring_away.RingAwayLeast.At(fieldL, adjoinedRing, agree, bElem)))
		fractionsY := a.Have(
			"the fractions of Y are a subfield of T inside the adjoined field",
			"subfield(T, «fracY») ∧ «fracY» ⊆ field_adjoin(T, «fracX», {θ}) ∧ Y ⊆ «fracY»",
			Derive(func(d *Argument) {
				inL := d.Have(
					"the fractions of Y are the subfield of Λ that Y generates",
					"subfield(restrict_field(T, Λ), «fracY») ∧ "+
						"Y ⊆ «fracY» ∧ "+
						"«fracY» = field_adjoin(restrict_field(T, Λ), Y, ∅)",
					By(
						fieldOnL,
						facts[6],
						away[1],
						subring_localization.SubringLocalizationAtZero.At(fieldL, Y),
						integral_element.SubringFractionField.At(fieldL, Y)))
				adjoinedInL := d.Have(
					"the adjoined field is a subfield of Λ holding Y",
					"subfield(restrict_field(T, Λ), field_adjoin(T, «fracX», {θ})) ∧ Y ⊆ field_adjoin(T, «fracX», {θ})",
					Derive(func(e *Argument) {
						inside := e.Have(
							"Y lies in the adjoined field",
							"Y ⊆ field_adjoin(T, «fracX», {θ})",
							BySets(yIn))
						e.Show(
							"a subfield of T inside Λ is a subfield of Λ",
							By(adjoinedField, inside, field.SubfieldRestrict.At(site, Λ, G)))
					}))
				d.Show(
					"which lies in any subfield of Λ holding Y, and is a subfield of T",
					By(
						fieldOnL,
						fieldΛ,
						inL,
						adjoinedInL,
						set_order.EmptySubset.At(G),
						field.SubfieldTrans.At(site, Λ, fracY),
						algebraic_element.AdjoinLeast.At(fieldL, Y, d.TermAs[Set[A]]("∅"), G)))
			}))
		restricted := a.Have(
			"w restricts to a homomorphism of the fractions of Y",
			"ring_homomorphism(restrict_ring(field_ring(T), «fracY»), field_ring(T), w)",
			Derive(func(d *Argument) {
				subringY := d.Have(
					"the fractions of Y are a subring of the adjoined field",
					"subring(restrict_ring(field_ring(T), field_adjoin(T, «fracX», {θ})), «fracY»)",
					Derive(func(e *Argument) {
						laws := e.Simplified(
							GroupPremises(fractionsY, field.SubfieldSubring.Read(T).At(fracY)),
							Fwd(comm_ring.SubringDef))
						e.Show(
							"the subring laws do not see where the ring is restricted",
							Simp(Fwd(comm_ring.SubringDef)),
							BySets(fractionsY, laws))
					}))
				d.Show(
					"a homomorphism restricts to a subring",
					By(
						module_record.RestrictRingTwice.At(
							ringT,
							G,
							fracY),
						extension[0],
						subringY,
						ring_homomorphism.RingHomRestrictSource.At(
							d.TermAs[RingOps[A]]("restrict_ring(field_ring(T), field_adjoin(T, «fracX», {θ}))"),
							ringT,
							w,
							fracY)))
			}))
		agreeOnX := a.Have(
			"w agrees with y on X, inside the fractions of X",
			"∀x:A. x ∈ X ⇒ w(x) = y(x)",
			Derive(func(d *Argument) {
				x := d.FixAs[A]("x")
				inX := d.Assume()
				inFrac := d.Have(
					"x lies among the fractions of X",
					"x ∈ «fracX»",
					BySets(inX, frac))
				d.Show(
					"where w extends y",
					By(inFrac, extension[1].At(x)))
			}))
		landsY := a.Have(
			"w lands Y in O, agreeing with φ modulo the non-units",
			"∀x:A. x ∈ Y ⇒ w(x) ∈ O ∧ w(x) - φ(x) ∈ «m»",
			BySets(yIn))
		a.Take(w)
		a.Show(
			"w extends y and lands Y in O agreeing with φ modulo the non-units",
			By(restricted, agreeOnX, landsY))
	}),
})}

// StandardEtaleTowerValuationLift — a tower B of standard étale extensions of
// a Dedekind chart S inside a subfield Λ of an algebraically closed field T
// lifts into a valuation ring O of T at a point N of B with the constants as
// residues: when S lies in O and its members that are non-units of O are
// those of N, an embedding of the fractions of B in T that fixes S carries B
// into O, and the members of B it sends to non-units are those of N. By
// induction along the tower, each step extending the embedding by a root of
// the transported minimal polynomial near the residue of the adjoined root.
var StandardEtaleTowerValuationLift = standardEtaleTowerValuationLiftThm{family.Add(registry.ProofEntry{
	Name: "StandardEtaleTowerValuationLift",
	Key:  "prop_9af5b47fdb43344b",
	Build: family.Theorem(Statement{
		Binders: "∀T:field_on(A). ∀Λ k S B N O:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(T)",
			"subfield(T, Λ)",
			"subfield(T, k)",
			"k ⊆ S",
			"dedekind_chart(restrict_field(T, Λ), k, S)",
			"standard_etale_tower(restrict_field(T, Λ), S, B)",
			"rational_ideal(field_ring(restrict_field(T, Λ)), k, B, N)",
			"subring(field_ring(T), O)",
			"∀x:A. x ∈ T.carrier ∧ x ≠ T.zero ⇒ x ∈ O ∨ T.inv(x) ∈ O",
			"S ⊆ O",
			"∀x:A. x ∈ S ⇒ (ring_unit(restrict_ring(field_ring(T), O), x) ⇔ x ∉ N)",
		},
		Conclusion: "∃y:(A → A). " +
			"    ring_homomorphism(restrict_ring(field_ring(T), «fracB»), field_ring(T), y) ∧ " +
			"    (∀x:A. x ∈ S ⇒ y(x) = x) ∧ " +
			"    (∀x:A. x ∈ B ⇒ y(x) ∈ O ∧ (ring_unit(restrict_ring(field_ring(T), O), y(x)) ⇔ x ∉ N))",
		Abbrev: Abbrev{
			// The fractions of B inside Λ.
			{Name: "fracB", Text: "subring_localization(field_ring(restrict_field(T, Λ)), B, {T.zero})"},
			// The non-units of O.
			{Name: "m", Text: "{a:A | a ∈ O ∧ ¬ring_unit(restrict_ring(field_ring(T), O), a)}"},
			// X lifts along φ: an embedding of its fractions fixing S lands X in O, agreeing with φ
			// modulo the non-units.
			{Name: "lifted", Text: "λφ:(A → A). λX:set(A). ∃y:(A → A). " +
				"    ring_homomorphism(restrict_ring(field_ring(T), " +
				"            subring_localization(field_ring(restrict_field(T, Λ)), X, {T.zero})), " +
				"        field_ring(T), " +
				"        y) ∧ " +
				"    (∀x:A. x ∈ S ⇒ y(x) = x) ∧ " +
				"    (∀x:A. x ∈ X ⇒ y(x) ∈ O ∧ y(x) - φ(x) ∈ «m»)"},
		},
	}, func(
		a *Argument,
		T field.FieldFact[on.T],
		Λ, k, S, B, N, O *Expr[Set[A]],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"T is algebraically closed",
			"Λ is a subfield of T",
			"the constants are a subfield of T",
			"S holds the constants",
			"S is a Dedekind chart over them",
			"B is a tower of standard étale extensions of S",
			"N is a rational ideal of B",
			"O is a subring",
			"O is a valuation ring of T",
			"S lies in O",
			"the members of S that are units of O are those off N")
		closed, fieldΛ, fieldK, kInS, dedekind, tower, rational :=
			parts[0],
			parts[1],
			parts[2],
			parts[3],
			parts[4],
			parts[5],
			parts[6]
		ringO, valuation, sInO, units := parts[7], parts[8], parts[9], parts[10]
		site := a.TermAs[FieldOps[A]]("T")
		ringT := a.TermAs[RingOps[A]]("field_ring(T)")
		ringOfO := a.TermAs[RingOps[A]]("restrict_ring(field_ring(T), O)")
		fieldL := a.TermAs[FieldOps[A]]("restrict_field(T, Λ)")
		ringL := a.TermAs[RingOps[A]]("field_ring(restrict_field(T, Λ))")
		nonunits := a.TermAs[Set[A]]("«m»")
		inner := a.Have(
			"Λ is a field, inside T",
			"field_on(restrict_field(T, Λ)) ∧ Λ ⊆ T.carrier",
			By(fieldΛ, field.SubfieldFieldOn.Read(T).At(Λ)))
		fieldOnL := a.Have(
			"Λ is a field",
			"field_on(restrict_field(T, Λ))",
			By(inner))
		baseRing := a.Conjuncts(
			a.Unfolded(tower, StandardEtaleTowerDef),
			"S is a subring of Λ",
			"a chain of standard étale extensions joins S to B")
		topRing := a.Conjuncts(
			GroupPremises(fieldOnL, tower, StandardEtaleTowerSubring.At(fieldL, S, B)),
			"B is a subring of Λ",
			"it holds S")
		inT := a.Have(
			"S and B are subrings of T inside Λ, and the constants lie in Λ and in B",
			"subring(field_ring(T), S) ∧ subring(field_ring(T), B) ∧ S ⊆ Λ ∧ B ⊆ Λ ∧ k ⊆ Λ ∧ k ⊆ B",
			Derive(func(d *Argument) {
				lawsS := d.Simplified(baseRing[0], Fwd(comm_ring.SubringDef))
				lawsB := d.Simplified(topRing[0], Fwd(comm_ring.SubringDef))
				d.Show(
					"the subring laws do not see where the ring is restricted",
					Simp(Fwd(comm_ring.SubringDef)),
					BySets(inner, lawsS, lawsB, kInS, topRing[1]))
			}))
		constants := a.Have(
			"the constants are a subfield of Λ, a field under its operations",
			"subfield(restrict_field(T, Λ), k) ∧ ring_subfield(field_ring(restrict_field(T, Λ)), T.inv, k)",
			By(
				Normalized,
				fieldK,
				inT,
				field.SubfieldRestrict.At(site, Λ, k),
				field.SubfieldRingSubfield.Read(T).At(k, Λ),
				field.RestrictFieldRing.At(site, Λ)))
		φ, residue := a.ObtainAs[Fun[A, A]](
			"B has a residue map φ modulo N onto the constants, fixing them",
			"∃φ:(A → A). "+
				"    ring_homomorphism(restrict_ring(field_ring(T), B), restrict_ring(field_ring(T), k), φ) ∧ "+
				"    (∀c:A. c ∈ k ⇒ φ(c) = c) ∧ "+
				"    N = ring_kernel(T.zero, B, φ)",
			By(
				Read(field.RingOn, fieldOnL),
				constants,
				topRing[0],
				inT,
				rational,
				At(quotient_ring.FieldResiduesHomomorphism.Inst[A](), ringL, k, a.TermAs[Fun[A, A]]("T.inv"), B, N),
				field.RestrictFieldRecords.At(site, Λ, B),
				field.RestrictFieldRecords.At(site, Λ, k)),
			Named("φ"))
		residues := a.Conjuncts(
			residue,
			"φ is a homomorphism of B onto the constants",
			"it fixes them",
			"its kernel is N")
		φHom, φFixes, kernel := residues[0], residues[1], residues[2]
		kInO := a.Have(
			"the constants lie in O",
			"k ⊆ O",
			BySets(kInS, sInO))
		base := Derive(func(d *Argument) {
			itself := d.Have(
				"S is a tower over itself",
				"standard_etale_tower(restrict_field(T, Λ), S, S)",
				By(fieldOnL, baseRing[0], StandardEtaleTowerCompose.At(fieldL, S, S, S)))
			fractions := d.Have(
				"the fractions of S are a subfield of T",
				"subfield(T, subring_localization(field_ring(restrict_field(T, Λ)), S, {T.zero}))",
				Derive(func(e *Argument) {
					inL := e.Have(
						"they are a subfield of Λ",
						"subfield(restrict_field(T, Λ), "+
							"    subring_localization(field_ring(restrict_field(T, Λ)), S, {T.zero}))",
						By(
							fieldOnL,
							baseRing[0],
							subring_localization.SubringLocalizationAtZero.At(fieldL, S),
							integral_element.SubringFractionField.At(fieldL, S)))
					e.Show(
						"so of T",
						By(
							fieldΛ,
							inL,
							field.SubfieldTrans.At(
								site,
								Λ,
								e.TermAs[Set[A]]("subring_localization(field_ring(restrict_field(T, Λ)), S, {T.zero})"))))
				}))
			agreeing := d.Have(
				"each member of S lies in O and agrees with its residue modulo the non-units",
				"∀x:A. x ∈ S ⇒ x ∈ O ∧ x - φ(x) ∈ «m»",
				Derive(func(e *Argument) {
					x := e.FixAs[A]("x")
					inS := e.Assume()
					members := e.Have(
						"x lies in B and in T, and its residue is a constant, in S and in T",
						"x ∈ B ∧ x ∈ T.carrier ∧ φ(x) ∈ k ∧ φ(x) ∈ S ∧ φ(x) ∈ T.carrier",
						Derive(func(f *Argument) {
							inB := f.Have(
								"x lies in B",
								"x ∈ B",
								BySets(inS, topRing[1]))
							constant := f.Have(
								"its residue is a constant",
								"φ(x) ∈ k",
								By(inB, ring_homomorphism.MapIn.Read(φHom).AsFact().At(x)))
							f.Show(
								"a constant lies in S, inside Λ and T",
								BySets(inB, constant, kInS, inT, inner))
						}))
					difference := e.Have(
						"x − φ(x) lies in S and in B, and φ sends it to zero",
						"x + -φ(x) ∈ S ∧ x + -φ(x) ∈ B ∧ φ(x + -φ(x)) = T.zero",
						Derive(func(f *Argument) {
							inSB := f.Have(
								"S is a subring, inside B",
								"x + -φ(x) ∈ S ∧ x + -φ(x) ∈ B",
								Derive(func(g *Argument) {
									inS2 := g.Have(
										"x + −φ(x) lies in S",
										"x + -φ(x) ∈ S",
										By(
											inS,
											members,
											inT,
											comm_ring.SubringNeg.At(ringT, S, g.TermAs[A]("φ(x)")),
											comm_ring.SubringAdd.At(ringT, S, x, g.TermAs[A]("-φ(x)"))))
									g.Show(
										"so in B",
										BySets(inS2, topRing[1]))
								}))
							residueIn := f.Have(
								"φ(x) and its negative lie in B",
								"φ(x) ∈ B ∧ -φ(x) ∈ B",
								Derive(func(g *Argument) {
									inB := g.Have(
										"φ(x), a constant, lies in B",
										"φ(x) ∈ B",
										BySets(members, inT))
									g.Show(
										"and so does its negative",
										By(inB, inT, comm_ring.SubringNeg.At(ringT, B, g.TermAs[A]("φ(x)"))))
								}))
							values := f.Have(
								"φ keeps the difference, and fixes the constant φ(x)",
								"φ(x + -φ(x)) = φ(x) + -φ(φ(x)) ∧ φ(φ(x)) = φ(x) ∧ φ(x + -φ(x)) ∈ k",
								By(
									members,
									residueIn,
									inSB,
									ring_homomorphism.MapAdd.Read(φHom).AsFact().At(x, f.TermAs[A]("-φ(x)")),
									ring_homomorphism.MapNeg.Read(φHom).AsFact().At(f.TermAs[A]("φ(x)")),
									φFixes.At(f.TermAs[A]("φ(x)")),
									ring_homomorphism.MapIn.Read(φHom).AsFact().At(f.TermAs[A]("x + -φ(x)"))))
							image := f.Have(
								"φ(x − φ(x)) lies in T",
								"φ(x + -φ(x)) ∈ T.carrier",
								BySets(values, inT, inner))
							zero := f.Have(
								"so φ sends it to zero",
								"φ(x + -φ(x)) = T.zero",
								ByArith(T, values, members, image))
							f.Show(
								"x − φ(x) lies in S and in B, and φ kills it",
								By(inSB, zero))
						}))
					inN := e.Have(
						"so x − φ(x) lies in N, the kernel of φ",
						"x + -φ(x) ∈ N",
						BySets(difference, kernel, ring_homomorphism.RingKernelDef))
					same := e.Have(
						"x − φ(x) is x plus the negative of φ(x)",
						"x - φ(x) = x + -φ(x)",
						ByArith(T, members))
					inO := e.Have(
						"x and x − φ(x) lie in S, inside O",
						"x ∈ O ∧ x + -φ(x) ∈ O ∧ x + -φ(x) ∈ S",
						BySets(inS, difference, sInO))
					e.Show(
						"and x − φ(x) is a non-unit, lying in N",
						By(inO, inN, units.At(e.TermAs[A]("x + -φ(x)")), same))
				}))
			d.Show(
				"S is a tower over itself, and the inclusion of its fractions lifts it",
				SplitConjAll(
					Case(
						"S is a tower over itself",
						By(itself)),
					Case(
						"the inclusion is a homomorphism of the fractions of S, fixing S",
						Derive(func(e *Argument) {
							e.Do(StripImp())
							e.Take(e.TermAs[Fun[A, A]]("λa:A. a"))
							e.Show(
								"the inclusion of a subfield is a homomorphism",
								By(
									fractions,
									agreeing,
									ring_homomorphism.SubfieldInclusionHom.Read(T).At(
										e.TermAs[Set[A]]("subring_localization(field_ring(restrict_field(T, Λ)), S, {T.zero})"))))
						}))))
		})
		step := Derive(func(d *Argument) {
			X := d.FixAs[Set[A]]("X")
			Y := d.FixAs[Set[A]]("Y")
			hyps := d.Conjuncts(
				d.Assume(),
				"Y is a standard étale extension of X",
				"X is a tower over S",
				"X lifts when it lies in B")
			extension, towerX, liftX := hyps[0], hyps[1], hyps[2]
			towerY := d.Have(
				"Y is a tower over S",
				"standard_etale_tower(restrict_field(T, Λ), S, Y)",
				By(
					fieldOnL,
					extension,
					towerX,
					StandardEtaleTowerCompose.At(fieldL, X, Y, Y),
					StandardEtaleTowerCompose.At(fieldL, S, X, Y)))
			lifts := d.Have(
				"Y lifts when it lies in B: extend the lift of X by a root",
				"Y ⊆ B ⇒ «lifted»(φ, Y)",
				Derive(func(e *Argument) {
					yInB := e.Assume()
					below := e.Have(
						"X lies in Y, so in B, and holds S and the constants",
						"X ⊆ Y ∧ X ⊆ B ∧ S ⊆ X ∧ k ⊆ X",
						Derive(func(f *Argument) {
							xInY := f.Conjuncts(
								GroupPremises(fieldOnL, extension, StandardEtaleExtensionSubring.At(fieldL, X, Y)),
								"Y is a subring of Λ",
								"it holds X")
							sInX := f.Conjuncts(
								GroupPremises(fieldOnL, towerX, StandardEtaleTowerSubring.At(fieldL, S, X)),
								"X is a subring of Λ",
								"it holds S")
							f.Show(
								"inclusions compose",
								BySets(xInY[1], yInB, sInX[1], kInS))
						}))
					liftedX := e.Have(
						"X, lying in B, lifts along φ",
						"«lifted»(φ, X)",
						By(below, liftX))
					y, lifted := e.UnpackAs[Fun[A, A]](liftedX, "y")
					lift := e.Conjuncts(
						lifted,
						"y is a homomorphism of the fractions of X into T",
						"it fixes S",
						"it lands X in O, agreeing with φ modulo the non-units")
					regular := e.Conjuncts(
						GroupPremises(
							fieldOnL,
							constants,
							kInS,
							towerX,
							dedekind,
							StandardEtaleChartRegular.At(fieldL, k, S, X)),
						"X is a Dedekind chart",
						"X is integrally closed in its fractions",
						"X is unramified over S at its nonzero maximal ideals")
					closedX := e.Have(
						"read in T, X is integrally closed in its fractions",
						"integrally_closed_in(restrict_ring(field_ring(T), X), "+
							"    subring_localization(field_ring(restrict_field(T, Λ)), X, {T.zero}))",
						By(regular[1], field.RestrictFieldRecords.At(site, Λ, X)))
					fixesK := e.Have(
						"y fixes the constants, members of S",
						"∀c:A. c ∈ k ⇒ y(c) = c",
						BySets(kInS, lift[1]))
					z, next := e.UnpackAs[Fun[A, A]](
						GroupPremises(
							T,
							closed,
							fieldΛ,
							fieldK,
							below,
							extension,
							closedX,
							yInB,
							inT,
							φHom,
							φFixes,
							ringO,
							valuation,
							lift[0],
							fixesK,
							lift[2],
							At(standardEtaleStepValuationLift, site, Λ, k, X, Y, B, O, φ, y)),
						"z")
					extended := e.Conjuncts(
						next,
						"z is a homomorphism of the fractions of Y into T",
						"it extends y",
						"it lands Y in O, agreeing with φ modulo the non-units")
					fixesS := e.Have(
						"z fixes S, where it is y",
						"∀x:A. x ∈ S ⇒ z(x) = x",
						BySets(below, extended[1], lift[1]))
					e.Take(z)
					e.Show(
						"z lifts Y",
						By(extended[0], fixesS, extended[2]))
				}))
			d.Show(
				"so Y satisfies the invariant",
				By(towerY, lifts))
		})
		induction := a.Have(
			"by induction along towers over S, a tower over S that lies in B lifts along φ",
			Statement{
				Binders: "∀X:set(A).",
				Hypotheses: []string{
					"standard_etale_tower(restrict_field(T, Λ), S, X)",
				},
				Conclusion: "standard_etale_tower(restrict_field(T, Λ), S, X) ∧ (X ⊆ B ⇒ «lifted»(φ, X))",
			},
			ByInduction(
				StandardEtaleTowerInduction,
				Case(
					"S lifts along φ: the inclusion of its fractions lands it in "+
						"O, each member agreeing with its residue modulo the non-units",
					base),
				Case(
					"the invariant passes from a ring to each standard étale extension of it",
					step)))
		top := a.Have(
			"so B, the top of the tower, lifts along φ",
			"«lifted»(φ, B)",
			By(tower, induction.At(B), set_order.SubsetRefl.At(B)))
		y, lifted := a.UnpackAs[Fun[A, A]](top, "y")
		lift := a.Conjuncts(
			lifted,
			"y is a homomorphism of the fractions of B into T",
			"it fixes S",
			"it lands B in O, agreeing with φ modulo the non-units")
		ideal := a.Have(
			"the non-units of O are an ideal of it",
			"ring_ideal(restrict_ring(field_ring(T), O), «m»)",
			By(T, ringO, valuation, At(valuation_ring.ValuationNonunitsIdeal, site, O)))
		commO := a.Have(
			"O is a commutative ring",
			"comm_ring_on(restrict_ring(field_ring(T), O))",
			By(ringO, comm_ring.SubringRingOn.Read(field.RingOn.Read(T)).At(O)))
		a.Take(y)
		a.Show(
			"y fixes S and sends to non-units exactly the members of B in N, the kernel of φ",
			SplitConjAll(
				Case(
					"y is a homomorphism of the fractions of B",
					By(lift[0])),
				Case(
					"y fixes S",
					By(lift[1])),
				Case(
					"a member of B goes into O, to a unit exactly when its residue is not zero",
					Derive(func(d *Argument) {
						x := d.FixAs[A]("x")
						inB := d.Assume()
						there := d.Conjuncts(
							GroupPremises(inB, lift[2].At(x)),
							"y(x) lies in O",
							"y(x) − φ(x) is a non-unit")
						members := d.Have(
							"y(x) and the constant φ(x) lie in T, and φ(x) in O",
							"y(x) ∈ T.carrier ∧ φ(x) ∈ k ∧ φ(x) ∈ T.carrier ∧ φ(x) ∈ O",
							Derive(func(e *Argument) {
								constant := e.Have(
									"φ(x) is a constant",
									"φ(x) ∈ k",
									By(inB, ring_homomorphism.MapIn.Read(φHom).AsFact().At(x)))
								e.Show(
									"inside T and O",
									BySets(there[0], constant, ringO, inT, inner, kInO, comm_ring.SubringDef))
							}))
						d.Cases(d.TermAs[Bool]("φ(x) = T.zero"))
						d.When(
							"x lies in N: y(x) agrees with zero modulo the non-units",
							func(e *Argument, killed Fact) {
								same := e.Have(
									"y(x) is its difference with its residue",
									"y(x) - φ(x) = y(x)",
									ByArith(T, killed, members))
								nonunit := e.Have(
									"so y(x) is a non-unit",
									"¬ring_unit(restrict_ring(field_ring(T), O), y(x))",
									By(Normalized, there[1], same))
								inN := e.Have(
									"and x, killed by φ, lies in N",
									"x ∈ N",
									BySets(inB, killed, kernel, ring_homomorphism.RingKernelDef))
								e.Show(
									"so y(x), in O, is a non-unit and x lies in N",
									By(there[0], nonunit, inN))
							})
						d.Otherwise(
							"x is off N: y(x) agrees with the nonzero constant φ(x), a unit",
							func(e *Argument, alive Fact) {
								inverse := e.Have(
									"φ(x) has its inverse among the constants, so in O",
									"T.inv(φ(x)) ∈ O ∧ φ(x) * T.inv(φ(x)) = T.one",
									Derive(func(f *Argument) {
										constantInverse := f.Have(
											"the inverse of φ(x) is a constant",
											"T.inv(φ(x)) ∈ k ∧ φ(x) * T.inv(φ(x)) = T.one",
											By(
												members,
												alive,
												fieldK,
												field.SubfieldInv.At(site, k, f.TermAs[A]("φ(x)")),
												field.MulRightInverseOn.Read(T).AsFact().At(f.TermAs[A]("φ(x)"))))
										f.Show(
											"so it lies in O",
											BySets(constantInverse, kInO))
									}))
								unit := e.Have(
									"y(x) is a unit of O, or φ(x) = y(x) − (y(x) − φ(x)) would be a non-unit",
									"ring_unit(restrict_ring(field_ring(T), O), y(x))",
									Derive(func(f *Argument) {
										not := f.SupposeNot()
										inM := f.Have(
											"y(x) would be a non-unit",
											"y(x) ∈ «m»",
											By(there[0], not))
										difference := f.Have(
											"φ(x) is y(x) less y(x) − φ(x)",
											"φ(x) = y(x) + -(y(x) - φ(x))",
											ByArith(T, members))
										φInM := f.Have(
											"then φ(x) = y(x) − (y(x) − φ(x)) would be a non-unit",
											"φ(x) ∈ «m»",
											By(
												inM,
												there[1],
												members,
												difference,
												commO,
												ideal,
												ring_ideal.IdealSub.At(
													ringOfO,
													nonunits,
													f.TermAs[A]("y(x)"),
													f.TermAs[A]("y(x) - φ(x)"))))
										φUnit := f.Have(
											"but φ(x) is a unit of O, its inverse a constant",
											"ring_unit(restrict_ring(field_ring(T), O), φ(x))",
											By(members, inverse, At(ring_ideal.RingUnitDef.Inst[A](), ringOfO, f.TermAs[A]("φ(x)"))))
										f.Show(
											"which no member of the ideal of non-units is",
											By(φInM, φUnit))
									}))
								offN := e.Have(
									"x, not killed by φ, is off N",
									"x ∉ N",
									BySets(alive, kernel, ring_homomorphism.RingKernelDef))
								e.Show(
									"so y(x), in O, is a unit and x is off N",
									By(there[0], unit, offN))
							})
					}))))
	}),
})}
