// trivial_class.go — the trivial classes of degree zero: a pair of degree
// zero has the class of the structure pair exactly when some nonzero function
// lies in both of its chart modules.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// TrivialClassIffSection — a pair of degree zero has the class of the
// structure pair exactly when it has a nonzero global section, a nonzero
// function in both of its chart modules. A nonzero multiple a · O of the
// structure pair holds a = a · 1 in both charts; conversely a nonzero section
// of a pair of degree zero makes the pair a · O (DegreeZeroSectionTrivial).
var TrivialClassIffSection = trivialClassIffSectionThm{family.Add(registry.ProofEntry{
	Name: "TrivialClassIffSection",
	Key:  "prop_421491bc42a75843",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdInvertible»(M)",
			"«wdDegree»(M) = &0",
		},
		Conclusion: "curve_pair_class(field_ring(L), M) = curve_pair_class(field_ring(L), (A₀, A₁)) ⇔ " +
			"(∃a:A. a ∈ fst(M) ∩ snd(M) ∧ a ≠ L.zero)",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		M *Expr[_LatticePair],
		curve, invertible, degreeZero Fact,
	) {
		structure := arg.TermAs[_LatticePair]("(A₀, A₁)")
		datum := arg.Have(
			"the structure pair is invertible and both charts hold the constants",
			"A₀₁ ⊆ L.carrier ∧ "+
				"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t)) ∧ "+
				"«wdInvertible»((A₀, A₁)) ∧ "+
				"subfield(L, k) ∧ "+
				"k ⊆ A₀ ∩ A₁",
			By(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		multiples := arg.Have(
			"M has the class of the structure pair exactly when it is a nonzero multiple of it",
			"curve_pair_class(field_ring(L), M) = curve_pair_class(field_ring(L), (A₀, A₁)) ⇔ "+
				"(∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ M = lattice_pair_scale(a, (A₀, A₁)))",
			By(datum, invertible, PairClassEqIff.Read(L).At(A0, A1, A01, t, structure, M)))
		arg.Iff()
		arg.Forward(
			"a nonzero multiple a · O holds a = a · 1 in both charts",
			func(b *Argument, trivial Fact) {
				a, multiple := b.ObtainAs[A](
					"M is a nonzero multiple of the structure pair",
					"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ M = lattice_pair_scale(a, (A₀, A₁))",
					By(trivial, multiples))
				one := b.Have(
					"both charts hold 1",
					"L.one ∈ A₀ ∧ L.one ∈ A₁",
					BySets(datum, field.SubfieldOne.At(b.TermAs[FieldOps[A]]("L"), k)))
				unit := b.Have(
					"a is a times 1",
					"a * L.one = a",
					ByArith(L, multiple))
				scaled0, scaled1 := b.TermAs[Set[A]]("image(L.mul(a), A₀)"), b.TermAs[Set[A]]("image(L.mul(a), A₁)")
				charts := b.Have(
					"the chart modules of M are a · A₀ and a · A₁",
					"fst(M) = image(L.mul(a), A₀) ∧ snd(M) = image(L.mul(a), A₁)",
					By(
						multiple,
						invertible_lattice_pair.LatticePairScaleDef.At(b.TermAs[Op[A]]("L.mul"), a, structure),
						pairs.Fst.At(A0, A1),
						pairs.Snd.At(A0, A1),
						pairs.Fst.At(scaled0, scaled1),
						pairs.Snd.At(scaled0, scaled1)))
				b.Take(a)
				b.Show(
					"so a lies in both chart modules",
					BySets(multiple, one, unit, charts))
			})
		arg.Backward(
			"a nonzero section of a pair of degree zero makes "+
				"the pair a nonzero multiple of the structure pair",
			func(b *Argument, section Fact) {
				a, sectionA := b.UnpackAs[A](section, "a")
				global := b.Have(
					"it is a nonzero global section of M in L",
					"a ∈ L.carrier ∧ a ∈ lattice_pair_h0(«wcField», M).carrier ∧ a ≠ L.zero",
					BySets(
						sectionA,
						invertible,
						invertible_lattice_pair.InvertibleChartsInField.Read(L).At(A0, A1, A01, M)))
				b.Show(
					"so M is a · O",
					By(
						curve,
						invertible,
						degreeZero,
						global,
						multiples,
						DegreeZeroSectionTrivial.Read(L).At(k, A0, A1, A01, t, a, M)))
			})
	}),
})}
