// pair_class_inclusion.go — the class of an invertible pair read through an
// inclusion: two invertible pairs of equal degree lie in one class exactly when
// a nonzero scalar carries each chart of the first into the second, equal
// degree making the inclusion an equality (EqualDegreeScale, PairClassEqIff).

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

// PairClassEqByInclusion — two invertible pairs of one degree have one class
// exactly when a nonzero scalar carries each chart of the first into the
// second: a scaling is such an inclusion, and an inclusion between invertible
// pairs of equal degree is a scaling (EqualDegreeScale).
var PairClassEqByInclusion = pairClassEqByInclusionThm{family.Add(registry.ProofEntry{
	Name: "PairClassEqByInclusion",
	Key:  "prop_8c6b22b51c9b5a6f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀I J:prod(set(A), set(A)).",
		Hypotheses: []string{
			"curve_over_line(L, k, t, A₀, A₁, A₀₁)",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, I)",
			"invertible_lattice_pair(field_ring(L), A₀, A₁, A₀₁, J)",
			"curve_degree(field_ring(L), k, A₀, A₁, A₀₁, I) = curve_degree(field_ring(L), k, A₀, A₁, A₀₁, J)",
		},
		Conclusion: "curve_pair_class(field_ring(L), I) = curve_pair_class(field_ring(L), J) ⇔ " +
			"∃a:A. " +
			"    a ∈ L.carrier ∧ " +
			"    a ≠ L.zero ∧ " +
			"    (∀x:A. x ∈ fst(I) ⇒ a * x ∈ fst(J)) ∧ " +
			"    (∀x:A. x ∈ snd(I) ⇒ a * x ∈ snd(J))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			I, J *Expr[_LatticePair],
			h Fact,
		) {
			chartData := a.Have(
				"the chart rings form a biaffine presentation",
				"A₀₁ ⊆ L.carrier ∧ biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
				By(h, At(algebraic_curve.CurveLatticeData.Read(L), k, A0, A1, A01, t)),
			)
			classMultiples := a.Have(
				"equality of classes is equality up to a nonzero scalar",
				"curve_pair_class(field_ring(L), I) = curve_pair_class(field_ring(L), J) ⇔ "+
					"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ J = lattice_pair_scale(L.mul, a, I)",
				By(chartData, h, At(PairClassEqIff.Read(L), A0, A1, A01, t, I, J)),
			)
			forward := a.Have(
				"a scalar equality gives both inclusions",
				Statement{
					Hypotheses: []string{
						"∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ J = lattice_pair_scale(L.mul, a, I)",
					},
					Conclusion: "∃a:A. " +
						"    a ∈ L.carrier ∧ " +
						"    a ≠ L.zero ∧ " +
						"    (∀x:A. x ∈ fst(I) ⇒ a * x ∈ fst(J)) ∧ " +
						"    (∀x:A. x ∈ snd(I) ⇒ a * x ∈ snd(J))",
				},
				Derive(func(c *Argument) {
					scalar, scaling := c.UnpackAs[A](c.Assume(), "a")
					c.Take(scalar)
					fstImage := c.TermAs[Set[A]]("image(L.mul(a), fst(I))")
					sndImage := c.TermAs[Set[A]]("image(L.mul(a), snd(I))")
					components := c.Have(
						"the scaled pair has the two scalar images as its components",
						"fst(J) = image(L.mul(a), fst(I)) ∧ snd(J) = image(L.mul(a), snd(I))",
						By(
							scaling,
							At(invertible_lattice_pair.LatticePairScaleDef.Inst[A](), c.TermAs[Op[A]]("L.mul"), scalar, I),
							At(pairs.Fst.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]()), fstImage, sndImage),
							At(pairs.Snd.Inst(TypeBinder.BindA[Set[A]](), TypeBinder.BindB[Set[A]]()), fstImage, sndImage)),
					)
					c.Show(
						"apply the chart calculation",
						BySets(scaling, components),
					)
				}),
			)
			backward := a.Have(
				"an inclusion of equal-degree invertible pairs gives a scalar equality",
				Statement{
					Hypotheses: []string{
						"∃a:A. " +
							"    a ∈ L.carrier ∧ " +
							"    a ≠ L.zero ∧ " +
							"    (∀x:A. x ∈ fst(I) ⇒ a * x ∈ fst(J)) ∧ " +
							"    (∀x:A. x ∈ snd(I) ⇒ a * x ∈ snd(J))",
					},
					Conclusion: "∃a:A. a ∈ L.carrier ∧ a ≠ L.zero ∧ J = lattice_pair_scale(L.mul, a, I)",
				},
				Derive(func(c *Argument) {
					scalar, inclusions := c.UnpackAs[A](c.Assume(), "a")
					c.Take(scalar)
					c.Show(
						"equal degree makes the inclusion an equality",
						By(
							L,
							h,
							inclusions,
							At(
								EqualDegreeScale,
								a.TermAs[FieldOps[A]]("L"),
								k,
								A0,
								A1,
								A01,
								t,
								I,
								J,
								scalar)),
					)
				}),
			)
			a.Show(
				"the scalar inclusions characterize class equality",
				By(classMultiples, forward, backward),
			)
		}),
})}
