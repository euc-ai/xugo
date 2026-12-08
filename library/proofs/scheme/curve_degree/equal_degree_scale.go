package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// EqualDegreeScale — a nonzero scalar sending each chart of an invertible pair
// I into the corresponding chart of an invertible pair J of the same degree
// makes J that multiple of I: the quotient J · I⁻¹ has degree zero and the
// scalar as a section (H0MulInverse), so it is the scalar times the structure
// pair (DegreeZeroSectionTrivial), and multiplying back by I gives J
// (PrincipalPairMul).
var EqualDegreeScale = equalDegreeScaleThm{family.Add(registry.ProofEntry{
	Name: "EqualDegreeScale", Key: "prop_e5d44fbe909cbc9d",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k A₀ A₁ A₀₁:set(A). ∀t:A. ∀I J:prod(set(A), set(A)). ∀a:A.",
		Hypotheses: []string{
			"«wcDatum»",
			"«wdInvertible»(I)",
			"«wdInvertible»(J)",
			"«wdDegree»(I) = «wdDegree»(J)",
			"a ∈ L.carrier",
			"a ≠ L.zero",
			"∀x:A. x ∈ fst(I) ⇒ a * x ∈ fst(J)",
			"∀x:A. x ∈ snd(I) ⇒ a * x ∈ snd(J)",
		},
		Conclusion: "J = lattice_pair_scale(a, I)",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "«wdMul»(J, «wdInverse»(I))"},
			{Name: "pairGroup", Text: "mk_group(«wdMul», " +
				"    (A₀, A₁), " +
				"    «wdInverse», " +
				"    {X:prod(set(A), set(A)) | «wdInvertible»(X)})"},
		},
	},
		func(
			arg *Argument,
			L field.FieldFact[on.L],
			k, A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			I, J *Expr[_LatticePair],
			a *Expr[A],
			h Fact,
		) {
			inverseI := arg.TermAs[_LatticePair]("«wdInverse»(I)")
			quotient := arg.TermAs[_LatticePair]("«quotient»")
			chartData := arg.Have(
				"the overlap, the charts and the charts of I lie in the field, and the charts are biaffine",
				"A₀₁ ⊆ L.carrier ∧ "+
					"biaffine(«wcOverlap», A₀, A₁, t, L.inv(t)) ∧ "+
					"fst(I) ⊆ L.carrier ∧ "+
					"snd(I) ⊆ L.carrier ∧ "+
					"A₀ ⊆ L.carrier ∧ "+
					"A₁ ⊆ L.carrier",
				BySets(
					h,
					At(algebraic_curve.CurveLatticeData.Read(L), k, A0, A1, A01, t),
					At(invertible_lattice_pair.InvertibleChartsInField.Read(L), A0, A1, A01, I),
					At(algebraic_curve.CurveOverItsLine.Read(L), k, A0, A1, A01, t)))
			latticePairs := arg.Have(
				"both pairs are lattice pairs",
				"lattice_pair(«wcOverlap», A₀, A₁, «wcField», I) ∧ lattice_pair(«wcOverlap», A₀, A₁, «wcField», J)",
				By(
					h,
					At(
						invertible_lattice_pair.InvertibleLatticePairDef.Inst[A](),
						arg.TermAs[module_record.RingOps[A]]("field_ring(L)"),
						A0,
						A1,
						A01,
						I),
					At(
						invertible_lattice_pair.InvertibleLatticePairDef.Inst[A](),
						arg.TermAs[module_record.RingOps[A]]("field_ring(L)"),
						A0,
						A1,
						A01,
						J)))
			invertibleQuotient := arg.Have(
				"the inverse of I and the quotient J · I⁻¹ are invertible",
				"«wdInvertible»(«wdInverse»(I)) ∧ «wdInvertible»(«quotient»)",
				By(
					chartData,
					h,
					At(invertible_lattice_pair.InvertibleLatticeInverse.Read(L), A0, A1, A01, t, I),
					At(invertible_lattice_pair.InvertibleLatticeProduct.Read(L), A0, A1, A01, t, J, inverseI)))
			degreeDifference := arg.Have(
				"the degree of the quotient is the degree of J minus that of I",
				"«wdDegree»(«quotient») = «wdDegree»(J) + «wdDegree»(«wdInverse»(I)) ∧ "+
					"«wdDegree»(«wdInverse»(I)) = -«wdDegree»(I)",
				By(
					h,
					invertibleQuotient,
					At(DegreeAdditive.Read(L), k, A0, A1, A01, t, J, inverseI),
					At(DegreeInverse.Read(L), k, A0, A1, A01, t, I)))
			degreeZero := arg.Have(
				"equal degrees give the quotient degree zero",
				"«wdDegree»(«quotient») = &0",
				ByArith(degreeDifference, h))
			section := arg.Have(
				"the scalar carrying I into J is a section of the quotient",
				"a ∈ lattice_pair_h0(«wcField», «quotient»).carrier",
				BySets(
					h,
					latticePairs,
					chartData,
					At(invertible_lattice_pair.H0MulInverse.Read(L), A0, A1, A01, t, I, J)))
			trivialQuotient := arg.Have(
				"a nonzero section of a pair of degree zero makes it that multiple of the structure pair",
				"«quotient» = lattice_pair_scale(a, (A₀, A₁))",
				By(
					degreeZero,
					section,
					h,
					invertibleQuotient,
					At(DegreeZeroSectionTrivial.Read(L), k, A0, A1, A01, t, a, quotient)))
			pairGroup := arg.Have(
				"the invertible pairs form an abelian group, which holds I and J",
				"abelian_group_on(«pairGroup») ∧ I ∈ «pairGroup».carrier ∧ J ∈ «pairGroup».carrier",
				BySets(
					h,
					chartData,
					At(invertible_lattice_pair.InvertiblePairsGroup.Read(L), A0, A1, A01, t),
					invertible_lattice_pair.InvertiblePairGroupDef.At(
						arg.TermAs[RingOps[A]]("field_ring(L)"), A0, A1, A01)))
			groupLaws := arg.Have(
				"read its group operations",
				"group_on(«pairGroup»)",
				By(pairGroup, At(abelian_group.GroupOn.Inst[_LatticePair](), arg.Term("«pairGroup»"))))
			cancelInverse := arg.Have(
				"multiplying the quotient back by I gives J",
				"«wdMul»(«quotient», I) = J",
				By(pairGroup, At(group.InvMulCancelRightOn.Read(groupLaws), I, J)))
			arg.Show(
				"so J is the scalar times the structure pair times I, which is the scalar times I",
				By(
					trivialQuotient,
					cancelInverse,
					chartData,
					latticePairs,
					h,
					invertible_lattice_pair.PrincipalPairMul.Read(L).AsFact().At(A0, A1, A01, t, a, I)))
		}),
})}
