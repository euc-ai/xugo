// scale_stabilizer.go — a scalar of the field that fixes an invertible pair
// lies in both charts.

package invertible_lattice_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaleFixedInCharts — a member a of L with a · M = M for an invertible pair M
// lies in both charts. Scaling commutes with the product, so a fixes
// M · M⁻¹ = (A₀, A₁); then a = a · 1 lies in a · A₀ = A₀ and in a · A₁ = A₁.
var ScaleFixedInCharts = scaleFixedInChartsThm{family.Add(registry.ProofEntry{
	Name: "ScaleFixedInCharts",
	Key:  "prop_2ec8aca03e48ecb4",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀A₀ A₁ A₀₁:set(A). ∀t a:A. ∀M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(restrict_ring(field_ring(L), A₀₁), A₀, A₁, t, L.inv(t))",
			"«wbInvertible»(M)",
			"a ∈ L.carrier",
			"lattice_pair_scale(a, M) = M",
		},
		Conclusion: "a ∈ A₀ ∩ A₁",
	}, func(
		arg *Argument,
		L field.FieldFact[on.L],
		A0, A1, A01 *Expr[Set[A]],
		t, a *Expr[A],
		M *Expr[Prod[Set[A], Set[A]]],
		inL, datum, invertible, aInL, fixed Fact,
	) {
		am := arg.MemberOf[on.L](a, aInL)
		inverse := arg.TermAs[Prod[Set[A], Set[A]]]("«wbInverse»(M)")
		unit := arg.Have(
			"M times its inverse is the structure pair, both pairs inside L",
			"«wbMul»(M, «wbInverse»(M)) = (A₀, A₁) ∧ "+
				"fst(M) ⊆ L.carrier ∧ "+
				"snd(M) ⊆ L.carrier ∧ "+
				"fst(«wbInverse»(M)) ⊆ L.carrier ∧ "+
				"snd(«wbInverse»(M)) ⊆ L.carrier",
			By(
				inL,
				datum,
				invertible,
				InvertibleLatticeInverse.Read(L).At(A0, A1, A01, t, M),
				InvertibleChartsInField.Read(L).At(A0, A1, A01, M),
				InvertibleChartsInField.Read(L).At(A0, A1, A01, inverse)))
		scaledUnit := arg.Have(
			"so a fixes the structure pair: a · (M · M⁻¹) = (a · M) · M⁻¹",
			"lattice_pair_scale(a, (A₀, A₁)) = (A₀, A₁)",
			By(inL, datum, fixed, unit, ScaleMulAssoc.Read(L).At(A0, A1, A01, t, am, M, inverse)))
		scaledA0, scaledA1 :=
			arg.TermAs[Set[A]]("image(L.mul(a), A₀)"), arg.TermAs[Set[A]]("image(L.mul(a), A₁)")
		structure := arg.Have(
			"that is, a · A₀ = A₀ and a · A₁ = A₁",
			"image(L.mul(a), A₀) = A₀ ∧ image(L.mul(a), A₁) = A₁",
			By(
				Normalized,
				scaledUnit,
				LatticePairScaleDef.At(arg.TermAs[Op[A]]("L.mul"), a, arg.TermAs[Prod[Set[A], Set[A]]]("(A₀, A₁)")),
				pairs.Fst.At(A0, A1),
				pairs.Snd.At(A0, A1),
				pairs.PairEq.At(scaledA0, scaledA1, A0, A1)))
		charts := arg.Have(
			"both charts are rings, holding 1",
			"L.one ∈ A₀ ∧ L.one ∈ A₁",
			By(
				inL,
				datum,
				ChartRingsInField.Read(L).At(A0, A1, A01, t),
				comm_ring.SubringOne.At(arg.TermAs[RingOps[A]]("field_ring(L)"), A0),
				comm_ring.SubringOne.At(arg.TermAs[RingOps[A]]("field_ring(L)"), A1)))
		one := arg.Have(
			"a is a times 1",
			"a * L.one = a",
			ByArith(L, am))
		arg.Show(
			"a = a · 1 lies in a · A₀ = A₀ and in a · A₁ = A₁",
			BySets(structure, charts, one, set_basic.InImage))
	}),
})}
