// label_value.go — the cone value of one variable tapped at finitely many
// sites: its value at a radius is log q times the difference of two widths,
// which tends to the width of the sites in the sector.

package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLabelValue — one variable with q letters and the sector I, tapped at k > 0 sites a(j) of the
// plane, is a context of cone value the width of the sites in I times log q. Its value at the radius
// r is log q times the width of the sites beside the rear points of I at r, less that of the origin
// beside them (ConeLabelRearValue); as r → +∞ that difference tends to the width of the sites in the
// sector (plane_sector.SectorWidthLimit), and the cone value is the limit of the values at a radius
// (cone_value.ConeValueLimit).
var ConeLabelValue = coneLabelValueThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelValue",
	Key:  "prop_f6c0172a527ef9f5",
	Reading: "One variable with q letters and the sector I whose body is its taps at a finite " +
		"nonempty set of sites is a context, of cone value the width of the set in I times log q.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀k:num. " +
			"∀a:(num → num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"0 < k",
			"∀j:num. j < k ⇒ a(j) ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, cone_label(K, Q, I, k, a)) ∧ " +
			"cone_value(K, p, cone_label(K, Q, I, k, a)) = sector_width(I, {a(j) | j | j < k}) * log(&card(Q))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		Q *Expr[Set[Nat]],
		finiteQ, nonemptyQ Fact,
		I *Expr[Prod[Real, Real]],
		sector Fact,
		k *Expr[Nat],
		someLeg Fact,
		a *Arrow2[Nat, Nat, Real],
		inPlane Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		label := arg.TermAs[ConeContext[A]]("cone_label(K, Q, I, k, a)")
		sites := arg.TermAs[Set[Fun[Nat, Real]]]("{a(j) | j | j < k}")
		below := arg.TermAs[Set[Nat]]("{j:num | j < k}")
		context := arg.Have(
			"the label is a context",
			"cone_context_on(K, ν, cone_label(K, Q, I, k, a))",
			By(isField, finiteQ, nonemptyQ, sector, someLeg, inPlane, At(ConeLabelContext, K, ν, Q, I, k, a)))
		asImage := arg.Have(
			"the sites are the image of the indices below k",
			"{a(j) | j | j < k} = image(a, {j:num | j < k})",
			BySets())
		finiteSites := arg.Have(
			"so there are finitely many",
			"finite({a(j) | j | j < k})",
			By(asImage, num_segment.FiniteBelowStrict.At(k), finite_set.FiniteImage.At(a, below)))
		inhabitedSites := arg.Have(
			"and at least one, a(0), since k > 0",
			"{a(j) | j | j < k} ≠ ∅",
			BySets(someLeg))
		widthLimit := arg.Have(
			"the width of the sites beside the rear points at radius r, "+
				"less that of the origin, tends to their width in the sector",
			"(λr:real. "+
				"    plane_width({a(j) | j | j < k} ∪ sector_rear_points(I, r)) - "+
				"    plane_width({λi:num. &0} ∪ sector_rear_points(I, r))) ⟶ "+
				"sector_width(I, {a(j) | j | j < k}) (at +∞)",
			By(sector, finiteSites, inhabitedSites, At(plane_sector.SectorWidthLimit, I, sites)))
		logQ := arg.TermAs[Real]("log(&card(Q))")
		scaled := arg.Have(
			"and so does log q times it, to log q times that width",
			"(λr:real. "+
				"    log(&card(Q)) * "+
				"    (plane_width({a(j) | j | j < k} ∪ sector_rear_points(I, r)) - "+
				"        plane_width({λi:num. &0} ∪ sector_rear_points(I, r)))) ⟶ "+
				"log(&card(Q)) * sector_width(I, {a(j) | j | j < k}) (at +∞)",
			By(
				widthLimit,
				At(
					real_function_limits.LimitAtPosInfinityScale,
					arg.TermAs[Fun[Real, Real]]("λr:real. "+
						"    plane_width({a(j) | j | j < k} ∪ sector_rear_points(I, r)) - "+
						"    plane_width({λi:num. &0} ∪ sector_rear_points(I, r))"),
					arg.TermAs[Real]("sector_width(I, {a(j) | j | j < k})"),
					logQ)))
		rearValues := arg.Have(
			"which is the value at the radius r",
			"(λr:real. cone_rear_value(K, p, cone_label(K, Q, I, k, a), r)) = "+
				"(λr:real. "+
				"    log(&card(Q)) * "+
				"    (plane_width({a(j) | j | j < k} ∪ sector_rear_points(I, r)) - "+
				"        plane_width({λi:num. &0} ∪ sector_rear_points(I, r))))",
			Funext(),
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				atRadius := b.Have(
					"the value of the label at the radius r is the width difference there times log q",
					"cone_rear_value(K, p, cone_label(K, Q, I, k, a), r) = "+
						"(plane_width({a(j) | j | j < k} ∪ sector_rear_points(I, r)) - "+
						"    plane_width({λi:num. &0} ∪ sector_rear_points(I, r))) * "+
						"log(&card(Q))",
					By(
						functional,
						finiteQ,
						nonemptyQ,
						sector,
						someLeg,
						inPlane,
						At(ConeLabelRearValue, K, ν, p, Q, I, k, a, r)))
				b.Show(
					"the two factors in the other order",
					ByArith(atRadius))
			}))
		limit := cone_value.ConeValueLimit.At(K, ν, p, label)
		limitValue := arg.Have(
			"the cone value is the limit of the values at a radius, and a limit at +∞ is unique",
			"cone_value(K, p, cone_label(K, Q, I, k, a)) = log(&card(Q)) * sector_width(I, {a(j) | j | j < k})",
			By(
				functional,
				context,
				rearValues,
				scaled,
				limit,
				real_function_limits.LimitAtPosInfinityUnique.At(
					arg.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, cone_label(K, Q, I, k, a), r)"),
					arg.TermAs[Real]("cone_value(K, p, cone_label(K, Q, I, k, a))"),
					arg.TermAs[Real]("log(&card(Q)) * sector_width(I, {a(j) | j | j < k})"))))
		value := arg.Have(
			"which is the width of the sites in the sector times log q",
			"cone_value(K, p, cone_label(K, Q, I, k, a)) = sector_width(I, {a(j) | j | j < k}) * log(&card(Q))",
			ByArith(limitValue))
		arg.Show(
			"both",
			By(context, value))
	}),
})}
