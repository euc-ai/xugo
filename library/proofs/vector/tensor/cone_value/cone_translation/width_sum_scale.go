// width_sum_scale.go — the width of a point weighed by a context scales with the point: at t·w it
// is t times the width at w.

package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeWidthSumScale — the width of a point weighed by a context scales with the point: at t·w it
// is t times the width at w. Each sector has positive length, so the width of the point in each
// sector scales (plane_sector.SectorWidthPointScale), and a constant factor leaves the sum over
// the variables.
var ConeWidthSumScale = coneWidthSumScaleThm{family.Add(registry.ProofEntry{
	Name: "ConeWidthSumScale",
	Key:  "prop_2a4a3e2af9306092",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀t:real. ∀w:(num → real).",
		Hypotheses: []string{"cone_context_on(K, ν, C)"},
		Conclusion: "cone_width(C, {λk:num. t * w(k)}) = t * cone_width(C, {w})",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		t *Expr[Real],
		w *Arrow[Nat, Real],
		context cone_context.ConeContextFact[on.K],
	) {
		termwise := a.Have(
			"each variable's width at t·w is t times its width at w, its sector having positive length",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity"},
				Conclusion: "log(&card(C.alphabet(i))) * sector_width(C.sector(i), {λk:num. t * w(k)}) = " +
					"t * (log(&card(C.alphabet(i))) * sector_width(C.sector(i), {w}))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Show(
					"the width of t·w in the sector of i",
					ByArith(
						variable,
						cone_context.ConeAlphabets.Read(context).At(i),
						At(plane_sector.SectorWidthPointScale, b.TermAs[Prod[Real, Real]]("C.sector(i)"), t, w)))
			}))
		variables := a.TermAs[Set[Nat]]("{i:num | i < C.arity}")
		a.Show(
			"so the sum over the variables scales by t",
			Simp(Fwd(ConeWidthDef)),
			By(
				termwise,
				real_sum.Congruence.At(
					variables,
					a.TermAs[Fun[Nat, Real]](
						"λi:num. log(&card(C.alphabet(i))) * sector_width(C.sector(i), {λk:num. t * w(k)})"),
					a.TermAs[Fun[Nat, Real]](
						"λi:num. t * (log(&card(C.alphabet(i))) * sector_width(C.sector(i), {w}))")),
				real_sum.ScalarLeft.At(
					t,
					a.TermAs[Fun[Nat, Real]]("λi:num. log(&card(C.alphabet(i))) * sector_width(C.sector(i), {w})"),
					variables)))
	}),
})}
