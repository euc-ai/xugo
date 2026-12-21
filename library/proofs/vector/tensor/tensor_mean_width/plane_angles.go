package tensor_mean_width

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/registry"
)

// PolarDirectionPeriodic — the polar direction repeats after a full turn: both of its
// coordinates do.
var PolarDirectionPeriodic = polarDirectionPeriodicThm{family.Add(registry.ProofEntry{
	Name: "PolarDirectionPeriodic",
	Key:  "prop_4b990336469006ce",
	Build: family.Theorem(
		"∀t:real. polar_direction(t + &2 * π) = polar_direction(t)",
		func(a *Argument, t *Expr[Real]) {
			a.Show(
				"the cosine and the sine repeat after a full turn",
				Simp(
					Fwd(polar_coordinates.PolarDirectionDef),
					Fwd(real_trigonometry.SinPeriodic),
					Fwd(real_trigonometry.CosPeriodic)),
				Basic())
		}),
})}
