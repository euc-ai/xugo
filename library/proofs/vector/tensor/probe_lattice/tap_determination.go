package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTapDeterminedCost bounds the increase from tapping g by the price of
// probing f at the same site whenever f determines g on assignments. The probe
// may have letters outside the range of f. Every supported word still gives
// the value of f on its last leg, so it also gives g there for free.
var ProbeTapDeterminedCost = probeTapDeterminedCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapDeterminedCost",
	Key:  "prop_fd41447d34e3710d",
	Reading: "When f determines g on assignments, tapping g adds at most the " +
		"cost of probing f at the same site, even if f misses some group elements.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀C:cone_context(A). " +
			"∀f g:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"probe_argument(C, X, I, f)",
			"b ∈ vec_plane",
			"∀x y:(num → num). x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ f(x) = f(y) ⇒ g(x) = g(y)",
		},
		Conclusion: "cone_value(K, p, «coarse») - cone_value(K, p, C) ≤ probe_cost(K, p, C, «tap», f)",
		Abbrev: Abbrev{
			{Name: "coarse", Text: "cone_tap(K, C, g, b)"},
			{Name: "tap", Text: "probe_tap(K, X, I, b)"},
			{Name: "attached", Text: "probe_attach(K, C, «tap», f)"},
			{Name: "leg", Text: "λi:num. C.legs"},
			{Name: "read", Text: "λi:num. λx:(num → num). number_label(f(«old»(x)))"},
			{Name: "pull", Text: "λx:(num → num). g(«old»(x))"},
			{Name: "prefix", Text: "λy:(num → num → num). λj:num. COND(j < C.legs, y(j), λk:num. 0)"},
			{Name: "word", Text: "λx:(num → num). λj:num. COND(j < 1, number_label(f(«old»(x))), λk:num. 0)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			C *Expr[ConeContext[A]],
			f, g *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			functional, context, abelian, finiteGroup, sector, argument, plane, determines Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			scalar := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(scalar)
			tap := a.TermAs[ConeProbe[A]]("«tap»")
			probe := a.Have(
				"The tap on X at b is a probe for the sector I",
				"probe_on(K, ν, X, I, «tap»)",
				By(functional, abelian, finiteGroup, sector, plane, cone_probe.ProbeTapOn.At(K, ν, p, X, I, b)))
			attached := a.Have(
				"Attaching this probe at f extends C",
				"cone_context_on(K, ν, «attached»)",
				By(
					valuation,
					context,
					probe,
					argument,
					cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, tap, f),
					cone_context.ConeExtensionContext))
			old := a.Have(
				"Each assignment restricts to an assignment of C",
				"∀x:(num → num). x ∈ cone_assignments(«attached») ⇒ «old»(x) ∈ cone_assignments(C)",
				By(probe, argument, At(cone_probe.ProbeAttachParts, K, ν, X, I, C, tap, f)))

			image := a.Have(
				"The probe labels are the image of the whole group",
				"{number_label(c) | c | c ∈ X.carrier} = image(λc:num. number_label(c), X.carrier)",
				BySets())
			finiteLabels := a.Have(
				"There are only finitely many such labels",
				"finite({number_label(c) | c | c ∈ X.carrier})",
				By(
					image,
					finiteGroup,
					finite_set.FiniteImage.At(
						a.TermAs[Fun2[Nat, Nat, Nat]]("λc:num. number_label(c)"), a.TermAs[Set[Nat]]("X.carrier"))))
			data := a.Have(
				"The probe appends one leg at b and multiplies the "+
					"old coefficient by the indicator of the word for f",
				"C.legs < «attached».legs ∧ "+
					"«attached».site(C.legs) = b ∧ "+
					"(∀x:(num → num). finite(«attached».body(x).labels(C.legs))) ∧ "+
					"(∀x:(num → num). ∀y:(num → num → num). "+
					"    «attached».body(x).coeff(y) = "+
					"    C.body(«old»(x)).coeff(«prefix»(y)) * "+
					"    COND((λj:num. y(C.legs + j)) = «word»(x), K.one, K.zero))",
				Simp(
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_probe.ProbeTapDef),
					Fwd(cone_probe.ProbeContextDef),
					Fwd(cone_translation.ConeLabelDef),
					Fwd(cone_context.ConeBodyDef),
					Fwd(tensor_family.SiteJuxtaposeDef),
					Fwd(site_tensor.SiteWordDef),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(cone_context.ConeLegsDef),
					Fwd(cone_context.ConeSiteDef),
					Fwd(site_tensor.SiteCoeffDef),
					Fwd(field.FieldRingDef)),
				ByArith(finiteLabels))
			parts := a.Conjuncts(
				data,
				"The leg following the old legs is active",
				"It is at b",
				"Its label set is finite at each assignment",
				"The coefficient factors at the new leg")
			active, site, finite, coefficient := parts[0], parts[1], parts[2], parts[3]
			supported := a.Have(
				"Every supported word reads f on the new leg",
				Statement{
					Binders: "∀i:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"i < 1",
						"x ∈ cone_assignments(«attached»)",
						"«attached».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(«leg»(i)) = «read»(i, x)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
					support := c.Assume()
					tail := c.Have(
						"A different suffix would multiply the old coefficient by zero",
						"∀j:num. y(C.legs + j) = «word»(x, j)",
						By(
							scalar,
							coefficient.At(x, y),
							support,
							old.At(x),
							context,
							cone_context.ConeCoeffInField.At(
								K, ν, C, c.TermAs[Fun[Nat, Nat]]("«old»(x)"), c.TermAs[Fun2[Nat, Nat, Nat]]("«prefix»(y)")),
							comm_ring.MulRightZeroOn.Read(ring).AsFact().At(
								c.TermAs[A]("C.body(«old»(x)).coeff(«prefix»(y))"))))
					c.Show(
						"The first letter of the suffix is the label of f",
						ByArith(tail.At(c.TermAs[Nat]("0"))))
				}))
			unique := a.Have(
				"The singleton list of legs has no repetitions",
				"injective_on({i:num | i < 1}, «leg»)",
				Simp(Fwd(functions.InjectiveOnDef)),
				ByArith())
			recover := a.Have(
				"The reading determines g on the old assignment",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«attached»)",
						"y ∈ cone_assignments(«attached»)",
						"∀i:num. i < 1 ⇒ «read»(i, x) = «read»(i, y)",
					},
					Conclusion: "«pull»(x) = «pull»(y)",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]("x")
					y := c.FixAs[Fun[Nat, Nat]]("y")
					pair := c.Conjuncts(
						c.Assume(),
						"The first assignment",
						"The second assignment",
						"Their readings agree")
					c.Show(
						"Equality at zero gives equal values of f and hence of g",
						ByArith(
							pair[0],
							pair[1],
							pair[2].At(c.TermAs[Nat]("0")),
							old.At(x),
							old.At(y),
							determines.At(c.TermAs[Fun[Nat, Nat]]("«old»(x)"), c.TermAs[Fun[Nat, Nat]]("«old»(y)")),
							site_tensor.NumberLabelInjective.At(c.TermAs[Nat]("f(«old»(x))"), c.TermAs[Nat]("f(«old»(y))"))))
				}))
			free := a.Have(
				"Once the probe is attached, the tap of g at b is free",
				"cone_value(K, p, cone_tap(K, «attached», «pull», b)) = cone_value(K, p, «attached»)",
				By(
					functional,
					attached,
					plane,
					unique,
					active,
					site,
					supported,
					finite,
					recover,
					cone_tap_bound.ConeSiteReadTapFree.At(K, ν, p,
						a.TermAs[ConeContext[A]]("«attached»"),
						a.TermAs[Nat]("1"),
						a.TermAs[Fun[Nat, Nat]]("«leg»"),
						a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("«read»"),
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«pull»"), b)))
			swapped := a.Have(
				"Moving the tap of g before the attachment preserves the final value",
				"cone_value(K, p, probe_attach(K, «coarse», «tap», f)) = cone_value(K, p, «attached»)",
				By(
					functional,
					context,
					probe,
					argument,
					plane,
					free,
					cone_probe.ProbeAttachTapSwap.At(K, ν, p, X, I, C, tap, f, g, b)))
			valid := a.Have(
				"Tapping g leaves f an argument on the enlarged context",
				"cone_context_on(K, ν, «coarse») ∧ probe_argument(«coarse», X, I, f)",
				By(
					scalar,
					context,
					plane,
					argument,
					cone_tap.ConeTapStructure.At(K, ν, C, g, b),
					cone_probe.ProbeArgumentTap.At(K, C, X, I, f, g, b)))
			coarse := a.TermAs[ConeContext[A]]("«coarse»")
			nonneg := a.Have(
				"Probing f after tapping g has nonnegative cost",
				"&0 ≤ probe_cost(K, p, «coarse», «tap», f)",
				By(functional, valid, probe, ProbeCostNonneg.At(K, ν, p, X, I, coarse, tap, f)))
			a.Show(
				"Subtract the two probe costs to cancel the common final value and seed value",
				ByArith(
					swapped,
					nonneg,
					cone_probe.ProbeCostDef.At(K, p, C, tap, f),
					cone_probe.ProbeCostDef.At(K, p, coarse, tap, f)))
		}),
})}
