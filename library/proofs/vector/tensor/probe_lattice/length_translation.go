// length_translation.go — the length of a translated probe: it grows by the width of the vector in
// the port sector times the logarithm of the group's order; and translating two probes together
// keeps their directed defect.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLengthTranslation — translating a probe by a vector v of the plane makes its length grow by
// the width of {v} in the port sector times the logarithm of the group's order. Translating a
// context adds its width at v to its cone value (ConeValueTranslation), one term for each variable;
// the seeds of the translate are the seeds translated, whose width holds the terms of the variables
// past the port, so the length gains the port's term alone.
var ProbeLengthTranslation = probeLengthTranslationThm{family.Add(registry.ProofEntry{
	Name: "ProbeLengthTranslation",
	Key:  "prop_da2879200b048104",
	Reading: "A probe translated by a vector has its length grown by the width " +
		"of the vector in the port sector times the logarithm of the group's order.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"v ∈ vec_plane",
		},
		Conclusion: "probe_length(K, p, probe_translate(F, v)) = " +
			"probe_length(K, p, F) + sector_width(I, {v}) * log(&card(X.carrier))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		v *Arrow[Nat, Real],
		functional, probe, inPlane Fact,
	) {
		port := a.Conjuncts(
			GroupPremises(
				cone_probe.ProbeHasPort.Read(probe),
				cone_probe.ProbeGroupsAbelian.Read(probe).At(a.TermAs[Nat]("0"))),
			"the port's group is abelian",
			"its carrier is the port's alphabet")
		seedsContext := a.Have(
			"the seeds of F are a context",
			"cone_context_on(K, ν, probe_seeds(F))",
			By(probe, cone_probe.ProbeSeedsContext))
		seedsMoved := a.Have(
			"the seeds of the translate are the seeds of F translated",
			"probe_seeds(probe_translate(F, v)) = cone_translate(probe_seeds(F), v)",
			Simp(
				Fwd(cone_probe.ProbeSeedsDef),
				Fwd(cone_probe.ProbeTranslateDef),
				Fwd(cone_translation.ConeTranslateDef),
				Fwd(cone_context.ConePlaceDef)),
			Refl())
		movedValue := a.Have(
			"translating the context adds its width at v",
			"cone_value(K, p, cone_translate(F.context, v)) = "+
				"cone_value(K, p, F.context) + cone_width(F.context, {v})",
			By(
				functional,
				cone_probe.ProbeContextOn.Read(probe),
				inPlane,
				cone_translation.ConeValueTranslation))
		movedSeeds := a.Have(
			"and translating the seeds adds theirs",
			"cone_value(K, p, cone_translate(probe_seeds(F), v)) = "+
				"cone_value(K, p, probe_seeds(F)) + cone_width(probe_seeds(F), {v})",
			By(functional, seedsContext, inPlane, cone_translation.ConeValueTranslation))
		seedsWidth := a.Have(
			"the width of the seeds sums the terms of the variables past the port",
			"cone_width(probe_seeds(F), {v}) = "+
				"Σ_{i<F.context.arity - 1} log(&card(F.context.alphabet(i + 1))) * "+
				"sector_width(F.context.sector(i + 1), {v})",
			By(cone_translation.ConeWidthDef, cone_probe.ProbeSeedsDef))
		peel := a.Have(
			"so the context's width is the port's term plus the width of the seeds",
			"cone_width(F.context, {v}) = "+
				"log(&card(F.context.alphabet(0))) * sector_width(F.context.sector(0), {v}) + "+
				"cone_width(probe_seeds(F), {v})",
			ByArith(
				cone_probe.ProbeHasPort.Read(probe),
				seedsWidth,
				cone_translation.ConeWidthDef.At(
					a.TermAs[ConeContext[A]]("F.context"),
					a.TermAs[Set[Fun[Nat, Real]]]("{v}")),
				real_sum.SumBelowPeelFirst.At(
					a.TermAs[Nat]("F.context.arity - 1"),
					a.TermAs[Fun[Nat, Real]](
						"λi:num. log(&card(F.context.alphabet(i))) * sector_width(F.context.sector(i), {v})"))))
		a.Show(
			"the length of the translate gains the port's term, the port reading X.carrier in the sector I",
			ByArith(
				seedsMoved,
				port[1],
				cone_probe.ProbePortGroup.Read(probe),
				cone_probe.ProbePortSector.Read(probe),
				peel,
				movedValue,
				movedSeeds,
				cone_probe.ProbeLengthDef,
				cone_probe.ProbeSeedValueDef,
				cone_probe.ProbeTranslateDef))
	}),
})}

// ProbeDefectTranslation — translating two probes together by a vector v of the plane keeps their
// directed defect: the join of the translates is the translate of the join, and the translate of a
// probe gains in length the port's term of the translation (ProbeLengthTranslation), which the join
// gains too.
var ProbeDefectTranslation = probeDefectTranslationThm{family.Add(registry.ProofEntry{
	Name:    "ProbeDefectTranslation",
	Key:     "prop_5420ae093729e57c",
	Reading: "Translating two probes together by a vector keeps their directed defect.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F G:cone_probe(A). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"probe_on(K, ν, X, I, F)",
			"probe_on(K, ν, X, I, G)",
			"v ∈ vec_plane",
		},
		Conclusion: "probe_defect(K, p, probe_translate(G, v), probe_translate(F, v)) = " +
			"probe_defect(K, p, G, F)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		sideBySide := cone_probe.MovedLegsSideBySide(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			F, G *Expr[ConeProbe[A]],
			v *Arrow[Nat, Real],
			functional, onF, onG, inPlane Fact,
		) {
			joinOn := a.Have(
				"the join of F and G is a probe on X with the port sector I",
				"probe_on(K, ν, X, I, probe_join(K, F, G))",
				By(functional, onF, onG, ProbeJoinOn))
			joinSites := a.Have(
				"the legs of F and of G side by side, each moved by v, are the legs of the join moved by v",
				"(λj:num. "+
					"    COND(j < F.context.legs, "+
					"        λk:num. F.context.site(j, k) + v(k), "+
					"        λk:num. G.context.site(j - F.context.legs, k) + v(k))) = "+
					"(λj:num. λk:num. "+
					"    COND(j < F.context.legs, F.context.site(j), G.context.site(j - F.context.legs), k) + v(k))",
				By(sideBySide))
			joinMoved := a.Have(
				"the join of the translates is the translate of the join",
				"probe_join(K, probe_translate(F, v), probe_translate(G, v)) = "+
					"probe_translate(probe_join(K, F, G), v)",
				Simp(
					Fwd(ProbeJoinDef),
					Fwd(cone_probe.ProbeTranslateDef),
					Fwd(cone_probe.ProbeAttachDef),
					Fwd(cone_translation.ConeTranslateDef),
					Fwd(cone_context.ConePlaceDef),
					Fwd(cone_probe.ConeProbeData.Inj),
					Fwd(cone_context.ConeContextData.Inj)),
				joinSites.RwRev(),
				Basic())
			join := a.TermAs[ConeProbe[A]]("probe_join(K, F, G)")
			a.Show(
				"the translate of F gains the port's term in length, and so does the join, so the defect is kept",
				ByArith(
					onF,
					inPlane,
					functional,
					joinOn,
					joinMoved,
					At(cone_probe.ProbeTranslateOn, K, ν, X, I, F, v),
					At(ProbeLengthTranslation, K, ν, p, X, I, F, v),
					At(ProbeLengthTranslation, K, ν, p, X, I, join, v),
					ProbeDefectDef))
		})
	}),
})}
