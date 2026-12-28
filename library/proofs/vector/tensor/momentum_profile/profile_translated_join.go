package momentum_profile

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

type profileCell = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]

// ProfileTranslatedJoin — supplying the maximum of g and the clipped
// translate of f is equivalent to supplying g and the translated probe.
// The probe of g already supplies the tap needed to clip at zero.
var ProfileTranslatedJoin = profileTranslatedJoinThm{family.Add(registry.ProofEntry{
	Name: "ProfileTranslatedJoin",
	Key:  "prop_b61d89e8664d214f",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num). " +
			"∀f g:((num → real) → real). " +
			"∀d:real.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"d ≤ &0",
			"momentum_profile(I, &0, f)",
			"momentum_profile(I, &0, g)",
			"momentum_profile(I, d, «lowered»)",
			"momentum_profile(I, &0, «clipped»)",
			"momentum_profile(I, &0, «joined»)",
		},
		Conclusion: "window_supplied(S, C, «top», x) ⇔ " +
			"window_supplied(S, C, «other», x) ∧ window_supplied(S, C, «shift», x)",
		Abbrev: Abbrev{
			{Name: "lowered", Text: "λξ:(num → real). f(ξ) + d"},
			{Name: "clipped", Text: "λξ:(num → real). max(«lowered»(ξ), &0)"},
			{Name: "joined", Text: "λξ:(num → real). max(g(ξ), «clipped»(ξ))"},
			{Name: "source", Text: "profile_probe(S, I, &0, f)"},
			{Name: "shift", Text: "λi:D. probe_translate(«source»(i), depth_site(d))"},
			{Name: "other", Text: "profile_probe(S, I, &0, g)"},
			{Name: "lower", Text: "profile_probe(S, I, d, «lowered»)"},
			{Name: "clip", Text: "profile_probe(S, I, &0, «clipped»)"},
			{Name: "top", Text: "profile_probe(S, I, &0, «joined»)"},
			{Name: "floor tap", Text: "window_tap(S, I, depth_site(&0))"},
			{Name: "pair", Text: "window_join(S, «other», «clip»)"},
			{Name: "indices", Text: "λF:(D → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"    {i:D | probe_on(window_field(S, i), window_valuation(S, i), window_group(S, i), I, F(i))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Expr[Real],
		S *Expr[WindowSystem[D]],
		I *Expr[Prod[Real, Real]],
		C *Arrow[D, ConeContext[profileCell]],
		x *Arrow2[D, Fun[Nat, Nat], Nat],
		f, g *Arrow[Fun[Nat, Real], Real],
		d *Expr[Real],
		local, interval, context, value, nonpos Fact,
		validF, validG, validLowered, validClipped, validJoined Fact,
	) {
		system := a.Have(
			"The local limit gives a window system",
			"window_system_on(H, p, S)",
			By(local, tensor_window.LocalLimitSystemDef.At(H, p, t, S)))
		zero := a.TermAs[Real]("&0")
		lowered := a.TermAs[Fun[Fun[Nat, Real], Real]]("«lowered»")
		probes := a.TermAs[Fun[Prod[Real, Real], Fun3[Real, Fun[Fun[Nat, Real], Real], D, ConeProbe[profileCell]]]](
			"profile_probe(S)")
		laws := tensor_window.ProfileFamilyDef.At(S, probes)
		profiles := ProfileTheorem.Read(local)
		on := ProfileProbeOn.Read(local)
		order := tensor_window.WindowOrderSupplied.Read(system)

		gProbe := a.TermAs[Fun[D, ConeProbe[profileCell]]]("«other»")
		clippedProbe := a.TermAs[Fun[D, ConeProbe[profileCell]]]("«clip»")
		gOn := a.Have(
			"The probe of g dominates the tap at height zero",
			"window_probe_on(S, I, «other») ∧ window_below(S, «floor tap», «other»)",
			By(interval, validG, on.At(I, zero, g)))
		clipOn := a.Have(
			"Clipping gives a profile probe at floor zero",
			"window_probe_on(S, I, «clip»)",
			By(interval, validClipped, on.At(I, zero, a.TermAs[Fun[Fun[Nat, Real], Real]]("«clipped»"))))
		asJoin := a.Have(
			"The pointwise maximum has the same supply as the join of the two probes",
			"window_supplied(S, C, «top», x) ⇔ window_supplied(S, C, «pair», x)",
			Derive(func(b *Argument) {
				joined := b.Have(
					"The profile family takes maxima to joins up to window equality",
					"window_equal(S, «top», «pair»)",
					By(interval, validG, validClipped, profiles, laws))
				top := b.TermAs[Fun[D, ConeProbe[profileCell]]]("«top»")
				pair := b.TermAs[Fun[D, ConeProbe[profileCell]]]("«pair»")
				b.Show(
					"Pass supply down the order in both directions",
					By(
						context,
						value,
						interval,
						validJoined,
						gOn,
						clipOn,
						joined,
						on.At(I, zero, b.TermAs[Fun[Fun[Nat, Real], Real]]("«joined»")),
						tensor_window.WindowJoinProbeOn.Read(system).At(I, gProbe, clippedProbe),
						tensor_window.WindowEqualDef.At(S, top, pair),
						order.At(C, I, x, top, pair),
						order.At(C, I, x, pair, top)))
			}))
		both := a.Have(
			"Supplying the join is equivalent to supplying g and the clipped probe",
			"window_supplied(S, C, «pair», x) ⇔ "+
				"window_supplied(S, C, «other», x) ∧ window_supplied(S, C, «clip», x)",
			By(
				context,
				value,
				gOn,
				clipOn,
				tensor_window.WindowJoinSupplied.Read(system).At(C, I, x, gProbe, clippedProbe)))
		free := a.Have(
			"Whenever g is supplied, the zero tap is supplied too",
			"window_supplied(S, C, «other», x) ⇒ window_supplied(S, C, «floor tap», x)",
			By(
				interval,
				context,
				value,
				gOn,
				tensor_window.WindowTapProbeOn.Read(system).At(I, a.TermAs[Fun[Nat, Real]]("depth_site(&0)")),
				plane_sector.DepthSiteInPlane,
				order.At(C, I, x, gProbe, a.TermAs[Fun[D, ConeProbe[profileCell]]]("«floor tap»"))))
		clipAtZero := a.Have(
			"In the presence of the tap, raising the floor from d to zero preserves supply",
			Statement{
				Hypotheses: []string{"window_supplied(S, C, «floor tap», x)"},
				Conclusion: "window_supplied(S, C, «lower», x) ⇔ window_supplied(S, C, «clip», x)",
			},
			By(
				interval,
				validLowered,
				nonpos,
				context,
				value,
				ProfileReadingFloor.Read(local).At(I, d, zero, lowered, C, x)))

		shift := a.TermAs[Fun[D, ConeProbe[profileCell]]]("«shift»")
		shiftOn := a.Have(
			"Translating the probe of f preserves its validity",
			"window_probe_on(S, I, «shift»)",
			Derive(func(b *Argument) {
				filter := b.TermAs[Set[Set[D]]]("S.filter")
				field := b.TermAs[Fun[D, FieldOps[profileCell]]]("window_field(S)")
				valuation := b.TermAs[Fun2[D, profileCell, Real]]("window_valuation(S)")
				group := b.TermAs[Fun[D, GroupOps[Nat]]]("window_group(S)")
				sectors := b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I")
				source := b.TermAs[Fun[D, ConeProbe[profileCell]]]("«source»")
				valid := b.Have(
					"The original probe is valid on a large set of indices",
					"«indices»(«source») ∈ S.filter",
					By(
						interval,
						validF,
						on.At(I, zero, f),
						tensor_window.WindowProbeOnDef.At(S, I, source),
						probe_limit.ProbeLimitOnDef.At(filter, field, valuation, group, sectors, source)))
				inside := b.Have(
					"The translation stays in the plane at every such index",
					"«indices»(«source») ⊆ «indices»(«shift»)",
					BySets(cone_probe.ProbeTranslateOn, plane_sector.DepthSiteInPlane))
				b.Show(
					"The translated probe is valid on a superset of that large set",
					By(
						system,
						valid,
						inside,
						tensor_window.WindowSystemOnDef.At(H, p, S),
						ultrafilter.UltraOnDef.At(filter),
						tensor_window.WindowProbeOnDef.At(S, I, shift),
						probe_limit.ProbeLimitOnDef.At(filter, field, valuation, group, sectors, shift)))
			}))
		asTranslate := a.Have(
			"The translated probe has the same supply as the lowered profile",
			"window_supplied(S, C, «shift», x) ⇔ window_supplied(S, C, «lower», x)",
			Derive(func(b *Argument) {
				newFloor := b.Have(
					"The new floor is d",
					"&0 + d = d",
					ByArith())
				translated := b.Have(
					"The profile family translates both the function and its floor",
					"window_equal(S, «shift», «lower»)",
					By(interval, validF, newFloor, profiles, laws))
				lower := b.TermAs[Fun[D, ConeProbe[profileCell]]]("«lower»")
				b.Show(
					"Transfer supply along both orders of the translation identity",
					By(
						context,
						value,
						interval,
						validLowered,
						shiftOn,
						translated,
						on.At(I, d, lowered),
						tensor_window.WindowEqualDef.At(S, shift, lower),
						order.At(C, I, x, shift, lower),
						order.At(C, I, x, lower, shift)))
			}))
		a.Show(
			"Both sides supply g, so clipping at zero can be removed in either direction",
			By(asJoin, both, asTranslate, free, clipAtZero))
	}),
})}
