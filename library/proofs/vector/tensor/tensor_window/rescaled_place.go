// The rescaled system inherits the probe calculus and the valuation
// rings above p from the inner systems.

package tensor_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RescaledSystemLimit gives the probe calculus on the iterated filter.
// Rescaling produces a window system, to which the ordinary limit law applies.
var RescaledSystemLimit = rescaledSystemLimitThm{family.Add(registry.ProofEntry{
	Name: "RescaledSystemLimit",
	Key:  "prop_e653fc272fc43dce",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)).",
		Hypotheses: []string{"rescaled_limit_system(H, p, t, V, Z)"},
		Conclusion: "probe_limit_system(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    window_price(rescaled_system(V, Z)))",
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		rescaled Fact,
	) {
		a.Show(
			"Apply the window system limit law on pairs of indices",
			By(
				rescaled,
				RescaledSystemOn.At(H, p, t, V, Z),
				WindowSystemLimit.At(H, p, a.TermAs[WindowSystem[Prod[Nat, D]]]("rescaled_system(V, Z)"))))
	}),
})}

// RescaledSystemPlace — in a rescaled limit system the place of the point at
// almost every index is a valuation ring above p, and it meets the integers of
// each number field in the prime the point names there. Almost every inner
// system is a local limit system, at almost every index of which the point is
// the one whose place LocalSystemPlace describes; an index set of the rescaled
// system is large when almost every one of its fibres is.
var RescaledSystemPlace = rescaledSystemPlaceThm{family.Add(registry.ProofEntry{
	Name: "RescaledSystemPlace",
	Key:  "prop_90f139cfacea36b8",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)).",
		Hypotheses: []string{"rescaled_limit_system(H, p, t, V, Z)"},
		Conclusion: "{w:prod(num, D) | «placed»(rescaled_system(V, Z).point(w))} ∈ " +
			"rescaled_system(V, Z).filter",
		Abbrev: Abbrev{
			{Name: "placed", Text: "λz:prod(set(complex), site_tensor(complex, num → real) → real). " +
				"    algebraic_valuation_ring(p, window_place(p, z)) ∧ " +
				"    (∀K:field_ops(complex). " +
				"        nf_host(K) ⇒ " +
				"        place_ideal(window_place(p, z)) ∩ nf_integers(K).carrier = fst(z) ∩ K.carrier)"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		rescaled Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(rescaled, RescaledLimitSystemDef),
			"V is an ultrafilter",
			"its tails are large",
			"almost every inner system is a local limit system",
			"the scales are bounded")
		ultra, locals := parts[0], parts[2]
		fibres := a.Have(
			"at almost every index of a local inner system the place is that of its point",
			"∀b:num. local_limit_system(H, p, t(b), Z(b)) ⇒ {n:D | «placed»(Z(b).point(n))} ∈ Z(b).filter",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("b")
				local := c.Assume()
				_, place := c.Unpack(
					GroupPremises(
						local,
						LocalSystemPlace.At(H, p, c.TermAs[Real]("t(b)"), c.TermAs[WindowSystem[D]]("Z(b)"))),
					"z")
				facts := c.Conjuncts(
					place,
					"z is a price of the inner system",
					"its place is a valuation ring above p",
					"which meets each number field in the prime z names",
					"at almost every index the point is z, and the valuations and residues are those of its place")
				inner := c.Have(
					"the filter of the inner system is an ultrafilter",
					"ultra_on(Z(b).filter)",
					By(local, LocalLimitSystemDef, WindowSystemLimit, probe_limit.ProbeLimitSystemDef))
				atZ := c.Have(
					"in particular almost every point of the inner system is z, a superset of a large set being large",
					"{i:D | Z(b).point(i) = z} ∈ Z(b).filter",
					By(inner, facts[3], ultrafilter.UltraOnDef, set_basic.SubsetDef))
				placedAtZ := c.Have(
					"where the point is z the place is that of z",
					"{i:D | Z(b).point(i) = z} ⊆ {n:D | «placed»(Z(b).point(n))}",
					BySets(facts[1], facts[2]))
				c.Show(
					"so almost every index has it",
					By(inner, atZ, placedAtZ, ultrafilter.UltraOnDef))
			}))
		within := a.Have(
			"so every local inner system has almost all its indices placed",
			"{b:num | local_limit_system(H, p, t(b), Z(b))} ⊆ "+
				"{b:num | {n:D | «placed»(Z(b).point(n))} ∈ Z(b).filter}",
			BySets(fibres))
		large := a.Have(
			"and almost every rescaling index does",
			"{b:num | {n:D | «placed»(Z(b).point(n))} ∈ Z(b).filter} ∈ V",
			By(ultra, locals, within, ultrafilter.UltraOnDef))
		fibre := a.Have(
			"the fibre over b of the placed indices of the "+
				"rescaled system is the set of placed indices of Z(b)",
			"∀b:num. "+
				"    {n:D | (b, n) ∈ {w:prod(num, D) | «placed»(Z(fst(w)).point(snd(w)))}} = "+
				"    {n:D | «placed»(Z(b).point(n))}",
			BySets(pairs.Fst, pairs.Snd))
		iterated := a.Have(
			"so the placed indices are large in the iterated filter",
			"{b:num | {n:D | (b, n) ∈ {w:prod(num, D) | «placed»(Z(fst(w)).point(snd(w)))}} ∈ Z(b).filter} ∈ V",
			Simp(Fwd(fibre)),
			By(large))
		a.Show(
			"which is the filter of the rescaled system",
			Simp(Fwd(RescaledSystemDef), Fwd(probe_limit.UltraIterateDef)),
			By(iterated))
	}),
})}
