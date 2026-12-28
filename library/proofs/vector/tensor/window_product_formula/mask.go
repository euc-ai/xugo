// mask.go — the mask of a test is read in a rescaled limit system: it extends
// by the floor the tap at the greater of its floor and its top across its
// sector, and so is a probe of the limit on its type.

package window_product_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestMaskAcross — the mask of a test over a number field reads, in a
// rescaled limit system, the tap at the greater of its floor and its top
// across its sector, extended by the floor on the rest of its type. The tap
// is a probe wherever the price is a tensor functional (ProbeTapOn), so it
// is a probe of the limit on the sector of the mask, and some probe on the
// type reads it across that sector (ProbeLimitAcrossExists); the mask is
// one by its choice.
var WindowTestMaskAcross = windowTestMaskAcrossThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMaskAcross",
	Key:  "prop_17b4d6de1688b74",
	Reading: "In a rescaled limit system the mask j of a test over a number field is " +
		"read across its sector by the tap of its group at the greater of its floor, the " +
		"height of the leg it names, and its top, and by the floor on the rest of its type.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀j:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_test_on(K, Θ, T)",
			"j < T.masks",
		},
		Conclusion: "probe_limit_across(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    «price», " +
			"    λz:prod(num, D). T.mask_group(j), " +
			"    T.mask_type(j), " +
			"    T.mask_across(j), " +
			"    depth_site(«floor»), " +
			"    «tap», " +
			"    window_test_mask(V, Z, T, j))",
		Abbrev: Abbrev{
			// The floor of the mask, the height of the leg it names; the tap of its
			// group across its sector at the greater of the floor and its top; and the
			// indices at which the price is a tensor functional.
			{Name: "floor", Text: "T.site(T.mask_leg(j), 1)"},
			{Name: "tap", Text: "λz:prod(num, D). " +
				"    probe_tap(«field»(z), " +
				"        T.mask_group(j), " +
				"        T.mask_across(j), " +
				"        depth_site(max(«floor», T.mask_top(j))))"},
			{Name: "functional", Text: "{z:prod(num, D) | " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z))}"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		j *Expr[Nat],
		rescaled, test, mask Fact,
	) {
		limit := a.Have(
			"the rescaled system is a limit system of its fields, valuations and prices",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(rescaled, tensor_window.RescaledSystemLimit.At(H, p, t, V, Z)))
		ultra := a.Have(
			"its indices carry an ultrafilter, and at almost every index the price is a tensor functional",
			"ultra_on(rescaled_system(V, Z).filter) ∧ «functional» ∈ rescaled_system(V, Z).filter",
			By(limit, probe_limit.ProbeLimitSystemDef))
		clauses := a.Have(
			"the mask is read in a finite abelian group across a sector of positive length within its type",
			"abelian_group_on(T.mask_group(j)) ∧ "+
				"finite(T.mask_group(j).carrier) ∧ "+
				"fst(T.mask_across(j)) < snd(T.mask_across(j)) ∧ "+
				"sector_within(T.mask_across(j), T.mask_type(j))",
			By(test, mask, WindowTestOnDef.At(K, Θ, T)))
		tapped := a.Have(
			"wherever the price is a tensor functional the tap is a probe on the sector of the mask",
			"«functional» ⊆ "+
				"{z:prod(num, D) | "+
				"    probe_on(«field»(z), "+
				"        «valuation»(z), "+
				"        T.mask_group(j), "+
				"        T.mask_across(j), "+
				"        probe_tap(«field»(z), "+
				"            T.mask_group(j), "+
				"            T.mask_across(j), "+
				"            depth_site(max(«floor», T.mask_top(j)))))}",
			BySets(clauses, cone_probe.ProbeTapOn, plane_sector.DepthSiteInPlane))
		tapOn := a.Have(
			"so the tap is a probe of the limit on that sector",
			"probe_limit_on(rescaled_system(V, Z).filter, "+
				"    «field», "+
				"    «valuation», "+
				"    λz:prod(num, D). T.mask_group(j), "+
				"    λz:prod(num, D). T.mask_across(j), "+
				"    «tap»)",
			By(tapped, ultra, probe_limit.ProbeLimitOnDef, ultrafilter.UltraOnDef))
		extension := a.Have(
			"some probe on the type reads the tap across the sector of the mask and the floor elsewhere",
			"∃G:(prod(num, D) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). "+
				"    probe_limit_across(rescaled_system(V, Z).filter, "+
				"        «field», "+
				"        «valuation», "+
				"        «price», "+
				"        λz:prod(num, D). T.mask_group(j), "+
				"        T.mask_type(j), "+
				"        T.mask_across(j), "+
				"        depth_site(«floor»), "+
				"        «tap», "+
				"        G)",
			By(clauses, limit, tapOn, probe_limit.ProbeLimitAcrossExists, plane_sector.DepthSiteInPlane))
		a.Show(
			"the mask is such a probe, by its choice",
			Unfold(WindowTestMaskDef),
			By(extension))
	}),
})}

// WindowTestMaskOn — the mask of a test over a number field is a probe of a
// rescaled limit system on its group with the sector of its type: it reads
// the tap at the greater of its floor and its top across its own sector and
// the floor elsewhere (WindowTestMaskAcross), and a probe that reads a tap
// across a sector of its type is a probe on the type.
var WindowTestMaskOn = windowTestMaskOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMaskOn",
	Key:  "prop_fca1945237f5b97c",
	Reading: "In a rescaled limit system the mask j of a test over a number " +
		"field is a probe of the limit on its group with the sector of its type.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test. " +
			"∀j:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_test_on(K, Θ, T)",
			"j < T.masks",
		},
		Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    λz:prod(num, D). T.mask_group(j), " +
			"    λz:prod(num, D). T.mask_type(j), " +
			"    window_test_mask(V, Z, T, j))",
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		j *Expr[Nat],
		rescaled, test, mask Fact,
	) {
		a.Show(
			"a probe that reads a tap across a sector of its type is a probe on the type",
			By(
				rescaled,
				test,
				mask,
				WindowTestMaskAcross.At(H, p, t, V, Z, K, Θ, T, j),
				probe_limit.ProbeLimitAcrossDef))
	}),
})}
