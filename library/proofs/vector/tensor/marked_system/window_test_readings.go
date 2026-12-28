package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestReadingsOn finds one large set of indices on which every probe
// and the argument it reads are valid at the same time.
var WindowTestReadingsOn = windowTestReadingsOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestReadingsOn",
	Key:  "prop_aa5a95e25ac4f80d",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_host(K)",
			"window_test_on(K, Θ, T)",
		},
		Conclusion: "{z:prod(num, D) | " +
			"    ∀j:num. " +
			"        j < T.masks + T.windows ⇒ " +
			"        probe_on(window_field(rescaled_system(V, Z), z), " +
			"            window_valuation(rescaled_system(V, Z), z), " +
			"            «X»(j, z), " +
			"            «I»(j), " +
			"            window_test_probe(V, Z, T, z, j)) ∧ " +
			"        probe_argument(window_test_body(window_field(rescaled_system(V, Z), z), T), " +
			"            «X»(j, z), " +
			"            «I»(j), " +
			"            window_test_argument(V, Z, T, z, j))} ∈ " +
			"rescaled_system(V, Z).filter",
		Abbrev: Abbrev{

			{Name: "X", Text: "λj:num. λz:prod(num, D). " +
				"    COND(j < T.masks, T.mask_group(j), window_group(rescaled_system(V, Z), z))"},
			{Name: "I", Text: "λj:num. COND(j < T.masks, T.mask_type(j), T.window_type(j - T.masks))"},
			{Name: "W", Text: "λj:num. " +
				"    window_probe(Z, " +
				"        T.window_type(j), " +
				"        T.site(T.window_leg(j), 1), " +
				"        window_test_profile(T, j, rescaled_valuation(V, Z, T.denominator(j))))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			pairMeet := ctx.Lemma(Statement{
				Binders: "∀L:set(set(D)). ∀k:num. ∀P Q:(num → D → bool).",
				Hypotheses: []string{
					"ultra_on(L)",
					"∀j:num. j < k ⇒ {z:D | P(j, z)} ∈ L ∧ {z:D | Q(j, z)} ∈ L",
				},
				Conclusion: "{z:D | ∀j:num. j < k ⇒ P(j, z) ∧ Q(j, z)} ∈ L",
			},
				func(
					a *Argument,
					L *Expr[Set[Set[D]]],
					k *Expr[Nat],
					P, Q *Arrow2[Nat, D, Bool],
					proper, large Fact,
				) {
					both := a.Have(
						"For each reading the two sets have large intersection",
						"∀j:num. j ∈ {j:num | j < k} ⇒ {z:D | P(j, z)} ∩ {z:D | Q(j, z)} ∈ L",
						By(proper, large, ultrafilter.UltraOnDef.At(L)),
					)
					same := a.Have(
						"The common set is the intersection over the list",
						"{z:D | ∀j:num. j < k ⇒ P(j, z) ∧ Q(j, z)} = "+
							"{z:D | ∀j:num. j ∈ {j:num | j < k} ⇒ z ∈ {z:D | P(j, z)} ∩ {z:D | Q(j, z)}}",
						BySets(),
					)
					a.Show(
						"Intersect the finitely many large sets",
						same.Rw(),
						By(
							both,
							proper,
							num_segment.FiniteBelowStrict.At(k),
							ultrafilter.UltraFiniteMeet.At(
								L,
								a.TermAs[Set[Nat]]("{j:num | j < k}"),
								a.TermAs[Fun2[Nat, D, Bool]]("λj:num. {z:D | P(j, z)} ∩ {z:D | Q(j, z)}"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					p *Expr[Nat],
					t *Arrow[Nat, Real],
					V *Expr[Set[Set[Nat]]],
					Z *Arrow[Nat, WindowSystem[D]],
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					T *Expr[WindowTest],

					system, host, test Fact) {
					S := a.TermAs[WindowSystem[Prod[Nat, D]]]("rescaled_system(V, Z)")
					proper := a.Have(
						"The rescaled system has an ultrafilter",
						"ultra_on(rescaled_system(V, Z).filter)",
						By(
							system,
							tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
							tensor_window.WindowSystemOnDef.At(H, p, S)))
					valid := a.Have(
						"For each reading the probe and the argument are valid on large sets",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < T.masks + T.windows",
							},
							Conclusion: "{z:prod(num, D) | " +
								"    probe_on(window_field(rescaled_system(V, Z), z), " +
								"        window_valuation(rescaled_system(V, Z), z), " +
								"        «X»(j, z), " +
								"        «I»(j), " +
								"        window_test_probe(V, Z, T, z, j))} ∈ " +
								"rescaled_system(V, Z).filter ∧ " +
								"{z:prod(num, D) | " +
								"    probe_argument(window_test_body(window_field(rescaled_system(V, Z), z), T), " +
								"        «X»(j, z), " +
								"        «I»(j), " +
								"        window_test_argument(V, Z, T, z, j))} ∈ " +
								"rescaled_system(V, Z).filter",
						},

						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							index := b.Assume()
							b.Do(SplitConj(
								Case(
									"Read the probe in its own block",
									Derive(func(c *Argument) {
										c.Cases(c.TermAs[Bool]("j < T.masks"))
										c.When(
											"Masks come first",
											func(d *Argument, mask Fact) {
												d.Show(
													"Use the tap across the mask sector",
													Simp(Fwd(window_product_formula.WindowTestProbeDef)),
													By(
														system,
														test,
														mask,
														window_product_formula.WindowTestMaskOn.At(H, p, t, V, Z, K, Θ, T, j),
														probe_limit.ProbeLimitOnDef))
											})
										c.Otherwise(
											"Read the windows after the masks",
											func(d *Argument, after Fact) {
												window := d.Have(
													"The offset is a window index",
													"j - T.masks < T.windows",
													ByArith(after, index))
												offset := d.TermAs[Nat]("j - T.masks")
												d.Show(
													"Read the profile at the leg height",
													Simp(Fwd(window_product_formula.WindowTestProbeDef)),
													By(
														system,
														test,
														window,
														window_product_formula.WindowTestProbeOn.At(H, p, t, V, Z, K, Θ, T, offset),
														tensor_window.WindowProbeOnDef.At(
															S,
															d.TermAs[Prod[Real, Real]]("T.window_type(j - T.masks)"),
															d.TermAs[Fun[Prod[Nat, D], cone_probe.ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]](
																"«W»(j - T.masks)")),
														probe_limit.ProbeLimitOnDef))
											})
									})),
								Case(
									"The tap or residue is a valid argument",
									By(
										system,
										host,
										test,
										index,
										At(window_product_formula.WindowTestArgumentOn, H, p, t, V, Z, K, Θ, T, j)))))
						}))
					a.Show(
						"Take the finite intersection over all readings",
						By(
							proper,
							valid,
							At(
								ctx.AtTypeVars(pairMeet, TypeBinder.BindD[Prod[Nat, D]]()),
								a.TermAs[Set[Set[Prod[Nat, D]]]]("rescaled_system(V, Z).filter"),
								a.TermAs[Nat]("T.masks + T.windows"),
								a.TermAs[Fun2[Nat, Prod[Nat, D], Bool]](
									"λj:num. λz:prod(num, D). "+
										"    probe_on(window_field(rescaled_system(V, Z), z), "+
										"        window_valuation(rescaled_system(V, Z), z), "+
										"        «X»(j, z), "+
										"        «I»(j), "+
										"        window_test_probe(V, Z, T, z, j))"),
								a.TermAs[Fun2[Nat, Prod[Nat, D], Bool]](
									"λj:num. λz:prod(num, D). "+
										"    probe_argument(window_test_body(window_field(rescaled_system(V, Z), z), T), "+
										"        «X»(j, z), "+
										"        «I»(j), "+
										"        window_test_argument(V, Z, T, z, j))"))),
					)
				})
		}),
})}
