package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshProductMask supplies any Y-valued function of two fresh letters at the
// origin in the hull of their sectors. The two labels determine its value
// even after attaching a mask, so the extra leg cannot raise the mask cost.
var FreshProductMask = freshProductMaskThm{family.Add(registry.ProofEntry{
	Name: "FreshProductMask",
	Key:  "prop_4d612864ce83f1e6",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀Y:group_ops(num). " +
			"∀b:(num → num → num). " +
			"∀M:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀a:num. a < 2 ⇒ abelian_group_on(X(a)) ∧ finite(X(a).carrier) ∧ fst(S(a)) < snd(S(a))",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"∀x y:num. x ∈ X(0).carrier ∧ y ∈ X(1).carrier ⇒ b(x, y) ∈ Y.carrier",
			"probe_limit_on(U, K, ν, λi:D. Y, λi:D. «I», M)",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, «C», λi:D. Y, «I», «f») ∧ " +
			"probe_limit_supplied(U, K, ν, p, «C», «tap», «f») ∧ " +
			"ultra_below(U, «after», «before»)",
		Abbrev: Abbrev{
			{Name: "I", Text: "sector_hull(S(0), S(1))"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), 2, λa:num. X(a).carrier, S)"},
			{Name: "f", Text: "λi:D. λy:(num → num). b(y(0), y(1))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), Y, «I», depth_site(&0))"},
			{Name: "tapped", Text: "λi:D. cone_tap(K(i), «C»(i), «f»(i), depth_site(&0))"},
			{Name: "after", Text: "λi:D. probe_cost(K(i), p(i), «tapped»(i), M(i), «f»(i))"},
			{Name: "before", Text: "λi:D. probe_cost(K(i), p(i), «C»(i), M(i), «f»(i))"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), «C»(i), M(i), «f»(i))"},
			{Name: "lifted", Text: "λi:D. λx:(num → num). " +
				"    «f»(i, cone_assignment_pull(«C»(i).arity, λj:num. j, x))"},
			{Name: "legs", Text: "{j:num | j < 2}"},
			{Name: "label", Text: "λj:num. λx:(num → num). number_label(x(j))"},
			{Name: "free", Text: "{i:D | probe_supplied(K(i), ν(i), p(i), «C»(i), «tap»(i), «f»(i))}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			X *Arrow[Nat, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			Y *Expr[GroupOps[Nat]],
			b *Arrow2[Nat, Nat, Nat],
			M *Arrow[D, ConeProbe[A]],
			system, inputs, abelian, finite, closure, mask Fact,
		) {
			zero, two := a.TermAs[Nat]("0"), a.TermAs[Nat]("2")
			I := a.TermAs[Prod[Real, Real]]("«I»")
			active := a.Have(
				"Both coordinates are present",
				"0 < 2 ∧ 1 < 2",
				ByArith())
			within := a.Have(
				"The hull contains both sectors",
				"sector_within(S(0), «I») ∧ sector_within(S(1), «I»)",
				Simp(Fwd(plane_sector.SectorWithinDef), Fwd(term_circuit.SectorHullDef)),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(real_sup_inf.MinLowerBound, real_sup_inf.MaxUpperBound))
			width := a.Have(
				"The first sector gives the hull positive width",
				"fst(«I») < snd(«I»)",
				ByArith(inputs.At(zero), active, within, plane_sector.SectorWithinDef.At(S.Apply(zero), I)))
			values := a.Have(
				"The product takes values in the target group",
				"∀i:D. ∀x:(num → num). x ∈ cone_assignments(«C»(i)) ⇒ «f»(i, x) ∈ Y.carrier",
				Derive(func(d *Argument) {
					d.FixAs[D]("i")
					d.FixAs[Fun[Nat, Nat]]("x")
					d.Do(Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(convolution_window.FreshContextDef)))
					letters := d.Have(
						"Each letter belongs to its alphabet",
						"x(0) ∈ X(0).carrier ∧ x(1) ∈ X(1).carrier",
						ByIndex(d.Assume(), active))
					d.Show(
						"The gate maps the two alphabets into Y",
						By(letters, closure))
				}))
			argument := a.Have(
				"The product is a reading in the hull",
				"∀i:D. probe_argument(«C»(i), Y, «I», «f»(i))",
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					d.Show(
						"Check dependence and range",
						Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
						SplitConj(Case(
							"Agreement throughout the hull fixes both factors",
							Derive(func(r *Argument) {
								r.FixAs[Fun[Nat, Nat]]("x")
								r.FixAs[Fun[Nat, Nat]]("y")
								r.Show(
									"Read the two coordinates",
									By(active, within, r.Assume()))
							})), Case(
							"Every product is in Y",
							By(values.At(i)))))
				}))

			origin := a.TermAs[Fun[Nat, Real]]("depth_site(&0)")
			inPlane := plane_sector.DepthSiteInPlane.At(a.TermAs[Real]("&0"))
			identity := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
			pointwise := a.Have(
				"The two origin legs supply the product at each valid index",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"tensor_functional(K(i), ν(i), p(i))", "cone_context_on(K(i), ν(i), «C»(i))"},
					Conclusion: "probe_supplied(K(i), ν(i), p(i), «C»(i), «tap»(i), «f»(i))",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					sites := d.Have(
						"Both legs have zero displacement from the origin",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ «legs»"},
							Conclusion: "j < «C»(i).legs ∧ " +
								"(λk:num. depth_site(&0, k) - «C»(i).site(j, k)) ∈ sector_rear_cone(«I»)",
						},
						Simp(Fwd(convolution_window.FreshContextDef), Fwd(plane_sector.DepthSiteDef)),
						BySets(plane_sector.SectorRearConeSelf.At(I, d.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
					labels := d.Have(
						"A nonzero coefficient carries the number label of each letter",
						Statement{
							Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"j ∈ «legs»",
								"x ∈ cone_assignments(«C»(i))",
								"«C»(i).body(x).coeff(y) ≠ K(i).zero",
							},
							Conclusion: "y(j) = «label»(j, x)",
						},
						Simp(Fwd(convolution_window.FreshContextDef), Fwd(site_tensor.SiteWordDef)),
						BySets())
					bounded := d.Have(
						"Each leg has only finitely many possible labels",
						Statement{
							Binders:    "∀j:num. ∀x:(num → num).",
							Hypotheses: []string{"j ∈ «legs»", "x ∈ cone_assignments(«C»(i))"},
							Conclusion: "finite(«C»(i).body(x).labels(j))",
						},
						Simp(Fwd(convolution_window.FreshContextDef), Fwd(site_tensor.SiteWordDef)),
						Derive(func(r *Argument) {
							j := r.FixAs[Nat]("j")
							r.FixAs[Fun[Nat, Nat]]("x")
							present := r.Have(
								"This is one of the two legs",
								"j < 2",
								BySets(r.Assume()))
							image := r.Have(
								"The labels form the image of the alphabet",
								"{number_label(a):num → num | a:num | a ∈ X(j).carrier} = image(number_label, X(j).carrier)",
								Simp(Fwd(set_basic.ImageDef)),
								BySets())
							r.Show(
								"The alphabet is finite",
								By(
									present,
									image,
									inputs.At(j),
									finite_set.FiniteImage.At(
										r.TermAs[Fun2[Nat, Nat, Nat]]("number_label"), r.TermAs[Set[Nat]]("X(j).carrier"))))
						}))
					typed := d.Have(
						"Each of these labels depends only on coordinates in the hull",
						Statement{
							Binders: "∀j:num. ∀x y:(num → num).",
							Hypotheses: []string{
								"j ∈ «legs»",
								"x ∈ cone_assignments(«C»(i))",
								"y ∈ cone_assignments(«C»(i))",
								"∀k:num. k < «C»(i).arity ∧ sector_within(«C»(i).sector(k), «I») ⇒ x(k) = y(k)",
							},
							Conclusion: "«label»(j, x) = «label»(j, y)",
						},
						Derive(func(r *Argument) {
							r.FixAs[Nat]("j")
							r.FixAs[Fun[Nat, Nat]]("x")
							r.FixAs[Fun[Nat, Nat]]("y")
							agreement := r.Simplified(r.Assume(), Fwd(convolution_window.FreshContextDef))
							present := r.Have(
								"The leg indexes a fresh coordinate",
								"j < 2",
								BySets(agreement))
							position := r.Have(
								"It is the first or the second coordinate",
								"j = 0 ∨ j = 1",
								ByArith(present))
							r.Show(
								"Both coordinates are visible in the hull",
								By(present, within, agreement, position))
						}))
					determines := d.Have(
						"The two labels determine the product",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(«C»(i))",
								"y ∈ cone_assignments(«C»(i))",
								"∀j:num. j ∈ «legs» ⇒ «label»(j, x) = «label»(j, y)",
							},
							Conclusion: "«f»(i, x) = «f»(i, y)",
						},
						Derive(func(r *Argument) {
							r.FixAs[Fun[Nat, Nat]]("x")
							r.FixAs[Fun[Nat, Nat]]("y")
							r.Show(
								"Equal number labels recover equal letters",
								BySets(active, r.Assume(), site_tensor.NumberLabelInjective))
						}))
					d.Show(
						"Read the product from the two labels at their common site",
						By(
							valid,
							abelian,
							finite,
							width,
							sites,
							labels,
							bounded,
							typed,
							determines,
							values.At(i),
							inPlane,
							num_segment.FiniteBelowStrict.At(two),
							probe_limit.ProbeTapFunctionFree.At(
								K.Apply(i),
								d.TermAs[Fun[A, Real]]("ν(i)"),
								d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
								Y,
								I,
								d.TermAs[ConeContext[A]]("«C»(i)"),
								d.TermAs[Set[Nat]]("«legs»"),
								identity,
								d.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("«label»"),
								d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«f»(i)"),
								origin)))
				}))
			comparison := a.Have(
				"An extra product leg does not increase the cost of the mask",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"cone_context_on(K(i), ν(i), «C»(i))",
						"probe_on(K(i), ν(i), Y, «I», M(i))",
					},
					Conclusion: "«after»(i) ≤ «before»(i)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					field, valuation := K.Apply(i), d.TermAs[Fun[A, Real]]("ν(i)")
					price := d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
					source, attached := d.TermAs[ConeContext[A]]("«C»(i)"), d.TermAs[ConeContext[A]]("«attached»(i)")
					product, lifted :=
						d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«f»(i)"), d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«lifted»(i)")
					extension := d.Have(
						"Attaching the mask extends the context along the identity",
						"cone_extension(K(i), ν(i), «C»(i), «attached»(i), λj:num. j)",
						By(
							valid,
							argument.At(i),
							tensor_functional.TensorFunctionalValuation.At(field, valuation, price),
							cone_probe.ProbeAttachExtension.At(field, valuation, Y, I, source, M.Apply(i), product)))
					supply := d.Unfolded(GroupPremises(valid, pointwise.At(i)), probe_lattice.ProbeSuppliedDef)
					free := d.Have(
						"The product tap still costs zero after attachment",
						"probe_cost(K(i), p(i), «attached»(i), «tap»(i), «lifted»(i)) = &0",
						By(extension, supply.At(attached, identity)))
					carried := d.Have(
						"The attached context admits the carried product in the same sector",
						"cone_context_on(K(i), ν(i), «attached»(i)) ∧ probe_argument(«attached»(i), Y, «I», «lifted»(i))",
						By(
							extension,
							argument.At(i),
							cone_context.ConeExtensionDef.At(field, valuation, source, attached, identity),
							cone_probe.ProbeArgumentExtension.At(field, valuation, source, attached, identity, Y, I, product)))
					gain := d.Have(
						"The carried product determines itself, so the extra leg gains at most the tap cost",
						"cone_value(K(i), p(i), cone_tap(K(i), «attached»(i), «lifted»(i), depth_site(&0))) - "+
							"cone_value(K(i), p(i), «attached»(i)) ≤ "+
							"&0",
						By(
							valid,
							carried,
							abelian,
							finite,
							width,
							free,
							inPlane,
							probe_lattice.ProbeTapDeterminedCost.At(
								field, valuation, price, Y, I, attached, lifted, lifted, origin)))
					swap := d.Have(
						"The mask and the extra leg can be interchanged at equal value",
						"cone_value(K(i), p(i), probe_attach(K(i), «tapped»(i), M(i), «f»(i))) = "+
							"cone_value(K(i), p(i), cone_tap(K(i), «attached»(i), «lifted»(i), depth_site(&0)))",
						By(
							valid,
							argument.At(i),
							inPlane,
							cone_probe.ProbeAttachTapSwap.At(
								field, valuation, price, Y, I, source, M.Apply(i), product, product, origin)))
					d.Show(
						"The base value can only increase and the two seed values cancel",
						Simp(Fwd(cone_probe.ProbeCostDef)),
						ByArith(
							valid,
							swap,
							gain,
							inPlane,
							cone_tap.ConeTapMonotone.At(field, valuation, price, source, product, origin)))
				}))

			context := a.Have(
				"The two fresh inputs give a valid limiting context",
				"probe_limit_context(U, K, ν, «C»)",
				By(system, inputs, FreshInputTaps.At(U, K, ν, p, two, X, S)))
			base := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"The scale tends to infinity",
				"Functionals exist on a large set")
			ultra, functionals := base[0], base[2]
			contexts := a.Unfolded(context, probe_limit.ProbeLimitContextDef)
			masks := a.Unfolded(mask, probe_limit.ProbeLimitOnDef)
			functionalSet := a.TermAs[Set[D]]("{i:D | tensor_functional(K(i), ν(i), p(i))}")
			contextSet := a.TermAs[Set[D]]("{i:D | cone_context_on(K(i), ν(i), «C»(i))}")
			large := a.Have(
				"The product tap is supplied wherever the functional and the fresh context are valid, a large set",
				"«free» ∈ U",
				By(
					ultra,
					functionals,
					contexts,
					pointwise,
					ultrafilter.UltraLargeOfTwo.At(U, functionalSet, contextSet, a.TermAs[Set[D]]("«free»"))))
			supplied := a.Have(
				"Pass the supplied tap to the limit",
				"probe_limit_supplied(U, K, ν, p, «C», «tap», «f»)",
				By(
					ultra,
					large,
					probe_limit.ProbeLimitPointwiseSupplied.At(
						U,
						K,
						ν,
						p,
						a.TermAs[Fun[D, ConeContext[A]]]("«C»"),
						a.TermAs[Fun[D, ConeProbe[A]]]("«tap»"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«f»"))))
			admissible := a.Have(
				"The constant target and product reading are admissible in the limit",
				"{i:D | abelian_group_on(Y) ∧ finite(Y.carrier)} ∈ U ∧ "+
					"probe_limit_argument(U, «C», λi:D. Y, λi:D. «I», «f»)",
				Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
				By(ultra, abelian, finite, argument, functionals, ultrafilter.UltraOnDef, set_basic.SubsetDef))
			a.Do(SplitConj(Case(
				"The supplied tap at depth zero witnesses tempering",
				Simp(Fwd(term_circuit.ProbeLimitTemperedDef)),
				By(width, admissible, supplied)), Case(
				"The pointwise comparison gives the limiting bound",
				Simp(Fwd(probe_limit.UltraBelowDef)),
				Derive(func(d *Argument) {
					d.FixAs[Real]("e")
					positive := d.Assume()
					strict := d.Have(
						"Every positive tolerance turns the comparison into a strict bound",
						"∀i:D. «after»(i) ≤ «before»(i) ⇒ «after»(i) < «before»(i) + e",
						Derive(func(r *Argument) {
							r.FixAs[D]("i")
							r.Show(
								"Add the tolerance on the right",
								ByArith(r.Assume(), positive))
						}))
					d.Show(
						"The strict bound holds wherever the functional, the fresh context and the mask are valid",
						By(
							ultra,
							functionals,
							contexts,
							masks,
							strict,
							comparison,
							ultrafilter.UltraLargeOfThree.At(
								U,
								functionalSet,
								contextSet,
								d.TermAs[Set[D]]("{i:D | probe_on(K(i), ν(i), Y, «I», M(i))}"),
								d.TermAs[Set[D]]("{i:D | «after»(i) < «before»(i) + e}"))))
				}))))
		}),
})}
