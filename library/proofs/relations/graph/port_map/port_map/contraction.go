package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

type contractionState = Fun[dart, Nat]

// PortContraction groups the original assignments by their values on the cut pairs.
var PortContraction = portContractionThm{family.Add(registry.ProofEntry{
	Name: "PortContraction",
	Key:  "prop_1343d0c42224f35a",
	Reading: "Cutting a selected set of port pairs and summing the signed contractions " +
		"over equal values on both sides recovers the original ordered contraction.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num). " +
			"∀C:set(prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_darts(V) ∖ port_open(V, σ)",
			"image(σ, C) = C",
		},
		Conclusion: "port_contract(V, σ, m, w, x) = " +
			"int_sum({z:prod(num, num) → num | " +
			"        z ∈ port_states(C, m) ∧ (∀d:prod(num, num). d ∈ C ⇒ z(d) = z(σ(d)))}, " +
			"    λz:(prod(num, num) → num). " +
			"        port_contract(V, " +
			"            λd:prod(num, num). COND(d ∈ C, d, σ(d)), " +
			"            m, " +
			"            w, " +
			"            λd:prod(num, num). COND(d ∈ C, z(d), x(d))))",
		Abbrev: Abbrev{
			{Name: "OriginalRule", Text: "λy:(prod(num, num) → num). ∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d))"},
			{Name: "OriginalStates", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), m) ∧ «OriginalRule»(y)}"},
			{Name: "BoundaryStates", Text: "{z:prod(num, num) → num | " +
				"    z ∈ port_states(C, m) ∧ (∀d:prod(num, num). d ∈ C ⇒ z(d) = z(σ(d)))}"},
			{Name: "Restriction", Text: "λy:(prod(num, num) → num). normalize_on(C, 0, y)"},
			{Name: "CutMap", Text: "λd:prod(num, num). COND(d ∈ C, d, σ(d))"},
			{Name: "CutBoundary", Text: "λz:(prod(num, num) → num). λd:prod(num, num). " +
				"    COND(d ∈ C, z(d), x(d))"},
			{Name: "CutRule", Text: "λy z:(prod(num, num) → num). ∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ y(d) = y(«CutMap»(d)) ∧ («CutMap»(d) = d ⇒ y(d) = «CutBoundary»(z, d))"},
			{Name: "CutStates", Text: "λz:(prod(num, num) → num). " +
				"    {y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ «CutRule»(y, z)}"},
			{Name: "Fibre", Text: "λz:(prod(num, num) → num). " +
				"    {y:prod(num, num) → num | y ∈ «OriginalStates» ∧ «Restriction»(y) = z}"},
			{Name: "Weight", Text: "λy:(prod(num, num) → num). " +
				"    int_product(V, λv:num. w(v, λi:num. COND(i < 4, y((v, i)), 0)))"},
			{Name: "CutTotal", Text: "λz:(prod(num, num) → num). " +
				"    port_contract(V, «CutMap», m, w, «CutBoundary»(z))"},
			{Name: "FibreTotal", Text: "λz:(prod(num, num) → num). int_sum(«Fibre»(z), «Weight»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		restrictState := ctx.Lemma(Statement{
			Binders:    "∀D C:set(prod(num, num)). ∀m:num. ∀y:(prod(num, num) → num).",
			Hypotheses: []string{"C ⊆ D", "y ∈ port_states(D, m)"},
			Conclusion: "normalize_on(C, 0, y) ∈ port_states(C, m)",
		}, func(a *Argument, D, C *Expr[Set[dart]], m *Expr[Nat],
			y *Arrow[dart, Nat], inside, state Fact) {
			coordinates := a.Simplified(state, Fwd(PortStatesDef), Fwd(indexed_functions.IndexedFunctionsDef))
			a.Show(
				"restriction retains the values on C and has zero elsewhere",
				Simp(Fwd(PortStatesDef), Fwd(functions.NormalizeOnDef), Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(inside, coordinates))
		})

		finiteStates := ctx.Lemma(Statement{
			Binders:    "∀D:set(prod(num, num)). ∀m:num.",
			Hypotheses: []string{"finite(D)"},
			Conclusion: "finite(port_states(D, m))",
		}, func(a *Argument, D *Expr[Set[dart]], m *Expr[Nat], finite Fact) {
			zero := a.TermAs[contractionState]("λd:prod(num, num). 0")
			values := a.TermAs[Fun2[dart, Nat, Bool]]("λd:prod(num, num). {i:num | i < m}")
			a.Show(
				"the states form a finite product of finite value sets",
				Simp(Fwd(PortStatesDef)),
				By(
					finite,
					indexed_functions.IndexedFunctionsFinite.At(D, zero, values),
					num_segment.FiniteBelowStrict.At(m)))
		})

		agreesOnCut := ctx.Lemma(Statement{
			Binders:    "∀C:set(prod(num, num)). ∀m:num. ∀y z:(prod(num, num) → num).",
			Hypotheses: []string{"z ∈ port_states(C, m)"},
			Conclusion: "normalize_on(C, 0, y) = z ⇔ (∀d:prod(num, num). d ∈ C ⇒ y(d) = z(d))",
		}, func(a *Argument, C *Expr[Set[dart]], m *Expr[Nat],
			y, z *Arrow[dart, Nat], state Fact) {
			zero := a.TermAs[Nat]("0")
			defaults := a.TermAs[contractionState]("λd:prod(num, num). 0")
			values := a.TermAs[Fun2[dart, Nat, Bool]]("λd:prod(num, num). {i:num | i < m}")
			normalized := a.Have(
				"the cut state already has zero off C",
				"normalize_on(C, 0, z) = z",
				Simp(Fwd(functions.NormalizeOnDef)),
				Funext(),
				Derive(func(b *Argument) {
					d := b.FixAs[dart]("d")
					b.Show(
						"normalization leaves each coordinate of z unchanged",
						By(
							state,
							PortStatesDef.At(C, m),
							indexed_functions.IndexedFunctionsInactive.At(C, defaults, values, d, z)))
				}))
			a.Show(
				"two restrictions agree exactly when their values on C agree",
				By(Normalized, normalized, functions.NormalizeOnEqIff.At(C, zero, y, z)))
		})

		cutConstraints := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀x:(prod(num, num) → num). " +
				"∀C:set(prod(num, num)). " +
				"∀y z:(prod(num, num) → num).",
			Hypotheses: []string{
				"C ⊆ port_darts(V) ∖ port_open(V, σ)",
				"image(σ, C) = C",
				"∀d:prod(num, num). d ∈ C ⇒ z(d) = z(σ(d))",
			},
			Conclusion: "«CutRule»(y, z) ⇔ «OriginalRule»(y) ∧ (∀d:prod(num, num). d ∈ C ⇒ y(d) = z(d))",
		}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart],
			x *Arrow[dart, Nat], C *Expr[Set[dart]],
			y, z *Arrow[dart, Nat], internal, closed, pairedValues Fact) {
			a.Iff()
			a.Forward(
				"recover the original pair conditions and the prescribed cut values",
				func(b *Argument, onCut Fact) {
					matches := b.Have(
						"each selected dart is fixed after the cut and takes its boundary value",
						"∀d:prod(num, num). d ∈ C ⇒ y(d) = z(d)",
						Derive(func(c *Argument) {
							d := c.FixAs[dart]()
							selected := c.Assume()
							c.Show(
								"the cut boundary condition at d gives its value",
								BySets(onCut.At(d), selected, internal))
						}))
					original := b.Have(
						"old boundary values and equality on old pairs hold at every dart",
						"«OriginalRule»(y)",
						Derive(func(c *Argument) {
							d := c.FixAs[dart]("d")
							isDart := c.Assume()
							selected := c.Assuming(
								c.TermAs[Bool]("d ∈ C"),
								"outside C, the cut keeps the old pairing and boundary value at d",
								Given(func(b *Argument, uncut Fact) {
									b.Show(
										"the cut rule at d reduces to the original rule",
										By(uncut, isDart, onCut.At(d)))
								}))
							paired := c.TermAs[dart]("σ(d)")
							inCut := c.Have(
								"the paired dart is also selected",
								"σ(d) ∈ C",
								By(Normalized, selected, closed, set_image.FunInImage.At(σ, C, d)))
							moved := c.Have(
								"a selected dart was paired before the cut",
								"σ(d) ≠ d",
								BySets(selected, internal, PortOpenDef.At(V, σ)))
							c.Show(
								"agreement with z identifies the two values on the old pair",
								By(Normalized, selected, inCut, moved, matches.At(d), matches.At(paired), pairedValues.At(d)))
						}))
					b.Show(
						"the same full assignment meets both requirements",
						By(original, matches))
				})
			a.Backward(
				"the original constraints and the cut values imply the cut rules",
				func(b *Argument, assignment Fact) {
					parts := b.Conjuncts(
						assignment,
						"the original port constraints",
						"agreement with z on C")
					original, cutAgreement := parts[0], parts[1]
					d := b.FixAs[dart]("d")
					isDart := b.Assume()
					b.Cases(b.TermAs[Bool]("d ∈ C"))
					b.When(
						"a newly fixed dart has its prescribed value",
						func(b *Argument, selected Fact) {
							b.Show(
								"the cut port rule at d reads its boundary agreement",
								By(selected, cutAgreement.At(d)))
						})
					b.Otherwise(
						"the old pair and old boundary data are retained at d",
						func(b *Argument, uncut Fact) {
							b.Show(
								"the cut rule reduces to the original rule at an uncut dart",
								By(uncut, isDart, original.At(d)))
						})
				})
		})

		exactFibre := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀m:num. " +
				"∀x:(prod(num, num) → num). " +
				"∀C:set(prod(num, num)). " +
				"∀z:(prod(num, num) → num).",
			Hypotheses: []string{
				"C ⊆ port_darts(V) ∖ port_open(V, σ)",
				"image(σ, C) = C",
				"z ∈ «BoundaryStates»",
			},
			Conclusion: "«CutStates»(z) = «Fibre»(z)",
		}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], m *Expr[Nat],
			x *Arrow[dart, Nat], C *Expr[Set[dart]],
			z *Arrow[dart, Nat], internal, closed, compatible Fact) {
			a.Do(Simp(Fwd(set_basic.Extension)))
			y := a.FixAs[contractionState]("y")
			a.Show(
				"membership on either side gives the same full-state conditions and the same restriction",
				By(internal, closed, compatible, At(cutConstraints, V, σ, x, C, y, z), At(agreesOnCut, C, m, y, z)))
		})

		restrictionImage := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀m:num. " +
				"∀x:(prod(num, num) → num). " +
				"∀C:set(prod(num, num)).",
			Hypotheses: []string{"C ⊆ port_darts(V)", "image(σ, C) = C"},
			Conclusion: "image(«Restriction», «OriginalStates») ⊆ «BoundaryStates»",
		}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], m *Expr[Nat],
			x *Arrow[dart, Nat], C *Expr[Set[dart]], inside, closed Fact) {
			a.Do(Simp(Fwd(set_image.ImageSubsetIff)))
			y := a.FixAs[contractionState]("y")
			assignment := a.Assume()
			pairedValues := a.Have(
				"restriction preserves equality on each selected pair",
				"∀d:prod(num, num). d ∈ C ⇒ normalize_on(C, 0, y, d) = normalize_on(C, 0, y, σ(d))",
				Derive(func(b *Argument) {
					d := b.FixAs[dart]("d")
					selected := b.Assume()
					paired := b.TermAs[dart]("σ(d)")
					inCut := b.Have(
						"the second end of the pair is also selected",
						"σ(d) ∈ C",
						By(Normalized, selected, closed, set_image.FunInImage.At(σ, C, d)))
					oldValue := b.Have(
						"the full assignment agrees on the pair",
						"y(d) = y(σ(d))",
						BySets(inside, selected, assignment))
					zero := b.TermAs[Nat]("0")
					b.Show(
						"restriction retains both values",
						By(
							Normalized,
							selected,
							inCut,
							oldValue,
							functions.NormalizeOnIn.At(C, zero, y, d),
							functions.NormalizeOnIn.At(C, zero, y, paired)))
				}))
			darts := a.TermAs[Set[dart]]("port_darts(V)")
			a.Show(
				"the restriction is a state on C with equal values on paired darts",
				By(inside, assignment, pairedValues, At(restrictState, darts, C, m, y)))
		})

		finiteOriginal := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀m:num. ∀x:(prod(num, num) → num).",
			Hypotheses: []string{"finite(V)"},
			Conclusion: "finite(«OriginalStates»)",
		}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart], m *Expr[Nat],
			x *Arrow[dart, Nat], finiteVertices Fact) {
			finiteDarts := a.Have(
				"there are four darts per vertex",
				"finite(port_darts(V))",
				Simp(Fwd(PortDartsDef)),
				By(
					finiteVertices,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4")),
					finite_set.FiniteProduct.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}"))))
			darts := a.TermAs[Set[dart]]("port_darts(V)")
			states := a.TermAs[Set[contractionState]]("port_states(port_darts(V), m)")
			valid := a.TermAs[Set[contractionState]]("«OriginalRule»")
			a.Show(
				"imposing the port constraints preserves finiteness",
				By(finiteDarts, At(finiteStates, darts, m), finite_set.FiniteRestrict.At(states, valid)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[dart, dart],
			m *Expr[Nat],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[dart, Nat],
			C *Expr[Set[dart]],
			portMap, internal, closed Fact,
		) {
			originalStates := a.TermAs[Set[contractionState]]("«OriginalStates»")
			boundaryStates := a.TermAs[Set[contractionState]]("«BoundaryStates»")
			restriction := a.TermAs[Fun[contractionState, contractionState]]("«Restriction»")
			weight := a.TermAs[Fun[contractionState, Int]]("«Weight»")
			integerAddition := a.TermAs[Op[Int]]("int_add")
			finite := a.Have(
				"there are finitely many original assignments",
				"finite(«OriginalStates»)",
				By(portMap, PortMapOnDef.At(V, σ), At(finiteOriginal, V, σ, m, x)))
			covered := a.Have(
				"every original assignment restricts to a compatible cut state",
				"image(«Restriction», «OriginalStates») ⊆ «BoundaryStates»",
				BySets(internal, closed, At(restrictionImage, V, σ, m, x, C)))
			atBoundary := a.Have(
				"a cut contraction is the sum of the original weights over its fibre",
				"∀z:(prod(num, num) → num). z ∈ «BoundaryStates» ⇒ «FibreTotal»(z) = «CutTotal»(z)",
				Derive(func(b *Argument) {
					z := b.FixAs[contractionState]("z")
					compatible := b.Assume()
					indices := b.Have(
						"the cut assignments are exactly the assignments restricting to z",
						"«CutStates»(z) = «Fibre»(z)",
						By(internal, closed, compatible, At(exactFibre, V, σ, m, x, C, z)))
					b.Show(
						"both sums use the same vertex product on these assignments",
						indices.RwRev(),
						Unfold(PortContractDef))
				}))
			a.Show(
				"group the original sum by its cut boundary values",
				CalcEq(
					Leg(
						a.TermAs[Int]("int_sum(«OriginalStates», «Weight»)"),
						"the original contraction sums the weights of its valid assignments",
						Unfold(PortContractDef)),
					Leg(
						a.TermAs[Int]("int_sum(«BoundaryStates», «FibreTotal»)"),
						"regroup the sum over the fibres of restriction",
						Unfold(int_sum.IntSumDef),
						By(
							finite,
							covered,
							int_ring.MonoidalAdd,
							monoidal.Regroup.At(integerAddition, restriction, weight, originalStates, boundaryStates))),
					FinalLeg(
						"replace each fibre total by the cut contraction at that boundary value",
						Derive(func(b *Argument) {
							pointwise := b.Unfolded(atBoundary, int_sum.IntSumDef)
							b.Show(
								"the two outer sums agree at each compatible boundary value",
								Unfold(int_sum.IntSumDef),
								By(
									pointwise,
									int_ring.MonoidalAdd,
									monoidal.Congruence.At(integerAddition, boundaryStates,
										b.TermAs[Fun[contractionState, Int]](
											"λz:(prod(num, num) → num). iterated_op(int_add, «Fibre»(z), «Weight»)"),
										b.TermAs[Fun[contractionState, Int]]("«CutTotal»"))))
						}))))
		})
	}),
})}
