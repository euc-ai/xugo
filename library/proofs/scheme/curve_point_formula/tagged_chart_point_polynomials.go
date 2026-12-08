package curve_point_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// TaggedChartPointPolynomials gives the polynomial systems and both chart
// ideals for any fixed signature of affine and constant point labels: each
// label's data, a constant candidate's or an affine branch's, is moved onto
// common parameter slots (the section below), where one finite system tests
// every label and the point at each label reads only those slots.
var TaggedChartPointPolynomials = taggedChartPointPolynomialsThm{family.Add(registry.ProofEntry{
	Name: "TaggedChartPointPolynomials",
	Key:  "prop_f14b3ab8a098cf34",
	Build: family.Sections(
		Statement{Abbrev: Abbrev{
			{Name: "Dlocal", Text: "λb:B. COND(«constant»(θ(b)), ∅, D(«flag»(θ(b))))"},
			{Name: "lp", Text: "λρ:(num → A). λb:B. " +
				"    («span»(«C0», «h0»(b), «J0»(b), ρ), «span»(«C1», «h1»(b), «J1»(b), ρ))"},
			{Name: "globalP", Text: "λρ:(num → A). λb:B. " +
				"    («span»(«C0», «global0»(b), «J0»(b), ρ), «span»(«C1», «global1»(b), «J1»(b), ρ))"},
		},
			Binders: "∀L:field_on(A). " +
				"∀k U V W E:set(A). " +
				"∀t:A. " +
				"∀slot:(A → num). " +
				"∀i:num. " +
				"∀I:set(B). " +
				"∀T S:set(num). " +
				"∀j:(B → num → num). " +
				"∀X:set(prod(set(A), set(A))). " +
				"∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"∀D:(bool → set((num → num) → A)). " +
				"∀M:set(A). " +
				"∀N:(bool → set(A)). " +
				"∀H:(A → (num → num) → A). " +
				"∀G:(bool → A → (num → num) → A). " +
				"∀c:((num → num) → A). " +
				"∀d:(bool → (num → num) → A). " +
				"∀Q₀ Q₁:(prod(set(A), set(A)) → set(A)). " +
				"∀q₀ q₁:(prod(set(A), set(A)) → A).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"finite(I)",
				"∀b:B. b ∈ I ⇒ ∀z:num. z ∈ T ⇒ j(b, z) ∈ S",
				"∀b:B. b ∈ I ⇒ «pt»(θ(b)) ∈ X",
				"∀P:prod(set(A), set(A)). P ∈ X ⇒ «closed»(P)",
				"affine_branch_presentation(L, k, t, U, V, W, E, slot, i, T, D, M, N, H, G, c, d)",
				"∀P:prod(set(A), set(A)). " +
					"    P ∈ X ⇒ " +
					"    finite(Q₀(P)) ∧ " +
					"    finite(Q₁(P)) ∧ " +
					"    (∀z:A. z ∈ Q₀(P) ⇒ «con»(«C0», z) ∈ polynomial_algebra(«C0», T)) ∧ " +
					"    (∀z:A. z ∈ Q₁(P) ⇒ «con»(«C1», z) ∈ polynomial_algebra(«C1», T)) ∧ " +
					"    «con»(«K», q₀(P)) ∈ polynomial_algebra(«K», T) ∧ " +
					"    «con»(«K», q₁(P)) ∈ polynomial_algebra(«K», T) ∧ " +
					"    (∀ρ:(num → A). " +
					"        fst(P) = «span»(«C0», «con»(«C0»), Q₀(P), ρ) ∧ " +
					"        snd(P) = «span»(«C1», «con»(«C1»), Q₁(P), ρ) ∧ " +
					"        L.sub(t, «val»(ρ, «con»(«K», q₀(P)))) ∈ fst(P) ∧ " +
					"        L.sub(L.inv(t), «val»(ρ, «con»(«K», q₁(P)))) ∈ snd(P))",
			},
			Conclusion: "∃Z:set((num → num) → A). " +
				"    finite(Z) ∧ " +
				"    Z ⊆ polynomial_algebra(«K», S) ∧ " +
				"    (∀b:B. b ∈ I ⇒ finite(«J0»(b)) ∧ finite(«J1»(b))) ∧ " +
				"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ «J0»(b) ⇒ «global0»(b, z) ∈ polynomial_algebra(«C0», S)) ∧ " +
				"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ «J1»(b) ⇒ «global1»(b, z) ∈ polynomial_algebra(«C1», S)) ∧ " +
				"    (∀b:B. " +
				"        b ∈ I ⇒ «gc»(b) ∈ polynomial_algebra(«K», S) ∧ «gd»(b) ∈ polynomial_algebra(«K», S)) ∧ " +
				"    (∀ρ:(num → A). «total»(ρ) ⇒ («van»(Z, ρ) ⇔ «legal»(θ, ρ))) ∧ " +
				"    (∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ b ∈ I ⇒ «globalP»(ρ, b) = «labelPoint»(θ, ρ, b)) ∧ " +
				"    (∀ρ:(num → A). ∀b:B. " +
				"        «total»(ρ) ∧ «van»(Z, ρ) ∧ b ∈ I ⇒ " +
				"        «factors»(«globalP»(ρ, b), «val»(ρ, «gc»(b)), «val»(ρ, «gd»(b)))) ∧ " +
				"    (∀ρ τ:(num → A). «total»(ρ) ∧ «agree»(ρ, τ) ⇒ («van»(Z, ρ) ⇔ «van»(Z, τ))) ∧ " +
				"    (∀ρ τ:(num → A). ∀b:B. " +
				"        «total»(ρ) ∧ «agree»(ρ, τ) ∧ b ∈ I ⇒ «globalP»(ρ, b) = «globalP»(τ, b))",
		},
		func(ctx *Script, headline string) *GoalStackNode {
			// The local chart generators, residues and equations of finitely many labels, moved
			// onto the global slots their coordinates are addressed to.
			reindexed := ctx.Lemma(
				Statement{Abbrev: Abbrev{
					{Name: "moved0", Text: "λb:B. λz:A. «mv»(«C0», b, H(b, z))"},
					{Name: "span0", Text: "λρ:(num → A). λb:B. λh:(A → (num → num) → A). " +
						"    ideal_span(«C0», image(λz:A. polynomial_value(«C0», h(z), ρ), M(b)))"},
					{Name: "moved1", Text: "λb:B. λz:A. «mv»(«C1», b, G(b, z))"},
					{Name: "span1", Text: "λρ:(num → A). λb:B. λh:(A → (num → num) → A). " +
						"    ideal_span(«C1», image(λz:A. polynomial_value(«C1», h(z), ρ), N(b)))"},
					{Name: "localPoint", Text: "λρ:(num → A). λb:B. («span0»(ρ, b, H(b)), «span1»(ρ, b, G(b)))"},
					{Name: "globalPoint", Text: "λρ:(num → A). λb:B. " +
						"    («span0»(ρ, b, «moved0»(b)), «span1»(ρ, b, «moved1»(b)))"},
					{Name: "movedC", Text: "λb:B. «mv»(«K», b, c(b))"},
					{Name: "movedD", Text: "λb:B. «mv»(«K», b, d(b))"},
					{Name: "localCondition", Text: "λρ:(num → A). λb:B. " +
						"    «factors»(«localPoint»(ρ, b), " +
						"        polynomial_value(«K», c(b), ρ), " +
						"        polynomial_value(«K», d(b), ρ))"},
					{Name: "globalCondition", Text: "λρ:(num → A). λb:B. " +
						"    «factors»(«globalPoint»(ρ, b), " +
						"        polynomial_value(«K», «movedC»(b), ρ), " +
						"        polynomial_value(«K», «movedD»(b), ρ))"},
				},
					Binders: "∀L:field_on(A). " +
						"∀k U V W:set(A). " +
						"∀t:A. " +
						"∀B₀:set(B). " +
						"∀T S:set(num). " +
						"∀j:(B → num → num). " +
						"∀M N:(B → set(A)). " +
						"∀D:(B → set((num → num) → A)). " +
						"∀H G:(B → A → (num → num) → A). " +
						"∀c d:(B → (num → num) → A).",
					Hypotheses: []string{
						"subfield(L, k)",
						"subring(field_ring(L), U)",
						"subring(field_ring(L), V)",
						"k ⊆ U",
						"k ⊆ V",
						"finite(B₀)",
						"∀b:B. b ∈ B₀ ⇒ ∀i:num. i ∈ T ⇒ j(b, i) ∈ S",
						"∀b:B. b ∈ B₀ ⇒ finite(D(b))",
						"∀b:B. b ∈ B₀ ⇒ D(b) ⊆ polynomial_algebra(«K», T)",
						"∀b:B. ∀z:A. b ∈ B₀ ∧ z ∈ M(b) ⇒ H(b, z) ∈ polynomial_algebra(«C0», T)",
						"∀b:B. ∀z:A. b ∈ B₀ ∧ z ∈ N(b) ⇒ G(b, z) ∈ polynomial_algebra(«C1», T)",
						"∀b:B. b ∈ B₀ ⇒ c(b) ∈ polynomial_algebra(«K», T) ∧ d(b) ∈ polynomial_algebra(«K», T)",
						"∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ b ∈ B₀ ∧ «van»(D(b), ρ) ⇒ «localCondition»(ρ, b)",
					},
					Conclusion: "∃Z:set((num → num) → A). " +
						"    finite(Z) ∧ " +
						"    Z ⊆ polynomial_algebra(«K», S) ∧ " +
						"    (∀b:B. ∀z:A. b ∈ B₀ ∧ z ∈ M(b) ⇒ «moved0»(b, z) ∈ polynomial_algebra(«C0», S)) ∧ " +
						"    (∀b:B. ∀z:A. b ∈ B₀ ∧ z ∈ N(b) ⇒ «moved1»(b, z) ∈ polynomial_algebra(«C1», S)) ∧ " +
						"    (∀b:B. " +
						"        b ∈ B₀ ⇒ " +
						"        «movedC»(b) ∈ polynomial_algebra(«K», S) ∧ «movedD»(b) ∈ polynomial_algebra(«K», S)) ∧ " +
						"    (∀ρ:(num → A). «total»(ρ) ⇒ («van»(Z, ρ) ⇔ ∀b:B. b ∈ B₀ ⇒ «van»(D(b), «row»(ρ, b)))) ∧ " +
						"    (∀ρ:(num → A). ∀b:B. " +
						"        «total»(ρ) ∧ b ∈ B₀ ⇒ «globalPoint»(ρ, b) = «localPoint»(«row»(ρ, b), b)) ∧ " +
						"    (∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ «van»(Z, ρ) ∧ b ∈ B₀ ⇒ «globalCondition»(ρ, b)) ∧ " +
						"    (∀ρ τ:(num → A). «total»(ρ) ∧ «agree»(ρ, τ) ⇒ («van»(Z, ρ) ⇔ «van»(Z, τ))) ∧ " +
						"    (∀ρ τ:(num → A). ∀b:B. " +
						"        «total»(ρ) ∧ «agree»(ρ, τ) ∧ b ∈ B₀ ⇒ «globalPoint»(ρ, b) = «globalPoint»(τ, b))",
				}, func(
					a *Argument,
					L field.FieldFact[on.L],
					k, U, V, W *Expr[Set[A]],
					t *Expr[A],
					B0 *Expr[Set[B]],
					T, S *Expr[Set[Nat]],
					j *Expr[Fun[B, Fun[Nat, Nat]]],
					M, N *Expr[Fun[B, Set[A]]],
					D *Expr[Fun[B, Set[pointParameterPolynomial]]],
					H, G *Expr[Fun[B, Fun[A, pointParameterPolynomial]]],
					c, d *Expr[Fun[B, pointParameterPolynomial]],
					given Fact,
				) {
					h := a.Conjuncts(
						given,
						"the constants form a subfield",
						"the first chart is a subring",
						"the second chart is a subring",
						"constants lie in the first chart",
						"constants lie in the second chart",
						"the label set is finite",
						"the local coordinates map into the global slots",
						"each local equation set is finite",
						"the local equations are scalar parameter polynomials",
						"the first chart generators are parameter polynomials",
						"the second chart generators are parameter polynomials",
						"both residues are scalar parameter polynomials",
						"the local parameters passing the equations give a closed point and coordinate residues")
					LL := a.TermAs[field.FieldOps[A]]("L")
					R := a.TermAs[RingOps[A]]("field_ring(L)")
					K := a.TermAs[RingOps[A]]("«K»")
					C0 := a.TermAs[RingOps[A]]("«C0»")
					C1 := a.TermAs[RingOps[A]]("«C1»")
					ringK := a.Have(
						"the constant ring is commutative",
						"comm_ring_on(«K»)",
						By(
							L,
							h[0],
							field.SubfieldSubring.At(LL, k),
							field.RingOn.Read(L),
							comm_ring.SubringRingOn.At(R, k)))
					ringU := a.Have(
						"the first chart is a commutative ring",
						"comm_ring_on(«C0»)",
						By(field.RingOn.Read(L), h[1], comm_ring.SubringRingOn.At(R, U)))
					ringV := a.Have(
						"the second chart is a commutative ring",
						"comm_ring_on(«C1»)",
						By(field.RingOn.Read(L), h[2], comm_ring.SubringRingOn.At(R, V)))
					raw := a.Simplified(GroupPremises(
						ringK, h[5], h[6], h[7], h[8], pe.ReindexedPolynomialSystems.At(K, B0, T, S, j, D)))
					Z, data := a.UnpackAs[Set[pointParameterPolynomial]](raw, "Z")
					eqs := a.Conjuncts(
						data,
						"there are finitely many global scalar equations",
						"their variables belong to the global slots",
						"their simultaneous vanishing is the simultaneous vanishing in every local block")
					gen0 := a.Conjuncts(
						GroupPremises(ringU, h[6], h[9], pe.ReindexedGeneratorIdeal.At(C0, B0, T, S, j, M, H)),
						"the first chart generators are global polynomials",
						"their specialized ideal is the local first chart ideal",
						"their ideal only reads the global slots")
					gen1 := a.Conjuncts(
						GroupPremises(ringV, h[6], h[10], pe.ReindexedGeneratorIdeal.At(C1, B0, T, S, j, N, G)),
						"the second chart generators are global polynomials",
						"their specialized ideal is the local second chart ideal",
						"their ideal only reads the global slots")
					scalars := a.Have(
						"the two moved residues belong to the global scalar algebra and keep their local values",
						Statement{
							Binders: "∀b:B.",
							Hypotheses: []string{
								"b ∈ B₀",
							},
							Conclusion: "«movedC»(b) ∈ polynomial_algebra(«K», S) ∧ " +
								"«movedD»(b) ∈ polynomial_algebra(«K», S) ∧ " +
								"(∀ρ:(num → A). " +
								"    «total»(ρ) ⇒ " +
								"    polynomial_value(«K», «movedC»(b), ρ) = polynomial_value(«K», c(b), «row»(ρ, b)) ∧ " +
								"    polynomial_value(«K», «movedD»(b), ρ) = polynomial_value(«K», d(b), «row»(ρ, b)))",
						},
						Derive(func(z *Argument) {
							b := z.FixAs[B]("b")
							active := z.Assume()
							jb := z.TermAs[Fun[Nat, Nat]]("j(b)")
							local := z.Conjuncts(
								GroupPremises(active, h[11].At(b)),
								"the local first residue is polynomial",
								"the local second residue is polynomial")
							slots := z.Simplified(GroupPremises(active, h[6].At(b)))
							cLaw := z.Conjuncts(
								GroupPremises(
									ringK,
									slots,
									local[0],
									pe.RenameParameters.At(K, T, S, jb, z.TermAs[pointParameterPolynomial]("c(b)"))),
								"the moved first residue is polynomial",
								"its value reads the first local residue")
							dLaw := z.Conjuncts(
								GroupPremises(
									ringK,
									slots,
									local[1],
									pe.RenameParameters.At(K, T, S, jb, z.TermAs[pointParameterPolynomial]("d(b)"))),
								"the moved second residue is polynomial",
								"its value reads the second local residue")
							z.Show(
								"collect both coefficient and evaluation statements",
								By(cLaw[0], cLaw[1], dLaw[0], dLaw[1]))
						}))
					pol := a.Have(
						"the two residues are global scalar polynomials",
						Statement{
							Binders: "∀b:B.",
							Hypotheses: []string{
								"b ∈ B₀",
							},
							Conclusion: "«movedC»(b) ∈ polynomial_algebra(«K», S) ∧ «movedD»(b) ∈ polynomial_algebra(«K», S)",
						},
						a.ForEach(func(b *Expr[B]) Action { return By(scalars.At(b)) }))
					charts := a.Have(
						"an everywhere scalar-valued tuple takes its values in each chart ring",
						"∀ρ:(num → A). «total»(ρ) ⇒ (∀i:num. ρ(i) ∈ «C0».carrier) ∧ (∀i:num. ρ(i) ∈ «C1».carrier)",
						Derive(func(z *Argument) {
							z.FixAs[Fun[Nat, A]]("ρ")
							legal := z.Assume()
							z.Show(
								"include all constant values in both charts",
								BySets(legal, h[3], h[4]))
						}))
					localPoints := a.Have(
						"the two global chart ideals recover exactly the closed-point pair at the local coordinates",
						"∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ b ∈ B₀ ⇒ «globalPoint»(ρ, b) = «localPoint»(«row»(ρ, b), b)",
						Derive(func(z *Argument) {
							rho := z.FixAs[Fun[Nat, A]]("ρ")
							b := z.FixAs[B]("b")
							active := z.Conjuncts(
								z.Assume(),
								"the parameters lie in the constant field",
								"the label is active")
							inside := z.Conjuncts(
								GroupPremises(active[0], charts.At(rho)),
								"the tuple lies in the first chart",
								"the tuple lies in the second chart")
							z.Show(
								"pair the specialized generator ideals",
								By(active[1], inside[0], inside[1], gen0[1].At(b, rho), gen1[1].At(b, rho)))
						}))
					valid := a.Have(
						"a global solution yields the required closed point and linear factors at each label",
						"∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ «van»(Z, ρ) ∧ b ∈ B₀ ⇒ «globalCondition»(ρ, b)",
						Derive(func(z *Argument) {
							rho := z.FixAs[Fun[Nat, A]]("ρ")
							b := z.FixAs[B]("b")
							active := z.Conjuncts(
								z.Assume(),
								"the parameters lie in the constant field",
								"they solve the global equations",
								"the label belongs to the signature")
							row := z.TermAs[Fun[Nat, A]]("«row»(ρ, b)")
							total := z.Have(
								"the addressed local row is scalar-valued",
								"«total»(«row»(ρ, b))",
								Derive(func(y *Argument) {
									y.FixAs[Nat]("i")
									y.Show(
										"read the parameter at its global address",
										By(active[0].At(y.TermAs[Nat]("j(b, i)"))))
								}))
							all := z.Have(
								"every block solves its local equations",
								"∀b:B. b ∈ B₀ ⇒ «van»(D(b), «row»(ρ, b))",
								By(active[0], active[1], eqs[2].At(rho)))
							rawPoint := z.Have(
								"the local point has the claimed chart residues",
								"«localCondition»(«row»(ρ, b), b)",
								By(total, active[2], all.At(b), h[12].At(row, b)))
							rs := z.Conjuncts(
								GroupPremises(active[2], scalars.At(b)),
								"the first residue is a polynomial",
								"the second residue is a polynomial",
								"both scalar values are the local ones")
							z.Show(
								"transfer the point and both coordinate factors to the global data",
								By(rawPoint, active[0], active[2], localPoints.At(rho, b), rs[2].At(rho)))
						}))
					localEq := a.Have(
						"the global equations read only the declared global slots",
						"∀ρ τ:(num → A). «total»(ρ) ∧ «agree»(ρ, τ) ⇒ («van»(Z, ρ) ⇔ «van»(Z, τ))",
						Derive(func(z *Argument) {
							rho := z.FixAs[Fun[Nat, A]]("ρ")
							tau := z.FixAs[Fun[Nat, A]]("τ")
							active := z.Conjuncts(
								z.Assume(),
								"the first tuple lies in the constants",
								"both tuples agree on global slots")
							ok := z.Have(
								"the tuples have common constant values on the slots",
								"∀i:num. i ∈ S ⇒ ρ(i) ∈ «K».carrier ∧ ρ(i) = τ(i)",
								z.ForEach(func(i *Expr[Nat]) Action { return By(active[0].At(i), active[1].At(i)) }))
							equal := z.Have(
								"each global equation takes the same value",
								"∀p:((num → num) → A). p ∈ Z ⇒ polynomial_value(«K», p, ρ) = polynomial_value(«K», p, τ)",
								Derive(func(y *Argument) {
									p := y.FixAs[pointParameterPolynomial]("p")
									mem := y.Assume()
									over := y.Have(
										"the equation is a polynomial in the stated variables",
										"p ∈ polynomial_algebra(«K», S)",
										BySets(eqs[1], mem))
									y.Show(
										"evaluate it on the common coordinates",
										By(ringK, over, ok, pe.ParameterEvaluationOnSlots.At(K, S, p, rho, tau)))
								}))
							z.Show(
								"both tuples solve the same equations",
								By(equal))
						}))
					pointEq := a.Have(
						"the point read at each label depends only on the declared global slots",
						Statement{
							Binders: "∀ρ τ:(num → A). ∀b:B.",
							Hypotheses: []string{
								"«total»(ρ)",
								"«agree»(ρ, τ)",
								"b ∈ B₀",
							},
							Conclusion: "«globalPoint»(ρ, b) = «globalPoint»(τ, b)",
						},
						Derive(func(z *Argument) {
							rho := z.FixAs[Fun[Nat, A]]("ρ")
							tau := z.FixAs[Fun[Nat, A]]("τ")
							b := z.FixAs[B]("b")
							active := z.Conjuncts(
								z.Assume(),
								"the first tuple lies in the constants",
								"the tuples agree on the global slots",
								"the label is active")
							inside := z.Conjuncts(
								GroupPremises(active[0], charts.At(rho)),
								"the first chart contains the tuple",
								"the second chart contains the tuple")
							agree0 := z.Have(
								"the tuples have common first chart values on the slots",
								"∀i:num. i ∈ S ⇒ ρ(i) ∈ «C0».carrier ∧ ρ(i) = τ(i)",
								z.ForEach(func(i *Expr[Nat]) Action { return By(inside[0].At(i), active[1].At(i)) }))
							agree1 := z.Have(
								"the tuples have common second chart values on the slots",
								"∀i:num. i ∈ S ⇒ ρ(i) ∈ «C1».carrier ∧ ρ(i) = τ(i)",
								z.ForEach(func(i *Expr[Nat]) Action { return By(inside[1].At(i), active[1].At(i)) }))
							z.Show(
								"pair the two ideal equalities",
								By(active[2], agree0, agree1, gen0[2].At(b, rho, tau), gen1[2].At(b, rho, tau)))
						}))
					a.Take(Z)
					a.Show(
						"use the common finite system with the reindexed point data",
						By(eqs[0], eqs[1], gen0[0], gen1[0], pol, eqs[2], localPoints, valid, localEq, pointEq))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				L field.FieldFact[on.L],
				k, U, V, W, E *Expr[Set[A]],
				t *Expr[A],
				slot *Expr[Fun[A, Nat]],
				i *Expr[Nat],
				I *Expr[Set[B]],
				T, S *Expr[Set[Nat]],
				j *Expr[Fun[B, Fun[Nat, Nat]]],
				X *Expr[Set[Prod[Set[A], Set[A]]]],
				θ *Expr[Fun[B, Prod[Bool, Prod[Bool, Prod[Set[A], Set[A]]]]]],
				D *Expr[Fun[Bool, Set[pointParameterPolynomial]]],
				M *Expr[Set[A]],
				N *Expr[Fun[Bool, Set[A]]],
				H *Expr[Fun[A, pointParameterPolynomial]],
				G *Expr[Fun[Bool, Fun[A, pointParameterPolynomial]]],
				c *Expr[pointParameterPolynomial],
				d *Expr[Fun[Bool, pointParameterPolynomial]],
				Q0, Q1 *Expr[Fun[Prod[Set[A], Set[A]], Set[A]]],
				q0, q1 *Expr[Fun[Prod[Set[A], Set[A]], A]],
				given Fact,
			) {
				type poly = pointParameterPolynomial
				type point = Prod[Set[A], Set[A]]
				h := a.Conjuncts(
					given,
					"the datum is a curve over the line",
					"the label set is finite",
					"the addresses of the active slots lie in the global slots",
					"each constant candidate named by a tag is available",
					"the constant candidates are closed points",
					"the two affine branches present the closed points of the first chart",
					"constant candidates have polynomial chart models independent of the parameters")
				presentation := a.Conjuncts(
					a.Unfolded(h[5], AffineBranchPresentationDef),
					"the first family is finite",
					"its generators are first-chart polynomials",
					"the residue of t is a scalar polynomial",
					"each branch has polynomial equations, generators and residues and realizes its points")
				branch := func(z *Argument, f *Expr[Bool]) []Fact {
					return z.Conjuncts(
						presentation[3].At(f),
						"the branch equations are finite",
						"they are local scalar polynomials",
						"the second family is finite",
						"its generators are second-chart polynomials",
						"the residue of t⁻¹ is a scalar polynomial",
						"a solution gives an affine point on its branch holding both differences")
				}
				LL := a.TermAs[field.FieldOps[A]]("L")
				lines := a.Have(
					"the two affine charts contain the common subfield of constants",
					"subfield(L, k) ∧ subring(field_ring(L), U) ∧ subring(field_ring(L), V) ∧ k ⊆ U ∧ k ⊆ V",
					BySets(h[0], algebraic_curve.CurveOverItsLine.Read(L).At(k, U, V, W, t)))
				lr := a.Conjuncts(
					lines,
					"the constants are a subfield",
					"the first chart is a subring",
					"the second chart is a subring",
					"the first chart contains the constants",
					"the second chart contains the constants")
				empty := a.Have(
					"the equation system for a constant label is finite",
					"finite(∅⟨A:(num → num) → A⟩)",
					By(finite_set.FiniteRules))
				emptySub := a.Have(
					"the constant label has no equations outside the local algebra",
					"∅ ⊆ polynomial_algebra(«K», T)",
					BySets())
				active := a.Have(
					"each active tag has finite polynomial equations, "+
						"two finite generator families and polynomial residues",
					Statement{
						Binders: "∀b:B.",
						Hypotheses: []string{
							"b ∈ I",
						},
						Conclusion: "finite(«Dlocal»(b)) ∧ " +
							"«Dlocal»(b) ⊆ polynomial_algebra(«K», T) ∧ " +
							"finite(«J0»(b)) ∧ " +
							"finite(«J1»(b)) ∧ " +
							"(∀z:A. z ∈ «J0»(b) ⇒ «h0»(b, z) ∈ polynomial_algebra(«C0», T)) ∧ " +
							"(∀z:A. z ∈ «J1»(b) ⇒ «h1»(b, z) ∈ polynomial_algebra(«C1», T)) ∧ " +
							"«cl»(b) ∈ polynomial_algebra(«K», T) ∧ " +
							"«dl»(b) ∈ polynomial_algebra(«K», T)",
					},
					Derive(func(z *Argument) {
						b := z.FixAs[B]("b")
						inside := z.Assume()
						z.Cases(z.Term("«constant»(θ(b))"))
						z.When(
							"the tag specifies a constant point",
							func(y *Argument, f Fact) {
								candidate := y.TermAs[point]("«pt»(θ(b))")
								in := y.Simplified(GroupPremises(inside, h[3].At(b)))
								rows := y.Conjuncts(
									GroupPremises(in, h[6].At(candidate)),
									"the first fixed generators are finite",
									"the second fixed generators are finite",
									"the first fixed generators are polynomial",
									"the second fixed generators are polynomial",
									"the first fixed residue is polynomial",
									"the second fixed residue is polynomial",
									"the fixed generators and residues give the chosen closed point")
								y.Show(
									"use its fixed chart models and the empty equation system",
									By(Normalized, f, empty, emptySub, rows[0], rows[1], rows[2], rows[3], rows[4], rows[5]))
							})
						z.Otherwise(
							"the tag chooses an affine branch",
							func(y *Argument, f Fact) {
								rows := branch(y, y.TermAs[Bool]("«flag»(θ(b))"))
								y.Show(
									"use the generator and coefficient data of the affine branch",
									By(
										Normalized,
										f,
										rows[0],
										rows[1],
										presentation[0],
										rows[2],
										presentation[1],
										rows[3],
										presentation[2],
										rows[4]))
							})
					}))
				finD := a.Have(
					"all local equation sets are finite",
					"∀b:B. b ∈ I ⇒ finite(«Dlocal»(b))",
					a.ForEach(func(b *Expr[B]) Action { return By(active.At(b)) }))
				algD := a.Have(
					"the local equations are scalar polynomials",
					"∀b:B. b ∈ I ⇒ «Dlocal»(b) ⊆ polynomial_algebra(«K», T)",
					a.ForEach(func(b *Expr[B]) Action { return By(active.At(b)) }))
				finJ := a.Have(
					"both chart generator sets are finite at every active label",
					"∀b:B. b ∈ I ⇒ finite(«J0»(b)) ∧ finite(«J1»(b))",
					a.ForEach(func(b *Expr[B]) Action { return By(active.At(b)) }))
				res := a.Have(
					"the two local residues are scalar parameter polynomials",
					"∀b:B. b ∈ I ⇒ «cl»(b) ∈ polynomial_algebra(«K», T) ∧ «dl»(b) ∈ polynomial_algebra(«K», T)",
					a.ForEach(func(b *Expr[B]) Action { return By(active.At(b)) }))
				gen0 := a.Have(
					"each first chart local generator is a polynomial",
					"∀b:B. ∀z:A. b ∈ I ∧ z ∈ «J0»(b) ⇒ «h0»(b, z) ∈ polynomial_algebra(«C0», T)",
					Derive(func(z *Argument) {
						b := z.FixAs[B]("b")
						g := z.FixAs[A]("z")
						activeAt := z.Conjuncts(
							z.Assume(),
							"the label is active",
							"the first generator is active")
						all := z.Have(
							"all generators in this first family are polynomial",
							"∀z:A. z ∈ «J0»(b) ⇒ «h0»(b, z) ∈ polynomial_algebra(«C0», T)",
							By(activeAt[0], active.At(b)))
						z.Show(
							"take the indicated first generator",
							By(activeAt[1], all.At(g)))
					}))
				gen1 := a.Have(
					"each second chart local generator is a polynomial",
					"∀b:B. ∀z:A. b ∈ I ∧ z ∈ «J1»(b) ⇒ «h1»(b, z) ∈ polynomial_algebra(«C1», T)",
					Derive(func(z *Argument) {
						b := z.FixAs[B]("b")
						g := z.FixAs[A]("z")
						activeAt := z.Conjuncts(
							z.Assume(),
							"the label is active",
							"the second generator is active")
						all := z.Have(
							"all generators in this second family are polynomial",
							"∀z:A. z ∈ «J1»(b) ⇒ «h1»(b, z) ∈ polynomial_algebra(«C1», T)",
							By(activeAt[0], active.At(b)))
						z.Show(
							"take the indicated second generator",
							By(activeAt[1], all.At(g)))
					}))
				decode := a.Have(
					"each legal tagged row specializes to the named point and its coordinate factors",
					Statement{
						Binders: "∀ρ:(num → A). ∀b:B.",
						Hypotheses: []string{
							"«total»(ρ)",
							"b ∈ I",
						},
						Conclusion: "«lp»(ρ, b) = COND(«constant»(θ(b)), «pt»(θ(b)), «aff»(«flag»(θ(b)), ρ)) ∧ " +
							"(«van»(«Dlocal»(b), ρ) ⇔ COND(«constant»(θ(b)), ⊤, «van»(D(«flag»(θ(b))), ρ))) ∧ " +
							"(«van»(«Dlocal»(b), ρ) ⇒ «factors»(«lp»(ρ, b), «val»(ρ, «cl»(b)), «val»(ρ, «dl»(b))))",
					},
					Derive(func(z *Argument) {
						rho := z.FixAs[Fun[Nat, A]]("ρ")
						b := z.FixAs[B]("b")
						in := z.Conjuncts(
							z.Assume(),
							"the local assignment is scalar-valued",
							"the label is active")
						z.Cases(z.Term("«constant»(θ(b))"))
						z.When(
							"the row is constant",
							func(y *Argument, f Fact) {
								candidate := y.TermAs[point]("«pt»(θ(b))")
								cand := y.Simplified(GroupPremises(in[1], h[3].At(b)))
								rows := y.Conjuncts(
									GroupPremises(cand, h[6].At(candidate)),
									"the first fixed family is finite",
									"the second fixed family is finite",
									"the first fixed family is polynomial",
									"the second fixed family is polynomial",
									"the first residue is polynomial",
									"the second residue is polynomial",
									"their specializations in the two charts are the given point and its coordinate factors")
								point := y.Have(
									"the two constant chart ideals recover their actual point",
									"«lp»(ρ, b) = «pt»(θ(b))",
									By(Normalized, f, rows[6].At(rho), pairs.PairEta.At(candidate)))
								none := y.Have(
									"the constant row imposes no polynomial equations",
									"«van»(«Dlocal»(b), ρ)",
									BySets(f))
								y.Show(
									"take the fixed point and both actual residues",
									By(f, point, none, cand, h[4].At(candidate), rows[6].At(rho)))
							})
						z.Otherwise(
							"the row is affine",
							func(y *Argument, f Fact) {
								rows := branch(y, y.TermAs[Bool]("«flag»(θ(b))"))
								y.Show(
									"a solution on the chosen branch gives its affine point and both differences",
									By(f, in[0], rows[5].At(rho)))
							})
					}))
				realized := a.Have(
					"legal local rows provide the closed point and the two linear factors",
					Statement{
						Binders: "∀ρ:(num → A). ∀b:B.",
						Hypotheses: []string{
							"«total»(ρ)",
							"b ∈ I",
							"«van»(«Dlocal»(b), ρ)",
						},
						Conclusion: "«factors»(«lp»(ρ, b), «val»(ρ, «cl»(b)), «val»(ρ, «dl»(b)))",
					},
					Derive(func(z *Argument) {
						rho := z.FixAs[Fun[Nat, A]]("ρ")
						b := z.FixAs[B]("b")
						inside := z.Assume()
						z.Show(
							"read the factor conclusion of the local construction",
							By(inside, decode.At(rho, b)))
					}))
				Dlocal := a.TermAs[Fun[B, Set[poly]]]("«Dlocal»")
				J0 := a.TermAs[Fun[B, Set[A]]]("«J0»")
				J1 := a.TermAs[Fun[B, Set[A]]]("«J1»")
				h0 := a.TermAs[Fun[B, Fun[A, poly]]]("«h0»")
				h1 := a.TermAs[Fun[B, Fun[A, poly]]]("«h1»")
				cl := a.TermAs[Fun[B, poly]]("«cl»")
				dl := a.TermAs[Fun[B, poly]]("«dl»")
				Z, compiled := a.UnpackAs[Set[poly]](
					GroupPremises(
						L,
						lr[0],
						lr[1],
						lr[2],
						lr[3],
						lr[4],
						h[1],
						h[2],
						finD,
						algD,
						gen0,
						gen1,
						res,
						realized,
						At(reindexed, LL, k, U, V, W, t, I, T, S, j, J0, J1, Dlocal, h0, h1, cl, dl)),
					"Z")
				g := a.Conjuncts(
					compiled,
					"the global equations are finite",
					"they are global parameter polynomials",
					"the global first generators are polynomials",
					"the global second generators are polynomials",
					"the global residues are polynomials",
					"the global equations test all the local systems",
					"the global points are the local point pairs",
					"solutions give closed points and both residues",
					"global legality is local to the global slots",
					"the specialized points are local to the global slots")
				actual := a.Have(
					"each global label reads the point named by its constant or affine tag",
					"∀ρ:(num → A). ∀b:B. «total»(ρ) ∧ b ∈ I ⇒ «globalP»(ρ, b) = «labelPoint»(θ, ρ, b)",
					Derive(func(z *Argument) {
						rho := z.FixAs[Fun[Nat, A]]("ρ")
						b := z.FixAs[B]("b")
						in := z.Conjuncts(
							z.Assume(),
							"the assignment lies in the constants",
							"the label is active")
						row := z.TermAs[Fun[Nat, A]]("«row»(ρ, b)")
						total := z.Have(
							"the addressed row is scalar-valued",
							"«total»(«row»(ρ, b))",
							Derive(func(y *Argument) {
								y.FixAs[Nat]("m")
								y.Show(
									"read the global coordinate at its address",
									By(in[0].At(y.TermAs[Nat]("j(b, m)"))))
							}))
						z.Show(
							"apply the local meaning of that tagged row",
							By(in[0], in[1], total, g[6].At(rho, b), decode.At(row, b)))
					}))
				legal := a.Have(
					"the combined global equations test precisely the affine equations of the signature",
					"∀ρ:(num → A). «total»(ρ) ⇒ («van»(Z, ρ) ⇔ «legal»(θ, ρ))",
					Derive(func(z *Argument) {
						rho := z.FixAs[Fun[Nat, A]]("ρ")
						all := z.Assume()
						each := z.Have(
							"the local systems test their individual branch equations",
							Statement{
								Binders: "∀b:B.",
								Hypotheses: []string{
									"b ∈ I",
								},
								Conclusion: "«van»(«Dlocal»(b), «row»(ρ, b)) ⇔ " +
									"COND(«constant»(θ(b)), ⊤, «van»(D(«flag»(θ(b))), «row»(ρ, b)))",
							},
							Derive(func(y *Argument) {
								b := y.FixAs[B]("b")
								in := y.Assume()
								row := y.TermAs[Fun[Nat, A]]("«row»(ρ, b)")
								total := y.Have(
									"the addressed row is scalar-valued",
									"«total»(«row»(ρ, b))",
									Derive(func(v *Argument) {
										v.FixAs[Nat]("m")
										v.Show(
											"read the global coordinate at this address",
											By(all.At(v.TermAs[Nat]("j(b, m)"))))
									}))
								y.Show(
									"take the local equation test",
									By(total, in, decode.At(row, b)))
							}))
						z.Show(
							"conjoin all the branch tests",
							By(all, g[5].At(rho), each))
					}))
				a.Take(Z)
				a.Show(
					"use the global equations, generator families and residue polynomials for this signature",
					By(g[0], g[1], finJ, g[2], g[3], g[4], legal, actual, g[7], g[8], g[9]))
			})
		}),
})}
