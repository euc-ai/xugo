// controlled.go — finitely many simultaneous restrictions of one family, each run on the members
// whose control factor reads its value.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionControlled — finitely many simultaneous restrictions on S, each X(c), c in
// Γ, restricting from the one family Y over one index set, combine into one restriction, on any
// finite T holding S, of the products with a factor Q whose labels read a value of Γ at every site
// of S, the member e taking X(κ(e)): Q(e)'s coefficients vanish off the labels that read κ(e). The products are tensors whose labels pair a label of a block with a label
// of Q, the block the one Q's label reads; block c holds Y at the start and X(c) at the end. The
// chain from Y to X(c) is run on block c alone, each of its maps by its block matrix
// (tensor_restriction.ControlledSiteMap), and the blocks of Γ are run one after another, by induction on the finite
// set of those already run.
var SimultaneousRestrictionControlled = simultaneousRestrictionControlledThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionControlled",
	Key:  "prop_136d8b061902800b",
	Reading: "The value of the control is read at every site of S, off the label Q(e) " +
		"carries there; where Q(e)'s coefficient is not zero, every site reads κ(e). Each " +
		"X(c) is reached from Y by its own chain of maps, and all X(c) carry one format.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(B). " +
			"∀P:set(D). " +
			"∀Γ:set(C). " +
			"∀X:(C → D → site_tensor(A, B)). " +
			"∀Y Q:(D → site_tensor(A, B)). " +
			"∀κ:(D → C). " +
			"∀ϑ:(B → (num → num) → C).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(Γ)",
			"S ⊆ T",
			"finite(T)",
			"∀c:C. c ∈ Γ ⇒ simultaneous_restriction(K, ν, S, P, X(c), Y)",
			"∀c d:C. ∀e f:D. c ∈ Γ ∧ d ∈ Γ ∧ e ∈ P ∧ f ∈ P ⇒ X(c, e).labels = X(d, f).labels",
			"∀e f:D. e ∈ P ∧ f ∈ P ⇒ Y(e).labels = Y(f).labels ∧ Q(e).labels = Q(f).labels",
			"∀e:D. e ∈ P ⇒ κ(e) ∈ Γ ∧ site_tensor_on(field_ring(K), T, Q(e))",
			"∀e:D. ∀t:B. ∀q:(num → num). e ∈ P ∧ t ∈ S ∧ q ∈ Q(e).labels(t) ⇒ ϑ(t, q) ∈ Γ",
			"∀e:D. ∀z:(B → num → num). ∀t:B. e ∈ P ∧ t ∈ S ∧ Q(e).coeff(z) ≠ K.zero ⇒ ϑ(t, z(t)) = κ(e)",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    T, " +
			"    P, " +
			"    λe:D. site_product(field_ring(K), X(κ(e), e), Q(e)), " +
			"    λe:D. site_product(field_ring(K), Y(e), Q(e)))",
		Abbrev: Abbrev{
			// The member e of the family with blocks Ω: at t the pairs of a label l of the block ϑ(t, q)
			// with a label q of Q(e), at a word the coefficient of block κ(e) at its first halves times
			// Q(e)'s at its second.
			{Name: "mixedLabelsAt", Text: "λΩ:(C → D → site_tensor(A, B)). λe:D. λt:B. " +
				"    {label_pair(l, q) | q, l | q ∈ Q(e).labels(t) ∧ l ∈ Ω(ϑ(t, q), e).labels(t)}"},
			{Name: "mixedAt", Text: "λΩ:(C → D → site_tensor(A, B)). λe:D. " +
				"    site_tensor_of(«mixedLabelsAt»(Ω, e), " +
				"        λz:(B → num → num). " +
				"            COND(∀t:B. z(t) ∈ «mixedLabelsAt»(Ω, e, t), " +
				"                Ω(κ(e), e).coeff(«evens»(z)) * Q(e).coeff(«odds»(z)), " +
				"                K.zero))"},
			// The blocks with X(c) for c in Δ and Y for the others, and the blocks Ω with block c
			// replaced by U.
			{Name: "state", Text: "λΔ:set(C). λd:C. λe:D. COND(d ∈ Δ, X(d, e), Y(e))"},
			{Name: "moved", Text: "λΩ:(C → D → site_tensor(A, B)). " +
				"λc:C. " +
				"λU:(D → site_tensor(A, B)). " +
				"λd:C. " +
				"λe:D. " +
				"    COND(d = c, U(e), Ω(d, e))"},
			// One step of a family over P: no change on P, or one integral site map at a site of R.
			{Name: "stepOn", Text: "λR:set(B). λU V:(D → site_tensor(A, B)). " +
				"    (∀e:D. e ∈ P ⇒ U(e) = V(e)) ∨ " +
				"    (∃s:B. ∃L:set(num → num). ∃M:((num → num) → (num → num) → A). " +
				"        s ∈ R ∧ " +
				"        finite(L) ∧ " +
				"        (∀u v:(num → num). M(u, v) ∈ K.carrier ∧ (M(u, v) = K.zero ∨ ν(M(u, v)) ≤ &0)) ∧ " +
				"        (∀e:D. e ∈ P ⇒ U(e) = site_map(field_ring(K), s, L, M, V(e))))"},
			// The block matrix of M at s on the blocks read c.
			{Name: "block", Text: "λs:B. λc:C. λM:((num → num) → (num → num) → A). λa b:(num → num). " +
				"    COND(«odd»(a) = «odd»(b), " +
				"        COND(ϑ(s, «odd»(b)) = c, " +
				"            M(«even»(a), «even»(b)), " +
				"            COND(«even»(a) = «even»(b), K.one, K.zero)), " +
				"        K.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sameFormat := ctx.Lemma(Statement{
			Binders: "∀Q:(D → site_tensor(A, B)). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀Ω:(C → D → site_tensor(A, B)). " +
				"∀e f:D. " +
				"∀t:B.",
			Hypotheses: []string{
				"Q(e).labels = Q(f).labels",
				"∀d:C. Ω(d, e).labels = Ω(d, f).labels",
			},
			Conclusion: "«mixedLabelsAt»(Ω, e, t) = «mixedLabelsAt»(Ω, f, t)",
		}, func(
			a *Argument,
			Q *Arrow[D, SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Ω *Arrow2[C, D, SiteTensor[A, B]],
			e, f *Expr[D],
			t *Expr[B],
			sameQ, sameBlocks Fact,
		) {
			a.Show(
				"at t the pairs are made of the same labels",
				BySets(sameQ, sameBlocks))
		})

		sameBlocks := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀Q:(D → site_tensor(A, B)). " +
				"∀κ:(D → C). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀Ω Ψ:(C → D → site_tensor(A, B)). " +
				"∀e:D.",
			Hypotheses: []string{
				"∀d:C. Ω(d, e) = Ψ(d, e)",
			},
			Conclusion: "«mixedAt»(Ω, e) = «mixedAt»(Ψ, e)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			Q *Arrow[D, SiteTensor[A, B]],
			κ *Arrow[D, C],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Ω, Ψ *Arrow2[C, D, SiteTensor[A, B]],
			e *Expr[D],
			same Fact,
		) {
			a.Show(
				"the member at e reads only the blocks at e",
				Simp(Fwd(same)),
				Basic())
		})

		productBlocks := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀Q:(D → site_tensor(A, B)). " +
				"∀κ:(D → C). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀Ω:(C → D → site_tensor(A, B)). " +
				"∀U:site_tensor(A, B). " +
				"∀e:D.",
			Hypotheses: []string{
				"∀t:B. ∀q:(num → num). q ∈ Q(e).labels(t) ⇒ Ω(ϑ(t, q), e).labels(t) = U.labels(t)",
				"Ω(κ(e), e) = U",
			},
			Conclusion: "«mixedAt»(Ω, e) = site_product(field_ring(K), U, Q(e))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			Q *Arrow[D, SiteTensor[A, B]],
			κ *Arrow[D, C],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Ω *Arrow2[C, D, SiteTensor[A, B]],
			U *Expr[SiteTensor[A, B]],
			e *Expr[D],
			sameLabels, atκ Fact,
		) {
			mixed := a.TermAs[SiteTensor[A, B]]("«mixedAt»(Ω, e)")
			product := a.TermAs[SiteTensor[A, B]]("site_product(field_ring(K), U, Q(e))")
			labels := a.Have(
				"at each site the labels pair a label of U with one of Q(e), as the product's do",
				"∀t:B. «mixedLabelsAt»(Ω, e, t) = site_product(field_ring(K), U, Q(e)).labels(t)",
				Derive(func(b *Argument) {
					b.FixAs[B]("t")
					b.Show(
						"every block read carries U's labels",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)),
						BySets(sameLabels))
				}))
			sameLabelsFn := a.Have(
				"so the two tensors carry the same labels",
				"«mixedAt»(Ω, e).labels = site_product(field_ring(K), U, Q(e)).labels",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					b.Show(
						"site by site",
						By(labels.At(t), site_tensor.SiteLabelsDef))
				}))
			sameCoeffs := a.Have(
				"and the same coefficients, block κ(e) being U",
				"«mixedAt»(Ω, e).coeff = site_product(field_ring(K), U, Q(e)).coeff",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("z")
					b.Show(
						"both read U at the first halves and Q(e) at the second, on the same choices of labels",
						Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteCoeffDef)),
						By(labels, atκ, site_tensor.SiteProductDef, site_tensor.SiteLabelsDef))
				}))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(sameLabelsFn, sameCoeffs, At(site_tensor.SiteTensorData.Ext, mixed, product)))
		})

		chainLift := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S T:set(B). " +
				"∀P:set(D). " +
				"∀Q:(D → site_tensor(A, B)). " +
				"∀κ:(D → C). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀Ω:(C → D → site_tensor(A, B)). " +
				"∀c:C. " +
				"∀U:(D → site_tensor(A, B)).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"S ⊆ T",
				"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, Q(e))",
				"∀e f:D. e ∈ P ∧ f ∈ P ⇒ Q(e).labels = Q(f).labels",
				"∀e:D. ∀z:(B → num → num). ∀t:B. e ∈ P ∧ t ∈ S ∧ Q(e).coeff(z) ≠ K.zero ⇒ ϑ(t, z(t)) = κ(e)",
				"∀d:C. ∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, Ω(d, e))",
				"∀d:C. ∀e f:D. e ∈ P ∧ f ∈ P ⇒ Ω(d, e).labels = Ω(d, f).labels",
				"∀d dʹ:C. ∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ Ω(d, e).labels(t) = Ω(dʹ, e).labels(t)",
				"simultaneous_restriction(K, ν, S, P, U, Ω(c))",
			},
			Conclusion: "reflexive_transitive_closure(«stepOn»(T), " +
				"    λe:D. «mixedAt»(«moved»(Ω, c, U), e), " +
				"    λe:D. «mixedAt»(Ω, e))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S, T *Expr[Set[B]],
			P *Expr[Set[D]],
			Q *Arrow[D, SiteTensor[A, B]],
			κ *Arrow[D, C],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Ω *Arrow2[C, D, SiteTensor[A, B]],
			c *Expr[C],
			U *Arrow[D, SiteTensor[A, B]],
			within, onQ, sameQ, controlled, onΩ, sameΩ, uniformΩ, restricted Fact,
		) {
			ringK := field.RingOn.Read(isField)
			nonempty := a.Unless(
				a.TermAs[Bool]("P = ∅"),
				"with no member every two families are one step apart",
				Given(func(b *Argument, empty Fact) {
					vacuous := b.Have(
						"with no member the two families agree on P",
						"«stepOn»(T, λe:D. «mixedAt»(«moved»(Ω, c, U), e), λe:D. «mixedAt»(Ω, e))",
						By(empty, set_basic.NotInEmpty))
					b.Show(
						"so they are one step apart",
						By(vacuous, closure.ReflexiveTransitiveClosureStep))
				}))
			m0, member := a.ObtainAs[D](
				"P has a member m₀",
				"∃m₀:D. m₀ ∈ P",
				BySets(nonempty))
			chain := a.Conjuncts(
				a.Unfolded(restricted, SimultaneousRestrictionDef),
				"block c of Ω lies on S",
				"a chain of family steps on S runs from it to U")
			chainOnS := chain[1]
			stepBack := a.Have(
				"a family step on S keeps the source on T, of one format, "+
					"with block c's labels off S, and the blocks still reach Ω",
				Statement{
					Binders: "∀W V:(D → site_tensor(A, B)).",
					Hypotheses: []string{
						"«stepOn»(S, W, V)",
						"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, V(e))",
						"∀e f:D. e ∈ P ∧ f ∈ P ⇒ V(e).labels = V(f).labels",
						"∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ V(e).labels(t) = Ω(c, e).labels(t)",
						"reflexive_transitive_closure(«stepOn»(T), " +
							"    λe:D. «mixedAt»(«moved»(Ω, c, V), e), " +
							"    λe:D. «mixedAt»(Ω, e))",
					},
					Conclusion: "(∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, W(e))) ∧ " +
						"(∀e f:D. e ∈ P ∧ f ∈ P ⇒ W(e).labels = W(f).labels) ∧ " +
						"(∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ W(e).labels(t) = Ω(c, e).labels(t)) ∧ " +
						"reflexive_transitive_closure(«stepOn»(T), " +
						"    λe:D. «mixedAt»(«moved»(Ω, c, W), e), " +
						"    λe:D. «mixedAt»(Ω, e))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[D, SiteTensor[A, B]]]("W")
					b.FixAs[Fun[D, SiteTensor[A, B]]]("V")
					given := b.Conjuncts(
						b.Assume(),
						"W is one family step on S from V",
						"V lies on T",
						"V has one format",
						"off S V carries block c's labels",
						"the blocks with V reach Ω")
					stepWV, onTV, formatV, offSV, reachesV := given[0], given[1], given[2], given[3], given[4]
					b.Show(
						"the step is no change or one site map",
						stepWV.SplitDisj(
							LeftHolds(
								"no change on P: the blocks with W are those with V",
								Given(func(inner *Argument, same Fact) {
									agree := inner.Have(
										"at each member the blocks with W are those with V",
										"∀e:D. e ∈ P ⇒ «mixedAt»(«moved»(Ω, c, W), e) = «mixedAt»(«moved»(Ω, c, V), e)",
										Derive(func(f *Argument) {
											e := f.FixAs[D]("e")
											inP := f.Assume()
											f.Show(
												"W(e) is V(e)",
												GroupPremises(inP, same.At(e)).Rw(),
												By(inP))
										}))
									step := inner.Have(
										"so the blocks with W are one step, of no change, from those with V",
										"«stepOn»(T, λe:D. «mixedAt»(«moved»(Ω, c, W), e), λe:D. «mixedAt»(«moved»(Ω, c, V), e))",
										By(agree))
									reach := inner.Have(
										"and they reach Ω",
										"reflexive_transitive_closure(«stepOn»(T), "+
											"    λe:D. «mixedAt»(«moved»(Ω, c, W), e), "+
											"    λe:D. «mixedAt»(Ω, e))",
										By(
											step,
											reachesV,
											closure.ReflexiveTransitiveClosureStep,
											closure.ReflexiveTransitiveClosureTransitive))
									onW := inner.Have(
										"W is V on P, so it lies on T",
										"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, W(e))",
										By(Normalized, same, onTV))
									formatW := inner.Have(
										"in one format",
										"∀e f:D. e ∈ P ∧ f ∈ P ⇒ W(e).labels = W(f).labels",
										By(same, formatV))
									offW := inner.Have(
										"with block c's labels off S",
										"∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ W(e).labels(t) = Ω(c, e).labels(t)",
										By(Normalized, same, offSV))
									inner.Show(
										"and its blocks reach Ω",
										By(onW, formatW, offW, reach))
								})),
							RightHolds(
								"one integral site map at a site s of S: on the blocks it is the block matrix",
								Given(func(inner *Argument, mapped Fact) {
									s, L, M, local := inner.Unpack3As[B, Set[Fun[Nat, Nat]], Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]](
										mapped, "s", "L", "M")
									data := inner.Conjuncts(
										local,
										"s is a site of S",
										"L is finite",
										"M has integral entries in K",
										"W is the map of V at s on P")
									siteS, finiteL, integralM, mapWV := data[0], data[1], data[2], data[3]
									active := inner.Have(
										"s is a site of T",
										"s ∈ T",
										BySets(siteS, within))
									onW := inner.Have(
										"a site map keeps each member on T",
										"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, W(e))",
										By(mapWV, onTV, active, finiteL, integralM, site_tensor.MapOn.Read(ringK)))
									mapLabels := inner.Have(
										"the map at s reads only the labels of what it maps",
										Statement{
											Binders:    "∀X Y:site_tensor(A, B).",
											Hypotheses: []string{"X.labels = Y.labels"},
											Conclusion: "site_map(field_ring(K), s, L, M, X).labels = " +
												"site_map(field_ring(K), s, L, M, Y).labels",
										},
										By(site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
									mapAway := inner.Have(
										"and keeps the labels away from s",
										"∀X:site_tensor(A, B). ∀r:B. r ≠ s ⇒ site_map(field_ring(K), s, L, M, X).labels(r) = X.labels(r)",
										By(site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
									formatW := inner.Have(
										"in one format: L at s, V's labels elsewhere",
										"∀e f:D. e ∈ P ∧ f ∈ P ⇒ W(e).labels = W(f).labels",
										By(mapWV, formatV, mapLabels))
									offW := inner.Have(
										"and off S, away from s, with V's labels, which are block c's",
										"∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ W(e).labels(t) = Ω(c, e).labels(t)",
										By(mapWV, siteS, offSV, mapAway))
									lifted := inner.Have(
										"at each member the blocks with W lie on T and are "+
											"the block matrix of M at s applied to those with V",
										Statement{
											Binders:    "∀e:D.",
											Hypotheses: []string{"e ∈ P"},
											Conclusion: "site_tensor_on(field_ring(K), T, «mixedAt»(«moved»(Ω, c, W), e)) ∧ " +
												"site_map(field_ring(K), " +
												"    s, " +
												"    «mixedAt»(«moved»(Ω, c, W), e).labels(s), " +
												"    «block»(s, c, M), " +
												"    «mixedAt»(«moved»(Ω, c, V), e)) = " +
												"«mixedAt»(«moved»(Ω, c, W), e)",
										},
										Derive(func(f *Argument) {
											f.Fix("e")
											inP := f.Assume()
											before := f.TermAs[Fun[C, SiteTensor[A, B]]]("λd:C. «moved»(Ω, c, V, d, e)")
											after := f.TermAs[Fun[C, SiteTensor[A, B]]]("λd:C. «moved»(Ω, c, W, d, e)")
											onBefore := f.Have(
												"with V the blocks at e lie on T",
												"∀d:C. site_tensor_on(field_ring(K), T, «moved»(Ω, c, V, d, e))",
												Derive(func(g *Argument) {
													g.FixAs[C]("d")
													g.Cases(g.TermAs[Bool]("d = c"))
													g.When(
														"block c holds V(e)",
														func(h *Argument, here Fact) {
															h.Show(
																"V(e) lies on T",
																By(here, inP, onTV))
														})
													g.Otherwise(
														"another block holds Ω(d, e)",
														func(h *Argument, there Fact) {
															h.Show(
																"Ω(d, e) lies on T",
																By(there, inP, onΩ))
														})
												}))
											onAfter := f.Have(
												"and so they do with W",
												"∀d:C. site_tensor_on(field_ring(K), T, «moved»(Ω, c, W, d, e))",
												Derive(func(g *Argument) {
													g.FixAs[C]("d")
													g.Cases(g.TermAs[Bool]("d = c"))
													g.When(
														"block c holds W(e)",
														func(h *Argument, here Fact) {
															h.Show(
																"W(e) lies on T",
																By(here, inP, onW))
														})
													g.Otherwise(
														"another block holds Ω(d, e)",
														func(h *Argument, there Fact) {
															h.Show(
																"Ω(d, e) lies on T",
																By(there, inP, onΩ))
														})
												}))
											uniform := f.Have(
												"off S the blocks with V carry one format",
												"∀d dʹ:C. ∀t:B. t ∉ S ⇒ «moved»(Ω, c, V, d, e).labels(t) = «moved»(Ω, c, V, dʹ, e).labels(t)",
												By(inP, offSV, uniformΩ))
											controlAt := f.Have(
												"Q(e) reads κ(e) on S where it is not zero",
												"∀z:(B → num → num). ∀t:B. t ∈ S ∧ Q(e).coeff(z) ≠ K.zero ⇒ ϑ(t, z(t)) = κ(e)",
												By(inP, controlled))
											mappedAt := f.Have(
												"block c with W is block c with V mapped at s",
												"«moved»(Ω, c, W, c, e) = site_map(field_ring(K), s, L, M, «moved»(Ω, c, V, c, e))",
												By(inP, mapWV))
											othersAt := f.Have(
												"the other blocks are the same with V and with W",
												"∀d:C. d ≠ c ⇒ «moved»(Ω, c, W, d, e) = «moved»(Ω, c, V, d, e)",
												Derive(func(g *Argument) {
													g.FixAs[C]("d")
													other := g.Assume()
													g.Show(
														"both hold Ω(d, e)",
														By(other))
												}))
											entries := f.Have(
												"M has its entries in K",
												"∀u v:(num → num). M(u, v) ∈ K.carrier",
												By(integralM))
											qOn := f.Have(
												"Q(e) lies on T",
												"site_tensor_on(field_ring(K), T, Q(e))",
												By(inP, onQ))
											ops := f.TermAs[module_record.RingOps[A]]("field_ring(K)")
											f.Show(
												"the mixed tensor with W lies on T, and block c is mapped at s while the others stay",
												By(
													At(
														site_tensor.MixedTensorOn,
														ops,
														T,
														f.TermAs[SiteTensor[A, B]]("Q(e)"),
														ϑ,
														f.TermAs[C]("κ(e)"),
														after),
													At(
														tensor_restriction.ControlledSiteMap,
														ops,
														T,
														S,
														f.TermAs[SiteTensor[A, B]]("Q(e)"),
														ϑ,
														f.TermAs[C]("κ(e)"),
														c,
														before,
														after,
														s,
														L,
														M),
													ringK,
													field.FieldRingDef,
													module_record.RingZeroDef,
													module_record.RingOneDef,
													module_record.RingCarrierDef,
													qOn,
													onBefore,
													onAfter,
													uniform,
													controlAt,
													within,
													siteS,
													finiteL,
													entries,
													mappedAt,
													othersAt))
										}))
									oneFormat := inner.Have(
										"the blocks with W carry one format",
										"∀e:D. e ∈ P ⇒ «mixedLabelsAt»(«moved»(Ω, c, W), e, s) = «mixedLabelsAt»(«moved»(Ω, c, W), m₀, s)",
										Derive(func(f *Argument) {
											e := f.FixAs[D]("e")
											inP := f.Assume()
											blocks := f.Have(
												"every block with W carries the same labels at e and at m₀",
												"∀d:C. «moved»(Ω, c, W, d, e).labels = «moved»(Ω, c, W, d, m₀).labels",
												Derive(func(g *Argument) {
													g.FixAs[C]("d")
													g.Cases(g.TermAs[Bool]("d = c"))
													g.When(
														"block c holds W, of one format",
														func(h *Argument, here Fact) {
															h.Show(
																"W(e) and W(m₀) carry the same labels",
																By(here, inP, member, formatW))
														})
													g.Otherwise(
														"another block holds Ω, of one format",
														func(h *Argument, there Fact) {
															h.Show(
																"Ω(d, e) and Ω(d, m₀) carry the same labels",
																By(there, inP, member, sameΩ))
														})
												}))
											f.Show(
												"Q and every block carry the same labels at e and at m₀",
												By(
													blocks,
													sameQ.At(e, m0),
													inP,
													member,
													At(sameFormat, Q, ϑ, f.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«moved»(Ω, c, W)"), e, m0, s)))
										}))
									integralBlock := inner.Have(
										"the block matrix has integral entries in K",
										"∀u v:(num → num). "+
											"    «block»(s, c, M, u, v) ∈ K.carrier ∧ "+
											"    («block»(s, c, M, u, v) = K.zero ∨ ν(«block»(s, c, M, u, v)) ≤ &0)",
										By(integralM, oneIntegral, comm_ring.ZeroIn.Read(ringK), comm_ring.OneIn.Read(ringK)))
									onAtM := inner.Have(
										"at m₀ the blocks with W lie on T",
										"site_tensor_on(field_ring(K), T, «mixedAt»(«moved»(Ω, c, W), m₀))",
										By(member, lifted))
									finiteLabels := inner.Have(
										"so they carry finitely many labels at s",
										"finite(«mixedLabelsAt»(«moved»(Ω, c, W), m₀, s))",
										By(At(site_tensor.OnLabelsFinite.Read(onAtM), s), site_tensor.SiteLabelsDef))
									mappedAll := inner.Have(
										"at each member the blocks with W are the block matrix applied to those with V, with those labels",
										Statement{
											Binders:    "∀e:D.",
											Hypotheses: []string{"e ∈ P"},
											Conclusion: "«mixedAt»(«moved»(Ω, c, W), e) = " +
												"site_map(field_ring(K), " +
												"    s, " +
												"    «mixedLabelsAt»(«moved»(Ω, c, W), m₀, s), " +
												"    «block»(s, c, M), " +
												"    «mixedAt»(«moved»(Ω, c, V), e))",
										},
										Derive(func(f *Argument) {
											e := f.Fix("e")
											inP := f.Assume()
											labelsAt := f.Have(
												"at s the blocks with W carry at e the labels they carry at m₀",
												"«mixedAt»(«moved»(Ω, c, W), e).labels(s) = «mixedLabelsAt»(«moved»(Ω, c, W), m₀, s)",
												By(GroupPremises(inP, oneFormat.At(e)), site_tensor.SiteLabelsDef))
											f.Show(
												"so the map at e is the one with the labels at m₀",
												labelsAt.RwRev(),
												By(GroupPremises(inP, lifted.At(e))))
										}))
									step := inner.Have(
										"so the blocks with W are one family step on T from those with V",
										"«stepOn»(T, λe:D. «mixedAt»(«moved»(Ω, c, W), e), λe:D. «mixedAt»(«moved»(Ω, c, V), e))",
										Derive(func(f *Argument) {
											f.Do(Right())
											f.Take(s)
											f.Take(f.TermAs[Set[Fun[Nat, Nat]]]("«mixedLabelsAt»(«moved»(Ω, c, W), m₀, s)"))
											f.Take(f.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«block»(s, c, M)"))
											f.Show(
												"the block matrix at s, with the labels the blocks with W carry there",
												By(active, finiteLabels, integralBlock, mappedAll))
										}))
									reach := inner.Have(
										"and they reach Ω",
										"reflexive_transitive_closure(«stepOn»(T), "+
											"    λe:D. «mixedAt»(«moved»(Ω, c, W), e), "+
											"    λe:D. «mixedAt»(Ω, e))",
										By(
											step,
											reachesV,
											closure.ReflexiveTransitiveClosureStep,
											closure.ReflexiveTransitiveClosureTransitive))
									inner.Show(
										"W lies on T in one format with block c's labels off S, and its blocks reach Ω",
										By(onW, formatW, offW, reach))
								}))))
				}))
			unchanged := a.Have(
				"replacing block c by itself changes no member",
				"∀e:D. «mixedAt»(«moved»(Ω, c, Ω(c)), e) = «mixedAt»(Ω, e)",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					blocks := b.Have(
						"at e every block is Ω's",
						"∀d:C. «moved»(Ω, c, Ω(c), d, e) = Ω(d, e)",
						Derive(func(f *Argument) {
							f.FixAs[C]("d")
							f.Cases(f.TermAs[Bool]("d = c"))
							f.When(
								"block c",
								func(g *Argument, here Fact) {
									g.Show(
										"it is Ω(c, e)",
										By(Normalized, here))
								})
							f.Otherwise(
								"another block",
								func(g *Argument, there Fact) {
									g.Show(
										"it is Ω(d, e)",
										By(there))
								})
						}))
					b.Show(
						"so the members agree",
						By(
							blocks,
							At(sameBlocks, K, Q, κ, ϑ, b.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«moved»(Ω, c, Ω(c))"), Ω, e)))
				}))
			startHolds := a.Have(
				"block c of Ω lies on T in one format, and Ω reaches itself in a step of no change",
				"(∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, Ω(c, e))) ∧ "+
					"(∀e f:D. e ∈ P ∧ f ∈ P ⇒ Ω(c, e).labels = Ω(c, f).labels) ∧ "+
					"(∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ Ω(c, e).labels(t) = Ω(c, e).labels(t)) ∧ "+
					"reflexive_transitive_closure(«stepOn»(T), "+
					"    λe:D. «mixedAt»(«moved»(Ω, c, Ω(c)), e), "+
					"    λe:D. «mixedAt»(Ω, e))",
				By(
					onΩ,
					sameΩ,
					a.Have(
						"replacing block c by itself is a step of no change",
						"«stepOn»(T, λe:D. «mixedAt»(«moved»(Ω, c, Ω(c)), e), λe:D. «mixedAt»(Ω, e))",
						By(unchanged)),
					closure.ReflexiveTransitiveClosureStep))
			reached := a.Have(
				"these pass back along the chain from block c of Ω to U",
				"(∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, U(e))) ∧ "+
					"(∀e f:D. e ∈ P ∧ f ∈ P ⇒ U(e).labels = U(f).labels) ∧ "+
					"(∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ U(e).labels(t) = Ω(c, e).labels(t)) ∧ "+
					"reflexive_transitive_closure(«stepOn»(T), "+
					"    λe:D. «mixedAt»(«moved»(Ω, c, U), e), "+
					"    λe:D. «mixedAt»(Ω, e))",
				By(
					stepBack,
					chainOnS,
					startHolds,
					At(
						closure.ReflexiveTransitiveClosureReflects,
						a.TermAs[Fun2[Fun[D, SiteTensor[A, B]], Fun[D, SiteTensor[A, B]], Bool]]("«stepOn»(S)"),
						a.TermAs[Set[Fun[D, SiteTensor[A, B]]]](
							"λV:(D → site_tensor(A, B)). "+
								"    (∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, V(e))) ∧ "+
								"    (∀e f:D. e ∈ P ∧ f ∈ P ⇒ V(e).labels = V(f).labels) ∧ "+
								"    (∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ V(e).labels(t) = Ω(c, e).labels(t)) ∧ "+
								"    reflexive_transitive_closure(«stepOn»(T), "+
								"        λe:D. «mixedAt»(«moved»(Ω, c, V), e), "+
								"        λe:D. «mixedAt»(Ω, e))"),
						U,
						a.TermAs[Fun[D, SiteTensor[A, B]]]("Ω(c)"))))
			a.Show(
				"the blocks with U reach Ω",
				By(reached))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			oneIntegral Fact,
			S, T *Expr[Set[B]],
			P *Expr[Set[D]],
			Γ *Expr[Set[C]],
			X *Arrow2[C, D, SiteTensor[A, B]],
			Y, Q *Arrow[D, SiteTensor[A, B]],
			κ *Arrow[D, C],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			finiteΓ, within, finiteT, restrictions, formatX, formats, controls, reads, controlled Fact,
		) {
			ringK := field.RingOn.Read(isField)
			onQ := a.Have(
				"every Q(e) lies on T",
				"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, Q(e))",
				By(controls))
			sameQ := a.Have(
				"and the Q(e) carry one format",
				"∀e f:D. e ∈ P ∧ f ∈ P ⇒ Q(e).labels = Q(f).labels",
				By(formats))
			onY := a.Have(
				"every Y(e) lies on T, the source of the restriction X(κ(e)) ← Y on S",
				"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, Y(e))",
				Derive(func(b *Argument) {
					b.FixAs[D]("e")
					inP := b.Assume()
					atκ := b.Have(
						"the restriction for κ(e)",
						"simultaneous_restriction(K, ν, S, P, X(κ(e)), Y)",
						By(inP, controls, restrictions))
					source := b.Conjuncts(
						b.Unfolded(atκ, SimultaneousRestrictionDef),
						"its source lies on S",
						"its chain of steps")
					sourceOnS := source[0]
					b.Show(
						"on S, so on T",
						By(sourceOnS, inP, within, finiteT, site_tensor.OnMono))
				}))
			onX := a.Have(
				"and so does every X(c, e), c in Γ, its target",
				"∀c:C. ∀e:D. c ∈ Γ ∧ e ∈ P ⇒ site_tensor_on(field_ring(K), T, X(c, e))",
				Derive(func(b *Argument) {
					b.FixAs[C]("c")
					b.FixAs[D]("e")
					given := b.Conjuncts(
						b.Assume(),
						"c is a value of Γ",
						"e is a member of P")
					valueC, memberE := given[0], given[1]
					targets := b.Conjuncts(
						b.Have(
							"the targets of the restriction for c lie on S in one format",
							"(∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), S, X(c, e))) ∧ "+
								"(∀d e:D. d ∈ P ∧ e ∈ P ⇒ X(c, d).labels = X(c, e).labels)",
							By(
								isField,
								valueC,
								restrictions,
								formats,
								At(
									SimultaneousRestrictionTargetFormat,
									K,
									ν,
									S,
									P,
									b.TermAs[Fun[D, SiteTensor[A, B]]]("X(c)"),
									Y))),
						"they lie on S",
						"in one format")
					targetsOnS := targets[0]
					b.Show(
						"on S, so on T",
						By(targetsOnS, memberE, within, finiteT, site_tensor.OnMono))
				}))
			offS := a.Have(
				"off S every X(c, e), c in Γ, carries Y(e)'s labels",
				"∀c:C. ∀e:D. ∀t:B. c ∈ Γ ∧ e ∈ P ∧ t ∉ S ⇒ X(c, e).labels(t) = Y(e).labels(t)",
				By(restrictions, SimultaneousRestrictionLabelsOff))
			grown := a.Have(
				"for every finite set Δ of Γ the blocks with those of Δ run reach the blocks with none run",
				"∀Δ:set(C). "+
					"    finite(Δ) ⇒ "+
					"    Δ ⊆ Γ ⇒ "+
					"    reflexive_transitive_closure(«stepOn»(T), "+
					"        λe:D. «mixedAt»(«state»(Δ), e), "+
					"        λe:D. «mixedAt»(«state»(∅), e))",
				Derive(func(b *Argument) {
					b.FixAs[Set[C]]("Δ")
					finiteΔ := b.Assume()
					b.Show(
						"induct over Δ by adjoining a fresh value",
						ByInduction(finite_set.FiniteInductFresh, finiteΔ,
							Case(
								"with no block run the blocks reach themselves",
								By(closure.ReflexiveTransitiveClosureDef)),
							Case(
								"running block c after those of a fresh set Θ",
								Derive(func(e *Argument) {
									c := e.FixAs[C]("c")
									e.FixAs[Set[C]]("Θ")
									fresh := e.Conjuncts(
										e.Assume(),
										"the blocks with those of Θ run reach the blocks with none, Θ lying in Γ",
										"c is not in Θ",
										"Θ is finite")
									reachedΘ, notInΘ := fresh[0], fresh[1]
									inside := e.Assume()
									stateC := e.Have(
										"in the state of Θ, block c still holds Y",
										"«state»(Θ, c) = Y",
										Funext(),
										By(notInΘ))
									blocksEq := e.Have(
										"running block c turns the state of Θ into that of Θ with c, member by member",
										"∀e:D. «mixedAt»(«state»(insert(c, Θ)), e) = «mixedAt»(«moved»(«state»(Θ), c, X(c)), e)",
										Derive(func(f *Argument) {
											member := f.FixAs[D]("e")
											blocks := f.Have(
												"at e every block agrees",
												"∀d:C. «state»(insert(c, Θ), d, e) = «moved»(«state»(Θ), c, X(c), d, e)",
												Derive(func(g *Argument) {
													g.FixAs[C]("d")
													g.Cases(g.TermAs[Bool]("d = c"))
													g.When(
														"block c, now run",
														func(h *Argument, here Fact) {
															h.Show(
																"both hold X(c, e)",
																BySets(Normalized, here))
														})
													g.Otherwise(
														"another block, run or not as in the state of Θ",
														func(h *Argument, there Fact) {
															h.Show(
																"both read the state of Θ",
																BySets(Normalized, there))
														})
												}))
											f.Show(
												"so the members agree",
												By(
													blocks,
													At(
														sameBlocks,
														K,
														Q,
														κ,
														ϑ,
														f.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«state»(insert(c, Θ))"),
														f.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«moved»(«state»(Θ), c, X(c))"),
														member)))
										}))
									cIn := e.Have(
										"c and every value of Θ lie in Γ",
										"c ∈ Γ ∧ (∀d:C. d ∈ Θ ⇒ d ∈ Γ)",
										BySets(inside))
									toY := e.Have(
										"off S every block of the state of Θ carries Y's labels",
										"∀d:C. ∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ «state»(Θ, d, e).labels(t) = Y(e).labels(t)",
										Derive(func(f *Argument) {
											f.FixAs[C]("d")
											f.FixAs[D]("e")
											f.FixAs[B]("t")
											given := f.Assume()
											f.Cases(f.TermAs[Bool]("d ∈ Θ"))
											f.When(
												"a block run holds X(d), which keeps Y's labels off S",
												func(g *Argument, run Fact) {
													g.Show(
														"X(d, e) carries Y(e)'s labels there",
														By(Normalized, run, given, cIn, offS))
												})
											f.Otherwise(
												"a block not run holds Y",
												func(g *Argument, notRun Fact) {
													g.Show(
														"Y(e) itself",
														By(notRun))
												})
										}))
									blocksOn := e.Have(
										"every block of the state of Θ lies on T",
										"∀d:C. ∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «state»(Θ, d, e))",
										Derive(func(f *Argument) {
											f.FixAs[C]("d")
											f.FixAs[D]("e")
											inP := f.Assume()
											f.Cases(f.TermAs[Bool]("d ∈ Θ"))
											f.When(
												"a block run holds X(d)",
												func(g *Argument, run Fact) {
													g.Show(
														"X(d, e) lies on T",
														By(Normalized, run, inP, cIn, onX))
												})
											f.Otherwise(
												"a block not run holds Y",
												func(g *Argument, notRun Fact) {
													g.Show(
														"Y(e) lies on T",
														By(notRun, inP, onY))
												})
										}))
									blocksFormat := e.Have(
										"and in one format",
										"∀d:C. ∀e f:D. e ∈ P ∧ f ∈ P ⇒ «state»(Θ, d, e).labels = «state»(Θ, d, f).labels",
										Derive(func(f *Argument) {
											f.FixAs[C]("d")
											f.FixAs[D]("e")
											f.FixAs[D]("f")
											both := f.Assume()
											f.Cases(f.TermAs[Bool]("d ∈ Θ"))
											f.When(
												"a block run holds X(d), of one format",
												func(g *Argument, run Fact) {
													g.Show(
														"X(d, e) and X(d, f) carry the same labels",
														By(Normalized, run, both, cIn, formatX))
												})
											f.Otherwise(
												"a block not run holds Y, of one format",
												func(g *Argument, notRun Fact) {
													g.Show(
														"Y(e) and Y(f) carry the same labels",
														By(notRun, both, formats))
												})
										}))
									blocksUniform := e.Have(
										"off S all blocks of the state of Θ carry the same labels",
										"∀d dʹ:C. ∀e:D. ∀t:B. e ∈ P ∧ t ∉ S ⇒ «state»(Θ, d, e).labels(t) = «state»(Θ, dʹ, e).labels(t)",
										By(toY))
									restrictionC := e.Have(
										"block c of the state of Θ holds Y, which restricts to X(c)",
										"simultaneous_restriction(K, ν, S, P, X(c), «state»(Θ, c))",
										stateC.Rw(),
										By(cIn, restrictions))
									chained := e.Have(
										"block c runs from Y to X(c) with the others held",
										"reflexive_transitive_closure(«stepOn»(T), "+
											"    λe:D. «mixedAt»(«moved»(«state»(Θ), c, X(c)), e), "+
											"    λe:D. «mixedAt»(«state»(Θ), e))",
										By(
											isField,
											oneIntegral,
											within,
											onQ,
											sameQ,
											controlled,
											blocksOn,
											blocksFormat,
											blocksUniform,
											restrictionC,
											At(
												chainLift,
												K,
												ν,
												S,
												T,
												P,
												Q,
												κ,
												ϑ,
												e.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«state»(Θ)"),
												c,
												e.TermAs[Fun[D, SiteTensor[A, B]]]("X(c)"))))
									lifted := e.Have(
										"so the state of Θ with c reaches the state of Θ",
										"reflexive_transitive_closure(«stepOn»(T), "+
											"    λe:D. «mixedAt»(«state»(insert(c, Θ)), e), "+
											"    λe:D. «mixedAt»(«state»(Θ), e))",
										By(
											e.Have(
												"a step of no change to the run of block c",
												"«stepOn»(T, "+
													"    λe:D. «mixedAt»(«state»(insert(c, Θ)), e), "+
													"    λe:D. «mixedAt»(«moved»(«state»(Θ), c, X(c)), e))",
												By(blocksEq)),
											chained,
											closure.ReflexiveTransitiveClosureStep,
											closure.ReflexiveTransitiveClosureTransitive))
									e.Show(
										"and the blocks with those of Θ run before it, Θ lying in Γ",
										By(
											lifted,
											reachedΘ,
											e.Have(
												"Θ lies in Γ",
												"Θ ⊆ Γ",
												BySets(inside)),
											closure.ReflexiveTransitiveClosureTransitive))
								}))))
				}))
			start := a.Have(
				"with no block run the members are the products of Y and Q",
				"∀e:D. e ∈ P ⇒ «mixedAt»(«state»(∅), e) = site_product(field_ring(K), Y(e), Q(e))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					b.Assume()
					everyY := b.Have(
						"every block holds Y(e)",
						"∀d:C. «state»(∅, d, e) = Y(e)",
						Derive(func(c *Argument) {
							c.FixAs[C]("d")
							c.Show(
								"no block is run",
								By(set_basic.NotInEmpty))
						}))
					b.Show(
						"so the member is the product of Y(e) and Q(e)",
						By(
							everyY,
							At(
								productBlocks,
								K,
								Q,
								κ,
								ϑ,
								b.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«state»(∅)"),
								b.TermAs[SiteTensor[A, B]]("Y(e)"),
								e)))
				}))
			end := a.Have(
				"with every block run the members are the products of X(κ(e)) and Q",
				"∀e:D. e ∈ P ⇒ «mixedAt»(«state»(Γ), e) = site_product(field_ring(K), X(κ(e), e), Q(e))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inP := b.Assume()
					member := b.Conjuncts(
						GroupPremises(inP, controls.At(e)),
						"κ(e) is a value of Γ",
						"Q(e) lies on T")
					valueκ := member[0]
					readLabels := b.Have(
						"every block a label of Q(e) reads carries X(κ(e), e)'s labels",
						Statement{
							Binders: "∀t:B. ∀q:(num → num).",
							Hypotheses: []string{
								"q ∈ Q(e).labels(t)",
							},
							Conclusion: "«state»(Γ, ϑ(t, q), e).labels(t) = X(κ(e), e).labels(t)",
						},
						Derive(func(c *Argument) {
							t := c.FixAs[B]("t")
							q := c.FixAs[Fun[Nat, Nat]]("q")
							label := c.Assume()
							c.Cases(c.TermAs[Bool]("t ∈ S"))
							c.When(
								"on S the label reads a value of Γ, whose block carries X's format",
								func(f *Argument, inS Fact) {
									f.Show(
										"X(ϑ(t, q), e) and X(κ(e), e) carry the same labels",
										By(Normalized, inS, label, inP, valueκ, reads.At(e, t, q), formatX))
								})
							c.Otherwise(
								"off S every block carries Y(e)'s labels, as X(κ(e), e) does",
								func(f *Argument, outS Fact) {
									f.Show(
										"X's and Y's labels agree off S",
										By(Normalized, outS, inP, valueκ, offS))
								})
						}))
					b.Show(
						"so the member is the product of X(κ(e), e) and Q(e)",
						By(
							readLabels,
							valueκ,
							At(
								productBlocks,
								K,
								Q,
								κ,
								ϑ,
								b.TermAs[Fun2[C, D, SiteTensor[A, B]]]("«state»(Γ)"),
								b.TermAs[SiteTensor[A, B]]("X(κ(e), e)"),
								e)))
				}))
			reached := a.Have(
				"running every block of Γ, the members reach those with none run",
				"reflexive_transitive_closure(«stepOn»(T), "+
					"    λe:D. «mixedAt»(«state»(Γ), e), "+
					"    λe:D. «mixedAt»(«state»(∅), e))",
				By(
					grown.At(Γ),
					finiteΓ,
					a.Have(
						"Γ lies in itself",
						"Γ ⊆ Γ",
						BySets())))
			sourceOn := a.Have(
				"with none run the members are products of tensors on T, so on T",
				"∀e:D. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «mixedAt»(«state»(∅), e))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inP := b.Assume()
					b.Show(
						"the product of Y(e) and Q(e)",
						By(
							GroupPremises(inP, start.At(e)),
							GroupPremises(inP, onY.At(e)),
							GroupPremises(inP, onQ.At(e)),
							site_tensor.ProductOn.Read(ringK)))
				}))
			restricted := a.Have(
				"so they restrict to the members with every block run",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    T, "+
					"    P, "+
					"    λe:D. «mixedAt»(«state»(Γ), e), "+
					"    λe:D. «mixedAt»(«state»(∅), e))",
				By(sourceOn, reached, SimultaneousRestrictionDef))
			a.Show(
				"which are the products of X(κ(e)) and Q, those with none run the products of Y and Q",
				By(
					restricted,
					start,
					end,
					At(
						SimultaneousRestrictionOnIndexSet,
						K,
						ν,
						T,
						P,
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. «mixedAt»(«state»(Γ), e)"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. «mixedAt»(«state»(∅), e)"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_product(field_ring(K), X(κ(e), e), Q(e))"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_product(field_ring(K), Y(e), Q(e))"))))
		})
	}),
})}
