package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// NormalizedSpectrumCompact — on finitely many sites, at least one, the
// normalized spectrum is compact in the topology of pointwise convergence on
// the tensors on the sites. It lies in the box of the price bounds, compact by
// Tychonoff, and it is closed there: it is cut out by the five laws of a
// spectrum, each an equation or an inequality between evaluations at one or
// two tensors, and evaluation at a tensor is continuous.
var NormalizedSpectrumCompact = normalizedSpectrumCompactThm{family.Add(registry.ProofEntry{
	Name:    "NormalizedSpectrumCompact",
	Key:     "prop_1765ecd186470d5a",
	Reading: "The normalized tensor spectrum is compact in its product topology.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
		},
		Conclusion: "compact_in(spectrum_topology(R, J), compact_spectrum(R, J))",
		Abbrev: Abbrev{
			{Name: "onJ", Text: "{X:site_tensor(A, B) | site_tensor_on(R, J, X)}"},
			{Name: "prices", Text: "indexed_product_topology(«onJ», " +
				"    λX:site_tensor(A, B). &0, " +
				"    λX:site_tensor(A, B). real_topology)"},
			{Name: "words", Text: "λX:site_tensor(A, B). indexed_functions(J, λs:B. λk:num. 0, X.labels)"},
			{Name: "box", Text: "indexed_functions(«onJ», " +
				"    λX:site_tensor(A, B). &0, " +
				"    λX:site_tensor(A, B). ⟦&0, &card(«words»(X))⟧)"},
			{Name: "nonnegativity", Text: "λf:(site_tensor(A, B) → real). ∀T:site_tensor(A, B). " +
				"    site_tensor_on(R, J, T) ⇒ &0 ≤ f(T)"},
			{Name: "unitPrice", Text: "λf:(site_tensor(A, B) → real). f(site_unit(R)) = &1"},
			{Name: "monotonicity", Text: "λf:(site_tensor(A, B) → real). ∀T U:site_tensor(A, B). " +
				"    site_restriction(R, J, T, U) ⇒ f(T) ≤ f(U)"},
			{Name: "multiplicativity", Text: "λf:(site_tensor(A, B) → real). ∀T U:site_tensor(A, B). " +
				"    site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ⇒ f(site_product(R, T, U)) = f(T) * f(U)"},
			{Name: "additivity", Text: "λf:(site_tensor(A, B) → real). ∀T U:site_tensor(A, B). " +
				"    site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ⇒ " +
				"    f(site_direct_sum(R, J, T, U)) = f(T) + f(U)"},
			{Name: "nonnegative", Text: "{f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ «nonnegativity»(f)}"},
			{Name: "unitValue", Text: "{f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ «unitPrice»(f)}"},
			{Name: "monotone", Text: "{f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ «monotonicity»(f)}"},
			{Name: "multiplicative", Text: "{f:site_tensor(A, B) → real | " +
				"    f ∈ ⋃«prices» ∧ «multiplicativity»(f)}"},
			{Name: "additive", Text: "{f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ «additivity»(f)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Where a test holds at every pair related by G is closed when each
		// such test cuts out a closed set: intersect over the second index,
		// then over the first.
		closedWherePairs := ctx.Lemma(Statement{
			Binders: "∀T:set(set(A)). ∀G:(B → B → bool). ∀P:(B → B → A → bool).",
			Hypotheses: []string{
				"is_topology(T)",
				"∀x y:B. G(x, y) ⇒ closed_in({v:A | v ∈ ⋃T ∧ P(x, y, v)})",
			},
			Conclusion: "closed_in({v:A | v ∈ ⋃T ∧ (∀x y:B. G(x, y) ⇒ P(x, y, v))})",
		}, func(
			a *Argument,
			T *Expr[Set[Set[A]]],
			G *Arrow2[B, B, Bool],
			P *Expr[Fun3[B, B, A, Bool]],
			topology topological_space.IsTopologyFact[on.T],
			closedTests Fact,
		) {
			atFirst := a.Have(
				"at each x, the tests at the pairs (x, y) related by G cut out a closed set",
				"∀x:B. closed_in(T, {v:A | v ∈ ⋃T ∧ (∀y:B. G(x, y) ⇒ P(x, y, v))})",
				Derive(func(b *Argument) {
					b.FixAs[B]("x")
					b.Show(
						"intersect over the y related to x",
						By(
							closedTests,
							topological_space.ClosedWhereAll.Read(topology).At(
								b.TermAs[Set[B]]("{y:B | G(x, y)}"), b.TermAs[Fun2[B, A, Bool]]("λy:B. λv:A. P(x, y, v)"))))
				}))
			a.Show(
				"intersect over x",
				BySets(
					atFirst,
					topological_space.ClosedWhereAll.Read(topology).At(
						a.TermAs[Set[B]]("𝕌"), a.TermAs[Fun2[B, A, Bool]]("λx:B. λv:A. ∀y:B. G(x, y) ⇒ P(x, y, v)"))))
		})
		// A point lies in five sets cut out of one set V by conditions exactly
		// when it lies in V and meets the five conditions.
		meetConditions := ctx.Lemma("∀V:set(A). ∀p q r s t:(A → bool). ∀x:A. "+
			"    x ∈ "+
			"    {v:A | v ∈ V ∧ p(v)} ∩ "+
			"    {v:A | v ∈ V ∧ q(v)} ∩ "+
			"    {v:A | v ∈ V ∧ r(v)} ∩ "+
			"    {v:A | v ∈ V ∧ s(v)} ∩ "+
			"    {v:A | v ∈ V ∧ t(v)} ⇔ "+
			"    x ∈ V ∧ p(x) ∧ q(x) ∧ r(x) ∧ s(x) ∧ t(x)",
			func(a *Argument, V, p, q, r, s, t *Expr[Set[A]], x *Expr[A]) {
				a.Show(
					"an intersection is met where each of its sets is",
					BySets())
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			finiteJ, nonempty Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			onJ := a.TermAs[Set[SiteTensor[A, B]]]("«onJ»")
			zero := a.TermAs[Fun[SiteTensor[A, B], Real]]("λX:site_tensor(A, B). &0")
			lines := a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]]("λX:site_tensor(A, B). real_topology")
			prices := a.TermAs[Set[Set[Fun[SiteTensor[A, B], Real]]]]("«prices»")
			box := a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«box»")
			spectrum := a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(R, J)")
			pairs := ctx.AtTypeVars(
				closedWherePairs,
				TypeBinder.BindA[Fun[SiteTensor[A, B], Real]](),
				TypeBinder.BindB[SiteTensor[A, B]]())
			inBox := a.Have(
				"the normalized spectrum lies in the box: on J a point is priced "+
					"between zero and the number of words, and off J it vanishes",
				"compact_spectrum(R, J) ⊆ «box»",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[SiteTensor[A, B], Real]]("f")
					point := b.Assume()
					normalized := b.Have(
						"f is a spectral point vanishing off the tensors on J",
						"asymptotic_spectrum(R, J, f) ∧ (∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ f(T) = &0)",
						BySets(point, CompactSpectrumDef.At(ring, J)))
					onSites := b.Have(
						"at a tensor T on J, f(T) lies between zero and the number of words of T",
						"∀T:site_tensor(A, B). site_tensor_on(R, J, T) ⇒ f(T) ∈ ⟦&0, &card(«words»(T))⟧",
						Derive(func(d *Argument) {
							T := d.FixAs[SiteTensor[A, B]]("T")
							onT := d.Assume()
							d.Show(
								"by the price bounds of a spectral point",
								By(
									nonempty,
									onT,
									normalized,
									asymptotic_spectrum.SpectralPriceBounds.Read(R).At(J, f, T),
									real_topology.ClosedIntervalMembership))
						}))
					b.Show(
						"so f is a point of the box",
						BySets(
							normalized,
							onSites,
							At(
								indexed_functions.IndexedFunctionsDef.Inst(
									TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
								onJ,
								zero,
								b.TermAs[Fun2[SiteTensor[A, B], Real, Bool]]("λX:site_tensor(A, B). ⟦&0, &card(«words»(X))⟧"))))
				}))
			topology := a.Have(
				"the product of real lines over the tensors on J is a topology",
				"is_topology(«prices»)",
				By(
					At(
						product_topology.IndexedProductTopology.Inst(
							TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
						onJ,
						zero,
						lines)))
			evaluation := a.Have(
				"evaluation at a tensor on J is continuous, a coordinate projection",
				Statement{
					Binders:    "∀T:site_tensor(A, B).",
					Hypotheses: []string{"site_tensor_on(R, J, T)"},
					Conclusion: "continuous_map(«prices», real_topology, λf:(site_tensor(A, B) → real). f(T))",
				},
				Derive(func(b *Argument) {
					T := b.FixAs[SiteTensor[A, B]]("T")
					onT := b.Assume()
					b.Show(
						"the projection to the coordinate at T",
						By(
							onT,
							At(
								product_topology.IndexedProjectionContinuous.Inst(
									TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
								onJ,
								zero,
								lines,
								T)))
				}))
			nonnegative := a.Have(
				"nonnegativity at the tensors on J is a closed condition",
				"closed_in(«prices», «nonnegative»)",
				Derive(func(b *Argument) {
					atEach := b.Have(
						"at a tensor T on J, f(T) ≥ 0 compares evaluation at T with the constant zero",
						Statement{
							Binders:    "∀T:site_tensor(A, B).",
							Hypotheses: []string{"site_tensor_on(R, J, T)"},
							Conclusion: "closed_in(«prices», {f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ &0 ≤ f(T)})",
						},
						Derive(func(d *Argument) {
							T := d.FixAs[SiteTensor[A, B]]("T")
							onT := d.Assume()
							d.Show(
								"both are continuous",
								By(
									topology,
									onT,
									evaluation.At(T),
									real_valued.ContinuousRealConstant.At(prices, d.TermAs[Real]("&0")),
									real_valued.ClosedWhereLessEq.At(
										prices,
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). &0"),
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)"))))
						}))
					b.Show(
						"intersect over the tensors on J",
						By(
							atEach,
							topological_space.ClosedWhereAll.Read(topology).At(
								onJ,
								b.TermAs[Fun2[SiteTensor[A, B], Fun[SiteTensor[A, B], Real], Bool]](
									"λT:site_tensor(A, B). λf:(site_tensor(A, B) → real). &0 ≤ f(T)"))))
				}))
			unitValue := a.Have(
				"the value one at the unit tensor, a tensor on J, is a closed condition",
				"closed_in(«prices», «unitValue»)",
				By(
					topology,
					finiteJ,
					site_tensor.UnitOn.Read(R).At(J),
					evaluation.At(a.TermAs[SiteTensor[A, B]]("site_unit(R)")),
					real_valued.ContinuousRealConstant.At(prices, a.TermAs[Real]("&1")),
					real_valued.ClosedWhereEq.At(
						prices,
						a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(site_unit(R))"),
						a.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). &1"))))
			monotone := a.Have(
				"monotonicity under restriction is a closed condition",
				"closed_in(«prices», «monotone»)",
				Derive(func(b *Argument) {
					atPairs := b.Have(
						"where T is a restriction of U, f(T) ≤ f(U) compares evaluations at two tensors on J",
						Statement{
							Binders:    "∀T U:site_tensor(A, B).",
							Hypotheses: []string{"site_restriction(R, J, T, U)"},
							Conclusion: "closed_in(«prices», {f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ f(T) ≤ f(U)})",
						},
						Derive(func(d *Argument) {
							T := d.FixAs[SiteTensor[A, B]]("T")
							U := d.FixAs[SiteTensor[A, B]]("U")
							restriction := d.Assume()
							d.Show(
								"both evaluations are continuous",
								By(
									topology,
									restriction,
									site_tensor.RestrictionOn.Read(R).At(J, T, U),
									site_tensor.SiteRestrictionDef.At(ring, J, T, U),
									evaluation.At(T),
									evaluation.At(U),
									real_valued.ClosedWhereLessEq.At(
										prices,
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)"),
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(U)"))))
						}))
					b.Show(
						"intersect over the restrictions",
						By(
							topology,
							atPairs,
							At(
								pairs,
								prices,
								b.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
									"λT U:site_tensor(A, B). site_restriction(R, J, T, U)"),
								b.TermAs[Fun3[SiteTensor[A, B], SiteTensor[A, B], Fun[SiteTensor[A, B], Real], Bool]](
									"λT U:site_tensor(A, B). λf:(site_tensor(A, B) → real). f(T) ≤ f(U)"))))
				}))
			multiplicative := a.Have(
				"multiplicativity on the tensors on J is a closed condition",
				"closed_in(«prices», «multiplicative»)",
				Derive(func(b *Argument) {
					atPairs := b.Have(
						"for tensors T and U on J, f(T ⊗ U) = f(T)·f(U) compares continuous functions, T ⊗ U being on J",
						Statement{
							Binders:    "∀T U:site_tensor(A, B).",
							Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
							Conclusion: "closed_in(«prices», " +
								"    {f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ f(site_product(R, T, U)) = f(T) * f(U)})",
						},
						Derive(func(d *Argument) {
							T := d.FixAs[SiteTensor[A, B]]("T")
							U := d.FixAs[SiteTensor[A, B]]("U")
							both := d.Assume()
							atT := d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)")
							atU := d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(U)")
							times := d.Have(
								"the product of the evaluations at T and at U is continuous",
								"continuous_map(«prices», real_topology, λf:(site_tensor(A, B) → real). f(T) * f(U))",
								By(
									topology,
									both,
									evaluation.At(T),
									evaluation.At(U),
									real_valued.ContinuousRealMul.At(prices, atT, atU)))
							d.Show(
								"compare it with evaluation at T ⊗ U",
								By(
									topology,
									both,
									times,
									site_tensor.ProductOn.Read(R).At(J, T, U),
									evaluation.At(d.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")),
									real_valued.ClosedWhereEq.At(
										prices,
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
											"λf:(site_tensor(A, B) → real). f(site_product(R, T, U))"),
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
											"λf:(site_tensor(A, B) → real). f(T) * f(U)"))))
						}))
					b.Show(
						"intersect over the pairs of tensors on J",
						By(
							topology,
							atPairs,
							At(
								pairs,
								prices,
								b.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
									"λT U:site_tensor(A, B). site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U)"),
								b.TermAs[Fun3[SiteTensor[A, B], SiteTensor[A, B], Fun[SiteTensor[A, B], Real], Bool]](
									"λT U:site_tensor(A, B). λf:(site_tensor(A, B) → real). f(site_product(R, T, U)) = f(T) * f(U)"))))
				}))
			additive := a.Have(
				"additivity on the tensors on J is a closed condition",
				"closed_in(«prices», «additive»)",
				Derive(func(b *Argument) {
					atPairs := b.Have(
						"for tensors T and U on J, f(T ⊕ U) = f(T) + f(U) compares continuous functions, T ⊕ U being on J",
						Statement{
							Binders:    "∀T U:site_tensor(A, B).",
							Hypotheses: []string{"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)"},
							Conclusion: "closed_in(«prices», " +
								"    {f:site_tensor(A, B) → real | f ∈ ⋃«prices» ∧ f(site_direct_sum(R, J, T, U)) = f(T) + f(U)})",
						},
						Derive(func(d *Argument) {
							T := d.FixAs[SiteTensor[A, B]]("T")
							U := d.FixAs[SiteTensor[A, B]]("U")
							both := d.Assume()
							atT := d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)")
							atU := d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(U)")
							plus := d.Have(
								"the sum of the evaluations at T and at U is continuous",
								"continuous_map(«prices», real_topology, λf:(site_tensor(A, B) → real). f(T) + f(U))",
								By(
									topology,
									both,
									evaluation.At(T),
									evaluation.At(U),
									real_valued.ContinuousRealAdd.At(prices, atT, atU)))
							d.Show(
								"compare it with evaluation at T ⊕ U",
								By(
									topology,
									both,
									plus,
									site_tensor.DirectSumOn.Read(R).At(J, T, U),
									evaluation.At(d.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")),
									real_valued.ClosedWhereEq.At(
										prices,
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
											"λf:(site_tensor(A, B) → real). f(site_direct_sum(R, J, T, U))"),
										d.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]](
											"λf:(site_tensor(A, B) → real). f(T) + f(U)"))))
						}))
					b.Show(
						"intersect over the pairs of tensors on J",
						By(
							topology,
							atPairs,
							At(
								pairs,
								prices,
								b.TermAs[Fun2[SiteTensor[A, B], SiteTensor[A, B], Bool]](
									"λT U:site_tensor(A, B). site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U)"),
								b.TermAs[Fun3[SiteTensor[A, B], SiteTensor[A, B], Fun[SiteTensor[A, B], Real], Bool]](
									"λT U:site_tensor(A, B). λf:(site_tensor(A, B) → real). "+
										"    f(site_direct_sum(R, J, T, U)) = f(T) + f(U)"))))
				}))
			points := a.Have(
				"the points of the product are the functions vanishing off the tensors on J",
				"∀f:(site_tensor(A, B) → real). "+
					"    f ∈ ⋃«prices» ⇔ (∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ f(T) = &0)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[SiteTensor[A, B], Real]]("f")
					b.Show(
						"a point of the product takes the padding value zero off its indices",
						Simp(
							Fwd(real_topology.RealSpace),
							Fwd(product_topology.IndexedProductCarrier),
							Fwd(indexed_functions.IndexedFunctionsDef)),
						SetTacMembership())
				}))
			laws := a.Have(
				"the normalized spectrum is where the five laws of a spectrum hold among the points of the product",
				"compact_spectrum(R, J) = «nonnegative» ∩ «unitValue» ∩ «monotone» ∩ «multiplicative» ∩ «additive»",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					f := b.FixAs[Fun[SiteTensor[A, B], Real]]("f")
					normalized := b.Have(
						"f is normalized when it is a spectral point vanishing off the tensors on J",
						"f ∈ compact_spectrum(R, J) ⇔ "+
							"asymptotic_spectrum(R, J, f) ∧ (∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ f(T) = &0)",
						Simp(Fwd(CompactSpectrumDef)),
						BySets())
					b.Show(
						"vanishing off J is being a point of the product, and the five laws are those of a spectral point",
						normalized.Rw(),
						points.At(f).RwRev(),
						Simp(
							Fwd(ctx.AtTypeVars(meetConditions, TypeBinder.BindA[Fun[SiteTensor[A, B], Real]]())),
							Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
						Basic())
				}))
			closed := a.Have(
				"so the normalized spectrum is closed, an intersection of five closed sets",
				"closed_in(«prices», compact_spectrum(R, J))",
				By(
					laws,
					nonnegative,
					unitValue,
					monotone,
					multiplicative,
					additive,
					At(
						topological_space.InterClosed.Read(topology),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«nonnegative»"),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«unitValue»")),
					At(
						topological_space.InterClosed.Read(topology),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«nonnegative» ∩ «unitValue»"),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«monotone»")),
					At(
						topological_space.InterClosed.Read(topology),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«nonnegative» ∩ «unitValue» ∩ «monotone»"),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«multiplicative»")),
					At(
						topological_space.InterClosed.Read(topology),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]](
							"«nonnegative» ∩ «unitValue» ∩ «monotone» ∩ «multiplicative»"),
						a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("«additive»"))))
			compactInPrices := a.Have(
				"a closed subset of the compact box, the normalized spectrum is compact in the product",
				"compact_in(«prices», compact_spectrum(R, J))",
				By(
					closed,
					inBox,
					real_topology.IntervalBoxCompact.At(
						onJ, zero, zero, a.TermAs[Fun[SiteTensor[A, B], Real]]("λX:site_tensor(A, B). &card(«words»(X))")),
					compact.ClosedSubsetCompact.At(prices, box, spectrum)))
			a.Show(
				"and so in its own subspace topology",
				Simp(Fwd(SpectrumTopologyDef)),
				By(compactInPrices, compact.CompactInOwnSubtopology.At(prices, spectrum)))
		})
	}),
})}

// ZeroPaddedSpectrum — a spectral point padded by zero off the tensors on the
// sites is a point of the normalized spectrum: the laws of a spectrum only read
// tensors on the sites, where the padding agrees with the point.
var ZeroPaddedSpectrum = zeroPaddedSpectrumThm{family.Add(registry.ProofEntry{
	Name: "ZeroPaddedSpectrum",
	Key:  "prop_afbabbdc735fb6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"finite(J)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "(λT:site_tensor(A, B). COND(site_tensor_on(R, J, T), f(T), &0)) ∈ " +
			"compact_spectrum(R, J)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		f *Arrow[SiteTensor[A, B], Real],
		finiteJ, spectrum Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		_, paddedDef := a.LetAs[Fun[SiteTensor[A, B], Real]](
			"padded", "λT:site_tensor(A, B). COND(site_tensor_on(R, J, T), f(T), &0)")
		agrees := a.Have(
			"the padding agrees with f on the tensors on J",
			"∀T:site_tensor(A, B). site_tensor_on(R, J, T) ⇒ padded(T) = f(T)",
			By(paddedDef))
		vanishes := a.Have(
			"the padding vanishes off the tensors on J",
			"∀T:site_tensor(A, B). ¬site_tensor_on(R, J, T) ⇒ padded(T) = &0",
			By(paddedDef))
		paddedSpectrum := a.Have(
			"the padding satisfies the laws of a spectrum, which only read tensors on J",
			"asymptotic_spectrum(R, J, padded)",
			Simp(Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
			SplitConjAll(
				Case(
					"it is nonnegative on the tensors on J",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						onT := b.Assume()
						b.Show(
							"f is nonnegative there",
							By(Normalized, onT, agrees.At(T), spectrum, asymptotic_spectrum.SpectralNonneg.At(ring, J, f, T)))
					})),
				Case(
					"it is one at the unit tensor, which is a tensor on J",
					By(
						Normalized,
						finiteJ,
						R,
						spectrum,
						agrees.At(a.TermAs[SiteTensor[A, B]]("site_unit(R)")),
						site_tensor.UnitOn.Read(R).At(J),
						asymptotic_spectrum.SpectralUnit.At(ring, J, f))),
				Case(
					"it is monotone under restriction, whose two ends are tensors on J",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						restriction := b.Assume()
						b.Show(
							"f is monotone under the restriction",
							By(
								restriction,
								R,
								spectrum,
								agrees.At(T),
								agrees.At(U),
								site_tensor.RestrictionOn.Read(R).At(J, T, U),
								site_tensor.SiteRestrictionDef.At(ring, J, T, U),
								asymptotic_spectrum.SpectralMonotone.At(ring, J, f, T, U)))
					})),
				Case(
					"it is multiplicative on tensors on J, whose product is on J",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						b.Show(
							"f is multiplicative there",
							By(
								onBoth,
								R,
								spectrum,
								agrees.At(T),
								agrees.At(U),
								agrees.At(b.TermAs[SiteTensor[A, B]]("site_product(R, T, U)")),
								site_tensor.ProductOn.Read(R).At(J, T, U),
								asymptotic_spectrum.SpectralProduct.At(ring, J, f, T, U)))
					})),
				Case(
					"it is additive on tensors on J, whose direct sum is on J",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						U := b.FixAs[SiteTensor[A, B]]("U")
						onBoth := b.Assume()
						b.Show(
							"f is additive there",
							By(
								onBoth,
								R,
								spectrum,
								agrees.At(T),
								agrees.At(U),
								agrees.At(b.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")),
								site_tensor.DirectSumOn.Read(R).At(J, T, U),
								asymptotic_spectrum.SpectralDirectSum.At(ring, J, f, T, U)))
					}))))
		a.Show(
			"a spectral point vanishing off the tensors on J is normalized",
			Simp(Fwd(CompactSpectrumDef)),
			BySets(Normalized, paddedSpectrum, vanishes))
	}),
})}

// NormalizedSpectrumSpace — on finitely many sites, at least one, the normalized
// spectrum with the topology of pointwise convergence on tensors is a compact
// Hausdorff space on which evaluation at every tensor is continuous: it is a
// subspace of a product of real lines, one for each tensor on the sites, and
// its compactness is NormalizedSpectrumCompact above.
var NormalizedSpectrumSpace = normalizedSpectrumSpaceThm{family.Add(registry.ProofEntry{
	Name: "NormalizedSpectrumSpace",
	Key:  "prop_186262c9a551ca4a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B).",
		Hypotheses: []string{
			"finite(J)",
			"J ≠ ∅",
		},
		Conclusion: "is_topology(spectrum_topology(R, J)) ∧ " +
			"hausdorff(spectrum_topology(R, J)) ∧ " +
			"⋃spectrum_topology(R, J) = compact_spectrum(R, J) ∧ " +
			"compact_in(spectrum_topology(R, J), compact_spectrum(R, J)) ∧ " +
			"(∀T:site_tensor(A, B). " +
			"    site_tensor_on(R, J, T) ⇒ " +
			"    continuous_map(spectrum_topology(R, J), real_topology, λf:(site_tensor(A, B) → real). f(T)))",
	}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], finiteJ, nonempty Fact) {
		ring := a.TermAs[RingOps[A]]("R")
		admissible, admissibleDef := a.LetAs[Set[SiteTensor[A, B]]](
			"admissibleTensors", "{T:site_tensor(A, B) | site_tensor_on(R, J, T)}")
		product, productDef := a.LetAs[Set[Set[Fun[SiteTensor[A, B], Real]]]](
			"coordinateProductTopology",
			"indexed_product_topology(admissibleTensors, "+
				"    λT:site_tensor(A, B). &0, "+
				"    λT:site_tensor(A, B). real_topology)")
		zeroCoordinate := a.TermAs[Fun[SiteTensor[A, B], Real]]("λT:site_tensor(A, B). &0")
		realFactor := a.TermAs[Fun2[SiteTensor[A, B], Set[Real], Bool]](
			"λT:site_tensor(A, B). real_topology")
		spectrum := a.TermAs[Set[Fun[SiteTensor[A, B], Real]]]("compact_spectrum(R, J)")
		subspace := a.Have(
			"the spectrum topology is the subspace of the coordinate product on the normalized spectrum",
			"spectrum_topology(R, J) = subtopology(coordinateProductTopology, compact_spectrum(R, J))",
			By(admissibleDef, productDef, SpectrumTopologyDef.At(ring, J)))
		productTopology := a.Have(
			"the coordinate product is a topology",
			"is_topology(coordinateProductTopology)",
			By(
				Normalized,
				productDef,
				At(
					product_topology.IndexedProductTopology.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
					admissible,
					zeroCoordinate,
					realFactor)))
		productHausdorff := a.Have(
			"a product of real lines is Hausdorff",
			"hausdorff(coordinateProductTopology)",
			By(
				productDef,
				At(
					product_topology.IndexedHausdorff.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
					admissible,
					zeroCoordinate,
					realFactor),
				real_topology.RealHausdorff))
		productCarrier := a.Have(
			"the points of the product are the functions vanishing off the tensors on J",
			"⋃coordinateProductTopology = "+
				"indexed_functions(admissibleTensors, λT:site_tensor(A, B). &0, λT:site_tensor(A, B). 𝕌)",
			By(
				productDef,
				At(
					product_topology.IndexedProductCarrier.Inst(
						TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
					admissible,
					zeroCoordinate,
					realFactor),
				real_topology.RealSpace))
		inProduct := a.Have(
			"a normalized point vanishes off the tensors on J, so it is a point of the product",
			"compact_spectrum(R, J) ⊆ ⋃coordinateProductTopology",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[SiteTensor[A, B], Real]]("x")
				inSpectrum := b.Assume()
				b.Do(
					productCarrier.Rw(),
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)))
				vanishes := b.Have(
					"x vanishes off the tensors on J",
					"∀t:site_tensor(A, B). ¬site_tensor_on(R, J, t) ⇒ x(t) = &0",
					BySets(Normalized, inSpectrum, CompactSpectrumDef.At(ring, J)))
				b.Show(
					"so x vanishes off the admissible tensors",
					BySets(Normalized, vanishes, admissibleDef))
			}))
		a.Show(
			"the four properties pass to the subspace, and compactness is the normalized spectrum's",
			SplitConjAll(
				Case(
					"a subspace of a topology is a topology",
					By(
						Normalized,
						subspace,
						productTopology,
						topological_space.SubtopologyTopology.At(product, spectrum))),
				Case(
					"a subspace of a Hausdorff space is Hausdorff",
					By(
						Normalized,
						subspace,
						productHausdorff,
						topological_space.HausdorffSubtopology.At(product, spectrum))),
				Case(
					"the subspace on a subset of the points has that subset as its points",
					By(
						Normalized,
						subspace,
						inProduct,
						topological_space.SubtopologySpaceOfSubset.At(product, spectrum))),
				Case(
					"the normalized spectrum is compact",
					By(R, finiteJ, nonempty, NormalizedSpectrumCompact.Read(R).At(J))),
				Case(
					"evaluation at a tensor on J is a coordinate projection, continuous on the subspace",
					Derive(func(b *Argument) {
						T := b.FixAs[SiteTensor[A, B]]("T")
						onT := b.Assume()
						admissibleT := b.Have(
							"T is an admissible tensor",
							"T ∈ admissibleTensors",
							BySets(Normalized, admissibleDef, onT))
						projection := b.Have(
							"the projection to the coordinate at T is continuous on the product",
							"continuous_map(coordinateProductTopology, real_topology, λf:(site_tensor(A, B) → real). f(T))",
							By(
								Normalized,
								productDef,
								admissibleT,
								At(
									product_topology.IndexedProjectionContinuous.Inst(
										TypeBinder.BindA[Real](), TypeBinder.BindI[SiteTensor[A, B]]()),
									admissible,
									zeroCoordinate,
									realFactor,
									T)))
						b.Show(
							"its restriction to the subspace is continuous",
							By(
								Normalized,
								subspace,
								projection,
								At(
									continuous.FromSubtopology.Inst(
										TypeBinder.BindA[Fun[SiteTensor[A, B], Real]](), TypeBinder.BindB[Real]()),
									product,
									b.TermAs[Set[Set[Real]]]("real_topology"),
									b.TermAs[Fun[Fun[SiteTensor[A, B], Real], Real]]("λf:(site_tensor(A, B) → real). f(T)"),
									spectrum)))
					}))))
	}),
})}
