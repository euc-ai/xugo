package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparatorProgress bounds the next round's loads and, at every k the map is
// sparse at, the number of crossings left after the heavy stars have been
// merged.
var SeparatorProgress = separatorProgressThm{family.Add(registry.ProofEntry{
	Name: "SeparatorProgress",
	Key:  "prop_f5f56db3bc2aa57d",
	Reading: "Merging connected port clusters along heavy stars keeps the clusters connected " +
		"and their loads within 1025 times the old cap, and under quotient sparsity it shrinks the " +
		"Q-scaled crossing count whenever that count exceeds the number of vertices plus m times k.",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀m:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"port_merge(V, σ, p, Q, f)",
			"∀i:num. i ∈ image(p, V) ⇒ «old load»(i) ≤ m",
		},
		Conclusion: "port_clusters(V, σ, «merged labels») ∧ " +
			"(∀i:num. i ∈ image(«merged labels», V) ⇒ port_load(V, σ, «merged labels», Q, i) ≤ 1025 * m) ∧ " +
			"(∀k:num. " +
			"    port_sparse(V, σ, k) ⇒ " +
			"    Q * port_cross(V, σ, p) + 4096 * Q * port_cross(V, σ, «merged labels») ≤ " +
			"    4096 * (Q * port_cross(V, σ, p)) + card(V) + m * k)",
		Abbrev: Abbrev{
			{Name: "old load", Text: "port_load(V, σ, p, Q)"},
			{Name: "merged labels", Text: "λu:num. f(p(u))"},
			{Name: "source label", Text: "λd:prod(num, num). p(fst(d))"},
			{Name: "target label", Text: "λd:prod(num, num). p(fst(σ(d)))"},
			{Name: "leaf source predicate", Text: "λ(T:set(num)) (d:prod(num, num)). " +
				"    «source label»(d) ∈ T ∧ «source label»(d) ≠ «target label»(d)"},
			{Name: "centre to leaf predicate", Text: "λ(T:set(num)) (d:prod(num, num)). " +
				"    «source label»(d) ≠ «target label»(d) ∧ " +
				"    f(«source label»(d)) = «source label»(d) ∧ " +
				"    «target label»(d) ∈ T"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		mergeStar := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀i:num.",
			Hypotheses: []string{"port_merge(V, σ, p, Q, f)", "i ∈ image(p, V)"},
			Conclusion: "(f(i) = i ⇔ port_candidates(V, σ, p, Q, f, i) = ∅) ∧ " +
				"f(i) ∈ image(p, V) ∧ " +
				"(f(i) ≠ i ⇒ port_load(V, σ, p, Q, i) < 1024 * Q * port_multiplicity(V, σ, p, i, f(i)))",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			i *Expr[Nat],
			mergeRule, oldLabel Fact,
		) {
			arg.Cases(arg.TermAs[Bool]("port_candidates(V, σ, p, Q, f, i) = ∅"))
			arg.When(
				"the cluster has no candidate and stays fixed",
				func(part *Argument, noCandidates Fact) {
					mergeChoice := part.Unfolded(mergeRule, PortMergeDef)
					fixed := part.Have(
						"the merge map leaves this label fixed",
						"f(i) = i",
						By(mergeChoice.At(i), noCandidates))
					part.Show(
						"with no candidate the label stays fixed and pays no heavy charge",
						By(Normalized, fixed, noCandidates, oldLabel))
				})
			arg.Otherwise(
				"the cluster goes to its least eligible centre",
				func(part *Argument, hasCandidates Fact) {
					chosen := part.Have(
						"the selected label is an eligible centre",
						"f(i) ∈ port_candidates(V, σ, p, Q, f, i)",
						By(mergeRule, oldLabel, hasCandidates, MergeChoosesCandidate.At(V, σ, p, Q, f, i)))
					candidateConditions := part.Unfolded(chosen, PortCandidatesDef)
					part.Show(
						"a chosen candidate is fixed, distinct, and joined by a heavy edge",
						ByArith(hasCandidates, candidateConditions))
				})
		})

		mergedLabelFixed := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀i:num.",
			Hypotheses: []string{"port_merge(V, σ, p, Q, f)", "i ∈ image(«merged labels», V)"},
			Conclusion: "i ∈ image(p, V) ∧ f(i) = i",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			i *Expr[Nat],
			mergeRule, mergedLabel Fact,
		) {
			u, assigned := arg.ObtainAs[Nat](
				"some vertex u carries the merged label i",
				"∃u:num. u ∈ V ∧ f(p(u)) = i",
				BySets(mergedLabel))
			oldLabel := arg.Have(
				"the old label of u is a label of the old partition",
				"p(u) ∈ image(p, V)",
				BySets(assigned))
			arg.Show(
				"the merge map sends an old label to an old label, and fixes every value it takes",
				By(
					Normalized,
					mergeRule,
					oldLabel,
					assigned,
					At(mergeStar, V, σ, p, Q, f, p.Apply(u)),
					MergeIdempotent.At(V, σ, p, Q, f, p.Apply(u))))
		})

		countFibres := ctx.Lemma(Statement{
			Binders:    "∀S:set(A). ∀T:set(B). ∀g:(A → B).",
			Hypotheses: []string{"finite(S)", "∀x:A. x ∈ S ⇒ g(x) ∈ T"},
			Conclusion: "card(S) = Σ_{y∈T} card({x:A | x ∈ S ∧ g(x) = y})",
		}, func(
			arg *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			g *Arrow[A, B],
			finiteSource, imageInLabels Fact,
		) {
			uniqueLabel := arg.Have(
				"each element has a unique image label",
				"∀x:A. x ∈ S ⇒ ∃!y:B. y ∈ T ∧ g(x) = y",
				Derive(func(part *Argument) {
					x := part.FixAs[A]("x")
					inSource := part.Assume()
					part.Take(part.TermAs[B]("g(x)"))
					part.Show(
						"the image of the element is its unique label",
						By(imageInLabels.At(x), inSource))
				}))
			fibreSizes := arg.Have(
				"each fibre has its stated finite size",
				"∀y:B. y ∈ T ⇒ has_size({x:A | x ∈ S ∧ g(x) = y}, card({x:A | x ∈ S ∧ g(x) = y}))",
				Derive(func(part *Argument) {
					part.FixAs[B]("y")
					part.Assume()
					part.Show(
						"a fibre in the finite source has its cardinality as its size",
						By(
							finiteSource,
							finite_set.FiniteRestrict.At(S, part.TermAs[Set[A]]("λx:A. g(x) = y")),
							cardinality.FiniteHasSize.At(part.TermAs[Set[A]]("{x:A | x ∈ S ∧ g(x) = y}"))))
				}))
			arg.Show(
				"add the sizes of the fibres of the label map",
				By(
					finiteSource,
					uniqueLabel,
					fibreSizes,
					nat_sum.CardByFibres.At(
						S,
						T,
						arg.TermAs[Fun2[A, B, Bool]]("λx:A. λy:B. g(x) = y"),
						arg.TermAs[Fun[B, Nat]]("λy:B. card({x:A | x ∈ S ∧ g(x) = y})"))))
		})

		countLevels := ctx.Lemma(Statement{
			Binders:    "∀S:set(A). ∀w:(A → num). ∀m:num.",
			Hypotheses: []string{"finite(S)", "∀x:A. x ∈ S ⇒ w(x) ≤ m"},
			Conclusion: "(Σ_{x∈S} w(x)) = (Σ_{r<m} card({x:A | x ∈ S ∧ r < w(x)}))",
		}, func(
			arg *Argument,
			S *Expr[Set[A]],
			w *Arrow[A, Nat],
			m *Expr[Nat],
			finiteIndices, weightsBounded Fact,
		) {
			incidenceSizes := arg.Have(
				"each element lies above exactly its weight in levels",
				"∀x:A. x ∈ S ⇒ card({r:num | r < m ∧ r < w(x)}) = w(x)",
				Derive(func(part *Argument) {
					x := part.FixAs[A]("x")
					inIndices := part.Assume()
					weightBound := part.Have(
						"the weight is within the chosen range",
						"w(x) ≤ m",
						By(weightsBounded.At(x), inIndices))
					levelFibre := part.Have(
						"the global cutoff is redundant below this weight",
						"{r:num | r < m ∧ r < w(x)} = {r:num | r < w(x)}",
						Derive(func(detail *Argument) {
							detail.Do(Simp(Fwd(set_basic.Extension)))
							detail.FixAs[Nat]("r")
							detail.Show(
								"every level below this weight is below the global cutoff",
								ByArith(weightBound))
						}))
					part.Show(
						"the number of levels below a weight equals that weight",
						By(levelFibre, num_segment.CardBelowStrict.At(part.TermAs[Nat]("w(x)"))))
				}))
			arg.Show(
				"count incidences first by element and then by level",
				By(
					finiteIndices,
					num_segment.FiniteBelowStrict.At(m),
					incidenceSizes,
					nat_sum.Congruence.At(S, w, arg.TermAs[Fun[A, Nat]]("λx:A. card({r:num | r < m ∧ r < w(x)})")),
					nat_sum.DoubleCounting.At(
						S,
						arg.TermAs[Set[Nat]]("{r:num | r < m}"),
						arg.TermAs[Fun2[A, Nat, Bool]]("λx:A. λr:num. r < w(x)"))))
		})

		finiteMap := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "finite(V) ∧ finite(port_darts(V))",
		}, func(arg *Argument, V *Expr[Set[Nat]], σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]], portMap Fact) {
			arg.Show(
				"a port map has finitely many vertices, and four ports at each",
				By(portMap, port_map.PortMapOnDef.At(V, σ), port_map.PortDartsFinite.At(V)))
		})

		finiteLabels := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "finite(image(p, V))",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			portMap Fact,
		) {
			arg.Show(
				"the labels are the image of the finite vertex set",
				By(portMap, port_map.PortMapOnDef.At(V, σ), finite_set.FiniteImage.At(p, V)))
		})

		reversedDart := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
			Hypotheses: []string{"port_map_on(V, σ)", "d ∈ port_darts(V)"},
			Conclusion: "fst(d) ∈ V ∧ fst(σ(d)) ∈ V ∧ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			d *Expr[Prod[Nat, Nat]],
			portMap, dart Fact,
		) {
			parts := arg.Conjuncts(
				arg.Unfolded(portMap, port_map.PortMapOnDef),
				"V is finite",
				"σ fixes what is not a dart",
				"σ is an involution of the darts")
			arg.Show(
				"σ sends the dart d to a dart and back, and a dart's vertex lies in V",
				By(
					dart,
					parts[2].At(d),
					port_map.PortDartMember.At(V, d),
					port_map.PortDartMember.At(V, arg.TermAs[Prod[Nat, Nat]]("σ(d)"))))
		})

		reverseDarts := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀P R:(prod(num, num) → bool).",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"∀d:prod(num, num). d ∈ port_darts(V) ∧ P(d) ⇒ R(σ(d))",
			},
			Conclusion: "card({d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}) ≤ " +
				"card({d:prod(num, num) | d ∈ port_darts(V) ∧ R(d)})",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			P *Arrow[Prod[Nat, Nat], Bool],
			R *Arrow[Prod[Nat, Nat], Bool],
			portMap, sendsToTarget Fact,
		) {
			darts := arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			source := arg.TermAs[Set[Prod[Nat, Nat]]]("{d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}")
			target := arg.TermAs[Set[Prod[Nat, Nat]]]("{d:prod(num, num) | d ∈ port_darts(V) ∧ R(d)}")
			finiteSelections := arg.Have(
				"both selections are finite subsets of the finite dart set",
				"finite({d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}) ∧ "+
					"finite({d:prod(num, num) | d ∈ port_darts(V) ∧ R(d)})",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(darts, P),
					finite_set.FiniteRestrict.At(darts, R)))
			injective := arg.Have(
				"the reversal is its own left inverse on the source",
				"injective_on({d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}, σ)",
				Derive(func(part *Argument) {
					part.Do(Simp(Fwd(functions.InjectiveOnLeftInverse)))
					part.Take(σ)
					x := part.FixAs[Prod[Nat, Nat]]("x")
					sourceMember := part.Assume()
					part.Show(
						"reversing a selected dart twice recovers it",
						BySets(portMap, At(reversedDart, V, σ, x), sourceMember))
				}))
			imageIncluded := arg.Have(
				"the reversal sends the source into the target",
				"image(σ, {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)}) ⊆ "+
					"{d:prod(num, num) | d ∈ port_darts(V) ∧ R(d)}",
				Derive(func(part *Argument) {
					part.Do(Simp(Fwd(set_image.ImageSubsetIff)))
					x := part.FixAs[Prod[Nat, Nat]]("x")
					sourceMember := part.Assume()
					part.Show(
						"the reversed dart is a dart of the target selection",
						BySets(portMap, At(reversedDart, V, σ, x), sendsToTarget.At(x), sourceMember))
				}))
			arg.Show(
				"injectivity preserves the source count before taking the subset bound",
				ByArith(
					finiteSelections,
					injective,
					imageIncluded,
					cardinality.CardImageInj.At(σ, source),
					cardinality.CardSubset.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("image(σ, {d:prod(num, num) | d ∈ port_darts(V) ∧ P(d)})"),
						target)))
		})

		loadByDarts := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q i:num.",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "port_load(V, σ, p, Q, i) = " +
				"card({v:num | v ∈ V ∧ p(v) = i}) + Q * card(«old boundary»)",
			Abbrev: Abbrev{
				{Name: "old boundary", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) ≠ i}"},
				{Name: "other labels", Text: "image(p, V) ∖ {i}"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			i *Expr[Nat],
			portMap Fact,
		) {
			finiteBoundary := arg.Have(
				"the outgoing boundary is finite",
				"finite(«old boundary»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) = i ∧ «target label»(d) ≠ i"))))
			destinations := arg.Have(
				"each boundary dart has a different destination in the label set",
				"∀d:prod(num, num). d ∈ «old boundary» ⇒ «target label»(d) ∈ «other labels»",
				Derive(func(part *Argument) {
					d := part.FixAs[Prod[Nat, Nat]]("d")
					outgoingDart := part.Assume()
					destinationVertex := part.Have(
						"the dart reversal starts at a vertex of the port map",
						"fst(σ(d)) ∈ V",
						BySets(portMap, outgoingDart, At(reversedDart, V, σ, d)))
					part.Show(
						"the far endpoint has a cluster label different from the source",
						BySets(destinationVertex, outgoingDart))
				}))
			partitionCount := arg.Have(
				"partition boundary darts by destination label",
				"card(«old boundary») = "+
					"sum(«other labels», "+
					"    λj:num. card({d:prod(num, num) | d ∈ «old boundary» ∧ «target label»(d) = j}))",
				By(
					finiteBoundary,
					destinations,
					At(
						countFibres,
						arg.TermAs[Set[Prod[Nat, Nat]]]("«old boundary»"),
						arg.TermAs[Set[Nat]]("«other labels»"),
						arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). «target label»(d)"))))
			multiplicities := arg.Have(
				"each destination fibre has the corresponding multiplicity",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ «other labels»"},
					Conclusion: "card({d:prod(num, num) | d ∈ «old boundary» ∧ «target label»(d) = j}) = " +
						"port_multiplicity(V, σ, p, i, j)",
				},
				Derive(func(part *Argument) {
					j := part.FixAs[Nat]("j")
					differentDestination := part.Assume()
					differentLabel := part.Have(
						"a boundary destination differs from the source",
						"j ≠ i",
						BySets(differentDestination))
					sameDarts := part.Have(
						"the destination fibre is precisely the set counted by multiplicity",
						"{d:prod(num, num) | d ∈ «old boundary» ∧ «target label»(d) = j} = "+
							"{d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) = i ∧ «target label»(d) = j}",
						BySets(differentLabel))
					part.Show(
						"the fibre equality gives the specified multiplicity",
						By(sameDarts, PortMultiplicityDef.At(V, σ, p, i, j)))
				}))
			sumMultiplicity := arg.Have(
				"sum the multiplicities over the possible destinations",
				"sum(«other labels», "+
					"    λj:num. card({d:prod(num, num) | d ∈ «old boundary» ∧ «target label»(d) = j})) = "+
					"sum(«other labels», λj:num. port_multiplicity(V, σ, p, i, j))",
				By(
					multiplicities,
					nat_sum.Congruence.At(
						arg.TermAs[Set[Nat]]("«other labels»"),
						arg.TermAs[Fun[Nat, Nat]](
							"λj:num. card({d:prod(num, num) | d ∈ «old boundary» ∧ «target label»(d) = j})"),
						arg.TermAs[Fun[Nat, Nat]]("λj:num. port_multiplicity(V, σ, p, i, j)"))))
			arg.Show(
				"substitute the boundary count into the load definition",
				By(partitionCount, sumMultiplicity, PortLoadDef.At(V, σ, p, Q, i)))
		})

		multiplicityEdge := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀i j:num.",
			Hypotheses: []string{"port_map_on(V, σ)", "i ≠ j", "0 < port_multiplicity(V, σ, p, i, j)"},
			Conclusion: "∃u v:num. u ∈ V ∧ p(u) = i ∧ v ∈ V ∧ p(v) = j ∧ port_simple(σ, u, v)",
			Abbrev: Abbrev{
				{Name: "joining darts", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j}"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			i *Expr[Nat],
			j *Expr[Nat],
			portMap, distinctLabels, positiveMultiplicity Fact,
		) {
			finiteDarts := arg.Have(
				"the darts between the two labels form a finite set",
				"finite(«joining darts»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) = i ∧ «target label»(d) = j"))))
			nonempty := arg.Have(
				"positive multiplicity gives a nonempty dart fibre",
				"«joining darts» ≠ ∅",
				ByArith(
					finiteDarts,
					positiveMultiplicity,
					PortMultiplicityDef.At(V, σ, p, i, j),
					cardinality.CardEqZero.At(arg.TermAs[Set[Prod[Nat, Nat]]]("«joining darts»"))))
			connectingDart := arg.Have(
				"choose a dart between these labels",
				"∃d:prod(num, num). d ∈ «joining darts»",
				By(nonempty, set_basic.MemberNotEmpty))
			d, inJoiningFibre := arg.UnpackAs[Prod[Nat, Nat]](connectingDart, "d")
			arg.Take(arg.TermAs[Nat]("fst(d)"))
			arg.Take(arg.TermAs[Nat]("fst(σ(d))"))
			validEndpoints := arg.Have(
				"both ends are vertices and the source slot is valid",
				"fst(d) ∈ V ∧ fst(σ(d)) ∈ V ∧ snd(d) < 4",
				BySets(portMap, inJoiningFibre, At(reversedDart, V, σ, d), port_map.PortDartMember.At(V, d)))
			connectingStep := arg.Have(
				"the source slot witnesses the step between its vertices",
				"port_step(σ, fst(d), fst(σ(d)))",
				By(
					validEndpoints,
					port_map.PortStepDef.At(σ, arg.TermAs[Nat]("fst(d)"), arg.TermAs[Nat]("fst(σ(d))")),
					pairs.PairEta.At(d)))
			arg.Show(
				"the connecting step joins distinct vertices and is an edge",
				BySets(
					inJoiningFibre,
					validEndpoints,
					distinctLabels,
					connectingStep,
					port_map.PortSimpleDef.At(σ, arg.TermAs[Nat]("fst(d)"), arg.TermAs[Nat]("fst(σ(d))"))))
		})

		liftReachability := ctx.Lemma(Statement{
			Binders:    "∀U W:set(A). ∀R:(A → A → bool). ∀x y:A.",
			Hypotheses: []string{"U ⊆ W", "graph_reachable(U, R, x, y)"},
			Conclusion: "graph_reachable(W, R, x, y)",
		}, func(
			arg *Argument,
			U *Expr[Set[A]],
			W *Expr[Set[A]],
			R *Arrow2[A, A, Bool],
			x *Expr[A],
			y *Expr[A],
			carrierInclusion, smallerPath Fact,
		) {
			included := arg.Have(
				"each edge of the smaller restricted relation remains an edge",
				"∀a b:A. relation_on(U, R)(a, b) ⇒ relation_on(W, R)(a, b)",
				Derive(func(part *Argument) {
					a := part.FixAs[A]("a")
					b := part.FixAs[A]("b")
					restrictedEdge := part.Assume()
					part.Show(
						"both endpoints of the restricted edge remain in the larger set",
						BySets(
							carrierInclusion,
							restrictedEdge,
							equivalence.RelationOnDef.At(U, R, a, b),
							equivalence.RelationOnDef.At(W, R, a, b)))
				}))
			arg.Show(
				"the larger relation contains the original path",
				By(
					smallerPath,
					included,
					closure.ReflexiveTransitiveClosureMonotone.At(
						arg.TermAs[Fun2[A, A, Bool]]("relation_on(U, R)"),
						arg.TermAs[Fun2[A, A, Bool]]("relation_on(W, R)"),
						x,
						y),
					simple_graph.ReachableDef.At(U, R, x, y),
					simple_graph.ReachableDef.At(W, R, x, y)))
		})

		pathsInOldFibre := ctx.Lemma(Statement{
			Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p f:(num → num). ∀i j x y:num.",
			Hypotheses: []string{
				"port_clusters(V, σ, p)",
				"f(j) = i",
				"x ∈ V",
				"y ∈ V",
				"p(x) = j",
				"p(y) = j",
			},
			Conclusion: "graph_reachable({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ), x, y)",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			f *Arrow[Nat, Nat],
			i *Expr[Nat],
			j *Expr[Nat],
			x *Expr[Nat],
			y *Expr[Nat],
			oldConnected, mergeTarget, startVertex, endVertex, startLabel, endLabel Fact,
		) {
			insideStar := arg.Have(
				"the old fibre is contained in its merged fibre",
				"{v:num | v ∈ V ∧ p(v) = j} ⊆ {v:num | v ∈ V ∧ f(p(v)) = i}",
				BySets(mergeTarget))
			oldName := arg.Have(
				"the old label is the image of the starting vertex",
				"j ∈ image(p, V)",
				BySets(startVertex, startLabel))
			oldFibres := arg.Unfolded(oldConnected, port_map.PortClustersDef)
			oldPath := arg.Have(
				"the old cluster is connected",
				"graph_reachable({v:num | v ∈ V ∧ p(v) = j}, port_simple(σ), x, y)",
				BySets(
					oldFibres.At(j),
					oldName,
					startVertex,
					endVertex,
					startLabel,
					endLabel,
					simple_graph.ConnectedDef.At(
						arg.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ p(v) = j}"),
						arg.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"))))
			arg.Show(
				"lift the old path into its merged fibre",
				By(
					insideStar,
					oldPath,
					At(
						liftReachability,
						arg.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ p(v) = j}"),
						arg.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
						arg.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
						x,
						y)))
		})

		mergedConnected := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num).",
			Hypotheses: []string{"port_map_on(V, σ)", "port_clusters(V, σ, p)", "port_merge(V, σ, p, Q, f)"},
			Conclusion: "port_clusters(V, σ, λu:num. f(p(u)))",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			portMap, oldConnected, mergeRule Fact,
		) {
			oldFibres := arg.Unfolded(oldConnected, port_map.PortClustersDef)
			arg.Do(Unfold(port_map.PortClustersDef))
			i := arg.FixAs[Nat]("i")
			mergedLabel := arg.Assume()
			h, centreRepresentative := arg.ObtainAs[Nat](
				"the new label i is a fixed old label, borne by an old vertex h",
				"∃h:num. h ∈ V ∧ p(h) = i ∧ f(i) = i",
				BySets(mergeRule, mergedLabel, At(mergedLabelFixed, V, σ, p, Q, f, i)))
			pathsToHub := arg.Have(
				"every vertex in the merged fibre can reach its centre representative",
				Statement{
					Binders:    "∀u:num.",
					Hypotheses: []string{"u ∈ {v:num | v ∈ V ∧ f(p(v)) = i}"},
					Conclusion: "graph_reachable({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ), u, h)",
				},
				Derive(func(part *Argument) {
					u := part.FixAs[Nat]("u")
					inMergedFibre := part.Assume()
					vertexData := part.Have(
						"the vertex has the prescribed merged label",
						"u ∈ V ∧ f(p(u)) = i",
						BySets(inMergedFibre))
					part.Cases(part.TermAs[Bool]("p(u) = i"))
					part.When(
						"the vertex is already in the centre fibre",
						func(detail *Argument, inCentreFibre Fact) {
							detail.Show(
								"connectedness inside the centre fibre gives the required path",
								By(
									oldFibres,
									centreRepresentative,
									vertexData,
									inCentreFibre,
									port_map.PortClustersDef.At(V, σ, p),
									At(pathsInOldFibre, V, σ, p, f, i, i, u, h)))
						})
					part.Otherwise(
						"the vertex reaches the centre across its heavy edge",
						func(detail *Argument, inLeafFibre Fact) {
							leafName := detail.Have(
								"the leaf label occurs in the old partition",
								"p(u) ∈ image(p, V)",
								BySets(vertexData))
							heavy := detail.Have(
								"the nonfixed label has a heavy edge to the centre",
								"port_load(V, σ, p, Q, p(u)) < 1024 * Q * port_multiplicity(V, σ, p, p(u), i)",
								By(
									mergeRule,
									vertexData,
									leafName,
									inLeafFibre,
									At(mergeStar, V, σ, p, Q, f, detail.TermAs[Nat]("p(u)"))))
							positive := detail.Have(
								"the heavy multiplicity is positive",
								"0 < port_multiplicity(V, σ, p, p(u), i)",
								ByArith(heavy))
							bridge := detail.Have(
								"choose an edge from the leaf fibre to the centre fibre",
								"∃x y:num. x ∈ V ∧ p(x) = p(u) ∧ y ∈ V ∧ p(y) = i ∧ port_simple(σ, x, y)",
								By(portMap, inLeafFibre, positive, At(multiplicityEdge, V, σ, p, detail.TermAs[Nat]("p(u)"), i)))
							x, y, bridgeEndpoints := detail.Unpack2As[Nat, Nat](bridge, "x", "y")
							leafPath := detail.Have(
								"connect the vertex to the bridge inside its old fibre",
								"graph_reachable({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ), u, x)",
								By(
									oldFibres,
									vertexData,
									bridgeEndpoints,
									port_map.PortClustersDef.At(V, σ, p),
									At(pathsInOldFibre, V, σ, p, f, i, detail.TermAs[Nat]("p(u)"), u, x)))
							centrePath := detail.Have(
								"connect the far end of the bridge to the centre representative",
								"graph_reachable({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ), y, h)",
								By(
									oldFibres,
									centreRepresentative,
									bridgeEndpoints,
									port_map.PortClustersDef.At(V, σ, p),
									At(pathsInOldFibre, V, σ, p, f, i, i, y, h)))
							edgePath := detail.Have(
								"the bridge itself is a path in the merged fibre",
								"graph_reachable({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ), x, y)",
								BySets(
									vertexData,
									centreRepresentative,
									bridgeEndpoints,
									simple_graph.AdjacentReachable.At(
										detail.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
										detail.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
										x,
										y)))
							detail.Show(
								"concatenate the leaf path, the bridge, and the centre path",
								By(
									leafPath,
									edgePath,
									centrePath,
									simple_graph.ReachableTransitive.At(
										detail.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
										detail.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
										u,
										x,
										y),
									simple_graph.ReachableTransitive.At(
										detail.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
										detail.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
										u,
										y,
										h)))
						})
				}))
			symmetric := arg.Have(
				"port reversal makes adjacency symmetric within the merged fibre",
				"symmetric_on({v:num | v ∈ V ∧ f(p(v)) = i}, port_simple(σ))",
				BySets(Normalized, portMap, port_map.PortSimpleSymmetric.At(V, σ), equivalence.SymmetricOnDef))
			arg.Do(Unfold(simple_graph.ConnectedDef))
			u := arg.FixAs[Nat]("u")
			v := arg.FixAs[Nat]("v")
			bothInMergedFibre := arg.Assume()
			arg.Show(
				"join the first route to the reverse of the second route",
				By(
					pathsToHub.At(u),
					pathsToHub.At(v),
					symmetric,
					bothInMergedFibre,
					simple_graph.ReachableTransitive.At(
						arg.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
						arg.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
						u,
						h,
						v),
					simple_graph.ReachableComponent.At(
						arg.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(p(v)) = i}"),
						arg.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
						v,
						h)))
		})

		aggregateLoad := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀S:set(num).",
			Hypotheses: []string{"port_map_on(V, σ)", "finite(S)"},
			Conclusion: "(Σ_{i∈S} «old load»(i)) = card(«selected vertices») + Q * card(«selected crossings»)",
			Abbrev: Abbrev{
				{Name: "selected vertices", Text: "{v:num | v ∈ V ∧ p(v) ∈ S}"},
				{Name: "selected crossings", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) ∈ S ∧ p(fst(d)) ≠ p(fst(σ(d)))}"},
				{Name: "vertex mass", Text: "λi:num. card({v:num | v ∈ V ∧ p(v) = i})"},
				{Name: "crossing degree", Text: "λi:num. " +
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) ≠ i})"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			S *Expr[Set[Nat]],
			portMap, finiteSelection Fact,
		) {
			finiteVertices := arg.Have(
				"the vertices in the selected clusters are finite",
				"finite(«selected vertices»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(V, arg.TermAs[Set[Nat]]("λv:num. p(v) ∈ S"))))
			finiteBoundary := arg.Have(
				"the boundary darts from the selection are finite",
				"finite(«selected crossings»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)"))))
			vertexTotal := arg.Have(
				"partition the vertices by their cluster labels",
				"card(«selected vertices») = sum(S, λi:num. card({v:num | v ∈ «selected vertices» ∧ p(v) = i}))",
				Derive(func(part *Argument) {
					vertexLabels := part.Have(
						"each selected vertex has a label in the selection",
						"∀v:num. v ∈ «selected vertices» ⇒ p(v) ∈ S",
						BySets())
					part.Show(
						"sum the sizes of the selected vertex fibres",
						By(
							finiteVertices,
							vertexLabels,
							At(countFibres, part.TermAs[Set[Nat]]("«selected vertices»"), S, p)))
				}))
			dartTotal := arg.Have(
				"partition the crossings by their source labels",
				"card(«selected crossings») = "+
					"sum(S, λi:num. card({d:prod(num, num) | d ∈ «selected crossings» ∧ «source label»(d) = i}))",
				Derive(func(part *Argument) {
					dartLabels := part.Have(
						"the source label of a selected dart belongs to the selection",
						"∀d:prod(num, num). d ∈ «selected crossings» ⇒ «source label»(d) ∈ S",
						BySets())
					part.Show(
						"sum the counts at the source labels of the selected darts",
						By(
							finiteBoundary,
							dartLabels,
							At(
								countFibres,
								part.TermAs[Set[Prod[Nat, Nat]]]("«selected crossings»"),
								S,
								part.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). «source label»(d)"))))
				}))
			vertexSum := arg.Have(
				"sum the old fibre sizes over the selected labels",
				"sum(S, «vertex mass») = sum(S, λi:num. card({v:num | v ∈ «selected vertices» ∧ p(v) = i}))",
				Derive(func(part *Argument) {
					vertexFibreCounts := part.Have(
						"each selected label retains its full vertex fibre",
						"∀i:num. i ∈ S ⇒ «vertex mass»(i) = card({v:num | v ∈ «selected vertices» ∧ p(v) = i})",
						Derive(func(detail *Argument) {
							detail.FixAs[Nat]("i")
							selectedVertexLabel := detail.Assume()
							vertexFibre := detail.Have(
								"its restricted vertex fibre is its old fibre",
								"{v:num | v ∈ «selected vertices» ∧ p(v) = i} = {v:num | v ∈ V ∧ p(v) = i}",
								BySets(selectedVertexLabel))
							detail.Show(
								"equal vertex fibres have equal cardinalities",
								By(vertexFibre))
						}))
					part.Show(
						"sum the equal vertex counts",
						By(
							vertexFibreCounts,
							nat_sum.Congruence.At(
								S,
								part.TermAs[Fun[Nat, Nat]]("«vertex mass»"),
								part.TermAs[Fun[Nat, Nat]]("λi:num. card({v:num | v ∈ «selected vertices» ∧ p(v) = i})"))))
				}))
			boundarySum := arg.Have(
				"sum the old outgoing dart counts over the selection",
				"sum(S, «crossing degree») = "+
					"sum(S, λi:num. card({d:prod(num, num) | d ∈ «selected crossings» ∧ «source label»(d) = i}))",
				Derive(func(part *Argument) {
					dartFibreCounts := part.Have(
						"the fibre over a selected source counts its entire outgoing boundary",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ S"},
							Conclusion: "«crossing degree»(i) = " +
								"card({d:prod(num, num) | d ∈ «selected crossings» ∧ «source label»(d) = i})",
						},
						Derive(func(detail *Argument) {
							detail.FixAs[Nat]("i")
							selectedSourceLabel := detail.Assume()
							dartFibre := detail.Have(
								"fixing a selected source recovers its old outgoing boundary",
								"{d:prod(num, num) | d ∈ «selected crossings» ∧ «source label»(d) = i} = "+
									"{d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) = i ∧ «target label»(d) ≠ i}",
								BySets(selectedSourceLabel))
							detail.Show(
								"equal source fibres have equal dart counts",
								By(dartFibre))
						}))
					part.Show(
						"sum the equal source-fibre counts",
						By(
							dartFibreCounts,
							nat_sum.Congruence.At(
								S,
								part.TermAs[Fun[Nat, Nat]]("«crossing degree»"),
								part.TermAs[Fun[Nat, Nat]](
									"λi:num. card({d:prod(num, num) | d ∈ «selected crossings» ∧ «source label»(d) = i})"))))
				}))
			loadFormula := arg.Have(
				"each old load adds vertex mass and scaled outgoing crossings",
				"∀i:num. i ∈ S ⇒ «old load»(i) = «vertex mass»(i) + Q * «crossing degree»(i)",
				Derive(func(part *Argument) {
					i := part.FixAs[Nat]("i")
					part.Assume()
					part.Show(
						"write the old load as mass plus scaled boundary",
						By(portMap, At(loadByDarts, V, σ, p, Q, i)))
				}))
			rewriteLoad := arg.Have(
				"write the aggregate load as a sum of these two contributions",
				"sum(S, «old load») = sum(S, λi:num. «vertex mass»(i) + Q * «crossing degree»(i))",
				By(
					loadFormula,
					nat_sum.Congruence.At(
						S,
						arg.TermAs[Fun[Nat, Nat]]("«old load»"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. «vertex mass»(i) + Q * «crossing degree»(i)"))))
			scaleBoundary := arg.Have(
				"take the common scaling factor outside the boundary sum",
				"Q * sum(S, «crossing degree») = sum(S, λi:num. Q * «crossing degree»(i))",
				By(finiteSelection, nat_sum.ScalarLeft.At(Q, arg.TermAs[Fun[Nat, Nat]]("«crossing degree»"), S)))
			splitLoad := arg.Have(
				"separate vertex and boundary contributions",
				"sum(S, λi:num. «vertex mass»(i) + Q * «crossing degree»(i)) = "+
					"sum(S, «vertex mass») + sum(S, λi:num. Q * «crossing degree»(i))",
				By(
					finiteSelection,
					nat_sum.Add.At(
						arg.TermAs[Fun[Nat, Nat]]("«vertex mass»"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Q * «crossing degree»(i)"),
						S)))
			arg.Show(
				"collect the vertex and crossing contributions to the aggregate",
				ByArith(vertexTotal, dartTotal, scaleBoundary, rewriteLoad, vertexSum, boundarySum, splitLoad))
		})

		leafCharge := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀S:set(num).",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"port_merge(V, σ, p, Q, f)",
				"finite(S)",
				"∀i:num. i ∈ S ⇒ i ∈ image(p, V) ∧ f(i) ≠ i",
			},
			Conclusion: "(Σ_{i∈S} «old load»(i)) ≤ 1024 * Q * card(«absorbed darts»)",
			Abbrev: Abbrev{
				{Name: "absorbed darts", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) ∈ S ∧ p(fst(σ(d))) = f(p(fst(d)))}"},
				{Name: "centre multiplicity", Text: "λi:num. port_multiplicity(V, σ, p, i, f(i))"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			portMap, mergeRule, finiteSelection, selectedLeaves Fact,
		) {
			finiteAbsorbed := arg.Have(
				"the darts sent from selected leaves to their centres are finite",
				"finite(«absorbed darts»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) ∈ S ∧ «target label»(d) = f(«source label»(d))"))))
			partitionAbsorbed := arg.Have(
				"count the absorbed darts by old source label",
				"card(«absorbed darts») = "+
					"sum(S, λi:num. card({d:prod(num, num) | d ∈ «absorbed darts» ∧ «source label»(d) = i}))",
				Derive(func(part *Argument) {
					labels := part.Have(
						"each absorbed dart begins at a label in the selection",
						"∀d:prod(num, num). d ∈ «absorbed darts» ⇒ «source label»(d) ∈ S",
						BySets())
					part.Show(
						"sum the numbers of absorbed darts at the selected sources",
						By(
							finiteAbsorbed,
							labels,
							At(
								countFibres,
								part.TermAs[Set[Prod[Nat, Nat]]]("«absorbed darts»"),
								S,
								part.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). «source label»(d)"))))
				}))
			multiplicitySum := arg.Have(
				"replace the source fibre counts by their multiplicities",
				"sum(S, λi:num. card({d:prod(num, num) | d ∈ «absorbed darts» ∧ «source label»(d) = i})) = "+
					"sum(S, «centre multiplicity»)",
				Derive(func(part *Argument) {
					fibreCounts := part.Have(
						"the source fibre counts darts from that leaf to its chosen centre",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ S"},
							Conclusion: "card({d:prod(num, num) | d ∈ «absorbed darts» ∧ «source label»(d) = i}) = " +
								"«centre multiplicity»(i)",
						},
						Derive(func(detail *Argument) {
							i := detail.FixAs[Nat]("i")
							selectedSourceLabel := detail.Assume()
							absorbedFibre := detail.Have(
								"fixing the source recovers exactly its chosen-centre darts",
								"{d:prod(num, num) | d ∈ «absorbed darts» ∧ «source label»(d) = i} = "+
									"{d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) = i ∧ «target label»(d) = f(i)}",
								BySets(selectedSourceLabel))
							detail.Show(
								"the source fibre has the chosen centre's edge multiplicity",
								By(absorbedFibre, PortMultiplicityDef.At(V, σ, p, i, detail.TermAs[Nat]("f(i)"))))
						}))
					part.Show(
						"replace each source-fibre count in the sum",
						By(
							fibreCounts,
							nat_sum.Congruence.At(
								S,
								part.TermAs[Fun[Nat, Nat]](
									"λi:num. card({d:prod(num, num) | d ∈ «absorbed darts» ∧ «source label»(d) = i})"),
								part.TermAs[Fun[Nat, Nat]]("«centre multiplicity»"))))
				}))
			loadsPaid := arg.Have(
				"the chosen edge pays for its leaf's load",
				"∀i:num. i ∈ S ⇒ «old load»(i) ≤ 1024 * Q * «centre multiplicity»(i)",
				Derive(func(part *Argument) {
					i := part.FixAs[Nat]("i")
					selectedLeafLabel := part.Assume()
					leaf := part.Have(
						"the given label is a nonfixed old cluster",
						"i ∈ image(p, V) ∧ f(i) ≠ i",
						By(selectedLeaves.At(i), selectedLeafLabel))
					heavy := part.Have(
						"the merge rule certifies the strict heavy inequality",
						"«old load»(i) < 1024 * Q * «centre multiplicity»(i)",
						By(mergeRule, leaf, At(mergeStar, V, σ, p, Q, f, i)))
					part.Show(
						"the strict heavy inequality implies the termwise weak bound",
						ByArith(heavy))
				}))
			sumPaid := arg.Have(
				"sum the leaf inequalities across the selection",
				"sum(S, «old load») ≤ sum(S, λi:num. 1024 * Q * «centre multiplicity»(i))",
				By(
					finiteSelection,
					loadsPaid,
					port_map.NatSumMonotone.At(
						S,
						arg.TermAs[Fun[Nat, Nat]]("«old load»"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. 1024 * Q * «centre multiplicity»(i)"))))
			arg.Show(
				"take the common heavy coefficient outside the multiplicity sum",
				By(
					finiteSelection,
					partitionAbsorbed,
					multiplicitySum,
					sumPaid,
					nat_sum.ScalarLeft.At(
						arg.TermAs[Nat]("1024 * Q"), arg.TermAs[Fun[Nat, Nat]]("«centre multiplicity»"), S)))
		})

		starLoad := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀j:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"port_merge(V, σ, p, Q, f)",
				"j ∈ image(p, V)",
				"f(j) = j",
			},
			Conclusion: "port_load(V, σ, «merged labels», Q, j) ≤ 1025 * «old load»(j)",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			j *Expr[Nat],
			portMap, mergeRule, centreOccurs, centreFixed Fact,
		) {
			S, sDef := arg.LetAs[Set[Nat]]("S", "{i:num | i ∈ image(p, V) ∧ f(i) = j}")
			T, tDef := arg.LetAs[Set[Nat]]("T", "S ∖ {j}")
			finiteStar := arg.Have(
				"the labels assigned to the centre are finite",
				"finite(S)",
				By(
					portMap,
					At(finiteLabels, V, σ, p),
					sDef,
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Nat]]("image(p, V)"), arg.TermAs[Set[Nat]]("λi:num. f(i) = j"))))
			finiteLeaves := arg.Have(
				"removing the centre leaves a finite set of leaves",
				"finite(T)",
				By(Normalized, finiteStar, tDef, finite_set.FiniteDiff.At(S, arg.TermAs[Set[Nat]]("{j}"))))
			starParts := arg.Have(
				"the star consists of its centre and its other labels",
				"S = insert(j, T) ∧ j ∉ T",
				BySets(sDef, tDef, centreOccurs, centreFixed))
			starSum := arg.Have(
				"sum the old loads of the centre and its leaves",
				"sum(S, «old load») = sum(T, «old load») + «old load»(j)",
				ByArith(starParts, finiteLeaves, nat_sum.Clauses))
			leaves := arg.Have(
				"all labels other than the centre are nonfixed old labels",
				"∀i:num. i ∈ T ⇒ i ∈ image(p, V) ∧ f(i) ≠ i",
				BySets(sDef, tDef))
			leavesPaid := arg.Have(
				"the absorption edges pay for the sum of the leaf loads",
				"sum(T, «old load») ≤ "+
					"1024 * "+
					"Q * "+
					"card({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ «source label»(d) ∈ T ∧ «target label»(d) = f(«source label»(d))})",
				By(portMap, mergeRule, finiteLeaves, leaves, At(leafCharge, V, σ, p, Q, f, T)))
			reverseToCentre := arg.Have(
				"reversing a leaf's absorbed dart gives an outgoing centre dart",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
						"«source label»(d) ∈ T ∧ «target label»(d) = f(«source label»(d))",
					},
					Conclusion: "«source label»(σ(d)) = j ∧ «target label»(σ(d)) ≠ j",
				},
				Derive(func(part *Argument) {
					d := part.FixAs[Prod[Nat, Nat]]("d")
					absorbedDart := part.Assume()
					part.Show(
						"reversing the dart twice restores it, so the reversal "+
							"starts at the centre and finishes at a different label",
						BySets(portMap, At(reversedDart, V, σ, d), absorbedDart, sDef, tDef))
				}))
			absorptionBound := arg.Have(
				"the absorbed count is bounded by the centre's outgoing count",
				"card({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ "+
					"        «source label»(d) ∈ T ∧ "+
					"        «target label»(d) = f(«source label»(d))}) ≤ "+
					"card({d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) = j ∧ «target label»(d) ≠ j})",
				By(
					portMap,
					reverseToCentre,
					At(
						reverseDarts,
						V,
						σ,
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) ∈ T ∧ «target label»(d) = f(«source label»(d))"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) = j ∧ «target label»(d) ≠ j"))))
			starLoadBound := arg.Have(
				"the sum of the old star loads is at most 1025 times the centre "+
					"load, which contains the scaled count of the centre's outgoing darts",
				"sum(S, «old load») ≤ 1025 * «old load»(j)",
				ByArith(starSum, leavesPaid, absorptionBound, portMap, At(loadByDarts, V, σ, p, Q, j)))
			aggregateStar := arg.Have(
				"the aggregate counts the whole star and its old outgoing crossings",
				"sum(S, «old load») = "+
					"card({v:num | v ∈ V ∧ p(v) ∈ S}) + "+
					"Q * "+
					"card({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)})",
				By(portMap, finiteStar, At(aggregateLoad, V, σ, p, Q, S)))
			sameVertices := arg.Have(
				"the merged fibre contains exactly the vertices of these old clusters",
				"{v:num | v ∈ V ∧ p(v) ∈ S} = {v:num | v ∈ V ∧ f(p(v)) = j}",
				BySets(sDef))
			finiteOldBoundary := arg.Have(
				"the old outgoing crossings from the star form a finite set",
				"finite({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)})",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)"))))
			newBoundaryIncluded := arg.Have(
				"each new outgoing crossing already crossed an old cluster boundary",
				"{d:prod(num, num) | d ∈ port_darts(V) ∧ f(«source label»(d)) = j ∧ f(«target label»(d)) ≠ j} ⊆ "+
					"{d:prod(num, num) | "+
					"    d ∈ port_darts(V) ∧ «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)}",
				Derive(func(part *Argument) {
					part.Do(Simp(Fwd(set_basic.SubsetDef)))
					x := part.FixAs[Prod[Nat, Nat]]("x")
					newCrossing := part.Assume()
					sourceVertex := part.Have(
						"the source of the crossing is a vertex of the map",
						"fst(x) ∈ V",
						BySets(newCrossing, port_map.PortDartMember.At(V, x)))
					part.Show(
						"the old source lies in the star and crossed a different old label",
						BySets(sourceVertex, newCrossing, sDef))
				}))
			boundaryShrinks := arg.Have(
				"the merged boundary has at most the old outgoing count",
				"card({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ f(«source label»(d)) = j ∧ f(«target label»(d)) ≠ j}) ≤ "+
					"card({d:prod(num, num) | "+
					"        d ∈ port_darts(V) ∧ «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)})",
				By(
					finiteOldBoundary,
					newBoundaryIncluded,
					cardinality.CardSubset.At(
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"{d:prod(num, num) | d ∈ port_darts(V) ∧ f(«source label»(d)) = j ∧ f(«target label»(d)) ≠ j}"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"{d:prod(num, num) | "+
								"    d ∈ port_darts(V) ∧ «source label»(d) ∈ S ∧ «source label»(d) ≠ «target label»(d)}"))))
			newLoadBound := arg.Have(
				"the new load is bounded by the sum of the old loads",
				"port_load(V, σ, «merged labels», Q, j) ≤ sum(S, «old load»)",
				ByArith(
					portMap,
					boundaryShrinks,
					aggregateStar,
					sameVertices,
					At(loadByDarts, V, σ, arg.TermAs[Fun[Nat, Nat]]("«merged labels»"), Q, j)))
			arg.Show(
				"combine the outgoing-boundary comparison with the old star bound",
				ByArith(newLoadBound, starLoadBound))
		})

		reverseMultiplicity := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀i j:num.",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "port_multiplicity(V, σ, p, i, j) = port_multiplicity(V, σ, p, j, i)",
			Abbrev: Abbrev{
				{Name: "forward darts", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j}"},
				{Name: "backward darts", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ p(fst(d)) = j ∧ p(fst(σ(d))) = i}"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			i *Expr[Nat],
			j *Expr[Nat],
			portMap Fact,
		) {
			finiteForward := arg.Have(
				"the darts from the first label to the second are finite",
				"finite(«forward darts»)",
				By(
					portMap,
					At(finiteMap, V, σ),
					finite_set.FiniteRestrict.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
						arg.TermAs[Set[Prod[Nat, Nat]]](
							"λd:prod(num, num). «source label»(d) = i ∧ «target label»(d) = j"))))
			forwardReversal := arg.Have(
				"reverse a dart from the first label into the opposite fibre",
				"∀d:prod(num, num). d ∈ «forward darts» ⇒ σ(d) ∈ «backward darts» ∧ σ(σ(d)) = d",
				Derive(func(part *Argument) {
					d := part.FixAs[Prod[Nat, Nat]]("d")
					forwardDart := part.Assume()
					part.Show(
						"reversal exchanges the labels and restores the dart on the return",
						BySets(portMap, At(reversedDart, V, σ, d), forwardDart))
				}))
			backwardReversal := arg.Have(
				"reverse a dart from the second label into the first fibre",
				"∀d:prod(num, num). d ∈ «backward darts» ⇒ σ(d) ∈ «forward darts» ∧ σ(σ(d)) = d",
				Derive(func(part *Argument) {
					d := part.FixAs[Prod[Nat, Nat]]("d")
					backwardDart := part.Assume()
					part.Show(
						"reversing from the opposite fibre restores its original dart",
						BySets(portMap, At(reversedDart, V, σ, d), backwardDart))
				}))
			backwardSize := arg.Have(
				"mutual inversion preserves the number of darts",
				"has_size(«backward darts», card(«forward darts»))",
				By(
					finiteForward,
					forwardReversal,
					backwardReversal,
					cardinality.FiniteHasSize.At(arg.TermAs[Set[Prod[Nat, Nat]]]("«forward darts»")),
					cardinality.MutualInversesHasSize.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("«forward darts»"),
						arg.TermAs[Set[Prod[Nat, Nat]]]("«backward darts»"),
						σ,
						σ,
						arg.TermAs[Nat]("card(«forward darts»)"))))
			arg.Show(
				"the two multiplicities count the mutually inverse dart fibres",
				By(
					backwardSize,
					cardinality.CardOfSized.At(
						arg.TermAs[Set[Prod[Nat, Nat]]]("«backward darts»"), arg.TermAs[Nat]("card(«forward darts»)")),
					PortMultiplicityDef.At(V, σ, p, i, j),
					PortMultiplicityDef.At(V, σ, p, j, i)))
		})

		earlierCentreLight := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀i j:num.",
			Hypotheses: []string{
				"port_merge(V, σ, p, Q, f)",
				"i ∈ image(p, V)",
				"j ∈ image(p, V)",
				"f(i) = i",
				"f(j) = j",
				"«old load»(i) < «old load»(j) ∨ («old load»(i) = «old load»(j) ∧ j < i)",
			},
			Conclusion: "1024 * Q * port_multiplicity(V, σ, p, i, j) ≤ «old load»(i)",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			i *Expr[Nat],
			j *Expr[Nat],
			mergeRule, firstLabel, secondLabel, firstFixed, secondFixed, secondEarlier Fact,
		) {
			noCandidate := arg.Have(
				"a fixed centre has no eligible earlier centre",
				"port_candidates(V, σ, p, Q, f, i) = ∅",
				By(mergeRule, firstLabel, firstFixed, At(mergeStar, V, σ, p, Q, f, i)))
			arg.Cases(arg.TermAs[Bool]("«old load»(i) < 1024 * Q * port_multiplicity(V, σ, p, i, j)"))
			arg.When(
				"a heavy edge would make the earlier centre eligible",
				func(part *Argument, heavyEdge Fact) {
					eligible := part.Have(
						"a heavy edge would make the earlier fixed centre a candidate",
						"j ∈ port_candidates(V, σ, p, Q, f, i)",
						BySets(heavyEdge, secondLabel, secondFixed, secondEarlier, PortCandidatesDef.At(V, σ, p, Q, f, i)))
					part.Show(
						"eligibility contradicts the absence of candidates at the fixed centre",
						BySets(eligible, noCandidate))
				})
			arg.Otherwise(
				"a nonheavy edge satisfies the required inequality",
				func(part *Argument, lightEdge Fact) {
					part.Show(
						"the negated heavy inequality is the required load bound",
						ByArith(lightEdge))
				})
		})

		centrePairBound := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀i j:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"port_merge(V, σ, p, Q, f)",
				"i ∈ image(p, V)",
				"j ∈ image(p, V)",
				"f(i) = i",
				"f(j) = j",
				"i ≠ j",
			},
			Conclusion: "1024 * Q * port_multiplicity(V, σ, p, i, j) ≤ «old load»(i) ∧ " +
				"1024 * Q * port_multiplicity(V, σ, p, i, j) ≤ «old load»(j)",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			i *Expr[Nat],
			j *Expr[Nat],
			portMap, mergeRule, firstLabel, secondLabel, firstFixed, secondFixed, distinctCentres Fact,
		) {
			symmetric := arg.Have(
				"the two directed multiplicities are equal",
				"port_multiplicity(V, σ, p, i, j) = port_multiplicity(V, σ, p, j, i)",
				By(portMap, At(reverseMultiplicity, V, σ, p, i, j)))
			arg.Cases(
				arg.TermAs[Bool]("(«old load»(i) < «old load»(j) ∨ («old load»(i) = «old load»(j) ∧ j < i))"))
			arg.When(
				"the second centre comes first in the merge order",
				func(part *Argument, secondEarlier Fact) {
					firstBound := part.Have(
						"if the second centre comes first, the edge is bounded by the first load",
						"1024 * Q * port_multiplicity(V, σ, p, i, j) ≤ «old load»(i)",
						By(
							mergeRule,
							firstLabel,
							secondLabel,
							firstFixed,
							secondFixed,
							secondEarlier,
							At(earlierCentreLight, V, σ, p, Q, f, i, j)))
					part.Show(
						"the first load bounds the edge and is no larger than the second",
						ByArith(secondEarlier, firstBound))
				})
			arg.Otherwise(
				"the first centre comes first in the merge order",
				func(part *Argument, secondNotEarlier Fact) {
					reversePriority := part.Have(
						"distinct labels put the first centre earlier in the other case",
						"(«old load»(j) < «old load»(i) ∨ («old load»(j) = «old load»(i) ∧ i < j))",
						ByArith(secondNotEarlier, distinctCentres))
					reverseBound := part.Have(
						"the reversed edge is bounded by the second load",
						"1024 * Q * port_multiplicity(V, σ, p, j, i) ≤ «old load»(j)",
						By(
							mergeRule,
							firstLabel,
							secondLabel,
							firstFixed,
							secondFixed,
							reversePriority,
							At(earlierCentreLight, V, σ, p, Q, f, j, i)))
					secondBound := part.Have(
						"the same bound holds for the original direction",
						"1024 * Q * port_multiplicity(V, σ, p, i, j) ≤ «old load»(j)",
						By(reverseBound, symmetric))
					part.Show(
						"the second load bounds the edge and is no larger than the first",
						ByArith(secondBound, reversePriority))
				})
		})

		arcOfDart := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀S:set(num). " +
				"∀d:prod(num, num).",
			Hypotheses: []string{
				"d ∈ port_darts(V)",
				"«source label»(d) ∈ S",
				"«target label»(d) ∈ S",
				"«source label»(d) ≠ «target label»(d)",
			},
			Conclusion: "(«source label»(d), «target label»(d)) ∈ port_arcs(V, σ, p, S)",
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			d *Expr[Prod[Nat, Nat]],
			validDart, sourceSelected, targetSelected, distinctLabels Fact,
		) {
			arg.Do(Simp(Fwd(port_map.PortArcsDef)))
			exists := arg.Have(
				"the dart itself realizes the ordered pair of labels",
				"∃e:prod(num, num). "+
					"    e ∈ port_darts(V) ∧ "+
					"    («source label»(d), «target label»(d)) = («source label»(e), «target label»(e))",
				BySets(validDart))
			arg.Show(
				"the two selected labels and their realizing dart form an arc",
				BySets(
					sourceSelected,
					targetSelected,
					distinctLabels,
					exists,
					pairs.Fst.At(arg.TermAs[Nat]("«source label»(d)"), arg.TermAs[Nat]("«target label»(d)")),
					pairs.Snd.At(arg.TermAs[Nat]("«source label»(d)"), arg.TermAs[Nat]("«target label»(d)")),
					set_product.InCrossProjections.At(
						S, S, arg.TermAs[Prod[Nat, Nat]]("(«source label»(d), «target label»(d))"))))
		})

		centreCrossings := ctx.Lemma(Statement{
			Binders: "∀V:set(num). " +
				"∀σ:(prod(num, num) → prod(num, num)). " +
				"∀p:(num → num). " +
				"∀Q:num. " +
				"∀f:(num → num). " +
				"∀m k:num.",
			Hypotheses: []string{
				"port_map_on(V, σ)",
				"port_clusters(V, σ, p)",
				"port_merge(V, σ, p, Q, f)",
				"port_sparse(V, σ, k)",
				"∀i:num. i ∈ image(p, V) ⇒ «old load»(i) ≤ m",
			},
			Conclusion: "1024 * Q * card(«centre crossing darts») ≤ " +
				"200 * ((Σ_{i∈{i:num | i ∈ image(p, V) ∧ f(i) = i}} «old load»(i)) + m * k)",
			Abbrev: Abbrev{
				{Name: "centre crossing darts", Text: "{d:prod(num, num) | " +
					"    d ∈ port_darts(V) ∧ " +
					"    p(fst(d)) ≠ p(fst(σ(d))) ∧ " +
					"    f(p(fst(d))) = p(fst(d)) ∧ " +
					"    f(p(fst(σ(d)))) = p(fst(σ(d)))}"},
			},
		}, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			m *Expr[Nat],
			k *Expr[Nat],
			portMap, oldConnected, mergeRule, quotientSparse, oldLoadBound Fact,
		) {
			C, cDef := arg.LetAs[Set[Nat]]("C", "{i:num | i ∈ image(p, V) ∧ f(i) = i}")
			A, aDef := arg.LetAs[Set[Prod[Nat, Nat]]]("A", "port_arcs(V, σ, p, C)")
			M, mDef := arg.LetAs[Fun[Prod[Nat, Nat], Nat]](
				"M", "λa:prod(num, num). port_multiplicity(V, σ, p, fst(a), snd(a))")
			W, wDef := arg.LetAs[Fun[Prod[Nat, Nat], Nat]]("W", "λa:prod(num, num). 1024 * Q * M(a)")
			_, hDef := arg.LetAs[Fun2[Nat, Nat, Bool]]("H", "λr:num. {i:num | i ∈ C ∧ r < «old load»(i)}")
			_, gDef := arg.LetAs[Fun2[Nat, Prod[Nat, Nat], Bool]](
				"G", "λr:num. {a:prod(num, num) | a ∈ A ∧ r < W(a)}")
			centreSelection := arg.Have(
				"the fixed centres form a finite subset of the labels",
				"finite(C) ∧ C ⊆ image(p, V)",
				SplitConj(
					Case(
						"restrict the finite label set to fixed centres",
						By(
							portMap,
							At(finiteLabels, V, σ, p),
							cDef,
							finite_set.FiniteRestrict.At(
								arg.TermAs[Set[Nat]]("image(p, V)"), arg.TermAs[Set[Nat]]("λi:num. f(i) = i")))),
					Case(
						"each fixed centre was an old label",
						BySets(cDef))))
			arcEnds := arg.Have(
				"each selected quotient arc has two distinct centre endpoints",
				"∀a:prod(num, num). a ∈ A ⇒ fst(a) ∈ C ∧ snd(a) ∈ C ∧ fst(a) ≠ snd(a)",
				Derive(func(part *Argument) {
					a := part.FixAs[Prod[Nat, Nat]]("a")
					centreArc := part.Assume()
					part.Show(
						"an arc in the centre quotient has distinct centre endpoints",
						By(Normalized, aDef, centreArc, port_map.PortArcMember.At(V, σ, p, C, a)))
				}))
			arcSquare := arg.Have(
				"the quotient arcs lie in the square of the centre set",
				"A ⊆ set_cross(C, C)",
				BySets(arcEnds, At(set_product.InCrossProjections, C, C)))
			finiteArcs := arg.Have(
				"there are finitely many ordered centre arcs",
				"finite(A)",
				By(
					centreSelection,
					arcSquare,
					finite_set.FiniteProduct.At(C, C),
					finite_set.FiniteSubset.At(A, arg.TermAs[Set[Prod[Nat, Nat]]]("set_cross(C, C)"))))
			centreLoads := arg.Have(
				"each fixed centre obeys the supplied load bound",
				"∀i:num. i ∈ C ⇒ «old load»(i) ≤ m",
				Derive(func(part *Argument) {
					i := part.FixAs[Nat]("i")
					fixedCentre := part.Assume()
					centreLabel := part.Have(
						"this fixed centre belongs to the old label set",
						"i ∈ image(p, V)",
						BySets(fixedCentre, cDef))
					part.Show(
						"the uniform bound applies to this centre label",
						By(oldLoadBound.At(i), centreLabel))
				}))
			endpointLoads := arg.Have(
				"the scaled multiplicity is bounded by both endpoint loads",
				"∀a:prod(num, num). a ∈ A ⇒ W(a) ≤ «old load»(fst(a)) ∧ W(a) ≤ «old load»(snd(a))",
				Derive(func(part *Argument) {
					a := part.FixAs[Prod[Nat, Nat]]("a")
					centreArc := part.Assume()
					fixedEndpoints := part.Have(
						"both endpoints of the arc are distinct fixed labels",
						"fst(a) ∈ image(p, V) ∧ "+
							"snd(a) ∈ image(p, V) ∧ "+
							"f(fst(a)) = fst(a) ∧ "+
							"f(snd(a)) = snd(a) ∧ "+
							"fst(a) ≠ snd(a)",
						BySets(centreArc, arcEnds.At(a), cDef))
					part.Show(
						"apply the fixed-centre pair estimate at both ends",
						By(
							portMap,
							mergeRule,
							wDef,
							mDef,
							fixedEndpoints,
							At(centrePairBound, V, σ, p, Q, f, part.TermAs[Nat]("fst(a)"), part.TermAs[Nat]("snd(a)"))))
				}))
			arcWeights := arg.Have(
				"each scaled arc multiplicity is at most the maximum load",
				"∀a:prod(num, num). a ∈ A ⇒ W(a) ≤ m",
				Derive(func(part *Argument) {
					a := part.FixAs[Prod[Nat, Nat]]("a")
					centreArc := part.Assume()
					part.Show(
						"the first endpoint bounds the weight and obeys the load cap",
						ByArith(centreArc, arcEnds.At(a), endpointLoads.At(a), centreLoads.At(part.TermAs[Nat]("fst(a)"))))
				}))
			arcLevels := arg.Have(
				"the total arc weight counts the occupied arc levels",
				"sum(A, W) = (Σ_{r<m} card(G(r)))",
				By(finiteArcs, gDef, arcWeights, At(countLevels, A, W, m)))
			centreLevels := arg.Have(
				"the total centre load counts the occupied centre levels",
				"sum(C, «old load») = (Σ_{r<m} card(H(r)))",
				By(
					centreSelection,
					centreLoads,
					hDef,
					At(countLevels, C, arg.TermAs[Fun[Nat, Nat]]("«old load»"), m)))
			thresholdSparsity := arg.Have(
				"sparsity bounds the occupied arcs at each level",
				"∀r:num. r < m ⇒ card(G(r)) ≤ 200 * (card(H(r)) + k)",
				Derive(func(part *Argument) {
					part.FixAs[Nat]("r")
					part.Assume()
					finiteSelection := part.Have(
						"the centres above this level form a finite set",
						"finite(H(r))",
						By(
							centreSelection,
							hDef,
							finite_set.FiniteRestrict.At(C, part.TermAs[Set[Nat]]("λi:num. r < «old load»(i)"))))
					admissibleSelection := part.Have(
						"the threshold selects only labels in the quotient",
						"H(r) ⊆ image(p, V)",
						BySets(centreSelection, hDef))
					inducedArcs := part.Have(
						"an arc above the level lies in the induced quotient",
						"G(r) ⊆ port_arcs(V, σ, p, H(r))",
						Derive(func(detail *Argument) {
							detail.Do(Simp(Fwd(set_basic.SubsetDef)))
							x := detail.FixAs[Prod[Nat, Nat]]("x")
							aboveThreshold := detail.Assume()
							arcAbove := detail.Have(
								"the selected arc lies above the chosen level",
								"x ∈ A ∧ r < W(x)",
								BySets(aboveThreshold, gDef))
							endpointsAbove := detail.Have(
								"both distinct endpoints are admitted at this level",
								"fst(x) ∈ H(r) ∧ snd(x) ∈ H(r) ∧ fst(x) ≠ snd(x)",
								Derive(func(subcase *Argument) {
									loadsAbove := subcase.Have(
										"both endpoint loads exceed the level",
										"r < «old load»(fst(x)) ∧ r < «old load»(snd(x))",
										ByArith(arcAbove, endpointLoads.At(x)))
									subcase.Show(
										"both distinct endpoints satisfy the threshold selection",
										BySets(loadsAbove, arcAbove, arcEnds.At(x), hDef))
								}))
							arcDart := detail.Have(
								"the ordered arc is represented by a dart",
								"∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = fst(x) ∧ p(fst(σ(d))) = snd(x)",
								By(arcAbove, aDef, port_map.PortArcMember.At(V, σ, p, C, x)))
							detail.Show(
								"the same dart realizes the arc in the threshold quotient",
								By(endpointsAbove, arcDart, port_map.PortArcMember.At(V, σ, p, detail.TermAs[Set[Nat]]("H(r)"), x)))
						}))
					arcCount := part.Have(
						"the occupied arcs are bounded by the induced arc count",
						"card(G(r)) ≤ card(port_arcs(V, σ, p, H(r)))",
						By(
							finiteSelection,
							inducedArcs,
							port_map.PortArcsFinite.At(V, σ, p, part.TermAs[Set[Nat]]("H(r)")),
							cardinality.CardSubset.At(
								part.TermAs[Set[Prod[Nat, Nat]]]("G(r)"),
								part.TermAs[Set[Prod[Nat, Nat]]]("port_arcs(V, σ, p, H(r))"))))
					sparseQuotients := part.Unfolded(quotientSparse, port_map.PortSparseDef)
					part.Show(
						"apply quotient sparsity to this threshold selection",
						ByArith(
							sparseQuotients.At(p, part.TermAs[Set[Nat]]("H(r)")),
							oldConnected,
							admissibleSelection,
							arcCount))
				}))
			finiteLevels := num_segment.FiniteBelowStrict.At(m)
			sumSparsity := arg.Have(
				"sum the induced sparsity bounds over the levels",
				"sum({r:num | r < m}, λr:num. card(G(r))) ≤ sum({r:num | r < m}, λr:num. 200 * (card(H(r)) + k))",
				By(
					finiteLevels,
					thresholdSparsity,
					port_map.NatSumMonotone.At(
						arg.TermAs[Set[Nat]]("{r:num | r < m}"),
						arg.TermAs[Fun[Nat, Nat]]("λr:num. card(G(r))"),
						arg.TermAs[Fun[Nat, Nat]]("λr:num. 200 * (card(H(r)) + k)"))))
			sparsityCost := arg.Have(
				"the additive sparsity allowance is charged once per level",
				"sum({r:num | r < m}, λr:num. card(H(r)) + k) = sum({r:num | r < m}, λr:num. card(H(r))) + m * k",
				By(
					finiteLevels,
					nat_sum.Add.At(
						arg.TermAs[Fun[Nat, Nat]]("λr:num. card(H(r))"),
						arg.TermAs[Fun[Nat, Nat]]("λr:num. k"),
						arg.TermAs[Set[Nat]]("{r:num | r < m}")),
					nat_sum.SumConst.At(arg.TermAs[Set[Nat]]("{r:num | r < m}"), k),
					num_segment.CardBelowStrict.At(m)))
			weightedSparsity := arg.Have(
				"the weighted arc count is bounded by centre loads and the total allowance",
				"sum(A, W) ≤ 200 * (sum(C, «old load») + m * k)",
				ByArith(
					finiteLevels,
					sumSparsity,
					sparsityCost,
					centreLevels,
					arcLevels,
					nat_sum.ScalarLeft.At(
						arg.TermAs[Nat]("200"),
						arg.TermAs[Fun[Nat, Nat]]("λr:num. card(H(r)) + k"),
						arg.TermAs[Set[Nat]]("{r:num | r < m}"))))
			E, eDef := arg.LetAs[Set[Prod[Nat, Nat]]]("E", "«centre crossing darts»")
			finiteCrossings := arg.Have(
				"the centre-to-centre crossing darts form a finite set",
				"finite(E)",
				Derive(func(part *Argument) {
					crossingDarts := part.Have(
						"each centre-to-centre crossing belongs to the dart set",
						"E ⊆ port_darts(V)",
						BySets(eDef))
					part.Show(
						"the selected crossings lie in the finite dart set",
						By(
							portMap,
							At(finiteMap, V, σ),
							crossingDarts,
							finite_set.FiniteSubset.At(E, part.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"))))
				}))
			quotientArc := arg.Have(
				"the ordered endpoints of each crossing dart form a quotient arc",
				"∀d:prod(num, num). d ∈ E ⇒ («source label»(d), «target label»(d)) ∈ A",
				Derive(func(part *Argument) {
					d := part.FixAs[Prod[Nat, Nat]]("d")
					centreCrossing := part.Assume()
					distinctCentres := part.Have(
						"both ends of the dart are vertices, so it crosses between distinct fixed centres",
						"«source label»(d) ∈ C ∧ «target label»(d) ∈ C ∧ «source label»(d) ≠ «target label»(d)",
						BySets(portMap, At(reversedDart, V, σ, d), eDef, cDef, centreCrossing))
					dartInside := part.Have(
						"the crossing dart is in the port map",
						"d ∈ port_darts(V)",
						BySets(centreCrossing, eDef))
					part.Show(
						"the ordered endpoints belong to the quotient arc set",
						aDef.Rw(),
						By(dartInside, distinctCentres, At(arcOfDart, V, σ, p, C, d)))
				}))
			partitionByArc := arg.Have(
				"count centre crossings in fibres over their ordered arcs",
				"card(E) = "+
					"sum(A, "+
					"    λa:prod(num, num). "+
					"        card({d:prod(num, num) | d ∈ E ∧ («source label»(d), «target label»(d)) = a}))",
				By(
					finiteCrossings,
					quotientArc,
					At(
						countFibres,
						E,
						A,
						arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
							"λd:prod(num, num). («source label»(d), «target label»(d))"))))
			arcFibreSizes := arg.Have(
				"the fibre over each ordered arc has its multiplicity",
				Statement{
					Binders:    "∀a:prod(num, num).",
					Hypotheses: []string{"a ∈ A"},
					Conclusion: "card({d:prod(num, num) | d ∈ E ∧ («source label»(d), «target label»(d)) = a}) = M(a)",
				},
				Derive(func(part *Argument) {
					a := part.FixAs[Prod[Nat, Nat]]("a")
					centreArc := part.Assume()
					fixedPair := part.Have(
						"the ends of this arc are distinct fixed labels",
						"f(fst(a)) = fst(a) ∧ f(snd(a)) = snd(a) ∧ fst(a) ≠ snd(a)",
						BySets(arcEnds.At(a), centreArc, cDef))
					pairReading := part.Have(
						"equality of quotient arcs reads as equality of both endpoint labels",
						"∀d:prod(num, num). "+
							"    («source label»(d), «target label»(d)) = a ⇔ "+
							"    «source label»(d) = fst(a) ∧ «target label»(d) = snd(a)",
						Derive(func(detail *Argument) {
							detail.FixAs[Prod[Nat, Nat]]("d")
							detail.Show(
								"pair equality is equivalent to equality of the two labels",
								By(
									pairs.PairEq.At(
										detail.TermAs[Nat]("«source label»(d)"),
										detail.TermAs[Nat]("«target label»(d)"),
										detail.TermAs[Nat]("fst(a)"),
										detail.TermAs[Nat]("snd(a)")),
									pairs.PairEta.At(a)))
						}))
					arcFibre := part.Have(
						"the crossing fibre is precisely the set counted by multiplicity",
						"{d:prod(num, num) | d ∈ E ∧ («source label»(d), «target label»(d)) = a} = "+
							"{d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) = fst(a) ∧ «target label»(d) = snd(a)}",
						Derive(func(detail *Argument) {
							detail.Do(Simp(Fwd(set_basic.Extension)))
							x := detail.FixAs[Prod[Nat, Nat]]("x")
							detail.Show(
								"the fixed, distinct labels make the crossing condition automatic",
								BySets(pairReading.At(x), eDef, fixedPair))
						}))
					part.Show(
						"the dart fibre has the ordered arc's multiplicity",
						By(
							arcFibre,
							mDef,
							PortMultiplicityDef.At(V, σ, p, part.TermAs[Nat]("fst(a)"), part.TermAs[Nat]("snd(a)"))))
				}))
			sumMultiplicity := arg.Have(
				"sum the multiplicities to count the centre crossings",
				"card(E) = sum(A, M)",
				By(
					partitionByArc,
					arcFibreSizes,
					nat_sum.Congruence.At(
						A,
						arg.TermAs[Fun[Prod[Nat, Nat], Nat]](
							"λa:prod(num, num). card({d:prod(num, num) | d ∈ E ∧ («source label»(d), «target label»(d)) = a})"),
						M)))
			scaledCrossings := arg.Have(
				"scaling the crossing count gives the total arc weight",
				"1024 * Q * card(E) = sum(A, W)",
				By(sumMultiplicity, finiteArcs, wDef, nat_sum.ScalarLeft.At(arg.TermAs[Nat]("1024 * Q"), M, A)))
			arg.Show(
				"apply the weighted sparsity estimate to the scaled crossing count",
				ByArith(scaledCrossings, weightedSparsity))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			f *Arrow[Nat, Nat],
			m *Expr[Nat],
			portMap, oldConnected, mergeRule, oldLoadBound Fact,
		) {
			arg.Show(
				"establish connectedness, the load cap, and crossing progress",
				SplitConjAll(
					Case(
						"the merged fibres are connected",
						By(portMap, mergeRule, oldConnected, At(mergedConnected, V, σ, p, Q, f))),
					Case(
						"the merged loads satisfy the uniform bound",
						Derive(func(part *Argument) {
							i := part.FixAs[Nat]("i")
							mergedLabel := part.Assume()
							fixedCentre := part.Have(
								"the merged label is itself a fixed old label",
								"i ∈ image(p, V) ∧ f(i) = i",
								By(mergeRule, mergedLabel, At(mergedLabelFixed, V, σ, p, Q, f, i)))
							centreBound := part.Have(
								"the new load is bounded by 1025 times its centre load",
								"port_load(V, σ, «merged labels», Q, i) ≤ 1025 * «old load»(i)",
								By(portMap, mergeRule, fixedCentre, At(starLoad, V, σ, p, Q, f, i)))
							part.Show(
								"the old centre load obeys the uniform cap",
								ByArith(oldLoadBound.At(i), fixedCentre, centreBound))
						})),
					Case(
						"at a k the map is sparse at, enough old crossing darts are absorbed",
						Derive(func(part *Argument) {
							k := part.FixAs[Nat]("k")
							quotientSparse := part.Assume()
							C, cDef := part.LetAs[Set[Nat]]("C", "{i:num | i ∈ image(p, V) ∧ f(i) = i}")
							T, tDef := part.LetAs[Set[Nat]]("T", "{i:num | i ∈ image(p, V) ∧ f(i) ≠ i}")
							X, xDef := part.LetAs[Set[Prod[Nat, Nat]]](
								"X", "{d:prod(num, num) | d ∈ port_darts(V) ∧ «source label»(d) ≠ «target label»(d)}")
							Y, yDef := part.LetAs[Set[Prod[Nat, Nat]]](
								"Y", "{d:prod(num, num) | d ∈ port_darts(V) ∧ f(«source label»(d)) ≠ f(«target label»(d))}")
							Z, zDef := part.LetAs[Set[Prod[Nat, Nat]]]("Z", "X ∖ Y")
							E, eDef := part.LetAs[Set[Prod[Nat, Nat]]](
								"E",
								"{d:prod(num, num) | "+
									"    d ∈ port_darts(V) ∧ "+
									"    «source label»(d) ≠ «target label»(d) ∧ "+
									"    f(«source label»(d)) = «source label»(d) ∧ "+
									"    f(«target label»(d)) = «target label»(d)}")
							F, fDef := part.LetAs[Set[Prod[Nat, Nat]]](
								"F",
								"{d:prod(num, num) | "+
									"    d ∈ port_darts(V) ∧ «source label»(d) ∈ T ∧ «source label»(d) ≠ «target label»(d)}")
							finiteClasses := part.Have(
								"the centres and leaves are both finite",
								"finite(C) ∧ finite(T)",
								By(
									portMap,
									At(finiteLabels, V, σ, p),
									cDef,
									tDef,
									finite_set.FiniteRestrict.At(
										part.TermAs[Set[Nat]]("image(p, V)"), part.TermAs[Set[Nat]]("λi:num. f(i) = i")),
									finite_set.FiniteRestrict.At(
										part.TermAs[Set[Nat]]("image(p, V)"), part.TermAs[Set[Nat]]("λi:num. f(i) ≠ i"))))
							oldDarts := part.Have(
								"every original crossing belongs to the dart set",
								"X ⊆ port_darts(V)",
								BySets(xDef))
							finiteCrossings := part.Have(
								"the original crossings form a finite set",
								"finite(X)",
								By(
									oldDarts,
									portMap,
									At(finiteMap, V, σ),
									finite_set.FiniteSubset.At(X, part.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"))))
							survivors := part.Have(
								"a crossing after the merge already crossed before it",
								"Y ⊆ X",
								BySets(xDef, yDef))
							lostPartition := part.Have(
								"the surviving and lost crossings partition the old crossings",
								"Y ∪ Z = X ∧ Y ∩ Z = ∅",
								BySets(zDef, survivors))
							splitCrossings := part.Have(
								"the old count splits into the surviving and lost counts",
								"card(X) = card(Y) + card(Z)",
								By(finiteCrossings, lostPartition, cardinality.CardOfDisjointParts.At(Y, Z, X)))
							crossingCounts := part.Have(
								"the crossing terms count these old and new dart sets",
								"port_cross(V, σ, p) = card(X) ∧ port_cross(V, σ, «merged labels») = card(Y)",
								By(
									xDef,
									yDef,
									port_map.PortCrossDef.At(V, σ, p),
									port_map.PortCrossDef.At(V, σ, part.TermAs[Fun[Nat, Nat]]("«merged labels»"))))
							oldScaledCount := part.Have(
								"an old crossing either joins two centres or is counted by a leaf",
								"Q * card(X) ≤ Q * card(E) + 2 * Q * card(F)",
								Derive(func(counting *Argument) {
									J, jDef := counting.LetAs[Set[Prod[Nat, Nat]]](
										"J",
										"{d:prod(num, num) | "+
											"    d ∈ port_darts(V) ∧ "+
											"    «source label»(d) ≠ «target label»(d) ∧ "+
											"    f(«source label»(d)) = «source label»(d) ∧ "+
											"    «target label»(d) ∈ T}")
									endpointLabels := counting.Have(
										"a dart has two labels from the old partition",
										Statement{
											Binders:    "∀d:prod(num, num).",
											Hypotheses: []string{"d ∈ port_darts(V)"},
											Conclusion: "«source label»(d) ∈ image(p, V) ∧ «target label»(d) ∈ image(p, V)",
										},
										Derive(func(detail *Argument) {
											d := detail.FixAs[Prod[Nat, Nat]]("d")
											dartInMap := detail.Assume()
											detail.Show(
												"both ends of the dart are vertices, so both labels are images of vertices",
												BySets(portMap, dartInMap, At(reversedDart, V, σ, d)))
										}))
									firstPieces := counting.Have(
										"centre-to-centre and leaf-source crossings give disjoint classes",
										"E ∪ F ⊆ X ∧ E ∩ F = ∅",
										BySets(eDef, fDef, tDef, xDef))
									finitePieces := counting.Have(
										"the two crossing classes together are finite",
										"finite(E ∪ F)",
										By(
											finiteCrossings,
											firstPieces,
											finite_set.FiniteSubset.At(counting.TermAs[Set[Prod[Nat, Nat]]]("E ∪ F"), X)))
									partialCount := counting.Have(
										"add the two disjoint crossing counts",
										"card(E ∪ F) = card(E) + card(F)",
										By(
											finitePieces,
											firstPieces,
											cardinality.CardOfDisjointParts.At(E, F, counting.TermAs[Set[Prod[Nat, Nat]]]("E ∪ F"))))
									threePieces := counting.Have(
										"the remaining centre-to-leaf class completes the partition",
										"(E ∪ F) ∪ J = X ∧ (E ∪ F) ∩ J = ∅",
										BySets(xDef, eDef, fDef, jDef, tDef, endpointLabels))
									threeWayCount := counting.Have(
										"sum the three crossing counts",
										"card(X) = card(E) + card(F) + card(J)",
										By(
											Normalized,
											finiteCrossings,
											threePieces,
											partialCount,
											cardinality.CardOfDisjointParts.At(counting.TermAs[Set[Prod[Nat, Nat]]]("E ∪ F"), J, X)))
									reverseLeafEnd := counting.Have(
										"reverse centre-to-leaf crossings into leaf-source crossings",
										Statement{
											Binders: "∀d:prod(num, num).",
											Hypotheses: []string{
												"d ∈ port_darts(V)",
												"«centre to leaf predicate»(T, d)",
											},
											Conclusion: "«leaf source predicate»(T, σ(d))",
										},
										Derive(func(detail *Argument) {
											d := detail.FixAs[Prod[Nat, Nat]]("d")
											centreToLeafDart := detail.Assume()
											detail.Show(
												"reversing twice restores the crossing dart, so "+
													"reversal brings the leaf to the source end of a crossing",
												BySets(portMap, At(reversedDart, V, σ, d), centreToLeafDart))
										}))
									reverseCount := counting.Have(
										"the reversed crossing class is bounded by the target class",
										"card({d:prod(num, num) | d ∈ port_darts(V) ∧ «centre to leaf predicate»(T, d)}) ≤ "+
											"card({d:prod(num, num) | d ∈ port_darts(V) ∧ «leaf source predicate»(T, d)})",
										By(
											portMap,
											reverseLeafEnd,
											At(
												reverseDarts,
												V,
												σ,
												counting.TermAs[Set[Prod[Nat, Nat]]](
													"«centre to leaf predicate»(T)"),
												counting.TermAs[Set[Prod[Nat, Nat]]]("«leaf source predicate»(T)"))))
									classReading := counting.Have(
										"the reversal predicates describe the two chosen classes",
										"F = {d:prod(num, num) | d ∈ port_darts(V) ∧ «leaf source predicate»(T, d)} ∧ "+
											"J = {d:prod(num, num) | d ∈ port_darts(V) ∧ «centre to leaf predicate»(T, d)}",
										BySets(fDef, jDef))
									leafIncidences := counting.Have(
										"the centre-to-leaf count is bounded by the leaf-source count",
										"card(J) ≤ card(F)",
										By(classReading, reverseCount))
									counting.Show(
										"reversal bounds the centre-to-leaf class by the leaf-source class",
										ByArith(threeWayCount, leafIncidences))
								}))

							leafBound := part.Have(
								"lost crossings pay for the old crossings from leaves",
								"Q * card(F) ≤ 1024 * Q * card(Z)",
								Derive(func(payment *Argument) {
									U, uDef := payment.LetAs[Set[Prod[Nat, Nat]]](
										"U",
										"{d:prod(num, num) | "+
											"    d ∈ port_darts(V) ∧ «source label»(d) ∈ T ∧ «target label»(d) = f(«source label»(d))}")
									absorbedLost := payment.Have(
										"each dart from a leaf to its chosen centre disappears from the crossing set",
										"U ⊆ Z",
										Derive(func(detail *Argument) {
											detail.Do(Simp(Fwd(set_basic.SubsetDef)))
											detail.FixAs[Prod[Nat, Nat]]("x")
											inAbsorbed := detail.Assume()
											absorbedEnds := detail.Have(
												"the absorbed dart connects a nonfixed label to the label selected for it",
												"«source label»(x) ∈ image(p, V) ∧ "+
													"f(«source label»(x)) ≠ «source label»(x) ∧ "+
													"«target label»(x) = f(«source label»(x))",
												BySets(inAbsorbed, uDef, tDef))
											detail.Show(
												"the dart crosses old labels that now have a common centre",
												BySets(
													mergeRule,
													MergeIdempotent.At(V, σ, p, Q, f, detail.TermAs[Nat]("«source label»(x)")),
													absorbedEnds,
													inAbsorbed,
													uDef,
													xDef,
													yDef,
													zDef))
										}))
									finiteLost := payment.Have(
										"the lost crossings form a finite subset of the old crossings",
										"finite(Z)",
										By(Normalized, finiteCrossings, zDef, finite_set.FiniteDiff.At(X, Y)))
									absorptionCount := payment.Have(
										"the charged darts are bounded by the lost crossings",
										"card(U) ≤ card(Z)",
										By(finiteLost, absorbedLost, cardinality.CardSubset.At(U, Z)))
									leafLoads := payment.Have(
										"the total leaf load contains all scaled leaf-source crossings",
										"sum(T, «old load») = card({v:num | v ∈ V ∧ p(v) ∈ T}) + Q * card(F)",
										By(portMap, finiteClasses, fDef, At(aggregateLoad, V, σ, p, Q, T)))
									leafProperties := payment.Have(
										"each label counted as a leaf is nonfixed and occurs in the partition",
										"∀i:num. i ∈ T ⇒ i ∈ image(p, V) ∧ f(i) ≠ i",
										BySets(tDef))
									heavyPayment := payment.Have(
										"the absorbed darts pay for the leaf loads",
										"sum(T, «old load») ≤ 1024 * Q * card(U)",
										By(portMap, mergeRule, finiteClasses, uDef, leafProperties, At(leafCharge, V, σ, p, Q, f, T)))
									payment.Show(
										"the absorbed dart count pays the leaf loads and is bounded by the loss",
										ByArith(
											leafLoads,
											heavyPayment,
											absorptionCount,
											nat_order.LessEqMulMono.At(
												payment.TermAs[Nat]("1024 * Q"),
												payment.TermAs[Nat]("card(U)"),
												payment.TermAs[Nat]("card(Z)"))))
								}))

							sparseCharge := part.Have(
								"quotient sparsity bounds the remaining centre-to-centre charge",
								"1024 * Q * card(E) ≤ 200 * (card(V) + Q * card(X) + m * k)",
								Derive(func(sparsity *Argument) {
									centreLoads := sparsity.Have(
										"the total centre load counts centre vertices and outgoing crossings",
										"sum(C, «old load») = "+
											"card({v:num | v ∈ V ∧ p(v) ∈ C}) + "+
											"Q * "+
											"card({d:prod(num, num) | "+
											"        d ∈ port_darts(V) ∧ «source label»(d) ∈ C ∧ «source label»(d) ≠ «target label»(d)})",
										By(portMap, finiteClasses, At(aggregateLoad, V, σ, p, Q, C)))
									centreSubsets := sparsity.Have(
										"the centre contributions are drawn from the old vertex and crossing sets",
										"{v:num | v ∈ V ∧ p(v) ∈ C} ⊆ V ∧ "+
											"{d:prod(num, num) | "+
											"    d ∈ port_darts(V) ∧ «source label»(d) ∈ C ∧ «source label»(d) ≠ «target label»(d)} ⊆ "+
											"X",
										BySets(xDef))
									totalCentreLoad := sparsity.Have(
										"bound the centre loads by the total old mass and crossings",
										"sum(C, «old load») ≤ card(V) + Q * card(X)",
										ByArith(
											centreLoads,
											portMap,
											At(finiteMap, V, σ),
											finiteCrossings,
											centreSubsets,
											cardinality.CardSubset.At(sparsity.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ p(v) ∈ C}"), V),
											cardinality.CardSubset.At(
												sparsity.TermAs[Set[Prod[Nat, Nat]]](
													"{d:prod(num, num) | "+
														"    d ∈ port_darts(V) ∧ «source label»(d) ∈ C ∧ «source label»(d) ≠ «target label»(d)}"),
												X)))
									sparseCentreDarts := sparsity.Have(
										"the fixed centre crossings obey the weighted sparsity estimate",
										"1024 * Q * card(E) ≤ 200 * (sum(C, «old load») + m * k)",
										By(
											portMap,
											oldConnected,
											mergeRule,
											quotientSparse,
											oldLoadBound,
											cDef,
											eDef,
											At(centreCrossings, V, σ, p, Q, f, m, k)))
									sparsity.Show(
										"the total old mass and crossing cost dominate the centre loads",
										ByArith(sparseCentreDarts, totalCentreLoad))
								}))

							progress := part.Have(
								"combine the centre and leaf estimates to bound old crossings by lost crossings and the allowances",
								"Q * card(X) ≤ 4096 * Q * card(Z) + card(V) + m * k",
								ByArith(oldScaledCount, leafBound, sparseCharge))
							scaledPartition := part.Have(
								"the scaled crossing count splits into surviving and lost crossings",
								"Q * card(X) = Q * card(Y) + Q * card(Z)",
								By(
									splitCrossings,
									nat_arith.LeftAddDistrib.At(Q, part.TermAs[Nat]("card(Y)"), part.TermAs[Nat]("card(Z)"))))
							part.Show(
								"replace old crossings by the sum of surviving and lost crossings",
								ByArith(progress, scaledPartition, crossingCounts))
						}))))
		})
	}),
})}
