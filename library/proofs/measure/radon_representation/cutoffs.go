// cutoffs.go — compact shrinkings of an open cover and cutoff functions in
// a locally compact Hausdorff space, finite sums of continuous functions,
// and the partition of unity by test functions they give on a compact set
// of a locally compact metrizable space.

package radon_representation

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactShrinking — a compact set covered by open sets of a locally
// compact Hausdorff space is covered by open pieces, one inside each cover
// member, each lying in a compact set inside that member: neighbourhoods of
// its points with compact closures inside a cover member, finitely many of
// which cover K, are grouped by the member that holds their closures.
var CompactShrinking = compactShrinkingThm{family.Add(registry.ProofEntry{
	Name: "CompactShrinking",
	Key:  "prop_d409097b63edd2b1",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀U:set(set(A)).",
		Hypotheses: []string{
			"is_topology(T)",
			"hausdorff(T)",
			"locally_compact_space(T)",
			"compact_in(T, K)",
			"U ⊆ T",
			"K ⊆ ⋃U",
		},
		Conclusion: "∃O C:(set(A) → set(A)). " +
			"    (∀V:set(A). V ∈ U ⇒ O(V) ∈ T ∧ O(V) ⊆ C(V) ∧ compact_in(T, C(V)) ∧ C(V) ⊆ V) ∧ " +
			"    (∀x:A. x ∈ K ⇒ ∃V:set(A). V ∈ U ∧ x ∈ O(V))",
		Abbrev: Abbrev{
			{Name: "good", Text: "{W:set(A) | " +
				"    W ∈ T ∧ compact_in(T, closure(T, W)) ∧ (∃V:set(A). V ∈ U ∧ closure(T, W) ⊆ V)}"},
			{Name: "closuresInside", Text: "λV:set(A). " +
				"    {c:set(A) | c ∈ image(λW:set(A). closure(T, W), D) ∧ c ⊆ V}"},
			{Name: "openPiece", Text: "λV:set(A). ⋃{W:set(A) | W ∈ D ∧ closure(T, W) ⊆ V}"},
		},
	}, func(a *Argument, T *Expr[Set[Set[A]]], K *Expr[Set[A]], U *Expr[Set[Set[A]]],
		top, hausdorff, locallyCompact, compactK, open, covered Fact) {
		pointwise := a.Have(
			"each point of K has an open neighbourhood whose closure is compact and lies in a member of U",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ K"},
				Conclusion: "∃W:set(A). " +
					"    W ∈ T ∧ x ∈ W ∧ compact_in(T, closure(T, W)) ∧ (∃V:set(A). V ∈ U ∧ closure(T, W) ⊆ V)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				inK := b.Assume()
				V, inV := b.ObtainAs[Set[A]](
					"x lies in a member V of the cover",
					"∃V:set(A). V ∈ U ∧ x ∈ V",
					BySets(inK, covered))
				openV := b.Have(
					"V is open",
					"V ∈ T",
					BySets(inV, open))
				b.Show(
					"a neighbourhood of x with compact closure inside V",
					By(
						top,
						hausdorff,
						locallyCompact,
						openV,
						inV,
						compact.LocallyCompactHausdorffNeighbourhood.At(T, V, x)))
			}))
		neighbourhoods := a.Have(
			"so these neighbourhoods are an open cover of K",
			"K ⊆ ⋃«good» ∧ «good» ⊆ T",
			BySets(pointwise))
		_, subcover := a.ObtainAs[Set[Set[A]]](
			"finitely many of them cover K",
			"∃D:set(set(A)). D ⊆ «good» ∧ finite(D) ∧ K ⊆ ⋃D",
			By(compactK, neighbourhoods, compact.CompactInDef))
		parts := a.Conjuncts(
			subcover,
			"D consists of such neighbourhoods",
			"D is finite",
			"D covers K")
		members := a.Have(
			"each member of D is open, and its closure is compact and lies in a member of U",
			"∀W:set(A). W ∈ D ⇒ W ∈ T ∧ compact_in(T, closure(T, W)) ∧ (∃V:set(A). V ∈ U ∧ closure(T, W) ⊆ V)",
			BySets(parts[0]))
		finiteClosures := a.Have(
			"there are finitely many closures of members of D",
			"finite(image(λW:set(A). closure(T, W), D))",
			By(parts[1], finite_set.FiniteImage))
		compactClosures := a.Have(
			"and each of them is compact",
			"∀c:set(A). c ∈ image(λW:set(A). closure(T, W), D) ⇒ compact_in(T, c)",
			BySets(members))
		compactPieces := a.Have(
			"the closures lying inside V make a compact subset of V",
			"∀V:set(A). compact_in(T, ⋃«closuresInside»(V)) ∧ ⋃«closuresInside»(V) ⊆ V",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				among := b.Have(
					"the closures inside V are among all the closures",
					"«closuresInside»(V) ⊆ image(λW:set(A). closure(T, W), D)",
					BySets())
				selected := b.Have(
					"so finitely many closures lie inside V",
					"finite(«closuresInside»(V))",
					By(finiteClosures, among, finite_set.FiniteSubset))
				piece := b.Have(
					"a finite union of compact sets is compact",
					"compact_in(T, ⋃«closuresInside»(V))",
					BySets(selected, compactClosures, compact.CompactUnions))
				b.Show(
					"and the union lies in V",
					BySets(piece))
			}))
		openPieces := a.Have(
			"the members of D whose closures lie inside V make an open set inside that compact piece",
			"∀V:set(A). «openPiece»(V) ∈ T ∧ «openPiece»(V) ⊆ ⋃«closuresInside»(V)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				openMembers := b.Have(
					"they are open",
					"{W:set(A) | W ∈ D ∧ closure(T, W) ⊆ V} ⊆ T",
					BySets(members))
				union := b.Have(
					"so their union is open",
					"«openPiece»(V) ∈ T",
					By(top, openMembers, topological_space.UnionsOpen))
				inside := b.Have(
					"each lies in its closure",
					"∀y:A. y ∈ «openPiece»(V) ⇒ y ∈ ⋃«closuresInside»(V)",
					Derive(func(c *Argument) {
						c.FixAs[A]("y")
						held := c.Assume()
						W, inW := c.ObtainAs[Set[A]](
							"y lies in such a member W",
							"∃W:set(A). W ∈ D ∧ closure(T, W) ⊆ V ∧ y ∈ W",
							BySets(held))
						c.Show(
							"and so in the closure of W",
							BySets(inW, topological_space.SubsetClosure.At(T, W)))
					}))
				b.Show(
					"the open union lies in the compact one",
					BySets(union, inside))
			}))
		covers := a.Have(
			"every point of K lies in the open piece of some member of U",
			"∀x:A. x ∈ K ⇒ ∃V:set(A). V ∈ U ∧ x ∈ «openPiece»(V)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				inK := b.Assume()
				W, inW := b.ObtainAs[Set[A]](
					"x lies in a member W of D",
					"∃W:set(A). W ∈ D ∧ x ∈ W",
					BySets(inK, parts[2]))
				b.Show(
					"W lies in the open piece of a member of U that holds its closure",
					BySets(inW, members.At(W)))
			}))
		a.Take(a.TermAs[Fun[Set[A], Set[A]]]("«openPiece»"))
		a.Take(a.TermAs[Fun[Set[A], Set[A]]]("λV:set(A). ⋃«closuresInside»(V)"))
		a.Show(
			"the pieces shrink the cover",
			By(compactPieces, openPieces, covers))
	}),
})}

// CutoffFunction — in a normal, locally compact Hausdorff space a compact
// set C inside an open set W has a cutoff: a continuous function with
// values in [0, 1], equal to 1 on C and vanishing off a compact subset of W.
// Shrinking the one-member cover {W} puts an open set O(W) and a compact set
// L(W) between C and W; Urysohn separates C from the complement of O(W),
// and the function is set to 0 outside O(W).
var CutoffFunction = cutoffFunctionThm{family.Add(registry.ProofEntry{
	Name: "CutoffFunction",
	Key:  "prop_34484a6467f43b72",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀C W:set(A).",
		Hypotheses: []string{
			"is_topology(T)",
			"normal_space(T)",
			"hausdorff(T)",
			"locally_compact_space(T)",
			"compact_in(T, C)",
			"W ∈ T",
			"C ⊆ W",
		},
		Conclusion: "∃f:(A → real). ∃L:set(A). " +
			"    continuous_map(T, real_topology, f) ∧ " +
			"    compact_in(T, L) ∧ " +
			"    L ⊆ W ∧ " +
			"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1) ∧ " +
			"    (∀x:A. x ∈ C ⇒ f(x) = &1) ∧ " +
			"    (∀x:A. x ∉ L ⇒ f(x) = &0)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], C, W *Expr[Set[A]],
		top, normal, hausdorff, locallyCompact, compactC, openW, inside Fact) {
		single := a.Have(
			"the one-member cover {W} is open",
			"{W} ⊆ T",
			BySets(openW))
		covered := a.Have(
			"and covers C",
			"C ⊆ ⋃{W}",
			BySets(inside))
		_, _, shrunk := a.Unpack2As[Fun[Set[A], Set[A]], Fun[Set[A], Set[A]]](
			GroupPremises(top, hausdorff, locallyCompact, compactC, single, covered,
				At(CompactShrinking, T, C, a.TermAs[Set[Set[A]]]("{W}"))),
			"O", "L")
		between := a.Have(
			"its pieces at W put an open set O(W) and a compact set L(W) between C and W",
			"O(W) ∈ T ∧ C ⊆ O(W) ∧ O(W) ⊆ L(W) ∧ compact_in(T, L(W)) ∧ L(W) ⊆ W",
			Derive(func(b *Argument) {
				halves := b.Conjuncts(
					shrunk,
					"each piece sits inside its member",
					"the open pieces cover C")
				reaches := b.Have(
					"W is the only member of {W}, so its open piece covers C",
					"∀x:A. x ∈ C ⇒ x ∈ O(W)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]()
						inC := c.Assume()
						V, inV := c.UnpackAs[Set[A]](GroupPremises(inC, halves[1].At(x)))
						c.Show(
							"the member is W",
							By(Normalized, inV, set_basic.InSing.At(V, W)))
					}))
				b.Show(
					"and its pieces lie between C and W",
					BySets(halves[0].At(W), reaches))
			}))
		parts := a.Conjuncts(
			between,
			"O(W) is open",
			"C lies in O(W)",
			"O(W) lies in L(W)",
			"L(W) is compact",
			"L(W) lies in W")
		complementClosed := a.Have(
			"the complement of O(W) is closed",
			"closed_in(T, ⋃T ∖ O(W))",
			By(top, parts[0], topological_space.OpenClosedComplement.At(T, a.TermAs[Set[A]]("O(W)"))))
		closedC := a.Have(
			"C is closed",
			"closed_in(T, C)",
			By(top, hausdorff, compactC, compact.CompactClosed.At(T, C)))
		apart := a.Have(
			"C misses the complement of O(W)",
			"(⋃T ∖ O(W)) ∩ C = ∅",
			BySets(parts[1]))
		_, urysohn := a.ObtainAs[Fun[A, Real]](
			"Urysohn: a continuous f, 0 off O(W) and 1 on C",
			"∃f:(A → real). "+
				"    continuous_map(T, real_topology, f) ∧ "+
				"    (∀x:A. x ∈ ⋃T ⇒ &0 ≤ f(x) ∧ f(x) ≤ &1) ∧ "+
				"    (∀x:A. x ∈ ⋃T ∖ O(W) ⇒ f(x) = &0) ∧ "+
				"    (∀x:A. x ∈ C ⇒ f(x) = &1)",
			By(
				top,
				normal,
				complementClosed,
				closedC,
				apart,
				real_valued.Urysohn.At(T, a.TermAs[Set[A]]("⋃T ∖ O(W)"), C)))
		values := a.Conjuncts(
			urysohn,
			"f is continuous",
			"f takes values in [0, 1]",
			"f vanishes off O(W)",
			"f is 1 on C")
		inSpace := a.Have(
			"O(W) lies in the space",
			"O(W) ⊆ ⋃T",
			BySets(parts[0]))
		agree := a.Have(
			"on the space f agrees with f cut off outside O(W)",
			"∀x:A. x ∈ ⋃T ⇒ f(x) = COND(x ∈ O(W), f(x), &0)",
			BySets(values[2]))
		a.Take(a.TermAs[Fun[A, Real]]("λx:A. COND(x ∈ O(W), f(x), &0)"))
		a.Take(a.TermAs[Set[A]]("L(W)"))
		cutContinuous := a.Have(
			"the cut-off function is continuous",
			"continuous_map(T, real_topology, λx:A. COND(x ∈ O(W), f(x), &0))",
			By(values[0], agree, continuous.Eq))
		bounded := a.Have(
			"the cut-off function takes values in [0, 1]",
			"∀x:A. &0 ≤ COND(x ∈ O(W), f(x), &0) ∧ COND(x ∈ O(W), f(x), &0) ≤ &1",
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				b.Cases(b.Term("x ∈ O(W)"))
				b.When(
					"inside O(W) it is f, whose values lie in [0, 1] on the space",
					func(c *Argument, inO Fact) {
						inUnion := c.Have(
							"x lies in the space",
							"x ∈ ⋃T",
							BySets(inO, inSpace))
						c.Show(
							"f(x) lies in [0, 1]",
							By(inO, GroupPremises(inUnion, values[1].At(x))))
					})
				b.Otherwise(
					"outside O(W) it is 0",
					func(c *Argument, outO Fact) {
						c.Show(
							"0 lies in [0, 1]",
							ByArith(outO))
					})
			}))
		oneOnC := a.Have(
			"it is 1 on C, which lies in O(W)",
			"∀x:A. x ∈ C ⇒ COND(x ∈ O(W), f(x), &0) = &1",
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				inC := b.Assume()
				inO := b.Have(
					"x lies in O(W)",
					"x ∈ O(W)",
					BySets(inC, parts[1]))
				b.Show(
					"f is 1 there",
					By(inO, GroupPremises(inC, values[3].At(x))))
			}))
		offL := a.Have(
			"it vanishes off L(W), which holds O(W)",
			"∀x:A. x ∉ L(W) ⇒ COND(x ∈ O(W), f(x), &0) = &0",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				outL := b.Assume()
				outO := b.Have(
					"x lies outside O(W)",
					"x ∉ O(W)",
					BySets(outL, parts[2]))
				b.Show(
					"so the value is 0",
					By(outO))
			}))
		a.Show(
			"so it is the cutoff, supported in the compact L(W) inside W",
			By(cutContinuous, parts[3], parts[4], bounded, oneOnC, offL))
	}),
})}

// ContinuousRealFiniteSum — a finite sum of continuous real functions is
// continuous: by induction on the finite index set, each new index adding
// one continuous summand.
var ContinuousRealFiniteSum = continuousRealFiniteSumThm{family.Add(registry.ProofEntry{
	Name: "ContinuousRealFiniteSum",
	Key:  "prop_20fb3f82734df96a",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀F:(B → A → real). ∀s:set(B).",
		Hypotheses: []string{
			"is_topology(T)",
			"finite(s)",
			"∀i:B. i ∈ s ⇒ continuous_map(T, real_topology, F(i))",
		},
		Conclusion: "continuous_map(T, real_topology, λx:A. Σ_{i∈s} F(i, x))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		F *Arrow2[B, A, Real],
		s *Expr[Set[B]],
		top, finiteS, each Fact,
	) {
		a.Show(
			"by induction on the finite index set",
			ByInduction(finite_set.FiniteInductFreshOn, finiteS, each,
				Case(
					"the empty sum is the constant zero",
					Simp(Fwd(real_sum.Clauses)),
					By(top, real_valued.ContinuousRealConstant)),
				Case(
					"a new index adds one continuous summand",
					Derive(func(b *Argument) {
						b.FixAs[B]("j")
						b.FixAs[Set[B]]("t")
						step := b.Conjuncts(
							b.Assume(),
							"the sum over t is continuous",
							"j is new to t",
							"t is finite",
							"F(j) is continuous",
							"each F over t is continuous")
						insertion := b.Have(
							"the sum over insert(j, t) is F(j) plus the sum over t",
							"∀y:A. Σ_{i∈insert(j, t)} F(i, y) = F(j, y) + Σ_{i∈t} F(i, y)",
							By(step[1], step[2], real_sum.Clauses))
						b.Do(Simp(Fwd(insertion)))
						b.Show(
							"a sum of two continuous functions is continuous",
							By(top, step[0], step[3], real_valued.ContinuousRealAdd))
					}))))
	}),
})}

// CompactCutoffs — a finite open cover of a compact set K in a locally
// compact metrizable space carries a partition of unity on K by test
// functions, each supported in its cover member. The cover is shrunk to
// compact pieces, each piece gets a cutoff inside its member, and the
// cutoffs are divided by the larger of their sum and 1, which is their sum
// on K.
var CompactCutoffs = compactCutoffsThm{family.Add(registry.ProofEntry{
	Name: "CompactCutoffs",
	Key:  "prop_dbce615c509527ca",
	Reading: "metrizable_space(T) is the whole of the separation asked: it makes T a topology and " +
		"gives the Hausdorff and normal properties the cutoffs use, and local compactness gives each " +
		"point of K a neighbourhood with compact closure. U is finite, so the sum over U is a finite " +
		"sum, and an empty U forces K = ∅, where the last conjunct says nothing. Each g(V) vanishes off " +
		"a compact set, being a test function, and only the closure of where it is nonzero is placed in V.",
	Build: family.Theorem(Statement{
		Binders: "∀T:set(set(A)). ∀K:set(A). ∀U:set(set(A)).",
		Hypotheses: []string{
			"metrizable_space(T)",
			"locally_compact_space(T)",
			"compact_in(T, K)",
			"finite(U)",
			"U ⊆ T",
			"K ⊆ ⋃U",
		},
		Conclusion: "∃g:(set(A) → A → real). " +
			"    (∀V:set(A). " +
			"        V ∈ U ⇒ " +
			"        g(V) ∈ radon_tests(T) ∧ " +
			"        closure(T, {x:A | g(V, x) ≠ &0}) ⊆ V ∧ " +
			"        (∀x:A. &0 ≤ g(V, x) ∧ g(V, x) ≤ &1)) ∧ " +
			"    (∀x:A. x ∈ K ⇒ Σ_{V∈U} g(V, x) = &1)",
	}, func(a *Argument, T *Expr[Set[Set[A]]], K *Expr[Set[A]], U *Expr[Set[Set[A]]],
		metrizable, locallyCompact, compactK, finiteU, open, covered Fact) {
		_, _, metric := a.Unpack2(a.Unfolded(metrizable, metric_space.MetrizableSpaceDef), "M", "d")
		top := a.Have(
			"a metrizable space is a topology",
			"is_topology(T)",
			By(metric, metric_space.MetricTopology))
		hausdorff := a.Have(
			"it is Hausdorff",
			"hausdorff(T)",
			By(Normalized, metric, metric_space.MetricHausdorff))
		normal := a.Have(
			"and normal",
			"normal_space(T)",
			By(Normalized, metric, real_valued.MetricNormal))
		_, _, shrunk := a.Unpack2As[Fun[Set[A], Set[A]], Fun[Set[A], Set[A]]](
			GroupPremises(
				top, hausdorff, locallyCompact, compactK, open, covered, At(CompactShrinking, T, K, U)),
			"O", "C")
		halves := a.Conjuncts(
			shrunk,
			"each member V holds a compact piece C(V) around an open O(V)",
			"the open pieces cover K")
		cutoffs := a.Have(
			"each compact piece has a cutoff inside its member",
			Statement{
				Binders:    "∀V:set(A).",
				Hypotheses: []string{"V ∈ U"},
				Conclusion: "∃f:(A → real). ∃L:set(A). " +
					"    continuous_map(T, real_topology, f) ∧ " +
					"    compact_in(T, L) ∧ " +
					"    L ⊆ V ∧ " +
					"    (∀x:A. &0 ≤ f(x) ∧ f(x) ≤ &1) ∧ " +
					"    (∀x:A. x ∈ C(V) ⇒ f(x) = &1) ∧ " +
					"    (∀x:A. x ∉ L ⇒ f(x) = &0)",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]()
				inU := b.Assume()
				openV := b.Have(
					"V is open",
					"V ∈ T",
					BySets(inU, open))
				b.Show(
					"CutoffFunction at C(V) inside V",
					By(
						top,
						normal,
						hausdorff,
						locallyCompact,
						openV,
						GroupPremises(inU, halves[0].At(V)),
						At(CutoffFunction, T, b.TermAs[Set[A]]("C(V)"), V)))
			}))
		_, _, chosen := a.Obtain2As[Fun[Set[A], Fun[A, Real]], Fun[Set[A], Set[A]]](
			"choose the cutoffs h(V), vanishing off compact sets L(V)",
			"∃h:(set(A) → A → real). ∃L:(set(A) → set(A)). ∀V:set(A). "+
				"    V ∈ U ⇒ "+
				"    continuous_map(T, real_topology, h(V)) ∧ "+
				"    compact_in(T, L(V)) ∧ "+
				"    L(V) ⊆ V ∧ "+
				"    (∀x:A. &0 ≤ h(V, x) ∧ h(V, x) ≤ &1) ∧ "+
				"    (∀x:A. x ∈ C(V) ⇒ h(V, x) = &1) ∧ "+
				"    (∀x:A. x ∉ L(V) ⇒ h(V, x) = &0)",
			By(cutoffs))
		eachContinuous := a.Have(
			"each cutoff is continuous",
			"∀V:set(A). V ∈ U ⇒ continuous_map(T, real_topology, h(V))",
			By(chosen))
		sumContinuous := a.Have(
			"so is their sum",
			"continuous_map(T, real_topology, λx:A. Σ_{W∈U} h(W, x))",
			By(top, finiteU, eachContinuous, ContinuousRealFiniteSum))
		maxStable := a.Have(
			"max moves by less than ε when its arguments move by less than ε",
			Statement{
				Binders:    "∀p q ε:real.",
				Hypotheses: []string{"&0 < ε"},
				Conclusion: "∃δ:real. " +
					"    &0 < δ ∧ (∀c e:real. |c - p| < δ ∧ |e - q| < δ ⇒ |max(c, e) - max(p, q)| < ε)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Real]("p")
				b.FixAs[Real]("q")
				eps := b.FixAs[Real]("ε")
				positive := b.Assume()
				b.Take(eps)
				b.Show(
					"δ = ε serves",
					ByArith(positive))
			}))
		_, nDef := a.LetAs[Fun[A, Real]]("N", "λx:A. max(Σ_{W∈U} h(W, x), &1)")
		denominatorContinuous := a.Have(
			"the denominator N = max(Σ h, 1) is continuous",
			"continuous_map(T, real_topology, N)",
			By(
				nDef,
				top,
				sumContinuous,
				maxStable,
				real_valued.ContinuousRealConstant.At(T, a.TermAs[Real]("&1")),
				At(real_valued.ContinuousRealJoint, T,
					a.TermAs[Fun[A, Real]]("λx:A. Σ_{W∈U} h(W, x)"),
					a.TermAs[Fun[A, Real]]("λx:A. &1"),
					a.TermAs[Fun[Real, Fun[Real, Real]]]("λc:real. λe:real. max(c, e)"))))
		atLeastOne := a.Have(
			"the denominator is at least 1",
			"∀x:A. &1 ≤ N(x)",
			nDef.Rw(),
			a.ForEach(func(x *Expr[A]) Action { return ByArith() }))
		a.Take(a.TermAs[Fun[Set[A], Fun[A, Real]]]("λV:set(A). λx:A. h(V, x) / N(x)"))
		members := a.Have(
			"each quotient is a test function supported in its member, with values in [0, 1]",
			Statement{
				Binders:    "∀V:set(A).",
				Hypotheses: []string{"V ∈ U"},
				Conclusion: "(λx:A. h(V, x) / N(x)) ∈ radon_tests(T) ∧ " +
					"closure(T, {x:A | h(V, x) / N(x) ≠ &0}) ⊆ V ∧ " +
					"(∀x:A. &0 ≤ h(V, x) / N(x) ∧ h(V, x) / N(x) ≤ &1)",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]()
				inU := b.Assume()
				facts := b.Conjuncts(
					GroupPremises(inU, chosen.At(V)),
					"h(V) is continuous",
					"L(V) is compact",
					"L(V) lies in V",
					"h(V) takes values in [0, 1]",
					"h(V) is 1 on C(V)",
					"h(V) vanishes off L(V)")
				positiveOnSpace := b.Have(
					"the denominator is positive",
					"∀x:A. x ∈ ⋃T ⇒ &0 < N(x)",
					Derive(func(c *Argument) {
						x := c.FixAs[A]()
						c.Assume()
						c.Show(
							"it is at least 1",
							ByArith(atLeastOne.At(x)))
					}))
				quotientContinuous := b.Have(
					"the quotient is continuous",
					"continuous_map(T, real_topology, λx:A. h(V, x) / N(x))",
					By(top, facts[0], denominatorContinuous, positiveOnSpace, real_valued.ContinuousRealDiv))
				vanishes := b.Have(
					"the quotient vanishes off L(V)",
					"∀x:A. x ∉ L(V) ⇒ h(V, x) / N(x) = &0",
					Derive(func(c *Argument) {
						x := c.FixAs[A]()
						outside := c.Assume()
						c.Show(
							"its numerator is 0",
							ByArith(GroupPremises(outside, facts[5].At(x)), atLeastOne.At(x)))
					}))
				support := b.Have(
					"its nonzero set lies in L(V)",
					"{x:A | h(V, x) / N(x) ≠ &0} ⊆ L(V)",
					BySets(vanishes))
				closedL := b.Have(
					"L(V) is closed",
					"closed_in(T, L(V))",
					By(top, hausdorff, facts[1], compact.CompactClosed))
				bounded := b.Have(
					"the quotient lies in [0, 1]",
					"∀x:A. &0 ≤ h(V, x) / N(x) ∧ h(V, x) / N(x) ≤ &1",
					Derive(func(c *Argument) {
						x := c.FixAs[A]()
						c.Show(
							"its numerator lies in [0, 1] and its denominator is at least 1",
							ByArith(facts[3].At(x), atLeastOne.At(x)))
					}))
				test := b.Have(
					"it is a test function",
					"(λx:A. h(V, x) / N(x)) ∈ radon_tests(T)",
					Unfold(RadonTestsDef),
					By(quotientContinuous, facts[1], vanishes))
				b.Show(
					"and the closure of its nonzero set lies in the closed L(V), inside V",
					By(
						test,
						bounded,
						facts[2],
						closedL,
						support,
						topological_space.ClosureMinimal,
						set_order.SubsetTrans))
			}))
		sumsToOne := a.Have(
			"on K the quotients sum to 1",
			"∀x:A. x ∈ K ⇒ Σ_{V∈U} h(V, x) / N(x) = &1",
			Derive(func(b *Argument) {
				x := b.FixAs[A]()
				inK := b.Assume()
				V, inV := b.UnpackAs[Set[A]](GroupPremises(inK, halves[1].At(x)), "V")
				parts := b.Conjuncts(
					inV,
					"V is a member of U",
					"x lies in O(V)")
				piece := b.Conjuncts(
					GroupPremises(parts[0], halves[0].At(V)),
					"O(V) is open",
					"O(V) lies in C(V)",
					"C(V) is compact",
					"C(V) lies in V")
				inC := b.Have(
					"x lies in C(V)",
					"x ∈ C(V)",
					BySets(parts[1], piece[1]))
				one := b.Have(
					"h(V) is 1 at x",
					"h(V, x) = &1",
					By(inC, GroupPremises(parts[0], chosen.At(V))))
				nonneg := b.Have(
					"every cutoff is nonnegative at x",
					"∀W:set(A). W ∈ U ⇒ &0 ≤ h(W, x)",
					By(chosen))
				dominates := b.Have(
					"so the sum is at least 1",
					"&1 ≤ Σ_{W∈U} h(W, x)",
					By(one, finiteU, nonneg, parts[0], real_sum.TermBound, real_order_ring.LessEqRefl))
				factored := b.Have(
					"the common denominator comes out of the sum",
					"Σ_{V∈U} h(V, x) / N(x) = (Σ_{V∈U} h(V, x)) / N(x)",
					Simp(Fwd(real_field.RealDivDef)),
					By(real_sum.ScalarRight))
				itself := b.Have(
					"so the denominator is the sum itself",
					"N(x) = Σ_{W∈U} h(W, x)",
					nDef.Rw(),
					ByArith(dominates))
				b.Show(
					"and the quotient is 1",
					ByArith(factored, itself, dominates))
			}))
		a.Show(
			"the quotients are the partition of unity",
			By(members, sumsToOne))
	}),
})}
