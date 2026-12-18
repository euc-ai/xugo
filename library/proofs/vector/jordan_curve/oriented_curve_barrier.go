// oriented_curve_barrier.go — two arcs across an oriented rectangle carry a barrier.

package jordan_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/path_connected"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/proofs/vector/convex_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OrientedCurveBarrier — a curve C in the rectangle [l, r] × [b, t], the union of two
// arcs A and B meeting only at points a and e of the vertical sides, at a height h
// that no other point of C on those sides has, traps a path component of the plane
// less C inside the rectangle, leaves the exterior of the rectangle in another, and
// carries a closed path-connected set P joining the horizontal sides within C and
// those two components, avoiding a and e. On the midline x = d take the highest
// curve point M, in A after exchanging the arcs if need be, the lowest point m of A
// below it, and the highest and lowest points p and q of B below m. The point
// between p and m is trapped, the midline beyond M and q reaches the exterior, and
// the route above M, through A, from m down to p, through B and below q is the
// barrier.
var OrientedCurveBarrier = orientedCurveBarrierThm{family.Add(registry.ProofEntry{
	Name: "OrientedCurveBarrier",
	Key:  "prop_396a0efa5f7990f1",
	Build: family.Sections(Statement{
		Binders: "∀l r b t h:real. ∀C A B:set(num → real). ∀a e:(num → real).",
		Hypotheses: []string{
			"l < r",
			"C ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			"b < h",
			"h < t",
			"∀x:(num → real). x ∈ C ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
			"a(0) = l",
			"e(0) = r",
			"a(1) = h",
			"e(1) = h",
			"A ∪ B = C",
			"A ∩ B = «arcEnds»",
			"homeomorphic(«I», subtopology(euclidean_topology(2), A))",
			"homeomorphic(«I», subtopology(euclidean_topology(2), B))",
			"path_connected_in(euclidean_topology(2), «insideA»)",
			"path_connected_in(euclidean_topology(2), «insideB»)",
		},
		Conclusion: "∃z w n s:(num → real). ∃P:set(num → real). " +
			"    z ∈ «curveComplement» ∧ " +
			"    w ∈ «rectExterior» ∧ " +
			"    path_component(«complementTopology», z) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
			"    «rectExterior» ⊆ path_component(«complementTopology», w) ∧ " +
			"    closed_in(euclidean_topology(2), P) ∧ " +
			"    path_connected_in(euclidean_topology(2), P) ∧ " +
			"    P ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
			"    P ⊆ C ∪ path_component(«complementTopology», z) ∪ path_component(«complementTopology», w) ∧ " +
			"    a ∉ P ∧ " +
			"    e ∉ P ∧ " +
			"    n ∈ P ∧ " +
			"    s ∈ P ∧ " +
			"    n(1) = t ∧ " +
			"    s(1) = b",
		Abbrev: Abbrev{
			{Name: "rect", Text: "{z:(num → real) | l ≤ z(0) ∧ z(0) ≤ r ∧ b ≤ z(1) ∧ z(1) ≤ t}"},
			{Name: "curveArcs", Text: "A ∪ B"},
			{Name: "verticalLine", Text: "λd:real. λS:set(real). «coordBox»(⟦d,d⟧, S)"},
			{Name: "bottomEdge", Text: "«coordBox»(⟦l,r⟧,⟦b,b⟧)"},
			{Name: "topEdge", Text: "«coordBox»(⟦l,r⟧,⟦t,t⟧)"},
			{Name: "lowerBoundary", Text: "«bottomEdge» ∪ «verticalLine»(l, ⟦b,h⟭) ∪ «verticalLine»(r, ⟦b,h⟭)"},
			{Name: "upperBoundary", Text: "«topEdge» ∪ «verticalLine»(l, ⟬h,t⟧) ∪ «verticalLine»(r, ⟬h,t⟧)"},
			{Name: "openRect", Text: "«coordBox»(⟬l,r⟭,⟬b,t⟭)"},
			{Name: "arcEnds", Text: "{a,e}"},
			{Name: "insideA", Text: "A ∖ «arcEnds»"},
			{Name: "lowerSlice", Text: "λu:real. «verticalLine»(d, ⟦b,u⟧)"},
			{Name: "northPoint", Text: "«xy»(d,t)"},
			{Name: "southPoint", Text: "«xy»(d,b)"},
			{Name: "outerNorth", Text: "«xy»(d, t + &1)"},
			{Name: "outerSouth", Text: "«xy»(d, b - &1)"},
			{Name: "insideB", Text: "B ∖ «arcEnds»"},
			{Name: "arcComplement", Text: "vec_plane ∖ «curveArcs»"},
			{Name: "arcComplementTopology", Text: "subtopology(euclidean_topology(2), «arcComplement»)"},
			{Name: "rectExterior", Text: "vec_plane ∖ «coordBox»(⟦l, r⟧, ⟦b, t⟧)"},
			{Name: "curveComplement", Text: "vec_plane ∖ C"},
			{Name: "complementTopology", Text: "subtopology(euclidean_topology(2), «curveComplement»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The point «xy»(a, b) is a plane vector with coordinates a and b.
			planeCoordinates := ctx.Lemma("∀a b:real. "+
				"    vec⟨2⟩(λi:num. «xy»(a, b, i)) ∧ "+
				"    (λi:num. «xy»(a, b, i))(0) = a ∧ "+
				"    (λi:num. «xy»(a, b, i))(1) = b",
				func(arg *Argument, a, b *Expr[Real]) {
					vector := arg.Have(
						"Its coordinates past the second vanish, so it is a plane vector",
						"vec⟨2⟩(λi:num. «xy»(a, b, i))",
						Simp(Fwd(vec_space.VecDef)),
						Derive(func(f *Argument) {
							f.FixAs[Nat]("i")
							past := f.Assume()
							f.Show(
								"a coordinate past the second is zero",
								ByArith(past),
							)
						}),
					)
					arg.Show(
						"Its first coordinate is a and its second b",
						ByArith(vector),
					)
				})
			// A path-connected set joining the left side to the right one crosses a chain of three
			// path-connected sets joining the top to the bottom.
			crossesChain := ctx.Lemma(Statement{
				Binders: "∀l r b t:real. ∀j n p s:set(num → real). ∀a e h k:(num → real).",
				Hypotheses: []string{
					"j ⊆ «rect»",
					"n ∪ p ∪ s ⊆ «rect»",
					"path_connected_in(euclidean_topology(2), j)",
					"path_connected_in(euclidean_topology(2), n)",
					"path_connected_in(euclidean_topology(2), p)",
					"path_connected_in(euclidean_topology(2), s)",
					"a ∈ j",
					"e ∈ j",
					"h ∈ n",
					"k ∈ s",
					"n ∩ p ≠ ∅",
					"p ∩ s ≠ ∅",
					"a(0) = l",
					"e(0) = r",
					"h(1) = t",
					"k(1) = b",
				},
				Conclusion: "j ∩ (n ∪ p ∪ s) ≠ ∅",
			},
				func(
					arg *Argument,
					l, r, b, t *Expr[Real],
					j, n, p, s *Expr[Set[Fun[Nat, Real]]],
					a, e, h, k *Arrow[Nat, Real],
					jInRect, chainInRect, jConnected, nConnected, pConnected, sConnected, aInJ, eInJ, hInN, kInS, nMeetsP, pMeetsS, aLeft, eRight, hTop, kBottom Fact,
				) {
					npMeetsS := arg.Have(
						"n ∪ p meets s, as p does",
						"(n ∪ p) ∩ s ≠ ∅",
						BySets(pMeetsS),
					)
					npConnected := arg.Have(
						"Two path-connected sets that meet have a path-connected union",
						"path_connected_in(euclidean_topology(2), n ∪ p)",
						By(nMeetsP, nConnected, pConnected, path_connected.PathConnectedUnion),
					)
					chainConnected := arg.Have(
						"Adding s keeps the union path connected",
						"path_connected_in(euclidean_topology(2), n ∪ p ∪ s)",
						By(npMeetsS, npConnected, sConnected, path_connected.PathConnectedUnion),
					)
					hInChain := arg.Have(
						"The top point h lies on the chain",
						"h ∈ n ∪ p ∪ s",
						BySets(hInN),
					)
					kInChain := arg.Have(
						"The bottom point k lies on the chain",
						"k ∈ n ∪ p ∪ s",
						BySets(kInS),
					)
					horizontal := arg.Have(
						"j lies in the horizontal strip",
						"j ⊆ {z:num → real | b ≤ z(1) ∧ z(1) ≤ t}",
						BySets(jInRect),
					)
					vertical := arg.Have(
						"n ∪ p ∪ s lies in the vertical strip",
						"n ∪ p ∪ s ⊆ {z:num → real | l ≤ z(0) ∧ z(0) ≤ r}",
						BySets(chainInRect),
					)
					arg.Show(
						"j crosses the chain, which joins the top side to the bottom side",
						By(
							horizontal,
							vertical,
							jConnected,
							chainConnected,
							aInJ,
							eInJ,
							hInChain,
							kInChain,
							aLeft,
							eRight,
							hTop,
							kBottom,
							PathConnectedRectangleCrossing.At(
								l, r, b, t, j, arg.TermAs[Set[Fun[Nat, Real]]]("n ∪ p ∪ s"), a, e, k, h)),
					)
				})
			// An open set of the unit interval containing a positive time contains an earlier one.
			openBelow := ctx.Lemma(Statement{
				Binders: "∀S:set(real). ∀v:real.",
				Hypotheses: []string{
					"S ∈ «I»",
					"v ∈ S",
					"&0 < v",
				},
				Conclusion: "∃w:real. w ∈ S ∧ w < v",
			},
				func(a *Argument, S *Expr[Set[Real]], v *Expr[Real], sOpen, vInS, vPositive Fact) {
					_, traceOfOpen := a.Obtain(
						"S is the trace on the unit interval of an open set U of the line",
						"∃U:set(real). S = U ∩ ⟦&0, &1⟧ ∧ U ∈ real_topology",
						By(
							sOpen,
							At(
								topological_space.OpenInSubtopology.Inst[Real](),
								a.TermAs[Set[Set[Real]]]("real_topology"),
								a.TermAs[Set[Real]]("⟦&0, &1⟧"),
								S)),
					)
					trace := a.Conjuncts(
						traceOfOpen,
						"S is U cut down to the unit interval",
						"U is open")
					vInU := a.Have(
						"v lies in U",
						"v ∈ U",
						BySets(trace[0], vInS),
					)
					vInUnit := a.Have(
						"v lies in the unit interval",
						"v ∈ ⟦&0, &1⟧",
						BySets(trace[0], vInS),
					)
					lo, _, rationalAround := a.Obtain2As[Real, Real](
						"An open interval with rational ends around v lies in U",
						"∃l r:real. rational(l) ∧ rational(r) ∧ l < v ∧ v < r ∧ ⟬l, r⟭ ⊆ U",
						By(trace[1], vInU, real_topology.RationalIntervalInside),
					)
					interval := a.Conjuncts(
						rationalAround,
						"l is rational",
						"r is rational",
						"l lies below v",
						"r lies above v",
						"the interval lies in U")
					maxBelow := a.Have(
						"The larger of 0 and l lies below v",
						"max(&0, l) < v",
						By(vPositive, interval[2], real_sup_inf.MaxLessThan),
					)
					maxRefl := a.Have(
						"The larger of 0 and l is at most itself",
						"max(&0, l) ≤ max(&0, l)",
						By(real_order_ring.LessEqRefl),
					)
					maxBounds := a.Have(
						"The larger of 0 and l bounds 0 and l",
						"&0 ≤ max(&0, l) ∧ l ≤ max(&0, l)",
						By(maxRefl, At(real_sup_inf.MaxLessEq, a.TermAs[Real]("&0"), lo, a.TermAs[Real]("max(&0, l)"))),
					)
					m, mDef := a.LetAs[Real]("m", "(max(&0, l) + v) / &2")
					midpoint := a.Have(
						"The midpoint m of that larger number and v lies above 0 and l and below v",
						"&0 ≤ m ∧ l < m ∧ m < v",
						ByArith(mDef, maxBelow, maxBounds),
					)
					midInUnit := a.Have(
						"m lies in the unit interval",
						"m ∈ ⟦&0, &1⟧",
						ByArith(vInUnit, midpoint),
					)
					midInInterval := a.Have(
						"m lies in the rational interval",
						"m ∈ ⟬l, r⟭",
						ByArith(midpoint, interval[3]),
					)
					midInS := a.Have(
						"so m lies in S",
						"m ∈ S",
						BySets(midInUnit, midInInterval, trace[0], interval[4]),
					)
					a.Take(m)
					a.Show(
						"m is such a point",
						By(midInS, midpoint),
					)
				})
			// A path from an open set O inside a closed set K to a point outside K has a
			// path-connected initial piece inside K that reaches a point outside O.
			exitArc := ctx.Lemma(Statement{
				Binders: "∀T:set(set(A)). ∀O K:set(A). ∀p:(real → A).",
				Hypotheses: []string{
					"O ∈ T",
					"closed_in(T, K)",
					"O ⊆ K",
					"path_in(T, p)",
					"p(&0) ∈ O",
					"p(&1) ∉ K",
				},
				Conclusion: "∃P:set(A). ∃w:A. " +
					"    path_connected_in(T, P) ∧ P ⊆ «prefixTrace»(&1) ∩ K ∧ p(&0) ∈ P ∧ w ∈ P ∧ w ∉ O",
				Abbrev: Abbrev{
					{Name: "outsideOpen", Text: "⋃T ∖ O"},
					{Name: "outsideClosed", Text: "⋃T ∖ K"},
					{Name: "exitTimes", Text: "preimage_on(⋃«I», p, «outsideClosed»)"},
					{Name: "prefixTrace", Text: "λv:real. image(p, ⟦&0,v⟧)"},
				},
			},
				func(
					a *Argument,
					T *Expr[Set[Set[A]]],
					O, K *Expr[Set[A]],
					p *Arrow[Real, A],
					oOpen, kClosed, oInK, path, startInO, endOutsideK Fact,
				) {
					outsideOClosed := a.Have(
						"The complement of O is closed",
						"closed_in(T, «outsideOpen»)",
						By(oOpen, At(topological_space.OpenClosedComplement.Inst[A](), T, O)),
					)
					traceConnected := a.Have(
						"The trace of the path is connected",
						"connected_in(T, «prefixTrace»(&1))",
						By(path, path_connected.PathImageConnected),
					)
					traceInSpace := a.Have(
						"The trace lies in the space",
						"«prefixTrace»(&1) ⊆ ⋃T",
						By(
							traceConnected,
							At(connected.ConnectedInDef.Inst[A](), T, a.TermAs[Set[A]]("«prefixTrace»(&1)"))),
					)
					oneInUnit := a.Have(
						"1 lies in the unit interval",
						"&1 ∈ ⟦&0, &1⟧",
						ByArith(),
					)
					endOnTrace := a.Have(
						"The end of the path lies on its trace",
						"p(&1) ∈ «prefixTrace»(&1)",
						By(oneInUnit, set_basic.InImage),
					)
					endOutsideO := a.Have(
						"The end of the path lies outside O",
						"p(&1) ∈ «outsideOpen»",
						BySets(endOnTrace, traceInSpace, endOutsideK, oInK),
					)
					v, firstExit := a.ObtainAs[Real](
						"Take the first time v at which the path is outside O",
						"∃v:real. "+
							"    v ∈ ⟦&0, &1⟧ ∧ p(v) ∈ «outsideOpen» ∧ (∀w:real. w ∈ ⟦&0, &1⟧ ∧ w < v ⇒ p(w) ∉ «outsideOpen»)",
						By(
							path,
							outsideOClosed,
							oneInUnit,
							endOutsideO,
							path_connected.PathFirstEntry.At(T, p, a.TermAs[Set[A]]("«outsideOpen»"), a.TermAs[Real]("&1"))),
					)
					exit := a.Conjuncts(
						firstExit,
						"v lies in the unit interval",
						"at v the path is outside O",
						"before v the path stays in O")
					vNonzero := a.Have(
						"v is not the start, where the path is in O",
						"v ≠ &0",
						BySets(exit[1], startInO),
					)
					vPositive := a.Have(
						"v is positive",
						"&0 < v",
						ByArith(vNonzero, exit[0]),
					)
					pathContinuous := a.Have(
						"The path is a continuous map on the unit interval",
						"continuous_map(«I», T, p)",
						By(path, path_connected.PathInDef),
					)
					outsideKOpen := a.Have(
						"The complement of K is open",
						"«outsideClosed» ∈ T",
						By(kClosed, topological_space.ClosedInDef),
					)
					exitTimesOpen := a.Have(
						"The times at which the path is outside K form an open set of the unit interval",
						"«exitTimes» ∈ «I»",
						By(
							pathContinuous,
							outsideKOpen,
							At(
								continuous.PreimageOpen.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[A]()),
								a.TermAs[Set[Set[Real]]]("«I»"),
								T,
								p,
								a.TermAs[Set[A]]("«outsideClosed»"))),
					)
					unitSpace := a.Have(
						"The underlying set of the unit interval topology is the unit interval",
						"big_union(«I») = ⟦&0, &1⟧",
						By(
							topological_space.SubtopologySpaceOfSubset.At(
								a.TermAs[Set[Set[Real]]]("real_topology"),
								a.TermAs[Set[Real]]("⟦&0, &1⟧")),
							real_topology.RealSpace,
							set_order.SubsetUniv),
					)
					exitTimesSet := a.Have(
						"The times outside K, written as a set of times",
						"«exitTimes» = {u:real | u ∈ ⟦&0, &1⟧ ∧ p(u) ∈ «outsideClosed»}",
						BySets(unitSpace),
					)
					vInK := a.Have(
						"At v the path is still in K",
						"p(v) ∈ K",
						Derive(func(f *Argument) {
							outside := f.SupposeNot()
							vExits := f.Have(
								"Otherwise v is a time at which the path is outside K",
								"v ∈ «exitTimes»",
								BySets(exitTimesSet, exit[0], outside, exit[1]),
							)
							u, earlierExit := f.ObtainAs[Real](
								"and, those times being open, an earlier time is one too",
								"∃u:real. u ∈ «exitTimes» ∧ u < v",
								By(exitTimesOpen, vExits, vPositive, At(openBelow, f.TermAs[Set[Real]]("«exitTimes»"), v)),
							)
							earlier := f.Conjuncts(
								earlierExit,
								"u is a time outside K",
								"u comes before v")
							uOutsideK := f.Have(
								"At u the path is outside K",
								"u ∈ ⟦&0, &1⟧ ∧ p(u) ∈ «outsideClosed»",
								BySets(exitTimesSet, earlier[0]),
							)
							uInO := f.Have(
								"Before v the path is in O",
								"p(u) ∉ «outsideOpen»",
								By(uOutsideK, earlier[1], exit[2].At(u)),
							)
							f.Show(
								"O lies in K, a contradiction",
								BySets(uInO, uOutsideK, oInK),
							)
						}),
					)
					prefixInUnit := a.Have(
						"⟦0, v⟧ lies in the unit interval",
						"⟦&0, v⟧ ⊆ ⟦&0, &1⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(exit[0]),
					)
					prefixConnected := a.Have(
						"The trace up to v is path connected",
						"path_connected_in(T, «prefixTrace»(v))",
						By(
							real_topology.ClosedIntervalIsInterval.At(a.TermAs[Real]("&0"), v),
							prefixInUnit,
							path,
							path_connected.PathIntervalImage.At(T, p, a.TermAs[Set[Real]]("⟦&0, v⟧"))),
					)
					prefixInKPointwise := a.Have(
						"Up to v the path stays in K",
						"∀u:real. u ∈ ⟦&0, v⟧ ⇒ p(u) ∈ K",
						Derive(func(f *Argument) {
							u := f.FixAs[Real]("u")
							uInPrefix := f.Assume()
							f.Cases(f.Term("u = v"))
							f.When(
								"At v the path is in K",
								func(c *Argument, atV Fact) {
									c.Show(
										"p(v) lies in K",
										By(Normalized, atV, vInK),
									)
								})
							f.Otherwise(
								"Before v the path is in O, which lies in K",
								func(c *Argument, beforeV Fact) {
									uInUnit := c.Have(
										"u lies in the unit interval",
										"u ∈ ⟦&0, &1⟧",
										BySets(uInPrefix, prefixInUnit),
									)
									uBeforeV := c.Have(
										"u comes before v",
										"u < v",
										ByArith(uInPrefix, beforeV),
									)
									uInOBefore := c.Have(
										"Before v the path is in O",
										"p(u) ∉ «outsideOpen»",
										By(uInUnit, uBeforeV, exit[2].At(u)),
									)
									uOnTrace := c.Have(
										"p(u) lies on the trace",
										"p(u) ∈ «prefixTrace»(&1)",
										By(uInUnit, set_basic.InImage),
									)
									c.Show(
										"O lies in K",
										BySets(uOnTrace, traceInSpace, uInOBefore, oInK),
									)
								})
						}),
					)
					prefixInK := a.Have(
						"The trace up to v lies in K",
						"«prefixTrace»(v) ⊆ K",
						By(
							prefixInKPointwise,
							At(
								set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[A]()),
								p,
								a.TermAs[Set[Real]]("⟦&0, v⟧"),
								K)),
					)
					prefixInTrace := a.Have(
						"The trace up to v lies in the whole trace",
						"«prefixTrace»(v) ⊆ «prefixTrace»(&1)",
						BySets(prefixInUnit),
					)
					prefixInBoth := a.Have(
						"The trace up to v lies in the trace and in K",
						"«prefixTrace»(v) ⊆ «prefixTrace»(&1) ∩ K",
						BySets(prefixInK, prefixInTrace),
					)
					zeroInPrefix := a.Have(
						"0 lies in ⟦0, v⟧",
						"&0 ∈ ⟦&0, v⟧",
						ByArith(exit[0]),
					)
					startOnPrefix := a.Have(
						"The start lies on the trace up to v",
						"p(&0) ∈ «prefixTrace»(v)",
						By(zeroInPrefix, set_basic.InImage),
					)
					vInPrefix := a.Have(
						"v lies in ⟦0, v⟧",
						"v ∈ ⟦&0, v⟧",
						ByArith(exit[0]),
					)
					exitOnPrefix := a.Have(
						"p(v) lies on the trace up to v",
						"p(v) ∈ «prefixTrace»(v)",
						By(vInPrefix, set_basic.InImage),
					)
					exitOutsideO := a.Have(
						"p(v) lies outside O",
						"p(v) ∉ O",
						BySets(exit[1]),
					)
					a.Show(
						"The trace up to v, with the point p(v)",
						Witness(a.TermAs[Set[A]]("«prefixTrace»(v)")),
						Witness(p.Apply(v)),
						By(prefixConnected, prefixInBoth, startOnPrefix, exitOnPrefix, exitOutsideO),
					)
				})
			// The component U of the gap point stays in K: a path out of it would leave through a
			// gate of the rectangle, and then A or B would cross a barrier from the top to the
			// bottom that it misses.
			gapTrapped := ctx.Lemma(Statement{
				Binders: "∀l r b t:real. ∀O K A B N S L H U:set(num → real). ∀a e n s z:(num → real).",
				Hypotheses: []string{
					"O ∈ euclidean_topology(2)",
					"closed_in(euclidean_topology(2), K)",
					"O ⊆ K",
					"K ⊆ «rect»",
					"«curveArcs» ⊆ K",
					"N ∪ S ⊆ K",
					"L ∪ H ⊆ K",
					"path_connected_in(euclidean_topology(2), A)",
					"path_connected_in(euclidean_topology(2), B)",
					"path_connected_in(euclidean_topology(2), N)",
					"path_connected_in(euclidean_topology(2), S)",
					"path_connected_in(euclidean_topology(2), L)",
					"path_connected_in(euclidean_topology(2), H)",
					"path_connected_in(euclidean_topology(2), U)",
					"A ∩ S = ∅",
					"B ∩ N = ∅",
					"L ∩ «curveArcs» = ∅",
					"H ∩ «curveArcs» = ∅",
					"U ∩ «curveArcs» = ∅",
					"«rectangleGates» ⊆ L ∪ H",
					"a ∈ A ∩ B",
					"e ∈ A ∩ B",
					"n ∈ N ∩ H",
					"s ∈ S ∩ L",
					"z ∈ O ∩ U ∩ N ∩ S",
					"a(0) = l",
					"e(0) = r",
					"n(1) = t",
					"s(1) = b",
				},
				Conclusion: "U ⊆ K",
				Abbrev: Abbrev{
					{Name: "rectangleGates", Text: "(K ∖ O) ∖ «curveArcs»"},
				},
			},
				func(
					arg *Argument,
					l, r, b, t *Expr[Real],
					O, K, A, B, N, S, L, H, U *Expr[Set[Fun[Nat, Real]]],
					a, e, n, s, z *Arrow[Nat, Real],
					oOpen, kClosed, oInK, kInRect, arcsInK, passagesInK, boundariesInK, aConnected, bConnected, nConnected, sConnected, lConnected, hConnected, uConnected, aMissesS, bMissesN, lMissesArcs, hMissesArcs, uMissesArcs, gatesCovered, aShared, eShared, nInNH, sInSL, zShared, aLeft, eRight, nTop, sBottom Fact,
				) {
					uInKPointwise := arg.Have(
						"Every point y of U lies in K",
						"∀y:(num → real). y ∈ U ⇒ y ∈ K",
						Derive(func(f *Argument) {
							f.FixAs[Fun[Nat, Real]]("y")
							yInU := f.Assume()
							yOutsideK := f.SupposeNot()
							zInU := f.Have(
								"z lies in U",
								"z ∈ U",
								BySets(zShared),
							)
							path, pathInU := f.ObtainAs[Fun[Real, Fun[Nat, Real]]](
								"U is path connected: take a path in U from z to y",
								"∃p:(real → num → real). "+
									"    path_in(euclidean_topology(2), p) ∧ image(p, ⟦&0, &1⟧) ⊆ U ∧ p(&0) = z ∧ p(&1) = y",
								By(
									zInU,
									yInU,
									uConnected,
									At(
										path_connected.PathConnectedInDef.Inst[Fun[Nat, Real]](),
										f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
										U)),
							)
							pathParts := f.Conjuncts(
								pathInU,
								"p is a path",
								"its trace lies in U",
								"it starts at z",
								"it ends at y")
							startInO := f.Have(
								"The path starts in O",
								"p(&0) ∈ O",
								BySets(pathParts[2], zShared),
							)
							endOutsideK := f.Have(
								"The path ends outside K",
								"p(&1) ∉ K",
								By(Normalized, pathParts[3], yOutsideK),
							)
							P, _, arc := f.Obtain2As[Set[Fun[Nat, Real]], Fun[Nat, Real]](
								"An initial piece P of the path is path connected, lies in K and reaches a point w outside O",
								"∃P:set(num → real). ∃w:(num → real). "+
									"    path_connected_in(euclidean_topology(2), P) ∧ "+
									"    P ⊆ image(p, ⟦&0, &1⟧) ∩ K ∧ "+
									"    p(&0) ∈ P ∧ "+
									"    w ∈ P ∧ "+
									"    w ∉ O",
								By(
									oOpen,
									kClosed,
									oInK,
									pathParts[0],
									startInO,
									endOutsideK,
									At(
										ctx.AtTypeVars(exitArc, TypeBinder.BindA[Fun[Nat, Real]]()),
										f.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
										O,
										K,
										path)),
							)
							arcParts := f.Conjuncts(
								arc,
								"P is path connected",
								"P lies on the path, within K",
								"P contains the start",
								"w lies on P",
								"w lies outside O")
							arcInK := f.Have(
								"P lies in K",
								"P ⊆ K",
								BySets(arcParts[1]),
							)
							arcInU := f.Have(
								"P lies in U",
								"P ⊆ U",
								BySets(arcParts[1], pathParts[1]),
							)
							zOnArc := f.Have(
								"z lies on P",
								"z ∈ P",
								By(Normalized, arcParts[2], pathParts[2]),
							)
							wInGate := f.Have(
								"w lies in a gate of the rectangle",
								"w ∈ «rectangleGates»",
								BySets(arcParts[3], arcInK, arcInU, uMissesArcs, arcParts[4]),
							)
							wInLOrH := f.Have(
								"The gates lie in L or in H",
								"w ∈ L ∨ w ∈ H",
								BySets(wInGate, gatesCovered),
							)
							f.Cases(f.Term("w ∈ L"))
							f.When(
								"If w lies in L, B crosses the chain N, P, L from the top to the bottom, which it misses",
								func(o *Argument, wInL Fact) {
									bInRect := o.Have(
										"B lies in the rectangle",
										"B ⊆ «rect»",
										BySets(kInRect, arcsInK),
									)
									chainLInRect := o.Have(
										"N ∪ P ∪ L lies in the rectangle",
										"N ∪ P ∪ L ⊆ «rect»",
										BySets(kInRect, arcInK, passagesInK, boundariesInK),
									)
									aInB := o.Have(
										"a lies in B",
										"a ∈ B",
										BySets(aShared),
									)
									eInB := o.Have(
										"e lies in B",
										"e ∈ B",
										BySets(eShared),
									)
									nInN := o.Have(
										"n lies in N",
										"n ∈ N",
										BySets(nInNH),
									)
									sInL := o.Have(
										"s lies in L",
										"s ∈ L",
										BySets(sInSL),
									)
									zLinks := o.Have(
										"N and P meet at z",
										"N ∩ P ≠ ∅",
										BySets(zShared, zOnArc),
									)
									wLinks := o.Have(
										"P and L meet at w",
										"P ∩ L ≠ ∅",
										BySets(wInL, arcParts[3]),
									)
									bCrosses := o.Have(
										"B joins the sides, so it crosses the chain N, P, L from the top to the bottom",
										"B ∩ (N ∪ P ∪ L) ≠ ∅",
										By(
											bInRect,
											chainLInRect,
											bConnected,
											nConnected,
											arcParts[0],
											lConnected,
											aInB,
											eInB,
											nInN,
											sInL,
											zLinks,
											wLinks,
											aLeft,
											eRight,
											nTop,
											sBottom,
											At(crossesChain, l, r, b, t, B, N, P, L, a, e, n, s)),
									)
									o.Show(
										"but B misses N, and L and P miss the arcs",
										BySets(bMissesN, lMissesArcs, arcInU, uMissesArcs, bCrosses),
									)
								})
							f.Otherwise(
								"Otherwise w lies in H, and A crosses the chain H, "+
									"P, S from the top to the bottom, which it misses",
								func(o *Argument, wNotInL Fact) {
									wInH := o.Have(
										"w lies in H",
										"w ∈ H",
										By(wNotInL, wInLOrH),
									)
									aInRect := o.Have(
										"A lies in the rectangle",
										"A ⊆ «rect»",
										BySets(kInRect, arcsInK),
									)
									chainHInRect := o.Have(
										"H ∪ P ∪ S lies in the rectangle",
										"H ∪ P ∪ S ⊆ «rect»",
										BySets(kInRect, arcInK, passagesInK, boundariesInK),
									)
									aInA := o.Have(
										"a lies in A",
										"a ∈ A",
										BySets(aShared),
									)
									eInA := o.Have(
										"e lies in A",
										"e ∈ A",
										BySets(eShared),
									)
									nInH := o.Have(
										"n lies in H",
										"n ∈ H",
										BySets(nInNH),
									)
									sInS := o.Have(
										"s lies in S",
										"s ∈ S",
										BySets(sInSL),
									)
									wLinksH := o.Have(
										"H and P meet at w",
										"H ∩ P ≠ ∅",
										BySets(wInH, arcParts[3]),
									)
									zLinksS := o.Have(
										"P and S meet at z",
										"P ∩ S ≠ ∅",
										BySets(zShared, zOnArc),
									)
									aCrosses := o.Have(
										"A joins the sides, so it crosses the chain H, P, S from the top to the bottom",
										"A ∩ (H ∪ P ∪ S) ≠ ∅",
										By(
											aInRect,
											chainHInRect,
											aConnected,
											hConnected,
											arcParts[0],
											sConnected,
											aInA,
											eInA,
											nInH,
											sInS,
											wLinksH,
											zLinksS,
											aLeft,
											eRight,
											nTop,
											sBottom,
											At(crossesChain, l, r, b, t, A, H, P, S, a, e, n, s)),
									)
									o.Show(
										"but A misses S, and H and P miss the arcs",
										BySets(aMissesS, hMissesArcs, arcInU, uMissesArcs, aCrosses),
									)
								})
						}),
					)
					arg.Show(
						"So U lies in K",
						BySets(uInKPointwise),
					)
				})
			// A box of two intervals is path connected, being convex.
			boxConnected := ctx.Lemma(Statement{
				Binders: "∀s t:set(real).",
				Hypotheses: []string{
					"real_interval(s)",
					"real_interval(t)",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), «coordBox»(s, t))",
			},
				func(a *Argument, s, t *Expr[Set[Real]], h2 Fact) {
					convexBox := a.Have(
						"A segment between two points of the box stays in the box",
						"convex(«coordBox»(s, t))",
						Simp(Fwd(convex.Segment)),
						Derive(func(f *Argument) {
							f.Fix("x")
							f.Fix("y")
							u := f.FixAs[Real]("u")
							ends := f.Assume()
							vector := f.Have(
								"The combination is a plane vector",
								"vec⟨2⟩((&1 - u) • x + u • y)",
								By(ends, vec_space.VecSmul.Read(real_ring.CommRing), vec_space.VecAdd.Read(real_ring.CommRing)),
							)
							first := f.Have(
								"Its first coordinate lies between those of x and y, in the interval s",
								"((&1 - u) • x + u • y)(0) ∈ s",
								Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
								ByArith(
									h2,
									ends,
									real_topology.IntervalSegment.At(s, f.TermAs[Real]("y(0)"), f.TermAs[Real]("x(0)"), u)),
							)
							second := f.Have(
								"Its second coordinate lies between those of x and y, in the interval t",
								"((&1 - u) • x + u • y)(1) ∈ t",
								Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef)),
								ByArith(
									h2,
									ends,
									real_topology.IntervalSegment.At(t, f.TermAs[Real]("y(1)"), f.TermAs[Real]("x(1)"), u)),
							)
							f.Show(
								"The combination lies in the box",
								By(vector, first, second),
							)
						}),
					)
					planar := a.Have(
						"The box lies in the plane",
						"«coordBox»(s, t) ⊆ vec_plane",
						BySets(),
					)
					a.Show(
						"A convex set of the plane is path connected",
						By(
							convexBox,
							planar,
							euclidean.VecPlaneDef,
							convex_topology.ConvexPathConnected.At(
								a.TermAs[Nat]("2"), a.TermAs[Set[Fun[Nat, Real]]]("«coordBox»(s, t)"))),
					)
				})
			// Two plane points with the same coordinates are equal.
			planeExtensionality := ctx.Lemma(Statement{
				Binders: "∀x y:(num → real).",
				Hypotheses: []string{
					"vec⟨2⟩(x)",
					"vec⟨2⟩(y)",
					"x(0) = y(0)",
					"x(1) = y(1)",
				},
				Conclusion: "x = y",
			},
				func(a *Argument, x, y *Arrow[Nat, Real], xPlane, yPlane, sameFirst, sameSecond Fact) {
					coordinates := a.Have(
						"x and y agree at both coordinates of the plane",
						"∀i:num. i < 2 ⇒ x(i) = y(i)",
						Derive(func(f *Argument) {
							f.Fix("k")
							below := f.Assume()
							index := f.Have(
								"A coordinate of the plane is the first or the second",
								"k = 0 ∨ k = 1",
								ByArith(below),
							)
							f.Show(
								"x and y agree at that coordinate",
								By(Normalized, index, sameFirst, sameSecond),
							)
						}),
					)
					a.Show(
						"x = y",
						By(
							xPlane,
							yPlane,
							coordinates,
							At(vec_space.Extensionality, a.TermAs[Real]("&0"), a.TermAs[Nat]("2"), x, y)),
					)
				})
			// A box grows with its sides.
			boxMonotone := ctx.Lemma(Statement{
				Binders: "∀s u t v:set(real).",
				Hypotheses: []string{
					"s ⊆ u",
					"t ⊆ v",
				},
				Conclusion: "«coordBox»(s, t) ⊆ «coordBox»(u, v)",
			},
				func(a *Argument, s, u, t, v *Expr[Set[Real]], sides Fact) {
					a.Show(
						"Each coordinate stays in the larger side",
						BySets(sides),
					)
				})
			// The lower and the upper boundary of the rectangle, split at height h, are path
			// connected and lie in it.
			rectangleBoundary := ctx.Lemma(Statement{
				Binders: "∀l r b t h:real.",
				Hypotheses: []string{
					"l < r",
					"b < h",
					"h < t",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), «lowerBoundary») ∧ " +
					"path_connected_in(euclidean_topology(2), «upperBoundary») ∧ " +
					"«lowerBoundary» ∪ «upperBoundary» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
			},
				func(a *Argument, l, r, b, t, h *Expr[Real], lBelowR, bBelowH, hBelowT Fact) {
					leftLowerConnected := a.Have(
						"The left side below h is path connected",
						"path_connected_in(euclidean_topology(2), «verticalLine»(l, ⟦b, h⟭))",
						By(
							real_topology.ClosedIntervalIsInterval.At(l, l),
							real_topology.ClosedOpenIntervalIsInterval.At(b, h),
							At(boxConnected, a.TermAs[Set[Real]]("⟦l, l⟧"), a.TermAs[Set[Real]]("⟦b, h⟭"))),
					)
					rightLowerConnected := a.Have(
						"The right side below h is path connected",
						"path_connected_in(euclidean_topology(2), «verticalLine»(r, ⟦b, h⟭))",
						By(
							real_topology.ClosedIntervalIsInterval.At(r, r),
							real_topology.ClosedOpenIntervalIsInterval.At(b, h),
							At(boxConnected, a.TermAs[Set[Real]]("⟦r, r⟧"), a.TermAs[Set[Real]]("⟦b, h⟭"))),
					)
					leftUpperConnected := a.Have(
						"The left side above h is path connected",
						"path_connected_in(euclidean_topology(2), «verticalLine»(l, ⟬h, t⟧))",
						By(
							real_topology.ClosedIntervalIsInterval.At(l, l),
							real_topology.OpenClosedIntervalIsInterval.At(h, t),
							At(boxConnected, a.TermAs[Set[Real]]("⟦l, l⟧"), a.TermAs[Set[Real]]("⟬h, t⟧"))),
					)
					rightUpperConnected := a.Have(
						"The right side above h is path connected",
						"path_connected_in(euclidean_topology(2), «verticalLine»(r, ⟬h, t⟧))",
						By(
							real_topology.ClosedIntervalIsInterval.At(r, r),
							real_topology.OpenClosedIntervalIsInterval.At(h, t),
							At(boxConnected, a.TermAs[Set[Real]]("⟦r, r⟧"), a.TermAs[Set[Real]]("⟬h, t⟧"))),
					)
					bottomConnected := a.Have(
						"The bottom edge is path connected",
						"path_connected_in(euclidean_topology(2), «bottomEdge»)",
						By(
							real_topology.ClosedIntervalIsInterval.At(l, r),
							real_topology.ClosedIntervalIsInterval.At(b, b),
							At(boxConnected, a.TermAs[Set[Real]]("⟦l, r⟧"), a.TermAs[Set[Real]]("⟦b, b⟧"))),
					)
					topConnected := a.Have(
						"The top edge is path connected",
						"path_connected_in(euclidean_topology(2), «topEdge»)",
						By(
							real_topology.ClosedIntervalIsInterval.At(l, r),
							real_topology.ClosedIntervalIsInterval.At(t, t),
							At(boxConnected, a.TermAs[Set[Real]]("⟦l, r⟧"), a.TermAs[Set[Real]]("⟦t, t⟧"))),
					)
					bottomMeetsLeft := a.Have(
						"The bottom edge meets the left side at the corner (l, b)",
						"«bottomEdge» ∩ «verticalLine»(l, ⟦b, h⟭) ≠ ∅",
						Derive(func(f *Argument) {
							_, pDef := f.LetAs[Fun[Nat, Real]]("p", "λi:num. «xy»(l, b, i)")
							corner := f.Have(
								"The corner (l, b) is a plane point",
								"vec⟨2⟩(p) ∧ p(0) = l ∧ p(1) = b",
								By(pDef, At(planeCoordinates, l, b)),
							)
							cornerOnBottom := f.Have(
								"It lies on the bottom edge",
								"p ∈ «bottomEdge»",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							cornerOnLeft := f.Have(
								"It lies on the left side",
								"p ∈ «verticalLine»(l, ⟦b, h⟭)",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							f.Show(
								"So the two meet",
								BySets(cornerOnBottom, cornerOnLeft),
							)
						}),
					)
					bottomMeetsRight := a.Have(
						"The bottom edge meets the right side at the corner (r, b)",
						"(«bottomEdge» ∪ «verticalLine»(l, ⟦b, h⟭)) ∩ «verticalLine»(r, ⟦b, h⟭) ≠ ∅",
						Derive(func(f *Argument) {
							_, pDef := f.LetAs[Fun[Nat, Real]]("p", "λi:num. «xy»(r, b, i)")
							corner := f.Have(
								"The corner (r, b) is a plane point",
								"vec⟨2⟩(p) ∧ p(0) = r ∧ p(1) = b",
								By(pDef, At(planeCoordinates, r, b)),
							)
							cornerOnBottom := f.Have(
								"It lies on the bottom edge",
								"p ∈ «bottomEdge»",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							cornerOnRight := f.Have(
								"It lies on the right side",
								"p ∈ «verticalLine»(r, ⟦b, h⟭)",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							f.Show(
								"So the two meet",
								BySets(cornerOnBottom, cornerOnRight),
							)
						}),
					)
					bottomLeftConnected := a.Have(
						"The bottom edge with the left side is path connected",
						"path_connected_in(euclidean_topology(2), «bottomEdge» ∪ «verticalLine»(l, ⟦b, h⟭))",
						By(bottomConnected, leftLowerConnected, bottomMeetsLeft, path_connected.PathConnectedUnion),
					)
					lowerConnected := a.Have(
						"The lower boundary is path connected",
						"path_connected_in(euclidean_topology(2), «lowerBoundary»)",
						By(bottomLeftConnected, rightLowerConnected, bottomMeetsRight, path_connected.PathConnectedUnion),
					)
					topMeetsLeft := a.Have(
						"The top edge meets the left side at the corner (l, t)",
						"«topEdge» ∩ «verticalLine»(l, ⟬h, t⟧) ≠ ∅",
						Derive(func(f *Argument) {
							_, pDef := f.LetAs[Fun[Nat, Real]]("p", "λi:num. «xy»(l, t, i)")
							corner := f.Have(
								"The corner (l, t) is a plane point",
								"vec⟨2⟩(p) ∧ p(0) = l ∧ p(1) = t",
								By(pDef, At(planeCoordinates, l, t)),
							)
							cornerOnTop := f.Have(
								"It lies on the top edge",
								"p ∈ «topEdge»",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							cornerOnLeft := f.Have(
								"It lies on the left side",
								"p ∈ «verticalLine»(l, ⟬h, t⟧)",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							f.Show(
								"So the two meet",
								BySets(cornerOnTop, cornerOnLeft),
							)
						}),
					)
					topMeetsRight := a.Have(
						"The top edge meets the right side at the corner (r, t)",
						"(«topEdge» ∪ «verticalLine»(l, ⟬h, t⟧)) ∩ «verticalLine»(r, ⟬h, t⟧) ≠ ∅",
						Derive(func(f *Argument) {
							_, pDef := f.LetAs[Fun[Nat, Real]]("p", "λi:num. «xy»(r, t, i)")
							corner := f.Have(
								"The corner (r, t) is a plane point",
								"vec⟨2⟩(p) ∧ p(0) = r ∧ p(1) = t",
								By(pDef, At(planeCoordinates, r, t)),
							)
							cornerOnTop := f.Have(
								"It lies on the top edge",
								"p ∈ «topEdge»",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							cornerOnRight := f.Have(
								"It lies on the right side",
								"p ∈ «verticalLine»(r, ⟬h, t⟧)",
								ByArith(lBelowR, bBelowH, hBelowT, corner),
							)
							f.Show(
								"So the two meet",
								BySets(cornerOnTop, cornerOnRight),
							)
						}),
					)
					topLeftConnected := a.Have(
						"The top edge with the left side is path connected",
						"path_connected_in(euclidean_topology(2), «topEdge» ∪ «verticalLine»(l, ⟬h, t⟧))",
						By(topConnected, leftUpperConnected, topMeetsLeft, path_connected.PathConnectedUnion),
					)
					upperConnected := a.Have(
						"The upper boundary is path connected",
						"path_connected_in(euclidean_topology(2), «upperBoundary»)",
						By(topLeftConnected, rightUpperConnected, topMeetsRight, path_connected.PathConnectedUnion),
					)
					lInSpan := a.Have(
						"l lies in ⟦l, r⟧",
						"⟦l, l⟧ ⊆ ⟦l, r⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					lowerHeights := a.Have(
						"The heights below h lie in ⟦b, t⟧",
						"⟦b, h⟭ ⊆ ⟦b, t⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					leftLowerInRect := a.Have(
						"The left side below h lies in the rectangle",
						"«verticalLine»(l, ⟦b, h⟭) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							lInSpan,
							lowerHeights,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦l, l⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦b, h⟭"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					rInSpan := a.Have(
						"r lies in ⟦l, r⟧",
						"⟦r, r⟧ ⊆ ⟦l, r⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					rightLowerInRect := a.Have(
						"The right side below h lies in the rectangle",
						"«verticalLine»(r, ⟦b, h⟭) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							rInSpan,
							lowerHeights,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦r, r⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦b, h⟭"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					upperHeights := a.Have(
						"The heights above h lie in ⟦b, t⟧",
						"⟬h, t⟧ ⊆ ⟦b, t⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					leftUpperInRect := a.Have(
						"The left side above h lies in the rectangle",
						"«verticalLine»(l, ⟬h, t⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							lInSpan,
							upperHeights,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦l, l⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟬h, t⟧"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					rightUpperInRect := a.Have(
						"The right side above h lies in the rectangle",
						"«verticalLine»(r, ⟬h, t⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							rInSpan,
							upperHeights,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦r, r⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟬h, t⟧"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					spanRefl := a.Have(
						"⟦l, r⟧ lies in itself",
						"⟦l, r⟧ ⊆ ⟦l, r⟧",
						BySets(),
					)
					bInSpan := a.Have(
						"b lies in ⟦b, t⟧",
						"⟦b, b⟧ ⊆ ⟦b, t⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					bottomInRect := a.Have(
						"The bottom edge lies in the rectangle",
						"«bottomEdge» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							spanRefl,
							bInSpan,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦b, b⟧"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					tInSpan := a.Have(
						"t lies in ⟦b, t⟧",
						"⟦t, t⟧ ⊆ ⟦b, t⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowR, bBelowH, hBelowT),
					)
					topInRect := a.Have(
						"The top edge lies in the rectangle",
						"«topEdge» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						By(
							spanRefl,
							tInSpan,
							At(
								boxMonotone,
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦l, r⟧"),
								a.TermAs[Set[Real]]("⟦t, t⟧"),
								a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					boundariesInRect := a.Have(
						"Both boundaries lie in the rectangle",
						"«lowerBoundary» ∪ «upperBoundary» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(
							leftLowerInRect,
							leftUpperInRect,
							bottomInRect,
							topInRect,
							rightLowerInRect,
							rightUpperInRect),
					)
					a.Show(
						"The two boundaries and their place in the rectangle",
						By(lowerConnected, upperConnected, boundariesInRect),
					)
				})
			// A boundary point of the rectangle lies on its lower or its upper boundary, or is a
			// point of a vertical side at height h: compare its height with h.
			boundaryPoint := ctx.Lemma(Statement{
				Binders: "∀l r b t h:real. ∀w:(num → real).",
				Hypotheses: []string{
					"w ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ «openRect»",
				},
				Conclusion: "w ∈ «lowerBoundary» ∨ w ∈ «upperBoundary» ∨ ((w(0) = l ∨ w(0) = r) ∧ w(1) = h)",
			},
				func(a *Argument, l, r, b, t, h *Expr[Real], w *Arrow[Nat, Real], onBoundary Fact) {
					coordinates := a.Have(
						"w is a plane point of the rectangle, not strictly inside it",
						"vec⟨2⟩(w) ∧ "+
							"l ≤ w(0) ∧ "+
							"w(0) ≤ r ∧ "+
							"b ≤ w(1) ∧ "+
							"w(1) ≤ t ∧ "+
							"¬(l < w(0) ∧ w(0) < r ∧ b < w(1) ∧ w(1) < t)",
						BySets(onBoundary),
					)
					a.Do(Simp(Fwd(set_basic.InUnion)))
					a.Cases(a.Term("w(1) < h"))
					a.When(
						"Below height h, w lies on the bottom edge or on a side below h",
						func(c *Argument, below Fact) {
							c.Show(
								"so on the lower boundary",
								ByArith(coordinates, below),
							)
						})
					a.Otherwise(
						"At or above height h",
						func(c *Argument, notBelow Fact) {
							c.Cases(c.Term("w(1) = h"))
							c.When(
								"At height h, w is a side point at height h unless it lies on the bottom or the top edge",
								func(o *Argument, atH Fact) {
									o.Show(
										"a side point at height h, or a point of an edge",
										ByArith(coordinates, notBelow, atH),
									)
								})
							c.Otherwise(
								"Above height h, w lies on the top edge or on a side above h",
								func(o *Argument, notAtH Fact) {
									o.Show(
										"so on the upper boundary",
										ByArith(coordinates, notBelow, notAtH),
									)
								})
						})
				})
			// A plane point lies in a box when its coordinates lie in the sides.
			pointInBox := ctx.Lemma("∀s t:set(real). ∀x y:real. "+
				"    (λi:num. «xy»(x, y, i)) ∈ «coordBox»(s, t) ⇔ x ∈ s ∧ y ∈ t",
				func(a *Argument, s, t *Expr[Set[Real]], x, y *Expr[Real]) {
					a.Show(
						"The point is a plane vector with coordinates x and y",
						By(At(planeCoordinates, x, y)),
					)
				})
			// A vertical segment is closed and path connected.
			verticalSegment := ctx.Lemma("∀d a b:real. "+
				"    closed_in(euclidean_topology(2), «verticalLine»(d, ⟦a, b⟧)) ∧ "+
				"    path_connected_in(euclidean_topology(2), «verticalLine»(d, ⟦a, b⟧))",
				func(arg *Argument, d, a, b *Expr[Real]) {
					pointClosed := arg.Have(
						"The single height d is a closed set of the line",
						"closed_in(real_topology, ⟦d, d⟧)",
						By(real_topology.ClosedIntervalClosed),
					)
					heightsClosed := arg.Have(
						"The heights ⟦a, b⟧ form a closed set of the line",
						"closed_in(real_topology, ⟦a, b⟧)",
						By(real_topology.ClosedIntervalClosed),
					)
					segmentClosed := arg.Have(
						"The vertical segment is closed",
						"closed_in(euclidean_topology(2), «verticalLine»(d, ⟦a, b⟧))",
						BySets(
							pointClosed,
							heightsClosed,
							CoordBoxOpenClosed.At(arg.TermAs[Set[Real]]("⟦d, d⟧"), arg.TermAs[Set[Real]]("⟦a, b⟧"))),
					)
					arg.Show(
						"The vertical segment is closed and, a box of two intervals, path connected",
						By(
							segmentClosed,
							real_topology.ClosedIntervalIsInterval.At(d, d),
							real_topology.ClosedIntervalIsInterval.At(a, b),
							At(boxConnected, arg.TermAs[Set[Real]]("⟦d, d⟧"), arg.TermAs[Set[Real]]("⟦a, b⟧"))),
					)
				})
			// A compact set C containing a path-connected A that joins the sides of the rectangle
			// has a highest point M on the midline.
			highestPoint := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀C A:set(num → real). ∀a e:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"b < t",
					"compact_in(euclidean_topology(2), C)",
					"A ⊆ C",
					"A ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"path_connected_in(euclidean_topology(2), A)",
					"a ∈ A",
					"e ∈ A",
					"a(0) = l",
					"e(0) = r",
				},
				Conclusion: "∃M:(num → real). " +
					"    M ∈ C ∩ «lowerSlice»(t) ∧ (∀z:(num → real). z ∈ C ∩ «lowerSlice»(t) ⇒ z(1) ≤ M(1))",
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					C, A *Expr[Set[Fun[Nat, Real]]],
					a, e *Arrow[Nat, Real],
					lBelowD, dBelowR, bBelowT, cCompact, aInC, aInRect, aConnected, aEnd, eEnd, aLeft, eRight Fact,
				) {
					slice := arg.Conjuncts(
						At(verticalSegment, d, b, t),
						"the midline slice is closed",
						"the midline slice is path connected")
					horizontal := arg.Have(
						"A lies in the horizontal strip",
						"A ⊆ {z:num → real | b ≤ z(1) ∧ z(1) ≤ t}",
						BySets(aInRect),
					)
					vertical := arg.Have(
						"The midline slice lies in the vertical strip",
						"«lowerSlice»(t) ⊆ {z:num → real | l ≤ z(0) ∧ z(0) ≤ r}",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowD, dBelowR),
					)
					_, nDef := arg.LetAs[Fun[Nat, Real]]("n", "«northPoint»")
					nTop := arg.Have(
						"The top point n of the slice is a plane point at height t",
						"vec⟨2⟩(n) ∧ n(0) = d ∧ n(1) = t",
						By(nDef, At(planeCoordinates, d, t)),
					)
					nOnSlice := arg.Have(
						"n lies on the slice",
						"n ∈ «lowerSlice»(t)",
						ByArith(nTop, bBelowT),
					)
					_, sDef := arg.LetAs[Fun[Nat, Real]]("s", "«southPoint»")
					sBottom := arg.Have(
						"The bottom point s of the slice is a plane point at height b",
						"vec⟨2⟩(s) ∧ s(0) = d ∧ s(1) = b",
						By(sDef, At(planeCoordinates, d, b)),
					)
					sOnSlice := arg.Have(
						"s lies on the slice",
						"s ∈ «lowerSlice»(t)",
						ByArith(sBottom, bBelowT),
					)
					aCrossesSlice := arg.Have(
						"A joins the left side to the right one, so it "+
							"crosses the slice, which joins the top to the bottom",
						"A ∩ «lowerSlice»(t) ≠ ∅",
						By(
							horizontal,
							vertical,
							aConnected,
							slice[1],
							aEnd,
							eEnd,
							sOnSlice,
							nOnSlice,
							aLeft,
							eRight,
							sBottom,
							nTop,
							PathConnectedRectangleCrossing.At(
								l,
								r,
								b,
								t,
								A,
								arg.TermAs[Set[Fun[Nat, Real]]]("«lowerSlice»(t)"),
								a,
								e,
								arg.TermAs[Fun[Nat, Real]]("s"),
								arg.TermAs[Fun[Nat, Real]]("n"))),
					)
					cMeetsSlice := arg.Have(
						"Hence C meets the slice",
						"C ∩ «lowerSlice»(t) ≠ ∅",
						BySets(aCrossesSlice, aInC),
					)
					cSliceCompact := arg.Have(
						"C on the slice is compact",
						"compact_in(euclidean_topology(2), C ∩ «lowerSlice»(t))",
						By(cCompact, slice[0], compact.CompactInterClosed),
					)
					_, M, cSliceExtremes := arg.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
						"C on the slice has a lowest point m and a highest point M",
						"∃m M:(num → real). "+
							"    m ∈ C ∩ «lowerSlice»(t) ∧ "+
							"    M ∈ C ∩ «lowerSlice»(t) ∧ "+
							"    (∀x:(num → real). x ∈ C ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1) ∧ x(1) ≤ M(1))",
						By(
							cSliceCompact,
							cMeetsSlice,
							euclidean_topology.CompactCoordinateExtremes.At(
								arg.TermAs[Nat]("2"),
								arg.TermAs[Nat]("1"),
								arg.TermAs[Set[Fun[Nat, Real]]]("C ∩ «lowerSlice»(t)"))),
					)
					extremes := arg.Conjuncts(
						cSliceExtremes,
						"m is a lowest point",
						"M is a highest point",
						"every point lies between them")
					arg.Show(
						"Take the highest point M",
						Witness(M),
						By(extremes[1], extremes[2]),
					)
				})
			// A point lies on a vertical line when it is a plane point with that first coordinate
			// and a height in the given set.
			onVerticalLine := ctx.Lemma("∀d:real. ∀S:set(real). ∀x:(num → real). "+
				"    x ∈ «verticalLine»(d, S) ⇔ vec⟨2⟩(x) ∧ x(0) = d ∧ x(1) ∈ S",
				func(a *Argument, d *Expr[Real], S *Expr[Set[Real]], x *Arrow[Nat, Real]) {
					pinned := a.Have(
						"A first coordinate between d and d is d",
						"d ≤ x(0) ∧ x(0) ≤ d ⇔ x(0) = d",
						ByArith(),
					)
					a.Show(
						"so x lies on the line exactly when it is a plane point at d with a height in S",
						By(pinned),
					)
				})
			// Two points of one vertical line at the same height are equal.
			sameHeight := ctx.Lemma(Statement{
				Binders: "∀d:real. ∀S T:set(real). ∀x y:(num → real).",
				Hypotheses: []string{
					"x ∈ «verticalLine»(d, S)",
					"y ∈ «verticalLine»(d, T)",
					"x(1) = y(1)",
				},
				Conclusion: "x = y",
			},
				func(a *Argument, d *Expr[Real], S, T *Expr[Set[Real]], x, y *Arrow[Nat, Real], h2 Fact) {
					xOnLine := a.Have(
						"x is a plane point on the line",
						"vec⟨2⟩(x) ∧ x(0) = d ∧ x(1) ∈ S",
						By(h2, At(onVerticalLine, d, S, x)),
					)
					yOnLine := a.Have(
						"y is a plane point on the line",
						"vec⟨2⟩(y) ∧ y(0) = d ∧ y(1) ∈ T",
						By(h2, At(onVerticalLine, d, T, y)),
					)
					a.Show(
						"Same first and second coordinates: the same point",
						By(Normalized, h2, xOnLine, yOnLine, At(planeExtensionality, x, y)),
					)
				})
			// A vertical segment lies in a longer one on the same line.
			segmentInSegment := ctx.Lemma(Statement{
				Binders: "∀d a b c e:real.",
				Hypotheses: []string{
					"c ≤ a",
					"b ≤ e",
				},
				Conclusion: "«verticalLine»(d, ⟦a, b⟧) ⊆ «verticalLine»(d, ⟦c, e⟧)",
			},
				func(arg *Argument, d, a, b, c, e *Expr[Real], ends Fact) {
					arg.Show(
						"A height in ⟦a, b⟧ lies in ⟦c, e⟧",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(ends),
					)
				})
			// A point of C on the midline slice is neither arc end, these lying on the sides.
			midlineInside := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀C:set(num → real). ∀a e x:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"a(0) = l",
					"e(0) = r",
					"x ∈ C ∩ «lowerSlice»(t)",
				},
				Conclusion: "x ∈ (C ∖ «arcEnds») ∩ «lowerSlice»(t)",
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					C *Expr[Set[Fun[Nat, Real]]],
					a, e, x *Arrow[Nat, Real],
					lBelowD, dBelowR, aLeft, eRight, xOnSlice Fact,
				) {
					onSlice := arg.Have(
						"x lies on the slice",
						"x ∈ «lowerSlice»(t)",
						BySets(xOnSlice),
					)
					onLine := arg.Have(
						"so on the midline",
						"x(0) = d",
						By(onSlice, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), x)),
					)
					offSides := arg.Have(
						"off the sides, where a and e are",
						"x(0) ≠ a(0) ∧ x(0) ≠ e(0)",
						ByArith(onLine, aLeft, eRight, lBelowD, dBelowR),
					)
					notEnds := arg.Have(
						"so x is neither a nor e",
						"x ≠ a ∧ x ≠ e",
						By(Normalized, offSides),
					)
					arg.Show(
						"x is an inner point of C on the slice",
						BySets(xOnSlice, notEnds),
					)
				})
			// A set in the rectangle misses the midline at the heights that none of its points on
			// the midline takes.
			missesSegment := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀S:set(real). ∀C:set(num → real).",
				Hypotheses: []string{
					"C ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"∀x:(num → real). x ∈ C ∩ «lowerSlice»(t) ⇒ x(1) ∉ S",
				},
				Conclusion: "C ∩ «verticalLine»(d, S) = ∅",
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					S *Expr[Set[Real]],
					C *Expr[Set[Fun[Nat, Real]]],
					cInRect, heights Fact,
				) {
					arg.Show(
						"A point of C on the midline at a height in S would lie on the slice",
						BySets(cInRect, heights),
					)
				})
			// With M the highest curve point on the midline, in A: m is the lowest point of A on
			// the midline, and p and q are the highest and the lowest points of B below m.
			midlinePoints := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀A B:set(num → real). ∀a e M:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"«curveArcs» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"compact_in(euclidean_topology(2), A)",
					"compact_in(euclidean_topology(2), B)",
					"path_connected_in(euclidean_topology(2), B)",
					"path_connected_in(euclidean_topology(2), «insideA»)",
					"A ∩ B = «arcEnds»",
					"a(0) = l",
					"e(0) = r",
					"M ∈ A ∩ «lowerSlice»(t)",
					"∀x:(num → real). x ∈ «curveArcs» ∩ «lowerSlice»(t) ⇒ x(1) ≤ M(1)",
				},
				Conclusion: "∃m p q:(num → real). " +
					"    m ∈ A ∩ «lowerSlice»(t) ∧ " +
					"    p ∈ B ∩ «lowerSlice»(t) ∧ " +
					"    q ∈ B ∩ «lowerSlice»(t) ∧ " +
					"    p(1) < m(1) ∧ " +
					"    q(1) ≤ p(1) ∧ " +
					"    (∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1)) ∧ " +
					"    (∀x:(num → real). " +
					"        x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) < M(1) ∧ (x(1) ≤ m(1) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1)))",
				Abbrev: Abbrev{
					{Name: "abovePeak", Text: "«verticalLine»(d, ⟦M(1), t⟧)"},
				},
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					A, B *Expr[Set[Fun[Nat, Real]]],
					a, e, M *Arrow[Nat, Real],
					lBelowD, dBelowR, arcsInRect, aCompact, bCompact, bConnected, insideAConnected, arcsMeet, aLeft, eRight, peakOnA, peakHighest Fact,
				) {
					aInB := arg.Have(
						"a lies in B",
						"a ∈ B",
						BySets(arcsMeet),
					)
					eInB := arg.Have(
						"e lies in B",
						"e ∈ B",
						BySets(arcsMeet),
					)
					slice := arg.Conjuncts(
						At(verticalSegment, d, b, t),
						"the midline slice is closed",
						"the midline slice is path connected")
					aSliceCompact := arg.Have(
						"A on the slice is compact",
						"compact_in(euclidean_topology(2), A ∩ «lowerSlice»(t))",
						By(aCompact, slice[0], compact.CompactInterClosed),
					)
					aMeetsSlice := arg.Have(
						"A meets the slice at M",
						"A ∩ «lowerSlice»(t) ≠ ∅",
						BySets(peakOnA),
					)
					m, _, aSliceExtremes := arg.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
						"A on the slice has a lowest point m and a highest point",
						"∃m u:(num → real). "+
							"    m ∈ A ∩ «lowerSlice»(t) ∧ "+
							"    u ∈ A ∩ «lowerSlice»(t) ∧ "+
							"    (∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1) ∧ x(1) ≤ u(1))",
						By(
							aSliceCompact,
							aMeetsSlice,
							euclidean_topology.CompactCoordinateExtremes.At(
								arg.TermAs[Nat]("2"),
								arg.TermAs[Nat]("1"),
								arg.TermAs[Set[Fun[Nat, Real]]]("A ∩ «lowerSlice»(t)"))),
					)
					aExtremes := arg.Conjuncts(
						aSliceExtremes,
						"m is a lowest point of A on the slice",
						"u is a highest one",
						"every point of A on the slice lies between them")
					peakOnSlice := arg.Have(
						"M lies on the slice",
						"M ∈ «lowerSlice»(t)",
						BySets(peakOnA),
					)
					peakOnLine := arg.Have(
						"M is a plane point on the midline",
						"vec⟨2⟩(M) ∧ M(0) = d ∧ M(1) ∈ ⟦b, t⟧",
						By(peakOnSlice, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), M)),
					)
					peakInside := arg.Have(
						"M is an inner point of A on the slice",
						"M ∈ «insideA» ∩ «lowerSlice»(t)",
						By(lBelowD, dBelowR, aLeft, eRight, peakOnA, At(midlineInside, l, r, b, t, d, A, a, e, M)),
					)
					peakNotInB := arg.Have(
						"so M is not in B",
						"M ∉ B",
						BySets(peakInside, arcsMeet),
					)
					lowOnSlice := arg.Have(
						"m lies on the slice",
						"m ∈ «lowerSlice»(t)",
						BySets(aExtremes[0]),
					)
					lowOnLine := arg.Have(
						"m is a plane point on the midline",
						"vec⟨2⟩(m) ∧ m(0) = d ∧ m(1) ∈ ⟦b, t⟧",
						By(lowOnSlice, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), m)),
					)
					lowInside := arg.Have(
						"m is an inner point of A on the slice",
						"m ∈ «insideA» ∩ «lowerSlice»(t)",
						By(lBelowD, dBelowR, aLeft, eRight, aExtremes[0], At(midlineInside, l, r, b, t, d, A, a, e, m)),
					)
					lowNotInB := arg.Have(
						"so m is not in B",
						"m ∉ B",
						BySets(lowInside, arcsMeet),
					)
					bBelowPeak := arg.Have(
						"Every point of B on the slice lies strictly below M",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) < M(1)",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onB := f.Assume()
							xOnSlice := f.Have(
								"x lies on the slice",
								"x ∈ «lowerSlice»(t)",
								BySets(onB),
							)
							onCurve := f.Have(
								"x is a curve point on the slice",
								"x ∈ «curveArcs» ∩ «lowerSlice»(t)",
								BySets(onB),
							)
							belowPeak := f.Have(
								"so it is no higher than M",
								"x(1) ≤ M(1)",
								By(onCurve, peakHighest.At(x)),
							)
							notPeak := f.Have(
								"x is not M, which is not in B",
								"x ≠ M",
								BySets(onB, peakNotInB),
							)
							otherHeight := f.Have(
								"two midline points at one height coincide, so x is not at the height of M",
								"x(1) ≠ M(1)",
								By(
									Normalized,
									notPeak,
									xOnSlice,
									peakOnSlice,
									At(sameHeight, d, f.TermAs[Set[Real]]("⟦b, t⟧"), f.TermAs[Set[Real]]("⟦b, t⟧"), x, M)),
							)
							f.Show(
								"So x lies strictly below M",
								ByArith(belowPeak, otherHeight),
							)
						}),
					)
					abovePeak := arg.Conjuncts(
						At(verticalSegment, d, arg.TermAs[Real]("M(1)"), t),
						"the segment above M is closed",
						"the segment above M is path connected")
					abovePeakOnSlice := arg.Have(
						"The segment above M lies on the slice",
						"«abovePeak» ⊆ «lowerSlice»(t)",
						ByArith(peakOnLine, At(segmentInSegment, d, arg.TermAs[Real]("M(1)"), t, b, t)),
					)
					peakOnAbovePeak := arg.Have(
						"M lies on it",
						"M ∈ «abovePeak»",
						ByArith(peakOnLine),
					)
					belowLow := arg.Conjuncts(
						At(verticalSegment, d, b, arg.TermAs[Real]("m(1)")),
						"the slice below m is closed",
						"the slice below m is path connected")
					belowLowOnSlice := arg.Have(
						"The slice below m lies on the slice",
						"«lowerSlice»(m(1)) ⊆ «lowerSlice»(t)",
						ByArith(lowOnLine, At(segmentInSegment, d, b, arg.TermAs[Real]("m(1)"), b, t)),
					)
					lowOnBelowLow := arg.Have(
						"m lies on it",
						"m ∈ «lowerSlice»(m(1))",
						ByArith(lowOnLine),
					)
					sliceInRect := arg.Have(
						"The midline slice lies in the rectangle",
						"«lowerSlice»(t) ⊆ «rect»",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowD, dBelowR),
					)
					bInRect := arg.Have(
						"B lies in the rectangle",
						"B ⊆ «rect»",
						BySets(arcsInRect),
					)
					bInClosedRect := arg.Have(
						"B lies in the closed rectangle",
						"B ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(arcsInRect),
					)
					passageInRect := arg.Have(
						"The passage above M, through A, and below m lies in the rectangle",
						"«abovePeak» ∪ «insideA» ∪ «lowerSlice»(m(1)) ⊆ «rect»",
						BySets(arcsInRect, abovePeakOnSlice, belowLowOnSlice, sliceInRect),
					)
					_, nDef := arg.LetAs[Fun[Nat, Real]]("n", "«northPoint»")
					nTop := arg.Have(
						"The top point n of the slice is a plane point at height t",
						"vec⟨2⟩(n) ∧ n(0) = d ∧ n(1) = t",
						By(nDef, At(planeCoordinates, d, t)),
					)
					nOnAbovePeak := arg.Have(
						"n lies on the segment above M",
						"n ∈ «abovePeak»",
						ByArith(nTop, peakOnLine),
					)
					_, sDef := arg.LetAs[Fun[Nat, Real]]("s", "«southPoint»")
					sBottom := arg.Have(
						"The bottom point s of the slice is a plane point at height b",
						"vec⟨2⟩(s) ∧ s(0) = d ∧ s(1) = b",
						By(sDef, At(planeCoordinates, d, b)),
					)
					sOnBelowLow := arg.Have(
						"s lies on the slice below m",
						"s ∈ «lowerSlice»(m(1))",
						ByArith(sBottom, lowOnLine),
					)
					bMissesInsideA := arg.Have(
						"B misses the inner points of A",
						"B ∩ «insideA» = ∅",
						BySets(arcsMeet),
					)
					bUnderAbovePeak := arg.Have(
						"B on the slice lies below M, under the segment above M",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟦M(1), t⟧",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies below M",
								ByArith(onSlice, bBelowPeak.At(x)),
							)
						}),
					)
					bMissesAbovePeak := arg.Have(
						"B misses the segment above M",
						"B ∩ «abovePeak» = ∅",
						By(
							bInClosedRect,
							bUnderAbovePeak,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟦M(1), t⟧"), B)),
					)
					peakLinks := arg.Have(
						"The segment above M meets A at M",
						"«abovePeak» ∩ «insideA» ≠ ∅",
						BySets(peakOnAbovePeak, peakInside),
					)
					lowLinks := arg.Have(
						"A meets the slice below m at m",
						"«insideA» ∩ «lowerSlice»(m(1)) ≠ ∅",
						BySets(lowInside, lowOnBelowLow),
					)
					bCrossesPassage := arg.Have(
						"B joins the sides, so it crosses the passage, which joins the top to the bottom",
						"B ∩ («abovePeak» ∪ «insideA» ∪ «lowerSlice»(m(1))) ≠ ∅",
						By(
							bInRect,
							passageInRect,
							bConnected,
							abovePeak[1],
							insideAConnected,
							belowLow[1],
							aInB,
							eInB,
							nOnAbovePeak,
							sOnBelowLow,
							peakLinks,
							lowLinks,
							aLeft,
							eRight,
							nTop,
							sBottom,
							At(
								crossesChain,
								l,
								r,
								b,
								t,
								B,
								arg.TermAs[Set[Fun[Nat, Real]]]("«abovePeak»"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«insideA»"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«lowerSlice»(m(1))"),
								a,
								e,
								arg.TermAs[Fun[Nat, Real]]("n"),
								arg.TermAs[Fun[Nat, Real]]("s"))),
					)
					bMeetsBelowLow := arg.Have(
						"so B meets the slice below m",
						"B ∩ «lowerSlice»(m(1)) ≠ ∅",
						BySets(bCrossesPassage, bMissesAbovePeak, bMissesInsideA),
					)
					bBelowLowCompact := arg.Have(
						"B on that slice is compact",
						"compact_in(euclidean_topology(2), B ∩ «lowerSlice»(m(1)))",
						By(bCompact, belowLow[0], compact.CompactInterClosed),
					)
					q, p, bExtremesBelowLow := arg.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
						"B on the slice below m has a lowest point q and a highest point p",
						"∃q p:(num → real). "+
							"    q ∈ B ∩ «lowerSlice»(m(1)) ∧ "+
							"    p ∈ B ∩ «lowerSlice»(m(1)) ∧ "+
							"    (∀x:(num → real). x ∈ B ∩ «lowerSlice»(m(1)) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1))",
						By(
							bBelowLowCompact,
							bMeetsBelowLow,
							euclidean_topology.CompactCoordinateExtremes.At(
								arg.TermAs[Nat]("2"),
								arg.TermAs[Nat]("1"),
								arg.TermAs[Set[Fun[Nat, Real]]]("B ∩ «lowerSlice»(m(1))"))),
					)
					bExtremes := arg.Conjuncts(
						bExtremesBelowLow,
						"q is a lowest point of B there",
						"p is a highest one",
						"every point of B there lies between them")
					qOnSlice := arg.Have(
						"q is a point of B on the slice",
						"q ∈ B ∩ «lowerSlice»(t)",
						BySets(bExtremes[0], belowLowOnSlice),
					)
					pOnSliceB := arg.Have(
						"p is a point of B on the slice",
						"p ∈ B ∩ «lowerSlice»(t)",
						BySets(bExtremes[1], belowLowOnSlice),
					)
					pOnSlice := arg.Have(
						"p lies on the slice",
						"p ∈ «lowerSlice»(t)",
						BySets(pOnSliceB),
					)
					pBelowLowLine := arg.Have(
						"p lies on the slice below m",
						"p ∈ «lowerSlice»(m(1))",
						BySets(bExtremes[1]),
					)
					pHeight := arg.Have(
						"p is at a height in ⟦b, m(1)⟧",
						"p(1) ∈ ⟦b, m(1)⟧",
						By(pBelowLowLine, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, m(1)⟧"), p)),
					)
					pNotLow := arg.Have(
						"p is not m, which is not in B",
						"p ≠ m",
						BySets(bExtremes[1], lowNotInB),
					)
					pHeightNotLow := arg.Have(
						"so p is not at the height of m",
						"p(1) ≠ m(1)",
						By(
							Normalized,
							pNotLow,
							pOnSlice,
							lowOnSlice,
							At(sameHeight, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), arg.TermAs[Set[Real]]("⟦b, t⟧"), p, m)),
					)
					pBelowLowStrict := arg.Have(
						"p lies strictly below m",
						"p(1) < m(1)",
						ByArith(pHeightNotLow, pHeight),
					)
					qBelowP := arg.Have(
						"q lies at most as high as p",
						"q(1) ≤ p(1)",
						By(bExtremes[1], bExtremes[2].At(p)),
					)
					lowLowest := arg.Have(
						"m is the lowest point of A on the slice",
						"∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1)",
						By(aExtremes[2]),
					)
					bBetween := arg.Have(
						"Every point of B on the slice up to the height of m lies between q and p",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ∧ x(1) ≤ m(1) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1)",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							xFacts := f.Conjuncts(
								f.Assume(),
								"x is a point of B on the slice",
								"x lies at most as high as m")
							xOnSlice := f.Have(
								"x lies on the slice",
								"x ∈ «lowerSlice»(t)",
								BySets(xFacts[0]),
							)
							xOnLine := f.Have(
								"x is a plane point on the midline",
								"vec⟨2⟩(x) ∧ x(0) = d ∧ x(1) ∈ ⟦b, t⟧",
								By(xOnSlice, At(onVerticalLine, d, f.TermAs[Set[Real]]("⟦b, t⟧"), x)),
							)
							xBelowLow := f.Have(
								"so it lies on the slice below m",
								"x ∈ «lowerSlice»(m(1))",
								ByArith(xOnLine, xFacts[1]),
							)
							xInBBelowLow := f.Have(
								"a point of B there",
								"x ∈ B ∩ «lowerSlice»(m(1))",
								BySets(xFacts[0], xBelowLow),
							)
							f.Show(
								"so it lies between q and p",
								By(xInBBelowLow, bExtremes[2].At(x)),
							)
						}),
					)
					bOnSlice := arg.Have(
						"Every point of B on the slice lies below M, and between q and p up to the height of m",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ B ∩ «lowerSlice»(t)",
							},
							Conclusion: "x(1) < M(1) ∧ (x(1) ≤ m(1) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1))",
						},
						By(bBelowPeak, bBetween),
					)
					arg.Show(
						"Take m, p and q",
						Witness(m),
						Witness(p),
						Witness(q),
						By(aExtremes[0], pOnSliceB, qOnSlice, pBelowLowStrict, qBelowP, lowLowest, bOnSlice),
					)
				})
			// A path-connected set in an open set D meeting the path component of z lies in it.
			componentAbsorbs := ctx.Lemma(Statement{
				Binders: "∀D A:set(num → real). ∀z x:(num → real).",
				Hypotheses: []string{
					"A ⊆ D",
					"path_connected_in(euclidean_topology(2), A)",
					"x ∈ A",
					"x ∈ path_component(«openSubspace», z)",
				},
				Conclusion: "A ⊆ path_component(«openSubspace», z)",
				Abbrev: Abbrev{
					{Name: "openSubspace", Text: "subtopology(euclidean_topology(2), D)"},
					{Name: "subComponent", Text: "path_component(«openSubspace», x)"},
				},
			},
				func(
					a *Argument,
					D, A *Expr[Set[Fun[Nat, Real]]],
					z, x *Arrow[Nat, Real],
					aInD, aConnected, xInA, xInComponent Fact,
				) {
					aConnectedSub := a.Have(
						"A is path connected in the subspace D too",
						"path_connected_in(«openSubspace», A)",
						By(
							aInD,
							aConnected,
							path_connected.PathConnectedInSubtopology.At(
								a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"), D, A)),
					)
					aInXComponent := a.Have(
						"A lies in the component of x",
						"A ⊆ «subComponent»",
						By(aConnectedSub, xInA, path_connected.PathComponentMaximal),
					)
					sameComponent := a.Have(
						"which is the component of z",
						"«subComponent» = path_component(«openSubspace», z)",
						By(xInComponent, path_connected.PathComponentEq),
					)
					a.Show(
						"So A lies in the component of z",
						BySets(aInXComponent, sameComponent),
					)
				})
			// The north passage, from the top down the midline to M, through A, and down to the gap
			// height, misses B; the south gap, from the gap height to the bottom, misses A; and the
			// gap strictly between p and m misses the curve.
			northPassageSouthGap := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀A B:set(num → real). ∀a e M m p q:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"b < p(1)",
					"p(1) < m(1)",
					"m(1) < t",
					"«curveArcs» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"A ∩ B = «arcEnds»",
					"path_connected_in(euclidean_topology(2), «insideA»)",
					"M ∈ «insideA» ∩ «lowerSlice»(t)",
					"m ∈ «insideA» ∩ «lowerSlice»(t)",
					"∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1)",
					"∀x:(num → real). " +
						"    x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) < M(1) ∧ (x(1) ≤ m(1) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1))",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), «northPassage») ∧ " +
					"path_connected_in(euclidean_topology(2), «southGap») ∧ " +
					"«northPassage» ∪ «southGap» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
					"A ∩ «southGap» = ∅ ∧ " +
					"B ∩ «northPassage» = ∅ ∧ " +
					"«gapPoint» ∈ «northPassage» ∩ «southGap» ∧ " +
					"«northPoint» ∈ «northPassage» ∧ " +
					"«southPoint» ∈ «southGap» ∧ " +
					"path_connected_in(euclidean_topology(2), «gapInterior») ∧ " +
					"«gapPoint» ∈ «gapInterior» ∧ " +
					"«gapInterior» ⊆ «openRect» ∖ «curveArcs»",
				Abbrev: Abbrev{
					{Name: "abovePeak", Text: "«verticalLine»(d, ⟦M(1), t⟧)"},
					{Name: "gapHeight", Text: "(p(1) + m(1)) / &2"},
					{Name: "gapPoint", Text: "«xy»(d, «gapHeight»)"},
					{Name: "northGap", Text: "«verticalLine»(d, ⟦«gapHeight», m(1)⟧)"},
					{Name: "southGap", Text: "«verticalLine»(d, ⟦b, «gapHeight»⟧)"},
					{Name: "northPassage", Text: "«abovePeak» ∪ «insideA» ∪ «northGap»"},
					{Name: "gapInterior", Text: "«verticalLine»(d, ⟬p(1), m(1)⟭)"},
				},
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					A, B *Expr[Set[Fun[Nat, Real]]],
					a, e, M, m, p, q *Arrow[Nat, Real],
					lBelowD, dBelowR, bBelowP, pBelowM, mBelowT, arcsInRect, arcsMeet, insideAConnected, peakOnSlice, mOnSlice, mLowest, bOnSlice Fact,
				) {
					gapBetween := arg.Have(
						"The gap height lies strictly between p and m",
						"p(1) < «gapHeight» ∧ «gapHeight» < m(1)",
						ByArith(pBelowM),
					)
					peakInsideA := arg.Have(
						"M is an inner point of A",
						"M ∈ «insideA»",
						BySets(peakOnSlice),
					)
					peakOnSliceT := arg.Have(
						"M lies on the slice",
						"M ∈ «lowerSlice»(t)",
						BySets(peakOnSlice),
					)
					peakOnLine := arg.Have(
						"M is a plane point on the midline",
						"vec⟨2⟩(M) ∧ M(0) = d ∧ M(1) ∈ ⟦b, t⟧",
						By(peakOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), M)),
					)
					mInsideA := arg.Have(
						"m is an inner point of A",
						"m ∈ «insideA»",
						BySets(mOnSlice),
					)
					mOnSliceT := arg.Have(
						"m lies on the slice",
						"m ∈ «lowerSlice»(t)",
						BySets(mOnSlice),
					)
					mOnLine := arg.Have(
						"m is a plane point on the midline",
						"vec⟨2⟩(m) ∧ m(0) = d ∧ m(1) ∈ ⟦b, t⟧",
						By(mOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), m)),
					)
					abovePeakConnected := arg.Have(
						"The segment above M is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak»)",
						BySets(At(verticalSegment, d, arg.TermAs[Real]("M(1)"), t)),
					)
					northGapConnected := arg.Have(
						"The segment from the gap height up to m is path connected",
						"path_connected_in(euclidean_topology(2), «northGap»)",
						BySets(At(verticalSegment, d, arg.TermAs[Real]("«gapHeight»"), arg.TermAs[Real]("m(1)"))),
					)
					southGapConnected := arg.Have(
						"The segment from the bottom up to the gap height is path connected",
						"path_connected_in(euclidean_topology(2), «southGap»)",
						BySets(At(verticalSegment, d, b, arg.TermAs[Real]("«gapHeight»"))),
					)
					peakOnAbove := arg.Have(
						"M lies on the segment above it",
						"M ∈ «abovePeak»",
						ByArith(peakOnLine, gapBetween),
					)
					mOnNorthGap := arg.Have(
						"m lies on the segment below it",
						"m ∈ «northGap»",
						ByArith(mOnLine, gapBetween),
					)
					aboveMeetsA := arg.Have(
						"The segment above M meets A at M",
						"«abovePeak» ∩ «insideA» ≠ ∅",
						BySets(peakOnAbove, peakInsideA),
					)
					aboveAndAConnected := arg.Have(
						"with A it is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak» ∪ «insideA»)",
						By(abovePeakConnected, insideAConnected, aboveMeetsA, path_connected.PathConnectedUnion),
					)
					northGapMeets := arg.Have(
						"The segment below m meets them at m",
						"(«abovePeak» ∪ «insideA») ∩ «northGap» ≠ ∅",
						BySets(mOnNorthGap, mInsideA),
					)
					northPassageConnected := arg.Have(
						"so the north passage is path connected",
						"path_connected_in(euclidean_topology(2), «northPassage»)",
						By(aboveAndAConnected, northGapConnected, northGapMeets, path_connected.PathConnectedUnion),
					)
					northPoint := arg.Have(
						"The top point of the midline is a plane point",
						"vec⟨2⟩«northPoint» ∧ «northPoint»(0) = d ∧ «northPoint»(1) = t",
						By(At(planeCoordinates, d, t)),
					)
					northOnAbove := arg.Have(
						"It lies on the segment above M",
						"«northPoint» ∈ «abovePeak»",
						ByArith(northPoint, peakOnLine, gapBetween, bBelowP),
					)
					southPoint := arg.Have(
						"The bottom point of the midline is a plane point",
						"vec⟨2⟩«southPoint» ∧ «southPoint»(0) = d ∧ «southPoint»(1) = b",
						By(At(planeCoordinates, d, b)),
					)
					southOnGap := arg.Have(
						"It lies on the south gap",
						"«southPoint» ∈ «southGap»",
						ByArith(southPoint, peakOnLine, gapBetween, bBelowP),
					)
					gapPoint := arg.Have(
						"The gap point is a plane point",
						"vec⟨2⟩«gapPoint» ∧ «gapPoint»(0) = d ∧ «gapPoint»(1) = (p(1) + m(1)) / &2",
						By(At(planeCoordinates, d, arg.TermAs[Real]("«gapHeight»"))),
					)
					gapOnNorth := arg.Have(
						"It lies on the segment below m",
						"«gapPoint» ∈ «northGap»",
						ByArith(gapPoint, peakOnLine, gapBetween, bBelowP),
					)
					abovePeakBounds := arg.Have(
						"The segment above M has heights in ⟦b, t⟧",
						"b ≤ M(1) ∧ t ≤ t",
						ByArith(gapBetween, bBelowP, mBelowT, lBelowD, dBelowR, peakOnLine),
					)
					abovePeakOnSlice := arg.Have(
						"so it lies on the slice",
						"«abovePeak» ⊆ «lowerSlice»(t)",
						By(abovePeakBounds, At(segmentInSegment, d, arg.TermAs[Real]("M(1)"), t, b, t)),
					)
					northGapBounds := arg.Have(
						"The segment below m has heights in ⟦b, t⟧",
						"b ≤ «gapHeight» ∧ m(1) ≤ t",
						ByArith(gapBetween, bBelowP, mBelowT, lBelowD, dBelowR, peakOnLine),
					)
					northGapOnSlice := arg.Have(
						"so it lies on the slice",
						"«northGap» ⊆ «lowerSlice»(t)",
						By(
							northGapBounds,
							At(segmentInSegment, d, arg.TermAs[Real]("«gapHeight»"), arg.TermAs[Real]("m(1)"), b, t)),
					)
					southGapBounds := arg.Have(
						"The south gap has heights in ⟦b, t⟧",
						"b ≤ b ∧ «gapHeight» ≤ t",
						ByArith(gapBetween, bBelowP, mBelowT, lBelowD, dBelowR, peakOnLine),
					)
					southGapOnSlice := arg.Have(
						"so it lies on the slice",
						"«southGap» ⊆ «lowerSlice»(t)",
						By(southGapBounds, At(segmentInSegment, d, b, arg.TermAs[Real]("«gapHeight»"), b, t)),
					)
					sliceInRect := arg.Have(
						"The slice lies in the rectangle",
						"«lowerSlice»(t) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowD, dBelowR),
					)
					passagesInRect := arg.Have(
						"Both passages lie in the rectangle",
						"«northPassage» ∪ «southGap» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(sliceInRect, arcsInRect, northGapOnSlice, southGapOnSlice, abovePeakOnSlice),
					)
					gapOnSouth := arg.Have(
						"The gap point lies on the south gap",
						"«gapPoint» ∈ «southGap»",
						ByArith(gapPoint, gapBetween, bBelowP, mBelowT, lBelowD, dBelowR),
					)
					gapOnInterior := arg.Have(
						"and strictly between p and m",
						"«gapPoint» ∈ «gapInterior»",
						ByArith(gapPoint, gapBetween, bBelowP, mBelowT, lBelowD, dBelowR),
					)
					gapShared := arg.Have(
						"so it lies on both passages",
						"«gapPoint» ∈ «northPassage» ∩ «southGap»",
						BySets(gapOnNorth, gapOnSouth),
					)
					northOnPassage := arg.Have(
						"The top point lies on the north passage",
						"«northPoint» ∈ «northPassage»",
						BySets(northOnAbove),
					)
					interiorConnected := arg.Have(
						"The open gap between p and m is path connected",
						"path_connected_in(euclidean_topology(2), «gapInterior»)",
						By(
							real_topology.ClosedIntervalIsInterval.At(d, d),
							real_topology.OpenIntervalIsInterval.At(arg.TermAs[Real]("p(1)"), arg.TermAs[Real]("m(1)")),
							At(boxConnected, arg.TermAs[Set[Real]]("⟦d, d⟧"), arg.TermAs[Set[Real]]("⟬p(1), m(1)⟭"))),
					)
					interiorInOpenRect := arg.Have(
						"It lies in the open rectangle",
						"«gapInterior» ⊆ «openRect»",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(gapBetween, bBelowP, mBelowT, lBelowD, dBelowR),
					)
					aInRect := arg.Have(
						"A lies in the rectangle",
						"A ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(arcsInRect),
					)
					bInRect := arg.Have(
						"B lies in the rectangle",
						"B ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(arcsInRect),
					)
					aAboveSouthGap := arg.Have(
						"A on the slice lies no lower than m, above the south gap",
						"∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟦b, «gapHeight»⟧",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"the gap height lying below m",
								ByArith(onSlice, mLowest.At(x), gapBetween),
							)
						}),
					)
					aMissesSouthGap := arg.Have(
						"A misses the south gap",
						"A ∩ «southGap» = ∅",
						By(
							aInRect,
							aAboveSouthGap,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟦b, «gapHeight»⟧"), A)),
					)
					bUnderAbovePeak := arg.Have(
						"B on the slice lies below M, under the segment above M",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟦M(1), t⟧",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies below M",
								ByArith(onSlice, bOnSlice.At(x)),
							)
						}),
					)
					bMissesAbovePeak := arg.Have(
						"B misses the segment above M",
						"B ∩ «abovePeak» = ∅",
						By(
							bInRect,
							bUnderAbovePeak,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟦M(1), t⟧"), B)),
					)
					bUnderNorthGap := arg.Have(
						"B on the slice up to the height of m lies no higher than p, under the segment below m",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟦«gapHeight», m(1)⟧",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"the gap height lying above p",
								ByArith(onSlice, bOnSlice.At(x), gapBetween),
							)
						}),
					)
					bMissesNorthGap := arg.Have(
						"B misses the segment below m",
						"B ∩ «northGap» = ∅",
						By(
							bInRect,
							bUnderNorthGap,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟦«gapHeight», m(1)⟧"), B)),
					)
					aAboveInterior := arg.Have(
						"A on the slice lies no lower than m, above the open gap",
						"∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟬p(1), m(1)⟭",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies no lower than m",
								ByArith(onSlice, mLowest.At(x)),
							)
						}),
					)
					aMissesInterior := arg.Have(
						"A misses the open gap",
						"A ∩ «gapInterior» = ∅",
						By(
							aInRect,
							aAboveInterior,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟬p(1), m(1)⟭"), A)),
					)
					bUnderInterior := arg.Have(
						"B on the slice up to the height of m lies no higher than p, under the open gap",
						"∀x:(num → real). x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟬p(1), m(1)⟭",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies no higher than p",
								ByArith(onSlice, bOnSlice.At(x)),
							)
						}),
					)
					bMissesInterior := arg.Have(
						"B misses the open gap",
						"B ∩ «gapInterior» = ∅",
						By(
							bInRect,
							bUnderInterior,
							At(missesSegment, l, r, b, t, d, arg.TermAs[Set[Real]]("⟬p(1), m(1)⟭"), B)),
					)
					bMissesInsideA := arg.Have(
						"B misses the inner points of A",
						"B ∩ «insideA» = ∅",
						BySets(arcsMeet),
					)
					bMissesNorthPassage := arg.Have(
						"B misses the north passage",
						"B ∩ «northPassage» = ∅",
						BySets(bMissesAbovePeak, bMissesInsideA, bMissesNorthGap),
					)
					interiorOffCurve := arg.Have(
						"The open gap lies in the open rectangle, off the curve",
						"«gapInterior» ⊆ «openRect» ∖ «curveArcs»",
						BySets(interiorInOpenRect, aMissesInterior, bMissesInterior),
					)
					arg.Show(
						"The two passages, their place, the curves they miss, and the gap between them",
						By(
							northPassageConnected,
							southGapConnected,
							passagesInRect,
							aMissesSouthGap,
							bMissesNorthPassage,
							gapShared,
							northOnPassage,
							southOnGap,
							interiorConnected,
							gapOnInterior,
							interiorOffCurve),
					)
				})
			// The open rectangle is open and the closed rectangle closed.
			rectangleTopology := ctx.Lemma("∀l r b t:real. "+
				"    «openRect» ∈ euclidean_topology(2) ∧ "+
				"    closed_in(euclidean_topology(2), «coordBox»(⟦l, r⟧, ⟦b, t⟧)) ∧ "+
				"    «openRect» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
				func(a *Argument, l, r, b, t *Expr[Real]) {
					widthOpen := a.Have(
						"The open span ⟬l, r⟭ is open",
						"⟬l, r⟭ ∈ real_topology",
						By(real_topology.OpenIntervalOpen),
					)
					widthClosed := a.Have(
						"The closed span ⟦l, r⟧ is closed",
						"closed_in(real_topology, ⟦l, r⟧)",
						By(real_topology.ClosedIntervalClosed),
					)
					heightOpen := a.Have(
						"The open span ⟬b, t⟭ is open",
						"⟬b, t⟭ ∈ real_topology",
						By(real_topology.OpenIntervalOpen),
					)
					heightClosed := a.Have(
						"The closed span ⟦b, t⟧ is closed",
						"closed_in(real_topology, ⟦b, t⟧)",
						By(real_topology.ClosedIntervalClosed),
					)
					openRectOpen := a.Have(
						"The open rectangle is open",
						"«openRect» ∈ euclidean_topology(2)",
						BySets(
							widthOpen,
							heightOpen,
							CoordBoxOpenClosed.At(a.TermAs[Set[Real]]("⟬l, r⟭"), a.TermAs[Set[Real]]("⟬b, t⟭"))),
					)
					closedRectClosed := a.Have(
						"The closed rectangle is closed",
						"closed_in(euclidean_topology(2), «coordBox»(⟦l, r⟧, ⟦b, t⟧))",
						BySets(
							widthClosed,
							heightClosed,
							CoordBoxOpenClosed.At(a.TermAs[Set[Real]]("⟦l, r⟧"), a.TermAs[Set[Real]]("⟦b, t⟧"))),
					)
					openInClosed := a.Have(
						"The open rectangle lies in the closed one",
						"«openRect» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(),
					)
					a.Show(
						"The open and the closed rectangle",
						By(openRectOpen, closedRectClosed, openInClosed),
					)
				})
			// A curve inside the rectangle meeting its sides only at height h misses the lower and
			// the upper boundary, and the boundary points off it lie on those two.
			boundariesMissCurve := ctx.Lemma(Statement{
				Binders: "∀l r b t h:real. ∀c:set(num → real). ∀a e:(num → real).",
				Hypotheses: []string{
					"l < r",
					"b < h",
					"h < t",
					"c ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"a ∈ c",
					"e ∈ c",
					"a(0) = l",
					"e(0) = r",
					"a(1) = h",
					"e(1) = h",
					"∀x:(num → real). x ∈ c ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
				},
				Conclusion: "«lowerBoundary» ∩ c = ∅ ∧ " +
					"«upperBoundary» ∩ c = ∅ ∧ " +
					"«coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ «openRect» ∖ c ⊆ «lowerBoundary» ∪ «upperBoundary»",
			},
				func(
					arg *Argument,
					l, r, b, t, h *Expr[Real],
					c *Expr[Set[Fun[Nat, Real]]],
					a, e *Arrow[Nat, Real],
					lBelowR, bBelowH, hBelowT, cInRect, aInC, eInC, aLeft, eRight, aHeight, eHeight, cHeights Fact,
				) {
					lowerMissesPointwise := arg.Have(
						"No point of c lies on the lower boundary",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ («coordBox»(⟦l, r⟧, ⟦b, b⟧) ∪ «verticalLine»(l, ⟦b, h⟭) ∪ «verticalLine»(r, ⟦b, h⟭)) ∩ c",
							},
							Conclusion: "⊥",
						},
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onBoth := f.Assume()
							inC := f.Have(
								"such a point is in c",
								"x ∈ c",
								BySets(onBoth),
							)
							onLower := f.Have(
								"and on the lower boundary",
								"x ∈ «coordBox»(⟦l, r⟧, ⟦b, b⟧) ∪ «verticalLine»(l, ⟦b, h⟭) ∪ «verticalLine»(r, ⟦b, h⟭)",
								BySets(onBoth),
							)
							heights := f.Have(
								"c lies strictly between the bottom and the top, meeting a side only at height h",
								"b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
								By(inC, cHeights.At(x)),
							)
							offBottom := f.Have(
								"so it is not on the bottom edge",
								"x ∉ «coordBox»(⟦l, r⟧, ⟦b, b⟧)",
								ByArith(heights),
							)
							offLeft := f.Have(
								"nor on the left side below h, where its height would be h",
								"x ∉ «verticalLine»(l, ⟦b, h⟭)",
								ByArith(heights),
							)
							offRight := f.Have(
								"nor on the right side below h",
								"x ∉ «verticalLine»(r, ⟦b, h⟭)",
								ByArith(heights),
							)
							f.Show(
								"a contradiction",
								BySets(onLower, offBottom, offLeft, offRight),
							)
						}),
					)
					lowerMisses := arg.Have(
						"c misses the lower boundary",
						"«lowerBoundary» ∩ c = ∅",
						BySets(lowerMissesPointwise),
					)
					upperMissesPointwise := arg.Have(
						"No point of c lies on the upper boundary",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ («coordBox»(⟦l, r⟧, ⟦t, t⟧) ∪ «verticalLine»(l, ⟬h, t⟧) ∪ «verticalLine»(r, ⟬h, t⟧)) ∩ c",
							},
							Conclusion: "⊥",
						},
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onBoth := f.Assume()
							inC := f.Have(
								"such a point is in c",
								"x ∈ c",
								BySets(onBoth),
							)
							onUpper := f.Have(
								"and on the upper boundary",
								"x ∈ «coordBox»(⟦l, r⟧, ⟦t, t⟧) ∪ «verticalLine»(l, ⟬h, t⟧) ∪ «verticalLine»(r, ⟬h, t⟧)",
								BySets(onBoth),
							)
							heights := f.Have(
								"c lies strictly between the bottom and the top, meeting a side only at height h",
								"b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
								By(inC, cHeights.At(x)),
							)
							offTop := f.Have(
								"so it is not on the top edge",
								"x ∉ «coordBox»(⟦l, r⟧, ⟦t, t⟧)",
								ByArith(heights),
							)
							offLeft := f.Have(
								"nor on the left side above h, where its height would be h",
								"x ∉ «verticalLine»(l, ⟬h, t⟧)",
								ByArith(heights),
							)
							offRight := f.Have(
								"nor on the right side above h",
								"x ∉ «verticalLine»(r, ⟬h, t⟧)",
								ByArith(heights),
							)
							f.Show(
								"a contradiction",
								BySets(onUpper, offTop, offLeft, offRight),
							)
						}),
					)
					upperMisses := arg.Have(
						"c misses the upper boundary",
						"«upperBoundary» ∩ c = ∅",
						BySets(upperMissesPointwise),
					)
					aInRect := arg.Have(
						"a lies in the rectangle",
						"a ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(aInC, cInRect),
					)
					aPlane := arg.Have(
						"a is a plane point",
						"vec⟨2⟩(a)",
						By(aInRect),
					)
					eInRect := arg.Have(
						"e lies in the rectangle",
						"e ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(eInC, cInRect),
					)
					ePlane := arg.Have(
						"e is a plane point",
						"vec⟨2⟩(e)",
						By(eInRect),
					)
					gatesPointwise := arg.Have(
						"A boundary point off c lies on the lower or the upper boundary",
						Statement{
							Binders: "∀w:(num → real).",
							Hypotheses: []string{
								"w ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ «coordBox»(⟬l, r⟭, ⟬b, t⟭) ∖ c",
							},
							Conclusion: "w ∈ " +
								"«coordBox»(⟦l, r⟧, ⟦b, b⟧) ∪ " +
								"«verticalLine»(l, ⟦b, h⟭) ∪ " +
								"«verticalLine»(r, ⟦b, h⟭) ∪ " +
								"(«coordBox»(⟦l, r⟧, ⟦t, t⟧) ∪ «verticalLine»(l, ⟬h, t⟧) ∪ «verticalLine»(r, ⟬h, t⟧))",
						},
						Derive(func(f *Argument) {
							w := f.FixAs[Fun[Nat, Real]]("w")
							gate := f.Assume()
							onNeither := f.SupposeNot()
							onBoundary := f.Have(
								"w is a boundary point of the rectangle",
								"w ∈ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ «openRect»",
								BySets(gate),
							)
							plane := f.Have(
								"w is a plane point",
								"vec⟨2⟩(w)",
								BySets(gate),
							)
							offC := f.Have(
								"w is off c",
								"w ∉ c",
								BySets(gate),
							)
							contact := f.Have(
								"so w is a side point at height h",
								"(w(0) = l ∨ w(0) = r) ∧ w(1) = h",
								By(
									onNeither,
									onBoundary,
									At(boundaryPoint, l, r, b, t, h, w),
									set_basic.InUnion.At(
										f.TermAs[Set[Fun[Nat, Real]]]("«lowerBoundary»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«upperBoundary»"),
										w)),
							)
							f.Cases(f.Term("w(0) = l"))
							f.When(
								"On the left side at height h, w is a, which lies in c",
								func(o *Argument, left Fact) {
									isA := o.Have(
										"w has the coordinates of a",
										"w = a",
										By(Normalized, plane, aPlane, left, aLeft, aHeight, contact, At(planeExtensionality, w, a)),
									)
									o.Show(
										"but w is off c",
										BySets(isA, aInC, offC),
									)
								})
							f.Otherwise(
								"On the right side at height h, w is e, which lies in c",
								func(o *Argument, notLeft Fact) {
									right := o.Have(
										"its first coordinate is r",
										"w(0) = r",
										By(notLeft, contact),
									)
									isE := o.Have(
										"so w has the coordinates of e",
										"w = e",
										By(Normalized, plane, ePlane, right, eRight, eHeight, contact, At(planeExtensionality, w, e)),
									)
									o.Show(
										"but w is off c",
										BySets(isE, eInC, offC),
									)
								})
						}),
					)
					gatesCovered := arg.Have(
						"The boundary points off c lie on the two boundaries",
						"«coordBox»(⟦l, r⟧, ⟦b, t⟧) ∖ «openRect» ∖ c ⊆ «lowerBoundary» ∪ «upperBoundary»",
						BySets(gatesPointwise),
					)
					arg.Show(
						"The two boundaries miss c and carry every boundary point off c",
						By(lowerMisses, upperMisses, gatesCovered),
					)
				})
			// The midline above M and below q, run out past the rectangle, misses the curve and
			// reaches its exterior.
			midlineTails := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀c:set(num → real). ∀M q:(num → real).",
				Hypotheses: []string{
					"b < q(1)",
					"M(1) < t",
					"c ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"∀x:(num → real). x ∈ c ∩ «lowerSlice»(t) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ M(1)",
				},
				Conclusion: "path_connected_in(euclidean_topology(2), «upperTail») ∧ " +
					"path_connected_in(euclidean_topology(2), «lowerTail») ∧ " +
					"«upperTail» ⊆ vec_plane ∖ c ∧ " +
					"«lowerTail» ⊆ vec_plane ∖ c ∧ " +
					"«outerNorth» ∈ «upperTail» ∧ " +
					"«outerNorth» ∈ «rectExterior» ∧ " +
					"«outerSouth» ∈ «lowerTail» ∧ " +
					"«outerSouth» ∈ «rectExterior»",
				Abbrev: Abbrev{
					{Name: "upperTail", Text: "«verticalLine»(d, ⟬M(1), t + &1⟧)"},
					{Name: "lowerTail", Text: "«verticalLine»(d, ⟦b - &1, q(1)⟭)"},
				},
			},
				func(
					a *Argument,
					l, r, b, t, d *Expr[Real],
					c *Expr[Set[Fun[Nat, Real]]],
					M, q *Arrow[Nat, Real],
					bBelowQ, peakBelowT, cInRect, cOnSlice Fact,
				) {
					upperTailConnected := a.Have(
						"The midline above M up to t + 1 is path connected",
						"path_connected_in(euclidean_topology(2), «upperTail»)",
						By(
							real_topology.ClosedIntervalIsInterval.At(d, d),
							real_topology.OpenClosedIntervalIsInterval.At(a.TermAs[Real]("M(1)"), a.TermAs[Real]("t + &1")),
							At(boxConnected, a.TermAs[Set[Real]]("⟦d, d⟧"), a.TermAs[Set[Real]]("⟬M(1), t + &1⟧"))),
					)
					outerNorthPoint := a.Have(
						"The point (d, t + 1) is a plane point",
						"vec⟨2⟩«outerNorth» ∧ «outerNorth»(0) = d ∧ «outerNorth»(1) = t + &1",
						By(At(planeCoordinates, d, a.TermAs[Real]("t + &1"))),
					)
					outerNorthOnTail := a.Have(
						"It lies on the upper tail",
						"«outerNorth» ∈ «upperTail»",
						ByArith(outerNorthPoint, peakBelowT),
					)
					outerNorthOutside := a.Have(
						"It lies outside the rectangle",
						"«outerNorth» ∉ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						ByArith(outerNorthPoint),
					)
					outerNorthExterior := a.Have(
						"so it is an exterior point",
						"«outerNorth» ∈ «rectExterior»",
						BySets(outerNorthOnTail, outerNorthOutside),
					)
					lowerTailConnected := a.Have(
						"The midline from b - 1 below q is path connected",
						"path_connected_in(euclidean_topology(2), «lowerTail»)",
						By(
							real_topology.ClosedIntervalIsInterval.At(d, d),
							real_topology.ClosedOpenIntervalIsInterval.At(a.TermAs[Real]("b - &1"), a.TermAs[Real]("q(1)")),
							At(boxConnected, a.TermAs[Set[Real]]("⟦d, d⟧"), a.TermAs[Set[Real]]("⟦b - &1, q(1)⟭"))),
					)
					outerSouthPoint := a.Have(
						"The point (d, b - 1) is a plane point",
						"vec⟨2⟩«outerSouth» ∧ «outerSouth»(0) = d ∧ «outerSouth»(1) = b - &1",
						By(At(planeCoordinates, d, a.TermAs[Real]("b - &1"))),
					)
					outerSouthOnTail := a.Have(
						"It lies on the lower tail",
						"«outerSouth» ∈ «lowerTail»",
						ByArith(outerSouthPoint, bBelowQ),
					)
					outerSouthOutside := a.Have(
						"It lies outside the rectangle",
						"«outerSouth» ∉ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						ByArith(outerSouthPoint),
					)
					outerSouthExterior := a.Have(
						"so it is an exterior point",
						"«outerSouth» ∈ «rectExterior»",
						BySets(outerSouthOnTail, outerSouthOutside),
					)
					cUnderUpperTail := a.Have(
						"c on the slice lies no higher than M, under the upper tail",
						"∀x:(num → real). x ∈ c ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟬M(1), t + &1⟧",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies no higher than M",
								ByArith(onSlice, cOnSlice.At(x)),
							)
						}),
					)
					cMissesUpperTail := a.Have(
						"c misses the upper tail",
						"c ∩ «upperTail» = ∅",
						By(
							cInRect,
							cUnderUpperTail,
							At(missesSegment, l, r, b, t, d, a.TermAs[Set[Real]]("⟬M(1), t + &1⟧"), c)),
					)
					cAboveLowerTail := a.Have(
						"c on the slice lies no lower than q, above the lower tail",
						"∀x:(num → real). x ∈ c ∩ «lowerSlice»(t) ⇒ x(1) ∉ ⟦b - &1, q(1)⟭",
						Derive(func(f *Argument) {
							x := f.FixAs[Fun[Nat, Real]]("x")
							onSlice := f.Assume()
							f.Show(
								"x lies no lower than q",
								ByArith(onSlice, cOnSlice.At(x)),
							)
						}),
					)
					cMissesLowerTail := a.Have(
						"c misses the lower tail",
						"c ∩ «lowerTail» = ∅",
						By(
							cInRect,
							cAboveLowerTail,
							At(missesSegment, l, r, b, t, d, a.TermAs[Set[Real]]("⟦b - &1, q(1)⟭"), c)),
					)
					upperTailOff := a.Have(
						"so the upper tail lies off c",
						"«upperTail» ⊆ vec_plane ∖ c",
						BySets(cMissesUpperTail),
					)
					lowerTailOff := a.Have(
						"so the lower tail lies off c",
						"«lowerTail» ⊆ vec_plane ∖ c",
						BySets(cMissesLowerTail),
					)
					a.Show(
						"The two tails, off c, each with an exterior point",
						By(
							upperTailConnected,
							lowerTailConnected,
							upperTailOff,
							lowerTailOff,
							outerNorthOnTail,
							outerNorthExterior,
							outerSouthOnTail,
							outerSouthExterior),
					)
				})
			// A vertical segment is an end point with the segment open at that end.
			segmentEnds := ctx.Lemma(Statement{
				Binders: "∀d u v:real. ∀a b:(num → real).",
				Hypotheses: []string{
					"a ∈ «fullVertical»",
					"b ∈ «fullVertical»",
					"a(1) = u",
					"b(1) = v",
				},
				Conclusion: "«fullVertical» ⊆ {a} ∪ «bottomOpenVertical» ∧ " +
					"«fullVertical» ⊆ {b} ∪ «topOpenVertical» ∧ " +
					"«fullVertical» ⊆ {a, b} ∪ «bothOpenVertical»",
				Abbrev: Abbrev{
					{Name: "fullVertical", Text: "«verticalLine»(d,⟦u,v⟧)"},
					{Name: "topOpenVertical", Text: "«verticalLine»(d,⟦u,v⟭)"},
					{Name: "bottomOpenVertical", Text: "«verticalLine»(d,⟬u,v⟧)"},
					{Name: "bothOpenVertical", Text: "«verticalLine»(d,⟬u,v⟭)"},
				},
			},
				func(
					arg *Argument,
					d, u, v *Expr[Real],
					a, b *Arrow[Nat, Real],
					aOnSegment, bOnSegment, aHeight, bHeight Fact,
				) {
					dropBottomPointwise := arg.Have(
						"A point of the segment is its bottom end a or lies above it",
						"∀w:(num → real). w ∈ «fullVertical» ⇒ w = a ∨ w ∈ «bottomOpenVertical»",
						Derive(func(f *Argument) {
							w := f.FixAs[Fun[Nat, Real]]("w")
							onSegment := f.Assume()
							f.Cases(f.Term("w(1) = u"))
							f.When(
								"At the height of a, w is a",
								func(o *Argument, atBottom Fact) {
									heightOfA := o.Have(
										"w is at the height of a",
										"w(1) = a(1)",
										By(Normalized, atBottom, aHeight),
									)
									isA := o.Have(
										"two points of the line at one height coincide",
										"w = a",
										By(
											onSegment,
											aOnSegment,
											heightOfA,
											At(sameHeight, d, o.TermAs[Set[Real]]("⟦u, v⟧"), o.TermAs[Set[Real]]("⟦u, v⟧"), w, a)),
									)
									o.Show(
										"so w is the bottom end",
										By(Normalized, isA),
									)
								})
							f.Otherwise(
								"Above the height of a, w lies on the segment open at the bottom",
								func(o *Argument, offBottom Fact) {
									above := o.Have(
										"its height lies in ⟬u, v⟧",
										"w ∈ «bottomOpenVertical»",
										ByArith(onSegment, offBottom),
									)
									o.Show(
										"so it lies above a",
										By(above),
									)
								})
						}),
					)
					dropBottom := arg.Have(
						"The segment is its bottom end with the segment open at the bottom",
						"«fullVertical» ⊆ {a} ∪ «bottomOpenVertical»",
						BySets(dropBottomPointwise),
					)
					dropTopPointwise := arg.Have(
						"A point of the segment is its top end b or lies below it",
						"∀w:(num → real). w ∈ «fullVertical» ⇒ w = b ∨ w ∈ «topOpenVertical»",
						Derive(func(f *Argument) {
							w := f.FixAs[Fun[Nat, Real]]("w")
							onSegment := f.Assume()
							f.Cases(f.Term("w(1) = v"))
							f.When(
								"At the height of b, w is b",
								func(o *Argument, atTop Fact) {
									heightOfB := o.Have(
										"w is at the height of b",
										"w(1) = b(1)",
										By(Normalized, atTop, bHeight),
									)
									isB := o.Have(
										"two points of the line at one height coincide",
										"w = b",
										By(
											onSegment,
											bOnSegment,
											heightOfB,
											At(sameHeight, d, o.TermAs[Set[Real]]("⟦u, v⟧"), o.TermAs[Set[Real]]("⟦u, v⟧"), w, b)),
									)
									o.Show(
										"so w is the top end",
										By(Normalized, isB),
									)
								})
							f.Otherwise(
								"Below the height of b, w lies on the segment open at the top",
								func(o *Argument, offTop Fact) {
									below := o.Have(
										"its height lies in ⟦u, v⟭",
										"w ∈ «topOpenVertical»",
										ByArith(onSegment, offTop),
									)
									o.Show(
										"so it lies below b",
										By(below),
									)
								})
						}),
					)
					dropTop := arg.Have(
						"The segment is its top end with the segment open at the top",
						"«fullVertical» ⊆ {b} ∪ «topOpenVertical»",
						BySets(dropTopPointwise),
					)
					dropBothPointwise := arg.Have(
						"A point of the segment is an end or an inner point",
						"∀w:(num → real). w ∈ «fullVertical» ⇒ w ∈ {a, b} ∪ «bothOpenVertical»",
						Derive(func(f *Argument) {
							f.Fix("w")
							onSegment := f.Assume()
							aOrAbove := f.Have(
								"it is a or lies above a",
								"w ∈ {a} ∪ «bottomOpenVertical»",
								BySets(onSegment, dropBottom),
							)
							bOrBelow := f.Have(
								"it is b or lies below b",
								"w ∈ {b} ∪ «topOpenVertical»",
								BySets(onSegment, dropTop),
							)
							f.Show(
								"so it is an end or strictly between them",
								BySets(aOrAbove, bOrBelow),
							)
						}),
					)
					dropBoth := arg.Have(
						"The segment is its two ends with the open segment",
						"«fullVertical» ⊆ {a, b} ∪ «bothOpenVertical»",
						BySets(dropBothPointwise),
					)
					arg.Show(
						"The segment without its bottom end, its top end, or both",
						By(dropBottom, dropTop, dropBoth),
					)
				})
			// The barrier route, above M, through A, from m down to p, through B, and down from q,
			// carries a compact path-connected P joining the top to the bottom that avoids a and e.
			barrierRoute := ctx.Lemma(Statement{
				Binders: "∀l r b t d:real. ∀A B:set(num → real). ∀a e M m p q:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"a(0) = l",
					"e(0) = r",
					"p(1) < m(1)",
					"«curveArcs» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"path_connected_in(euclidean_topology(2), «insideA»)",
					"path_connected_in(euclidean_topology(2), «insideB»)",
					"M ∈ «insideA» ∩ «lowerSlice»(t)",
					"m ∈ «insideA» ∩ «lowerSlice»(t)",
					"p ∈ «insideB» ∩ «lowerSlice»(t)",
					"q ∈ «insideB» ∩ «lowerSlice»(t)",
				},
				Conclusion: "∃P:set(num → real). " +
					"    path_connected_in(euclidean_topology(2), P) ∧ " +
					"    compact_in(euclidean_topology(2), P) ∧ " +
					"    P ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
					"    P ⊆ «routeCover» ∧ " +
					"    a ∉ P ∧ " +
					"    e ∉ P ∧ " +
					"    «northPoint» ∈ P ∧ " +
					"    «southPoint» ∈ P ∧ " +
					"    «northPoint»(1) = t ∧ " +
					"    «southPoint»(1) = b",
				Abbrev: Abbrev{
					{Name: "abovePeak", Text: "«verticalLine»(d, ⟦M(1), t⟧)"},
					{Name: "gapInterior", Text: "«verticalLine»(d, ⟬p(1), m(1)⟭)"},
					{Name: "upperTail", Text: "«verticalLine»(d, ⟬M(1), t + &1⟧)"},
					{Name: "lowerTail", Text: "«verticalLine»(d, ⟦b - &1, q(1)⟭)"},
					{Name: "gapBridge", Text: "«verticalLine»(d, ⟦p(1), m(1)⟧)"},
					{Name: "lowerBridge", Text: "«verticalLine»(d, ⟦b, q(1)⟧)"},
					{Name: "barrierRoute", Text: "«abovePeak» ∪ «insideA» ∪ «gapBridge» ∪ «insideB» ∪ «lowerBridge»"},
					{Name: "routeCover", Text: "«curveArcs» ∪ «gapInterior» ∪ «upperTail» ∪ «lowerTail»"},
				},
			},
				func(
					arg *Argument,
					l, r, b, t, d *Expr[Real],
					A, B *Expr[Set[Fun[Nat, Real]]],
					a, e, M, m, p, q *Arrow[Nat, Real],
					lBelowD, dBelowR, aLeft, eRight, pBelowM, arcsInRect, insideAConnected, insideBConnected, peakOnSlice, mOnSlice, pOnSlice, qOnSlice Fact,
				) {
					peakInsideA := arg.Have(
						"M is an inner point of A",
						"M ∈ «insideA»",
						BySets(peakOnSlice),
					)
					peakOnSliceT := arg.Have(
						"M lies on the slice",
						"M ∈ «lowerSlice»(t)",
						BySets(peakOnSlice),
					)
					peakOnLine := arg.Have(
						"M is a plane point on the midline",
						"vec⟨2⟩(M) ∧ M(0) = d ∧ M(1) ∈ ⟦b, t⟧",
						By(peakOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), M)),
					)
					mInsideA := arg.Have(
						"m is an inner point of A",
						"m ∈ «insideA»",
						BySets(mOnSlice),
					)
					mOnSliceT := arg.Have(
						"m lies on the slice",
						"m ∈ «lowerSlice»(t)",
						BySets(mOnSlice),
					)
					mOnLine := arg.Have(
						"m is a plane point on the midline",
						"vec⟨2⟩(m) ∧ m(0) = d ∧ m(1) ∈ ⟦b, t⟧",
						By(mOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), m)),
					)
					pInsideB := arg.Have(
						"p is an inner point of B",
						"p ∈ «insideB»",
						BySets(pOnSlice),
					)
					pOnSliceT := arg.Have(
						"p lies on the slice",
						"p ∈ «lowerSlice»(t)",
						BySets(pOnSlice),
					)
					pOnLine := arg.Have(
						"p is a plane point on the midline",
						"vec⟨2⟩(p) ∧ p(0) = d ∧ p(1) ∈ ⟦b, t⟧",
						By(pOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), p)),
					)
					qInsideB := arg.Have(
						"q is an inner point of B",
						"q ∈ «insideB»",
						BySets(qOnSlice),
					)
					qOnSliceT := arg.Have(
						"q lies on the slice",
						"q ∈ «lowerSlice»(t)",
						BySets(qOnSlice),
					)
					qOnLine := arg.Have(
						"q is a plane point on the midline",
						"vec⟨2⟩(q) ∧ q(0) = d ∧ q(1) ∈ ⟦b, t⟧",
						By(qOnSliceT, At(onVerticalLine, d, arg.TermAs[Set[Real]]("⟦b, t⟧"), q)),
					)
					northPoint := arg.Have(
						"The top point of the midline is a plane point",
						"vec⟨2⟩«northPoint» ∧ «northPoint»(0) = d ∧ «northPoint»(1) = t",
						By(At(planeCoordinates, d, t)),
					)
					northHeight := arg.Have(
						"It is at height t",
						"«northPoint»(1) = t",
						By(northPoint),
					)
					southPoint := arg.Have(
						"The bottom point of the midline is a plane point",
						"vec⟨2⟩«southPoint» ∧ «southPoint»(0) = d ∧ «southPoint»(1) = b",
						By(At(planeCoordinates, d, b)),
					)
					southHeight := arg.Have(
						"It is at height b",
						"«southPoint»(1) = b",
						By(southPoint),
					)
					abovePeakConnected := arg.Have(
						"The segment above M is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak»)",
						BySets(At(verticalSegment, d, arg.TermAs[Real]("M(1)"), t)),
					)
					peakOnAbove := arg.Have(
						"M lies on it",
						"M ∈ «abovePeak»",
						ByArith(peakOnLine, northPoint, pBelowM),
					)
					northOnAbove := arg.Have(
						"and so does the top point",
						"«northPoint» ∈ «abovePeak»",
						ByArith(peakOnLine, northPoint, pBelowM),
					)
					bridgeConnected := arg.Have(
						"The segment from p up to m is path connected",
						"path_connected_in(euclidean_topology(2), «gapBridge»)",
						BySets(At(verticalSegment, d, arg.TermAs[Real]("p(1)"), arg.TermAs[Real]("m(1)"))),
					)
					pOnBridge := arg.Have(
						"p lies on it",
						"p ∈ «gapBridge»",
						ByArith(mOnLine, pOnLine, pBelowM),
					)
					mOnBridge := arg.Have(
						"m lies on it",
						"m ∈ «gapBridge»",
						ByArith(mOnLine, pOnLine, pBelowM),
					)
					lowerBridgeConnected := arg.Have(
						"The segment from the bottom up to q is path connected",
						"path_connected_in(euclidean_topology(2), «lowerBridge»)",
						BySets(At(verticalSegment, d, b, arg.TermAs[Real]("q(1)"))),
					)
					southOnLowerBridge := arg.Have(
						"The bottom point lies on it",
						"«southPoint» ∈ «lowerBridge»",
						ByArith(qOnLine, southPoint, pBelowM),
					)
					qOnLowerBridge := arg.Have(
						"q lies on it",
						"q ∈ «lowerBridge»",
						ByArith(qOnLine, southPoint, pBelowM),
					)
					aboveMeetsA := arg.Have(
						"The segment above M meets A at M",
						"«abovePeak» ∩ «insideA» ≠ ∅",
						BySets(peakOnAbove, peakInsideA),
					)
					aboveAConnected := arg.Have(
						"with A it is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak» ∪ «insideA»)",
						By(abovePeakConnected, insideAConnected, aboveMeetsA, path_connected.PathConnectedUnion),
					)
					bridgeMeets := arg.Have(
						"The segment from p to m meets them at m",
						"(«abovePeak» ∪ «insideA») ∩ «gapBridge» ≠ ∅",
						BySets(mInsideA, mOnBridge),
					)
					throughBridgeConnected := arg.Have(
						"so the route through it is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak» ∪ «insideA» ∪ «gapBridge»)",
						By(aboveAConnected, bridgeConnected, bridgeMeets, path_connected.PathConnectedUnion),
					)
					bMeetsRoute := arg.Have(
						"B meets that route at p",
						"(«abovePeak» ∪ «insideA» ∪ «gapBridge») ∩ «insideB» ≠ ∅",
						BySets(pOnBridge, pInsideB),
					)
					throughBConnected := arg.Have(
						"so the route through B is path connected",
						"path_connected_in(euclidean_topology(2), «abovePeak» ∪ «insideA» ∪ «gapBridge» ∪ «insideB»)",
						By(throughBridgeConnected, insideBConnected, bMeetsRoute, path_connected.PathConnectedUnion),
					)
					lowerBridgeMeets := arg.Have(
						"The segment below q meets it at q",
						"(«abovePeak» ∪ «insideA» ∪ «gapBridge» ∪ «insideB») ∩ «lowerBridge» ≠ ∅",
						BySets(qInsideB, qOnLowerBridge),
					)
					routeConnected := arg.Have(
						"so the barrier route is path connected",
						"path_connected_in(euclidean_topology(2), «barrierRoute»)",
						By(throughBConnected, lowerBridgeConnected, lowerBridgeMeets, path_connected.PathConnectedUnion),
					)
					abovePeakBounds := arg.Have(
						"The segment above M has heights in ⟦b, t⟧",
						"b ≤ M(1) ∧ t ≤ t",
						ByArith(peakOnLine, northPoint),
					)
					abovePeakOnSlice := arg.Have(
						"so it lies on the slice",
						"«abovePeak» ⊆ «lowerSlice»(t)",
						By(abovePeakBounds, At(segmentInSegment, d, arg.TermAs[Real]("M(1)"), t, b, t)),
					)
					bridgeBounds := arg.Have(
						"The segment from p to m has heights in ⟦b, t⟧",
						"b ≤ p(1) ∧ m(1) ≤ t",
						ByArith(mOnLine, pOnLine),
					)
					bridgeOnSlice := arg.Have(
						"so it lies on the slice",
						"«gapBridge» ⊆ «lowerSlice»(t)",
						By(bridgeBounds, At(segmentInSegment, d, arg.TermAs[Real]("p(1)"), arg.TermAs[Real]("m(1)"), b, t)),
					)
					lowerBridgeBounds := arg.Have(
						"The segment below q has heights in ⟦b, t⟧",
						"b ≤ b ∧ q(1) ≤ t",
						ByArith(qOnLine, southPoint),
					)
					lowerBridgeOnSlice := arg.Have(
						"so it lies on the slice",
						"«lowerBridge» ⊆ «lowerSlice»(t)",
						By(lowerBridgeBounds, At(segmentInSegment, d, b, arg.TermAs[Real]("q(1)"), b, t)),
					)
					sliceInRect := arg.Have(
						"The slice lies in the rectangle",
						"«lowerSlice»(t) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(lBelowD, dBelowR),
					)
					routeInRect := arg.Have(
						"so the route lies in the rectangle",
						"«barrierRoute» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(arcsInRect, sliceInRect, abovePeakOnSlice, bridgeOnSlice, lowerBridgeOnSlice),
					)
					aOffSlice := arg.Have(
						"a is not on the midline",
						"a ∉ «lowerSlice»(t)",
						ByArith(aLeft, lBelowD),
					)
					aOffRoute := arg.Have(
						"so a is not on the route",
						"a ∉ «barrierRoute»",
						BySets(aOffSlice, abovePeakOnSlice, bridgeOnSlice, lowerBridgeOnSlice),
					)
					eOffSlice := arg.Have(
						"e is not on the midline",
						"e ∉ «lowerSlice»(t)",
						ByArith(eRight, dBelowR),
					)
					eOffRoute := arg.Have(
						"so e is not on the route",
						"e ∉ «barrierRoute»",
						BySets(eOffSlice, abovePeakOnSlice, bridgeOnSlice, lowerBridgeOnSlice),
					)
					abovePeakSplit := arg.Have(
						"The segment above M is M with the part strictly above it",
						"«abovePeak» ⊆ {M} ∪ «verticalLine»(d, ⟬M(1), t⟧)",
						BySets(
							peakOnAbove,
							northOnAbove,
							northHeight,
							At(segmentEnds, d, arg.TermAs[Real]("M(1)"), t, M, arg.TermAs[Fun[Nat, Real]]("«northPoint»"))),
					)
					bridgeSplit := arg.Have(
						"The segment from p to m is p and m with the part strictly between them",
						"«gapBridge» ⊆ {p, m} ∪ «gapInterior»",
						BySets(
							pOnBridge,
							mOnBridge,
							At(segmentEnds, d, arg.TermAs[Real]("p(1)"), arg.TermAs[Real]("m(1)"), p, m)),
					)
					lowerBridgeSplit := arg.Have(
						"The segment below q is q with the part strictly below it",
						"«lowerBridge» ⊆ {q} ∪ «verticalLine»(d, ⟦b, q(1)⟭)",
						BySets(
							southOnLowerBridge,
							qOnLowerBridge,
							southHeight,
							At(segmentEnds, d, b, arg.TermAs[Real]("q(1)"), arg.TermAs[Fun[Nat, Real]]("«southPoint»"), q)),
					)
					strictlyAboveInTail := arg.Have(
						"The part strictly above M lies in the upper tail",
						"«verticalLine»(d, ⟬M(1), t⟧) ⊆ «upperTail»",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(),
					)
					strictlyBelowInTail := arg.Have(
						"The part strictly below q lies in the lower tail",
						"«verticalLine»(d, ⟦b, q(1)⟭) ⊆ «lowerTail»",
						Simp(Fwd(set_basic.SubsetDef)),
						StripQuant(),
						ByArith(),
					)
					routeCovered := arg.Have(
						"The route lies on the curve, in the open gap, or in the tails",
						"«barrierRoute» ⊆ «routeCover»",
						Derive(func(f *Argument) {
							aboveCovered := f.Have(
								"The segment above M is M, on the curve, with the part above it, in the upper tail",
								"«abovePeak» ⊆ «routeCover»",
								BySets(abovePeakSplit, strictlyAboveInTail, peakInsideA),
							)
							insideACovered := f.Have(
								"The inner points of A lie on the curve",
								"«insideA» ⊆ «routeCover»",
								BySets(),
							)
							pmOnCurve := f.Have(
								"p and m lie on the curve",
								"p ∈ «curveArcs» ∧ m ∈ «curveArcs»",
								BySets(pInsideB, mInsideA),
							)
							curve := f.TermAs[Set[Fun[Nat, Real]]]("«curveArcs»")
							endsOnCurve := f.Have(
								"so does the pair {p, m}",
								"{p, m} ⊆ «curveArcs»",
								By(
									pmOnCurve,
									set_order.SingSubset.At(curve, m),
									set_order.InsertSubset.At(f.TermAs[Set[Fun[Nat, Real]]]("{m}"), curve, p)),
							)
							bridgeCovered := f.Have(
								"The segment from p to m is p and m, on the curve, with the open gap",
								"«gapBridge» ⊆ «routeCover»",
								BySets(bridgeSplit, endsOnCurve),
							)
							insideBCovered := f.Have(
								"The inner points of B lie on the curve",
								"«insideB» ⊆ «routeCover»",
								BySets(),
							)
							belowCovered := f.Have(
								"The segment below q is q, on the curve, with the part below it, in the lower tail",
								"«lowerBridge» ⊆ «routeCover»",
								BySets(lowerBridgeSplit, strictlyBelowInTail, qInsideB),
							)
							cover := f.TermAs[Set[Fun[Nat, Real]]]("«routeCover»")
							f.Show(
								"so does the union of the five pieces",
								By(
									aboveCovered,
									insideACovered,
									bridgeCovered,
									insideBCovered,
									belowCovered,
									set_order.UnionSubset.At(
										f.TermAs[Set[Fun[Nat, Real]]]("«abovePeak» ∪ «insideA» ∪ «gapBridge» ∪ «insideB»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«lowerBridge»"),
										cover),
									set_order.UnionSubset.At(
										f.TermAs[Set[Fun[Nat, Real]]]("«abovePeak» ∪ «insideA» ∪ «gapBridge»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«insideB»"),
										cover),
									set_order.UnionSubset.At(
										f.TermAs[Set[Fun[Nat, Real]]]("«abovePeak» ∪ «insideA»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«gapBridge»"),
										cover),
									set_order.UnionSubset.At(
										f.TermAs[Set[Fun[Nat, Real]]]("«abovePeak»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«insideA»"),
										cover)),
							)
						}),
					)
					northOnRoute := arg.Have(
						"The top point lies on the route",
						"«northPoint» ∈ «barrierRoute»",
						BySets(northOnAbove),
					)
					southOnRoute := arg.Have(
						"The bottom point lies on the route",
						"«southPoint» ∈ «barrierRoute»",
						BySets(southOnLowerBridge),
					)
					g, routePathExists := arg.ObtainAs[Fun[Real, Fun[Nat, Real]]](
						"A path g along the route joins the bottom point to the top one",
						"∃g:(real → num → real). "+
							"    path_in(euclidean_topology(2), g) ∧ "+
							"    image(g, ⟦&0, &1⟧) ⊆ «barrierRoute» ∧ "+
							"    g(&0) = «southPoint» ∧ "+
							"    g(&1) = «northPoint»",
						By(
							routeConnected,
							northOnRoute,
							southOnRoute,
							At(
								path_connected.PathConnectedInDef.Inst[Fun[Nat, Real]](),
								arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«barrierRoute»"))),
					)
					routePath := arg.Conjuncts(
						routePathExists,
						"g is a path",
						"its trace lies on the route",
						"it starts at the bottom point",
						"it ends at the top point")
					trace := arg.Conjuncts(
						GroupPremises(
							routePath[0],
							path_connected.PathTrace.At(arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)"), g)),
						"the trace is compact",
						"the trace is path connected",
						"it contains the start",
						"it contains the end")
					traceInRect := arg.Have(
						"The trace lies in the rectangle",
						"image(g, ⟦&0, &1⟧) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(routePath[1], routeInRect),
					)
					traceCovered := arg.Have(
						"The trace lies on the curve, in the open gap, or in the tails",
						"image(g, ⟦&0, &1⟧) ⊆ «routeCover»",
						BySets(routePath[1], routeCovered),
					)
					traceOnRoute := arg.Unfolded(routePath[1], set_basic.SubsetDef)
					aOffTrace := arg.Have(
						"a is not on the trace, which lies on the route",
						"a ∉ image(g, ⟦&0, &1⟧)",
						By(aOffRoute, traceOnRoute.At(a)),
					)
					eOffTrace := arg.Have(
						"e is not on the trace, which lies on the route",
						"e ∉ image(g, ⟦&0, &1⟧)",
						By(eOffRoute, traceOnRoute.At(e)),
					)
					southOnTrace := arg.Have(
						"The bottom point lies on the trace",
						"«southPoint» ∈ image(g, ⟦&0, &1⟧)",
						By(routePath[2], trace[2]),
					)
					northOnTrace := arg.Have(
						"The top point lies on the trace",
						"«northPoint» ∈ image(g, ⟦&0, &1⟧)",
						By(routePath[3], trace[3]),
					)
					arg.Show(
						"Take the trace of g",
						Witness(arg.TermAs[Set[Fun[Nat, Real]]]("image(g, ⟦&0, &1⟧)")),
						By(
							trace[1],
							trace[0],
							traceInRect,
							traceCovered,
							aOffTrace,
							eOffTrace,
							northOnTrace,
							southOnTrace,
							southHeight,
							northHeight),
					)
				})
			// Every curve point on the midline lies between q and M.
			curveBetween := ctx.Lemma(Statement{
				Binders: "∀b t d:real. ∀A B:set(num → real). ∀M m p q x:(num → real).",
				Hypotheses: []string{
					"p(1) < m(1)",
					"q(1) ≤ p(1)",
					"∀y:(num → real). y ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ y(1)",
					"∀y:(num → real). " +
						"    y ∈ B ∩ «lowerSlice»(t) ⇒ y(1) < M(1) ∧ (y(1) ≤ m(1) ⇒ q(1) ≤ y(1) ∧ y(1) ≤ p(1))",
					"∀y:(num → real). y ∈ «curveArcs» ∩ «lowerSlice»(t) ⇒ y(1) ≤ M(1)",
					"x ∈ «curveArcs» ∩ «lowerSlice»(t)",
				},
				Conclusion: "q(1) ≤ x(1) ∧ x(1) ≤ M(1)",
			},
				func(
					a *Argument,
					b, t, d *Expr[Real],
					A, B *Expr[Set[Fun[Nat, Real]]],
					M, m, p, q, x *Arrow[Nat, Real],
					pBelowM, qBelowP, mLowest, bBetween, peakHighest, xOnSlice Fact,
				) {
					belowPeak := a.Have(
						"x is no higher than M",
						"x(1) ≤ M(1)",
						By(xOnSlice, peakHighest.At(x)),
					)
					aboveQ := a.Have(
						"and no lower than q",
						"q(1) ≤ x(1)",
						Derive(func(c *Argument) {
							c.Cases(c.Term("x ∈ A"))
							c.When(
								"A point of A on the slice is no lower than m, which lies above q",
								func(w *Argument, inA Fact) {
									onA := w.Have(
										"x is a point of A on the slice",
										"x ∈ A ∩ «lowerSlice»(t)",
										BySets(inA, xOnSlice),
									)
									w.Show(
										"so it is no lower than m",
										ByArith(onA, mLowest.At(x), pBelowM, qBelowP),
									)
								})
							c.Otherwise(
								"A point of B on the slice is no lower than q up to the height of m, and above m otherwise",
								func(w *Argument, notA Fact) {
									onB := w.Have(
										"x is a point of B on the slice",
										"x ∈ B ∩ «lowerSlice»(t)",
										BySets(notA, xOnSlice),
									)
									w.Show(
										"m lying above q",
										ByArith(onB, bBetween.At(x), pBelowM, qBelowP),
									)
								})
						}),
					)
					a.Show(
						"So x lies between q and M",
						By(aboveQ, belowPeak),
					)
				})
			// A set covered by four sets is covered by three that contain them.
			coverUnion := ctx.Lemma(Statement{
				Binders: "∀C G X Y U V P:set(num → real).",
				Hypotheses: []string{
					"P ⊆ C ∪ G ∪ X ∪ Y",
					"G ⊆ U",
					"X ⊆ V",
					"Y ⊆ V",
				},
				Conclusion: "P ⊆ C ∪ U ∪ V",
			},
				func(a *Argument, C, G, X, Y, U, V, P *Expr[Set[Fun[Nat, Real]]], covers Fact) {
					a.Show(
						"G lies in U, and X and Y in V",
						BySets(covers),
					)
				})
			// The case in which the highest point M of the curve C = A ∪ B on the midline lies in A;
			// the case in which it lies in B is this one with A and B exchanged.
			orientedCase := ctx.Lemma(Statement{
				Binders: "∀l r b t h d:real. ∀C A B:set(num → real). ∀a e M:(num → real).",
				Hypotheses: []string{
					"l < d",
					"d < r",
					"b < h",
					"h < t",
					"C = A ∪ B",
					"C ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
					"compact_in(euclidean_topology(2), A)",
					"compact_in(euclidean_topology(2), B)",
					"path_connected_in(euclidean_topology(2), A)",
					"path_connected_in(euclidean_topology(2), B)",
					"path_connected_in(euclidean_topology(2), «insideA»)",
					"path_connected_in(euclidean_topology(2), «insideB»)",
					"A ∩ B = «arcEnds»",
					"a(0) = l",
					"e(0) = r",
					"a(1) = h",
					"e(1) = h",
					"M ∈ A ∩ «lowerSlice»(t)",
					"∀x:(num → real). x ∈ C ∩ «lowerSlice»(t) ⇒ x(1) ≤ M(1)",
					"∀x:(num → real). x ∈ C ⇒ b < x(1) ∧ x(1) < t ∧ (x(0) = l ∨ x(0) = r ⇒ x(1) = h)",
					"«curveComplement» ∈ euclidean_topology(2)",
				},
				Conclusion: "∃z w n s:(num → real). ∃P:set(num → real). " +
					"    z ∈ «curveComplement» ∧ " +
					"    w ∈ «rectExterior» ∧ " +
					"    path_component(«complementTopology», z) ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
					"    «rectExterior» ⊆ path_component(«complementTopology», w) ∧ " +
					"    closed_in(euclidean_topology(2), P) ∧ " +
					"    path_connected_in(euclidean_topology(2), P) ∧ " +
					"    P ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ " +
					"    P ⊆ C ∪ path_component(«complementTopology», z) ∪ path_component(«complementTopology», w) ∧ " +
					"    a ∉ P ∧ " +
					"    e ∉ P ∧ " +
					"    n ∈ P ∧ " +
					"    s ∈ P ∧ " +
					"    n(1) = t ∧ " +
					"    s(1) = b",
				Abbrev: Abbrev{
					{Name: "abovePeak", Text: "«verticalLine»(d, ⟦M(1), t⟧)"},
					{Name: "gapHeight", Text: "(p(1) + m(1)) / &2"},
					{Name: "gapPoint", Text: "«xy»(d, «gapHeight»)"},
					{Name: "northGap", Text: "«verticalLine»(d, ⟦«gapHeight», m(1)⟧)"},
					{Name: "southGap", Text: "«verticalLine»(d, ⟦b, «gapHeight»⟧)"},
					{Name: "northPassage", Text: "«abovePeak» ∪ «insideA» ∪ «northGap»"},
					{Name: "gapInterior", Text: "«verticalLine»(d, ⟬p(1), m(1)⟭)"},
					{Name: "upperTail", Text: "«verticalLine»(d, ⟬M(1), t + &1⟧)"},
					{Name: "lowerTail", Text: "«verticalLine»(d, ⟦b - &1, q(1)⟭)"},
					{Name: "exteriorComponent", Text: "path_component(«arcComplementTopology», «outerSouth»)"},
					{Name: "gapComponent", Text: "path_component(«arcComplementTopology», «gapPoint»)"},
				},
			},
				func(
					arg *Argument,
					l, r, b, t, h, d *Expr[Real],
					C, A, B *Expr[Set[Fun[Nat, Real]]],
					a, e, M *Arrow[Nat, Real],
					lBelowD, dBelowR, bBelowH, hBelowT, curveIsArcs, arcsInRect, aCompact, bCompact, aConnected, bConnected, insideAConnected, insideBConnected, arcsMeet, aLeft, eRight, aHeight, eHeight, peakOnA, peakHighest, arcHeights, complementOpen Fact,
				) {
					// From here on the curve C is spelled A ∪ B.
					arg.Do(curveIsArcs.Rw())
					curve := arg.TermAs[Set[Fun[Nat, Real]]]("«curveArcs»")
					complement := arg.TermAs[Set[Fun[Nat, Real]]]("«arcComplement»")
					m, p, q, chosenPoints := arg.Obtain3As[Fun[Nat, Real], Fun[Nat, Real], Fun[Nat, Real]](
						"Below M take the lowest point m of A on the midline, and "+
							"the highest and the lowest points p and q of B below m",
						"∃m p q:(num → real). "+
							"    m ∈ A ∩ «lowerSlice»(t) ∧ "+
							"    p ∈ B ∩ «lowerSlice»(t) ∧ "+
							"    q ∈ B ∩ «lowerSlice»(t) ∧ "+
							"    p(1) < m(1) ∧ "+
							"    q(1) ≤ p(1) ∧ "+
							"    (∀x:(num → real). x ∈ A ∩ «lowerSlice»(t) ⇒ m(1) ≤ x(1)) ∧ "+
							"    (∀x:(num → real). "+
							"        x ∈ B ∩ «lowerSlice»(t) ⇒ x(1) < M(1) ∧ (x(1) ≤ m(1) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ p(1)))",
						By(
							lBelowD,
							dBelowR,
							arcsInRect,
							aCompact,
							bCompact,
							bConnected,
							insideAConnected,
							arcsMeet,
							aLeft,
							eRight,
							peakOnA,
							peakHighest,
							At(midlinePoints, l, r, b, t, d, A, B, a, e, M)),
						Named("m", "p", "q"),
					)
					midline := arg.Conjuncts(
						chosenPoints,
						"m is a point of A on the midline",
						"p is a point of B on the midline",
						"q is a point of B on the midline",
						"p lies strictly below m",
						"q lies at most as high as p",
						"no point of A on the midline lies below m",
						"B on the midline lies below M, and between q and p up to the height of m")
					inner := arg.Conjuncts(
						arg.Have(
							"The arc ends lie on the sides, off the midline: M and m are inner points of A, p and q of B",
							"M ∈ «insideA» ∩ «lowerSlice»(t) ∧ "+
								"m ∈ «insideA» ∩ «lowerSlice»(t) ∧ "+
								"p ∈ «insideB» ∩ «lowerSlice»(t) ∧ "+
								"q ∈ «insideB» ∩ «lowerSlice»(t)",
							By(
								lBelowD,
								dBelowR,
								aLeft,
								eRight,
								peakOnA,
								midline[0],
								midline[1],
								midline[2],
								At(midlineInside, l, r, b, t, d, A, a, e, M),
								At(midlineInside, l, r, b, t, d, A, a, e, m),
								At(midlineInside, l, r, b, t, d, B, a, e, p),
								At(midlineInside, l, r, b, t, d, B, a, e, q)),
						),
						"M is an inner point of A on the midline",
						"m is an inner point of A on the midline",
						"p is an inner point of B on the midline",
						"q is an inner point of B on the midline")
					heights := arg.Conjuncts(
						arg.Have(
							"The curve lies strictly between the bottom and the top, and so do these points",
							"b < p(1) ∧ b < q(1) ∧ m(1) < t ∧ M(1) < t",
							Derive(func(f *Argument) {
								onCurve := f.Have(
									"M, m, p and q lie on the curve",
									"M ∈ «curveArcs» ∧ m ∈ «curveArcs» ∧ p ∈ «curveArcs» ∧ q ∈ «curveArcs»",
									BySets(peakOnA, midline[0], midline[1], midline[2]),
								)
								f.Show(
									"by the bounds on the curve's heights",
									By(onCurve, arcHeights.At(p), arcHeights.At(q), arcHeights.At(m), arcHeights.At(M)),
								)
							}),
						),
						"p lies above the bottom",
						"q lies above the bottom",
						"m lies below the top",
						"M lies below the top")
					passages := arg.Conjuncts(
						arg.Have(
							"The north passage misses B, the south gap misses A, "+
								"and the open gap between p and m lies off the curve",
							"path_connected_in(euclidean_topology(2), «northPassage») ∧ "+
								"path_connected_in(euclidean_topology(2), «southGap») ∧ "+
								"«northPassage» ∪ «southGap» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ "+
								"A ∩ «southGap» = ∅ ∧ "+
								"B ∩ «northPassage» = ∅ ∧ "+
								"«gapPoint» ∈ «northPassage» ∩ «southGap» ∧ "+
								"«northPoint» ∈ «northPassage» ∧ "+
								"«southPoint» ∈ «southGap» ∧ "+
								"path_connected_in(euclidean_topology(2), «gapInterior») ∧ "+
								"«gapPoint» ∈ «gapInterior» ∧ "+
								"«gapInterior» ⊆ «openRect» ∖ «curveArcs»",
							By(
								lBelowD,
								dBelowR,
								heights[0],
								midline[3],
								heights[2],
								arcsInRect,
								arcsMeet,
								insideAConnected,
								inner[0],
								inner[1],
								midline[5],
								midline[6],
								At(northPassageSouthGap, l, r, b, t, d, A, B, a, e, M, m, p, q)),
						),
						"the north passage is path connected",
						"the south gap is path connected",
						"both lie in the rectangle",
						"A misses the south gap",
						"B misses the north passage",
						"the gap point lies on both",
						"the top point of the midline lies on the north passage",
						"the bottom point of the midline lies on the south gap",
						"the open gap is path connected",
						"the gap point lies in the open gap",
						"the open gap lies in the open rectangle, off the curve")
					tails := arg.Conjuncts(
						arg.Have(
							"The midline above M and below q, run out past the "+
								"rectangle, misses the curve and reaches the exterior",
							"path_connected_in(euclidean_topology(2), «upperTail») ∧ "+
								"path_connected_in(euclidean_topology(2), «lowerTail») ∧ "+
								"«upperTail» ⊆ «arcComplement» ∧ "+
								"«lowerTail» ⊆ «arcComplement» ∧ "+
								"«outerNorth» ∈ «upperTail» ∧ "+
								"«outerNorth» ∈ «rectExterior» ∧ "+
								"«outerSouth» ∈ «lowerTail» ∧ "+
								"«outerSouth» ∈ «rectExterior»",
							Derive(func(f *Argument) {
								curveOnSlice := f.Have(
									"Every curve point on the midline lies between q and M",
									"∀x:(num → real). x ∈ «curveArcs» ∩ «lowerSlice»(t) ⇒ q(1) ≤ x(1) ∧ x(1) ≤ M(1)",
									By(
										midline[3],
										midline[4],
										midline[5],
										midline[6],
										peakHighest,
										At(curveBetween, b, t, d, A, B, M, m, p, q)),
								)
								f.Show(
									"so the tails beyond them miss the curve",
									By(heights[1], heights[3], arcsInRect, curveOnSlice, At(midlineTails, l, r, b, t, d, curve, M, q)),
								)
							}),
						),
						"the upper tail is path connected",
						"the lower tail is path connected",
						"the upper tail lies off the curve",
						"the lower tail lies off the curve",
						"(d, t + 1) lies on the upper tail",
						"(d, t + 1) lies outside the rectangle",
						"(d, b - 1) lies on the lower tail",
						"(d, b - 1) lies outside the rectangle")
					componentFacts := arg.Have(
						"Every point off the curve has an open path component, closed in the complement and path connected",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ «arcComplement»",
							},
							Conclusion: "path_component(«arcComplementTopology», x) ∈ euclidean_topology(2) ∧ " +
								"closed_in(«arcComplementTopology», path_component(«arcComplementTopology», x)) ∧ " +
								"path_connected_in(euclidean_topology(2), path_component(«arcComplementTopology», x)) ∧ " +
								"path_component(«arcComplementTopology», x) ⊆ «arcComplement» ∧ " +
								"x ∈ path_component(«arcComplementTopology», x)",
						},
						By(
							complementOpen,
							At(euclidean_topology.OpenSubspacePathComponent, arg.TermAs[Nat]("2"), complement)),
					)
					gapPoint := arg.TermAs[Fun[Nat, Real]]("«gapPoint»")
					gapInterior := arg.TermAs[Set[Fun[Nat, Real]]]("«gapInterior»")
					interiorOff := arg.Have(
						"The open gap lies off the curve",
						"«gapInterior» ⊆ «arcComplement»",
						BySets(passages[10]),
					)
					gapOff := arg.Have(
						"so does the gap point",
						"«gapPoint» ∈ «arcComplement»",
						By(passages[9], interiorOff, set_basic.SubsetDef),
					)
					gapComponent := arg.Conjuncts(
						GroupPremises(gapOff, componentFacts.At(gapPoint)),
						"the gap component is open",
						"it is closed in the complement",
						"it is path connected",
						"it lies off the curve",
						"it contains the gap point")
					gapInteriorInComponent := arg.Have(
						"The open gap, path connected and off the curve, lies in the gap component",
						"«gapInterior» ⊆ «gapComponent»",
						By(
							interiorOff,
							passages[8],
							passages[9],
							gapComponent[4],
							At(componentAbsorbs, complement, gapInterior, gapPoint, gapPoint)),
					)
					rectangle := arg.Conjuncts(
						At(rectangleTopology, l, r, b, t),
						"the open rectangle is open",
						"the closed rectangle is closed",
						"the open rectangle lies in the closed one")
					gapComponentInRect := arg.Have(
						"The gap component stays in the rectangle: a path out of it would "+
							"leave through a gate, and then A or B would cross a barrier it misses",
						"«gapComponent» ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						Derive(func(f *Argument) {
							lBelowR := f.Have(
								"l lies below r",
								"l < r",
								ByArith(lBelowD, dBelowR),
							)
							closedInRect := f.Have(
								"The closed rectangle lies in the rectangle",
								"«coordBox»(⟦l, r⟧, ⟦b, t⟧) ⊆ «rect»",
								BySets(),
							)
							boundaries := f.Conjuncts(
								GroupPremises(lBelowR, bBelowH, hBelowT, At(rectangleBoundary, l, r, b, t, h)),
								"the lower boundary is path connected",
								"the upper boundary is path connected",
								"both lie in the rectangle")
							aShared := f.Have(
								"a lies on both arcs",
								"a ∈ A ∩ B",
								BySets(arcsMeet),
							)
							eShared := f.Have(
								"e lies on both arcs",
								"e ∈ A ∩ B",
								BySets(arcsMeet),
							)
							aOnCurve := f.Have(
								"a lies on the curve",
								"a ∈ «curveArcs»",
								BySets(arcsMeet),
							)
							eOnCurve := f.Have(
								"e lies on the curve",
								"e ∈ «curveArcs»",
								BySets(arcsMeet),
							)
							gates := f.Conjuncts(
								GroupPremises(
									lBelowR,
									bBelowH,
									hBelowT,
									arcsInRect,
									aOnCurve,
									eOnCurve,
									aLeft,
									eRight,
									aHeight,
									eHeight,
									arcHeights,
									At(boundariesMissCurve, l, r, b, t, h, curve, a, e)),
								"the lower boundary misses the curve",
								"the upper boundary misses the curve",
								"the boundary points off the curve lie on the two boundaries")
							dInWidth := f.Have(
								"d lies in ⟦l, r⟧",
								"d ∈ ⟦l, r⟧",
								ByArith(lBelowD, dBelowR, At(real_topology.ClosedIntervalMembership, d, l, r)),
							)
							tInTop := f.Have(
								"t lies in ⟦t, t⟧",
								"t ∈ ⟦t, t⟧",
								ByArith(At(real_topology.ClosedIntervalMembership, t, t, t)),
							)
							northOnTop := f.Have(
								"The top point of the midline lies on the top edge",
								"«northPoint» ∈ «topEdge»",
								By(
									dInWidth,
									tInTop,
									At(pointInBox, f.TermAs[Set[Real]]("⟦l, r⟧"), f.TermAs[Set[Real]]("⟦t, t⟧"), d, t)),
							)
							northOnUpper := f.Have(
								"so on the upper boundary",
								"«northPoint» ∈ «upperBoundary»",
								BySets(northOnTop),
							)
							northShared := f.Have(
								"The top point lies on the north passage and on the upper boundary",
								"«northPoint» ∈ «northPassage» ∩ «upperBoundary»",
								BySets(passages[6], northOnUpper),
							)
							bInBottom := f.Have(
								"b lies in ⟦b, b⟧",
								"b ∈ ⟦b, b⟧",
								ByArith(At(real_topology.ClosedIntervalMembership, b, b, b)),
							)
							southOnBottom := f.Have(
								"The bottom point of the midline lies on the bottom edge",
								"«southPoint» ∈ «bottomEdge»",
								By(
									dInWidth,
									bInBottom,
									At(pointInBox, f.TermAs[Set[Real]]("⟦l, r⟧"), f.TermAs[Set[Real]]("⟦b, b⟧"), d, b)),
							)
							southOnLower := f.Have(
								"so on the lower boundary",
								"«southPoint» ∈ «lowerBoundary»",
								BySets(southOnBottom),
							)
							southShared := f.Have(
								"The bottom point lies on the south gap and on the lower boundary",
								"«southPoint» ∈ «southGap» ∩ «lowerBoundary»",
								BySets(passages[7], southOnLower),
							)
							gapInOpenOff := f.Have(
								"The gap point lies in the open rectangle, off the curve",
								"«gapPoint» ∈ «openRect» ∖ «curveArcs»",
								By(passages[9], passages[10], set_basic.SubsetDef),
							)
							gapStarts := f.Have(
								"so it lies in the open rectangle, in its component, and on both passages",
								"«gapPoint» ∈ «openRect» ∩ «gapComponent» ∩ «northPassage» ∩ «southGap»",
								BySets(gapInOpenOff, gapComponent[4], passages[5]),
							)
							gapComponentOff := f.Have(
								"The gap component misses the curve",
								"«gapComponent» ∩ «curveArcs» = ∅",
								BySets(gapComponent[3]),
							)
							northHeight := f.Have(
								"The top point is at height t",
								"«northPoint»(1) = t",
								By(At(planeCoordinates, d, t)),
							)
							southHeight := f.Have(
								"The bottom point is at height b",
								"«southPoint»(1) = b",
								By(At(planeCoordinates, d, b)),
							)
							f.Show(
								"The gates of the rectangle lie on its lower and upper boundaries, "+
									"which with the passages make barriers A and B cannot cross",
								By(
									rectangle[0],
									rectangle[1],
									rectangle[2],
									closedInRect,
									arcsInRect,
									passages[2],
									boundaries[2],
									aConnected,
									bConnected,
									passages[0],
									passages[1],
									boundaries[0],
									boundaries[1],
									gapComponent[2],
									passages[3],
									passages[4],
									gates[0],
									gates[1],
									gapComponentOff,
									gates[2],
									aShared,
									eShared,
									northShared,
									southShared,
									gapStarts,
									aLeft,
									eRight,
									northHeight,
									southHeight,
									At(
										gapTrapped,
										l,
										r,
										b,
										t,
										f.TermAs[Set[Fun[Nat, Real]]]("«openRect»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«coordBox»(⟦l, r⟧, ⟦b, t⟧)"),
										A,
										B,
										f.TermAs[Set[Fun[Nat, Real]]]("«northPassage»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«southGap»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«lowerBoundary»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«upperBoundary»"),
										f.TermAs[Set[Fun[Nat, Real]]]("«gapComponent»"),
										a,
										e,
										f.TermAs[Fun[Nat, Real]]("«northPoint»"),
										f.TermAs[Fun[Nat, Real]]("«southPoint»"),
										gapPoint)),
							)
						}),
					)
					exteriorOff := arg.Have(
						"The exterior of the rectangle lies off the curve",
						"«rectExterior» ⊆ «arcComplement»",
						BySets(arcsInRect),
					)
					exterior := arg.Conjuncts(
						arg.Have(
							"The exterior of the rectangle is path connected, so it lies in the "+
								"path component of (d, b - 1); so do the two tails, which reach it",
							"«rectExterior» ⊆ «exteriorComponent» ∧ "+
								"«upperTail» ⊆ «exteriorComponent» ∧ "+
								"«lowerTail» ⊆ «exteriorComponent»",
							Derive(func(f *Argument) {
								outerSouth := f.TermAs[Fun[Nat, Real]]("«outerSouth»")
								outerNorth := f.TermAs[Fun[Nat, Real]]("«outerNorth»")
								exteriorSet := f.TermAs[Set[Fun[Nat, Real]]]("«rectExterior»")
								outerSouthOff := f.Have(
									"(d, b - 1) lies off the curve",
									"«outerSouth» ∈ «arcComplement»",
									By(tails[7], exteriorOff, set_basic.SubsetDef),
								)
								southInComponent := f.Have(
									"so it lies in its own component",
									"«outerSouth» ∈ «exteriorComponent»",
									By(outerSouthOff, componentFacts.At(outerSouth)),
								)
								exteriorInComponent := f.Have(
									"The exterior of the rectangle, path connected, lies in the component of (d, b - 1)",
									"«rectExterior» ⊆ «exteriorComponent»",
									By(
										exteriorOff,
										RectangleExteriorPathConnected.At(l, r, b, t),
										tails[7],
										southInComponent,
										At(componentAbsorbs, complement, exteriorSet, outerSouth, outerSouth)),
								)
								northInComponent := f.Have(
									"So does (d, t + 1)",
									"«outerNorth» ∈ «exteriorComponent»",
									By(tails[5], exteriorInComponent, set_basic.SubsetDef),
								)
								upperTailIn := f.Have(
									"so the upper tail, which reaches (d, t + 1), lies in that component",
									"«upperTail» ⊆ «exteriorComponent»",
									By(
										tails[2],
										tails[0],
										tails[4],
										northInComponent,
										At(
											componentAbsorbs,
											complement,
											f.TermAs[Set[Fun[Nat, Real]]]("«upperTail»"),
											outerSouth,
											outerNorth)),
								)
								lowerTailIn := f.Have(
									"and so does the lower tail, which reaches (d, b - 1)",
									"«lowerTail» ⊆ «exteriorComponent»",
									By(
										tails[3],
										tails[1],
										tails[6],
										southInComponent,
										At(
											componentAbsorbs,
											complement,
											f.TermAs[Set[Fun[Nat, Real]]]("«lowerTail»"),
											outerSouth,
											outerSouth)),
								)
								f.Show(
									"the exterior and both tails lie in the component of (d, b - 1)",
									By(exteriorInComponent, upperTailIn, lowerTailIn),
								)
							}),
						),
						"the exterior lies in the component of (d, b - 1)",
						"so does the upper tail",
						"so does the lower tail")
					P, crossingFacts := arg.ObtainAs[Set[Fun[Nat, Real]]](
						"The trace P of a path along the barrier route through M, A, "+
							"m, p, B and q joins the top to the bottom and avoids a and e",
						"∃P:set(num → real). "+
							"    path_connected_in(euclidean_topology(2), P) ∧ "+
							"    compact_in(euclidean_topology(2), P) ∧ "+
							"    P ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧) ∧ "+
							"    P ⊆ «curveArcs» ∪ «gapInterior» ∪ «upperTail» ∪ «lowerTail» ∧ "+
							"    a ∉ P ∧ "+
							"    e ∉ P ∧ "+
							"    «northPoint» ∈ P ∧ "+
							"    «southPoint» ∈ P ∧ "+
							"    «northPoint»(1) = t ∧ "+
							"    «southPoint»(1) = b",
						By(
							lBelowD,
							dBelowR,
							aLeft,
							eRight,
							midline[3],
							arcsInRect,
							insideAConnected,
							insideBConnected,
							inner[0],
							inner[1],
							inner[2],
							inner[3],
							At(barrierRoute, l, r, b, t, d, A, B, a, e, M, m, p, q)),
						Named("P"),
					)
					crossing := arg.Conjuncts(
						crossingFacts,
						"P is path connected",
						"P is compact",
						"P lies in the rectangle",
						"P lies on the curve, in the open gap, or in the tails",
						"a is not on P",
						"e is not on P",
						"the top point of the midline lies on P",
						"the bottom point of the midline lies on P",
						"the top point is at height t",
						"the bottom point is at height b")
					covered := arg.Have(
						"P lies on the curve, in the gap component, or in the exterior component",
						"P ⊆ «curveArcs» ∪ «gapComponent» ∪ «exteriorComponent»",
						By(
							crossing[3],
							gapInteriorInComponent,
							exterior[1],
							exterior[2],
							At(
								coverUnion,
								curve,
								gapInterior,
								arg.TermAs[Set[Fun[Nat, Real]]]("«upperTail»"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«lowerTail»"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«gapComponent»"),
								arg.TermAs[Set[Fun[Nat, Real]]]("«exteriorComponent»"),
								P)),
					)
					closedBarrier := arg.Have(
						"P, compact, is closed in the plane",
						"closed_in(euclidean_topology(2), P)",
						By(crossing[1], euclidean_topology.CompactIffClosedBounded.At(arg.TermAs[Nat]("2"), P)),
					)
					arg.Show(
						"Take the gap point, (d, b - 1), the top and the bottom points of the midline, and P",
						Witness(gapPoint),
						Witness(arg.TermAs[Fun[Nat, Real]]("«outerSouth»")),
						Witness(arg.TermAs[Fun[Nat, Real]]("«northPoint»")),
						Witness(arg.TermAs[Fun[Nat, Real]]("«southPoint»")),
						Witness(P),
						By(
							gapOff,
							tails[7],
							gapComponentInRect,
							exterior[0],
							closedBarrier,
							crossing[0],
							crossing[2],
							covered,
							crossing[4],
							crossing[5],
							crossing[6],
							crossing[7],
							crossing[8],
							crossing[9]),
					)
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					l, r, b, t, h *Expr[Real],
					C, A, B *Expr[Set[Fun[Nat, Real]]],
					a, e *Arrow[Nat, Real],
					lBelowR, curveInRect, bBelowH, hBelowT, curveHeights, aLeft, eRight, aHeight, eHeight, arcsCover, arcsMeet, aArc, bArc, insideAConnected, insideBConnected Fact,
				) {
					two := arg.TermAs[Nat]("2")
					plane := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2)")
					d, dDef := arg.LetAs[Real]("d", "(l + r) / &2")
					midline := arg.Conjuncts(
						arg.Have(
							"the midline x = d lies strictly between the vertical sides",
							"l < d ∧ d < r",
							ByArith(dDef, lBelowR)),
						"d lies right of l",
						"d lies left of r")
					lBelowD, dBelowR := midline[0], midline[1]
					arcsInPlane := arg.Conjuncts(
						arg.Have(
							"the arcs lie on the curve, which lies in the rectangle and so in the plane",
							"A ⊆ ⋃euclidean_topology(2) ∧ B ⊆ ⋃euclidean_topology(2)",
							Simp(Fwd(euclidean_topology.EuclideanSpace)),
							BySets(arcsCover, curveInRect)),
						"A lies in the plane",
						"B lies in the plane")
					aParts := arg.Conjuncts(
						GroupPremises(aArc, arcsInPlane[0], path_connected.ArcCompactPathConnected.At(plane, A)),
						"A, an arc, is compact",
						"and path connected")
					bParts := arg.Conjuncts(
						GroupPremises(bArc, arcsInPlane[1], path_connected.ArcCompactPathConnected.At(plane, B)),
						"B, an arc, is compact",
						"and path connected")
					curveCompact := arg.Have(
						"the curve, the union of the two arcs, is compact",
						"compact_in(euclidean_topology(2), C)",
						By(Normalized, arcsCover, aParts[0], bParts[0], compact.CompactUnion.At(plane, A, B)))
					curveClosed := arg.Have(
						"so it is closed",
						"closed_in(euclidean_topology(2), C)",
						By(curveCompact, euclidean_topology.CompactIffClosedBounded.At(two, C)))
					complementOpen := arg.Have(
						"and the plane less the curve is open",
						"«curveComplement» ∈ euclidean_topology(2)",
						By(curveClosed, topological_space.ClosedInDef.At(plane, C), EuclideanPlanePoints))
					aOnCurve := arg.Have(
						"A lies on the curve",
						"A ⊆ C",
						BySets(arcsCover))
					aInRect := arg.Have(
						"A lies in the rectangle",
						"A ⊆ «coordBox»(⟦l, r⟧, ⟦b, t⟧)",
						BySets(arcsCover, curveInRect))
					ends := arg.Conjuncts(
						arg.Have(
							"a and e lie on A",
							"a ∈ A ∧ e ∈ A",
							BySets(arcsMeet)),
						"a lies on A",
						"e lies on A")
					bBelowT := arg.Have(
						"b lies below t",
						"b < t",
						ByArith(bBelowH, hBelowT))
					M, highest := arg.ObtainAs[Fun[Nat, Real]](
						"A joins the sides, so the compact curve has a highest point M on the midline",
						"∃M:(num → real). "+
							"    M ∈ C ∩ «lowerSlice»(t) ∧ (∀x:(num → real). x ∈ C ∩ «lowerSlice»(t) ⇒ x(1) ≤ M(1))",
						By(
							lBelowD,
							dBelowR,
							bBelowT,
							curveCompact,
							aOnCurve,
							aInRect,
							aParts[1],
							ends[0],
							ends[1],
							aLeft,
							eRight,
							At(highestPoint, l, r, b, t, d, C, A, a, e)),
						Named("M"),
					)
					peak := arg.Conjuncts(
						highest,
						"M is a curve point on the midline",
						"no curve point on the midline lies higher than M")
					arg.Cases(arg.Term("M ∈ A"))
					arg.When(
						"M lies in A: the oriented case for A and B",
						func(c *Argument, inA Fact) {
							peakOnA := c.Have(
								"M is a point of A on the midline",
								"M ∈ A ∩ «lowerSlice»(t)",
								BySets(peak[0], inA),
							)
							c.Show(
								"The oriented case at A and B",
								By(
									lBelowD,
									dBelowR,
									bBelowH,
									hBelowT,
									arcsCover,
									curveInRect,
									aParts[0],
									bParts[0],
									aParts[1],
									bParts[1],
									insideAConnected,
									insideBConnected,
									arcsMeet,
									aLeft,
									eRight,
									aHeight,
									eHeight,
									peakOnA,
									peak[1],
									curveHeights,
									complementOpen,
									At(orientedCase, l, r, b, t, h, d, C, A, B, a, e, M)),
							)
						})
					arg.Otherwise(
						"M lies in B: the oriented case with A and B exchanged",
						func(c *Argument, notInA Fact) {
							peakOnB := c.Have(
								"M is a point of B on the midline",
								"M ∈ B ∩ «lowerSlice»(t)",
								BySets(peak[0], notInA, arcsCover),
							)
							endsMeet := c.Have(
								"B meets A at the arc ends",
								"B ∩ A = «arcEnds»",
								By(Normalized, arcsMeet, set_algebra.InterComm.At(B, A)),
							)
							c.Show(
								"The oriented case at B and A, the curve being B ∪ A",
								By(
									lBelowD,
									dBelowR,
									bBelowH,
									hBelowT,
									arcsCover,
									set_algebra.UnionComm.At(A, B),
									curveInRect,
									bParts[0],
									aParts[0],
									bParts[1],
									aParts[1],
									insideBConnected,
									insideAConnected,
									endsMeet,
									aLeft,
									eRight,
									aHeight,
									eHeight,
									peakOnB,
									peak[1],
									curveHeights,
									complementOpen,
									At(orientedCase, l, r, b, t, h, d, C, B, A, a, e, M)),
							)
						})
				})
		}),
})}
