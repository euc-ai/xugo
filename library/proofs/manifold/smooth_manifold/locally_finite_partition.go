// Locally finite smooth partitions of unity. A cover of a manifold by open
// sets, not empty, has a countable one subordinate to it: a sequence of bumps
// whose open plateaus cover the manifold, telescoped into weights. A countable
// partition regroups into one indexed by the members of the cover, and the two
// together give every open cover a partition of unity indexed by its members.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SubordinateBumpSequence — an open cover of a manifold, not empty, has a
// sequence of smooth bumps subordinate to it, each one on an open plateau,
// the plateaus covering the manifold. About each point a bump inside a member
// of the cover holding it (PointBump) is one on an open set, so the
// plateaus of the bumps subordinate to the cover are an open cover; the
// manifold being second countable, countably many of them cover it, and the
// empty plateau, of a bump inside any member, pads them to a sequence.
var SubordinateBumpSequence = subordinateBumpSequenceThm{family.Add(registry.ProofEntry{
	Name: "SubordinateBumpSequence",
	Key:  "prop_cfc5006736f2e8f2",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀C:set(set(A)).",
		Hypotheses: []string{"C ⊆ M.topology", "⋃M.topology ⊆ ⋃C", "¬(C = ∅)"},
		Conclusion: "∃b:(num → A → real). ∃V:(num → set(A)). " +
			"    (∀k:num. «bump»(b(k)) ∧ V(k) ∈ M.topology ∧ (∀x:A. x ∈ V(k) ⇒ b(k, x) = &1)) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ ∃k:num. x ∈ V(k))",
	},
		func(a *Argument, manifold Fact, C *Expr[Set[Set[A]]], inTopology, covers, nonempty Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := SmoothManifoldTopology.Read(manifold)
			W, plateaus := a.LetAs[Set[Set[A]]](
				"W",
				"{V:set(A) | V ∈ M.topology ∧ ∃f:(A → real). «bump»(f) ∧ (∀x:A. x ∈ V ⇒ f(x) = &1)}")
			U0, inC := a.ObtainAs[Set[A]](
				"C has a member U₀",
				"∃U:set(A). U ∈ C",
				By(nonempty, set_basic.MemberNotEmpty.At(C)),
				Named("U₀"))
			open0 := a.Have(
				"U₀ is open",
				"U₀ ∈ M.topology",
				BySets(inC, inTopology))
			_, bump0 := a.UnpackAs[Fun[A, Real]](
				GroupPremises(
					manifold,
					compact.EmptyCompact.At(T),
					open0,
					set_order.EmptySubset.At(U0),
					FunctionBump.At(M, a.TermAs[Set[A]]("∅"), U0)),
				"f₀")
			emptyPlateau := a.Have(
				"∅ is a plateau, of the bump f₀",
				"∅ ∈ W",
				plateaus.Rw(),
				By(bump0, inC, set_basic.NotInEmpty, topological_space.EmptyOpen.Read(topology)))
			everyPoint := a.Have(
				"every point x of the manifold lies on a plateau, of a bump about x inside a member of C holding x",
				"∀x:A. x ∈ ⋃M.topology ⇒ ∃V:set(A). V ∈ W ∧ x ∈ V",
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					inSpace := c.Assume()
					U, around := c.ObtainAs[Set[A]](
						"x lies in a member U of C",
						"∃U:set(A). U ∈ C ∧ x ∈ U",
						BySets(inSpace, covers))
					open := c.Have(
						"U is open",
						"U ∈ M.topology",
						BySets(around, inTopology))
					_, bump := c.UnpackAs[Fun[A, Real]](
						GroupPremises(manifold, open, around, PointBump.At(M, U, x)),
						"g")
					ofBump := c.Conjuncts(
						bump,
						"g is smooth",
						"its support is compact",
						"and lies in U",
						"its values lie in [0, 1]",
						"it is one on an open set holding x")
					O, plateau := c.UnpackAs[Set[A]](ofBump[4], "O")
					c.Take(O)
					c.Show(
						"O is the plateau of g, and holds x",
						plateaus.Rw(),
						By(bump, around, plateau))
				}))
			openCover := a.Have(
				"the plateaus are open sets covering the manifold",
				"W ⊆ M.topology ∧ ⋃M.topology ⊆ ⋃W",
				BySets(everyPoint, plateaus))
			lindelof := a.Have(
				"the second countable manifold is Lindelöf",
				"lindelof_space(M.topology)",
				By(SmoothManifoldSecondCountable.Read(manifold), countability.SecondCountableImpLindelof))
			subcover := a.Unfolded(lindelof, countability.LindelofSpaceDef)
			d, countably := a.ObtainAs[Set[Set[A]]](
				"countably many plateaus d cover the manifold",
				"∃d:set(set(A)). d ⊆ W ∧ countable(d) ∧ ⋃M.topology ⊆ ⋃d",
				By(subcover.At(W), openCover))
			ofD := a.Conjuncts(
				countably,
				"d consists of plateaus",
				"d is countable",
				"d covers the manifold")
			_, runs := a.ObtainAs[Fun[Nat, Set[A]]](
				"a sequence e runs through d",
				"∃e:(num → set(A)). d ⊆ image(e, 𝕌)",
				By(ofD[1], cardinal.CountableCover.At(d)))
			V, sequence := a.ObtainAs[Fun[Nat, Set[A]]](
				"the members of d, with ∅ where e leaves d, are a sequence of plateaus V(k) covering the manifold",
				"∃V:(num → set(A)). (∀k:num. V(k) ∈ W) ∧ (∀x:A. x ∈ ⋃M.topology ⇒ ∃k:num. x ∈ V(k))",
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Fun[Nat, Set[A]]]("λk:num. COND(e(k) ∈ d, e(k), ∅)"))
					c.Show(
						"e(k) where it lies in d, and the plateau ∅ elsewhere",
						BySets(emptyPlateau, runs, ofD[0], ofD[2]))
				}))
			ofV := a.Conjuncts(
				sequence,
				"each V(k) is a plateau",
				"the V(k) cover the manifold")
			onEach := a.Have(
				"on each V(k) some bump subordinate to C is one",
				"∀k:num. ∃f:(A → real). «bump»(f) ∧ (∀x:A. x ∈ V(k) ⇒ f(x) = &1)",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					c.Show(
						"V(k) is a plateau",
						By(c.Simplified(ofV[0].At(k), Fwd(plateaus))))
				}))
			b, chosen := a.ObtainAs[Fun2[Nat, A, Real]](
				"choose such a bump b(k) for every k",
				"∃b:(num → A → real). ∀k:num. «bump»(b(k)) ∧ (∀x:A. x ∈ V(k) ⇒ b(k, x) = &1)",
				By(onEach))
			a.Take(b)
			a.Take(V)
			a.Show(
				"the bumps b(k), one on the open plateaus V(k), which cover the manifold",
				By(chosen, ofV[0], ofV[1], openCover, set_basic.SubsetDef))
		}),
})}

// CountableSmoothPartition — a cover of a manifold by open sets, not empty,
// has a countable smooth partition of unity subordinate to it, locally
// finite. Take a sequence of bumps b(k) subordinate to the cover, one on
// open plateaus V(k) covering the manifold (SubordinateBumpSequence), and
// weight b(k) by the product P(k) of the complements 1 − b(i), i < k
// (FunctionTelescopingProduct). The weights below N sum to 1 − P(N), and
// P(N) vanishes on V(l) once l < N; so on V(l) the weights past l vanish, and
// at a point of V(l) the sum below any N past which the weights vanish there
// is the sum below N + l + 1, which is one.
var CountableSmoothPartition = countableSmoothPartitionThm{family.Add(registry.ProofEntry{
	Name: "CountableSmoothPartition",
	Key:  "prop_7495579c1e54cf52",
	Reading: "The weights are indexed by num, each with a compact support in some member of " +
		"C; on a neighbourhood of each point all weights past an index N vanish, and the sum up " +
		"to any such N is one. C must be nonempty, since every weight, the zero weights included, " +
		"names a member; a compact manifold may need only finitely many weights, the rest zero.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀C:set(set(A)).",
		Hypotheses: []string{"C ⊆ M.topology", "⋃M.topology ⊆ ⋃C", "¬(C = ∅)"},
		Conclusion: "∃ψ:(num → A → real). " +
			"    (∀k:num. " +
			"        smooth_manifold_function(M, ψ(k)) ∧ " +
			"        (∀x:A. &0 ≤ ψ(k, x)) ∧ " +
			"        compact_in(M.topology, function_support(M.topology, &0, ψ(k))) ∧ " +
			"        (∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, ψ(k)) ⊆ U)) ∧ " +
			"    (∀x:A. " +
			"        x ∈ ⋃M.topology ⇒ " +
			"        (∃O:set(A). ∃N:num. " +
			"            O ∈ M.topology ∧ x ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ ψ(k, y) = &0))) ∧ " +
			"    (∀x:A. ∀N:num. x ∈ ⋃M.topology ∧ (∀k:num. N ≤ k ⇒ ψ(k, x) = &0) ⇒ Σ_{k<N} ψ(k, x) = &1)",
	},
		func(a *Argument, manifold Fact, C *Expr[Set[Set[A]]], inTopology, covers, nonempty Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			topology := SmoothManifoldTopology.Read(manifold)
			b, _, sequence := a.Unpack2As[Fun2[Nat, A, Real], Fun[Nat, Set[A]]](
				GroupPremises(manifold, inTopology, covers, nonempty, SubordinateBumpSequence.At(M, C)),
				"b",
				"V")
			ofSequence := a.Conjuncts(
				sequence,
				"each b(k) is a bump subordinate to C, one on the open plateau V(k)",
				"the plateaus V(k) cover the manifold")
			bumps, covered := ofSequence[0], ofSequence[1]
			_, product := a.LetAs[Fun2[Nat, A, Real]]("P", "λj:num. λx:A. Π_{i<j} (&1 - b(i, x))")
			telescoping := a.Have(
				"at each N the products P(j) of the complements 1 − b(i), i < j, telescope",
				"∀N:num. "+
					"    (∀j:num. j < N ⇒ smooth_manifold_function(M, λx:A. b(j, x) * P(j, x))) ∧ "+
					"    (∀j:num. ∀x:A. j ≤ N ⇒ &0 ≤ P(j, x)) ∧ "+
					"    (∀x:A. Σ_{j<N} b(j, x) * P(j, x) = &1 - P(N, x)) ∧ "+
					"    (∀m:num. ∀x:A. m < N ∧ b(m, x) = &1 ⇒ P(N, x) = &0)",
				Derive(func(c *Argument) {
					N := c.FixAs[Nat]("N")
					c.Show(
						"the bumps b(i) are smooth with values in [0, 1]",
						product.Rw(),
						By(manifold, bumps, FunctionTelescopingProduct.At(M, N, b)))
				}))
			vanish := a.Have(
				"P(k) vanishes on V(l) once l < k",
				"∀l k:num. ∀y:A. y ∈ V(l) ∧ l < k ⇒ P(k, y) = &0",
				Derive(func(c *Argument) {
					l := c.FixAs[Nat]("l")
					k := c.FixAs[Nat]("k")
					c.FixAs[A]("y")
					past := c.Assume()
					c.Show(
						"b(l) is one on V(l), so the factor 1 − b(l, y) of P(k, y) is zero",
						By(telescoping.At(k), bumps.At(l), past))
				}))
			weights := a.Have(
				"each weight b(k)·P(k) is smooth and nonnegative, with compact support inside a member of C",
				"∀k:num. "+
					"    smooth_manifold_function(M, λx:A. b(k, x) * P(k, x)) ∧ "+
					"    (∀x:A. &0 ≤ b(k, x) * P(k, x)) ∧ "+
					"    compact_in(M.topology, function_support(M.topology, &0, λx:A. b(k, x) * P(k, x))) ∧ "+
					"    (∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, λx:A. b(k, x) * P(k, x)) ⊆ U)",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					zero := c.TermAs[Real]("&0")
					weight := c.TermAs[Fun[A, Real]]("λx:A. b(k, x) * P(k, x)")
					support := c.TermAs[Set[A]]("function_support(M.topology, &0, b(k))")
					smooth := c.Have(
						"b(k)·P(k) is smooth, being the k-th term of the telescoping at k + 1",
						"smooth_manifold_function(M, λx:A. b(k, x) * P(k, x))",
						By(telescoping.At(c.TermAs[Nat]("suc(k)")), nat_order.LessThanSucClause.At(k, k)))
					nonnegative := c.Have(
						"b(k)·P(k) is nonnegative, as both factors are",
						"∀x:A. &0 ≤ b(k, x) * P(k, x)",
						Derive(func(d *Argument) {
							d.FixAs[A]("x")
							signs := d.Have(
								"b(k) and P(k) are nonnegative at x",
								"&0 ≤ b(k, x) ∧ &0 ≤ P(k, x)",
								By(bumps.At(k), telescoping.At(k), nat_order.LessEqRefl.At(k)))
							d.Show(
								"so is their product",
								ByArith(signs))
						}))
					inside := c.Have(
						"the support of b(k)·P(k) lies in that of b(k)",
						"function_support(M.topology, &0, λx:A. b(k, x) * P(k, x)) ⊆ "+
							"function_support(M.topology, &0, b(k))",
						BySets(
							real_ring.MulRightZero,
							real_ring.MulLeftZero,
							function_support.SupportProduct.At(
								T,
								zero,
								zero,
								zero,
								c.TermAs[Fun[A, Real]]("b(k)"),
								c.TermAs[Fun[A, Real]]("P(k)"),
								c.TermAs[Fun2[Real, Real, Real]]("λu:real. λv:real. u * v"))))
					compactWeight := c.Have(
						"a closed set inside the compact support of b(k), the support of b(k)·P(k) is compact",
						"compact_in(M.topology, function_support(M.topology, &0, λx:A. b(k, x) * P(k, x)))",
						By(
							bumps.At(k),
							inside,
							topology,
							function_support.SupportInsideCompact.At(T, zero, weight, support)))
					c.Show(
						"and the support lies in the member of C holding that of b(k)",
						BySets(smooth, nonnegative, compactWeight, bumps.At(k), inside))
				}))
			local := a.Have(
				"about each point of the manifold lies an open set on which the weights past some index vanish",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ ⋃M.topology"},
					Conclusion: "∃O:set(A). ∃N:num. " +
						"    O ∈ M.topology ∧ x ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ b(k, y) * P(k, y) = &0)",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					inSpace := c.Assume()
					l, onPlateau := c.ObtainAs[Nat](
						"x lies on some plateau V(l)",
						"∃l:num. x ∈ V(l)",
						By(covered.At(x), inSpace))
					c.Take(c.TermAs[Set[A]]("V(l)"))
					c.Take(c.TermAs[Nat]("l + 1"))
					beyond := c.Have(
						"on V(l) the weights past l vanish, P vanishing there",
						"∀y:A. ∀k:num. y ∈ V(l) ∧ l + 1 ≤ k ⇒ b(k, y) * P(k, y) = &0",
						Derive(func(d *Argument) {
							y := d.FixAs[A]("y")
							k := d.FixAs[Nat]("k")
							past := d.Assume()
							d.Show(
								"l < k, so P(k, y) = 0",
								ByArith(vanish.At(l, k, y), past))
						}))
					c.Show(
						"so the open plateau V(l), holding x, and l + 1 serve",
						By(beyond, onPlateau, bumps.At(l)))
				}))
			total := a.Have(
				"at a point where the weights vanish from N on, those below N sum to one",
				Statement{
					Binders:    "∀x:A. ∀N:num.",
					Hypotheses: []string{"x ∈ ⋃M.topology", "∀k:num. N ≤ k ⇒ b(k, x) * P(k, x) = &0"},
					Conclusion: "Σ_{k<N} b(k, x) * P(k, x) = &1",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[A]("x")
					c.FixAs[Nat]("N")
					given := c.Conjuncts(
						c.Assume(),
						"x lies in the manifold",
						"the weights vanish at x from N on")
					l, onPlateau := c.ObtainAs[Nat](
						"x lies on some plateau V(l)",
						"∃l:num. x ∈ V(l)",
						By(covered.At(x), given[0]))
					far := c.TermAs[Nat]("N + l + 1")
					ranges := c.Have(
						"the indices below N lie below N + l + 1",
						"{i:num | i < N} ⊆ {i:num | i < N + l + 1}",
						Simp(Fwd(set_basic.SubsetDef)),
						ByArith())
					between := c.Have(
						"the weights at the indices from N to N + l vanish at x",
						"∀k:num. k ∈ {i:num | i < N + l + 1} ∧ k ∉ {i:num | i < N} ⇒ b(k, x) * P(k, x) = &0",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							outside := d.Assume()
							d.Show(
								"k is at least N",
								ByArith(given[1].At(k), outside))
						}))
					below := c.BigOpAs[Nat, Real]("Σ_{k<N} b(k, x) * P(k, x)")
					extend := c.Have(
						"so the sum below N is the sum below N + l + 1",
						"Σ_{k<N} b(k, x) * P(k, x) = Σ_{k<N + l + 1} b(k, x) * P(k, x)",
						By(
							ranges,
							between,
							real_sum.Superset.At(
								below.Range(),
								c.BigOpAs[Nat, Real]("Σ_{k<N + l + 1} b(k, x) * P(k, x)").Range(),
								below.Summand())))
					c.Show(
						"which telescopes to 1 − P(N + l + 1, x) = 1, as l < N + l + 1",
						ByArith(extend, telescoping.At(far), vanish.At(l, far, x), onPlateau))
				}))
			a.Take(a.TermAs[Fun2[Nat, A, Real]]("λk:num. λx:A. b(k, x) * P(k, x)"))
			a.Show(
				"the weights b(k)·P(k) are a countable partition of unity, locally finite and subordinate to C",
				By(weights, local, total))
		}),
})}

// MemberIndexedPartition — countably many smooth nonnegative weights, each
// supported in a member of the open cover C, all but finitely many vanishing
// near each point and summing to one there, regroup into a locally finite
// partition of unity indexed by the members of C. Choose for each weight ψ(k)
// a member U(k) holding its support and let φ(V) be the sum of the weights U
// sends to V. That sum may run over infinitely many indices, but near a point
// only finitely many of its terms are not zero: where the weights stop at N,
// φ(V) is the finite sum over the k < N that U sends to V (real_sum.Superset),
// which decides its smoothness, its support and the members it meets. At the
// point the sum over the members regroups the sum of the ψ(k) below N, which
// is one.
var MemberIndexedPartition = memberIndexedPartitionThm{family.Add(registry.ProofEntry{
	Name: "MemberIndexedPartition",
	Key:  "prop_7e73afb53e8f570b",
	Reading: "The supports of the ψ(k) need not be compact; only their lying in members, the " +
		"local vanishing past an index and the sums are read. The new weights' supports are closed, " +
		"as every support is, and lie in their members. When C is empty no ψ meets the hypotheses.",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀C:set(set(A)). ∀ψ:(num → A → real).",
		Hypotheses: []string{
			"C ⊆ M.topology",
			"∀k:num. " +
				"    smooth_manifold_function(M, ψ(k)) ∧ " +
				"    (∀x:A. &0 ≤ ψ(k, x)) ∧ " +
				"    (∃U:set(A). U ∈ C ∧ function_support(M.topology, &0, ψ(k)) ⊆ U)",
			"∀x:A. " +
				"    x ∈ ⋃M.topology ⇒ " +
				"    (∃O:set(A). ∃N:num. O ∈ M.topology ∧ x ∈ O ∧ (∀y:A. ∀k:num. y ∈ O ∧ N ≤ k ⇒ ψ(k, y) = &0))",
			"∀x:A. ∀N:num. x ∈ ⋃M.topology ∧ (∀k:num. N ≤ k ⇒ ψ(k, x) = &0) ⇒ Σ_{k<N} ψ(k, x) = &1",
		},
		Conclusion: "∃φ:(set(A) → A → real). manifold_locally_finite_partition(M, C, φ)",
	}, func(
		a *Argument,
		manifold Fact,
		C *Expr[Set[Set[A]]],
		ψ *Arrow2[Nat, A, Real],
		cover, weights, vanishing, sums Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := SmoothManifoldTopology.Read(manifold)
		locus := a.Have(
			"where a function is not zero on the carrier lies in the carrier",
			"∀f:(A → real). {x:A | x ∈ ⋃M.topology ∧ f(x) ≠ &0} ⊆ ⋃M.topology",
			BySets())
		offCarrier := a.Have(
			"each weight, a smooth function, vanishes off the carrier",
			"∀k:num. ∀x:A. x ∉ ⋃M.topology ⇒ ψ(k, x) = &0",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.FixAs[A]("x")
				outside := b.Assume()
				b.Show(
					"smoothness asks the value zero off the carrier",
					By(outside, weights.At(k), SmoothFunctionVanishesOff))
			}))
		U, members := a.ObtainAs[Fun[Nat, Set[A]]](
			"choose for each weight ψ(k) a member U(k) of C holding its support",
			"∃U:(num → set(A)). ∀k:num. U(k) ∈ C ∧ function_support(M.topology, &0, ψ(k)) ⊆ U(k)",
			By(weights))
		φ, φDef := a.LetAs[Fun2[Set[A], A, Real]]("φ", "λV:set(A). λx:A. Σ_{k∈{k:num | U(k) = V}} ψ(k, x)")

		local := a.Have(
			"where the weights at y stop at N, φ(V, y) sums only the k < N that U sends to V",
			Statement{
				Binders:    "∀V:set(A). ∀y:A. ∀N:num.",
				Hypotheses: []string{"∀k:num. N ≤ k ⇒ ψ(k, y) = &0"},
				Conclusion: "φ(V, y) = Σ_{k∈{k:num | k < N ∧ U(k) = V}} ψ(k, y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				b.FixAs[A]("y")
				N := b.FixAs[Nat]("N")
				pastN := b.Assume()
				below := b.TermAs[Set[Nat]]("{k:num | k < N ∧ U(k) = V}")
				all := b.TermAs[Set[Nat]]("{k:num | U(k) = V}")
				inside := b.Have(
					"the k < N that U sends to V are among all it sends there",
					"{k:num | k < N ∧ U(k) = V} ⊆ {k:num | U(k) = V}",
					BySets())
				beyond := b.Have(
					"the others are at least N, where the weights at y vanish",
					"∀k:num. k ∈ {k:num | U(k) = V} ∧ k ∉ {k:num | k < N ∧ U(k) = V} ⇒ ψ(k, y) = &0",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						notBelow := c.Assume()
						c.Show(
							"k is not below N",
							By(Normalized, notBelow, pastN.At(k), nat_order.NotLessThan.At(k, N)))
					}))
				b.Do(φDef.Rw())
				b.Show(
					"so the sum over all of them is the sum over those below N",
					By(inside, beyond, real_sum.Superset.At(below, all, b.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, y)"))))
			}))
		carried := a.Have(
			"a member where φ is not zero at y, the weights at y stopping at N, is some U(k) with k < N",
			Statement{
				Binders:    "∀V:set(A). ∀y:A. ∀N:num.",
				Hypotheses: []string{"∀k:num. N ≤ k ⇒ ψ(k, y) = &0", "φ(V, y) ≠ &0"},
				Conclusion: "V ∈ image(U, {k:num | k < N})",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				y := b.FixAs[A]("y")
				N := b.FixAs[Nat]("N")
				given := b.Conjuncts(
					b.Assume(),
					"the weights at y stop at N",
					"φ(V, y) is not zero")
				pastN, notZero := given[0], given[1]
				notSent := b.SupposeNot()
				none := b.Have(
					"no k < N is sent to V, so the weights φ(V, y) sums are none",
					"∀k:num. k < N ∧ U(k) = V ⇒ ψ(k, y) = &0",
					BySets(notSent))
				b.Show(
					"and φ(V, y) would be an empty sum",
					By(
						none,
						notZero,
						local.At(V, y, N),
						pastN,
						real_sum.EqZero.At(
							b.TermAs[Set[Nat]]("{k:num | k < N ∧ U(k) = V}"),
							b.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, y)"))))
			}))

		nonneg := a.Have(
			"each φ(V) is nonnegative, a sum of nonnegative weights",
			"∀V:set(A). ∀x:A. &0 ≤ φ(V, x)",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				b.FixAs[A]("x")
				b.Do(φDef.Rw())
				b.Show(
					"every weight is nonnegative",
					By(
						weights,
						real_sum.Nonneg.At(
							b.TermAs[Set[Nat]]("{k:num | U(k) = V}"),
							b.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, x)"))))
			}))

		smooth := a.Have(
			"each φ(V) is smooth",
			"∀V:set(A). smooth_manifold_function(M, φ(V))",
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				summands := b.Have(
					"each summand λy. COND(U(k) = V, ψ(k, y), 0) is ψ(k) or the zero function, smooth either way",
					"∀k:num. smooth_manifold_function(M, λy:A. COND(U(k) = V, ψ(k, y), &0))",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						c.Cases(c.TermAs[Bool]("U(k) = V"))
						c.When(
							"where U sends k to V the summand is ψ(k)",
							func(d *Argument, sent Fact) {
								d.Show(
									"which is smooth",
									By(Normalized, sent, weights.At(k)))
							})
						c.Otherwise(
							"elsewhere it is the zero function",
							func(d *Argument, elsewhere Fact) {
								d.Show(
									"the normalized constant zero, which is smooth",
									By(
										Normalized,
										elsewhere,
										d.Simplified(
											GroupPremises(manifold, FunctionConstant.At(M, d.TermAs[Real]("&0"))),
											Fwd(functions.NormalizeOnDef))))
							})
					}))
				normalized := b.Have(
					"φ(V) vanishes off the carrier, as every weight does",
					"normalize_on(⋃M.topology, &0, φ(V)) = φ(V)",
					Unfold(functions.NormalizeOnDef),
					By(offCarrier, φDef, real_sum.EqZero))
				near := b.Have(
					"about each carrier point φ(V) is smooth on an open set",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ ⋃M.topology"},
						Conclusion: "∃O:set(A). " +
							"    O ∈ M.topology ∧ " +
							"    x ∈ O ∧ " +
							"    smooth_manifold_function(open_submanifold(M, O), normalize_on(O, &0, φ(V)))",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						inX := c.Assume()
						O, N, bounded := c.Unpack2As[Set[A], Nat](GroupPremises(inX, vanishing.At(x)), "O", "N")
						c.Take(O)
						partialSmooth := c.Have(
							"the partial sum below N is a finite sum of smooth functions",
							"smooth_manifold_function(M, λy:A. Σ_{k<N} COND(U(k) = V, ψ(k, y), &0))",
							By(
								manifold,
								summands,
								FunctionFiniteSum.At(
									M,
									N,
									c.TermAs[Fun2[Nat, A, Real]]("λk:num. λy:A. COND(U(k) = V, ψ(k, y), &0)"))))
						agree := c.Have(
							"on O, φ(V) is that partial sum",
							"normalize_on(O, &0, φ(V)) = normalize_on(O, &0, λy:A. Σ_{k<N} COND(U(k) = V, ψ(k, y), &0))",
							Simp(Fwd(functions.NormalizeOnEqIff)),
							Derive(func(d *Argument) {
								y := d.FixAs[A]("y")
								inO := d.Assume()
								d.Show(
									"the weights at y stop at N, and the k < N that U sends to V are those the summand keeps",
									By(
										inO,
										bounded,
										local.At(V, y, N),
										real_sum.Restrict.At(
											d.TermAs[Set[Nat]]("{k:num | k < N}"),
											d.TermAs[Set[Nat]]("λk:num. U(k) = V"),
											d.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, y)"))))
							}))
						c.Show(
							"so its restriction to O is smooth",
							By(
								bounded,
								agree,
								partialSmooth,
								FunctionRestrict.At(
									M,
									O,
									c.TermAs[Fun[A, Real]]("λy:A. Σ_{k<N} COND(U(k) = V, ψ(k, y), &0)"))))
					}))
				b.Show(
					"and a function smooth on an open set about every point is smooth",
					By(manifold, near, normalized, FunctionLocal.At(M, b.TermAs[Fun[A, Real]]("φ(V)"))))
			}))

		closurePoint := a.Have(
			"a point of the support of φ(V) is a carrier point "+
				"each open set about which meets where φ(V) is not zero",
			Statement{
				Binders:    "∀V:set(A). ∀z:A.",
				Hypotheses: []string{"z ∈ function_support(M.topology, &0, φ(V))"},
				Conclusion: "z ∈ ⋃M.topology ∧ " +
					"(∀u:set(A). u ∈ M.topology ∧ z ∈ u ⇒ ¬(u ∩ {y:A | y ∈ ⋃M.topology ∧ φ(V, y) ≠ &0} = ∅))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				z := b.FixAs[A]("z")
				inSupport := b.Assume()
				b.Show(
					"the support is the closure of that locus",
					By(
						b.Simplified(inSupport, Fwd(function_support.SupportDef)),
						topology,
						locus.At(b.TermAs[Fun[A, Real]]("φ(V)")),
						topological_space.ClosurePointwise.At(
							T,
							b.TermAs[Set[A]]("{y:A | y ∈ ⋃M.topology ∧ φ(V, y) ≠ &0}"),
							z)))
			}))
		supported := a.Have(
			"each φ(V) is supported in V",
			"∀V:set(A). function_support(M.topology, &0, φ(V)) ⊆ V",
			Derive(func(b *Argument) {
				V := b.FixAs[Set[A]]("V")
				b.Do(Simp(Fwd(set_basic.SubsetDef)))
				z := b.FixAs[A]("z")
				near := b.Conjuncts(
					GroupPremises(b.Assume(), closurePoint.At(V, z)),
					"z is a carrier point",
					"each open set about z meets where φ(V) is not zero")
				inCarrier, meets := near[0], near[1]
				outside := b.SupposeNot()
				O, N, bounded := b.Unpack2As[Set[A], Nat](GroupPremises(inCarrier, vanishing.At(z)), "O", "N")
				apart := b.Have(
					"for each k that U sends to V, z lies off the support of "+
						"ψ(k), so an open set about z misses where ψ(k) is not zero",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"U(k) = V"},
						Conclusion: "∃u:set(A). u ∈ M.topology ∧ z ∈ u ∧ u ∩ {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0} = ∅",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						sent := c.Assume()
						offSupport := c.Have(
							"z lies off the support of ψ(k), which lies in U(k), that is in V",
							"z ∉ function_support(M.topology, &0, ψ(k))",
							BySets(outside, sent, members.At(k)))
						c.Show(
							"and that support is the closure of where ψ(k) is not zero",
							By(
								c.Simplified(offSupport, Fwd(function_support.SupportDef)),
								inCarrier,
								topology,
								locus.At(c.TermAs[Fun[A, Real]]("ψ(k)")),
								topological_space.ClosurePointwise.At(
									T,
									c.TermAs[Set[A]]("{y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}"),
									z)))
					}))
				fibre := b.TermAs[Set[Nat]]("{k:num | k < N ∧ U(k) = V}")
				loci := b.TermAs[Set[Set[A]]](
					"image(λk:num. {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}, {k:num | k < N ∧ U(k) = V})")
				separated := b.Have(
					"each locus where some ψ(k), k < N, sent to V, is not zero is missed by an open set about z",
					Statement{
						Binders: "∀v:set(A).",
						Hypotheses: []string{
							"v ∈ image(λk:num. {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}, {k:num | k < N ∧ U(k) = V})",
						},
						Conclusion: "∃u:set(A). u ∈ M.topology ∧ z ∈ u ∧ u ∩ v = ∅",
					},
					Derive(func(c *Argument) {
						c.FixAs[Set[A]]("v")
						inLoci := c.Assume()
						k, from := c.ObtainAs[Nat](
							"v is the locus of some k < N that U sends to V",
							"∃k:num. v = {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0} ∧ k < N ∧ U(k) = V",
							By(inLoci, set_basic.InImage))
						c.Show(
							"an open set about z misses the locus of k, which U sends to V",
							By(from, apart.At(k)))
					}))
				finiteLoci := b.Have(
					"those loci are finitely many, one for each k < N that U sends to V",
					"finite(image(λk:num. {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}, {k:num | k < N ∧ U(k) = V}))",
					By(
						num_segment.FiniteBelowStrict.At(N),
						finite_set.FiniteRestrict.At(
							b.TermAs[Set[Nat]]("{k:num | k < N}"), b.TermAs[Set[Nat]]("λk:num. U(k) = V")),
						finite_set.FiniteImage.At(
							b.TermAs[Fun[Nat, Set[A]]]("λk:num. {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}"),
							fibre)))
				u, misses := b.ObtainAs[Set[A]](
					"so one open set u about z misses their union",
					"∃u:set(A). "+
						"    u ∈ M.topology ∧ "+
						"    z ∈ u ∧ "+
						"    u ∩ ⋃image(λk:num. {y:A | y ∈ ⋃M.topology ∧ ψ(k, y) ≠ &0}, {k:num | k < N ∧ U(k) = V}) = ∅",
					By(
						inCarrier,
						separated,
						finiteLoci,
						topology,
						topological_space.SeparatedFromFiniteUnion.At(T, z, loci)))
				y, witness := b.ObtainAs[A](
					"so O ∩ u holds a carrier point y where φ(V) is not zero",
					"∃y:A. y ∈ O ∧ y ∈ u ∧ y ∈ ⋃M.topology ∧ φ(V, y) ≠ &0",
					BySets(
						meets.At(b.TermAs[Set[A]]("O ∩ u")),
						bounded,
						misses,
						topology,
						topological_space.InterOpen.At(T, O, u)))
				none := b.Have(
					"the weights below N that U sends to V vanish at y, a point of u",
					"∀k:num. k < N ∧ U(k) = V ⇒ ψ(k, y) = &0",
					BySets(misses, witness))
				pastN := b.Have(
					"and the weights at y stop at N, y lying in O",
					"∀k:num. N ≤ k ⇒ ψ(k, y) = &0",
					By(bounded, witness))
				b.Show(
					"but then φ(V, y), which is not zero, is a sum of zeros",
					By(
						pastN,
						none,
						witness,
						local.At(V, y, N),
						real_sum.EqZero.At(fibre, b.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, y)"))))
			}))

		finitely := a.Have(
			"about each carrier point an open set meets the supports of only finitely many φ(V)",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ ⋃M.topology"},
				Conclusion: "∃O:set(A). " +
					"    O ∈ M.topology ∧ " +
					"    x ∈ O ∧ " +
					"    finite({V:set(A) | V ∈ C ∧ ¬(function_support(M.topology, &0, φ(V)) ∩ O = ∅)})",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inX := b.Assume()
				O, N, bounded := b.Unpack2As[Set[A], Nat](GroupPremises(inX, vanishing.At(x)), "O", "N")
				b.Take(O)
				below := b.TermAs[Set[Nat]]("{k:num | k < N}")
				among := b.Have(
					"a support meeting O is that of some U(k) with k < N",
					"{V:set(A) | V ∈ C ∧ ¬(function_support(M.topology, &0, φ(V)) ∩ O = ∅)} ⊆ "+
						"image(U, {k:num | k < N})",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(c *Argument) {
						V := c.FixAs[Set[A]]("V")
						meets := c.Assume()
						z, zIn := c.ObtainAs[A](
							"a point z of the support lies in O",
							"∃z:A. z ∈ function_support(M.topology, &0, φ(V)) ∧ z ∈ O",
							BySets(meets))
						near := c.Conjuncts(
							GroupPremises(zIn, closurePoint.At(V, z)),
							"z is a carrier point",
							"each open set about z meets where φ(V) is not zero")
						y, yIn := c.ObtainAs[A](
							"so O holds a carrier point y where φ(V) is not zero",
							"∃y:A. y ∈ O ∧ y ∈ ⋃M.topology ∧ φ(V, y) ≠ &0",
							BySets(near[1].At(O), bounded, zIn))
						c.Show(
							"so V is some U(k) with k < N",
							By(yIn, bounded, carried.At(V, y, N)))
					}))
				b.Show(
					"and those are finitely many",
					By(
						bounded,
						among,
						num_segment.FiniteBelowStrict.At(N),
						finite_set.FiniteImage.At(U, below),
						finite_set.FiniteSubset.At(
							b.TermAs[Set[Set[A]]]("{V:set(A) | V ∈ C ∧ ¬(function_support(M.topology, &0, φ(V)) ∩ O = ∅)}"),
							b.TermAs[Set[Set[A]]]("image(U, {k:num | k < N})"))))
			}))

		total := a.Have(
			"at each carrier point the weights of the members sum to one",
			"∀x:A. x ∈ ⋃M.topology ⇒ Σ_{V∈{V:set(A) | V ∈ C ∧ φ(V, x) ≠ &0}} φ(V, x) = &1",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inX := b.Assume()
				_, N, bounded := b.Unpack2As[Set[A], Nat](GroupPremises(inX, vanishing.At(x)), "O", "N")
				pastN := b.Have(
					"the weights at x stop at N",
					"∀k:num. N ≤ k ⇒ ψ(k, x) = &0",
					By(bounded))
				// The fibre is spelled with the doubled set-builder {k | k ∈ {k | k < N} ∧ U(k) = V},
				// the shape in which real_sum.Fibres states it.
				fibres := b.Have(
					"at x each φ(V) sums the weights of the k < N that U sends to V",
					"∀V:set(A). φ(V, x) = Σ_{k∈{k:num | k ∈ {k:num | k < N} ∧ U(k) = V}} ψ(k, x)",
					By(pastN, local))
				heard := b.Have(
					"the members where φ is not zero at x are among the U(k), k < N",
					"{V:set(A) | V ∈ C ∧ φ(V, x) ≠ &0} ⊆ image(U, {k:num | k < N})",
					BySets(pastN, carried))
				silent := b.Have(
					"the other U(k), k < N, are members where φ is zero at x",
					"∀V:set(A). V ∈ image(U, {k:num | k < N}) ∧ V ∉ {V:set(A) | V ∈ C ∧ φ(V, x) ≠ &0} ⇒ φ(V, x) = &0",
					BySets(members))
				below := b.TermAs[Set[Nat]]("{k:num | k < N}")
				b.Show(
					"regroup the weights below N by the members U sends them to",
					CalcEq(
						Leg(
							b.TermAs[Real]("Σ_{V∈image(U, {k:num | k < N})} φ(V, x)"),
							"summing over all the U(k), k < N, adds only zeros",
							By(
								heard,
								silent,
								real_sum.Superset.At(
									b.TermAs[Set[Set[A]]]("{V:set(A) | V ∈ C ∧ φ(V, x) ≠ &0}"),
									b.TermAs[Set[Set[A]]]("image(U, {k:num | k < N})"),
									b.TermAs[Fun[Set[A], Real]]("λV:set(A). φ(V, x)")))),
						Leg(
							b.TermAs[Real]("Σ_{k<N} ψ(k, x)"),
							"a sum over the members of the fibre sums is the sum of the weights below N",
							By(
								fibres,
								num_segment.FiniteBelowStrict.At(N),
								real_sum.Fibres.At(below, U, b.TermAs[Fun[Nat, Real]]("λk:num. ψ(k, x)")),
								real_sum.CongruenceEverywhere)),
						FinalLeg(
							"which is one, the weights at x stopping at N",
							By(inX, pastN, sums.At(x, N)))))
			}))

		a.Take(φ)
		a.Show(
			"φ is a locally finite smooth partition of unity indexed by the members of C",
			Unfold(LocallyFinitePartitionDef),
			By(manifold, cover, smooth, nonneg, supported, finitely, total))
	}),
})}

// LocallyFiniteSmoothPartition — an open cover of a manifold has a locally
// finite smooth partition of unity indexed by its members. For a cover that is
// not empty the countable partition (CountableSmoothPartition) regroups by
// members (MemberIndexedPartition). The empty cover covers a manifold with no
// points, and there the zero family is a partition: every clause of the
// definition speaks of a member of the cover or a point of the manifold.
var LocallyFiniteSmoothPartition = locallyFiniteSmoothPartitionThm{family.Add(registry.ProofEntry{
	Name: "LocallyFiniteSmoothPartition",
	Key:  "prop_5dba05457342d32e",
	Reading: "C may be empty, unlike in CountableSmoothPartition: the empty " +
		"cover covers only the empty manifold, where the zero family is a " +
		"partition. The weights' supports are closed in the manifold, not compact.",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀C:set(set(A)).",
		Hypotheses: []string{"C ⊆ M.topology", "⋃M.topology ⊆ ⋃C"},
		Conclusion: "∃φ:(set(A) → A → real). manifold_locally_finite_partition(M, C, φ)",
	},
		func(a *Argument, manifold Fact, C *Expr[Set[Set[A]]], inTopology, covers Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			a.Cases(a.Term("C = ∅"))
			a.When(
				"C is empty, so the manifold it covers has no points, and the zero family is a partition",
				func(c *Argument, empty Fact) {
					noMembers := c.Have(
						"C has no members",
						"∀U:set(A). U ∉ C",
						BySets(empty))
					noPoints := c.Have(
						"the manifold, covered by C, has no points",
						"∀x:A. x ∉ ⋃M.topology",
						BySets(noMembers, covers))
					c.Take(c.TermAs[Fun2[Set[A], A, Real]]("λU:set(A). λx:A. &0"))
					c.Show(
						"every clause of the definition speaks of a member of C or a point of the manifold",
						Unfold(LocallyFinitePartitionDef),
						By(Normalized, manifold, inTopology, noMembers, noPoints))
				})
			a.Otherwise(
				"C is not empty: its countable partition regroups by members",
				func(c *Argument, nonempty Fact) {
					ψ, weights := c.UnpackAs[Fun2[Nat, A, Real]](
						GroupPremises(manifold, inTopology, covers, nonempty, CountableSmoothPartition.At(M, C)),
						"ψ")
					c.Show(
						"collecting the ψ(k) by the members of C holding their supports",
						By(manifold, inTopology, weights, MemberIndexedPartition.At(M, C, ψ)))
				})
		}),
})}
