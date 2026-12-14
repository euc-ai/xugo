// Partitions of unity on an open submanifold. An open cover of an open set U
// of a manifold has a locally finite smooth partition of unity on the open
// submanifold U indexed by the cover, and such a partition is read in the
// manifold: near each point of U only finitely many weights are anywhere not
// zero, a weight vanishes near each point of U outside its member, and the
// weights not zero at a point of U sum to one there.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenSubmanifoldPartition — an open cover 𝒱 of an open set U of a manifold
// has a locally finite smooth partition of unity on the open submanifold U
// indexed by 𝒱: the members are open sets of the subspace U and cover it, so
// LocallyFiniteSmoothPartition applies there.
var OpenSubmanifoldPartition = openSubmanifoldPartitionThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldPartition",
	Key:  "prop_b42b0d46fed4885e",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒱:set(set(A)).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"𝒱 ⊆ M.topology",
			"⋃𝒱 = U",
		},
		Conclusion: "∃φ:(set(A) → A → real). " +
			"    manifold_locally_finite_partition(open_submanifold(M, U), 𝒱, φ)",
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		membersOpen, union Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := SmoothManifoldTopology.Read(manifold)
		openInU := a.Have(
			"the open sets of the subspace U are the open sets of M inside U",
			"∀O:set(A). O ∈ subtopology(M.topology, U) ⇔ O ∈ M.topology ∧ O ⊆ U",
			By(open, topological_space.OpenInOpenSubtopology.Read(topology)))
		inSubspace := a.Have(
			"the members are open sets of the subspace U",
			"𝒱 ⊆ subtopology(M.topology, U)",
			BySets(membersOpen, union, openInU))
		covers := a.Have(
			"they cover the subspace U",
			"⋃subtopology(M.topology, U) ⊆ ⋃𝒱",
			BySets(union, open, topological_space.SubtopologySpaceOfOpen.At(T, U)))
		a.Show(
			"the open submanifold U is a smooth manifold, whose open sets are those of the subspace",
			By(
				manifold,
				open,
				inSubspace,
				covers,
				OpenSubmanifold.At(M, U),
				OpenSubmanifoldDef.At(M, U),
				LocallyFiniteSmoothPartition.At(
					a.TermAs[ManifoldOps[A]]("open_submanifold(M, U)"), 𝒱)))
	}),
})}

// OpenSubmanifoldPartitionSupport — the weight of a member W of a locally
// finite partition of unity on an open submanifold U, read in the manifold:
// it is smooth on U, and its support, the closure in U of the points where it
// is not zero, lies in W and is closed in U, so U off the support is open in
// the manifold, U being open.
var OpenSubmanifoldPartitionSupport = openSubmanifoldPartitionSupportThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldPartitionSupport",
	Key:  "prop_e9a1a23ffcb30f58",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀U:set(A). " +
			"∀𝒱:set(set(A)). " +
			"∀φ:(set(A) → A → real). " +
			"∀W:set(A).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_locally_finite_partition(open_submanifold(M, U), 𝒱, φ)",
			"W ∈ 𝒱",
		},
		Conclusion: "smooth_manifold_function(open_submanifold(M, U), φ(W)) ∧ " +
			"«support» ⊆ W ∧ " +
			"U ∖ «support» ∈ M.topology ∧ " +
			"(∀x:A. x ∈ U ∧ φ(W, x) ≠ &0 ⇒ x ∈ «support»)",
		Abbrev: Abbrev{
			{Name: "support", Text: "function_support(subtopology(M.topology, U), &0, φ(W))"},
		},
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		φ *Arrow2[Set[A], A, Real],
		partition Fact,
		W *Expr[Set[A]],
		member Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := SmoothManifoldTopology.Read(manifold)
		subspace := a.Have(
			"the subspace U is a topology whose points are those of U",
			"is_topology(subtopology(M.topology, U)) ∧ ⋃subtopology(M.topology, U) = U",
			By(
				open,
				topological_space.SubtopologyTopology.Read(topology).At(U),
				topological_space.SubtopologySpaceOfOpen.At(T, U)))
		weights := a.Conjuncts(
			a.Unfolded(partition, LocallyFinitePartitionDef),
			"the open submanifold U is a smooth manifold",
			"the members are open sets of the open submanifold U",
			"each weight is smooth, not negative, with its support in its member",
			"near each point of U only finitely many supports occur",
			"the weights not zero at a point of U sum to one")
		weight := a.Conjuncts(
			GroupPremises(member, weights[2].At(W)),
			"the weight of W is smooth",
			"it is not negative",
			"its support lies in W")
		nonzero := a.Have(
			"a point of U where the weight is not zero lies in its support, the closure of such points",
			"∀x:A. x ∈ U ∧ φ(W, x) ≠ &0 ⇒ x ∈ «support»",
			Simp(Fwd(function_support.SupportDef)),
			By(
				subspace,
				topological_space.SubsetClosure.At(
					a.TermAs[Set[Set[A]]]("subtopology(M.topology, U)"),
					a.TermAs[Set[A]]("{x:A | x ∈ ⋃subtopology(M.topology, U) ∧ φ(W, x) ≠ &0}")),
				set_basic.SubsetDef))
		closed := a.Have(
			"the support is closed in U, a closure there",
			"closed_in(subtopology(M.topology, U), «support»)",
			Simp(Fwd(function_support.SupportDef)),
			By(subspace, topological_space.ClosureClosed, set_basic.SubsetDef))
		a.Show(
			"its complement in U is open in U, so open, U being open",
			By(
				weight[0],
				weight[2],
				nonzero,
				subspace,
				closed,
				open,
				topological_space.ClosedInDef,
				topological_space.OpenInOpenSubtopology.Read(topology)))
	}),
})}

// OpenSubmanifoldPartitionLocal — a locally finite partition of unity on an
// open submanifold U, read in the manifold: every point of U has an open
// neighbourhood inside U on which only finitely many of the weights are
// anywhere not zero, a weight vanishes near every point of U outside its
// member, and the weights not zero at a point of U sum to one there. The
// open sets of the open submanifold are the open sets of the manifold inside
// U; a weight not zero at a point holds the point in its support, which lies
// in its member and is closed in U (OpenSubmanifoldPartitionSupport), so a
// point of U outside the member has U off the support as its neighbourhood.
var OpenSubmanifoldPartitionLocal = openSubmanifoldPartitionLocalThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldPartitionLocal",
	Key:  "prop_adbf7d116b8c6da9",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U:set(A). ∀𝒱:set(set(A)). ∀φ:(set(A) → A → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_locally_finite_partition(open_submanifold(M, U), 𝒱, φ)",
		},
		Conclusion: "(∀x:A. " +
			"    x ∈ U ⇒ " +
			"    (∃O:set(A). " +
			"        O ∈ M.topology ∧ " +
			"        x ∈ O ∧ " +
			"        O ⊆ U ∧ " +
			"        finite({W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)}))) ∧ " +
			"(∀W:set(A). ∀x:A. " +
			"    W ∈ 𝒱 ∧ x ∈ U ⇒ " +
			"    x ∈ W ∨ (∃O:set(A). O ∈ M.topology ∧ x ∈ O ∧ O ⊆ U ∧ (∀y:A. y ∈ O ⇒ φ(W, y) = &0))) ∧ " +
			"(∀y:A. y ∈ U ⇒ Σ_{W∈{W:set(A) | W ∈ 𝒱 ∧ φ(W, y) ≠ &0}} φ(W, y) = &1)",
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		φ *Arrow2[Set[A], A, Real],
		partition Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		topology := SmoothManifoldTopology.Read(manifold)
		space := a.Have(
			"the points of the subspace U are the points of U",
			"⋃subtopology(M.topology, U) = U",
			By(open, topological_space.SubtopologySpaceOfOpen.At(T, U)))
		weights := a.Conjuncts(
			a.Simplified(a.Unfolded(partition, LocallyFinitePartitionDef), Fwd(OpenSubmanifoldDef), Fwd(space)),
			"the open submanifold U is a smooth manifold",
			"the members are open sets of the subspace U",
			"each weight is smooth, not negative, with its support in its member",
			"near each point of U only finitely many supports occur",
			"the weights not zero at a point of U sum to one")
		openInU := a.Have(
			"the open sets of the subspace U are the open sets of M inside U",
			"∀O:set(A). O ∈ subtopology(M.topology, U) ⇔ O ∈ M.topology ∧ O ⊆ U",
			By(open, topological_space.OpenInOpenSubtopology.Read(topology)))
		supports := a.Have(
			"the weight of a member is supported, closed in U, inside the "+
				"member, its support holding the points of U where it is not zero",
			Statement{
				Binders:    "∀W:set(A).",
				Hypotheses: []string{"W ∈ 𝒱"},
				Conclusion: "function_support(subtopology(M.topology, U), &0, φ(W)) ⊆ W ∧ " +
					"U ∖ function_support(subtopology(M.topology, U), &0, φ(W)) ∈ M.topology ∧ " +
					"(∀x:A. x ∈ U ∧ φ(W, x) ≠ &0 ⇒ x ∈ function_support(subtopology(M.topology, U), &0, φ(W)))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Set[A]]("W")
				member := b.Assume()
				b.Show(
					"by OpenSubmanifoldPartitionSupport",
					By(GroupPremises(
						manifold, open, partition, member, OpenSubmanifoldPartitionSupport.At(M, U, 𝒱, φ, W))))
			}))
		a.Show(
			"finitely many weights near each point, each vanishing "+
				"near the points outside its member, summing to one",
			SplitConjAll(
				Case(
					"a neighbourhood of x in U meeting finitely many supports "+
						"meets finitely many of the sets where the weights are not zero",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						inU := b.Assume()
						O, near := b.UnpackAs[Set[A]](
							GroupPremises(inU, weights[3].At(x)),
							"O")
						nearParts := b.Conjuncts(
							near,
							"O is open in the subspace U",
							"x lies in O",
							"finitely many supports meet O")
						openO := b.Conjuncts(
							b.Simplified(nearParts[0], Fwd(openInU)),
							"O is open",
							"O lies in U")
						among := b.Have(
							"a weight not zero somewhere on O has its support meeting O",
							"{W:set(A) | W ∈ 𝒱 ∧ (∃y:A. y ∈ O ∧ φ(W, y) ≠ &0)} ⊆ "+
								"{W:set(A) | W ∈ 𝒱 ∧ ¬(function_support(subtopology(M.topology, U), &0, φ(W)) ∩ O = ∅)}",
							BySets(openO[1], supports))
						b.Take(O)
						b.Show(
							"O is open, holds x, lies in U, and the weights not zero "+
								"somewhere on O are among those whose support meets O",
							SplitConjAll(
								Case(
									"O is open",
									By(openO[0])),
								Case(
									"x lies in O",
									By(nearParts[1])),
								Case(
									"O lies in U",
									By(openO[1])),
								Case(
									"a subset of a finite set is finite",
									By(nearParts[2], among, finite_set.FiniteSubset))))
					})),
				Case(
					"a point of U outside a member lies outside the support of its weight, "+
						"and U off that support is a neighbourhood where the weight vanishes",
					Derive(func(b *Argument) {
						W := b.FixAs[Set[A]]("W")
						b.FixAs[A]("x")
						given := b.Conjuncts(
							b.Assume(),
							"W is a member",
							"x lies in U")
						support := b.Conjuncts(
							GroupPremises(given[0], supports.At(W)),
							"the support of the weight of W lies in W",
							"U off the support is open",
							"a point of U where the weight is not zero lies in the support")
						b.Cases(b.Term("x ∈ function_support(subtopology(M.topology, U), &0, φ(W))"))
						b.When(
							"x lies in the support, which lies in W",
							func(c *Argument, inSupport Fact) {
								c.Show(
									"so x lies in W",
									Left(),
									BySets(inSupport, support[0]))
							})
						b.Otherwise(
							"x lies outside the support",
							func(c *Argument, outside Fact) {
								c.Show(
									"U off the support is open, holds x, and the weight vanishes there",
									Right(),
									Derive(func(d *Argument) {
										d.Take(d.Term("U ∖ function_support(subtopology(M.topology, U), &0, φ(W))"))
										d.Show(
											"it lies in U, and a point of U where the weight is not zero lies in the support",
											BySets(given[0], given[1], outside, support[1], support[2]))
									}))
							})
					})),
				Case(
					"the weights sum to one at every point of U",
					By(weights[4]))))
	}),
})}

// OpenSubmanifoldPartitionSum — the weights of a locally finite partition of
// unity on an open submanifold U, taken over any set of members holding every
// member whose weight is not zero at a point y of U, sum to one at y: the
// members added beside those weigh nothing there (real_sum.Superset), and the
// weights not zero at y sum to one (OpenSubmanifoldPartitionLocal).
var OpenSubmanifoldPartitionSum = openSubmanifoldPartitionSumThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldPartitionSum",
	Key:  "prop_a6faf55f61f739c2",
	Build: family.Theorem(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀U:set(A). " +
			"∀𝒱:set(set(A)). " +
			"∀φ:(set(A) → A → real). " +
			"∀𝒦:set(set(A)). " +
			"∀y:A.",
		Hypotheses: []string{
			"U ∈ M.topology",
			"manifold_locally_finite_partition(open_submanifold(M, U), 𝒱, φ)",
			"𝒦 ⊆ 𝒱",
			"y ∈ U",
			"∀W:set(A). W ∈ 𝒱 ∧ φ(W, y) ≠ &0 ⇒ W ∈ 𝒦",
		},
		Conclusion: "Σ_{W∈𝒦} φ(W, y) = &1",
	}, func(
		a *Argument,
		manifold Fact,
		U *Expr[Set[A]],
		open Fact,
		𝒱 *Expr[Set[Set[A]]],
		φ *Arrow2[Set[A], A, Real],
		partition Fact,
		𝒦 *Expr[Set[Set[A]]],
		inCover Fact,
		y *Expr[A],
		inU, holds Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		nonzero := a.TermAs[Set[Set[A]]]("{W:set(A) | W ∈ 𝒱 ∧ φ(W, y) ≠ &0}")
		local := a.Conjuncts(
			GroupPremises(manifold, open, partition, OpenSubmanifoldPartitionLocal.At(M, U, 𝒱, φ)),
			"near each point of U only finitely many weights are anywhere not zero",
			"a weight vanishes near each point of U outside its member",
			"the weights not zero at a point of U sum to one there")
		among := a.Have(
			"the members whose weight is not zero at y lie in "+
				"𝒦, and the other members of 𝒦 weigh nothing there",
			"{W:set(A) | W ∈ 𝒱 ∧ φ(W, y) ≠ &0} ⊆ 𝒦 ∧ "+
				"(∀W:set(A). W ∈ 𝒦 ∧ W ∉ {W:set(A) | W ∈ 𝒱 ∧ φ(W, y) ≠ &0} ⇒ φ(W, y) = &0)",
			BySets(inCover, holds))
		a.Show(
			"so the sum over 𝒦 is the sum of the weights not zero at y, which is one",
			By(
				among,
				GroupPremises(inU, local[2].At(y)),
				real_sum.Superset.At(nonzero, 𝒦, a.TermAs[Fun[Set[A], Real]]("λW:set(A). φ(W, y)"))))
	}),
})}
