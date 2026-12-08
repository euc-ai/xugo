package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// PrefixFamilyCompactBound — a family of functions on ℝⁿ indexed by words,
// each determined by its word's first k letters and continuous on U when
// those letters are below n, shares one bound on a compact K ⊆ U. Padding a
// word with zeros past k leaves its function unchanged, so finitely many
// words give every function; each maps K onto a compact set, and the union
// of those images is compact and so bounded.
var PrefixFamilyCompactBound = prefixFamilyCompactBoundThm{family.Add(registry.ProofEntry{
	Name: "PrefixFamilyCompactBound",
	Key:  "prop_f24d266d2f0f0ea7",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀U K:set(num → real). ∀F:((num → num) → (num → real) → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n), K)",
			"K ⊆ U",
			"∀w v:(num → num). (∀j:num. j < k ⇒ w(j) = v(j)) ⇒ F(w) = F(v)",
			"∀w:(num → num). (∀j:num. j < k ⇒ w(j) < n) ⇒ vec_continuously_differentiable_on⟨n⟩(U, 0, F(w))",
		},
		Conclusion: "∃B:real. " +
			"    &0 ≤ B ∧ " +
			"    (∀w:(num → num). ∀x:(num → real). (∀j:num. j < k ⇒ w(j) < n) ∧ x ∈ K ⇒ |F(w, x)| ≤ B)",
		Abbrev: Abbrev{
			{Name: "positions", Text: "{j:num | j < k}"},
			{Name: "indices", Text: "{i:num | i < n}"},
			{Name: "words", Text: "{w:(num → num) | " +
				"    (∀j:num. j ∈ «positions» ⇒ w(j) ∈ «indices») ∧ (∀j:num. j ∉ «positions» ⇒ w(j) = 0)}"},
			{Name: "images", Text: "image(λw:(num → num). image(F(w), K), «words»)"},
		},
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U, K *Expr[Set[Fun[Nat, Real]]],
		_ *Arrow2[Fun[Nat, Nat], Fun[Nat, Real], Real],
		compactK, contained, prefix, continuousOnU Fact,
	) {
		type point = Fun[Nat, Real]
		type word = Fun[Nat, Nat]
		T := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		TK := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), K)")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		words := a.TermAs[Set[word]]("«words»")
		images := a.TermAs[Set[Set[Real]]]("«images»")
		imageOf := a.TermAs[Fun[word, Set[Real]]]("λw:(num → num). image(F(w), K)")
		finiteWords := a.Have(
			"there are finitely many padded words",
			"finite(«words»)",
			By(
				At(cardinality.FiniteFunspace.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
					a.TermAs[Set[Nat]]("«positions»"), a.TermAs[Set[Nat]]("«indices»"), a.TermAs[Nat]("0")),
				num_segment.FiniteBelowStrict.At(k),
				num_segment.FiniteBelowStrict.At(n)))
		finiteImages := a.Have(
			"there are finitely many images",
			"finite(«images»)",
			By(
				finiteWords,
				At(
					finite_set.FiniteImage.Inst(TypeBinder.BindA[word](), TypeBinder.BindB[Set[Real]]()),
					imageOf,
					words)))
		topology := a.Have(
			"K has its subspace topology",
			"is_topology(subtopology(euclidean_topology(n), K))",
			By(euclidean_topology.EuclideanTopology.At(n), topological_space.SubtopologyTopology))
		compactSubspace := a.Have(
			"K is compact in its subspace topology",
			"compact_in(subtopology(euclidean_topology(n), K), K)",
			By(compactK, compact.CompactInOwnSubtopology.At(T, K)))
		compactImages := a.Have(
			"each padded word has a compact image",
			"∀w:(num → num). w ∈ «words» ⇒ compact_in(real_topology, image(F(w), K))",
			Derive(func(b *Argument) {
				w := b.FixAs[word]("w")
				inWords := b.Assume()
				g := b.TermAs[Fun[point, Real]]("F(w)")
				wordConditions := b.Conjuncts(
					inWords,
					"∀j:num. j ∈ «positions» ⇒ w(j) ∈ «indices»",
					"∀j:num. j ∉ «positions» ⇒ w(j) = 0")
				active := b.Have(
					"each index in the prefix is active",
					"∀j:num. j < k ⇒ w(j) < n",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						earlier := c.Assume()
						c.Do(BySets(wordConditions[0].At(j), earlier))
					}))
				ambient := b.Have(
					"the scalar function is continuous at each point of U",
					"∀x:(num → real). x ∈ U ⇒ continuous_map_at(euclidean_topology(n), real_topology, F(w), x)",
					By(active, continuousOnU.At(w), ContinuouslyDifferentiableOnDef))
				onK := b.Have(
					"the scalar function is continuous at each point of K in its subspace topology",
					Statement{
						Binders:    "∀x:(num → real).",
						Hypotheses: []string{"x ∈ ⋃subtopology(euclidean_topology(n), K)"},
						Conclusion: "continuous_map_at(subtopology(euclidean_topology(n), K), real_topology, F(w), x)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[point]("x")
						pointK := c.Assume()
						inK := c.Have(
							"each point of the subspace lies in K",
							"x ∈ K",
							BySets(pointK, topological_space.SubtopologySpace.At(T, K)))
						atX := c.Have(
							"the point also lies in U where the function is continuous",
							"continuous_map_at(euclidean_topology(n), real_topology, F(w), x)",
							By(inK, contained, ambient.At(x), set_basic.SubsetDef))
						c.Show(
							"continuity at x in ℝⁿ passes to the subspace K",
							By(inK, atX, continuous.FromSubtopologyAt.At(T, line, g, K, x)))
					}))
				continuity := b.Have(
					"continuity on the subspace follows pointwise",
					"continuous_map(subtopology(euclidean_topology(n), K), real_topology, F(w))",
					By(topology, onK, continuous.ContinuousIffAt.At(TK, line, g)))
				b.Show(
					"the continuous image of K is compact",
					By(compactSubspace, continuous.ImageCompact.Read(continuity).At(K)))
			}))
		each := a.Have(
			"each member of the image family is compact",
			"∀s:set(real). s ∈ «images» ⇒ compact_in(real_topology, s)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Real]]("s")
				member := b.Assume()
				w, represented := b.ObtainAs[word](
					"the member comes from a padded word",
					"∃w:(num → num). w ∈ «words» ∧ s = image(F(w), K)",
					BySets(member),
					Named("w"))
				b.Do(By(represented, compactImages.At(w)))
			}))
		union := a.TermAs[Set[Real]]("⋃«images»")
		compactUnion := a.Have(
			"the finite union of compact images is compact",
			"compact_in(real_topology, ⋃«images»)",
			By(finiteImages, each, compact.CompactUnions.At(line, images)))
		b, bound := a.ObtainAs[Real](
			"the compact union is bounded",
			"∃b:real. ∀y:real. y ∈ ⋃«images» ⇒ |y| ≤ b",
			By(compactUnion, real_topology.CompactBounded.At(union)),
			Named("b"))
		a.Take(a.TermAs[Real]("|b|"))
		a.Show(
			"the absolute value of the bound works for every word",
			SplitConj(
				Case(
					"the bound is nonnegative",
					By(real_sgn_abs.AbsNonneg.At(b))),
				Case(
					"pad an arbitrary active word with zero beyond the cutoff",
					Derive(func(c *Argument) {
						w := c.FixAs[word]("w")
						c.FixAs[point]("x")
						conditions := c.Conjuncts(
							c.Assume(),
							"the prefix is active",
							"the point lies in K")
						padded, padding := c.LetAs[word]("p", "λj:num. COND(j < k, w(j), 0)")
						agrees := c.Have(
							"the padding agrees with w on its prefix",
							"∀j:num. j < k ⇒ w(j) = p(j)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								earlier := d.Assume()
								d.Do(padding.Rw(), ByArith(earlier))
							}))
						prefixActive := c.Have(
							"the padded prefix has only active indices",
							"∀j:num. j ∈ «positions» ⇒ p(j) ∈ «indices»",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								position := d.Assume()
								earlier := d.Have(
									"the position is below k",
									"j < k",
									BySets(position))
								active := d.Have(
									"the padded index is below n",
									"p(j) < n",
									ByArith(earlier, agrees.At(j), conditions[0].At(j)))
								d.Do(BySets(active))
							}))
						tailZero := c.Have(
							"the padded tail vanishes",
							"∀j:num. j ∉ «positions» ⇒ p(j) = 0",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("j")
								outside := d.Assume()
								later := d.Have(
									"the position is at or past k",
									"¬(j < k)",
									BySets(outside))
								d.Do(padding.Rw(), ByArith(later))
							}))
						inWords := c.Have(
							"the padded word is in the finite word set",
							"p ∈ «words»",
							BySets(prefixActive, tailZero))
						same := c.Have(
							"the padding preserves the function",
							"F(w) = F(p)",
							By(prefix.At(w, padded), agrees))
						inImage := c.Have(
							"the value comes from the padded word's image",
							"F(p, x) ∈ image(F(p), K)",
							BySets(conditions[1]))
						member := c.Have(
							"that image belongs to the finite family",
							"image(F(p), K) ∈ «images»",
							By(
								inWords,
								At(set_basic.InImage.Inst(TypeBinder.BindA[word](), TypeBinder.BindB[Set[Real]]()),
									imageOf, words, c.TermAs[Set[Real]]("image(F(p), K)"))))
						value := c.TermAs[Real]("F(p, x)")
						inUnion := c.Have(
							"the value belongs to the compact union",
							"F(p, x) ∈ ⋃«images»",
							By(member, inImage, set_basic.InUnions.At(images, value)))
						small := c.Have(
							"the value for the original word satisfies the bound",
							"|F(w, x)| ≤ b",
							By(same, inUnion, bound.At(value)))
						c.Do(ByArith(small, real_sgn_abs.AbsDominates.At(b)))
					}))))
	}),
})}
