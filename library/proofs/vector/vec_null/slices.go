// A compact set of ℝⁿ⁺¹ whose slices at every height are null in ℝⁿ is null (CompactNullSlices).
// The proof rests on NullSetFiniteCubes, which asks for finitely many cubes of one radius and small
// total volume; on compactness, of each slice and of the bounded range of heights; on the tube
// lemma, which carries a cover of a slice to the points of K at nearby heights; and on
// euclidean_topology.TubeGridCover, which covers a thin tube over a cube by grid cubes of a total
// volume linear in its thickness.

package vec_null

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/separation"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CompactNullSlices — a compact set of ℝⁿ⁺¹ whose slices at every height are null in ℝⁿ is null: the
// cubes of small volume covering a slice cover, by the tube lemma, the points of K at nearby heights;
// finitely many such slabs of heights cover K, and over a fine grid of heights each kept cube is
// replaced by equal cubes, which a tube count keeps of total volume below ε. In dimension zero a
// null slice is empty, and so is K, each point of which projects into a slice.
var CompactNullSlices = compactNullSlicesThm{family.Add(registry.ProofEntry{
	Name: "CompactNullSlices",
	Key:  "prop_91a4e866153a705",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀K:set(num → real).",
		Hypotheses: []string{
			"compact_in(euclidean_topology(n + 1), K)",
			"∀t:real. vec_null_set⟨n⟩({x:num → real | vec⟨n⟩(x) ∧ «append»(x, t) ∈ K})",
		},
		Conclusion: "vec_null_set⟨n + 1⟩(K)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// finiteCubeCover — a compact null set of ℝⁿ, n > 0, is covered by finitely many open cubes of
			// positive radius and total volume below ε: of the countable cover the definition gives, the
			// cubes of positive radius are open and still cover, and compactness keeps finitely many. The
			// slices are covered so, since only finitely many cubes can be carried to nearby heights.
			finiteCubeCover := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀S:set(num → real). ∀ε:real.",
				Hypotheses: []string{
					"0 < n",
					"compact_in(euclidean_topology(n), S)",
					"vec_null_set⟨n⟩(S)",
					"&0 < ε",
				},
				Conclusion: "∃c:(num → num → real). ∃r:(num → real). ∃I:set(num). " +
					"    finite(I) ∧ " +
					"    (∀j:num. j ∈ I ⇒ vec⟨n⟩(c(j)) ∧ &0 < r(j)) ∧ " +
					"    S ⊆ " +
					"    ⋃image(λj:num. euclidean_open_box⟨n⟩(λi:num. c(j, i) - r(j), λi:num. c(j, i) + r(j)), I) ∧ " +
					"    Σ_{j∈I} (&2 * r(j)) ^ n < ε",
			},
				func(
					a *Argument,
					n *Expr[Nat],
					S *Expr[Set[Fun[Nat, Real]]],
					ε *Expr[Real],
					positive, compactS, nullS, positiveε Fact,
				) {
					clause := a.Conjuncts(
						a.Simplified(nullS, Fwd(NullSetPositiveDimension)),
						"S lies in the vector carrier",
						"S has countable cube covers of arbitrarily small volume")
					centres, radii, s, cover := a.Unpack3As[Fun2[Nat, Nat, Real], Fun[Nat, Real], Real](
						GroupPremises(positiveε, clause[1].At(ε)), "c", "r", "s")
					coverParts := a.Conjuncts(
						cover,
						"the centres are vectors",
						"the radii are nonnegative",
						"the cubes cover S",
						"the cube volumes sum to s",
						"s is below ε")
					// Only the cubes of positive radius are kept, the radii of the finite cover being positive.
					kept, keptDef := a.LetAs[Set[Nat]]("J", "{j:num | &0 < r(j)}")
					cube, cubeDef := a.LetAs[Fun[Nat, Set[Fun[Nat, Real]]]](
						"G", "λj:num. euclidean_open_box⟨n⟩(λi:num. c(j, i) - r(j), λi:num. c(j, i) + r(j))")
					open := a.Have(
						"the kept cubes are open",
						"image(G, J) ⊆ euclidean_topology(n)",
						Simp(Fwd(set_image.ImageSubsetIff), Fwd(cubeDef)),
						By(euclidean_topology.OpenBoxOpen))
					covered := a.Have(
						"the cubes of radius zero are empty, so the kept cubes still cover S",
						"S ⊆ ⋃image(G, J)",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inS := b.Assume()
							j, near := b.UnpackAs[Nat](GroupPremises(inS, coverParts[2].At(x)), "j")
							isKept := b.Have(
								"a cube containing a point has positive radius, so it is kept",
								"j ∈ J",
								Simp(Fwd(keptDef)),
								ByArith(positive, near.At(b.TermAs[Nat]("0"))))
							between := b.Have(
								"in each coordinate x lies strictly between the bounds of that cube",
								"∀i:num. i < n ⇒ c(j, i) - r(j) < x(i) ∧ x(i) < c(j, i) + r(j)",
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									below := d.Assume()
									d.Do(ByArith(below, near.At(i)))
								}))
							inside := b.Have(
								"so x lies in that cube",
								"x ∈ G(j)",
								Simp(Fwd(cubeDef), Fwd(euclidean_topology.OpenBoxDef)),
								BySets(inS, clause[0], between))
							b.Do(Simp(Fwd(set_basic.InUnions)))
							b.Take(b.TermAs[Set[Fun[Nat, Real]]]("G(j)"))
							b.Do(By(isKept, inside, set_image.FunInImage.At(cube, kept, j)))
						}))
					compactness := a.Conjuncts(
						a.Unfolded(compactS, compact.CompactInDef),
						"S lies in the space",
						"every open cover of S has a finite subcover")
					keptCubes := a.TermAs[Set[Set[Fun[Nat, Real]]]]("image(G, J)")
					subcover, finiteSubcover := a.UnpackAs[Set[Set[Fun[Nat, Real]]]](
						GroupPremises(open, covered, compactness[1].At(keptCubes)), "D")
					subcoverParts := a.Conjuncts(
						finiteSubcover,
						"the subcover consists of kept cubes",
						"the subcover is finite",
						"the subcover covers S")
					I, indexed := a.ObtainAs[Set[Nat]](
						"index the subcover by a finite set of kept indices",
						"∃I:set(num). finite(I) ∧ D = image(G, I) ∧ I ⊆ J",
						By(subcoverParts[0], subcoverParts[1], finite_set.FiniteSubsetImage.At(cube, kept, subcover)))
					indexParts := a.Conjuncts(
						indexed,
						"the index set is finite",
						"the subcover is the image of the index set",
						"every index of the subcover is kept")
					a.Take(centres)
					a.Take(radii)
					a.Take(I)
					a.Do(SplitConjAll(
						Case(
							"the index set is finite",
							By(indexParts[0])),
						Case(
							"each chosen centre is a vector, and each chosen radius is positive since its cube is kept",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("j")
								chosenIndex := b.Assume()
								b.Do(BySets(chosenIndex, indexParts[2], keptDef, coverParts[0].At(j)))
							})),
						Case(
							"the chosen cubes are the subcover, which covers S",
							Simp(Rev(cubeDef)),
							BySets(subcoverParts[2], indexParts[1])),
						Case(
							"the chosen volumes are terms of the series, whose sum s is below ε",
							Derive(func(b *Argument) {
								volumes := b.BigOpAs[Nat, Real]("Σ_{j∈I} (&2 * r(j)) ^ n")
								nonnegative := b.Have(
									"every cube volume is nonnegative",
									"∀j:num. &0 ≤ (&2 * r(j)) ^ n",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										d.Do(ByArith(coverParts[1].At(j), real_pow.PowNonneg.At(d.TermAs[Real]("&2 * r(j)"), n)))
									}))
								N, bounded := b.ObtainAs[Nat](
									"a finite set of indices lies in an initial segment",
									"∃N:num. I ⊆ 0 .. N",
									By(indexParts[0], num_segment.FiniteIffBounded.At(I)))
								toSegment := b.Have(
									"adding the indices of the segment outside I adds nonnegative volumes",
									"Σ_{j∈I} (&2 * r(j)) ^ n ≤ Σ_{j∈0 .. N} (&2 * r(j)) ^ n",
									BySets(
										bounded,
										nonnegative,
										num_segment.Finite.At(b.TermAs[Nat]("0"), N),
										real_sum.Subset.At(I, b.TermAs[Set[Nat]]("0 .. N"), volumes.Summand())))
								toSeries := b.Have(
									"a partial sum of a series of nonnegative terms is at most its sum",
									"Σ_{j∈0 .. N} (&2 * r(j)) ^ n ≤ s",
									By(nonnegative, coverParts[3], real_series.SumsPartialLessEq.At(volumes.Summand(), s, N)))
								b.Show(
									"so the chosen volumes sum below ε",
									ByArith(toSegment, toSeries, coverParts[4]))
							})),
					))
				})

			// positiveLowerBound — a finite set of positive reals has a positive lower bound: 1 for the
			// empty set, the least member otherwise. It gives the d below every slab half-width and every
			// kept radius, which the step of the grid of heights must undercut.
			positiveLowerBound := ctx.Lemma(Statement{
				Binders: "∀S:set(real).",
				Hypotheses: []string{
					"finite(S)",
					"∀x:real. x ∈ S ⇒ &0 < x",
				},
				Conclusion: "∃d:real. &0 < d ∧ (∀x:real. x ∈ S ⇒ d ≤ x)",
			},
				func(a *Argument, S *Expr[Set[Real]], finiteS, positive Fact) {
					a.Cases(a.TermAs[Bool]("S = ∅"))
					a.When(
						"the empty set is bounded below by 1",
						func(b *Argument, empty Fact) {
							b.Take(b.TermAs[Real]("&1"))
							b.Do(SplitConj(
								Case(
									"1 is positive",
									ByArith()),
								Case(
									"the empty set has no member to bound",
									empty.Rw(),
									BySets()),
							))
						})
					a.Otherwise(
						"a nonempty finite set attains its infimum, a positive member below every member",
						func(b *Argument, nonempty Fact) {
							least := b.Conjuncts(
								GroupPremises(finiteS, nonempty, real_sup_inf.InfFiniteAttained.At(S)),
								"the infimum belongs to S",
								"the infimum is below every member of S")
							infimum := b.TermAs[Real]("inf(S)")
							b.Take(infimum)
							b.Do(By(least[0], least[1], positive.At(infimum)))
						})
				})

			// unionCardBound — a finite union of finite sets is finite, and its size is at most the sum of
			// their sizes: induction on the index set. weightedUnionBound weights it.
			unionCardBound := ctx.Lemma(Statement{
				Binders: "∀I:set(num). ∀F:(num → set(num → real)).",
				Hypotheses: []string{
					"finite(I)",
					"∀i:num. i ∈ I ⇒ finite(F(i))",
				},
				Conclusion: "finite(⋃image(F, I)) ∧ card(⋃image(F, I)) ≤ Σ_{i∈I} card(F(i))",
			},
				func(
					a *Argument,
					I *Expr[Set[Nat]],
					F *Arrow2[Nat, Fun[Nat, Real], Bool],
					finiteI, finiteMembers Fact,
				) {
					a.Show(
						"by induction on the finite index set",
						ByInduction(finite_set.FiniteInductFreshOn, finiteI, finiteMembers,
							Case(
								"no index gives the empty union, of cardinality zero",
								Derive(func(b *Argument) {
									empty := b.Have(
										"the union of no sets is empty",
										"⋃image(F, ∅) = ∅",
										BySets())
									b.Do(Simp(Fwd(empty)), SplitConj(
										Case(
											"the empty set is finite",
											By(finite_set.FiniteRules)),
										Case(
											"its cardinality and the empty sum are both zero",
											ByArith(cardinality.CardClauses, nat_sum.Clauses)),
									))
								})),
							Case(
								"a new index adds one set to the union and its cardinality to the sum",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("x")
									b.FixAs[Set[Nat]]("t")
									carried := b.Assume()
									parts := b.Conjuncts(
										carried,
										"the union over t is finite",
										"its cardinality is at most the sum over t",
										"x is a new index",
										"t is finite",
										"F(x) is finite",
										"every set indexed by t is finite")
									added := b.TermAs[Set[Fun[Nat, Real]]]("F(x)")
									union := b.TermAs[Set[Fun[Nat, Real]]]("⋃image(F, t)")
									grown := b.Have(
										"the union over insert(x, t) is F(x) joined to the union over t",
										"⋃image(F, insert(x, t)) = F(x) ∪ ⋃image(F, t)",
										BySets())
									b.Do(Simp(Fwd(grown)), SplitConj(
										Case(
											"a union of two finite sets is finite",
											By(parts[4], parts[0], finite_set.FiniteUnion.At(added, union))),
										Case(
											"the union grows by at most card(F(x)), and the sum grows by exactly card(F(x))",
											ByArith(
												parts[0],
												parts[1],
												parts[2],
												parts[3],
												parts[4],
												nat_sum.Clauses,
												cardinality.CardUnionLe.At(added, union))),
									))
								})),
						))
				})

			// weightedUnionBound — when α ≥ 0 and α·card(F(i)) ≤ W(i) for each of finitely many finite sets
			// F(i), their union is finite and α times its size is at most Σ W(i). The tube count weighs the
			// grid points with it, over one height and then over all of them.
			weightedUnionBound := ctx.Lemma(Statement{
				Binders: "∀I:set(num). ∀F:(num → set(num → real)). ∀W:(num → real). ∀α:real.",
				Hypotheses: []string{
					"finite(I)",
					"&0 ≤ α",
					"∀i:num. i ∈ I ⇒ finite(F(i)) ∧ &card(F(i)) * α ≤ W(i)",
				},
				Conclusion: "finite(⋃image(F, I)) ∧ &card(⋃image(F, I)) * α ≤ Σ_{i∈I} W(i)",
			},
				func(
					a *Argument,
					I *Expr[Set[Nat]],
					F *Arrow2[Nat, Fun[Nat, Real], Bool],
					W *Arrow[Nat, Real],
					α *Expr[Real],
					finiteI, nonnegative, weighted Fact,
				) {
					finiteMembers := a.Have(
						"each set of the family is finite",
						"∀i:num. i ∈ I ⇒ finite(F(i))",
						By(weighted))
					counted := a.Conjuncts(
						GroupPremises(finiteI, finiteMembers, At(unionCardBound, I, F)),
						"the union is finite",
						"its cardinality is at most the sum of the cardinalities")
					counts := a.BigOpAs[Nat, Nat]("Σ_{i∈I} card(F(i))")
					realCounts := a.BigOpAs[Nat, Real]("Σ_{i∈I} &card(F(i))")
					weightedCounts := a.BigOpAs[Nat, Real]("Σ_{i∈I} &card(F(i)) * α")
					bound := a.CalcLeibniz(real_order_ring.OrderCalc(a.Ctx()),
						a.TermAs[Real]("&card(⋃image(F, I)) * α"),
						LeLeg(
							a.TermAs[Real]("&(Σ_{i∈I} card(F(i))) * α"),
							"α is nonnegative, so weighting keeps the cardinality bound",
							ByArith(nonnegative, counted[1])),
						EqLeg(
							a.TermAs[Real]("(Σ_{i∈I} &card(F(i))) * α"),
							"a finite sum of counts is the same sum taken in ℝ",
							By(Normalized, finiteI, real_sum.RealOfNatSum.At(I, counts.Summand()))),
						EqLeg(
							weightedCounts,
							"the weight α distributes over the sum",
							Cite(real_sum.ScalarRight, α, realCounts.Summand(), I)),
						LeLeg(
							a.TermAs[Real]("Σ_{i∈I} W(i)"),
							"each weighted count is at most its weight",
							By(finiteI, weighted, real_sum.Monotone.At(I, weightedCounts.Summand(), W))))
					a.Show(
						"the union is finite, and its weighted count is at most the total weight",
						By(counted[0], bound))
				})

			// tube — the tube lemma: when p carries the points of the compact K at height t into the open O,
			// it carries there every point of K at a height near t.
			tube := ctx.Lemma(Statement{
				Binders: "∀m n:num. " +
					"∀K:set(num → real). " +
					"∀p:((num → real) → num → real). " +
					"∀q:((num → real) → real). " +
					"∀t:real. " +
					"∀O:set(num → real).",
				Hypotheses: []string{
					"compact_in(euclidean_topology(m), K)",
					"continuous_map(euclidean_topology(m), euclidean_topology(n), p)",
					"continuous_map(euclidean_topology(m), real_topology, q)",
					"O ∈ euclidean_topology(n)",
					"∀z:(num → real). z ∈ K ∧ q(z) = t ⇒ p(z) ∈ O",
				},
				Conclusion: "∃η:real. &0 < η ∧ (∀z:(num → real). z ∈ K ∧ |q(z) - t| < η ⇒ p(z) ∈ O)",
			},
				func(
					a *Argument,
					m, n *Expr[Nat],
					K *Expr[Set[Fun[Nat, Real]]],
					p *Arrow2[Fun[Nat, Real], Nat, Real],
					q *Arrow[Fun[Nat, Real], Real],
					t *Expr[Real],
					O *Expr[Set[Fun[Nat, Real]]],
					compactK, pContinuous, qContinuous, openO, carried Fact,
				) {
					space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
					compactness := a.Conjuncts(
						a.Unfolded(compactK, compact.CompactInDef),
						"K lies in the space",
						"every open cover of K has a finite subcover")
					// The points of K that p carries outside O form a compact set A; its heights H miss t, and
					// so does an interval around t.
					P, PDef := a.LetAs[Set[Fun[Nat, Real]]]("P", "preimage_on(⋃euclidean_topology(m), p, O)")
					A, ADef := a.LetAs[Set[Fun[Nat, Real]]]("A", "K ∩ (⋃euclidean_topology(m) ∖ P)")
					H, HDef := a.LetAs[Set[Real]]("H", "image(q, A)")
					openP := a.Have(
						"P is open, the preimage of the open O under the continuous p",
						"P ∈ euclidean_topology(m)",
						Simp(Fwd(PDef)),
						By(openO, At(continuous.PreimageOpen.Read(pContinuous), O)))
					closedRest := a.Have(
						"so the rest of the space is closed",
						"closed_in(euclidean_topology(m), ⋃euclidean_topology(m) ∖ P)",
						By(openP, topological_space.OpenClosedComplement.At(space, P)))
					compactA := a.Have(
						"A is a closed part of the compact K, hence compact",
						"compact_in(euclidean_topology(m), A)",
						Simp(Fwd(ADef)),
						By(
							compactK,
							closedRest,
							compact.CompactInterClosed.At(
								space, K, a.TermAs[Set[Fun[Nat, Real]]]("⋃euclidean_topology(m) ∖ P"))))
					compactH := a.Have(
						"H is the image of A under the continuous q, hence compact",
						"compact_in(real_topology, H)",
						Simp(Fwd(HDef)),
						By(compactA, continuous.ImageCompact.Read(qContinuous).At(A)))
					closedH := a.Have(
						"a compact set of the Hausdorff line is closed",
						"closed_in(real_topology, H)",
						By(
							compactH,
							real_topology.RealHausdorff,
							compact.CompactClosed.Read(real_topology.RealTopology).At(H)))
					missing := a.Have(
						"t is no height of A, since p carries the points of K at height t into O",
						"t ∉ H",
						Derive(func(b *Argument) {
							inH := b.SupposeNot()
							z, atT := b.ObtainAs[Fun[Nat, Real]](
								"some point z of A has height t",
								"∃z:(num → real). z ∈ A ∧ q(z) = t",
								BySets(inH, HDef))
							point := b.Conjuncts(
								atT,
								"z lies in A",
								"z has height t")
							inK := b.Have(
								"A is a part of K",
								"z ∈ K",
								BySets(point[0], ADef))
							inO := b.Have(
								"so p carries z into O",
								"p(z) ∈ O",
								By(inK, point[1], carried.At(z)))
							b.Show(
								"against z ∈ A",
								BySets(inO, point[0], ADef, PDef))
						}))
					rest := a.TermAs[Set[Real]]("⋃real_topology ∖ H")
					openRest := a.Have(
						"the rest of the line is open, H being closed",
						"⋃real_topology ∖ H ∈ real_topology",
						By(closedH, topological_space.ClosedInDef.At(a.TermAs[Set[Set[Real]]]("real_topology"), H)))
					outside := a.Have(
						"and it contains t",
						"t ∈ ⋃real_topology ∖ H",
						BySets(missing, real_topology.RealSpace))
					η, interval := a.ObtainAs[Real](
						"so an interval around t misses H",
						"∃η:real. &0 < η ∧ (∀s:real. |s - t| < η ⇒ s ∈ ⋃real_topology ∖ H)",
						By(outside, openRest, real_topology.OpenIff.At(rest)))
					radius := a.Conjuncts(
						interval,
						"η is positive",
						"the heights within η of t miss H")
					near := a.Have(
						"a point of K within η of height t has its height off H, so it is not in A and p carries it into O",
						"∀z:(num → real). z ∈ K ∧ |q(z) - t| < η ⇒ p(z) ∈ O",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Real]]("z")
							nearT := b.Assume()
							offH := b.Have(
								"the height of z misses H",
								"q(z) ∈ ⋃real_topology ∖ H",
								By(nearT, radius[1].At(b.TermAs[Real]("q(z)"))))
							outsideO := b.SupposeNot()
							inA := b.Have(
								"otherwise z would lie in A",
								"z ∈ A",
								BySets(outsideO, nearT, ADef, PDef, compactness[0]))
							inH := b.Have(
								"and its height in H",
								"q(z) ∈ H",
								Simp(Fwd(HDef)),
								By(inA, set_image.FunInImage.At(q, A, z)))
							b.Show(
								"against its height missing H",
								BySets(offH, inH))
						}))
					a.Take(η)
					a.Show(
						"η is positive, and p carries into O every point of K within η of height t",
						By(radius[0], near))
				})

			// heightGrid — P + 1 heights g(0), …, g(P) reach within 2B/P of every height of [−B, B]: the
			// grid of BoxGridCover in dimension one, a height t read as the 1-vector e with e(0) = t.
			heightGrid := ctx.Lemma(Statement{
				Binders: "∀P:num. ∀B:real.",
				Hypotheses: []string{
					"0 < P",
					"&0 < B",
				},
				Conclusion: "∃g:(num → real). ∀t:real. |t| ≤ B ⇒ ∃k:num. k < P + 1 ∧ |t - g(k)| ≤ &2 * B / &P",
			},
				func(a *Argument, P *Expr[Nat], B *Expr[Real], positiveP, positiveB Fact) {
					_, box := a.UnpackAs[Fun2[Nat, Nat, Real]](
						GroupPremises(positiveP, positiveB, euclidean_topology.BoxGridCover.At(a.TermAs[Nat]("1"), P, B)),
						"w")
					grid := a.Conjuncts(
						box,
						"the grid points are 1-vectors",
						"every 1-vector within B of the origin lies within 2B/P of a grid point")
					a.Take(a.TermAs[Fun[Nat, Real]]("λk:num. w(k, 0)"))
					a.FixAs[Real]("t")
					bounded := a.Assume()
					e, eDef := a.LetAs[Fun[Nat, Real]]("e", "λi:num. COND(i = 0, t, &0)")
					coordinate := a.Have(
						"the one coordinate of e is t",
						"∀i:num. i < 1 ⇒ e(i) = t",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							b.Do(Simp(Fwd(eDef)), ByArith(below))
						}))
					vector := a.Have(
						"e is a 1-vector",
						"vec⟨1⟩(e)",
						Simp(Fwd(eDef), Fwd(vec_space.VecDef)),
						ByArith())
					inBox := a.Have(
						"and it lies within B of the origin",
						"∀i:num. i < 1 ⇒ |e(i)| ≤ B",
						By(Normalized, coordinate, bounded))
					k, near := a.UnpackAs[Nat](GroupPremises(vector, inBox, grid[1].At(e)), "k")
					nearParts := a.Conjuncts(
						near,
						"k is one of the (P + 1)¹ grid indices",
						"e lies within 2B/P of the grid point w(k)")
					zero := a.TermAs[Nat]("0")
					a.Take(k)
					a.Show(
						"so t, the coordinate 0 of e, lies within 2B/P of the grid height w(k, 0)",
						ByArith(nearParts[0], nearParts[1].At(zero), coordinate.At(zero)))
				})

			// truncationContinuous — truncating a point of ℝⁿ⁺¹ to its first n coordinates is a continuous
			// map into ℝⁿ. The compactness of the slices reads it, and so does the tube lemma.
			truncationContinuous := ctx.Lemma(
				"∀n:num. "+
					"    continuous_map(euclidean_topology(n + 1), "+
					"        euclidean_topology(n), "+
					"        λz:(num → real). λi:num. COND(i < n, z(i), &0))",
				func(a *Argument, n *Expr[Nat]) {
					p, pDef := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"p", "λz:(num → real). λi:num. COND(i < n, z(i), &0)")
					pVector := a.Have(
						"p(z) vanishes from coordinate n on, so it is an n-vector",
						"∀z:(num → real). vec⟨n⟩(p(z))",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("z")
							b.Do(Simp(Fwd(vec_space.VecDef)))
							b.FixAs[Nat]("i")
							past := b.Assume()
							b.Show(
								"from n on the test i < n fails, so the coordinate is zero",
								Simp(Fwd(pDef)),
								ByArith(Normalized, past))
						}))
					coordinates := a.Have(
						"below n the i-th coordinate of p(z) is z(i), a continuous coordinate",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < n"},
							Conclusion: "continuous_map(euclidean_topology(n + 1), real_topology, λz:(num → real). p(z, i))",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							below := b.Assume()
							b.Do(
								Simp(Fwd(pDef), Fwd(below)),
								By(euclidean_topology.CoordinateContinuous.At(b.TermAs[Nat]("n + 1"), i)))
						}))
					space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)")
					a.Show(
						"a map into ℝⁿ is continuous when its values are n-vectors and its coordinates are continuous",
						By(
							pVector,
							coordinates,
							euclidean_topology.EuclideanTopology.At(a.TermAs[Nat]("n + 1")),
							euclidean_topology.ContinuousIffCoordinates.At(n, space, p)))
				})

			// compactSlices — every slice of a compact K ⊆ ℝⁿ⁺¹ is compact: it is what the continuous
			// truncation makes of the points of K at its height, a closed part of K. Compactness is what
			// lets finitely many of a null slice's cubes cover it.
			compactSlices := ctx.Lemma(Statement{
				Binders:    "∀n:num. ∀K:set(num → real). ∀t:real.",
				Hypotheses: []string{"compact_in(euclidean_topology(n + 1), K)"},
				Conclusion: "compact_in(euclidean_topology(n), {x:num → real | vec⟨n⟩(x) ∧ «append»(x, t) ∈ K})",
			},
				func(a *Argument, n *Expr[Nat], K *Expr[Set[Fun[Nat, Real]]], t *Expr[Real], compactK Fact) {
					// p truncates a point of ℝⁿ⁺¹ to its first n coordinates, q reads its height, and T(s) is
					// the slice of K at height s, the n-vectors whose extension by s lies in K.
					p, pDef := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"p", "λz:(num → real). λi:num. COND(i < n, z(i), &0)")
					q, qDef := a.LetAs[Fun[Fun[Nat, Real], Real]]("q", "λz:(num → real). z(n)")
					_, TDef := a.LetAs[Fun[Real, Set[Fun[Nat, Real]]]](
						"T", "λs:real. {x:num → real | vec⟨n⟩(x) ∧ «append»(x, s) ∈ K}")
					inVectors := a.Have(
						"K lies in the space of ℝⁿ⁺¹, whose points are the (n + 1)-vectors",
						"K ⊆ {z:num → real | vec⟨n + 1⟩(z)}",
						Derive(func(b *Argument) {
							compactness := b.Conjuncts(
								b.Unfolded(compactK, compact.CompactInDef),
								"a compact set lies in its space",
								"every open cover of it has a finite subcover")
							b.Show(
								"the points of the space are the (n + 1)-vectors",
								BySets(compactness[0], euclidean_topology.EuclideanSpace.At(b.TermAs[Nat]("n + 1"))))
						}))
					pContinuous := a.Have(
						"p is continuous into ℝⁿ",
						"continuous_map(euclidean_topology(n + 1), euclidean_topology(n), p)",
						Simp(Fwd(pDef)),
						Cite(truncationContinuous, n))
					truncation := a.Have(
						"p takes the extension of an n-vector by t back to the vector",
						"∀x:(num → real). vec⟨n⟩(x) ⇒ p(«append»(x, t)) = x",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							isVector := b.Assume()
							b.Do(Funext())
							b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < n"))
							b.When(
								"below n the coordinate is x's, the height sitting at n",
								func(c *Argument, below Fact) {
									c.Show(
										"p keeps the coordinate i of the extension, which is x(i), i not being n",
										Simp(Fwd(pDef)),
										ByArith(Normalized, below))
								})
							b.Otherwise(
								"from n on both sides vanish, x being an n-vector",
								func(c *Argument, notBelow Fact) {
									c.Do(
										Simp(Fwd(pDef)),
										ByArith(notBelow, isVector, At(vec_space.VecDef.Inst[Real](), c.TermAs[Real]("&0"), n, x)))
								})
						}))
					extendedHeight := a.Have(
						"q reads the height t an extension by t appends",
						"∀x:(num → real). q(«append»(x, t)) = t",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("x")
							b.Do(Simp(Fwd(qDef)), Basic())
						}))
					onSlice := a.Have(
						"each point of K projects into the slice at its own height",
						"∀z:(num → real). z ∈ K ⇒ p(z) ∈ T(q(z))",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Real]]("z")
							inK := b.Assume()
							isVector := b.Have(
								"z is an (n + 1)-vector",
								"vec⟨n + 1⟩(z)",
								BySets(inK, inVectors))
							restored := b.Have(
								"so p(z) is an n-vector, and extending it by q(z) gives back z",
								"vec⟨n⟩(p(z)) ∧ «append»(p(z), q(z)) = z",
								Simp(Fwd(pDef), Fwd(qDef)),
								By(isVector, euclidean_topology.AppendTruncation.At(n, z, b.TermAs[Real]("z(n)"))))
							b.Show(
								"p(z) is an n-vector whose extension by q(z) is z, a point of K",
								Simp(Fwd(TDef)),
								By(inK, restored))
						}))
					sliceImage := a.Have(
						"the slice at height t is what p makes of the points of K at height t",
						"T(t) = image(p, K ∩ preimage_on({z:num → real | vec⟨n + 1⟩(z)}, q, {t}))",
						Derive(func(b *Argument) {
							b.Do(Simp(Fwd(set_basic.Extension)))
							x := b.FixAs[Fun[Nat, Real]]("x")
							b.Iff()
							b.Forward(
								"a point of the slice is what p makes of its extension by t",
								func(c *Argument, inSlice Fact) {
									extension := c.Have(
										"x is an n-vector whose extension by t lies in K",
										"vec⟨n⟩(x) ∧ «append»(x, t) ∈ K",
										BySets(inSlice, TDef))
									c.Do(Simp(Fwd(set_basic.InImage)))
									c.Take(c.TermAs[Fun[Nat, Real]]("«append»(x, t)"))
									c.Do(SplitConj(
										Case(
											"p takes the extension back to x",
											By(extension, truncation.At(x))),
										Case(
											"the extension is a point of K at height t",
											BySets(extension, inVectors, extendedHeight.At(x))),
									))
								})
							b.Backward(
								"what p makes of a point of K at height t lies in the slice",
								func(c *Argument, inImage Fact) {
									fibre := c.TermAs[Set[Fun[Nat, Real]]]("K ∩ preimage_on({w:num → real | vec⟨n + 1⟩(w)}, q, {t})")
									z, preimage := c.ObtainAs[Fun[Nat, Real]](
										"x is p(z) for a point z of K at height t",
										"∃z:(num → real). x = p(z) ∧ z ∈ K ∩ preimage_on({w:num → real | vec⟨n + 1⟩(w)}, q, {t})",
										By(inImage, set_basic.InImage.At(p, fibre, x)))
									point := c.Conjuncts(
										preimage,
										"x is p(z)",
										"z is a point of K at height t")
									atHeight := c.Conjuncts(
										c.Have(
											"z lies in K and has height t",
											"z ∈ K ∧ q(z) = t",
											BySets(point[1])),
										"z lies in K",
										"z has height t")
									c.Show(
										"so x = p(z) lies in the slice at the height q(z) = t",
										By(Normalized, point[0], atHeight[0], atHeight[1], onSlice.At(z)))
								})
						}))
					space := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n + 1)")
					line := a.TermAs[Set[Set[Real]]]("real_topology")
					height := a.TermAs[Set[Real]]("{t}")
					closedHeight := a.Have(
						"a point is closed in the Hausdorff line",
						"closed_in(real_topology, {t})",
						BySets(
							real_topology.RealHausdorff,
							separation.HausdorffImpT1.At(line),
							separation.T1FiniteClosed.Read(real_topology.RealTopology).At(height),
							finite_set.FiniteSing.At(t),
							real_topology.RealSpace))
					closedFibre := a.Have(
						"the points at height t form a closed set, the preimage of the point under the continuous q",
						"closed_in(euclidean_topology(n + 1), preimage_on({z:num → real | vec⟨n + 1⟩(z)}, q, {t}))",
						By(
							closedHeight,
							qDef,
							euclidean_topology.CoordinateContinuous.At(a.TermAs[Nat]("n + 1"), n),
							continuous.ClosedPreimage.At(space, line, q),
							euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("n + 1"))))
					fibre := a.TermAs[Set[Fun[Nat, Real]]]("K ∩ preimage_on({z:num → real | vec⟨n + 1⟩(z)}, q, {t})")
					compactFibre := a.Have(
						"so the part of K at height t is compact",
						"compact_in(euclidean_topology(n + 1), K ∩ preimage_on({z:num → real | vec⟨n + 1⟩(z)}, q, {t}))",
						By(
							closedFibre,
							compactK,
							compact.CompactInterClosed.At(
								space,
								K,
								a.TermAs[Set[Fun[Nat, Real]]]("preimage_on({z:num → real | vec⟨n + 1⟩(z)}, q, {t})"))))
					a.Show(
						"and the continuous image of a compact set is compact",
						Simp(Fwd(sliceImage)),
						By(compactFibre, continuous.ImageCompact.Read(pContinuous).At(fibre)))
				})

			// tubeCount — the tubes of half-height 2δ about the heights h(k), k ∈ J, over the cubes j ∈ I(k) of
			// radius r(k, j) ≥ δ lie within 4δ of finitely many points Z, and when the cube volumes at each k
			// sum below β the cubes of radius 4δ about Z have total volume at most card(J)·δ·L·β, with
			// L = 8ⁿ⁺¹·2ⁿ: TubeGridCover covers each tube at L·δ times its cube's volume. This count keeps the
			// cover of K small when the heights h(k) step through a grid.
			tubeCount := ctx.Lemma(Statement{
				Binders: "∀n:num. " +
					"∀J:set(num). " +
					"∀I:(num → set(num)). " +
					"∀c:(num → num → num → real). " +
					"∀r:(num → num → real). " +
					"∀h:(num → real). " +
					"∀δ β:real.",
				Hypotheses: []string{
					"finite(J)",
					"&0 < δ",
					"∀k:num. k ∈ J ⇒ finite(I(k)) ∧ Σ_{j∈I(k)} (&2 * r(k, j)) ^ n < β",
					"∀k j:num. k ∈ J ∧ j ∈ I(k) ⇒ δ ≤ r(k, j)",
				},
				Conclusion: "∃Z:set(num → real). " +
					"    finite(Z) ∧ " +
					"    (∀u:(num → real). u ∈ Z ⇒ vec⟨n + 1⟩(u)) ∧ " +
					"    (∀k j:num. ∀z:(num → real). " +
					"        k ∈ J ∧ " +
					"        j ∈ I(k) ∧ " +
					"        (∀i:num. i < n ⇒ |z(i) - c(k, j, i)| ≤ r(k, j)) ∧ " +
					"        |z(n) - h(k)| ≤ &2 * δ ⇒ " +
					"        ∃u:(num → real). u ∈ Z ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)) ∧ " +
					"    &card(Z) * (&8 * δ) ^ (n + 1) ≤ &card(J) * δ * (&8 ^ (n + 1) * &2 ^ n * β)",
			},
				func(
					a *Argument,
					n *Expr[Nat],
					J *Expr[Set[Nat]],
					I *Arrow2[Nat, Nat, Bool],
					c *Expr[Fun3[Nat, Nat, Nat, Real]],
					r *Arrow2[Nat, Nat, Real],
					h *Arrow[Nat, Real],
					δ, β *Expr[Real],
					finiteJ, positiveδ, kept, wide Fact,
				) {
					// L is the factor in TubeGridCover's count: a tube of thickness δ over a cube of side 2r is
					// covered by grid boxes of total volume at most L·δ·(2r)ⁿ, each box of volume v.
					L, LDef := a.LetAs[Real]("L", "&8 ^ (n + 1) * &2 ^ n")
					v, vDef := a.LetAs[Real]("v", "(&8 * δ) ^ (n + 1)")
					positiveL := a.Have(
						"L is positive, a product of powers of positive numbers",
						"&0 < L",
						ByArith(
							LDef,
							real_pow.PowPos.At(a.TermAs[Real]("&8"), a.TermAs[Nat]("n + 1")),
							real_pow.PowPos.At(a.TermAs[Real]("&2"), n)))
					tubes := a.Have(
						"the tube of half-height 2δ about h(k) over the cube j lies "+
							"within 4δ of finitely many grid points, at a cost of L·δ·(2r)ⁿ",
						Statement{
							Binders: "∀k j:num.",
							Hypotheses: []string{
								"k ∈ J",
								"j ∈ I(k)",
							},
							Conclusion: "∃C:set(num → real). " +
								"    finite(C) ∧ " +
								"    (∀u:(num → real). u ∈ C ⇒ vec⟨n + 1⟩(u)) ∧ " +
								"    (∀z:(num → real). " +
								"        (∀i:num. i < n ⇒ |z(i) - c(k, j, i)| ≤ r(k, j)) ∧ |z(n) - h(k)| ≤ &2 * δ ⇒ " +
								"        ∃u:(num → real). u ∈ C ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)) ∧ " +
								"    &card(C) * v ≤ L * δ * (&2 * r(k, j)) ^ n",
						},
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							j := b.FixAs[Nat]("j")
							indices := b.Assume()
							b.Do(Simp(Fwd(LDef), Fwd(vDef)))
							b.Show(
								"δ being at most the radius r(k, j), a grid of step δ covers the tube at that cost",
								By(
									positiveδ,
									indices,
									wide.At(k, j),
									euclidean_topology.TubeGridCover.At(
										n,
										b.TermAs[Fun[Nat, Real]]("c(k, j)"),
										b.TermAs[Real]("r(k, j)"),
										δ,
										b.TermAs[Real]("h(k)"))))
						}))
					_, tubeCovers := a.ObtainAs[Fun2[Nat, Nat, Set[Fun[Nat, Real]]]](
						"choose such grid points C(k, j) for every height k of J and cube j of I(k) at once",
						"∃C:(num → num → set(num → real)). ∀k j:num. "+
							"    k ∈ J ∧ j ∈ I(k) ⇒ "+
							"    finite(C(k, j)) ∧ "+
							"    (∀u:(num → real). u ∈ C(k, j) ⇒ vec⟨n + 1⟩(u)) ∧ "+
							"    (∀z:(num → real). "+
							"        (∀i:num. i < n ⇒ |z(i) - c(k, j, i)| ≤ r(k, j)) ∧ |z(n) - h(k)| ≤ &2 * δ ⇒ "+
							"        ∃u:(num → real). u ∈ C(k, j) ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)) ∧ "+
							"    &card(C(k, j)) * v ≤ L * δ * (&2 * r(k, j)) ^ n",
						By(tubes))
					// U(k) gathers the grid points over the height k, and Z those over all of J.
					U, UDef := a.LetAs[Fun2[Nat, Fun[Nat, Real], Bool]]("U", "λk:num. ⋃image(C(k), I(k))")
					Z, ZDef := a.LetAs[Set[Fun[Nat, Real]]]("Z", "⋃image(U, J)")
					nonnegativeV := a.Have(
						"the volume v is nonnegative",
						"&0 ≤ v",
						ByArith(vDef, positiveδ, real_pow.PowNonneg.At(a.TermAs[Real]("&8 * δ"), a.TermAs[Nat]("n + 1"))))
					perHeight := a.Have(
						"over a height k of J the grid points cost at most L·δ·β: "+
							"L·δ times the volumes of the cubes of I(k), which sum below β",
						"∀k:num. k ∈ J ⇒ finite(U(k)) ∧ &card(U(k)) * v ≤ L * δ * β",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							inJ := b.Assume()
							b.Do(Simp(Fwd(UDef)))
							atK := b.Conjuncts(
								GroupPremises(inJ, kept.At(k)),
								"finitely many cubes at k",
								"their volumes sum below β")
							costs := b.BigOpAs[Nat, Real]("Σ_{j∈I(k)} L * δ * (&2 * r(k, j)) ^ n")
							volumes := b.BigOpAs[Nat, Real]("Σ_{j∈I(k)} (&2 * r(k, j)) ^ n")
							counted := b.Conjuncts(
								b.Have(
									"weighted by v, the grid points over k count at most the costs of the cubes of I(k)",
									"finite(⋃image(C(k), I(k))) ∧ "+
										"&card(⋃image(C(k), I(k))) * v ≤ Σ_{j∈I(k)} L * δ * (&2 * r(k, j)) ^ n",
									By(
										inJ,
										nonnegativeV,
										atK[0],
										tubeCovers.At(k),
										At(
											weightedUnionBound,
											b.TermAs[Set[Nat]]("I(k)"),
											b.TermAs[Fun2[Nat, Fun[Nat, Real], Bool]]("C(k)"),
											costs.Summand(),
											v))),
								"the grid points over k are finitely many",
								"their weighted count is at most the costs")
							b.Do(SplitConj(
								Case(
									"finitely many",
									By(counted[0])),
								Case(
									"the costs are L·δ times the volumes, which sum below β",
									ByArith(
										counted[1],
										real_sum.ScalarLeft.At(b.TermAs[Real]("L * δ"), volumes.Summand(), volumes.Range()),
										atK[1],
										positiveL,
										positiveδ,
										real_order_ring.MulPos.At(L, δ))),
							))
						}))
					total := a.Conjuncts(
						a.Have(
							"so Z is finite, and v times its number of points is at most L·δ·β for each height of J",
							"finite(Z) ∧ &card(Z) * v ≤ Σ_{k∈J} L * δ * β",
							Simp(Fwd(ZDef)),
							By(
								finiteJ,
								nonnegativeV,
								perHeight,
								At(weightedUnionBound, J, U, a.TermAs[Fun[Nat, Real]]("λk:num. L * δ * β"), v))),
						"Z is finite",
						"v times the number of points of Z is at most the sum over J")
					a.Take(Z)
					a.Do(SplitConjAll(
						Case(
							"Z is finite",
							By(total[0])),
						Case(
							"the points of Z are (n + 1)-vectors, as the grid points are",
							Derive(func(b *Argument) {
								b.FixAs[Fun[Nat, Real]]("u")
								inZ := b.Assume()
								k, j, from := b.Obtain2As[Nat, Nat](
									"u is a grid point C(k, j) for a height k of J and a cube j of I(k)",
									"∃k j:num. k ∈ J ∧ j ∈ I(k) ∧ u ∈ C(k, j)",
									BySets(b.Simplified(inZ, Fwd(ZDef), Fwd(UDef))))
								b.Show(
									"so it is an (n + 1)-vector",
									By(Normalized, from, tubeCovers.At(k, j)))
							})),
						Case(
							"a point of the tube over the cube j at k lies within 4δ of a grid point C(k, j), a point of Z",
							Derive(func(b *Argument) {
								k := b.FixAs[Nat]("k")
								j := b.FixAs[Nat]("j")
								z := b.FixAs[Fun[Nat, Real]]("z")
								inTube := b.Conjuncts(
									b.Assume(),
									"k is a height of J",
									"j is a cube of I(k)",
									"below n, z lies within r(k, j) of the cube's centre",
									"at n, z lies within 2δ of h(k)")
								tubeCover := b.Conjuncts(
									GroupPremises(inTube[0], inTube[1], tubeCovers.At(k, j)),
									"the grid points C(k, j) are finitely many",
									"they are (n + 1)-vectors",
									"they reach within 4δ of every point of the tube over the cube j",
									"the cubes about them cost at most L·δ times the cube's volume")
								u, near := b.UnpackAs[Fun[Nat, Real]](
									GroupPremises(inTube[2], inTube[3], tubeCover[2].At(z)), "u")
								inZ := b.Have(
									"u is a point of Z",
									"u ∈ Z",
									Simp(Fwd(ZDef), Fwd(UDef)),
									BySets(near, inTube[0], inTube[1]))
								b.Take(u)
								b.Show(
									"z lies within 4δ of u, a point of Z",
									By(inZ, near))
							})),
						Case(
							"the sum over J is card(J) times L·δ·β",
							ByArith(total[1], finiteJ, real_sum.Const.At(J, a.TermAs[Real]("L * δ * β")))),
					))
				})

			return ctx.Theorem(headline,
				func(a *Argument, n *Expr[Nat], K *Expr[Set[Fun[Nat, Real]]], compactK, nullSlices Fact) {
					// p truncates a point of ℝⁿ⁺¹ to its first n coordinates, q reads its height, and T(t) is
					// the slice of K at height t, the n-vectors whose extension by t lies in K.
					p, pDef := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"p", "λz:(num → real). λi:num. COND(i < n, z(i), &0)")
					q, qDef := a.LetAs[Fun[Fun[Nat, Real], Real]]("q", "λz:(num → real). z(n)")
					_, TDef := a.LetAs[Fun[Real, Set[Fun[Nat, Real]]]](
						"T", "λt:real. {x:num → real | vec⟨n⟩(x) ∧ «append»(x, t) ∈ K}")
					inVectors := a.Have(
						"K lies in the space of ℝⁿ⁺¹, whose points are the (n + 1)-vectors",
						"K ⊆ {z:num → real | vec⟨n + 1⟩(z)}",
						Derive(func(b *Argument) {
							compactness := b.Conjuncts(
								b.Unfolded(compactK, compact.CompactInDef),
								"a compact set lies in its space",
								"every open cover of it has a finite subcover")
							b.Show(
								"the points of the space are the (n + 1)-vectors",
								BySets(compactness[0], euclidean_topology.EuclideanSpace.At(b.TermAs[Nat]("n + 1"))))
						}))
					onSlice := a.Have(
						"each point of K projects into the slice at its own height",
						"∀z:(num → real). z ∈ K ⇒ p(z) ∈ T(q(z))",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Real]]("z")
							inK := b.Assume()
							isVector := b.Have(
								"z is an (n + 1)-vector",
								"vec⟨n + 1⟩(z)",
								BySets(inK, inVectors))
							restored := b.Have(
								"so p(z) is an n-vector, and extending it by q(z) gives back z",
								"vec⟨n⟩(p(z)) ∧ «append»(p(z), q(z)) = z",
								Simp(Fwd(pDef), Fwd(qDef)),
								By(isVector, euclidean_topology.AppendTruncation.At(n, z, b.TermAs[Real]("z(n)"))))
							b.Show(
								"p(z) is an n-vector whose extension by q(z) is z, a point of K",
								Simp(Fwd(TDef)),
								By(inK, restored))
						}))
					positive := a.Assuming(
						a.TermAs[Bool]("0 < n"),
						"in dimension zero the slices, null in ℝ⁰, are empty, "+
							"and so is K, each point of which projects into one",
						Given(func(b *Argument, notPositive Fact) {
							zero := b.Have(
								"the dimension n is zero",
								"n = 0",
								ByArith(notPositive))
							emptySlices := b.Have(
								"a null set of ℝ⁰ is empty, so every slice is empty",
								"∀t:real. T(t) = ∅",
								Derive(func(e *Argument) {
									t := e.FixAs[Real]("t")
									e.Show(
										"the slice at t, null in ℝ⁰, is empty",
										By(zero, TDef, nullSlices.At(t), NullZeroDimension.At(e.TermAs[Set[Fun[Nat, Real]]]("T(t)"))))
								}))
							empty := b.Have(
								"so K is empty",
								"K = ∅",
								BySets(onSlice, emptySlices))
							b.Show(
								"and the empty set is null",
								Simp(Fwd(empty)),
								By(NullEmpty))
						}))
					positiveDimension := a.Have(
						"the dimension n + 1 is positive",
						"0 < n + 1",
						ByArith())
					finiteCovers := a.Have(
						"for each ε > 0, finitely many cubes of one radius, of total volume below ε, cover K",
						Statement{
							Binders:    "∀ε:real.",
							Hypotheses: []string{"&0 < ε"},
							Conclusion: "∃N:num. ∃c:(num → num → real). ∃r:real. " +
								"    &0 ≤ r ∧ " +
								"    (∀j:num. j < N ⇒ vec⟨n + 1⟩(c(j))) ∧ " +
								"    (∀x:(num → real). x ∈ K ⇒ ∃j:num. j < N ∧ ∀i:num. i < n + 1 ⇒ |x(i) - c(j, i)| < r) ∧ " +
								"    &N * (&2 * r) ^ (n + 1) < ε",
						},
						Derive(func(b *Argument) {
							b.FixAs[Real]("ε")
							positiveε := b.Assume()
							B, heights := b.ObtainAs[Real](
								"K is bounded, so its heights are bounded by some B > 0",
								"∃B:real. &0 < B ∧ (∀z:(num → real). z ∈ K ⇒ |q(z)| ≤ B)",
								Derive(func(e *Argument) {
									_, normBound := e.ObtainAs[Real](
										"a compact set of ℝⁿ⁺¹ is bounded in norm",
										"∃M:real. ∀z:(num → real). z ∈ K ⇒ ‖z‖_(n + 1) ≤ M",
										By(compactK, euclidean_topology.CompactIffClosedBounded.At(e.TermAs[Nat]("n + 1"), K)))
									e.Take(e.TermAs[Real]("|M| + &1"))
									e.Do(SplitConj(
										Case(
											"|M| + 1 is positive",
											ByArith()),
										Case(
											"the height of a point is a coordinate, at most its norm",
											Derive(func(w *Argument) {
												z := w.FixAs[Fun[Nat, Real]]("z")
												inK := w.Assume()
												w.Do(
													Simp(Fwd(qDef)),
													ByArith(inK, normBound.At(z), At(euclidean.ComponentLeNorm, w.TermAs[Nat]("n + 1"), n, z)))
											})),
									))
								}))
							bound := b.Conjuncts(
								heights,
								"B is positive",
								"B bounds the height of every point of K")
							positiveB, heightBound := bound[0], bound[1]
							// L is tubeCount's cost factor: a tube of thickness δ over a cube of side 2r costs L·δ·(2r)ⁿ.
							_, LDef := b.LetAs[Real]("L", "&8 ^ (n + 1) * &2 ^ n")
							// β is the volume each slice's cubes may take: over each of the at most P + 1 grid
							// heights their tubes cost at most L·δ·β, and (P + 1)·δ ≤ 4·B keeps the total at
							// 4·B·L·β = ε / 2.
							β, βDef := b.LetAs[Real]("β", "ε / (&8 * B * L)")
							_, GDef := b.LetAs[Fun3[Fun2[Nat, Nat, Real], Fun[Nat, Real], Nat, Set[Fun[Nat, Real]]]](
								"G",
								"λc:(num → num → real). λr:(num → real). λj:num. "+
									"    euclidean_open_box⟨n⟩(λi:num. c(j, i) - r(j), λi:num. c(j, i) + r(j))")
							positiveL := b.Have(
								"L is positive, a product of powers of positive numbers",
								"&0 < L",
								ByArith(
									LDef,
									real_pow.PowPos.At(b.TermAs[Real]("&8"), b.TermAs[Nat]("n + 1")),
									real_pow.PowPos.At(b.TermAs[Real]("&2"), n)))
							positiveβ := b.Have(
								"β is positive",
								"&0 < β",
								ByArith(βDef, positiveε, positiveB, positiveL))
							perHeight := b.Have(
								"at each height t, cubes of volume below β cover the slice, "+
									"and the tube lemma extends them to the points of K near t",
								"∀t:real. ∃c:(num → num → real). ∃r:(num → real). ∃I:set(num). ∃η:real. "+
									"    finite(I) ∧ "+
									"    (∀j:num. j ∈ I ⇒ vec⟨n⟩(c(j)) ∧ &0 < r(j)) ∧ "+
									"    Σ_{j∈I} (&2 * r(j)) ^ n < β ∧ "+
									"    &0 < η ∧ "+
									"    (∀z:(num → real). z ∈ K ∧ |q(z) - t| < η ⇒ p(z) ∈ ⋃image(G(c, r), I))",
								Derive(func(e *Argument) {
									t := e.FixAs[Real]("t")
									centres, radii, indices, cover := e.Obtain3As[Fun2[Nat, Nat, Real], Fun[Nat, Real], Set[Nat]](
										"the slice at height t is compact and null, so finitely "+
											"many open cubes of total volume below β cover it",
										"∃c:(num → num → real). ∃r:(num → real). ∃I:set(num). "+
											"    finite(I) ∧ "+
											"    (∀j:num. j ∈ I ⇒ vec⟨n⟩(c(j)) ∧ &0 < r(j)) ∧ "+
											"    T(t) ⊆ "+
											"    ⋃image(λj:num. euclidean_open_box⟨n⟩(λi:num. c(j, i) - r(j), λi:num. c(j, i) + r(j)), I) ∧ "+
											"    Σ_{j∈I} (&2 * r(j)) ^ n < β",
										By(
											positive,
											compactK,
											TDef,
											At(compactSlices, n, K, t),
											nullSlices.At(t),
											positiveβ,
											At(finiteCubeCover, n, e.TermAs[Set[Fun[Nat, Real]]]("T(t)"), e.TermAs[Real]("β"))))
									coverParts := e.Conjuncts(
										cover,
										"finitely many cubes",
										"their centres are n-vectors and their radii positive",
										"they cover the slice",
										"their volumes sum below β")
									cubes := e.TermAs[Set[Set[Fun[Nat, Real]]]]("image(G(c, r), I)")
									cubesOpen := e.Have(
										"each cube is open",
										"image(G(c, r), I) ⊆ euclidean_topology(n)",
										Simp(Fwd(set_image.ImageSubsetIff), Fwd(GDef)),
										By(euclidean_topology.OpenBoxOpen))
									topology := e.Have(
										"ℝⁿ carries a topology",
										"is_topology(euclidean_topology(n))",
										By(euclidean_topology.EuclideanTopology.At(n)))
									unionOpen := e.Have(
										"so their union is open",
										"⋃image(G(c, r), I) ∈ euclidean_topology(n)",
										By(cubesOpen, topological_space.UnionsOpen.Read(topology).At(cubes)))
									covered := e.Have(
										"the cubes, written through G, cover the slice",
										"T(t) ⊆ ⋃image(G(c, r), I)",
										Simp(Fwd(GDef)),
										By(coverParts[2]))
									carried := e.Have(
										"a point of K at height t projects into the slice, which the cubes cover",
										"∀z:(num → real). z ∈ K ∧ q(z) = t ⇒ p(z) ∈ ⋃image(G(c, r), I)",
										Derive(func(w *Argument) {
											z := w.FixAs[Fun[Nat, Real]]("z")
											atHeight := w.Assume()
											inSlice := w.Have(
												"p(z) lies in the slice at its height t",
												"p(z) ∈ T(t)",
												By(Normalized, atHeight, onSlice.At(z)))
											w.Show(
												"which the cubes cover",
												BySets(inSlice, covered))
										}))
									η, slab := e.ObtainAs[Real](
										"the tube lemma extends the cover to the points of K at heights within some η of t",
										"∃η:real. &0 < η ∧ (∀z:(num → real). z ∈ K ∧ |q(z) - t| < η ⇒ p(z) ∈ ⋃image(G(c, r), I))",
										By(
											compactK,
											pDef,
											At(truncationContinuous, n),
											qDef,
											euclidean_topology.CoordinateContinuous.At(e.TermAs[Nat]("n + 1"), n),
											unionOpen,
											carried,
											At(
												tube, e.TermAs[Nat]("n + 1"), n, K, p, q, t, e.TermAs[Set[Fun[Nat, Real]]]("⋃image(G(c, r), I)"))))
									slabParts := e.Conjuncts(
										slab,
										"η is positive",
										"the cubes take in what p makes of the points of K within η of height t")
									e.Take(centres)
									e.Take(radii)
									e.Take(indices)
									e.Take(η)
									e.Show(
										"finitely many cubes of positive radius and volume below β, which "+
											"take in what p makes of the points of K within η of height t",
										By(coverParts[0], coverParts[1], coverParts[3], slabParts[0], slabParts[1]))
								}))
							_, _, _, η, chosen := b.Obtain4As[Fun3[Real, Nat, Nat, Real], Fun2[Real, Nat, Real], Fun[Real, Set[Nat]], Fun[Real, Real]](
								"choose the cubes and the half-width at every height at once",
								"∃c:(real → num → num → real). "+
									"∃r:(real → num → real). "+
									"∃I:(real → set(num)). "+
									"∃η:(real → real). "+
									"∀t:real. "+
									"    finite(I(t)) ∧ "+
									"    (∀j:num. j ∈ I(t) ⇒ vec⟨n⟩(c(t, j)) ∧ &0 < r(t, j)) ∧ "+
									"    Σ_{j∈I(t)} (&2 * r(t, j)) ^ n < β ∧ "+
									"    &0 < η(t) ∧ "+
									"    (∀z:(num → real). z ∈ K ∧ |q(z) - t| < η(t) ⇒ p(z) ∈ ⋃image(G(c(t), r(t)), I(t)))",
								By(perHeight))
							// Heine–Borel on [−B, B]: the open intervals of half-width η(t) / 2 about the heights t
							// cover [−B, B], and finitely many of them do.
							slabs := b.Have(
								"each height lies in the open interval of half-width η(t) / 2 about it",
								Statement{
									Binders:    "∀t:real.",
									Hypotheses: []string{"t ∈ ⟦-B, B⟧"},
									Conclusion: "t ∈ ⟬t - η(t) / &2, t + η(t) / &2⟭ ∧ ⟬t - η(t) / &2, t + η(t) / &2⟭ ∈ real_topology",
								},
								Derive(func(e *Argument) {
									t := e.FixAs[Real]("t")
									e.Assume()
									positiveη := e.Have(
										"the half-width at t is positive",
										"&0 < η(t)",
										By(chosen.At(t)))
									between := e.Have(
										"so t lies strictly between the ends of its interval",
										"t - η(t) / &2 < t ∧ t < t + η(t) / &2",
										ByArith(positiveη))
									e.Show(
										"so t lies in its interval, which is open",
										Simp(Fwd(real_topology.OpenIntervalMembership)),
										By(between, real_topology.OpenIntervalOpen))
								}))
							_, y, finitelyMany := b.Obtain2As[Nat, Fun[Nat, Real]](
								"[−B, B] is compact, so finitely many of these intervals, about heights y(i) for i < N, cover it",
								"∃N:num. ∃y:(num → real). "+
									"    (∀i:num. i < N ⇒ y(i) ∈ ⟦-B, B⟧) ∧ "+
									"    (∀t:real. t ∈ ⟦-B, B⟧ ⇒ ∃i:num. i < N ∧ t ∈ ⟬y(i) - η(y(i)) / &2, y(i) + η(y(i)) / &2⟭)",
								By(
									slabs,
									real_topology.ClosedIntervalCompact.At(b.TermAs[Real]("-B"), B),
									compact.CompactPointwiseSubcover.At(
										b.TermAs[Set[Set[Real]]]("real_topology"),
										b.TermAs[Set[Real]]("⟦-B, B⟧"),
										b.TermAs[Fun2[Real, Real, Bool]]("λt:real. ⟬t - η(t) / &2, t + η(t) / &2⟭"))))
							slabsCover := b.Conjuncts(
								finitelyMany,
								"the heights y(i) lie in [−B, B]",
								"their slabs cover [−B, B]")
							// Y is the finite set of heights the slabs are about, R(t) the radii of the cubes kept at the
							// height t, and D gathers the slabs' half-widths and the radii kept at Y: a finite set of
							// positive numbers, so it has a positive lower bound d.
							Y, YDef := b.LetAs[Set[Real]]("Y", "image(y, {i:num | i < N})")
							R, RDef := b.LetAs[Fun[Real, Set[Real]]]("R", "λt:real. image(r(t), I(t))")
							D, DDef := b.LetAs[Set[Real]]("D", "image(η, Y) ∪ ⋃image(R, Y)")
							finiteY := b.Have(
								"Y, the image of finitely many indices, is finite",
								"finite(Y)",
								Simp(Fwd(YDef)),
								By(
									finite_set.FiniteImage.At(y, b.TermAs[Set[Nat]]("{i:num | i < N}")),
									num_segment.FiniteBelowStrict))
							finiteRadii := b.Have(
								"finitely many cubes are kept at each height, so each R(t) is finite",
								"∀t:real. t ∈ Y ⇒ finite(R(t))",
								Derive(func(e *Argument) {
									t := e.FixAs[Real]("t")
									e.Assume()
									e.Do(Simp(Fwd(RDef)), By(chosen.At(t), finite_set.FiniteImage))
								}))
							finiteUnion := b.Have(
								"so the radii kept at Y, a finite union of finite sets, are finitely many",
								"finite(⋃image(R, Y))",
								By(
									finiteY,
									finiteRadii,
									finite_set.FiniteImage.At(R, Y),
									set_image.ForallInImage.At(R, Y, b.TermAs[Set[Set[Real]]]("λW:set(real). finite(W)")),
									finite_set.FiniteFiniteUnions.At(b.TermAs[Set[Set[Real]]]("image(R, Y)"))))
							finiteD := b.Have(
								"and with the half-widths at Y they make D finite",
								"finite(D)",
								Simp(Fwd(DDef)),
								By(finiteY, finiteUnion, finite_set.FiniteImage.At(η, Y), finite_set.FiniteUnion))
							positiveD := b.Have(
								"every member of D is positive, a half-width of a slab or a radius of a kept cube",
								"∀u:real. u ∈ D ⇒ &0 < u",
								Derive(func(e *Argument) {
									e.FixAs[Real]("u")
									inD := e.Assume()
									either := e.Have(
										"u is a half-width at Y or a radius kept at Y",
										"u ∈ image(η, Y) ∨ u ∈ ⋃image(R, Y)",
										BySets(e.Simplified(inD, Fwd(DDef))))
									e.Do(either.SplitDisj(
										LeftHolds(
											"a half-width is positive",
											Given(func(w *Argument, halfWidth Fact) {
												t, atT := w.ObtainAs[Real](
													"u is the half-width at some height t of Y",
													"∃t:real. t ∈ Y ∧ u = η(t)",
													BySets(halfWidth))
												w.Show(
													"which is positive",
													By(atT, chosen.At(t)))
											})),
										RightHolds(
											"a kept radius is positive",
											Given(func(w *Argument, radius Fact) {
												t, atT := w.ObtainAs[Real](
													"u is a radius kept at some height t of Y",
													"∃t:real. t ∈ Y ∧ u ∈ R(t)",
													BySets(radius))
												_, cube := w.ObtainAs[Nat](
													"so u is the radius of a cube j kept at t",
													"∃j:num. j ∈ I(t) ∧ u = r(t, j)",
													BySets(w.Simplified(atT, Fwd(RDef))))
												w.Show(
													"which is positive",
													By(cube, chosen.At(t)))
											}))))
								}))
							d, bounded := b.UnpackAs[Real](GroupPremises(finiteD, positiveD, At(positiveLowerBound, D)), "d")
							lower := b.Conjuncts(
								bounded,
								"d is positive",
								"d is at most every member of D")
							atKept := b.Have(
								"d is below the slab's half-width at each height of Y and below each radius kept there",
								"∀t:real. t ∈ Y ⇒ d ≤ η(t) ∧ (∀j:num. j ∈ I(t) ⇒ d ≤ r(t, j))",
								Derive(func(e *Argument) {
									e.FixAs[Real]("t")
									inY := e.Assume()
									halfWidth := e.Have(
										"the half-width η(t) is a member of D",
										"η(t) ∈ D",
										Simp(Fwd(DDef)),
										BySets(inY))
									radii := e.Have(
										"and so is each radius kept at t",
										"∀j:num. j ∈ I(t) ⇒ r(t, j) ∈ D",
										Simp(Fwd(DDef), Fwd(RDef)),
										BySets(inY))
									e.Show(
										"and d is below every member of D",
										By(halfWidth, radii, lower[1]))
								}))
							// P counts the steps of a grid of heights across [−B, B]; P·d > 8B keeps four steps below d.
							P, beyond := b.ObtainAs[Nat](
								"the Archimedean property gives a count P with P·d > 8B",
								"∃P:num. &8 * B < &P * d",
								By(lower[0], real_archimedean.Archimedean.At(d, b.TermAs[Real]("&8 * B"))))
							positiveP := b.Have(
								"so P is positive",
								"0 < P",
								ByArith(lower[0], positiveB, beyond))
							_, grid := b.UnpackAs[Fun[Nat, Real]](
								GroupPremises(positiveP, positiveB, At(heightGrid, P, B)), "g")
							δ, δDef := b.LetAs[Real]("δ", "&2 * B / &P")
							spanned := b.Have(
								"P steps of length δ span the 2B of [−B, B]",
								"&P * δ = &2 * B",
								ByArith(δDef, positiveP))
							positiveδ := b.Have(
								"the step δ is positive",
								"&0 < δ",
								ByArith(δDef, positiveB, positiveP))
							fine := b.Have(
								"four steps stay below d: so two steps stay within half of "+
									"every slab's half-width, and one step below every kept radius",
								"&4 * δ < d",
								ByArith(spanned, positiveP, beyond))
							few := b.Have(
								"the P + 1 grid heights, a step's thickness each, take at most 4B: this bounds the total volume",
								"&(P + 1) * δ ≤ &4 * B",
								ByArith(δDef, positiveB, positiveP))
							// J holds the grid heights within δ of some height of [−B, B]: at most P + 1 of them, each
							// with a height h(k) of [−B, B] near it and a height t(k) of Y whose slab holds h(k).
							J, JDef := b.LetAs[Set[Nat]]("J", "{k:num | k < P + 1 ∧ (∃h:real. |h| ≤ B ∧ |h - g(k)| ≤ δ)}")
							representatives := b.Have(
								"each grid height of J lies within δ of a height h "+
									"of [−B, B], and h lies in the slab of a height t of Y",
								"∀k:num. k ∈ J ⇒ ∃h t:real. |h - g(k)| ≤ δ ∧ t ∈ Y ∧ |h - t| < η(t) / &2",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("k")
									inJ := e.Assume()
									member := e.Conjuncts(
										e.Simplified(inJ, Fwd(JDef)),
										"k is a grid index",
										"some height of [−B, B] lies within δ of the grid height")
									h, nearGrid := e.UnpackAs[Real](member[1], "h")
									near := e.Conjuncts(
										nearGrid,
										"h is a height of [−B, B]",
										"h lies within δ of the grid height")
									inRange := e.Have(
										"so h lies in [−B, B]",
										"h ∈ ⟦-B, B⟧",
										Simp(Fwd(real_topology.ClosedIntervalMembership)),
										ByArith(near[0]))
									_, inSlab := e.UnpackAs[Nat](GroupPremises(inRange, slabsCover[1].At(h)), "i")
									slab := e.Conjuncts(
										inSlab,
										"i is an index of the cover",
										"h lies in the slab about y(i)")
									kept := e.Have(
										"y(i) is a height of Y",
										"y(i) ∈ Y",
										Simp(Fwd(YDef)),
										BySets(slab[0]))
									nearSlab := e.Have(
										"h lies within half the slab's half-width of y(i)",
										"|h - y(i)| < η(y(i)) / &2",
										ByArith(e.Simplified(slab[1], Fwd(real_topology.OpenIntervalMembership))))
									e.Take(h)
									e.Take(e.TermAs[Real]("y(i)"))
									e.Show(
										"h lies within δ of the grid height, y(i) is a height of Y, and h lies in its slab",
										By(near[1], kept, nearSlab))
								}))
							h, _, represented := b.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
								"choose such h(k) and t(k) for every grid height k of J at once",
								"∃h t:(num → real). ∀k:num. k ∈ J ⇒ |h(k) - g(k)| ≤ δ ∧ t(k) ∈ Y ∧ |h(k) - t(k)| < η(t(k)) / &2",
								By(representatives))
							segment := b.TermAs[Set[Nat]]("{k:num | k < P + 1}")
							inSegment := b.Have(
								"the grid heights of J are among the P + 1 grid heights",
								"J ⊆ {k:num | k < P + 1}",
								Simp(Fwd(JDef)),
								BySets())
							segmentSize := b.Have(
								"there are P + 1 grid heights",
								"card({k:num | k < P + 1}) = P + 1",
								By(num_segment.HasSizeBelowStrict, cardinality.HasSizeDef))
							countJ := b.Have(
								"so J is finite, with at most P + 1 members",
								"finite(J) ∧ card(J) ≤ P + 1",
								By(
									inSegment,
									segmentSize,
									num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("P + 1")),
									cardinality.CardSubset.At(J, segment),
									finite_set.FiniteSubset.At(J, segment)))
							countParts := b.Conjuncts(
								countJ,
								"J is finite",
								"J has at most P + 1 members")
							wideRadii := b.Have(
								"the cubes kept at a representative height t(k) have radii of at least d, so at least δ",
								"∀k j:num. k ∈ J ∧ j ∈ I(t(k)) ⇒ δ ≤ r(t(k), j)",
								Derive(func(e *Argument) {
									k := e.FixAs[Nat]("k")
									e.FixAs[Nat]("j")
									indices := e.Assume()
									atLeastD := e.Have(
										"the radius is at least d, t(k) being a height of Y",
										"d ≤ r(t(k), j)",
										By(indices, represented.At(k), atKept.At(e.TermAs[Real]("t(k)"))))
									e.Show(
										"and d exceeds δ",
										ByArith(atLeastD, positiveδ, fine))
								}))
							keptVolumes := b.Have(
								"at each representative height t(k) finitely many cubes are kept, their volumes summing below β",
								"∀k:num. k ∈ J ⇒ finite(I(t(k))) ∧ Σ_{j∈I(t(k))} (&2 * r(t(k), j)) ^ n < β",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("k")
									e.Show(
										"they are finitely many, of volumes summing below β, as at every height",
										By(chosen.At(e.TermAs[Real]("t(k)"))))
								}))
							// Over each grid height k of J the cubes kept at t(k) give way to equal cubes of radius 4δ.
							Z, counted := b.UnpackAs[Set[Fun[Nat, Real]]](
								GroupPremises(
									countParts[0],
									positiveδ,
									keptVolumes,
									wideRadii,
									At(
										tubeCount,
										n,
										J,
										b.TermAs[Fun2[Nat, Nat, Bool]]("λk:num. I(t(k))"),
										b.TermAs[Fun3[Nat, Nat, Nat, Real]]("λk:num. c(t(k))"),
										b.TermAs[Fun2[Nat, Nat, Real]]("λk:num. r(t(k))"),
										h,
										δ,
										β)),
								"Z")
							countZ := b.Conjuncts(
								counted,
								"Z is finite",
								"the points of Z are (n + 1)-vectors",
								"each point of the tube over a kept cube lies within 4δ of a point of Z",
								"the cubes of radius 4δ about the points of Z have volume at most card(J)·δ·L·β")
							thickness := b.Have(
								"the grid heights of J take a thickness of at most 4B",
								"&card(J) * δ ≤ &4 * B",
								ByArith(countParts[1], positiveδ, few))
							budget := b.CalcLeibniz(real_order_ring.OrderCalc(b.Ctx()),
								b.TermAs[Real]("&card(Z) * (&8 * δ) ^ (n + 1)"),
								LeLeg(
									b.TermAs[Real]("&card(J) * δ * (L * β)"),
									"the tube count",
									ByArith(LDef, countZ[3])),
								LeLeg(
									b.TermAs[Real]("&4 * B * (L * β)"),
									"their thickness is at most 4B",
									ByArith(thickness, positiveL, positiveβ)))
							small := b.Have(
								"so the cubes of radius 4δ about the points of Z have total volume at most 4B·L·β = ε / 2, below ε",
								"&card(Z) * (&8 * δ) ^ (n + 1) < ε",
								ByArith(budget, βDef, positiveB, positiveL, positiveε))
							covered := b.Have(
								"every point z of K lies within 4δ, coordinate by coordinate, of a point of Z",
								"∀z:(num → real). z ∈ K ⇒ ∃u:(num → real). u ∈ Z ∧ (∀i:num. i < n + 1 ⇒ |z(i) - u(i)| < &4 * δ)",
								Derive(func(e *Argument) {
									z := e.FixAs[Fun[Nat, Real]]("z")
									inK := e.Assume()
									height := e.Have(
										"the height of z is at most B",
										"|q(z)| ≤ B",
										By(inK, heightBound.At(z)))
									k, nearGrid := e.ObtainAs[Nat](
										"the height of z lies within δ of a grid height",
										"∃k:num. k < P + 1 ∧ |q(z) - g(k)| ≤ δ",
										By(height, grid.At(e.TermAs[Real]("q(z)"))))
									inJ := e.Have(
										"so that grid height is in J",
										"k ∈ J",
										Simp(Fwd(JDef)),
										BySets(nearGrid, height))
									representative := e.Conjuncts(
										GroupPremises(inJ, represented.At(k)),
										"h(k) lies within δ of the grid height",
										"t(k) is a height of Y",
										"h(k) lies in the slab of t(k)")
									nearH := e.Have(
										"so the height of z lies within 2δ of h(k)",
										"|q(z) - h(k)| ≤ &2 * δ",
										ByArith(nearGrid, representative[0]))
									wide := e.Have(
										"d is below the half-width of the slab at t(k)",
										"d ≤ η(t(k))",
										By(representative[1], atKept.At(e.TermAs[Real]("t(k)"))))
									inSlab := e.Have(
										"and within η(t(k)) of t(k), as 2δ < d / 2 ≤ η(t(k)) / 2",
										"|q(z) - t(k)| < η(t(k))",
										ByArith(nearH, representative[2], wide, positiveδ, fine))
									inCubes := e.Have(
										"so the cubes kept at t(k) take in p(z)",
										"p(z) ∈ ⋃image(G(c(t(k)), r(t(k))), I(t(k)))",
										By(inK, inSlab, chosen.At(e.TermAs[Real]("t(k)"))))
									j, inCube := e.ObtainAs[Nat](
										"p(z) lies in one of them, the cube j",
										"∃j:num. j ∈ I(t(k)) ∧ p(z) ∈ G(c(t(k)), r(t(k)), j)",
										BySets(inCubes))
									cube := e.Conjuncts(
										inCube,
										"the cube j is kept at t(k)",
										"p(z) lies in it")
									box := e.Have(
										"so each coordinate of p(z) below n lies strictly between the cube's bounds",
										"∀i:num. i < n ⇒ c(t(k), j, i) - r(t(k), j) < p(z, i) ∧ p(z, i) < c(t(k), j, i) + r(t(k), j)",
										cube[1].Simp(Fwd(GDef), Fwd(euclidean_topology.OpenBoxDef)),
										BySets(cube[1]))
									below := e.Have(
										"below n the coordinates of z are those of p(z), within r(t(k), j) of the cube's centre",
										"∀i:num. i < n ⇒ |z(i) - c(t(k), j, i)| ≤ r(t(k), j)",
										Derive(func(w *Argument) {
											i := w.FixAs[Nat]("i")
											iBelow := w.Assume()
											same := w.Have(
												"p keeps the coordinate i of z",
												"p(z, i) = z(i)",
												Simp(Fwd(pDef)),
												ByArith(iBelow))
											bounds := w.Conjuncts(
												GroupPremises(iBelow, box.At(i)),
												"above the lower bound",
												"below the upper bound")
											w.Show(
												"so it lies within the cube's radius of the centre",
												ByArith(same, bounds[0], bounds[1]))
										}))
									top := e.Simplified(nearH, Fwd(qDef))
									e.Show(
										"so z lies in the tube over the cube j, within 4δ of a point of Z",
										By(inJ, cube[0], below, top, countZ[2].At(k, j, z)))
								}))
							// The cover: the cubes of radius 4δ about the points of Z, listed as f(0), …, f(card(Z) − 1).
							f, enumerated := b.UnpackAs[Fun2[Nat, Nat, Real]](
								GroupPremises(countZ[0], num_segment.FiniteEnumeration.At(Z)), "f")
							listed := b.Conjuncts(
								enumerated,
								"f lists points of Z below card(Z)",
								"every point of Z is listed",
								"f is one-to-one there")
							b.Take(b.TermAs[Nat]("card(Z)"))
							b.Take(f)
							b.Take(b.TermAs[Real]("&4 * δ"))
							b.Do(SplitConjAll(
								Case(
									"the radius 4δ is positive",
									ByArith(positiveδ)),
								Case(
									"the centres, listed points of Z, are (n + 1)-vectors",
									Derive(func(e *Argument) {
										e.FixAs[Nat]("j")
										listedIndex := e.Assume()
										e.Show(
											"a listed point of Z is an (n + 1)-vector",
											By(listedIndex, listed[0], countZ[1]))
									})),
								Case(
									"each point of K lies in the cube of radius 4δ about a listed point of Z",
									Derive(func(e *Argument) {
										x := e.FixAs[Fun[Nat, Real]]("x")
										inK := e.Assume()
										u, nearCentre := e.UnpackAs[Fun[Nat, Real]](GroupPremises(inK, covered.At(x)), "u")
										centre := e.Conjuncts(
											nearCentre,
											"u is a point of Z",
											"x lies within 4δ of u")
										j, index := e.UnpackAs[Nat](GroupPremises(centre[0], listed[1].At(u)), "j")
										indexed := e.Conjuncts(
											index,
											"u is listed before card(Z)",
											"as f(j)")
										e.Take(j)
										e.Show(
											"the cube about f(j) = u, of radius 4δ, holds x",
											Simp(Fwd(indexed[1])),
											By(indexed[0], centre[1]))
									})),
								Case(
									"card(Z) cubes of side 8δ have total volume below ε",
									Derive(func(e *Argument) {
										sameCube := e.Have(
											"a cube of radius 4δ has side 8δ",
											"(&2 * (&4 * δ)) ^ (n + 1) = (&8 * δ) ^ (n + 1)",
											RingNf(),
											ByArith())
										e.Show(
											"so their total volume is card(Z)·(8δ)ⁿ⁺¹",
											Simp(Fwd(sameCube)),
											By(small))
									})),
							))
						}))
					a.Show(
						"so K is null",
						By(positiveDimension, inVectors, finiteCovers, NullSetFiniteCubes.At(a.TermAs[Nat]("n + 1"), K)))
				})
		}),
})}
