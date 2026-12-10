// Local Lipschitz maps preserve null sets in equal dimensions, as does an
// exchange of two coordinates; adding zero coordinates gives the
// lower-dimensional image theorem.

package vec_null

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// LocallyLipschitzPreservesNull — a locally Lipschitz map from an open
// subset of ℝⁿ into ℝⁿ carries every null subset to a null set.
var LocallyLipschitzPreservesNull = locallyLipschitzPreservesNullThm{family.Add(registry.ProofEntry{
	Name: "LocallyLipschitzPreservesNull",
	Key:  "prop_d391e40d19ec629",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀U S:set(num → real). ∀f:((num → real) → (num → real)).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"S ⊆ U",
			"vec_null_set⟨n⟩(S)",
			"∀x:(num → real). " +
				"    x ∈ U ⇒ " +
				"    ∃V:set(num → real). " +
				"        V ∈ euclidean_topology(n) ∧ " +
				"        x ∈ V ∧ " +
				"        V ⊆ U ∧ " +
				"        lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨n⟩(y)}, vec_dist⟨n⟩, f)",
		},
		Conclusion: "vec_null_set⟨n⟩(image(f, S))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			fixed := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀V S:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"S ⊆ V",
					"vec_null_set⟨n⟩(S)",
					"lipschitz_map(V, vec_dist⟨n⟩, {x:num → real | vec⟨n⟩(x)}, vec_dist⟨n⟩, f)",
				},
				Conclusion: "vec_null_set⟨n⟩(image(f, S))",
			}, fixedLipschitzImageNull)
			return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat], U, S *Expr[Set[Fun[Nat, Real]]],
				f *Arrow2[Fun[Nat, Real], Nat, Real], openU, included, nullS, locallyLipschitz Fact,
			) {
				T := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
				subspace := a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), U)")
				A, neighbourhoods := a.LetAs[Set[Set[Fun[Nat, Real]]]]("A",
					"{V:set(num → real) | "+
						"    V ∈ euclidean_topology(n) ∧ "+
						"    V ⊆ U ∧ "+
						"    lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨n⟩(y)}, vec_dist⟨n⟩, f)}")
				relativelyOpen := a.Have(
					"the Lipschitz neighbourhoods are open in U",
					"A ⊆ subtopology(euclidean_topology(n), U)",
					Unfold(set_basic.SubsetDef),
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Fun[Nat, Real]]]("V")
						member := b.Assume()
						b.Do(BySets(member, neighbourhoods, topological_space.OpenInSubtopology.At(T, U, V)))
					}))
				cover := a.Have(
					"every point of U has a Lipschitz neighbourhood",
					"U ⊆ ⋃A",
					Unfold(set_basic.SubsetDef),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						member := b.Assume()
						_, neighbourhood := b.Unpack(GroupPremises(member, locallyLipschitz.At(x)))
						b.Do(BySets(neighbourhood, neighbourhoods))
					}))
				carrier := a.Have(
					"U is the carrier of its subspace topology",
					"⋃subtopology(euclidean_topology(n), U) = U",
					By(
						openU,
						set_order.MemberSubsetUnions.At(T, U),
						topological_space.SubtopologySpaceOfSubset.At(T, U)))
				lindelof := a.Have(
					"the second-countable subspace U is Lindelöf",
					"lindelof_space(subtopology(euclidean_topology(n), U))",
					By(
						euclidean_topology.EuclideanSecondCountable,
						countability.SecondCountableSubtopology.At(T, U),
						countability.SecondCountableImpLindelof.At(subspace)))
				coversCarrier := a.Have(
					"the neighbourhoods cover the subspace",
					"⋃subtopology(euclidean_topology(n), U) ⊆ ⋃A",
					BySets(carrier, cover))
				available := a.Unfolded(lindelof, countability.LindelofSpaceDef)
				D, subcover := a.Unpack(GroupPremises(relativelyOpen, coversCarrier, available.At(A)), "D")
				parts := a.Conjuncts(
					subcover,
					"the subcover uses Lipschitz neighbourhoods",
					"the subcover is countable",
					"the subcover covers the carrier")
				coversU := a.Have(
					"the countable subcover covers U",
					"U ⊆ ⋃D",
					BySets(carrier, parts[2]))
				g, pieces := a.LetAs[Fun[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]]]("g",
					"λV:set(num → real). image(f, S ∩ V)")
				B, images := a.LetAs[Set[Set[Fun[Nat, Real]]]]("B", "image(g, D)")
				piecesNull := a.Have(
					"the image of each intersection is null",
					"∀V:set(num → real). V ∈ D ⇒ vec_null_set⟨n⟩(image(f, S ∩ V))",
					Derive(func(b *Argument) {
						V := b.FixAs[Set[Fun[Nat, Real]]]("V")
						member := b.Assume()
						lip := b.Have(
							"f is Lipschitz on the selected neighbourhood",
							"lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨n⟩(y)}, vec_dist⟨n⟩, f)",
							BySets(member, parts[0], neighbourhoods))
						restricted := b.Have(
							"the intersection lies in both sets",
							"S ∩ V ⊆ S ∧ S ∩ V ⊆ V",
							BySets())
						piece := b.TermAs[Set[Fun[Nat, Real]]]("S ∩ V")
						nullPiece := b.Have(
							"the intersection is a subset of the null set S",
							"vec_null_set⟨n⟩(S ∩ V)",
							By(restricted, nullS, At(NullSubset, n, piece, S)))
						b.Do(By(restricted, nullPiece, lip, At(fixed, n, V, piece, f)))
					}))
				countable := a.Have(
					"the family of images is countable",
					"countable(B)",
					Simp(Fwd(images)),
					By(parts[1], At(cardinal.CountableImage, g, D)))
				allNull := a.Have(
					"each member of the image family is null",
					"∀W:set(num → real). W ∈ B ⇒ vec_null_set⟨n⟩(W)",
					Derive(func(b *Argument) {
						b.FixAs[Set[Fun[Nat, Real]]]("W")
						member := b.Assume()
						V, origin := b.Obtain(
							"choose the neighbourhood giving this image",
							"∃V:set(num → real). V ∈ D ∧ W = g(V)",
							BySets(member, images))
						parts := b.Conjuncts(
							origin,
							"the neighbourhood belongs to the subcover",
							"W is the image of its piece of S")
						b.Do(Simp(Fwd(parts[1]), Fwd(pieces)), By(parts[0], piecesNull.At(V)))
					}))
				imagesCover := a.Have(
					"these images cover f(S)",
					"image(f, S) ⊆ ⋃B",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("z")
						inImage := b.Assume()
						_, origin := b.Obtain(
							"select a preimage in S",
							"∃x:(num → real). x ∈ S ∧ z = f(x)",
							BySets(inImage))
						V, located := b.Obtain(
							"select a neighbourhood containing the preimage",
							"∃V:set(num → real). V ∈ D ∧ x ∈ V",
							BySets(origin, included, coversU))
						piece := b.TermAs[Set[Fun[Nat, Real]]]("image(f, S ∩ V)")
						member := b.Have(
							"the selected image belongs to the countable family",
							"image(f, S ∩ V) ∈ B",
							Simp(Fwd(images)),
							By(Normalized, located, pieces, At(set_image.FunInImage, g, D, V)))
						inside := b.Have(
							"the image contains z",
							"z ∈ image(f, S ∩ V)",
							BySets(origin, located))
						b.Do(Simp(Fwd(set_basic.InUnions)))
						b.Take(piece)
						b.Do(By(member, inside))
					}))
				nullUnion := a.Have(
					"the union of the image family is null",
					"vec_null_set⟨n⟩(⋃B)",
					By(countable, allNull, At(NullCountableUnion, n, B)))
				a.Do(By(
					imagesCover,
					nullUnion,
					At(NullSubset, n,
						a.TermAs[Set[Fun[Nat, Real]]]("image(f, S)"), a.TermAs[Set[Fun[Nat, Real]]]("⋃B"))))
			})
		}),
})}

// fixedLipschitzImageNull — a map Lipschitz on V carries a null subset S of V to a null set: in
// dimension zero S and its image are empty, and in positive dimension the cubes of a cover of S,
// enlarged by a fixed factor, cover f(S). The locally Lipschitz theorem applies it on each
// neighbourhood of a countable cover.
func fixedLipschitzImageNull(a *Argument, n *Expr[Nat], V, S *Expr[Set[Fun[Nat, Real]]],
	f *Arrow2[Fun[Nat, Real], Nat, Real], included, nullS, lipschitz Fact,
) {
	a.Cases(a.TermAs[Bool]("n = 0"))
	a.When(
		"in dimension zero both the source and its image are empty",
		func(b *Argument, zero Fact) {
			empty := b.Have(
				"a null set in dimension zero is empty",
				"S = ∅",
				By(zero, nullS, NullZeroDimension.At(S)))
			emptyImage := b.Have(
				"the image of the empty set is empty",
				"image(f, S) = ∅",
				BySets(empty))
			b.Do(Simp(Fwd(emptyImage)), By(NullEmpty))
		})
	a.Otherwise(
		"in positive dimension, enlarge each cube by a fixed factor",
		func(b *Argument, nonzero Fact) {
			parts := b.Conjuncts(
				b.Unfolded(lipschitz, complete_metric.LipschitzMap),
				"f maps V into the vector carrier",
				"f has a Lipschitz constant on V")
			positive := b.Have(
				"the dimension is positive",
				"0 < n",
				By(nonzero, nat_order.PosIffNonzero))
			b.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(positive)), SplitConj(
				Case(
					"the image lies in the vector carrier",
					BySets(parts[0], included)),
				Case(
					"the image has cube covers of arbitrarily small volume: "+
						"the cubes of a cover of S enlarged by a fixed factor",
					Derive(func(c *Argument) {
						lipschitzImageCover(c, n, included, nullS, positive, parts[0], parts[1])
					})),
			))
		})
}

// lipschitzImageCover closes the cube-cover clause for f(S) by a cover of S, its radii times L.
func lipschitzImageCover(
	a *Argument,
	n *Expr[Nat],
	included, nullS, positiveDimension, mapsInto, hasBound Fact,
) {
	a.FixAs[Real]("ε")
	positive := a.Assume()
	_, bounded := a.Unpack(hasBound, "k")
	factor, factorDef := a.LetAs[Real]("L", "&2 * &n * |k| + &1")
	positiveFactor := a.Have(
		"the radius multiplier is positive, the added 1 keeping it so when k is 0",
		"&0 < L",
		ByArith(factorDef))
	t, power := a.LetAs[Real]("t", "L ^ n")
	positivePower := a.Have(
		"the volume multiplier is positive",
		"&0 < t",
		By(Normalized, power, positiveFactor, real_pow.PowPos.At(factor, n)))
	covers := a.Have(
		"the source admits cube covers of arbitrarily small volume",
		Statement{
			Binders:    "∀δ:real.",
			Hypotheses: []string{"&0 < δ"},
			Conclusion: "∃c:(num → num → real). ∃r:(num → real). ∃s:real. " +
				"    (∀j:num. vec⟨n⟩(c(j)) ∧ &0 ≤ r(j)) ∧ " +
				"    (∀x:(num → real). x ∈ S ⇒ ∃j:num. ∀i:num. i < n ⇒ |x(i) - c(j, i)| < r(j)) ∧ " +
				"    real_sums(λj:num. (&2 * r(j)) ^ n, s) ∧ " +
				"    s < δ",
		},
		By(nullS, positiveDimension, NullSetPositiveDimension.At(n, a.TermAs[Set[Fun[Nat, Real]]]("S"))))
	reduced := a.Have(
		"the reduced volume budget is positive",
		"&0 < ε / t",
		ByArith(positivePower, positive))
	_, _, s, original := a.Unpack3(
		GroupPremises(reduced, covers.At(a.TermAs[Real]("ε / t"))), "c", "r", "s")
	coverParts := a.Conjuncts(
		original,
		"the original centres and radii belong to their carriers",
		"the original cubes cover S",
		"the original volumes sum to s",
		"s is below the reduced budget")
	_, cell := a.LetAs[Fun2[Nat, Fun[Nat, Real], Bool]]("P",
		"λj:num. λx:(num → real). x ∈ S ∧ (∀i:num. i < n ⇒ |x(i) - c(j, i)| < r(j))")
	centres := a.Have(
		"each source cube has a centre for its enlarged image cube",
		"∀j:num. ∃d:(num → real). "+
			"    vec⟨n⟩(d) ∧ (∀x:(num → real). P(j, x) ⇒ ∀i:num. i < n ⇒ |f(x, i) - d(i)| < L * r(j))",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("j")
			b.Cases(b.TermAs[Bool]("∃y:(num → real). P(j, y)"))
			b.When(
				"centre a nonempty image cell at the image of one of its points",
				func(e *Argument, nonempty Fact) {
					y, inCell := e.Unpack(nonempty, "y")
					inV := e.Have(
						"the centre preimage lies in V",
						"y ∈ V",
						BySets(inCell, cell, included))
					e.Take(e.TermAs[Fun[Nat, Real]]("f(y)"))
					e.Do(SplitConj(
						Case(
							"the centre lies in the vector carrier",
							BySets(inV, mapsInto.At(y))),
						Case(
							"points in the same source cube map within the enlarged radius",
							Derive(func(g *Argument) {
								lipschitzCubeImageBound(g, n, y, inV, inCell, cell, included, positiveDimension, bounded, factorDef)
							})),
					))
				})
			b.Otherwise(
				"use the origin as the centre for an empty cell",
				func(e *Argument, empty Fact) {
					e.Take(e.TermAs[Fun[Nat, Real]]("λi:num. &0"))
					e.Do(SplitConj(
						Case(
							"the origin lies in the vector carrier",
							Unfold(vec_space.VecDef)),
						Case(
							"the empty cell has no points to cover",
							By(Normalized, empty)),
					))
				})
		}))
	d, enlarged := a.Obtain(
		"choose the enlarged cube centres",
		"∃d:(num → num → real). ∀j:num. "+
			"    vec⟨n⟩(d(j)) ∧ (∀x:(num → real). P(j, x) ⇒ ∀i:num. i < n ⇒ |f(x, i) - d(j, i)| < L * r(j))",
		By(centres))
	a.Take(d)
	a.Take(a.TermAs[Fun[Nat, Real]]("λj:num. L * r(j)"))
	a.Take(a.TermAs[Real]("t * s"))
	a.Do(SplitConjAll(
		Case(
			"the chosen centres lie in the vector carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Do(By(enlarged.At(j)))
			})),
		Case(
			"the enlarged radii are nonnegative",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Do(ByArith(coverParts[0].At(j), positiveFactor))
			})),
		Case(
			"the enlarged cubes cover the image",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("z")
				inImage := b.Assume()
				x, source := b.Obtain(
					"choose a preimage in S",
					"∃x:(num → real). x ∈ S ∧ z = f(x)",
					BySets(inImage))
				parts := b.Conjuncts(
					source,
					"x lies in the source set",
					"z is the image of x")
				j, originalCell := b.Obtain(
					"choose an original cube containing x",
					"∃j:num. ∀i:num. i < n ⇒ |x(i) - c(j, i)| < r(j)",
					By(parts[0], coverParts[1].At(x)))
				inside := b.Have(
					"x belongs to the selected source cell",
					"P(j, x)",
					Simp(Fwd(cell)),
					By(parts[0], originalCell))
				b.Take(j)
				b.Do(Simp(Fwd(parts[1])), By(inside, enlarged.At(j)))
			})),
		Case(
			"the enlarged volumes sum to the original total times the volume multiplier",
			Derive(func(b *Argument) {
				reassociate := b.Have(
					"factor the radius multiplier from the diameter",
					"∀j:num. &2 * (L * r(j)) = L * (&2 * r(j))",
					StripQuant(),
					ByArith())
				originalPowers := b.Simplified(coverParts[2], Fwd(real_pow.MulPowDistrib))
				b.Do(Simp(Fwd(reassociate), Fwd(real_pow.MulPowDistrib), Fwd(power)), By(
					originalPowers,
					At(real_series.SumsScale, b.TermAs[Fun[Nat, Real]]("λj:num. &2 ^ n * r(j) ^ n"), s,
						b.TermAs[Real]("L ^ n"))))
			})),
		Case(
			"the scaled total is below ε",
			ByArith(
				positivePower,
				coverParts[3],
				At(real_order_field.LessThanDivMulLeft, s, a.TermAs[Real]("ε"), t))),
	))
}

// lipschitzCubeImageBound closes |f(x)(i) − f(y)(i)| < L·r(j) for x in y's cell P(j) and i < n.
func lipschitzCubeImageBound(a *Argument, n *Expr[Nat], y Term, yInV, yInCell, cell,
	included, positiveDimension, bounded, factorDef Fact,
) {
	x := a.FixAs[Fun[Nat, Real]]("x")
	xInCell := a.Assume()
	xParts := a.Conjuncts(
		a.Simplified(xInCell, Fwd(cell)),
		"x lies in S",
		"x lies inside the source cube")
	yParts := a.Conjuncts(
		a.Simplified(yInCell, Fwd(cell)),
		"y lies in S",
		"y lies inside the source cube")
	xInV := a.Have(
		"x lies in the Lipschitz neighbourhood",
		"x ∈ V",
		BySets(xParts[0], included))
	positiveRadius := a.Have(
		"a cube containing a point has positive radius",
		"&0 < r(j)",
		ByArith(xParts[1].At(a.TermAs[Nat]("0")), positiveDimension))
	coordinateDistances := a.Have(
		"each coordinate difference is bounded by the diameter",
		"∀i:num. i < n ⇒ |(x - y)(i)| ≤ &2 * r(j)",
		Derive(func(b *Argument) {
			i := b.FixAs[Nat]("i")
			below := b.Assume()
			b.Do(Simp(Fwd(vec_space.VecSubDef.Inst[Real]())), ByArith(xParts[1].At(i), yParts[1].At(i), below))
		}))
	inputDistance := a.Have(
		"Euclidean distance is bounded by n diameters",
		"dist⟨n⟩(x, y) ≤ &n * (&2 * r(j))",
		By(
			coordinateDistances,
			At(euclidean.VecDistDef, n, x, y),
			At(
				euclidean.CoordinateNormBound, n, a.TermAs[Fun[Nat, Real]]("x - y"), a.TermAs[Real]("&2 * r(j)"))))
	nonnegativeDistance := a.Have(
		"the source distance is nonnegative",
		"&0 ≤ dist⟨n⟩(x, y)",
		By(
			Normalized,
			At(euclidean.VecDistDef, n, x, y),
			At(euclidean.NormNonneg, n, a.TermAs[Fun[Nat, Real]]("x - y"))))
	outputDistance := a.Have(
		"the image distance is strictly below the enlarged radius",
		"dist⟨n⟩(f(x), f(y)) < L * r(j)",
		ByArith(
			xInV,
			yInV,
			positiveRadius,
			inputDistance,
			nonnegativeDistance,
			factorDef,
			bounded.At(x, y)))
	i := a.FixAs[Nat]("i")
	below := a.Assume()
	fx := a.TermAs[Fun[Nat, Real]]("f(x)")
	fy := a.TermAs[Fun[Nat, Real]]("f(y)")
	a.Do(ByArith(
		outputDistance,
		below,
		At(euclidean.VecDistDef, n, fx, fy),
		At(euclidean.ComponentLeNorm, n, i, a.TermAs[Fun[Nat, Real]]("f(x) - f(y)")),
		vec_space.VecSubDef.At(a.TermAs[Op[Real]]("real_sub"), fx, fy, i)))
}

// NullSwapCoordinates — exchanging two active coordinates preserves nullness.
var NullSwapCoordinates = nullSwapCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "NullSwapCoordinates",
	Key:  "prop_c064d371c04fc9df",
	Build: family.Theorem(Statement{
		Binders: "∀n i j:num. ∀S:set(num → real).",
		Hypotheses: []string{
			"i < n",
			"j < n",
			"vec_null_set⟨n⟩(S)",
		},
		Conclusion: "vec_null_set⟨n⟩(image(«swap», S))",
		Abbrev: Abbrev{
			{Name: "swap", Text: "λx:(num → real). λk:num. x(COND(k = i, j, COND(k = j, i, k)))"},
		},
	}, func(
		a *Argument,
		n, i, j *Expr[Nat],
		S *Expr[Set[Fun[Nat, Real]]],
		iActive, jActive, nullS Fact,
	) {
		swapVector := a.Have(
			"the exchange fixes each coordinate outside the active range",
			"∀x:(num → real). vec⟨n⟩(x) ⇒ vec⟨n⟩(«swap»(x))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("x")
				vector := b.Assume()
				zeroPast := b.Unfolded(vector, vec_space.VecDef)
				b.Do(Unfold(vec_space.VecDef))
				k := b.FixAs[Nat]("k")
				past := b.Assume()
				b.Do(ByArith(zeroPast.At(k), iActive, jActive, past))
			}))
		swapIndex := a.Have(
			"the exchange also takes active indices to active indices",
			"∀k:num. k < n ⇒ COND(k = i, j, COND(k = j, i, k)) < n",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				active := b.Assume()
				b.Do(ByArith(iActive, jActive, active))
			}))
		preimages := a.Have(
			"a point of the image is the exchange of a point of S",
			"∀y:(num → real). y ∈ image(«swap», S) ⇒ ∃x:(num → real). x ∈ S ∧ y = «swap»(x)",
			BySets())
		positive := a.Have(
			"an active index makes the dimension positive",
			"0 < n",
			ByArith(iActive))
		clause := a.Conjuncts(
			a.Simplified(nullS, Fwd(NullSetPositiveDimension), Fwd(positive)),
			"S lies in the vector carrier",
			"S admits cube covers of arbitrarily small volume")
		a.Do(Simp(Fwd(NullSetPositiveDimension), Fwd(positive)), SplitConj(
			Case(
				"the image lies in the carrier",
				Derive(func(b *Argument) {
					b.Do(Unfold(set_basic.SubsetDef))
					y := b.FixAs[Fun[Nat, Real]]("y")
					inImage := b.Assume()
					x, preimage := b.UnpackAs[Fun[Nat, Real]](GroupPremises(inImage, preimages.At(y)), "x")
					preimageParts := b.Conjuncts(
						preimage,
						"x belongs to S",
						"y is its exchange")
					vector := b.Have(
						"the original point is a vector",
						"vec⟨n⟩(x)",
						BySets(clause[0], preimageParts[0]))
					swapped := b.Have(
						"its exchange is a vector",
						"vec⟨n⟩(«swap»(x))",
						By(vector, swapVector.At(x)))
					b.Do(preimageParts[1].Rw(), BySets(swapped))
				})),
			Case(
				"the exchanged cover keeps the radii and the total volume",
				Derive(func(b *Argument) {
					ε := b.FixAs[Real]("ε")
					budget := b.Assume()
					_, r, s, cover := b.Unpack3(GroupPremises(budget, clause[1].At(ε)), "c", "r", "s")
					old := b.Conjuncts(
						cover,
						"the original centres are vectors",
						"the original radii are nonnegative",
						"the original cubes cover S",
						"the series of cube volumes sums to s",
						"the total is below ε")
					b.Take(b.TermAs[Fun2[Nat, Nat, Real]]("λl:num. «swap»(c(l))"))
					b.Take(r)
					b.Take(s)
					b.Do(SplitConjAll(
						Case(
							"the exchanged centres are vectors",
							Derive(func(d *Argument) {
								l := d.FixAs[Nat]("l")
								centre := d.TermAs[Fun[Nat, Real]]("c(l)")
								d.Do(By(old[0].At(l), swapVector.At(centre)))
							})),
						Case(
							"the original radii remain nonnegative",
							Derive(func(d *Argument) {
								l := d.FixAs[Nat]("l")
								d.Do(By(old[1].At(l)))
							})),
						Case(
							"the exchanged cubes cover the image",
							Derive(func(d *Argument) {
								y := d.FixAs[Fun[Nat, Real]]("y")
								inImage := d.Assume()
								x, preimage := d.UnpackAs[Fun[Nat, Real]](GroupPremises(inImage, preimages.At(y)), "x")
								preimageParts := d.Conjuncts(
									preimage,
									"x belongs to S",
									"y is its exchange")
								l, inCube := d.ObtainAs[Nat](
									"choose an original cube containing x",
									"∃l:num. ∀k:num. k < n ⇒ |x(k) - c(l, k)| < r(l)",
									By(old[2].At(x), preimageParts[0]))
								d.Take(l)
								k := d.FixAs[Nat]("k")
								active := d.Assume()
								d.Do(preimageParts[1].Rw(), By(
									active,
									swapIndex.At(k),
									inCube.At(d.TermAs[Nat]("COND(k = i, j, COND(k = j, i, k))"))))
							})),
						Case(
							"the unchanged cube volumes still sum to s",
							By(old[3])),
						Case(
							"the same total is below ε",
							By(old[4])),
					))
				})),
		))
	}),
})}

// LowerDimensionalImageNull — a locally Lipschitz map into a higher
// dimensional Euclidean space has null image.
var LowerDimensionalImageNull = lowerDimensionalImageNullThm{family.Add(registry.ProofEntry{
	Name: "LowerDimensionalImageNull",
	Key:  "prop_44cb033a3145dda3",
	Build: family.Theorem(Statement{
		Binders: "∀a b:num. ∀U:set(num → real). ∀f:((num → real) → (num → real)).",
		Hypotheses: []string{
			"a < b",
			"U ∈ euclidean_topology(a)",
			"∀x:(num → real). " +
				"    x ∈ U ⇒ " +
				"    ∃V:set(num → real). " +
				"        V ∈ euclidean_topology(a) ∧ " +
				"        x ∈ V ∧ " +
				"        V ⊆ U ∧ " +
				"        lipschitz_map(V, vec_dist⟨a⟩, {y:num → real | vec⟨b⟩(y)}, vec_dist⟨b⟩, f)",
		},
		Conclusion: "vec_null_set⟨b⟩(image(f, U))",
	},
		func(
			d *Argument,
			a, b *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			f *Arrow2[Fun[Nat, Real], Nat, Real],
			lower, openU, local Fact,
		) {
			_, projection := d.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("p",
				"λx:(num → real). λi:num. COND(i < a, x(i), &0)")
			_, cylinder := d.LetAs[Fun[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]]]]("W",
				"λV:set(num → real). {x:num → real | vec⟨b⟩(x) ∧ p(x) ∈ V}")
			F, extension := d.LetAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("F", "λx:(num → real). f(p(x))")
			vector, fixed, distance := coordinateProjection(d, a, b, lower, projection)
			openCylinder := coordinateCylinderOpen(d, cylinder, vector, distance)
			lifted := coordinateCylinderLipschitz(d, a, cylinder, extension, distance)
			localExtension := d.Have(
				"the extension is locally Lipschitz on the cylinder over U",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ W(U)"},
					Conclusion: "∃T:set(num → real). " +
						"    T ∈ euclidean_topology(b) ∧ " +
						"    x ∈ T ∧ " +
						"    T ⊆ W(U) ∧ " +
						"    lipschitz_map(T, vec_dist⟨b⟩, {y:num → real | vec⟨b⟩(y)}, vec_dist⟨b⟩, F)",
				},
				Derive(func(e *Argument) {
					e.FixAs[Fun[Nat, Real]]("x")
					inCylinder := e.Assume()
					projected := e.Have(
						"the projected point belongs to U",
						"p(x) ∈ U",
						BySets(inCylinder, cylinder))
					V, neighbourhood := e.Unpack(
						GroupPremises(projected, local.At(e.TermAs[Fun[Nat, Real]]("p(x)"))), "V")
					parts := e.Conjuncts(
						neighbourhood,
						"V is open",
						"the projected point lies in V",
						"V lies in U",
						"f is Lipschitz on V")
					e.Take(e.TermAs[Set[Fun[Nat, Real]]]("W(V)"))
					e.Do(SplitConjAll(
						Case(
							"the lifted neighbourhood is open",
							By(parts[0], openCylinder.At(V))),
						Case(
							"the lifted neighbourhood contains x",
							BySets(inCylinder, parts[1], cylinder)),
						Case(
							"the lifted neighbourhood lies in the outer cylinder",
							BySets(parts[2], cylinder)),
						Case(
							"the extension is Lipschitz there",
							By(parts[3], lifted.At(V))),
					))
				}))
			vectors := d.Have(
				"U consists of a-vectors",
				"∀x:(num → real). x ∈ U ⇒ vec⟨a⟩(x)",
				By(openU, euclidean_topology.OpenIff.At(a, U)))
			inside := d.Have(
				"U lies in the lower-dimensional coordinate subspace",
				"U ⊆ {x:num → real | vec⟨a⟩(x)}",
				BySets(vectors))
			subspace := d.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨a⟩(x)}")
			nullU := d.Have(
				"U is null in dimension b",
				"vec_null_set⟨b⟩(U)",
				By(inside, lower, At(NullCoordinateSubspace, a, b), At(NullSubset, b, U, subspace)))
			openWU := d.Have(
				"the outer cylinder is open",
				"W(U) ∈ euclidean_topology(b)",
				By(openU, openCylinder.At(U)))
			included := d.Have(
				"U lies in its cylinder",
				"U ⊆ W(U)",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(e *Argument) {
					x := e.FixAs[Fun[Nat, Real]]("x")
					member := e.Assume()
					fixedVector := e.Have(
						"x is a b-vector fixed by projection",
						"vec⟨b⟩(x) ∧ p(x) = x",
						ByArith(
							member,
							lower,
							vectors.At(x),
							fixed.At(x),
							At(vec_space.VecMono.Inst[Real](), e.TermAs[Real]("&0"), a, b, x)))
					e.Do(BySets(member, fixedVector, cylinder))
				}))
			nullImage := d.Have(
				"the extension maps the null subset U to a null set",
				"vec_null_set⟨b⟩(image(F, U))",
				By(
					openWU,
					included,
					nullU,
					localExtension,
					At(LocallyLipschitzPreservesNull, b, d.TermAs[Set[Fun[Nat, Real]]]("W(U)"), U, F)))
			sameImage := d.Have(
				"the extension and f have the same image on U",
				"image(F, U) = image(f, U)",
				Derive(func(e *Argument) {
					agree := e.Have(
						"the extension agrees with f where projection fixes the source",
						"∀x:(num → real). x ∈ U ⇒ F(x) = f(x)",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							member := c.Assume()
							c.Do(Simp(Fwd(extension)), By(Normalized, member, vectors.At(x), fixed.At(x)))
						}))
					e.Do(By(agree, At(set_image.ImageCongruence, F, f, U)))
				}))
			d.Do(nullImage.Simp(Fwd(sameImage)), By(nullImage))
		}),
})}

// coordinateProjection — the truncation p of ℝᵇ to its first a coordinates takes values in the
// a-vectors, fixes every a-vector, and stretches distances by at most a + 1: what carrying f to
// the cylinder over U needs of it.
func coordinateProjection(
	d *Argument,
	a, b *Expr[Nat],
	lower, projection Fact,
) (Fact, Fact, Fact) {
	vector := d.Have(
		"truncating a sequence makes it an a-vector",
		"∀x:(num → real). vec⟨a⟩(p(x))",
		Derive(func(e *Argument) {
			e.FixAs[Fun[Nat, Real]]("x")
			e.Do(Simp(Fwd(vec_space.VecDef.Inst[Real]())))
			e.FixAs[Nat]("i")
			trailing := e.Assume()
			e.Show(
				"from a on the test i < a fails, so the coordinate is zero",
				Simp(Fwd(projection)),
				ByArith(Normalized, trailing))
		}))
	fixed := d.Have(
		"truncation fixes every a-vector",
		"∀x:(num → real). vec⟨a⟩(x) ⇒ p(x) = x",
		Derive(func(e *Argument) {
			x := e.FixAs[Fun[Nat, Real]]("x")
			inSource := e.Assume()
			e.Do(Funext())
			e.FixAs[Nat]("i")
			e.Cases(e.TermAs[Bool]("i < a"))
			e.When(
				"truncation keeps the active coordinates",
				Simp(Fwd(projection)),
				Basic())
			e.Otherwise(
				"the trailing coordinates are already zero",
				func(f *Argument, trailing Fact) {
					f.Do(Simp(Fwd(projection)), ByArith(
						inSource,
						trailing,
						At(vec_space.VecDef.Inst[Real](), f.TermAs[Real]("&0"), a, x)))
				})
		}))
	distance := d.Have(
		"projection scales distances by at most a + 1, a crude coordinate bound "+
			"(truncation is nonexpansive); the 1 keeps r/(a + 1) defined at a = 0",
		"∀x y:(num → real). dist⟨a⟩(p(x), p(y)) ≤ (&a + &1) * dist⟨b⟩(x, y)",
		Derive(func(e *Argument) {
			x := e.FixAs[Fun[Nat, Real]]("x")
			y := e.FixAs[Fun[Nat, Real]]("y")
			coordinates := e.Have(
				"each retained coordinate difference is bounded by the b-distance",
				"∀i:num. i < a ⇒ |(p(x) - p(y))(i)| ≤ dist⟨b⟩(x, y)",
				Derive(func(f *Argument) {
					i := f.FixAs[Nat]("i")
					below := f.Assume()
					f.Do(Simp(Fwd(vec_space.VecSubDef.Inst[Real]()), Fwd(projection)), ByArith(
						below,
						lower,
						At(euclidean.ComponentLeNorm, b, i, f.TermAs[Fun[Nat, Real]]("x - y")),
						At(euclidean.VecDistDef, b, x, y),
						vec_space.VecSubDef.At(f.TermAs[Op[Real]]("real_sub"), x, y, i)))
				}))
			px := e.TermAs[Fun[Nat, Real]]("p(x)")
			py := e.TermAs[Fun[Nat, Real]]("p(y)")
			sourceDistance := e.TermAs[Real]("dist⟨b⟩(x, y)")
			projected := e.Have(
				"sum the active coordinate bounds to control the projected distance",
				"dist⟨a⟩(p(x), p(y)) ≤ &a * dist⟨b⟩(x, y)",
				By(
					coordinates,
					At(euclidean.VecDistDef, a, px, py),
					At(euclidean.CoordinateNormBound, a, e.TermAs[Fun[Nat, Real]]("p(x) - p(y)"), sourceDistance)))
			nonnegative := e.Have(
				"the source distance is nonnegative",
				"&0 ≤ dist⟨b⟩(x, y)",
				By(
					Normalized,
					At(euclidean.VecDistDef, b, x, y),
					At(euclidean.NormNonneg, b, e.TermAs[Fun[Nat, Real]]("x - y"))))
			e.Do(ByArith(projected, nonnegative))
		}))
	return vector, fixed, distance
}

// coordinateCylinderOpen — the cylinder W(V) over an open V of ℝᵃ is open in ℝᵇ: a ball about the
// projection of a point, of radius r, lifts to a ball of radius r/(a + 1) about the point.
func coordinateCylinderOpen(d *Argument, cylinder, vector, distance Fact) Fact {
	return d.Have(
		"cylinders over open a-sets are open in dimension b",
		"∀V:set(num → real). V ∈ euclidean_topology(a) ⇒ W(V) ∈ euclidean_topology(b)",
		Derive(func(e *Argument) {
			e.FixAs[Set[Fun[Nat, Real]]]("V")
			open := e.Assume()
			e.Do(Simp(Fwd(euclidean_topology.OpenIff)), SplitConj(
				Case(
					"the cylinder lies in the ambient vector carrier",
					Derive(func(f *Argument) {
						f.FixAs[Fun[Nat, Real]]("x")
						member := f.Assume()
						f.Do(BySets(member, cylinder))
					})),
				Case(
					"the cylinder contains a ball about each of its points: a "+
						"ball of V about the projection, its radius divided by a + 1",
					Derive(func(f *Argument) {
						x := f.FixAs[Fun[Nat, Real]]("x")
						member := f.Assume()
						inV := f.Have(
							"the projected centre lies in V",
							"p(x) ∈ V",
							BySets(member, cylinder))
						parts := f.Conjuncts(
							f.Simplified(open, Fwd(euclidean_topology.OpenIff)),
							"V lies in the source carrier",
							"V contains a ball about each of its points")
						r, ball := f.Unpack(GroupPremises(inV, parts[1].At(f.TermAs[Fun[Nat, Real]]("p(x)"))), "r")
						ballParts := f.Conjuncts(
							ball,
							"the source radius is positive",
							"the source ball lies inside V")
						δ := f.TermAs[Real]("r / (&a + &1)")
						factor := f.TermAs[Real]("&a + &1")
						f.Take(δ)
						f.Do(SplitConj(
							Case(
								"the lifted radius is positive",
								ByArith(ballParts[0])),
							Case(
								"points of the lifted ball project into V",
								Derive(func(g *Argument) {
									y := g.FixAs[Fun[Nat, Real]]("y")
									near := g.Assume()
									rescaled := g.Have(
										"rescaling the lifted radius gives the original radius",
										"r / (&a + &1) * (&a + &1) = r",
										ByArith(At(real_order_field.EqDivMulLeft, δ, r, factor)))
									projectedNear := g.Have(
										"the projected point lies within the source radius",
										"dist⟨a⟩(p(x), p(y)) < r",
										ByArith(
											rescaled,
											near,
											distance.At(x, y),
											real_order_ring.LessThanMulLeft.At(factor, g.TermAs[Real]("dist⟨b⟩(x, y)"), δ)))
									py := g.TermAs[Fun[Nat, Real]]("p(y)")
									projectedMember := g.Have(
										"the source ball puts p(y) in V",
										"p(y) ∈ V",
										By(projectedNear, vector.At(y), ballParts[1].At(py)))
									g.Do(BySets(projectedMember, cylinder, near))
								})),
						))
					})),
			))
		}))
}

// coordinateCylinderLipschitz — where f is Lipschitz on V, its extension F = f ∘ p is Lipschitz on
// the cylinder W(V), its constant multiplied by a + 1.
func coordinateCylinderLipschitz(
	d *Argument,
	a *Expr[Nat],
	cylinder, extension, distance Fact,
) Fact {
	return d.Have(
		"the extension is Lipschitz on cylinders over Lipschitz neighbourhoods",
		Statement{
			Binders: "∀V:set(num → real).",
			Hypotheses: []string{
				"lipschitz_map(V, vec_dist⟨a⟩, {y:num → real | vec⟨b⟩(y)}, vec_dist⟨b⟩, f)",
			},
			Conclusion: "lipschitz_map(W(V), vec_dist⟨b⟩, {y:num → real | vec⟨b⟩(y)}, vec_dist⟨b⟩, F)",
		},
		Derive(func(e *Argument) {
			e.FixAs[Set[Fun[Nat, Real]]]("V")
			lip := e.Assume()
			parts := e.Conjuncts(
				e.Unfolded(lip, complete_metric.LipschitzMap),
				"f maps V into the ambient carrier",
				"f has a Lipschitz bound on V")
			e.Do(Simp(Fwd(complete_metric.LipschitzMap)), SplitConj(
				Case(
					"the extension takes values in the ambient carrier",
					Derive(func(g *Argument) {
						g.FixAs[Fun[Nat, Real]]("x")
						member := g.Assume()
						source := g.Have(
							"the projected point lies in V",
							"p(x) ∈ V",
							BySets(member, cylinder))
						g.Do(Simp(Fwd(extension)), By(source, parts[0].At(g.TermAs[Fun[Nat, Real]]("p(x)"))))
					})),
				Case(
					"the extension has the Lipschitz bound |k|·(a + 1) on the cylinder",
					Derive(func(g *Argument) {
						_, bound := g.Unpack(parts[1], "k")
						g.Take(g.TermAs[Real]("|k| * (&a + &1)"))
						x := g.FixAs[Fun[Nat, Real]]("x")
						y := g.FixAs[Fun[Nat, Real]]("y")
						both := g.Assume()
						projected := g.Have(
							"both projected points lie in V",
							"p(x) ∈ V ∧ p(y) ∈ V",
							BySets(both, cylinder))
						px := g.TermAs[Fun[Nat, Real]]("p(x)")
						py := g.TermAs[Fun[Nat, Real]]("p(y)")
						nonnegative := g.Have(
							"the projected distance is nonnegative",
							"&0 ≤ dist⟨a⟩(p(x), p(y))",
							By(
								At(euclidean.VecDistDef, a, px, py),
								At(euclidean.NormNonneg, a, g.TermAs[Fun[Nat, Real]]("p(x) - p(y)"))))
						g.Do(Simp(Fwd(extension)), ByArith(projected, nonnegative, bound.At(px, py), distance.At(x, y)))
					})),
			))
		}))
}
