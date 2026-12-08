// Coordinatewise open boxes form a basis and admit finite compact-cover refinements.

package euclidean_topology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/registry"
)

var OpenBoxDef = openBoxDefThm{family.Define(registry.DefEntry{
	Name:  "OpenBoxDef",
	Key:   "prop_5084f33cc0ed978a",
	Const: "euclidean_open_box",
	Type:  "num → (num → real) → (num → real) → set(num → real)",
	Dim:   "n",
	Reading: "Only the first n coordinates of the bounds are read; " +
		"their tails are arbitrary. Points are zero-padded n-vectors. If " +
		"n=0 every box is the singleton zero vector, whatever its bounds.",
	Equations: []string{
		"∀n:num. ∀a b:(num → real). " +
			"    euclidean_open_box⟨n⟩(a, b) = " +
			"    {x:num → real | vec⟨n⟩(x) ∧ (∀i:num. i < n ⇒ a(i) < x(i) ∧ x(i) < b(i))}",
	},
})}

// OpenBoxOpen — a coordinate box is a finite intersection of open sets.
var OpenBoxOpen = openBoxOpenThm{family.Add(registry.ProofEntry{
	Name: "OpenBoxOpen",
	Key:  "prop_9933dcb837474029",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a b:(num → real).",
		Conclusion: "euclidean_open_box⟨n⟩(a, b) ∈ euclidean_topology(n)",
	}, func(arg *Argument, n *Expr[Nat], a, b *Arrow[Nat, Real]) {
		type point = Fun[Nat, Real]
		T := arg.TermAs[Set[Set[point]]]("euclidean_topology(n)")
		S, spaceDef := arg.LetAs[Set[point]]("S", "⋃euclidean_topology(n)")
		V, preimages := arg.LetAs[Fun[Nat, Set[point]]](
			"V", "λi:num. preimage_on(S, λx:(num → real). x(i), ⟬a(i), b(i)⟭)")
		F, familyDef := arg.LetAs[Set[Set[point]]]("F", "insert(S, image(V, {i:num | i < n}))")
		indices := arg.TermAs[Set[Nat]]("{i:num | i < n}")
		image := arg.TermAs[Set[Set[point]]]("image(V, {i:num | i < n})")
		topology := arg.Have(
			"the Euclidean open sets form a topology",
			"is_topology(euclidean_topology(n))",
			By(EuclideanTopology.At(n)))
		carrier := arg.Have(
			"the Euclidean carrier is the set of n-vectors",
			"S = {x:(num → real) | vec⟨n⟩(x)}",
			By(spaceDef, EuclideanSpace.At(n)))
		ambient := arg.Have(
			"the Euclidean carrier is open",
			"S ∈ euclidean_topology(n)",
			By(carrier, EuclideanSpaceOpen.At(n)))
		finiteImage := arg.Have(
			"there are only finitely many coordinate preimages",
			"finite(image(V, {i:num | i < n}))",
			By(num_segment.FiniteBelowStrict.At(n), finite_set.FiniteImage.At(V, indices)))
		finite := arg.Have(
			"adjoining the carrier leaves a finite family",
			"finite(F)",
			By(familyDef, finiteImage, finite_set.FiniteInsert.At(S, image)))
		nonempty := arg.Have(
			"the family includes the carrier even in dimension zero",
			"F ≠ ∅",
			BySets(familyDef))
		allOpen := arg.Have(
			"every coordinate preimage is open",
			"∀i:num. V(i) ∈ euclidean_topology(n)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				interval := c.TermAs[Set[Real]]("⟬a(i), b(i)⟭")
				open := real_topology.OpenIntervalOpen.At(a.Apply(i), b.Apply(i))
				projection := c.Have(
					"the coordinate projection is continuous",
					"continuous_map(euclidean_topology(n), real_topology, λx:(num → real). x(i))",
					By(CoordinateContinuous.At(n, i)))
				c.Show(
					"take the open interval's preimage under the continuous projection",
					By(spaceDef, preimages, open, At(continuous.PreimageOpen.Read(projection), interval)))
			}))
		imageOpen := arg.Have(
			"the image only contains open sets",
			"image(V, {i:num | i < n}) ⊆ euclidean_topology(n)",
			By(allOpen, set_image.ImageSubsetIff.At(V, indices, T)))
		familyOpen := arg.Have(
			"every member of the family is open",
			"F ⊆ euclidean_topology(n)",
			By(familyDef, ambient, imageOpen, set_order.InsertSubset.At(image, T, S)))
		meet := arg.Have(
			"the nonempty finite intersection is open",
			"⋂F ∈ euclidean_topology(n)",
			By(finite, nonempty, familyOpen, At(topological_space.IntersOpen.Read(topology), F)))

		inPreimage := arg.Have(
			"a coordinate preimage imposes exactly one interval constraint on a vector",
			"∀i:num. ∀x:(num → real). x ∈ V(i) ⇔ vec⟨n⟩(x) ∧ a(i) < x(i) ∧ x(i) < b(i)",
			BySets(preimages, carrier))
		inFamily := arg.Have(
			"each active coordinate contributes its preimage to the family",
			"∀i:num. i < n ⇒ V(i) ∈ F",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				below := c.Assume()
				index := c.Have(
					"i is in the coordinate index set",
					"i ∈ {k:num | k < n}",
					BySets(below))
				U := c.TermAs[Set[point]]("V(i)")
				c.Show(
					"its preimage belongs to the enlarged image",
					By(familyDef, index, set_basic.InImage.At(V, indices, U), set_basic.InInsert.At(image, S, U)))
			}))
		hasCarrier := arg.Have(
			"the family includes the Euclidean carrier",
			"S ∈ F",
			BySets(familyDef))
		classify := arg.Have(
			"each family member is the carrier or a preimage for an active coordinate",
			"∀U:set(num → real). U ∈ F ⇒ U = S ∨ (∃i:num. i ∈ {k:num | k < n} ∧ U = V(i))",
			Derive(func(c *Argument) {
				U := c.FixAs[Set[point]]("U")
				member := c.Assume()
				c.Show(
					"a member of the image has an index as witness",
					By(member, familyDef, set_basic.InImage.At(V, indices, U), set_basic.InInsert.At(image, S, U)))
			}))
		box := arg.Have(
			"the intersection is the coordinate box",
			"euclidean_open_box⟨n⟩(a, b) = ⋂F",
			Derive(func(c *Argument) {
				c.Do(Simp(Fwd(set_basic.Extension)))
				x := c.FixAs[point]("x")
				inMeet := set_basic.InInters.At(F, x)
				c.Iff()
				c.Forward(
					"a point in the box belongs to every member of the family",
					func(d *Argument, inBox Fact) {
						conditions := d.Have(
							"a point in the box is a vector with all its coordinates in range",
							"vec⟨n⟩(x) ∧ (∀i:num. i < n ⇒ a(i) < x(i) ∧ x(i) < b(i))",
							BySets(inBox, At(OpenBoxDef, n, a, b)))
						inSpace := d.Have(
							"the point belongs to the carrier",
							"x ∈ S",
							BySets(carrier, conditions))
						every := d.Have(
							"the point lies in each set of the family",
							"∀U:set(num → real). U ∈ F ⇒ x ∈ U",
							Derive(func(e *Argument) {
								U := e.FixAs[Set[point]]("U")
								member := e.Assume()
								e.Cases(e.Term("U = S"))
								e.When(
									"the point belongs to the carrier",
									func(f *Argument, isCarrier Fact) {
										f.Show(
											"use the vector condition of the box",
											By(isCarrier, inSpace))
									})
								e.Otherwise(
									"a coordinate preimage uses the matching coordinate constraint",
									func(f *Argument, other Fact) {
										i, which := f.ObtainAs[Nat](
											"U is the preimage for coordinate i",
											"∃i:num. i ∈ {k:num | k < n} ∧ U = V(i)",
											By(member, other, classify.At(U)),
											Named("i"))
										below := f.Have(
											"the preimage's index is below n",
											"i < n",
											BySets(which))
										f.Show(
											"the point has the required coordinate value",
											By(which, below, inPreimage.At(i, x), conditions))
									})
							}))
						d.Show(
							"the point is in the intersection",
							By(every, inMeet))
					})
				c.Backward(
					"the carrier and each coordinate preimage supply the box conditions",
					func(d *Argument, member Fact) {
						every := d.Have(
							"the point lies in every intersected set",
							"∀U:set(num → real). U ∈ F ⇒ x ∈ U",
							By(member, inMeet))
						inSpace := d.Have(
							"the point lies in the carrier",
							"x ∈ S",
							By(hasCarrier, every.At(S)))
						vector := d.Have(
							"the point is an n-vector",
							"vec⟨n⟩(x)",
							BySets(carrier, inSpace))
						gaps := d.Have(
							"each active coordinate lies between its bounds",
							"∀i:num. i < n ⇒ a(i) < x(i) ∧ x(i) < b(i)",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								below := e.Assume()
								member := e.Have(
									"the coordinate preimage belongs to the family",
									"V(i) ∈ F",
									By(below, inFamily.At(i)))
								hit := e.Have(
									"the point belongs to the coordinate preimage",
									"x ∈ V(i)",
									By(member, every.At(e.TermAs[Set[point]]("V(i)"))))
								e.Show(
									"read the two interval inequalities",
									By(hit, inPreimage.At(i, x)))
							}))
						d.Show(
							"the vector and all coordinate conditions give box membership",
							BySets(vector, gaps, At(OpenBoxDef, n, a, b)))
					})
			}))
		arg.Show(
			"the box is open as the finite intersection above",
			By(box, meet))
	}),
})}

var OpenBoxIntersection = openBoxIntersectionThm{family.Add(registry.ProofEntry{
	Name: "OpenBoxIntersection",
	Key:  "prop_989e40bb190effd8",
	Deps: []registry.EntryLike{OpenBoxDef, real_sup_inf.RealMaxDef, real_sup_inf.RealMinDef},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀a b c d:(num → real).",
		Hypotheses: []string{},
		Conclusion: "euclidean_open_box⟨n⟩(a, b) ∩ euclidean_open_box⟨n⟩(c, d) = " +
			"euclidean_open_box⟨n⟩((λi:num. max(a(i), c(i))), (λi:num. min(b(i), d(i))))",
	}, "Membership in both boxes means satisfying both lower and both upper bounds in each "+
		"active coordinate. Their maximum lower bound and minimum upper bound state exactly these "+
		"inequalities. The formula includes disjoint boxes without a nonemptiness assumption."),
})}

// OpenBoxBasis — every open set of ℝⁿ contains an open coordinate box
// about each of its points: a ball of radius r about the point lies in the
// set, and the box of half-width h = r/(n + 1) about the point lies in the
// ball, since an n-vector whose n coordinates lie within h of the point's
// lies within r of it (euclidean.CoordinateDistBound).
var OpenBoxBasis = openBoxBasisThm{family.Add(registry.ProofEntry{
	Name: "OpenBoxBasis",
	Key:  "prop_22c1263fee5c625d",
	Reading: "The bounds may be chosen with zero tails, but this is not imposed on the interface. " +
		"Only containment of the open box is claimed; its closure is not part of this statement.",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀x:(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "x ∈ U"},
		Conclusion: "∃a b:(num → real). x ∈ euclidean_open_box⟨n⟩(a, b) ∧ euclidean_open_box⟨n⟩(a, b) ⊆ U",
	},
		func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			x *Vec[Real, DimN],
			open, member Fact,
		) {
			vector := arg.Have(
				"x, a point of the open set U, is an n-vector",
				"vec⟨n⟩(x)",
				By(open, member, OpenIff.At(n, U)))
			r, radius := arg.ObtainAs[Real](
				"some ball about x lies in U",
				"∃r:real. &0 < r ∧ ∀y:(num → real). vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r ⇒ y ∈ U",
				By(open, member, OpenIff.At(n, U)))
			ball := arg.Conjuncts(
				radius,
				"the radius r is positive",
				"every n-vector within r of x lies in U")
			_, hDef := arg.LetAs[Real]("h", "r / (&n + &1)")
			a, aDef := arg.LetAs[Fun[Nat, Real]]("a", "λi:num. x(i) - h")
			b, bDef := arg.LetAs[Fun[Nat, Real]]("b", "λi:num. x(i) + h")
			centre := arg.Have(
				"x lies in the box: each coordinate x(i) lies strictly between x(i) - h and x(i) + h",
				"x ∈ euclidean_open_box⟨n⟩(a, b)",
				Unfold(OpenBoxDef),
				ByArith(aDef, bDef, hDef, ball[0], real_order_ring.NumNonneg.At(n), vector))
			inside := arg.Have(
				"the box lies in the ball of radius r about x, hence in U",
				"euclidean_open_box⟨n⟩(a, b) ⊆ U",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(c *Argument) {
					w := c.VecFixAs[Real, DimN]("w")
					box := c.Conjuncts(
						c.Unfolded(c.Assume(), OpenBoxDef),
						"w is an n-vector",
						"each coordinate of w below n lies between those of a and b")
					coordinates := c.Have(
						"each coordinate of w below n lies within h = r/(n + 1) of that of x",
						"∀i:num. i < n ⇒ |w(i) - x(i)| < r / (&n + &1)",
						c.ForEach(func(i *Expr[Nat]) Action {
							return ByArith(box[1].At(i), aDef, bDef, hDef)
						}))
					c.Show(
						"so w lies within r of x, in U",
						By(ball[1].At(w), box[0], ball[0], coordinates, euclidean.CoordinateDistBound.At(x, w, r)))
				}))
			arg.Take(a)
			arg.Take(b)
			arg.Show(
				"the box about x of half-width h is the box asked for",
				By(centre, inside))
		}),
})}

var CompactOpenBoxCover = compactOpenBoxCoverThm{family.Add(registry.ProofEntry{
	Name: "CompactOpenBoxCover",
	Key:  "prop_416a75b8a6ab1e8f",
	Reading: "This provides a finite union surrounding a compact embedded " +
		"image without asserting that the boxes intersect the image in a good cover.",
	Deps: []registry.EntryLike{OpenBoxBasis, OpenBoxOpen, compact.CompactInDef},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀K U:set(num → real).",
		Hypotheses: []string{"compact_in(euclidean_topology(n), K)", "U ∈ euclidean_topology(n)", "K ⊆ U"},
		Conclusion: "∃C:set(set(num → real)). " +
			"    finite(C) ∧ " +
			"    K ⊆ ⋃C ∧ " +
			"    ⋃C ⊆ U ∧ " +
			"    (∀B:set(num → real). B ∈ C ⇒ ∃a b:(num → real). B = euclidean_open_box⟨n⟩(a, b))",
	},
		"The boxes contained in U form an open cover of K by OpenBoxBasis. Compactness supplies a "+
			"finite subcover; every selected box lies in U. If K is empty the empty family suffices."),
})}
