// permutation_transport.go — pairs of sets transported along a permutation of
// the type: the transport along the inverse undoes it, a pair lies in the
// image of a set of pairs exactly when its transport along the inverse lies
// in the set, and the chart and the ideal of a transported pair are the
// images of the chart and the ideal.

package invertible_lattice_pair

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/biaffine_rational_point"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LatticePairImageInverse — The transport of a pair of sets along a permutation and then along its inverse, in either order, is the pair.
var LatticePairImageInverse = latticePairImageInverseThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageInverse",
	Key:  "prop_b71f9ddec984780c",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀P:prod(set(A), set(A)).",
		Conclusion: "lattice_pair_image(permutation_map(p), lattice_pair_image(«τ», P)) = P ∧ " +
			"lattice_pair_image(«τ», lattice_pair_image(permutation_map(p), P)) = P",
		Abbrev: Abbrev{
			{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
		},
	},
		func(a *Argument, p *Expr[Permutation[A]], P *Expr[Prod[Set[A], Set[A]]]) {
			a.Show(
				"the transport is the pair of the images, the image of an image under "+
					"the inverse is the set, and a pair is the pair of its components",
				Simp(
					Fwd(LatticePairImageDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(symmetric_group.PermutationImageInverse),
					Fwd(pairs.PairEta)),
				Basic())
		}),
})}

// LatticePairImageMember — a pair of sets lies in the image of a set of pairs
// under the transport along a permutation exactly when its transport along the
// inverse lies in the set: the two transports are inverse to each other.
var LatticePairImageMember = latticePairImageMemberThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageMember",
	Key:  "prop_12c86bbfbab49a57",
	Build: family.Theorem(
		"∀p:permutation(A). ∀X:set(prod(set(A), set(A))). ∀Q:prod(set(A), set(A)). "+
			"    Q ∈ image(lattice_pair_image(permutation_map(p)), X) ⇔ "+
			"    lattice_pair_image(permutation_map(permutation_inverse(p)), Q) ∈ X",
		func(
			a *Argument,
			p *Expr[symmetric_group.Permutation[A]],
			X *Expr[Set[Prod[Set[A], Set[A]]]],
			Q *Expr[Prod[Set[A], Set[A]]],
		) {
			a.Show(
				"Q is the transport of its transport along the inverse, "+
					"and the transport along the inverse undoes the transport",
				By(LatticePairImageInverse, set_basic.InImage))
		}),
})}

// PointChartImage — A permutation carries the chart and the ideal of a pair of sets to the chart and the ideal of the transported pair: the first set of the pair is the first chart exactly when its image is the image of the chart.
var PointChartImage = pointChartImageThm{family.Add(registry.ProofEntry{
	Name: "PointChartImage",
	Key:  "prop_dc9a58233e6f82b6",
	Build: family.Theorem(Statement{
		Binders: "∀p:permutation(A). ∀B₀ B₁:set(A). ∀P:prod(set(A), set(A)).",
		Conclusion: "image(permutation_map(p), point_chart(B₀, B₁, P)) = " +
			"point_chart(image(permutation_map(p), B₀), " +
			"    image(permutation_map(p), B₁), " +
			"    lattice_pair_image(permutation_map(p), P)) ∧ " +
			"image(permutation_map(p), point_ideal(B₀, P)) = " +
			"point_ideal(image(permutation_map(p), B₀), lattice_pair_image(permutation_map(p), P))",
	},
		func(a *Argument, p *Expr[Permutation[A]], B0, B1 *Expr[Set[A]], P *Expr[Prod[Set[A], Set[A]]]) {
			sigma := a.TermAs[Fun[A, A]]("permutation_map(p)")
			first := a.TermAs[Set[A]]("fst(P)")
			transported := a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(permutation_map(p), P)")
			imageB0 := a.TermAs[Set[A]]("image(permutation_map(p), B₀)")
			imageB1 := a.TermAs[Set[A]]("image(permutation_map(p), B₁)")
			components := a.Have(
				"the transported pair is the pair of the images",
				"fst(lattice_pair_image(permutation_map(p), P)) = image(permutation_map(p), fst(P)) ∧ "+
					"snd(lattice_pair_image(permutation_map(p), P)) = image(permutation_map(p), snd(P))",
				By(At(LatticePairImageComponents.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), sigma, P)))
			same := a.Have(
				"the first set is the first chart exactly when their images are equal",
				"image(permutation_map(p), fst(P)) = image(permutation_map(p), B₀) ⇔ fst(P) = B₀",
				By(At(symmetric_group.PermutationImageEq, p, first, B0)))
			a.Cases(a.TermAs[Bool]("fst(P) = B₀"))
			a.When(
				"where the first set of the pair is the first chart, so is the first set of the transported pair",
				func(b *Argument, chart Fact) {
					b.Show(
						"both sides are the second chart and the second set",
						By(
							chart,
							components,
							same,
							At(biaffine_rational_point.PointChartDef.Inst[A](), B0, B1, P),
							At(biaffine_rational_point.PointChartDef.Inst[A](), imageB0, imageB1, transported),
							At(biaffine_rational_point.PointIdealDef.Inst[A](), B0, P),
							At(biaffine_rational_point.PointIdealDef.Inst[A](), imageB0, transported)))
				})
			a.Otherwise(
				"where it is not, neither is the first set of the transported pair",
				func(b *Argument, other Fact) {
					distinct := b.Have(
						"the first set of the transported pair is not the image of the first chart",
						"fst(lattice_pair_image(permutation_map(p), P)) ≠ image(permutation_map(p), B₀)",
						By(Normalized, other, same, components))
					b.Show(
						"both sides are the first chart and the first set",
						By(
							other,
							distinct,
							components,
							At(biaffine_rational_point.PointChartDef.Inst[A](), B0, B1, P),
							At(biaffine_rational_point.PointChartDef.Inst[A](), imageB0, imageB1, transported),
							At(biaffine_rational_point.PointIdealDef.Inst[A](), B0, P),
							At(biaffine_rational_point.PointIdealDef.Inst[A](), imageB0, transported)))
				})
		}),
})}
