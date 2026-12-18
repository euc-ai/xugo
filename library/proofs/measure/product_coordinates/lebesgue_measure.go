// lebesgue_measure.go — product Lebesgue measure is a measure on the Borel
// sets of ℝⁿ, and gives the closed unit cube measure 1.

package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductLebesgueMeasureOn — product Lebesgue measure is a measure on the
// Borel sets of ℝⁿ: it is a box-volume measure (ProductLebesgueBoxVolume).
var ProductLebesgueMeasureOn = productLebesgueMeasureOnThm{family.Add(registry.ProofEntry{
	Name: "ProductLebesgueMeasureOn",
	Key:  "prop_58479892b2e24484",
	Build: family.Theorem(
		"∀n:num. "+
			"    measure_on({x:num → real | vec⟨n⟩(&0, x)}, "+
			"        borel_sets(euclidean_topology(n)), "+
			"        product_lebesgue(n))",
		func(arg *Argument, n *Expr[Nat]) {
			arg.Show(
				"the finite product construction is a box-volume measure",
				By(ProductLebesgueBoxVolume.At(n), BoxVolumeMeasureDef))
		}),
})}

// ClosedUnitCubeMeasure — the closed unit cube [0, 1]ⁿ has measure 1: it is
// the half-open cube [0, 1)ⁿ, a box of measure 1, together with the points on
// its upper faces, and almost every point of ℝⁿ lies on no face.
var ClosedUnitCubeMeasure = closedUnitCubeMeasureThm{family.Add(registry.ProofEntry{
	Name: "ClosedUnitCubeMeasure",
	Key:  "prop_e8bf6dffdaf3dbae",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num.",
		Conclusion: "product_lebesgue(n, unit_cube(n)) = extended_of_real(&1)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(&0, x)}"},
			{Name: "half", Text: "euclidean_box⟨n⟩(λi:num. &0, λi:num. &1)"},
			{Name: "faces", Text: "λj:num. unit_cube(n) ∩ {x:num → real | x ∈ «space» ∧ &1 ≤ x(j)}"},
		},
	}, func(arg *Argument, n *Expr[Nat]) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("borel_sets(euclidean_topology(n))")
		lebesgue := arg.TermAs[Fun[Set[Fun[Nat, Real]], ExtendedNonnegReal]]("product_lebesgue(n)")
		cube := arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n)")
		half := arg.TermAs[Set[Fun[Nat, Real]]]("«half»")
		measure := ProductLebesgueMeasureOn.At(n)
		sigma := measure_space.MeasureSigmaAlgebra.At(space, borel, lebesgue)
		halfBox := arg.Have(
			"the half-open cube is a Borel box with sides 1",
			"«half» ∈ borel_sets(euclidean_topology(n)) ∧ product_lebesgue(n, «half») = extended_of_real(&1)",
			By(
				At(BoxMeasure,
					n, arg.TermAs[Fun[Nat, Real]]("λi:num. &0"), arg.TermAs[Fun[Nat, Real]]("λi:num. &1")),
				real_product.EqOne.At(
					arg.TermAs[Set[Nat]]("{i:num | i < n}"), arg.TermAs[Fun[Nat, Real]]("λi:num. &1 - &0"))))
		avoided := arg.Have(
			"almost every point of ℝⁿ lies on no face",
			"∀j:num. "+
				"    measure_ae(«space», "+
				"        borel_sets(euclidean_topology(n)), "+
				"        product_lebesgue(n), "+
				"        λx:num → real. j < n ⇒ x ∉ «faces»(j))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				off := b.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. j < n ⇒ x ∉ «faces»(j)")
				b.Cases(b.Term("j < n"))
				b.When(
					"the face at a coordinate j < n is null",
					func(c *Argument, coordinate Fact) {
						face := c.TermAs[Set[Fun[Nat, Real]]]("«faces»(j)")
						c.Show(
							"almost every point lies off a null set",
							By(
								coordinate,
								At(CubeFaceNull, n, j),
								measure_space.AEOffNullSet.At(space, borel, lebesgue, face),
								measure_space.AEMono.At(
									space,
									borel,
									lebesgue,
									c.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. x ∉ «faces»(j)"),
									off)))
					})
				b.Otherwise(
					"past the dimension there is no face to avoid",
					func(c *Argument, beyond Fact) {
						c.Show(
							"the claim holds everywhere",
							By(beyond, measure, measure_space.AEOfEverywhere.At(space, borel, lebesgue, off)))
					})
			}))
		offFaces := arg.Have(
			"so almost every point lies on none of them",
			"measure_ae(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    λx:num → real. ∀j:num. j < n ⇒ x ∉ «faces»(j))",
			By(
				avoided,
				measure,
				measure_space.AECountable.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Fun2[Nat, Fun[Nat, Real], Bool]]("λj:num. λx:num → real. j < n ⇒ x ∉ «faces»(j)"))))
		onFaces := arg.Have(
			"the points of ℝⁿ on some face form a null set",
			"measure_null(«space», "+
				"    borel_sets(euclidean_topology(n)), "+
				"    product_lebesgue(n), "+
				"    {x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))})",
			By(
				offFaces,
				measure_space.AlmostEverywhereDef.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Set[Fun[Nat, Real]]]("λx:num → real. ∀j:num. j < n ⇒ x ∉ «faces»(j)"))))
		N, null := arg.ObtainAs[Set[Fun[Nat, Real]]](
			"so they lie in a Borel set N of measure 0",
			"∃N:set(num → real). "+
				"    N ∈ borel_sets(euclidean_topology(n)) ∧ "+
				"    product_lebesgue(n, N) = &0 ∧ "+
				"    {x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))} ⊆ N",
			By(
				onFaces,
				measure_space.NullSetDef.At(
					space,
					borel,
					lebesgue,
					arg.TermAs[Set[Fun[Nat, Real]]](
						"{x:num → real | x ∈ «space» ∧ ¬(∀j:num. j < n ⇒ x ∉ «faces»(j))}"))),
			Named("N"))
		nullParts := arg.Conjuncts(
			null,
			"N is Borel",
			"of measure 0",
			"and holds every point of ℝⁿ on a face")
		rim := arg.Have(
			"a point of the closed cube outside the half-open one has a coordinate 1, so lies on a face",
			"unit_cube(n) ∖ «half» ⊆ N",
			Unfold(euclidean_topology.UnitCubeDef),
			Unfold(euclidean_topology.BoxDef),
			BySets(nullParts[2], real_order_ring.NotLessThan))
		rimBorel := arg.Have(
			"the rim is Borel",
			"unit_cube(n) ∖ «half» ∈ borel_sets(euclidean_topology(n))",
			By(
				measure,
				sigma,
				halfBox,
				At(ClosedCubeBorel, n),
				sigma_algebra.SigmaFiniteOperations.At(space, borel)))
		rimNull := arg.Have(
			"inside N, the rim has measure 0",
			"product_lebesgue(n, unit_cube(n) ∖ «half») = &0",
			By(
				measure,
				rim,
				rimBorel,
				nullParts[0],
				nullParts[1],
				measure_space.MeasureAddDiff.At(
					space, borel, lebesgue, arg.TermAs[Set[Fun[Nat, Real]]]("unit_cube(n) ∖ «half»"), N),
				extended_nonneg_real.AddEqZero))
		arg.Show(
			"the closed cube is the half-open cube and its null rim",
			By(
				measure,
				halfBox,
				rimNull,
				At(ClosedCubeBorel, n),
				arg.Have(
					"the half-open cube lies in the closed one",
					"«half» ⊆ unit_cube(n)",
					Unfold(euclidean_topology.UnitCubeDef),
					Unfold(euclidean_topology.BoxDef),
					BySets(real_order_ring.LessEqOfLessThan)),
				measure_space.MeasureAddDiff.At(space, borel, lebesgue, half, cube),
				extended_nonneg_real.AddZero))
	}),
})}
