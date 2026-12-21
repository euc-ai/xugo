package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/registry"
)

// NonTreeFlat derives the four-point bound in a family that omits a planar
// table. Insert a point on xz at which the two routes to y in the tripod
// formula are equal, and bound the distance from y to w through that point.
var NonTreeFlat = nonTreeFlatThm{family.Add(registry.ProofEntry{
	Name: "NonTreeFlat",
	Key:  "prop_e4761c85d96e3282",
	Reading: "A wire-distance family with a strict violation of the tree " +
		"four-point condition realizes every finite Euclidean plane distance table.",
	Build: family.Theorem(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). ∀n:num. ∀d:(num → num → real). ∀x y z w:num.",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"x < n",
			"y < n",
			"z < n",
			"w < n",
			"max(d(x, y) + d(z, w), d(x, w) + d(y, z)) < d(x, z) + d(y, w)",
		},
		Conclusion: "wire_flat(W)",
	}, func(
		a *Argument,
		W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
		n *Expr[Nat],
		d *Arrow2[Nat, Nat, Real],
		x, y, z, w *Expr[Nat],
		familyOn, original, xIn, yIn, zIn, wIn, strict Fact,
	) {
		missingPlane := a.SupposeNot()
		tableLaws := a.Conjuncts(
			a.Unfolded(familyOn, WireFamilyDef),
			"each table is a wire crossing and a metric, obeys the segment bound, and "+
				"W holds its rescaled subtables and its extensions by a point of a segment",
			"W is closed under approximation")[0]
		metric := a.Have(
			"the original distances are nonnegative and symmetric and obey the triangle bound",
			Statement{
				Binders:    "∀i j k:num.",
				Hypotheses: []string{"i < n", "j < n", "k < n"},
				Conclusion: "&0 ≤ d(i, j) ∧ d(i, j) = d(j, i) ∧ d(i, k) ≤ d(i, j) + d(j, k)",
			},
			By(original, tableLaws.At(n, d)))
		maxBoundsPairings := real_sup_inf.MaxUpperBound.At(
			a.TermAs[Real]("d(x, y) + d(z, w)"), a.TermAs[Real]("d(x, w) + d(y, z)"))
		positiveLength := a.Have(
			"the segment xz has positive length",
			"&0 < d(x, z)",
			ByArith(
				xIn,
				yIn,
				zIn,
				wIn,
				strict,
				maxBoundsPairings,
				metric.At(x, y, z),
				metric.At(x, z, w),
				metric.At(y, x, w)))

		t, fraction := a.LetAs[Real]("t", "(d(x, z) + d(x, y) - d(y, z)) / (&2 * d(x, z))")
		balance := a.Have(
			"the fraction lies on xz and balances the routes from y",
			"&0 ≤ t ∧ t ≤ &1 ∧ &2 * t * d(x, z) = d(x, z) + d(x, y) - d(y, z)",
			ByArith(
				xIn,
				yIn,
				zIn,
				fraction,
				positiveLength,
				metric.At(x, y, z),
				metric.At(x, z, y),
				metric.At(y, x, z),
				metric.At(y, z, x)))
		insertion := a.Conjuncts(
			GroupPremises(original, tableLaws.At(n, d)),
			"d is a wire crossing",
			"d obeys the segment bound",
			"d is a metric",
			"W holds the rescaled subtables of d",
			"a point can be inserted on any segment of d")[4]
		D, extension := a.UnpackAs[Fun2[Nat, Nat, Real]](
			GroupPremises(xIn, zIn, balance, insertion.At(x, z, t)), "D")
		pieces := a.Conjuncts(
			extension,
			"the extended table belongs to W",
			"old distances are preserved",
			"the first segment length",
			"the second segment length")
		extended, preserved, firstLength, secondLength := pieces[0], pieces[1], pieces[2], pieces[3]
		newSize := a.TermAs[Nat]("n + 1")
		newMetric := a.Have(
			"the extended table is symmetric and obeys the triangle bound",
			"∀i j k:num. i < n + 1 ∧ j < n + 1 ∧ k < n + 1 ⇒ D(i, j) = D(j, i) ∧ D(i, k) ≤ D(i, j) + D(j, k)",
			By(extended, tableLaws.At(newSize, D)))
		segment := a.Have(
			"x and z bound the new segment in the extended table",
			"x < n + 1 ∧ z < n + 1 ∧ n < n + 1 ∧ D(x, n) = t * D(x, z) ∧ D(n, z) = (&1 - t) * D(x, z)",
			ByArith(Normalized, xIn, zIn, firstLength, secondLength, preserved.At(x, z)))
		tripod := a.Have(
			"the distance to the inserted point is given by the tripod formula",
			"∀v:num. v < n + 1 ⇒ D(v, n) = max(D(v, x) - D(x, n), D(v, z) - D(z, n))",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				inTable := b.Assume()
				b.Show(
					"apply the tripod law at the segment fraction",
					By(
						familyOn,
						missingPlane,
						extended,
						inTable,
						segment,
						TightSector.At(W, newSize, D, x, z, n, v, t)))
			}))
		otherIndices := a.Have(
			"y and w remain in the extended table",
			"y < n + 1 ∧ w < n + 1",
			ByArith(yIn, wIn))

		yDistance := a.Have(
			"the balanced tripod terms bound the distance from y",
			"D(y, n) ≤ d(x, y) - t * d(x, z)",
			ByArith(
				Normalized,
				xIn,
				yIn,
				zIn,
				firstLength,
				secondLength,
				otherIndices,
				balance,
				segment,
				metric.At(x, y, z),
				newMetric.At(z, n, x),
				preserved.At(y, x),
				preserved.At(y, z),
				tripod.At(y),
				real_sup_inf.MaxIsArgument.At(
					a.TermAs[Real]("D(y, x) - D(x, n)"), a.TermAs[Real]("D(y, z) - D(z, n)"))))
		wDistance := a.Have(
			"in the original distances, the tripod formula reads "+
				"the distance from w as the longer of its two routes",
			"D(w, n) = max(d(x, w) - t * d(x, z), d(z, w) - (&1 - t) * d(x, z))",
			ByArith(
				Normalized,
				wIn,
				xIn,
				zIn,
				firstLength,
				secondLength,
				otherIndices,
				metric.At(x, w, z),
				metric.At(z, w, x),
				newMetric.At(z, n, x),
				preserved.At(w, x),
				preserved.At(w, z),
				tripod.At(w)))
		pairingBound := a.Have(
			"either route from w, with the balanced bound from y "+
				"and the segment, fits within the other pairing sums",
			"D(y, n) + D(w, n) + d(x, z) ≤ max(d(x, y) + d(z, w), d(x, w) + d(y, z))",
			ByArith(
				balance,
				maxBoundsPairings,
				yDistance,
				wDistance,
				real_sup_inf.MaxIsArgument.At(
					a.TermAs[Real]("d(x, w) - t * d(x, z)"), a.TermAs[Real]("d(z, w) - (&1 - t) * d(x, z)"))))
		a.Show(
			"the path from y through the inserted point to w contradicts the strict pairing bound",
			ByArith(
				Normalized,
				yIn,
				wIn,
				pairingBound,
				strict,
				otherIndices,
				segment,
				newMetric.At(y, n, w),
				newMetric.At(n, w, y),
				preserved.At(y, w)))
	}),
})}
