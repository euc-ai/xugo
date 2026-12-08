// coordinate_maps.go — coordinate maps of ℝⁿ: the coordinate function's
// partial derivatives, and appending a coordinate and the slice of an open set
// it cuts out.

package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// coordinatePartial — the partial derivative of the i-th coordinate function
// along the j-th axis is the i-th entry of the j-th basis vector. Along the
// line x + t·e_j the coordinate reads x(i) + t·e_j(i), a constant plus t times
// a constant, whose derivative at 0 is e_j(i).
var coordinatePartial = coordinatePartialThm{family.Add(registry.ProofEntry{
	Name: "coordinatePartial",
	Key:  "prop_fc16f85c40b8ddfb",
	Build: family.Theorem(
		"∀i j:num. ∀x:(num → real). partial_derivative(λz:(num → real). z(i), j, x) = basis_vector(j, i)",
		func(a *Argument, i, j *Expr[Nat], x *Arrow[Nat, Real]) {
			zero := a.TermAs[Real]("&0")
			slope := a.TermAs[Real]("basis_vector(j, i)")
			along := a.Have(
				"along x + t·e_j the coordinate is x(i) + t·e_j(i), whose derivative at 0 is e_j(i)",
				"partial_derivative_at(λz:(num → real). z(i), j, x, basis_vector(j, i))",
				Simp(
					Fwd(vec_derivative.PartialDerivativeAtDef),
					Fwd(vec_space.VecAddDef),
					Fwd(vec_space.VecScalarMulDef)),
				ByArith(
					Normalized,
					real_derivative.DerivativeConst.At(slope, zero),
					real_derivative.DerivativeConst.At(x.Apply(i), zero),
					real_derivative.DerivativeId.At(zero),
					real_derivative.DerivativeMul.At(
						a.TermAs[Fun[Real, Real]]("λt:real. t"),
						a.TermAs[Fun[Real, Real]]("λt:real. basis_vector(j, i)"),
						zero,
						a.TermAs[Real]("&1"),
						zero),
					real_derivative.DerivativeAdd.At(
						a.TermAs[Fun[Real, Real]]("λt:real. x(i)"),
						a.TermAs[Fun[Real, Real]]("λt:real. t * basis_vector(j, i)"),
						zero,
						zero,
						slope)))
			a.Show(
				"a partial derivative that exists is the value of partial_derivative",
				By(along, vec_smooth.PartialDerivativeValue))
		}),
})}

// appendCoordinateSmooth — appending the coordinate t to an n-vector is a
// smooth map from ℝⁿ to ℝⁿ⁺¹. Its values are (n + 1)-vectors, and its
// coordinates are smooth: the constant t at n, a coordinate of the point
// elsewhere.
var appendCoordinateSmooth = appendCoordinateSmoothThm{family.Add(registry.ProofEntry{
	Name: "appendCoordinateSmooth",
	Key:  "prop_2db45fa28e5efec9",
	Build: family.Theorem(
		"∀n:num. ∀t:real. "+
			"    vec_smooth_map_on⟨n, n + 1⟩({x:num → real | vec⟨n⟩(x)}, λx:(num → real). «append»(x, t))",
		func(a *Argument, n *Expr[Nat], t *Expr[Real]) {
			space := a.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(x)}")
			onlyVectors := set_order.SubsetRefl.At(space)
			values := a.Have(
				"appending t to an n-vector gives an (n + 1)-vector",
				"∀x:(num → real). x ∈ {x:num → real | vec⟨n⟩(x)} ⇒ vec⟨n + 1⟩(«append»(x, t))",
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Real]]("x")
					inSpace := b.Assume()
					b.Show(
						"x is an n-vector, and appending t to it gives an (n + 1)-vector",
						BySets(inSpace, At(euclidean_topology.AppendCoordinateVec, n, x, t)))
				}))
			coordinates := a.Have(
				"each coordinate of the appended point is a smooth function of the point",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < n + 1",
					},
					Conclusion: "vec_smooth_on⟨n⟩({x:num → real | vec⟨n⟩(x)}, λx:(num → real). «append»(x, t, i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Assume()
					b.Cases(b.Term("i = n"))
					b.When(
						"the coordinate at n is the constant t",
						func(c *Argument, last Fact) {
							c.Show(
								"a constant is smooth",
								Simp(Fwd(last)),
								By(vec_smooth.SmoothConst.At(n, space, t), onlyVectors))
						})
					b.Otherwise(
						"any other coordinate is the coordinate x(i) of the point",
						func(c *Argument, other Fact) {
							c.Show(
								"a coordinate function is smooth",
								By(other, vec_smooth.SmoothCoordinate.At(n, space, i), onlyVectors))
						})
				}))
			a.Show(
				"a map with vector values and smooth coordinates is smooth",
				Unfold(vec_smooth.SmoothMapOnDef),
				By(values, coordinates))
		}),
})}

// coordinateSliceDomain — fixing the last coordinate at t cuts out of an open
// subset U of ℝⁿ⁺¹ an open subset of ℝⁿ, the slice of the n-vectors x whose
// extension by t lies in U, and appending t is smooth on it. The slice is the
// preimage of U under the continuous map that appends t, and smoothness on the
// n-vectors restricts to it.
var coordinateSliceDomain = coordinateSliceDomainThm{family.Add(registry.ProofEntry{
	Name: "coordinateSliceDomain",
	Key:  "prop_be9aa5351de413db",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀t:real. ∀U:set(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n + 1)",
		},
		Conclusion: "{x:num → real | vec⟨n⟩(x) ∧ «append»(x, t) ∈ U} ∈ euclidean_topology(n) ∧ " +
			"vec_smooth_map_on⟨n, n + 1⟩({x:num → real | vec⟨n⟩(x) ∧ «append»(x, t) ∈ U}, " +
			"    λx:(num → real). «append»(x, t))",
	},
		func(a *Argument, n *Expr[Nat], t *Expr[Real], U *Expr[Set[Fun[Nat, Real]]], open Fact) {
			E, appending := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("E", "λx:(num → real). «append»(x, t)")
			W, slice := a.LetAs[Set[Fun[Nat, Real]]]("W", "{x:num → real | vec⟨n⟩(x) ∧ E(x) ∈ U}")
			space := a.TermAs[Set[Fun[Nat, Real]]]("{x:num → real | vec⟨n⟩(x)}")
			preimage := a.Have(
				"W is the preimage of U under E, the n-vectors filling the Euclidean space",
				"W = preimage_on(⋃euclidean_topology(n), E, U)",
				BySets(slice, euclidean_topology.EuclideanSpace.At(n)))
			continuousE := a.Have(
				"appending t is continuous",
				"continuous_map(euclidean_topology(n), euclidean_topology(n + 1), E)",
				Simp(Fwd(appending)),
				By(euclidean_topology.AppendContinuous.At(n)))
			opened := a.Have(
				"W is open, the preimage of an open set under a continuous map",
				"W ∈ euclidean_topology(n)",
				By(Normalized, preimage, open, At(continuous.PreimageOpen.Read(continuousE), U)))
			smoothOnSpace := a.Have(
				"E is smooth on the n-vectors",
				"vec_smooth_map_on⟨n, n + 1⟩({x:num → real | vec⟨n⟩(x)}, E)",
				By(appending, appendCoordinateSmooth.At(n, t)))
			inside := a.Have(
				"W consists of n-vectors",
				"W ⊆ {x:num → real | vec⟨n⟩(x)}",
				BySets(slice))
			smoothOnW := a.Have(
				"E is smooth on W, smoothness on the n-vectors restricting to W",
				"vec_smooth_map_on⟨n, n + 1⟩(W, E)",
				By(
					inside,
					smoothOnSpace,
					At(vec_smooth.VecSmoothMapSubset, n, a.TermAs[Nat]("n + 1"), space, W, E)))
			a.Show(
				"W is the slice, open and with E smooth on it",
				By(slice, opened, smoothOnW))
		}),
})}
