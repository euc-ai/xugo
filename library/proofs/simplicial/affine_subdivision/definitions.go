// definitions.go — the chapter's definitional layer: the affine
// simplices of a set of sequences, held as their lists of vertices, padded
// by the zero sequence past the dimension; the simplicial set they make,
// whose faces delete a vertex and whose degeneracies repeat one; the
// barycentre of a vertex list; its realization, the map of sequences that
// weighs the vertices by barycentric coordinates, and the vertices of the
// standard simplex; and barycentric subdivision on the chains of vertex
// lists, with the chain homotopy between it and the identity, the
// simplices the subdivision of a simplex is made of, and those of its
// iterates.

package affine_subdivision

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	_ "github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineSimplicesDef — the affine k-simplices in S: lists of k + 1
// vertices in S, zero past k.
var AffineSimplicesDef = affineSimplicesDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSimplicesDef",
	Key:   "prop_c9b5619f9453438f",
	Const: "affine_simplices",
	Type:  "set(num → real) → num → set(num → num → real)",
	Equations: []string{
		"∀S:set(num → real). ∀k:num. " +
			"    affine_simplices(S, k) = " +
			"    {w:(num → num → real) | (∀j:num. j ≤ k ⇒ w(j) ∈ S) ∧ (∀j:num. k < j ⇒ w(j) = vec_zero)}",
	},
	Reading: "The vertices need not be distinct: a list that repeats a vertex is " +
		"a degenerate simplex. The padding makes two k-simplices equal exactly when " +
		"their first k + 1 vertices agree; at S = ∅ there is no simplex in any dimension.",
})}

// AffineSetDef — the affine simplices of S, faces deleting a vertex and
// degeneracies repeating one.
var AffineSetDef = affineSetDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSetDef",
	Key:   "prop_d6b97104e9632940",
	Const: "affine_set",
	Type:  "set(num → real) → simplicial_ops(num → num → real)",
	Equations: []string{
		"∀S:set(num → real). " +
			"    affine_set(S) = " +
			"    mk_simplicial(affine_simplices(S), " +
			"        λk:num. tuple_delete, " +
			"        λk:num. λi:num. λw:(num → num → real). λj:num. w(COND(j ≤ i, j, j - 1)))",
	},
	Reading: "The face and the degeneracy read no dimension and act on every list, a padded " +
		"one going to a padded one: on a padded list a face at an index past the dimension deletes " +
		"a zero sequence and leaves the list as it is, a value the simplicial identities never read.",
	Deps: []registry.EntryLike{AffineSimplicesDef},
})}

// AffineBarycenterDef — the barycentre of a k-simplex, the average of its
// k + 1 vertices.
var AffineBarycenterDef = affineBarycenterDefThm{family.Define(registry.DefEntry{
	Name:  "AffineBarycenterDef",
	Key:   "prop_f19f785094983fbb",
	Const: "affine_barycenter",
	Type:  "num → (num → num → real) → num → real",
	Equations: []string{
		"∀k:num. ∀w:(num → num → real). affine_barycenter(k, w) = Σ_{j∈0 .. k} real_inv(&(k + 1)) • w(j)",
	},
	Reading: "The sum Σ_{j∈0 .. k} u(j) • w(j) at the constant weight u = 1/(k + 1), which totals " +
		"one: the vertices past k do not enter, and the barycentre of a vertex is the vertex itself.",
})}

// AffineMapDef — the affine simplex with vertices w(0), …, w(m) as a map of
// sequences: a point with barycentric coordinates t goes to the combination
// of the vertices those coordinates weigh.
var AffineMapDef = affineMapDefThm{family.Define(registry.DefEntry{
	Name:  "AffineMapDef",
	Key:   "prop_447f5dc749a165b2",
	Const: "affine_map",
	Type:  "num → (num → num → real) → (num → real) → num → real",
	Equations: []string{
		"∀m:num. ∀w:(num → num → real). ∀t:(num → real). affine_map(m, w, t) = Σ_{j∈0 .. m} t(j) • w(j)",
	},
	Reading: "No normalization: the map is linear in t, defined on every " +
		"sequence, and reads t only at 0 .. m, so on Δᵐ it is the affine simplex " +
		"and off it the linear map extending it. The vertices past m do not enter.",
})}

// StandardVerticesDef — the vertices of the standard k-simplex: the basis
// sequences e₀, …, e_k, padded by the zero sequence past k.
var StandardVerticesDef = standardVerticesDefThm{family.Define(registry.DefEntry{
	Name:  "StandardVerticesDef",
	Key:   "prop_b5e11a292c27fa9",
	Const: "standard_vertices",
	Type:  "num → num → num → real",
	Equations: []string{
		"∀k j:num. standard_vertices(k, j) = COND(j ≤ k, basis_vector(j), vec_zero)",
	},
	Reading: "The padding makes the list a k-simplex of " +
		"affine_simplices, whose vertices past k are the zero sequence.",
})}

// AffineSubdivisionDef — the barycentric subdivision of a simplex as a
// chain: the simplex itself in degree 0, and in degree k + 1 the cone from
// its barycentre on the subdivision of its boundary.
var AffineSubdivisionDef = affineSubdivisionDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSubdivisionDef",
	Key:   "prop_a3592f7dec2edca",
	Const: "affine_subdivision",
	Type:  "ring_ops(A) → num → (num → num → real) → (num → num → real) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀w:(num → num → real). affine_subdivision(R, 0, w) = delta_at(R.zero, R.one, w)",
		"∀R:ring_ops(A). ∀k:num. ∀w:(num → num → real). " +
			"    affine_subdivision(R, suc(k), w) = " +
			"    «cone»(affine_barycenter(k + 1, w), " +
			"        «lift»(λv:(num → num → real). affine_subdivision(R, k, v), " +
			"            «boundary»(k + 1, delta_at(R.zero, R.one, w))))",
	},
	Reading: "The recursion reads no set of points: the boundary deletes a vertex as the faces of " +
		"affine_set(S) do for every S, so every vertex list has a subdivision, and in degree k it reads " +
		"the list through its barycentre and its faces up to index k. The cone puts the barycentre in " +
		"front of each simplex of the subdivided boundary, with the coefficient it carries there.",
	Deps: []registry.EntryLike{AffineBarycenterDef},
})}

// AffineSubdivisionHomotopyDef — the chain homotopy between the identity
// and barycentric subdivision: zero in degree 0, and in degree k + 1 the
// cone from the barycentre on the simplex less the homotopy of its
// boundary.
var AffineSubdivisionHomotopyDef = affineSubdivisionHomotopyDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSubdivisionHomotopyDef",
	Key:   "prop_ff72138f8e8653c1",
	Const: "affine_subdivision_homotopy",
	Type:  "ring_ops(A) → num → (num → num → real) → (num → num → real) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀w:(num → num → real). affine_subdivision_homotopy(R, 0, w) = fun_zero(R.zero)",
		"∀R:ring_ops(A). ∀k:num. ∀w:(num → num → real). " +
			"    affine_subdivision_homotopy(R, suc(k), w) = " +
			"    «cone»(affine_barycenter(k + 1, w), " +
			"        fun_add(R.add, " +
			"            delta_at(R.zero, R.one, w), " +
			"            fun_neg(R.neg, " +
			"                «lift»(λv:(num → num → real). affine_subdivision_homotopy(R, k, v), " +
			"                    «boundary»(k + 1, delta_at(R.zero, R.one, w))))))",
	},
	Reading: "It raises the degree by one: on a k-simplex it is a cone on " +
		"a k-chain, a (k + 1)-chain. Like the subdivision it reads no set of " +
		"points, and the two recursions run side by side, the homotopy in degree " +
		"k + 1 coning off what the homotopy one degree down leaves of the simplex.",
	Deps: []registry.EntryLike{AffineBarycenterDef},
})}

// AffineSubdivisionSimplicesDef — the simplices of the barycentric
// subdivision of a simplex: the simplex itself in degree 0, and in degree
// k + 1 the barycentre put in front of a simplex of the subdivision of a
// face.
var AffineSubdivisionSimplicesDef = affineSubdivisionSimplicesDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSubdivisionSimplicesDef",
	Key:   "prop_ee2bd6470dd33d74",
	Const: "affine_subdivision_simplices",
	Type:  "num → (num → num → real) → set(num → num → real)",
	Equations: []string{
		"∀w:(num → num → real). affine_subdivision_simplices(0, w) = {w}",
		"∀k:num. ∀w:(num → num → real). " +
			"    affine_subdivision_simplices(suc(k), w) = " +
			"    {family_cons(affine_barycenter(k + 1, w), v) | " +
			"        i:num, " +
			"        v:(num → num → real) | " +
			"        i ≤ k + 1 ∧ v ∈ affine_subdivision_simplices(k, tuple_delete(i, w))}",
	},
	Reading: "It reads no ring: it is the set the subdivision chain of the simplex is supported " +
		"on. A degenerate vertex list can reach one simplex along two faces, whose coefficients in " +
		"the chain may cancel, so the support of the chain lies in the set and need not fill it.",
	Deps: []registry.EntryLike{AffineBarycenterDef},
})}

// AffineSubdivisionIterateSimplicesDef — the simplices of the m-th
// iterated barycentric subdivision of a k-simplex: the simplex itself at
// m = 0, and at m + 1 the simplices of the subdivision of each simplex of
// the m-th.
var AffineSubdivisionIterateSimplicesDef = affineSubdivisionIterateSimplicesDefThm{family.Define(registry.DefEntry{
	Name:  "AffineSubdivisionIterateSimplicesDef",
	Key:   "prop_6c32f1172a8becd",
	Const: "affine_subdivision_iterate_simplices",
	Type:  "num → num → (num → num → real) → set(num → num → real)",
	Equations: []string{
		"∀k:num. ∀w:(num → num → real). affine_subdivision_iterate_simplices(0, k, w) = {w}",
		"∀m k:num. ∀w:(num → num → real). " +
			"    affine_subdivision_iterate_simplices(suc(m), k, w) = " +
			"    {u:(num → num → real) | " +
			"        ∃v:(num → num → real). " +
			"            v ∈ affine_subdivision_iterate_simplices(m, k, w) ∧ " +
			"            u ∈ affine_subdivision_simplices(k, v)}",
	},
	Reading: "The dimension stays k through the iteration: each simplex " +
		"of an iterate is subdivided as a k-simplex again. At k = 0 every " +
		"iterate is {w}, the subdivision of a vertex being the vertex itself.",
	Deps: []registry.EntryLike{AffineSubdivisionSimplicesDef},
})}
