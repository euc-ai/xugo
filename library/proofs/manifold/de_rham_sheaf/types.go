// types.go — the Go types of the chapter's objects, as its proof files name
// them: a chart of a manifold on A, a point of a chart's image, a Euclidean
// form, a form on the manifold, an arrow of the open site, a tuple of
// overlaps, and a cochain of the Godement complex.

package de_rham_sheaf

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/category"
)

// A chart of a manifold on A and a point of its image; a Euclidean form, read
// at a point and a matrix whose columns are its vector arguments; and a form
// on the manifold, a Euclidean form for each chart.
type (
	chart         = Prod[Set[A], Fun2[A, Nat, Real]]
	point         = Fun[Nat, Real]
	euclideanForm = Fun2[point, Fun2[Nat, Nat, Real], Real]
	manifoldForm  = Fun[chart, euclideanForm]
)

// An arrow of the open site of M.topology, as the proof types it: the inclusion
// of one open set in another; a tuple of arrows over a common open set, as the
// Čech complex indexes its overlaps; and a cochain of the Godement complex of
// the locally constant real functions, a class of trees in each degree.
type (
	openArrow       = category.MorphismTriple[Set[A], Bool]
	overlapTuple    = Prod[Nat, Fun[Nat, Prod[openArrow, openArrow]]]
	godementCochain = Fun[Nat, Set[Fun[Prod[Nat, Fun[Nat, Prod[A, Bool]]], Prod[Set[A], Prod[Bool, Fun[A, Real]]]]]]
)
