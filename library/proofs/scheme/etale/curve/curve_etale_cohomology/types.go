// types.go — the Go types of the étale site's objects and morphisms, of
// classes of pairs, of first Čech classes and of the Godement resolution's
// trees, cochains and classes, as this family's proof files name them:
// aliases of the types curve_etale_sheaves and curve_etale_first_cohomology
// name.

package curve_etale_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type (
	siteObject     = Prod[Set[A], Prod[Set[A], Set[A]]]
	siteArrow      = MorphismTriple[siteObject, Fun[A, A]]
	pairClassPoint = Prod[Set[A], Set[A]]
	pairClassClass = Set[pairClassPoint]
	firstTuple     = Prod[Nat, Fun[Nat, Prod[siteArrow, siteArrow]]]
	firstClass     = Set[Prod[Set[siteArrow], Fun[firstTuple, A]]]
)

// godementTree is a tree of the Godement resolution on the étale site of the
// curve, read at chains of lifts of places; godementCochain a cochain of the
// Godement complex of a sheaf, in each degree a set of trees; godementClass a
// class of such cochains, an element of a Godement cohomology module; and
// adicClass a point of an ℓ-adic limit of Godement cohomology modules, a
// class at every level.
type (
	godementTree    = Fun[Prod[Nat, Fun[Nat, Prod[Set[A], Fun[A, A]]]], Prod[siteObject, Prod[Fun[A, A], A]]]
	godementCochain = Fun[Nat, Set[godementTree]]
	godementClass   = Set[Fun[Nat, Set[godementTree]]]
	adicClass       = Fun[Nat, godementClass]
)
