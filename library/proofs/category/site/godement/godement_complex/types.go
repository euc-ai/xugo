// types.go — the Go type aliases this family's proof files name and no
// other file of it declares, each over the family's own statement letters:
// the host types of the Godement construction (lifts, chains, trees of
// germ representatives and their classes, families of germs).

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type treeClass = Set[germTree]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type pointLift = Prod[I, Z]

type pointGerm = Set[Prod[A, Prod[Z, D]]]

type germFamily = Fun[pointLift, pointGerm]

type subtreeGerm = Set[Prod[A, Prod[Z, treeClass]]]

type subtreeFamily = Fun[pointLift, subtreeGerm]
