// types.go — the Go type aliases this family's proof files name and no
// other file of it declares, each over the family's own statement letters:
// the host types of the Godement construction (lifts, chains, trees of
// germ representatives and their classes, families of germs).

package godement_tree_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type targetGermTree = Fun[liftPath, Prod[A, Prod[Z, E]]]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type pointLift = Prod[I, Z]

type refinementChoice = Prod[Fun[liftPath, A], Prod[Fun[liftPath, Z], Prod[Fun[liftPath, M], Prod[Fun[liftPath, M], Fun[liftPath, M]]]]]
