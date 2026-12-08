// types.go — the Go type aliases this family's proof files name and no
// other file of it declares, each over the family's own statement letters:
// the host types of the Godement construction (lifts, chains, trees of
// germ representatives and their classes, families of germs).

package sheaf_cohomology_transport

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type targetGermTree = Fun[liftPath, Prod[A, Prod[Z, E]]]

type targetTreeClass = Set[targetGermTree]

type targetCochainTreeFamily = Fun[Nat, targetTreeClass]

type cochainTreeFamily = Fun[Nat, treeClass]

type towerTreeClass = Set[Fun[liftPath, Prod[A, Prod[Z, treeClass]]]]

type towerCohomologyClass = Set[Fun[Nat, towerTreeClass]]

type treeClass = Set[germTree]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type pointLift = Prod[I, Z]

type thirdGermTree = Fun[liftPath, Prod[A, Prod[Z, H]]]

type transportCoefficientTree = Fun[liftPath, Prod[A, Prod[Z, N]]]

type transportCoefficientImageTree = Fun[liftPath, Prod[A, Prod[Z, G]]]
