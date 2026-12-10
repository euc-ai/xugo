// types.go — the Go type aliases this family's proof files name and no
// other file of it declares, each over the family's own statement letters:
// the host types of the Godement construction (lifts, chains, trees of
// germ representatives and their classes, families of germs) and of the
// Čech complexes (overlap tuples, cochains).

package sheaf_cech_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
)

type targetGermTree = Fun[liftPath, Prod[A, Prod[Z, E]]]

type targetTreeClass = Set[targetGermTree]

type targetCochainTreeFamily = Fun[Nat, targetTreeClass]

type cochainTreeFamily = Fun[Nat, treeClass]

type treeClass = Set[germTree]

type liftPath = Prod[Nat, Fun[Nat, pointLift]]

type germRepresentative = Prod[A, Prod[Z, D]]

type germTree = Fun[liftPath, germRepresentative]

type pointLift = Prod[I, Z]

type pointGerm = Set[Prod[A, Prod[Z, D]]]

type germFamily = Fun[pointLift, pointGerm]

type lastStageTree = Fun[liftPath, Prod[A, Prod[Z, H]]]

type lastStageClass = Set[lastStageTree]

// The Čech complexes: a tuple of common refinements of a family of
// morphisms, and a Čech cochain with values in V.

type overlapTuple = Prod[Nat, Fun[Nat, Prod[M, M]]]

type cechCochain[V TypePhantom] = Fun[overlapTuple, V]

// Leray's comparison: the Godement cochains of a sheaf with values in V, and
// the sheaves of trees of the Godement resolution with their restrictions and
// maps.

type leraySheafCochain[V TypePhantom] = Fun[Nat, Set[Fun[liftPath, Prod[A, Prod[Z, V]]]]]

type sheafOfTrees = Fun[A, ModuleOps[B, treeClass]]

type treeRestriction = Fun2[M, treeClass, treeClass]

type treeMap = Fun2[A, treeClass, treeClass]
