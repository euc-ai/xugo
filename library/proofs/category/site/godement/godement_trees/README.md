# godement_trees — chains of lifts of points, the paths among them, and the trees of germ representatives with their classes

Iterating the functor of families of germs literally changes the host type at every step: a family of germs of families of germs is a function into sets of representatives that are themselves such functions. The chapter writes every iterate on one type instead. A chain is a finite sequence of lifts of points, and a tree of degree n gives every chain of length at most n + 1 a neighbourhood of its last point, and every chain of full length a section over that neighbourhood; the chains a tree is read at are its paths, each lift lifting its point to the neighbourhood chosen above it. Two trees represent one element when their sections agree after restriction to common refinements of the neighbourhoods, level by level; `godement_combination` states this for a linear combination of two trees with all the refinements chosen at once, so that one relation, taken once on whole trees, gives the classes, their module structure and the equality of nested germs.

The topic files hold the paths of lifts and the chain operations the chapter table names (the chain of one lift, a lift put in front, the tail, a lift pushed along an arrow), a chain being its length and its entries, which every operation but the push acts on by a tuple operation of [carrier](../../../../cartesian/carrier/README.md), whose laws the proofs cite, and a nonempty chain being one of positive length whose entries are a tuple of that length; the trees; and the classes of trees.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_trees`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementChainPrefixDef` | definition | The first j entries of a chain: the chain of length j whose entries are carrier's prefix of its entries. |
| `GodementChainDeleteDef` | definition | A chain with its entry at j deleted: one entry shorter, its entries carrier's deletion at j cut to the new length. |
| `GodementPathsDef` | definition | The chains of lifts of points that descend through chosen neighbourhoods: each entry is a point of the family and a lift of it to the object chosen at the entries before. |
| `GodementTreesDef` | definition | The trees of germ representatives of degree n over an object: at every path a neighbourhood of the last point, and at the paths of full length a section over it. |
| `GodementChainPushDef` | definition | A path through chosen refinements read as a path through the tree refined. |
| `GodementCombinationDef` | definition | A tree is a combination of two trees with two scalars: on chosen common refinements of the neighbourhoods, level by level, the leaf sections satisfy the equation. |
| `GodementClassDef` | definition | The class of a tree: the trees that represent the same family of germs. |
| `GodementModuleDef` | definition | The module of classes of trees of degree n over an object: the sections over it of the (n+1)-fold iterate of the functor of families of germs. |
| `GodementTreePullDef` | definition | A tree over the target of a morphism read over its source. |
| `GodementRestrictionDef` | definition | The restriction of a class of trees along a morphism. |
| `GodementCofaceDef` | definition | The coface of a tree at level j: a new level inserted there, whose neighbourhood is the object above with the lift itself. |
| `GodementLiftsDef` | definition | The lifts of the points of a family to an object, as pairs of an index and a lift. |
| `GodementActiveLiftPoint` | theorem | A lift to U names a point of the site, the member of the family at its index. |
| `GodementReadSubtree` | theorem | Gives the active coordinate of a successor term using one of its trees. |
| `GodementPaddedClassCongruence` | theorem | Two trees agreeing at every nonempty chain that is junk past its length have one class. |
| `GodementClassLeafData` | theorem | A tree class uses sections only at complete paths. |
| `GodementClassFiberLaws` | theorem | For classes given as the fibers of a value map, a class has a representative, its members are representatives with that class, and a class contained in another is that class. |
| `GodementAfterCofacePaths` | theorem | Deleting the entry at j from a path through the coface at j of a tree, the path reaching past j, gives a path one shorter through the tree. |
| `GodementBeforeCofacePaths` | theorem | The coface at j keeps the objects of the tree at the chains of length at most j, so the paths of length L ≤ j through the two are the same. |
| `GodementLaterCofaceTail` | theorem | A coface at j + 1 > 1 of a tree, read at the chain with q in front of c, is the coface at j of the subtree after q, over the object the tree chooses at q, read at c. |
| `GodementClassCarrier` | theorem | A set of trees is a class of degree n over U exactly when it is the class of a tree of degree n over U. |
| `GodementRestrictionClass` | theorem | Reads the restriction of a class by pulling back a chosen tree. |
| `GodementClassIgnoresInteriorPayload` | theorem | Two trees agreeing in the objects and lifts they choose and in their sections at the chains of full length have one class. |
| `GodementCombinationWitness` | theorem | A combination of trees is the existence of one tuple w of the five maps godement_combination asks for (the objects, the lifts and the three arrows of the refinements) satisfying the refinement "∀c:prod(num,num→prod(I,Z)). |
| `GodementClassInclusion` | theorem | Identifies two carrier classes when one is included in the other. |
| `GodementClassRepresentatives` | theorem | Reads the carrier and the validity of its representative trees. |
| `GodementCofaceTrees` | theorem | The coface at j ≤ n + 1 of a tree of degree n over an object is a tree of degree n + 1. |
| `GodementPaddedTreeCongruence` | theorem | Two trees that agree at every nonempty chain that is junk past its length are trees of the same degree together. |
| `GodementDegreeZeroTrees` | theorem | A tree of degree 0 over U is a choice, at the chain of every lift q to U, of a neighbourhood of the point of q, a lift of that point to it and a section over it. |
| `GodementSuccessorTrees` | theorem | A tree of degree n + 1 gives every lift a neighbourhood, a lift to it and, below the lift, a tree of degree n over the neighbourhood. |
| `GodementPullSingleton` | theorem | A tree pulled back along f reads, at the chain of one lift q, the original tree at the chain of the pushed lift. |
| `GodementPullPrepended` | theorem | A tree pulled back along f reads, at a chain with q in front, the original tree at the chain with the pushed lift in front. |
| `GodementPullTrees` | theorem | A tree over the target of an arrow, read at the pushed lifts, is a tree over its source. |
| `GodementTreeOwnClass` | theorem | Realizes the unit combination of a tree with itself along identity morphisms. |
| `GodementDeleteAfterPrepend` | theorem | Deleting the entry at j + 1 of the chain with q in front of a nonempty chain c is putting q in front of c with its entry at j deleted. |
| `GodementFirstCofaceRoot` | theorem | The first coface of a tree puts, at the chain of one lift q, the object U and the lift of q, with no section. |
| `GodementFirstCofaceTail` | theorem | At the chain with q in front of a nonempty chain c whose entries are a tuple of its length, the first coface of a tree reads the tree at c. |
| `GodementPaddedPathCongruence` | theorem | The paths read the object choice only at nonempty prefixes, whose entries are a tuple of their length. |
| `GodementDeletePrefix` | theorem | Deleting the entry at i from the prefix of length j + 1 of a chain, for i ≤ j, is the prefix of length j of the chain with that entry deleted. |
| `GodementPrefixBeforeDelete` | theorem | Deleting an entry at or after j leaves the prefix of length j unchanged. |
| `GodementDeleteTwoEntries` | theorem | Deleting the entry at j + 1 and then the entry at i ≤ j is deleting the entry at i and then the entry at j. |
| `GodementGraftChoices` | theorem | A choice of values on chains made by r at the chain of one lift and, past the first entry, by t at the first lift and the tail, reads r at the chain of q and t(q, c) at the chain with q in front of a nonempty chain c. |
| `GodementPushPrependedPath` | theorem | Pushing the chain with q in front of c along g is putting q in front of the push of c along g read past q, with the first entry of that push carried along g at the chain of q. |
| `GodementPushCongruence` | theorem | The push of a chain along g reads g only at nonempty prefixes, so two choices agreeing there push alike. |
| `GodementIdentityPush` | theorem | Refinement by identities preserves a path and its junk tail. |
| `GodementLiftsCopresheaf` | theorem | Push-forward preserves the point index and applies the point functor to the second coordinate of a lift. |
| `GodementNestedPrefix` | theorem | For i ≤ j, the prefix of length i of the prefix of length j of a chain is its prefix of length i. |
| `GodementPrefixIsPath` | theorem | Gives the path of shorter length with the same initial entries and choices. |
| `GodementPrefixFirstLift` | theorem | The prefix of length one of a chain with q put in front is the chain of q. |
| `GodementPrependPaths` | theorem | A lift q put in front of a chain c is a path of length L + 1 exactly when q lifts to U and c is a path of length L through the choices below q. |
| `GodementRebuildPath` | theorem | A chain of positive length is its first entry put in front of its tail. |
| `GodementPushSinglePath` | theorem | Pushing a chain of one entry along chosen arrows leaves it as it is. |
| `GodementPathMembership` | theorem | A path of length L is a chain of length L whose entries lift points of the family to the objects chosen above them and are a tuple of its length. |
| `GodementTreeMembership` | theorem | A tree of degree n gives every path of length at most n + 1 through its own choices a neighbourhood of the last point and a lift to it, and a section at the paths of full length. |
| `GodementSinglePath` | theorem | The paths of length one are the chains of one entry, that entry a lift to U of a point of the family. |
| `GodementPullPositiveDelete` | theorem | Pushing the first lift of a chain along f commutes with deleting an entry at a positive position. |
| `GodementPullPositivePrefix` | theorem | Pushing the first lift of a chain along f commutes with taking a prefix of positive length. |
