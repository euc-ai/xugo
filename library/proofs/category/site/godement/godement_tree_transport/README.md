# godement_tree_transport — the paths and trees of the Godement resolution along an isomorphism of sites with points

The transport of trees along an isomorphism of sites with points: a path p through the objects o over U goes to the path of the images of its entries, the entry at j by the component of μ at the object it lifts to; a node goes to the image of its object, of its lift and of its section; a tree τ' is a transport of τ when it takes the image of each path of τ to the image of the node. Every tree has a transport, the paths of a transport are exactly the images of the paths of the tree, and a transport of a tree is a tree. Transports compose, commute with restricting a tree along a morphism, with the cofaces and with maps of coefficients, carry the tree of germs of a section to that of its image, and carry a common refinement of three trees, so a combination of trees, to the transports.

Every theorem member is proved. To read their exact statements and dependencies, run `xugo query family category/site/godement/godement_tree_transport`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `GodementPredecessorObject` | theorem | Along a path through objects o over an object U, each entry lifts to an object of the site, when o chooses an object at every path of positive length up to N. |
| `GodementTransportTreeWitness` | theorem | Every tree over U has a transport over the image of U: the image map of paths is one-to-one on the paths of the tree. |
| `GodementTransportTreeValid` | theorem | A transport of a tree of degree n over U is a tree of degree n over the image of U. |
| `GodementTransportTreesCompose` | theorem | A transport of a transport of a tree τ is a transport of τ along the composite. |
| `GodementTransportPulledTree` | theorem | Restricting a tree along a morphism f commutes with transport: the restriction of a transport of τ along the image of f is a transport of the restriction of τ. |
| `GodementTransportCofaceTrees` | theorem | The coface at j of a transport of a tree τ is a transport of the coface of τ, except at the section of the new node of the first coface, which no class reads (`GodementTransportCofaceClass`). |
| `GodementTransportCofaceClass` | theorem | Patching the section of the coface of a tree at the new node of the first coface keeps its class. |
| `GodementTransportCoefficientTrees` | theorem | Transport carries the coefficient square to trees whose node sections lie in the carrier. |
| `GodementTransportAugmentationTree` | theorem | The tree of germs of a section s over U is carried to the tree of germs of its image θ(U, s). |
| `GodementTransportNormalizedTree` | theorem | Filling the interior section fields of a tree with zero does not change the class it represents. |
| `GodementTransportCombination` | theorem | Transport preserves combinations of trees: the transport of u·σ + v·τ is the combination of the transports of σ and τ. |
