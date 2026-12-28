# placed_networks — placed tensors and the wires between their sites

A tensor whose indices are placed at sites of a metric space is priced by
spectral prices on the finitely many sites it occupies. Placing the factors
of a product or a power prices it as the sum of the placed prices, and a
tensor renumbered to the labels 0, …, q − 1 at each index costs what it
cost. A wire adjoined between two fresh indices adds the distance between
their sites times log₂ of its dimension, and moving an index along a wire
is a restriction of the tensor with the wire adjoined, so it costs at most
the distance times log₂ of the index's dimension. The exterior split of an
index writes the tensor with a wire of one degree of the exterior algebra
adjoined as the sum of two tensors, through D_j L_i + L_i D_j = δ_ij for
the contraction and the creation; each is a general term
«term»(V, m, α, β, Q, L, E) whose entry E is a sum over the masks between
the two operators, and a term whose entry acts at one end of the wire, or
factors through middle values, is a restriction of V with one wire, or
two, adjoined.

In the two-wire restriction, the pairs of a label and a middle value
index distinct wired choices. The other wired choices contribute zero,
so the network sum reduces to a double sum over those pairs.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## A wire, placed and adjoined (placed.go)

| Member | Statement |
|---|---|
| `PlacedWirePrice` | a wire with L labels whose ends are placed at the sites p(α) and p(β) costs the distance between them times log₂ of its dimension, whether or not its ends share a site |
| `WiredNonzero` | a nonzero tensor with a wire adjoined on two fresh indices, the wire carrying at least one label, is not zero |
| `WiredProduct` | adjoining to a tensor on I a wire on two fresh indices gives, up to restriction both ways, the tensor product of the tensor with the wire |
| `WiredOn` | adjoining to a tensor on I a wire on two fresh indices, the wire carrying finitely many labels, gives a tensor on I and the wire's two ends |
| `WiredPrice` | adjoining to a nonzero tensor a wire with L labels on two fresh indices α and β adds to its placed price the distance between the sites of α and β times log₂ card(L) |

## Products, powers and renumbering at a fixed price (powers.go)

| Member | Statement |
|---|---|
| `PlacedProductPrice` | over an integral domain, placing the indices of a product of two nonzero tensors at sites prices it as the sum of the prices of the two placed factors |
| `PlacedPowerPrice` | over an integral domain, placing the indices of the n-th tensor power of a nonzero tensor at sites prices it as n times the price of the placed tensor |
| `PlacedNumbering` | a nonzero tensor on the indices I has a nonzero twin with the labels 0, …, q − 1 at each index of I, q the count of its own labels there, which costs the same as it wherever its indices are placed at sites of M |

## Moving one index (moves.go)

| Member | Statement |
|---|---|
| `MoveAlongWire` | moving an index to the site of a fresh wire end is a restriction of the original tensor with the wire adjoined, when the other end sits with the index and carries its labels |
| `PlacedIndexMove` | moving the index m of a placed tensor from b to a raises its price by at most the distance from a to b times log₂ of the dimension of m |

## The degree of the exterior algebra (levels.go)

| Member | Statement |
|---|---|
| `ExteriorLevelRatios` | for Q ≥ 2 and −1 ≤ s ≤ 1 some degree l with 1 ≤ l ≤ Q − 1 has log C(Q, l ± 1) ≤ log C(Q, l) + log 3 ± s·log Q |
| `ExteriorLevelWires` | for q ≥ 2, n ≥ 1, a length ρ with D = ρ·log₂ q > 0 and \|g\| ≤ D, some degree l with 1 ≤ l ≤ qⁿ − 1 has its wires of length ρ of degree l + 1 and l − 1 costing at most n·(g + η) and n·(η − g) more than its own, η = ρ·log₂ 3 / n |

## The exterior split of an index (split.go)

| Member | Statement |
|---|---|
| `ExteriorSplitSum` | adjoining to a tensor whose labels at m are among those of 0, …, Q − 1 a wire on two fresh indices carrying the degree-l labels of the exterior algebra on Q generators gives the sum of two tensors: the old label j at m summed against the entry of D_j L_i, or of L_i D_j, between the wire's ends, the new label i at m — D_j L_i + L_i D_j = δ_ij I read on the tensor |
| `ExteriorTermSwap` | exchanging the two ends of the wire changes neither the wired tensor nor a term of the split, the entry function's two end arguments exchanged |
| `ExteriorTermNonzero` | where a term of the exterior split whose entries lie in the ring is nonzero, so is V |
| `ExteriorSplitEntriesIn` | the entries of D_j L_i and of L_i D_j, products of the exterior contraction and creation matrices, lie in the ring |
| `ExteriorTermOn` | a term of the exterior split whose entries lie in the ring, its wire carrying finitely many labels, is a tensor on I and the wire's two ends |
| `ExteriorLevelCard` | the labels of the exterior algebra on Q generators at degree l are finitely many, binomial(Q, l) in number |
| `ExteriorSplitTermsOn` | the two terms of the exterior split of an index of a tensor on I are tensors on I and the wire's two ends |

## Terms as gate networks (networks.go)

| Member | Statement |
|---|---|
| `ExteriorTermOneWire` | a term of the exterior split whose entries lie in the ring, placed with its new index m at the site of the wire's end α, is a restriction of V with the wire of labels L adjoined between α and β, placed alike: the entry acts at the site of m and α, and the wire carries its result to β |
| `ExteriorTermTwoWires` | a term of the exterior split whose entry is Σ_{g ∈ G} P(j, r, g)·C(i, g, s), factored through middle values with C vanishing off D ⊆ G, its new index m moved to c, is a restriction of V, with m at the site of β, with two wires adjoined: one carrying L from α's site to c, one carrying the labels of D from c to β's site |
