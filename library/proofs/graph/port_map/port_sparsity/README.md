# port_sparsity — sparsity of a port map's cluster quotient

The quotient of a port map limited by k area tests, taken on any selected set S of connected clusters, has at most 200(#S + k) directed arcs (`DiskSparse`). The chapter bounds the slots a colouring of rows can fill (`SlotBound`), lifts the rows of selected clusters to closed flows of the whole map (`RowFlowLift`), passes the tests to them (`ContractFlow`), and averages over the colourings. It reads the port maps, arcs, rows, flows, area and routing of `port_map`.

The rows of a finite set S of vertices list their neighbours along finitely many arcs. When the rows inherit k area tests, a colouring has at most 2·#S + k slots, pairs of consecutive positions of a red vertex whose neighbours are green then blue (`SlotBound`): each slot carries a weight, the weights give two lane flows whose total area is the sum of their squares, and the balances and tests are 2·#S + k linear conditions on them, so with more slots a nonzero weighting would have zero area. [Slot proof](slot_bound.go)

The rows of the arcs between selected connected clusters of a port map lift linearly to closed flows of the whole map with the same area (`RowFlowLift`): one crossing dart is chosen for each arc, each cluster cut at its crossings is a connected patch (`PortInternalConnected`) that `OpenRouting` orders and lifts, and the lifts of a row flow paste into a closed flow. A port map limited by k tests then passes them to the rows by transposing through the matrix of the lift (`ContractFlow`). Averaging `SlotBound` over the 3^#S colourings then bounds the quotient arcs by 200(#S + k) (`DiskSparse`). A disk whose boundary darts are all open is limited by no test, two flows closed at every dart having boundary area 0, so its quotients have at most 200·#S arcs (`OpenDiskSparse`). [Inherited tests](contract_flow.go) [Sparsity](disk_sparsity.go) [Open disks](grammar_step_kit_sparse.go)

## Members

| Member | Statement |
|---|---|
| `ContractFlow` | For a closed graph with k area tests, the simple adjacency lists of any selected connected clusters inherit at most k tests. |
| `SlotBound` | When the rows of a finite set S along finitely many arcs inherit k area tests, any red–green–blue colouring has at most 2·#S + k slots: consecutive row positions 2i, 2i + 1 of a red vertex whose neighbours are green then blue. |
| `DiskSparse` | Every selected set S of connected clusters of a port map limited by k tests has at most 200(#S+k) directed simple quotient arcs. |
| `RowFlowLift` | The rows of selected connected clusters of a port map lift linearly to closed flows of the whole map with the same area. |
| `OpenDiskSparse` | A port map that is a disk on boundary darts all of which are open is sparse at 0: every selected set S of connected clusters has at most 200·#S directed simple quotient arcs. |
