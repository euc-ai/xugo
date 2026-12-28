# panel_naming — the naming certificate of a panel

`PanelNamingCertificate` takes the names out of the input of the panel certificate (`panel_certificate.PanelCertificateSound`). A panel (`port_panel`) is a disk patch whose terminals sit at port 0 of the vertices marked with their indices plus one (`port_marked`); the check reads only the marks, and the label stacks a naming label above the panel label (`panel_certificate.PortChecksStack`, `panel_certificate.PortChecksStackUnique`): a tree rooted at the vertex marked 1 whose subtree sizes name the vertices top-down, a child after its parent by one plus the sizes of the children at the earlier ports. On a panel the naming labels exist and are unique (`MarkedNamesExist`, `MarkedNamesUnique`), and their names with the marks are the panel labels (`PanelMarkLabel`). Under one vertex marked 1 a passing naming label makes the map connected with distinct names (`MarkedNamesSound`), the run and chain tests give every index to one marked vertex (`PanelMarksEach`), and so the marks list the terminals of a patch (`PanelFromMarks`). [Naming certificate](certificate.go)

## Definitions

| Member | Statement |
|---|---|
| `PortNameTestDef` | `port_name_test`: num → num → num → num → num → (num → num) → (num → num) → (num → num) → bool |

## Tree sums and numbering read at the ports ([marked_tree.go](marked_tree.go))

| Member | Statement |
|---|---|
| `MarkedTreeSums` | On a port map where every vertex but a root r of depth 0 names a parent port leading one level up, totals that add to each weight the totals of the children, the vertices behind the ports leading one level down whose parent port pairs with them, sum all the weights at r, and no total exceeds the one at r. |
| `MarkedTreeNumbering` | On a port map with a labeling whose total fields add one to the totals behind the ports leading one level down, names that are 0 at a vertex r of total card(V) and give the vertex behind such a port this vertex's name plus one plus the totals behind the earlier such ports are distinct and below card(V); no tree is assumed. |

## The naming test ([marked_names.go](marked_names.go), [marked_names_exist.go](marked_names_exist.go))

| Member | Statement |
|---|---|
| `MarkedNamesLocal` | The naming test (`port_name_test`) reads the rows behind the ports only at the four ports (`port_test_local`): on a label packing in base B the count of marked vertices of a subtree, the name, the depth, the parent port and the size of the subtree, it asks for a mark at most n and a name below M, for a tree rooted at the vertex of mark 1 with name 0 and count n, for sizes and counts that add those of the ports leading one level down (`port_child`), for a child's name to be its parent's plus one plus the sizes behind the earlier such ports, and for port 0 of a marked vertex to read its own name behind it at port 0. |
| `MarkedNamesRooted` | On a port map whose labeling passes the naming test at every vertex, every vertex reaches a vertex of mark 1. |
| `MarkedNamesSound` | On a port map with exactly one vertex of mark 1, a labeling that passes the naming test at every vertex makes the map connected, its names distinct and below M, every mark at most n, the marked vertices n, and port 0 of each marked vertex open. |
| `MarkedNamesUnique` | On a port map, two labelings that pass the naming test at every vertex and vanish off V are equal. |
| `MarkedNamesExist` | On a connected port map with exactly one vertex of mark 1, at most M vertices, marks at most n, n marked vertices and port 0 open at each of them, every base B above M and n and at least 4 carries a labeling below B⁵, vanishing off V, that passes the naming test. |

## The marks of a panel ([marks.go](marks.go))

| Member | Statement |
|---|---|
| `PanelMarks` | When the terminals of a patch sit at port 0 of vertices marked with their indices plus one, and every marked vertex holds one, exactly one vertex is marked 1, every mark is at most n, n vertices are marked, and port 0 of each marked vertex is open. |
| `PanelMarkLabel` | When the terminals sit at port 0 of vertices of V marked with their indices plus one, and every marked vertex holds one, the panel label of a vertex of V is its name plus M times its mark. |
| `PanelChainNext` | On a port map whose labels pass the run and chain tests at every port, a port whose digit d is not 0 gives a port, at some vertex, of digit (d mod n) + 1. |
| `PanelMarksEach` | On a port map whose vertices carry names p below M and marks ρ at most n, n of them marked and one marked 1, labels that pass the run and chain tests over the input p + Mρ make every number from 1 to n a mark and the marks of the marked vertices distinct. |
| `PanelFromMarks` | On a connected port map whose marks are at most n > 0, with port 0 of every marked vertex open, every number from 1 to n a mark and the marked vertices carrying distinct marks, some terminals at port 0 of the vertices marked with their indices plus one make V, σ, n a patch, every marked vertex holding one. |

## Naming certificate of a panel ([certificate.go](certificate.go))

| Member | Statement |
|---|---|
| `PanelNamingCertificate` | For every M and every n > 0, one radius-one check over an alphabet of (M + n + 2)¹⁰⁰⁰ letters, reading only the marks, and one reading of names off the labels certify the panels, the disk patches whose terminals sit at port 0 of the vertices marked with their indices plus one: on a panel with at most M vertices exactly one labeling passes; on a port map with exactly one vertex marked 1 a passing labeling makes it a panel whose names are distinct and below M; and on a nonempty port map a passing labeling finds a vertex marked 1. |
