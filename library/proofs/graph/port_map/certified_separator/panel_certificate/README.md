# panel_certificate — the radius-one certificate of a disk patch

`PanelCertificate` certifies a disk patch with a radius-one check. Each vertex is named by its panel label (`panel_label`), its name plus M times the base-(n + 1) digits of the terminals at its four ports (`PanelNames`), so the darts get distinct codes 4·label(u) + j (`PanelCodes`). A passing label packs a tree label below L, then four dart fields below W, one for each port, each a kind bit, a tag below Γ and a height, then a total (`PanelLabelFields`, `PanelLabelOfFields`, `PanelLabelBound`, `PanelAlphabet`). The checks split into the tree checks on the lowest field and four tests at the plain ports (`PortChecksSplit`, `PanelChecksSplit`, `PanelChecksRead`). The run test asks the dart fields to meet the run conditions, `«run labels»`, at every dart (`PanelRunLabels`). A labeling meeting them exists (`RunLabelsExist`, from the end of the walk from each dart, `PortWalkEnd`) and is unique (`RunLabelsUnique`), and its darts of height 0 are exactly as many as the corner runs (`RunLabelsCount`). The sum test asks each total to add the vertex's Euler weight to the totals one level down the spanning tree, so the totals sum the Euler weights (`port_tree_label.TreeSums`, `port_tree_label.TreeSumsUnique`, `port_tree_label.TreeSumsExist`, `PanelEulerSum`). The root test asks the total at the root, the one vertex of depth 0 (`port_tree_label.TreeRootUnique`), to be the Euler count 4|V| + 2(n + 1). The chain test asks the dart after each terminal to name the next terminal (`RunLabelsChain`). The Euler count and the chain make the patch a disk (`disk_euler.DiskEuler`): a passing labeling gives both (`PanelChecksDisk`), a disk carries one (`PanelChecksExist`), and two passing labelings are equal (`PanelChecksUnique`). [Run labels](run_labels.go), [Encodings](panel_labels.go), [Panel certificate](panel_certificate.go)

`PanelCertificateSound` makes that check sound on every named port map. Its label stacks, above the panel label, a tree label rooted at the vertex of the first terminal (`PortChecksStack`, `PortChecksStackUnique`, `PanelRootedExist`, `PanelRootedUnique`), so on any nonempty port map with distinct names and n distinct terminals among its darts a passing labeling makes the map a patch (`PanelRootedSound`) and then a disk. The rooted test (`port_rooted_test`) and the panel checks read the rows behind the ports only at the four ports (`port_test_local`, `PanelRootedLocal`), so they are read at the plain ports (`PortChecksPlain`, `PortChecksRead`). [The checks of a radius-one test](port_checks.go), [Rooted tree labels](rooted.go), [Sound panel certificate](sound_certificate.go)

## Definitions

| Member | Statement |
|---|---|
| `PanelLabelDef` | `panel_label`: num → num → (num → prod(num, num)) → (num → num) → num → num |
| `PortRootedTestDef` | `port_rooted_test`: num → num → num → (num → num) → num → num → (num → num) → (num → num) → (num → num) → bool |
| `PortTestLocalDef` | `port_test_local`: (num → num → (num → num) → (num → num) → (num → num) → bool) → bool |
| `PortMarkedDef` | `port_marked`: set(num) → num → (num → num) → (num → prod(num, num)) → bool |
| `PortPanelDef` | `port_panel`: set(num) → (prod(num, num) → prod(num, num)) → num → (num → num) → bool |

## Panel encodings ([panel_labels.go](panel_labels.go))

| Member | Statement |
|---|---|
| `PanelNames` | The patch labels are distinct names below M·(n+1)⁴ whose base n+1 digits mark the terminals at each port. |
| `PanelCodes` | The dart codes 4·label(u)+j are distinct and below 4M(n+1)⁴, and each terminal's digit is its index plus one. |
| `PanelLabelBound` | A tree label below A, four fields below E and a total below E pack below A·E⁵. |
| `PanelLabelFields` | The fields of a packed panel label are read back by division: the dart fields are the base-E digits of its quotient by A. |
| `PanelLabelOfFields` | Every number is the panel label of its fields. |
| `PanelAlphabet` | With P = M+n+2, dart codes and indices fit below P⁶, fields and totals below P¹⁰, and a panel label below P¹⁰⁰⁰. |

## Run labels ([run_labels.go](run_labels.go))

| Member | Statement |
|---|---|
| `RunLabelsConstant` | Along a corner run, a labeling meeting the run conditions keeps its kind and tag. |
| `RunLabelsDescend` | The heights lead from every dart along its run to a dart of height 0. |
| `RunLabelsZeros` | A dart has height 0 exactly on the boundary or with kind 0 and its own code as tag; no run holds two such darts. |
| `RunLabelsUnique` | Two labelings meeting the run conditions agree on every dart. |
| `RunLabelsCount` | A labeling meeting the run conditions has as many darts of height 0 as there are corner runs. |
| `RunLabelsChain` | The run after a terminal ends at the next terminal exactly when the dart after it has kind 1 and the next index as tag. |
| `PortWalkEnd` | The walk from a dart by rotation after pairing has exactly one end, its first terminal or else its dart of least code, and a step off the boundary keeps it. |
| `RunLabelsExist` | A port map with one-to-one dart codes below A, its terminals among the darts, β one more than the index at each terminal, and n ≤ A carries a labeling meeting the run conditions, with kinds that are bits, tags below A and heights below 4\|V\|. |
| `RunLabelsTransfer` | Labelings that agree on the darts meet the run conditions together. |

## Panel certificate ([panel_certificate.go](panel_certificate.go))

| Member | Statement |
|---|---|
| `PanelPatchFacts` | A named patch has its terminals among the darts, a vertex at its first terminal, and positive M and n. |
| `PanelTreeLabels` | On a patch with names below M, the tree bases B and L are positive, and some labeling passes the tree checks over the panel labels with every vertex reading the number of vertices. |
| `PanelChecksSplit` | The panel checks split into the tree checks on the lowest fields and the run, chain, sum and root tests at the plain ports. |
| `PanelRunLabels` | The run tests at every port are the run conditions on the dart fields, read dart by dart with the codes and boundary digits. |
| `PanelEulerSum` | With as many darts of height 0 as runs, the weights sum to 4\|V\| + 2(n+1) exactly when the disk's Euler count holds. |
| `PanelChecksRead` | A labeling passing the panel checks has spanning-tree lowest fields, dart fields meeting the run conditions, totals summing the weights, and passes the root and chain tests. |
| `PanelChecksDisk` | A patch whose panel checks some labeling passes is a disk. |
| `PanelChecksUnique` | At most one labeling passes the panel checks. |
| `PanelChecksExist` | A disk carries a labeling that passes the panel checks. |
| `PanelCertificate` | For a connected patch with n > 0 marked terminals and at most M vertices, disk validity is equivalent to a unique radius-one certificate over an alphabet of size at most (M+n+2)^1000. |

## The checks of a radius-one test ([port_checks.go](port_checks.go))

| Member | Statement |
|---|---|
| `PortChecksInputs` | The checks of a radius-one test read the inputs only at the vertices of the map and behind their ports, so two inputs that agree on the vertices pass the same labelings. |
| `PortChecksPlain` | A radius-one test that reads the ports only at the four ports is passed exactly when the labeling vanishes off V, stays below the alphabet bound on V, and passes the test at every vertex of V with its ports read uncut. |
| `PortChecksRead` | A labeling that passes a radius-one test reading the ports only at the four ports vanishes off V, stays below the alphabet bound on V, and passes the test at every vertex of V with its ports read uncut, the bound and the test stated apart. |
| `PortChecksStack` | For C > 0, two radius-one tests stacked in one label, s read off the quotient by C under the input q and t off the residue mod C under the input f computes from q and the quotient, at the vertex and behind its ports, with f(0, 0) = 0, are passed below C·D exactly when the quotients pass s below D under q and the residues pass t below C under those inputs. At f(a, d) = a both layers are tested under q. |
| `PortChecksStackUnique` | With C > 0 and f(0, 0) = 0, when x is the one labeling passing s below D under q and w the one labeling passing t below C under the inputs f(q(u), x(u)), exactly one labeling passes the stack of the two tests below C·D. |
| `PortChecksSplit` | A radius-one test that adds a port-local condition to the tree test on the lowest field splits into the tree checks, the bound, and the condition at the plain ports. |

## The rooted tree labels ([rooted.go](rooted.go))

| Member | Statement |
|---|---|
| `PanelFirstTerminal` | With distinct names and n distinct terminals among the darts, the panel label of a vertex has a digit 1 exactly when n > 0 and the vertex carries the first terminal. |
| `TreeTestDescent` | On a port map whose labeling passes the tree test at every vertex, every vertex reaches a vertex of depth 0. |
| `PanelRootedLocal` | The rooted test, which asks for the tree test on names q of the panel labels, for a vertex of depth 0 to hold the first terminal, and for the port of every terminal to read its own panel label behind it and the same port in reverse, reads the rows behind the ports only at the four ports (`port_test_local`). |
| `PanelRootedChecks` | A labeling passes the rooted tree checks on the panel labels exactly when it vanishes off V, stays below A on V, and passes the rooted test at every vertex of V with its ports read uncut. |
| `PanelRootedRead` | A labeling that passes the rooted tree checks vanishes off V, stays below A on V, passes the tree test on the names q at every vertex, has the first terminal at every vertex of depth 0, and at the port of every terminal reads its vertex's own panel label behind the port and the same port in reverse. |
| `PanelRootedExist` | A patch with distinct names below M carries a labeling that passes the rooted tree checks in base B = (M(n+1)⁴ + 2)⁴ over B⁵ letters, on the names q that are 0 at a panel label holding the first terminal and the label plus one at every other. |
| `PanelRootedSound` | A nonempty port map with distinct names below M and n distinct terminals among its darts that carries a labeling passing the rooted tree checks is a patch. |
| `PanelRootedUnique` | On a port map, at most one labeling passes the rooted tree checks in a positive base. |

## Panel certificate sound on every named port map ([sound_certificate.go](sound_certificate.go))

| Member | Statement |
|---|---|
| `PanelStackBases` | With P = M + n + 2 and Q = M(n+1)⁴ + 2, the constants B = Q⁴, L = Q²⁰, W = P¹⁰, Γ = P⁶ and C = P⁵⁰⁰ are positive, and P¹⁰⁰⁰ = C·C. |
| `PanelStackAlphabet` | For positive M and n and the same five constants, B exceeds M and n and is at least 4; 4M(n+1)⁴ and n are at most Γ; 8MΓ is at most W and 4M + 2n + 2 below it; and L·W⁵ and B⁵ are at most C. |
| `PanelCertificateSound` | For every M and n, one radius-one check over an alphabet of (M + n + 2)¹⁰⁰⁰ letters, with the names and the terminals as its input, is passed by exactly one labeling on a patch with distinct names below M exactly when the patch is a disk, and on any nonempty port map with distinct names below M and n distinct terminals among its darts a passing labeling makes the map a patch and a disk. |
