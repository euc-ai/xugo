# disk_euler — the Euler criterion for a port disk

The chapter holds the corner runs of a port map, the corner gradients and potentials of a patch, the free coordinates of its flows, the weightings that annihilate every flow, and, built on them, the Euler criterion for a patch to be a disk (`DiskEuler`). It reads the port maps, darts, oriented area, flows and routing of `port_map`, the free real modules of `algebra/module`, and the orbits of `sets/function_iterate`.

To identify each corner run, iterate rotation after pairing and halt at boundary darts. The orbits of this map of the finite dart set are the subject of `sets/function_iterate`: a periodic point chosen in each orbit is the same at both ends of any allowed step, which gives one representative for the run, and the first step at which an orbit reaches it is smaller than the number of darts, since a repeated dart would permit a shorter path. [Corner runs proof](corner_runs.go)

A patch (`port_patch`) is a connected port map with `n > 0` terminals, `b` listing `n` distinct open darts in order. On a patch the cyclic differences of a potential constant on the corner runs form a flow, since the run through a dart continues at the next port after its mate. `CornerPotential` is assembled from `CornerPotentialConstant` (its kernel), `CornerGradientFreedom` (the gradient space, integrated along rotation arcs spanning the run representatives) and `PortFlowFreedom` (the flow space, read off a spanning tree whose other inner pairs are opened and balanced at one terminal). [Corner potential proof](corner_potential.go)

A patch is a disk exactly when it satisfies the Euler count and each rotated terminal runs into the next (`DiskEuler`). Read through a cyclic primitive, the area of two balanced sequences is a pairing (`PortAreaPrimitive`). So the defect of a flow's primitive pairs with any flow to the total area less the boundary area. A weighting orthogonal to every flow comes from a vertex potential (`FlowAnnihilator`); on a disk it corrects the primitive into a potential constant on runs. Comparing the free coordinates of the corner gradients inside the flows (`PortFreedomNested`) turns "every flow is a corner gradient" into the Euler count. [Disk proof](disk_euler.go)

## Members

| Member | Statement |
|---|---|
| `CornerRuns` | Rotation after pairing, halted at the boundary darts, picks one representative dart for each corner run and gives every dart a height below four times the vertex count: zero at the representative, and one more than the height of its successor elsewhere. |
| `CornerPotential` | The cyclic differences of run-constant potentials are flows and have the constant potentials as kernel. Their image has one fewer free coordinate than the number of runs. The full flow space has one coordinate for each inner pair left after retaining one per vertex-tree edge and one for each terminal other than the distinguished terminal. |
| `DiskEuler` | A patch with n terminals is a disk exactly when its runs and vertices together number its inner pairs plus n + 1 and each rotated terminal runs into the next terminal. |

### Corner potentials

| Member | Statement |
|---|---|
| `PortRunStep` | A corner run continues from a dart off the boundary to the next port after its mate. |
| `CornerPotentialConstant` | On a connected port map, a potential constant on the corner runs whose rotation differences all vanish is constant. |
| `CornerGradientFreedom` | The corner gradients of a connected port map with terminals have one free coordinate fewer than there are corner runs. |

### Flows

| Member | Statement |
|---|---|
| `PortFlowFreedom` | The flows of a connected port map with n terminals have one free coordinate for each inner pair and each terminal, less one for each vertex. |
| `FreeModulePointwiseHom` | A map between free real modules, the target on a finite set, that is additive and homogeneous at every coordinate and vanishes off the target set is a module homomorphism. |
| `FlowAnnihilator` | A weighting of the darts that pairs to zero with every flow comes from a potential c on the vertices: it is c at the vertex of each opening, and across each pair off the openings its difference is the difference of c at the two vertices. |
| `PortFreedomNested` | Of two families P ⊆ Q of functions on the darts, P closed under sums and scalar multiples, with p and q free coordinates, p = q exactly when every member of Q agrees on the darts with a member of P. |
