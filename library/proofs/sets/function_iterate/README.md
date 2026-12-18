# function_iterate — orbits of a map of a set into itself

A map T of a set S into itself moves each point d of S along its orbit,
the iterates `function_iterate(T, k, d)`, all of which stay in S
(`IterateStaysIn`). The iterates themselves and the laws by which they add
are `nat_num/nat_arith`'s; this chapter is about where an orbit goes when S
is finite.

On a finite set an orbit cannot keep finding new points: among the first
`card(S) + 1` iterates two coincide (`IterateRepeats`), and the stretch
between the two visits is a loop that an orbit can skip without changing
where it ends (`IterateShortcut`). So an orbit reaches a periodic point
(`EventuallyPeriodic`), and the first step at which it reaches any given
point is below `card(S)` (`FirstHitBound`). A choice of one periodic point
in the eventual cycle of each orbit is the same for a point and its image
(`PeriodicRepresentative`), and the first steps at which the orbits of d and
of T(d) reach it differ by one (`FirstHitZero`, `FirstHitStep`,
`FirstHitChoice`). When each step of T is joined both ways by walks of a
relation, so is every iterate (`IterateWalks`).

| Member | Statement |
|---|---|
| `IterateStaysIn` | the iterates of a point of S under a map of S into itself lie in S |
| `IterateRepeats` | under a map of a finite set S into itself, the orbit of a point of S revisits a point within any N ≥ card(S) steps |
| `IterateShortcut` | if the i-th and j-th iterates agree, i < j ≤ k, then k − j + i steps end where k steps do |
| `FirstHitBound` | under a map of a finite set S into itself, the first step at which the orbit of a point of S reaches r is below card(S) |
| `IterateDropFirst` | an orbit of positive length k from d is an orbit of length k − 1 from T(d) |
| `EventuallyPeriodic` | under a map of a finite set S into itself, the orbit of a point of S reaches a periodic point |
| `PeriodicRepresentative` | a map of a finite set S into itself picks in every orbit of a point of S a point the orbit reaches, the same for a point and its image |
| `FirstHitZero` | the orbit of d first reaches r at step 0 exactly when d is r |
| `FirstHitStep` | for d ≠ r, the orbit of d first reaches r one step after the orbit of T(d) does |
| `FirstHitChoice` | when the orbit of each point d of S reaches r(d), a map h gives the first step at which it does |
| `IterateWalks` | when each step from a point of S to its image is joined both ways by walks of E, so is each iterate |

The framework mechanics (typed cites, recorded deps, the shared family CNF
blob, replay) are the standard ones — see `library/chapter_constitution.md`.
