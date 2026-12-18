# fock_space — fermionic occupation states, Fock mode coefficients, Wick's identity and the Pascal inverse

The chapter is the combinatorics of fermions on the sites 0, 1, 2, …: a
state is a finite set of occupied sites, its Fock weight
`fock_weight(S)` is the sum of 2i + 1 over its sites, twice its energy
Σ(i + 1/2), and `fock_sign(i, S)` is −1 raised to the number of its sites
below i. The states below a cutoff, `fock_cut(n)`, are the subsets of the
sites below n, and the states of energy at most x are
`occupation_states(x)`. On these sets the chapter defines two tables by
recursion along the least mode, the Fock mode coefficients (`fock_modes`)
and the minors of an integer matrix (`fock_minor`), the binomial minors
being those of the matrix C(i + k, i). The product of two mode coefficients
summed over the states below a cutoff is `fock_product`, its supercommutator
`fock_supercommutator`, and the binomially weighted sum of those
`fock_weighted_supercommutator`; the chapter proves that past a cutoff the
last is the signed binomial minor on the diagonal. Its last theorem factors the identity on
pairs of states of bounded energy through two channels of states of
energy H + K ± σ (`FermionChannels`), the input that
`vector/tensor/wire_geometry` turns into a crossing of the state counts.
It reads nothing of tensors; the integer matrices it inverts are
set-indexed, through `vector/matrix`.

The chapter runs in five files after its definitions.

- **Occupation states** (`occupation.go`): the energy of a state is half
  its Fock weight; the states of bounded energy are finite in number, lie
  among the states below a cutoff, and those are the subsets of the sites
  below n.
- **Fermions** (`fermion.go`): Fock mode coefficients and binomial minors
  exist, a mode coefficient is homogeneous for the weight, and on states
  of one weight reading the first factor of the supercommutator through
  `fock_eval` changes neither of its channels (`FockEvalChannels`).
- **Wick's identity** (`wick.go`): one file because it is one argument,
  Wick's identity by induction on the number of modes
  (`FockSupercommutator`), through the brackets of the annihilators and
  creators with the mode coefficients and the products of coefficients
  summed over the states below a cutoff, whose private lemmas serve that
  theorem alone.
- **The Pascal inverse** (`pascal_inverse.go`): minors of a set-indexed
  integer matrix expand along any row and multiply by Cauchy–Binet; the
  minors of a unitriangular matrix are unitriangular for the weight and so
  have an integer left inverse (`matrix.UnitriangularInverse`), and the
  binomial minors on the sets of c sites of weight at most T are such a
  product (`PascalLeftInverse`), through Vandermonde's identity and
  `matrix.ProductLeftInverse`.
- **Channels** (`fermion_channels.go`): a binomial minor splits over the
  channels of energy H + K ± σ (`FermionBlock`), blocks at three-digit
  codes pair off with their readers (`BlockChannel`), and with the Pascal
  inverse the identity on pairs of states factors through those channels
  padded by (2M + 1)³ blocks (`FermionChannels`).

## Definitions

| Member | Statement |
|---|---|
| `FockWeightDef` | `fock_weight`: set(num) → num |
| `FockSignDef` | `fock_sign`: num → set(num) → int |
| `FockCutDef` | `fock_cut`: num → set(set(num)) |
| `OccupationStatesDef` | `occupation_states`: real → set(set(num)) |
| `FockEvalDef` | `fock_eval`: (set(num) → int → set(num) → set(num) → int) → set(num) → set(num) → set(num) → int |
| `FockProductDef` | `fock_product`: (set(num) → int → set(num) → set(num) → int) → num → set(num) → int → set(num) → set(num) → int → set(num) → int |
| `FockSupercommutatorDef` | `fock_supercommutator`: (set(num) → int → set(num) → set(num) → int) → num → set(num) → set(num) → int → int → set(num) → set(num) → int |
| `FockWeightedSupercommutatorDef` | `fock_weighted_supercommutator`: (set(num) → int → set(num) → set(num) → int) → num → set(num) → set(num) → num → int → int → set(num) → set(num) → int |
| `FockModes` | `fock_modes`: (set(num) → int → set(num) → set(num) → int) → bool |
| `FockMinor` | `fock_minor`: (num → num → int) → (set(num) → set(num) → int) → bool |
| `FockModesEmpty` | With no modes a table of mode coefficients is the identity at shift 0. |
| `FockModesExpand` | A mode coefficient expands along its least mode. |
| `FockMinorEmpty` | With no rows a minor is 1 on no columns and 0 on any other set. |
| `FockMinorExpand` | A minor expands along its least row. |

## Occupation states

| Member | Statement |
|---|---|
| `OccupationEnergy` | The energy of a finite set of levels i + 1/2 is half its Fock weight. |
| `OccupationWeight` | A finite set of levels has energy at most x exactly when its weight is at most 2x. |
| `FockWeightSites` | The weight of a finite set of sites is twice its site sum plus its size. |
| `FockWeightSquare` | k occupied sites have Fock weight at least k². |
| `FockCutSubsets` | The states below n are exactly the subsets of the sites below n. |
| `FockCutFinite` | There are finitely many states below a cutoff. |
| `FockCutWeight` | A finite set of sites of weight at most 2n is a state below n. |
| `OccupationCut` | The states of energy at most x lie below any cutoff n ≥ x. |
| `OccupationFinite` | There are finitely many states of energy at most H. |

## Fermions

| Member | Statement |
|---|---|
| `FockRemoveSite` | Taking an occupied site x out of a finite set of sites leaves a finite set with one site fewer, whose weight is lower by 2x + 1 and whose site sum is lower by x. |
| `FockModesExist` | Some table of coefficients satisfies the Fock mode recursion. |
| `FockModesHomogeneous` | A Fock mode coefficient Y(I, b, U, V) on finite sets vanishes unless 2b = w(U) − w(V) − w(I). |
| `FockEvalChannels` | On states of one weight, evaluating the first factor at its homogeneous shift leaves both channels of the binomially weighted supercommutator unchanged. |

## Wick's identity

| Member | Statement |
|---|---|
| `FockAnnihilatorBracket` | The annihilator of a site anticommutes with a Fock mode coefficient up to the single contractions of the site against its modes. |
| `FockCreatorBracket` | The creator of a site anticommutes with a Fock mode coefficient up to the single contractions of the site against its modes. |
| `FockSupercommutator` | Wick's identity at a fixed exponent: past a cutoff, the binomially weighted supercommutator of the mode coefficients of I and J between U and V is the signed binomial minor on the diagonal U = V and 0 off it. |

## The Pascal inverse

| Member | Statement |
|---|---|
| `SignDelete` | Removing a site k from a finite set flips the sign of a site l exactly when k lies below l. |
| `WedgeAntisymmetric` | Expanding a table of minors along two rows in either order gives opposite results. |
| `MinorsExist` | Every integer matrix has minors on finite sets of rows and columns, expanded along the least row. |
| `RowExpansion` | A minor expands along any row; along a row already present the expansion vanishes. |
| `MinorCauchyBinet` | Cauchy–Binet: a minor of a product AB is the sum over index sets of minors of A times minors of B. |
| `MinorsLowerUnitriangular` | The minors of a lower unitriangular matrix are unitriangular, ordered by Fock weight. |
| `MinorsUpperUnitriangular` | The minors of an upper unitriangular matrix are unitriangular, ordered by Fock weight. |
| `PascalLeftInverse` | The binomial minors on the sets of c sites of weight at most T have an integer left inverse there. |

## Channels

| Member | Statement |
|---|---|
| `BlockChannel` | A channel over X × {β < B³} whose blocks sit at three-digit codes pairs each block with a second factor reading the code's digits back, exactly when the leading digits match, and vanishes otherwise. |
| `FermionBlock` | The binomial minor P(W, J) between equal-size sets of modes, at two states of one weight, splits over the channels of energy at most H + K + σ and H + K − σ. |
| `FermionChannels` | For energies H, K ≤ M the identity on pairs of states of energy at most H and K factors over the integers through the states of energy at most H + K ± σ, each padded by (2M + 1)³ blocks. |
