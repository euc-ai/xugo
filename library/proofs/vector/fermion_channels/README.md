# fermion_channels — minors of set-indexed integer matrices, the Pascal inverse and the channels of fermion pairs

The chapter takes the states of `vector/fock_space` — finite sets of
occupied sites, their Fock weights and signs, the states below a cutoff and
those of bounded energy — and its tables of minors (`fock_minor`) and of
Fock mode coefficients, and proves two things about them. The minors of a
set-indexed integer matrix expand along any row and multiply by
Cauchy–Binet, so the binomial minors on the sets of c sites of weight at
most T have an integer left inverse (`PascalLeftInverse`), through the
set-indexed inverses of `vector/matrix`. With that inverse and Wick's
identity of `vector/fock_space` (`FockSupercommutator`), the identity on
pairs of states of bounded energy factors through two channels of states of
energy H + K ± σ (`FermionChannels`), the input that
`vector/price_crossing` turns into a crossing of the state counts.
It reads nothing of tensors.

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

## The Pascal inverse

| Member | Statement |
|---|---|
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
