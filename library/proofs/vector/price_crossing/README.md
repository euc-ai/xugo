# price_crossing — the fermion state counts, their crossings and their bit rates

For fermions on the levels i + 1/2, the number D(H) = `occupation_count(H)`
of states of energy at most H crosses through two channels at the energies
H + K ± σ. The ratio log D(H)/√H tends to 2√A, where A is the integral of
log(1 + exp(−x)) over the half-line. At the cutoff H = x·(log 2/(2√A))²·i², the ratio log D(H)/(i·log 2)
tends to √x. Use x = t² and u² for the inputs and x = t² + u² ± δ
for the channels. The padding factor (2Mi² + 1)³ in each channel count is
polynomial in i, so it contributes zero to this bit-rate limit.
`vector/tensor/price_distance_crossing` turns these channels into the crossing
law `wire_crossing` of `vector/wire_geometry` for the price distances of a
spectral price.

The Fock weights, mode coefficients and Wick identity are developed in
`vector/fock_space`, the Pascal inverse in `vector/fermion_channels`, whose
`FermionChannels` is the channel factorization read here. The chapter reads the Lebesgue integral of
`real/` for the rates, and nothing of tensors.

- **Crossings** (`crossing.go`, `fermion_crossing.go`): a set-indexed
  factorization of the identity through two channels is a crossing of the
  counts (`CrossingFromFamilies`). The channel factorization
  `fermion_channels.FermionChannels` makes the counts D(H), D(K) cross through
  channels of (2M + 1)³·D(H + K ± σ) indices (`PaddedCrossing`), and the
  growth of the count absorbs the padding once the energies are scaled by
  n (`ScaledCrossing`); `FermionFactors` collects that crossing with the
  mode coefficients and minors it rests on. `ShiftedCrossing` in
  `shifted_crossing.go` takes the padded channels at the quadratic cutoffs
  instead, where the padding is absorbed because log of the padding over i
  tends to zero.
- **Growth** (`growth.go`): the count is monotone in the energy, and
  raising the energy by en multiplies it by any polynomial in n.
- **The partition function** (`energy_rates.go`): Z(n, b) factors over
  the levels, bounds the count by Rankin's bound and an exponential tilt,
  and its logarithm lies within log 2 of the integral of the level weight.
- **Rates** (`energy_rates_limit.go`): the limit A of the integrals of
  the level weight and the two rates that make `EnergyRates`.

## Definitions

| Member | Statement |
|---|---|
| `OccupationCountDef` | `occupation_count`: real → num |
| `CrossingMatricesDef` | `crossing_matrices`: num → num → num → num → bool |

## Crossings

| Member | Statement |
|---|---|
| `CrossingMonotone` | A factorization of the identity through two channels persists when the channels are enlarged. |
| `CrossingFromFamilies` | A set-indexed two-channel factorization of the identity is a crossing of the counts. |
| `PaddedCrossing` | For energies H, K ≤ M the state counts D(H), D(K) cross through channels of (2M + 1)³·D(H + K ± σ) indices. |
| `ScaledCrossing` | For every slack e > 0, the state counts at energies h·n and k·n cross through the counts at (h + k ± s + e)·n once n is large. |
| `FermionFactors` | On finite occupation states the binomially weighted supercommutator of the Fock mode coefficients, with its first factor read through fock_eval or not, recovers the signed binomial minor coefficient by coefficient. The two shifted channels factor the identity over the integers. |
| `ShiftedCrossing` | Two wires with positive input bit rates t and u admit integral decompositions with intermediate bit rates tending to √(t²+u²+δ) and √(t²+u²−δ) whenever ∣δ∣<t²+u². |

## Growth of the state count

| Member | Statement |
|---|---|
| `OccupationMonotone` | The state count occupation_count is monotone in the energy. |
| `LogSqrtSlack` | For every rate e > 0, past some n there are m and k with (an + 1)^d ≤ 2^m, 2cn ≤ k² and m(m + k) ≤ en. |
| `OccupationShift` | If every state of energy at most H has at most k levels, raising the energy by m(m + k) multiplies the state count by at least 2^m. |
| `OccupationGrowth` | Raising the energy by en multiplies the state count by any polynomial (an + 1)^d for all H ≤ cn, once n is large. |

## The partition function

| Member | Statement |
|---|---|
| `OccupationPartitionFunction` | The partition function of the states below n factors over the levels: Σ_S exp(−b·E(S)) = Π_{i<n}(1 + exp(−b(i + 1/2))). |
| `LevelFactorPositive` | Every factor 1 + exp(−b(i + 1/2)) of the partition function is positive. |
| `OccupationPartitionPositive` | The partition function Z(n, b) of the states below n is positive at every b. |
| `OccupationRankin` | Rankin's bound: for b ≥ 0 and n ≥ h, the number of states of energy at most h is at most exp(b·h)·Z(n, b). |
| `OccupationTilt` | Under a tilt b₁ ≤ b ≤ b₂ the partition function is at most exp(−b·l)·D(h) plus the two tilted tails exp((b₂ − b)l)·Z(n, b₂) and exp((b₁ − b)h)·Z(n, b₁). |
| `DecreasingIntegralTest` | For f continuous and decreasing on [0, ∞) and step w > 0, the integral from 0 to n·w lies between w times the right-end sum and that sum plus w(f(0) − f(n·w)). |
| `LevelWeight` | log(1 + exp(−x)) is continuous, decreasing, and lies in (0, exp(−x)]. |
| `LogPartitionBounds` | For b > 0, b·log Z(n, b) lies within b·log 2 of the integral of log(1 + exp(−x)) from 0 to n·b. |

## The rates

| Member | Statement |
|---|---|
| `LevelIntegralMonotone` | The integral of log(1 + exp(−t)) from 0 grows with its upper end. |
| `LevelIntegralLimit` | The integrals of log(1 + exp(−x)) from 0 to n tend to A, its Lebesgue integral over the half-line, and each integral from 0 to x ≥ 0 is at most A. |
| `LevelIntegralPositive` | The integral A of log(1 + exp(−x)) over the positive half-line is positive. |
| `OccupationUpperRate` | For h > 0, log D(h) ≤ 2√A·√h + log 2. |
| `OccupationLowerRate` | For 0 < ε ≤ 1/8, log D(h) ≥ (2 − 6ε)·√A·√h once h is large. |
| `EnergyRates` | For singly occupied levels i+1/2 the cumulative state count D(H) satisfies log D(H)/√H → 2√A, where A is the integral of log(1+exp(−x)) over the positive half-line. |

