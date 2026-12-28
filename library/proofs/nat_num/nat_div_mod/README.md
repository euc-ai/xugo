# nat_div_mod — Euclidean division on ℕ

This chapter is Euclidean division on ℕ: both constants are minted
here, with their ε-free specification, uniqueness, value laws, bounds
and iteration laws developed in `nat_div_mod.go`. The chapter also mints
`nat_digit`, the digits of a number in a base ([digits.go](digits.go)).

The chapter sits ABOVE the order: `Division`'s specification states
the remainder bound `nat_mod(m, n) < n`, so the definitional layer already
needs `<`. The proofs use `nat_order` for order and `nat_arith` for
addition and multiplication.

The sections follow this reading order:

- **Definitions**. Quotient and remainder exist by
  well-ordering on the representable remainders (`DivModExist`, the
  chapter's one appeal to `nat_order.WellOrdering`); the specification door mints nat_div
  and nat_mod from that existence (`divModSpec`, the ε-free
  characterization); `Division` / `DivZero` / `ModZero` read the spec
  off at the points where its COND guard decides.
- **Uniqueness**. A bounded remainder pins the
  representation: any pair meeting the three conditions IS (nat_div, nat_mod).
  The lemma form does the work; `DivModUniq` / `DivUniq` / `ModUniq`
  are its projections. Read at a multiply-add, it decodes: u copies of N
  with j < N added divide back into the quotient u and the remainder j
  (`DivModMultAdd`).
- **Values**. The ground table: dividing zero,
  dividing by self, the remainder's bound, and the `nat_mod = 0` ⇔
  exact-division bridge.
- **Laws**. How nat_div and nat_mod interact with `·` and
  `+`: dividing out a factor, the multiply-add decomposition, and the
  congruence-flavoured `ModMultAdd`. The residue of a sum is the sum of
  the residues, less the modulus when that sum reaches it (`ModAddCases`).
- **Bounds**. The order facts: the quotient never
  overshoots, dividing never grows, and the exact characterizations of
  a vanishing quotient. Doubling the dividend at most doubles the
  quotient and adds one: for d ≠ 0, div(2n, d) lies between
  2 · div(n, d) and 2 · div(n, d) + 1 (FloorDoubleBound).
- **Iteration**. Nested division: dividing twice is
  dividing by the product, and nat_mod is idempotent.
- **Powers of two** ([powers_of_two.go](powers_of_two.go)). A residue
  modulo 2^k lies below 2^k (`ModPowTwoLess`), and a power of a linear
  function of w, doubled, is eventually below 2^w
  (`PowTwoOvertakesPolynomial`): dividing w by d + 1 brings the bound
  to `nat_order.PowTwoOvertakesLinear`.
- **Digits** ([digits.go](digits.go)). `nat_digit(b, x, j)`, digit j
  of x in base b, is the quotient of x by b^j reduced mod b (`DigitDef`).
  The lowest digit is the remainder by b (`DigitZero`), a digit lies
  below a nonzero base (`DigitLess`), and in a base b^w digit j is the
  quotient by b^(wj) reduced mod b^w (`DigitPowBase`). Dividing by b^k
  moves the digits down by k (`DigitShift`), reducing mod b^k keeps the
  digits below k (`DigitMod`), the digits of digit k in base b^m are
  digits mk + j in base b (`DigitOfDigit`), and a number below b^n is
  determined by its first n digits (`DigitsDetermine`).
