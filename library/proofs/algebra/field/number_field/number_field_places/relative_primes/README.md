# relative_primes — the primes of a number field in an extension, the localized integers and the product formula

The chapter carries the primes of a host F into an extension E ⊇ F of hosts (`nf_extension`), on the vocabulary, the prime ideals and the orders of `number_field_places`. At a nonzero prime P of F the localization of the integers of F, the elements of nonnegative order at P, is a discrete valuation ring, and over it the integers of E localized at P are free of rank [E:F] (`LocalizedIntegerModule`). The extended ideal P𝒪_E has exponent e(W/P) at each prime W above P, orders restrict to W with that factor, and Σ e(W/P)·f(W/P) = [E:F] (`RelativePrimeSplitting`), read off the multiplicity of p in the norms of one principal ideal of F computed in F and in E. The primes of a host above a rational prime p are the primes over the one prime of the rational subfield above p (`RationalPrimeFibre`).

`ProductFormula` is proved first for a nonzero algebraic integer x. The norm of the principal ideal x𝒪 is the absolute value of the rational norm of x, the product of its images under the embeddings, so its logarithm is the sum of the archimedean logarithms log ∣u(x)∣ (`number_field_places.PrincipalNormLogOverEmbeddings`). Factoring x𝒪 into powers of the primes, the orders of x as exponents, writes the same norm as the product of the prime norms p^f raised to those orders, so the weighted finite logarithms sum to the negative of its logarithm divided by the degree, and the two cancel. A nonzero element x clears its denominator as x·b = y with nonzero algebraic integers y and b, and both sums add over a product, so the formula for y and b gives it for x. Under an extension the weights of the primes above P sum to the weight of P, since Σ e·f = [E : F] and the indices multiply along the tower, and the finite logarithm at a prime W above P is the one at P, the order and the absolute ramification index both scaling by e(W/P).

## Members

| Member | Statement |
|---|---|
| `LocalizedIntegerModule` | At a nonzero prime P of F, below an extension E, P has a uniformizer, and the localization of the integers of F at P, the elements of nonnegative order, is a discrete valuation ring. Over it the integers of E localized at P are free of rank [E:F], and integers of E approximate them to any order at the primes above P. Membership in the powers of P𝒪_E is read off the orders at those primes |
| `RelativePrimeSplitting` | Above a nonzero prime P of F an extension E has finitely many primes W, and Σ e(W/P)·f(W/P) = [E:F] over them. The absolute indices at W are those at P times the relative ones, orders at W restrict to e(W/P) times orders at P, and the relative indices multiply along a further extension. It gathers `RelativeDegreeSum`, `RamificationProduct`, `ResidueExtension`, `OrderRestriction` and `RelativeIndicesTower` |
| `ProductFormula` | For a nonzero element x of a host, the archimedean logarithms log ∣u(x)∣ averaged over the embeddings and the weighted finite logarithms, over the finitely many primes where x has nonzero order, sum to zero. Under an extension the weights of the primes above P sum to the weight of P, and the finite logarithm of x at a prime above P is the one at P |

### Localization at a prime

| Member | Statement |
|---|---|
| `LocalizationAtPrime` | The integers of a host localized at P are the subring localization of the integers at P |
| `LocalizationSubring` | The integers of a host localized at a nonzero prime P form a subring of the host holding the integers and the inverse of every integer off P |
| `LocalizationByOrder` | An element of a host lies in the localization of its integers at a nonzero prime P exactly when it is zero or has nonnegative order at P |
| `LocalizationInExtension` | For hosts F ⊆ E and a prime W of E above a prime P of F, the localization of the integers of E at W meets F in the localization of the integers of F at P |
| `LocalizationDomain` | The localization of the integers of a host at a nonzero prime is an integral domain inside the host, with the host's zero, one, addition and multiplication |
| `LocalizationUnits` | An element of the localization at a nonzero prime is a unit of it exactly when it is nonzero of order zero |
| `LocalizationLocalRing` | The localization of the integers of a host at a nonzero prime is a local ring |
| `LocalizationPrincipalIdealDomain` | The localization of the integers of a host at a nonzero prime is a principal ideal domain |
| `LocalizationNotField` | The localization of the integers of a host at a nonzero prime is not a field |
| `LocalizationFractionField` | The host is the fraction field of the localization of its integers at a nonzero prime |
| `LocalizedIntegersFree` | The integers of E localized at a nonzero prime P of F form a free module of rank [E:F] over the localization of the integers of F at P |
| `LocalizedApproximation` | An element of the integers of E localized at a nonzero prime P of F is approximated by an integer of E to any order at all the primes of E above P |
| `FiniteLogAbsLaws` | The logarithmic absolute value at a prime P of a host sends the rational prime p under P to −log p, and a nonzero element lies in the localization at P exactly when its value is at most zero |

### Extensions

| Member | Statement |
|---|---|
| `ExtensionFinite` | In a tower ℚ ⊆ F ⊆ E of number fields, E is finite over F and F over the rationals |
| `ExtensionSubfield` | In an extension of hosts F ⊆ E, F is a subfield of E with the restricted ring and the same integer image, and the integers of F are a subring of E inside the integers of E |
| `IntegersInclusion` | In an extension of hosts F ⊆ E, the integers of F are the ring of E restricted to them and include into the integers of E as a ring homomorphism |
| `PrimeAboveContraction` | A prime W of E above a nonzero prime P of F is a nonzero prime containing P whose contraction to the integers of F is P |
| `UnitOrderInExtension` | An element of F of order zero at a nonzero prime P has order zero at every prime of E above P |
| `OrderInExtension` | For a uniformizer t at a nonzero prime P of F, an element x of F of nonnegative order at P has order ord_P(x)·ord_W(t) at every prime W of E above P |
| `ExtendedPrimeIdeal` | A nonzero prime P of F generates a nonzero ideal P𝒪_E of the integers of E, which contains P |
| `ExtendedPrimeUniformizerExponent` | The exponent of P𝒪_E at a prime W above P is the order at W of a uniformizer at P |
| `ExtendedPrimeExponent` | The exponent of P𝒪_E at a prime W above P is the relative ramification index e(W/P) |
| `PrimePowerInExtension` | For a prime W of E above a nonzero prime P of F, each power Pⁿ in the integers of F lies in Wⁿ in the integers of E |
| `IdealPowerExponents` | The power Jⁿ of a nonzero ideal J of the integers of a host is a nonzero ideal whose exponent at each prime is n times that of J |
| `ExtendedPrimeExponentOffFibre` | The ideal P𝒪_E has exponent zero at each prime of E not above P |
| `ExtendedPrimePowerMembership` | An integer x of E lies in the r-th power of P𝒪_E exactly when it is zero or its order at each prime W of E above P is at least r·e(W/P) |

### Primes in an extension

| Member | Statement |
|---|---|
| `CommonRationalPrime` | A prime W of E above a nonzero prime P of F lies over the same rational prime as P |
| `OrderRestriction` | The order at a prime W of E above P of a nonzero element of F is e(W/P) times its order at P |
| `RamificationProduct` | For a prime W of E above P, e(W) = e(P)·e(W/P) |
| `ResidueExtension` | The residue field at a prime W of E above P is a finite field containing the image of the residue field at P, of degree f(W/P) over it, and f(W) = f(P)·f(W/P) |
| `RelativeIndicesTower` | Relative ramification indices and residue degrees multiply along a tower F ⊆ E ⊆ L |
| `PrimeContraction` | A prime W of E above the rational prime below a prime P of F contracts to a prime of F above that rational prime, and W lies over P exactly when the contraction is P |
| `IsolatedUniformizer` | A nonzero prime P has an integral uniformizer lying in no other prime above the same rational prime |
| `RelativeDegreeSum` | Above a nonzero prime P of F there are finitely many primes Q of E, and Σ e(Q/P)·f(Q/P) = [E : F] over them |

### Principal norms

| Member | Statement |
|---|---|
| `ExtensionRationals` | An extension of hosts F ⊆ E has one field of rationals: the rational maps of F and E agree on every rational |
| `PrincipalNormTower` | In an extension E of F, the principal ideal of a nonzero integer x of F has the norm of its principal ideal in F raised to [E : F] |
| `PrincipalNormMultiplicity` | The multiplicity of a rational prime p in the norm of the principal ideal of a nonzero integer x is Σ f(Q)·ord_Q(x) over the primes Q above p |
| `MapPowOn` | A map that keeps the identity and is multiplicative on a set closed under the operation keeps the powers of the set's elements |
| `MultiplicityPow` | The multiplicity of a prime p in mⁿ is n times its multiplicity in m, for m nonzero |

### The rational subfield

| Member | Statement |
|---|---|
| `RationalPrimeFibre` | The primes of a host K above a rational prime p are the primes of K over the one prime of the rational subfield above p, which is unramified and has norm p |
