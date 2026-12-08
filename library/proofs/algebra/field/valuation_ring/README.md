# valuation_ring — a subring and a proper ideal of a field lie in a valuation ring

A valuation ring of a field is a subring V that holds x or x⁻¹ for every
nonzero x of the field. Every subring R of a field and every proper ideal I
of R lie in one in which no member of I is a unit. By Zorn's lemma there is a
subring V, maximal among the subrings holding R in which I generates a proper
ideal K. For a nonzero x, one is not the value of a polynomial over K at x or
not at x⁻¹, since x x⁻¹ = 1; there V[x] or V[x⁻¹] is again such a subring, so
by maximality it is V. The values at x of the polynomials over an ideal J of a
subring B form an ideal of B[x], which keeps I's ideal proper when x is
adjoined; and a relation one = f(x) = g(x⁻¹) over J shortens, one term at a
time, until it says that one lies in J.

Statements and their proofs follow the constitution
(`library/chapter_constitution.md`).

## Members

| Member | Statement |
|---|---|
| `ValuationRingDominates` | a subring of a field and a proper ideal of it lie in a valuation ring of the field in which no member of the ideal is a unit |
| `SubringUnitInverse` | a member of a subring of a field is a unit of it exactly when it is nonzero and its inverse lies in the subring |
| `ValuationNonUnitsPrime` | the non-units of a valuation ring of a field form a prime ideal of it |
| `ValuationCentrePrime` | the members of a subring that a ring homomorphism into a valuation ring sends to non-units form a prime ideal |
| `ValuationNonunitsIdeal` | the non-units of a valuation ring form an ideal of it |
| `ValuationRingIntegrallyClosed` | a valuation ring of a field is integrally closed in the field |
| `ValuationRootNearResidue` | over an algebraically closed field, a monic polynomial over a valuation ring V whose value at c ∈ V is a non-unit of V has a root ρ with c − ρ in V and a non-unit there |
