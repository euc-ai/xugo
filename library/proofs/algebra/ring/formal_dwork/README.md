# formal_dwork — the Dieudonné–Dwork criterion and the Artin–Hasse exponential

Prove the Dieudonné–Dwork criterion by induction on coefficient degree. For the Artin–Hasse exponential the quotient is exp(pT). Apply vₚ(n!)≤n−1 at positive degree and justify the identities by coefficientwise truncation.

## Definitions

| Member | Statement |
|---|---|
| `DworkIntegralDef` | `dwork_integral`: num → real → bool |
| `ArtinHasseDef` | `artin_hasse`: num → (num → real) |

## Members

| Member | Statement |
|---|---|
| `ArtinHasseIntegral` | A rational series F with constant term one is p-integral exactly when F(T)ᵖ/F(Tᵖ) belongs to 1+pTℤ₍ₚ₎[[T]]. In particular the Artin–Hasse exponential is p-integral. — card |
