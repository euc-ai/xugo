# group_fourier — the Fourier coefficients of a function on a finite abelian group: inversion, uniqueness, translation and convolution

A complex function f on a finite group G has one Fourier coefficient for
each character χ of G, the sum $\sum_{t\in G} f(t)\cdot\chi(t)$.
Translation and convolution need only that χ be a homomorphism into the
nonzero complex numbers: translating f by a, t ↦ f(a⁻¹·t), multiplies its
coefficient by χ(a), and the coefficient of a convolution
$\sum_{s\in G} f(s)\cdot g(s^{-1}t)$ is the product of the two
coefficients, the sums exchanged and each inner sum a translated
coefficient. On a finite abelian group the coefficients give the function
back: summed against the conjugate characters at t they give |G|·f(t),
because Σ_χ χ(s)·conj(χ(t)) is |G| at s = t and 0 elsewhere (the second
orthogonality relation, `group_character.CharacterSecondOrthogonality`). So
a function whose coefficients all vanish is zero on the group.

No constant names the coefficient: each statement writes the sum out, as
the character chapter writes its orthogonality relations.

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.

## Translation and convolution (fourier.go)

| member | statement |
|---|---|
| `FourierTranslation` | for χ a homomorphism into ℂ^× and a ∈ G: $\sum_{t\in G} f(a^{-1}t)\cdot\chi(t) = \chi(a)\cdot\sum_{t\in G} f(t)\cdot\chi(t)$ |
| `FourierConvolution` | for χ a homomorphism into ℂ^×: $\sum_{t\in G} \bigl(\sum_{s\in G} f(s)\cdot g(s^{-1}t)\bigr)\cdot\chi(t) = \bigl(\sum_{s\in G} f(s)\cdot\chi(s)\bigr)\cdot\sum_{t\in G} g(t)\cdot\chi(t)$ |

## Inversion and uniqueness (fourier.go)

| member | statement |
|---|---|
| `FourierInversion` | on a finite abelian group, the Fourier coefficients of f summed against the conjugate characters at t give \|G\|·f(t) |
| `FourierUniqueness` | on a finite abelian group, a function whose Fourier coefficients all vanish is 0 at every point of the group |
