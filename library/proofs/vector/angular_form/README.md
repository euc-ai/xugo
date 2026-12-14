# angular_form — angular transgression forms, the normalized angular volume and radial cutoffs on Euclidean space

The chapter defines the local forms from which a Thom form is
assembled: the transgression of the curvature Pfaffian along an affine
path of connections, the normalized angular volume form in even
dimension, and smooth radial cutoff functions. It
holds four definitions and one theorem, that a radial cutoff exists
between any two positive squared radii; the forms are those of
[vec_form](../vec_form/README.md), and the transgression applies the
homotopy operator of [form_homotopy](../form_homotopy/README.md).

On a Euclidean open set with a skew one-form connection B and a unit section u,
`angular_connection_difference⟨d⟩(W, r, B, u)` is the skew difference
$u(Du)^{\mathrm{T}} - (Du)u^{\mathrm{T}}$ whose addition makes u parallel, and
`angular_transgression⟨d⟩(W, r, B, u)` applies the homotopy operator to the
normalized curvature Pfaffian along the affine path $B + t\alpha$. In even
dimension $2m + 2$, `even_angular_volume(m, y, P)` is the normalized radial
volume form $\frac{m!}{2\pi^{m+1}\lvert y\rvert^{2m+2}}\det[y, P]$ off the origin. A
smooth radial cutoff `radial_cutoff(a, b, ρ)` equals $-1$ up to $a$ and $0$
from $b$ for positive squared radii $0 < a < b$; one exists for every such pair
(`RadialCutoffExists`).

The `manifold/thom_form` chapter assembles these local forms into a
compactly supported Thom form, and `manifold/chern_thom` uses them in its
calculation on a line bundle.

## Members

| Member | Statement |
|---|---|
| `ConnectionDifferenceDef` | `angular_connection_difference⟨d⟩(W, r, B, u)`: skew difference $u(Du)^{\mathrm{T}} - (Du)u^{\mathrm{T}}$ making u parallel |
| `TransgressionDef` | `angular_transgression⟨d⟩(W, r, B, u)`: homotopy operator applied to $\operatorname{Pf}(\Omega/(2\pi))$ along $B + t\alpha$ |
| `AngularVolumeDef` | `even_angular_volume(m, y, P)`: normalized angular volume form on $\mathbb{R}^{2m+2} \setminus \lbrace 0 \rbrace$ |
| `RadialCutoffDef` | `radial_cutoff(a, b, ρ)`: smooth real function equal to $-1$ up to $a$ and $0$ from $b$ |
| `RadialCutoffExists` | A smooth radial cutoff exists between any two positive squared radii $0 < a < b$ |
