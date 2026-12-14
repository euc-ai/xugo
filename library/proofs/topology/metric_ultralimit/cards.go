package metric_ultralimit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/cat_comparison"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

var PointedUltralimit = pointedUltralimitThm{family.Add(registry.ProofEntry{
	Name: "PointedUltralimit",
	Key:  "prop_2ece799c90e760ae",
	Reading: "A countably indexed family of pointed metric spaces encoded by real " +
		"sequences has a pointed ultralimit on the same carrier. Rescaling preserves " +
		"geodesics, CAT(0) comparison and locally bounded equicontinuous data.",
	Deps: []registry.EntryLike{
		ultrafilter.CompactLimit,
		representative_host.RepresentativeHost,
		ultrafilter.FilterExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(num)). " +
			"∀M:(num → set(num → real)). " +
			"∀d:(num → (num → real) → (num → real) → real). " +
			"∀o:(num → num → real). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"∀N:num. {i:num | N ≤ i} ∈ U",
			"∀i:num. cat_space(M(i), d(i)) ∧ o(i) ∈ M(i) ∧ &0 < a(i)",
		},
		Conclusion: "∃X:set(num → real). " +
			"∃D:((num → real) → (num → real) → real). " +
			"∃r:((num → num → real) → num → real). " +
			"    pointed_limit(U, M, d, o, a, X, D, r) ∧ " +
			"    (∀f:(num → (num → real) → real). " +
			"        (∀b:real. ∃B:real. ∀i:num. ∀x:(num → real). " +
			"            x ∈ M(i) ∧ a(i) * d(i, x, o(i)) ≤ b ⇒ |f(i, x)| ≤ B) ∧ " +
			"        (∀b e:real. " +
			"            &0 < e ⇒ " +
			"            ∃t:real. " +
			"                &0 < t ∧ " +
			"                (∀i:num. ∀x y:(num → real). " +
			"                    x ∈ M(i) ∧ y ∈ M(i) ∧ a(i) * d(i, x, o(i)) ≤ b ∧ a(i) * d(i, x, y) < t ⇒ " +
			"                    |f(i, x) - f(i, y)| < e)) ⇒ " +
			"        ∃g:((num → real) → real). ∀x:(num → num → real). " +
			"            bounded_section(M, d, o, a, x) ⇒ " +
			"            ultra_limit(U, real_topology, λi:num. f(i, x(i)), g(r(x))))",
	},
		"P03 · §16 · Schanuel/CAT/Ultralimit. Keep sections at uniformly bounded "+
			"rescaled distance from the basepoint. Use P20 for zero-distance classes "+
			"and pass distances and data to representatives. For a free ultrafilter on "+
			"the naturals, diagonalize along decreasing good sets to prove completeness."),
})}

var FlatTangent = flatTangentThm{family.Add(registry.ProofEntry{
	Name: "FlatTangent",
	Key:  "prop_fda84b1f56b33b73",
	Reading: "In the tangent limit at a vertex the two rays satisfy the cosine law with the limiting " +
		"angle. The resulting flat triangles are isometric to their Euclidean comparison triangles.",
	Deps: []registry.EntryLike{
		PointedUltralimit,
		cat_comparison.FirstVariation,
		representative_host.RepresentativeHost,
	},
	Build: family.Card(Statement{
		Binders: "∀M:set(A). ∀d:(A → A → real). ∀u v:(real → A). ∀c:real.",
		Hypotheses: []string{
			"cat_space(M, d)",
			"cat_ray(M, d, u)",
			"cat_ray(M, d, v)",
			"u(&0) = v(&0)",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃r:real. " +
				"        &0 < r ∧ " +
				"        r ≤ &1 ∧ " +
				"        (∀s t:real. " +
				"            &0 < s ∧ s ≤ r ∧ &0 < t ∧ t ≤ r ⇒ " +
				"            |(s ^ 2 + t ^ 2 - d(u(s), v(t)) ^ 2) / (&2 * s * t) - c| < e)",
		},
		Conclusion: "(∀s t:real. " +
			"    &0 ≤ s ∧ &0 ≤ t ⇒ " +
			"    real_limit_within(λh:real. (d(u(h * s), v(h * t)) / h) ^ 2, " +
			"        &0, " +
			"        {h:real | &0 < h}, " +
			"        s ^ 2 + t ^ 2 - &2 * c * s * t)) ∧ " +
			"((∀s t:real. " +
			"        &0 ≤ s ∧ s ≤ &1 ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"        d(u(s), v(t)) ^ 2 = s ^ 2 + t ^ 2 - &2 * c * s * t) ⇒ " +
			"    ∃F:(real → real → A). " +
			"        (∀s:real. &0 ≤ s ∧ s ≤ &1 ⇒ F(s, &0) = u(s) ∧ F(&0, s) = v(s)) ∧ " +
			"        (∀s t a b:real. " +
			"            &0 ≤ s ∧ &0 ≤ t ∧ s + t ≤ &1 ∧ &0 ≤ a ∧ &0 ≤ b ∧ a + b ≤ &1 ⇒ " +
			"            F(s, t) ∈ M ∧ " +
			"            d(F(s, t), F(a, b)) ^ 2 = (s - a) ^ 2 + (t - b) ^ 2 + &2 * c * (s - a) * (t - b)))",
	},
		"P07 · Lemma 16.4 · Schanuel/CAT/LimitGeometry. Prove the CAT(0) flat triangle lemma "+
			"and apply equality at each pair of fixed radii. Treat angles zero and π as segments."),
})}
