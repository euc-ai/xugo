package wire_geometry

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/plane_norm"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed wire_geometry.cnf.pb
var familyCNF []byte

// family is the family handle. It reads the plane-norm chapter's table
// (plane_norm.ChapterAbbrev), whose «admissible», «maximal» and
// «continuousN» the wire norms spell. Its own table names the term its
// statements share:
//
//   - `«sector»(W, D)`: D is an admissible sector of W — its tables on the
//     open quadrant belong to W, and on the closed quadrant it is nonnegative,
//     symmetric, subadditive, scales along rays and contracts under dilations.
var family = registry.NewFamily("vector/wire_geometry", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(plane_norm.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "sector", Text: "λW:(num → (num → num → real) → bool). " +
		"λD:(real → real → real → real → real). " +
		"    (∀n:num. ∀p q:(num → real). " +
		"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ " +
		"        W(n, λi:num. λj:num. D(p(i), q(i), p(j), q(j)))) ∧ " +
		"    (∀a b c e:real. " +
		"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ " +
		"        &0 ≤ D(a, b, c, e) ∧ D(a, b, c, e) = D(c, e, a, b)) ∧ " +
		"    (∀a b c e p q:real. " +
		"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ " +
		"        D(a, b, p, q) ≤ D(a, b, c, e) + D(c, e, p, q)) ∧ " +
		"    (∀a b c e t:real. " +
		"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
		"        D(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * D(a, b, c, e)) ∧ " +
		"    (∀a b c e p q t:real. " +
		"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
		"        D((&1 - t) * p + t * a, " +
		"            (&1 - t) * q + t * b, " +
		"            (&1 - t) * p + t * c, " +
		"            (&1 - t) * q + t * e) ≤ " +
		"        t * D(a, b, c, e))"},
})
