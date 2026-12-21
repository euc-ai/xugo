package plane_norm

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed plane_norm.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names the terms its statements
// share:
//
//   - `«disk»` and `«circle»`: the closed unit disk and the unit circle
//     of the plane;
//   - `«continuousN»`, written over the statements' function of two real
//     variables N: N is continuous on the plane, (x, y) ↦ N(x, y);
//   - `«admissible»(a, b, c, d)`: the matrix (a b; c d) maps the unit disk into N's unit ball;
//   - `«maximal»(a, b, c, d)`: no admissible matrix has a determinant above a·d − b·c.
var family = registry.NewFamily("vector/plane_norm", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "disk", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 ≤ &1}"},
	{Name: "circle", Text: "{p:prod(real, real) | fst(p) ^ 2 + snd(p) ^ 2 = &1}"},
	{Name: "continuousN", Text: "continuous_map(product_topology(real_topology, real_topology), " +
		"    real_topology, " +
		"    λp:prod(real, real). N(fst(p), snd(p)))"},
	{Name: "admissible", Text: "λa b c d:real. ∀x y:real. " +
		"    x ^ 2 + y ^ 2 ≤ &1 ⇒ N(a * x + b * y, c * x + d * y) ≤ &1"},
	{Name: "maximal", Text: "λa b c d:real. ∀e f g h:real. " +
		"    «admissible»(e, f, g, h) ⇒ e * h - f * g ≤ a * d - b * c"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
