// minors.go — 2 × 2 minors over a field: of two singular 2 × 2 matrices
// with a singular sum, the minor of their first rows is nonzero once the
// minor of the first row of one against the second row of the other is.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// SingularSumRowMinor — of two singular 2 × 2 matrices M = (a b; c d) and N = (e f; g h) whose sum is
// singular, the first row of M is independent of the first row of N as soon as it is independent of the
// second row of N: the mixed terms of det(M + N) give ah − bg = cf − de, and the three-term Plücker
// relation then makes (af − be)(ch − dg) the square of ah − bg.
var SingularSumRowMinor = singularSumRowMinorThm{family.Add(registry.ProofEntry{
	Name: "SingularSumRowMinor",
	Key:  "prop_c00da672e41bda79",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀a b c d e f g h:A.",
		Hypotheses: []string{
			"a ∈ F.carrier",
			"b ∈ F.carrier",
			"c ∈ F.carrier",
			"d ∈ F.carrier",
			"e ∈ F.carrier",
			"f ∈ F.carrier",
			"g ∈ F.carrier",
			"h ∈ F.carrier",
			"a * d - b * c = F.zero",
			"e * h - f * g = F.zero",
			"(a + e) * (d + h) - (b + f) * (c + g) = F.zero",
			"a * h - b * g ≠ F.zero",
		},
		Conclusion: "a * f - b * e ≠ F.zero",
	}, func(
		arg *Argument,
		F FieldFact[on.F],
		a, b, c, d, e, f, g, h *Member[A, on.F],
		singularM, singularN, singularSum, independent Fact,
	) {
		ring := RingOn.Read(F)
		mixedTerms := arg.Have(
			"det M and det N vanish, so the mixed terms of det(M + N) cancel",
			"a * h - b * g = c * f - d * e",
			ByArith(F, a, b, c, d, e, f, g, h, singularM, singularN, singularSum))
		plucker := arg.Have(
			"by the Plücker relation (af − be)(ch − dg) = det M · det N + (ah − bg)(cf − de), a square",
			"(a * f - b * e) * (c * h - d * g) = (a * h - b * g) * (a * h - b * g)",
			ByArith(
				F,
				a,
				b,
				c,
				d,
				e,
				f,
				g,
				h,
				Scaled(arg.TermAs[A]("e * h - f * g"), singularM),
				Scaled(arg.TermAs[A]("a * h - b * g"), mixedTerms)))
		minor := func(x, y, z, w *Member[A, on.F]) *Member[A, on.F] {
			return comm_ring.SubIn.Read(ring).At(
				comm_ring.MulIn.Read(ring).At(x, y), comm_ring.MulIn.Read(ring).At(z, w))
		}
		firstRows, otherRows, crossRows := minor(a, f, b, e), minor(c, h, d, g), minor(a, h, b, g)
		arg.Show(
			"were af − be zero, the square of the nonzero ah − bg would vanish",
			By(
				plucker,
				independent,
				MulEqZeroOn.Read(F).At(firstRows, otherRows),
				MulEqZeroOn.Read(F).At(crossRows, crossRows)))
	}),
})}
