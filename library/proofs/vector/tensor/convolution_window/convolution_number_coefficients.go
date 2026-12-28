package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// NumberCoefficients — on a truncated context whose labels are
// determined by their zeroth entry, the coefficient of the truncated term
// at admissible site labels is the coefficient of the original body at the
// number labels of the zeroth entries: the grouped coefficient is the body's
// at the labels unpacked leg by leg, and each unpacked label is the number
// label of its zeroth entry.
var NumberCoefficients = numberCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "NumberCoefficients",
	Key:  "prop_262ef358a1b0f4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀C:cone_context(rational_function(complex)). " +
			"∀n:num. " +
			"∀e:(num → num). " +
			"∀y:((num → real) → num → num).",
		Hypotheses: []string{
			"∀i:num. ∀w:(num → num). " +
				"    w ∈ cone_truncate(K, n, C).body(e).labels(i) ⇒ " +
				"    w = COND(i < C.legs, number_label(w(0)), λj:num. 0)",
			"∀v:(num → real). y(v) ∈ cone_term(K, cone_truncate(K, n, C), e).labels(v)",
		},
		Conclusion: "cone_term(K, cone_truncate(K, n, C), e).coeff(y) = " +
			"C.body(e).coeff(λi:num. COND(i < C.legs, number_label(y(C.site(i), num_pair(i, 0))), λj:num. 0))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		C *Expr[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
		n *Expr[Nat],
		e *Arrow[Nat, Nat],
		y *Arrow2[Fun[Nat, Real], Nat, Nat],
		digits, admissible Fact,
	) {
		unpacked := a.Have(
			"Pull back the grouped labels to the legs",
			"(∀i:num. (λj:num. y(C.site(i), num_pair(i, j))) ∈ cone_truncate(K, n, C).body(e).labels(i)) ∧ "+
				"(cone_term(K, cone_truncate(K, n, C), e).coeff(y) = "+
				"    C.body(e).coeff(λi j:num. y(C.site(i), num_pair(i, j))))",
			By(At(GroupedCoefficients, K, C, n, e, y), admissible))
		components := a.Conjuncts(
			unpacked,
			"Each pulled back label is valid",
			"Read the ungrouped coefficient")
		normalized := a.Have(
			"The entire tuple is determined by its numerical entries",
			"(λi j:num. y(C.site(i), num_pair(i, j))) = "+
				"λi:num. COND(i < C.legs, number_label(y(C.site(i), num_pair(i, 0))), λj:num. 0)",
			Derive(func(a *Argument) {
				a.Do(Funext())
				a.Fix()
				a.Fix()
				leg := a.Have(
					"The numerical formula holds on this leg",
					"(λj:num. y(C.site(i₀), num_pair(i₀, j))) = "+
						"COND(i₀ < C.legs, number_label(y(C.site(i₀), num_pair(i₀, 0))), λj:num. 0)",
					By(
						At(digits, a.Term("i₀"), a.Term("λj:num. y(C.site(i₀), num_pair(i₀, j))")),
						At(components[0], a.Term("i₀"))))
				a.Do(By(leg))
			}))
		a.Do(By(components[1], normalized))
	}),
})}
