package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// VectorTapCostLower reads a deficit estimate for one encoded vector as
// a cost lower bound in units of the coefficient alphabet.
var VectorTapCostLower = vectorTapCostLowerThm{family.Add(registry.ProofEntry{
	Name: "VectorTapCostLower",
	Key:  "prop_902fab1a5171802d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:field_ops(num). " +
			"∀m:num. " +
			"∀ψ:(num → num → num). " +
			"∀h d:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"finite(F.carrier)",
			"F.carrier ≠ ∅",
			"abelian_group_on(X)",
			"∀a:num. " +
				"    a ∈ X.carrier ⇒ (∀i:num. i < m ⇒ ψ(a, i) ∈ F.carrier) ∧ (∀i:num. m ≤ i ⇒ ψ(a, i) = F.zero)",
			"∀v:(num → num). " +
				"    (∀i:num. i < m ⇒ v(i) ∈ F.carrier) ∧ (∀i:num. m ≤ i ⇒ v(i) = F.zero) ⇒ " +
				"    ∃a:num. a ∈ X.carrier ∧ ψ(a) = v",
			"∀a c:num. a ∈ X.carrier ∧ c ∈ X.carrier ∧ ψ(a) = ψ(c) ⇒ a = c",
			"ultra_below(U, «deficit», λi:D. d)",
		},
		Conclusion: "ultra_below(U, λi:D. «capacity» - d, «cost»)",
		Abbrev: Abbrev{
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), X, I, depth_site(h))"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «taps», 1)"},
			{Name: "deficit", Text: "term_list_deficit(U, K, ν, p, C, Z, S, l, t, «taps», λj:num. &0, 1)"},
			{Name: "capacity", Text: "h * sector_width(I, {depth_site(&1)}) * &m * log(&card(F.carrier))"},
		}},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			t *Arrow[Nat, term_circuit.GateTerm[D]],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			F *Expr[FieldOps[Nat]],
			m *Expr[Nat],
			ψ *Arrow2[Nat, Nat, Nat],
			h, d *Expr[Real],
			system, sector, finiteField, nonempty, abelian, padded, onto, unique, bound Fact,
		) {
			size := arg.Have(
				"The vector group has one independent choice of a letter per coordinate",
				"finite(X.carrier) ∧ card(X.carrier) = card(F.carrier) ^ m",
				By(finiteField, padded, onto, unique, finite_field.CodedGroupSize.At(F, m, X, ψ)))
			positive := arg.Have(
				"A finite nonempty alphabet has positive size",
				"0 < card(F.carrier)",
				ByArith(finiteField, nonempty, cardinality.CardEqZero.At(arg.TermAs[Set[Nat]]("F.carrier"))))
			length := arg.Have(
				"Taking logs makes the dimension a multiplier",
				"log(&card(X.carrier)) = &m * log(&card(F.carrier))",
				ByArith(
					size,
					positive,
					real_pow.OfNumPow.At(arg.TermAs[Nat]("card(F.carrier)"), m),
					real_exp_log.LogPow.At(arg.TermAs[Real]("&card(F.carrier)"), m)))
			price := arg.Have(
				"Subtract the allowed deficit from the capacity of the root tap",
				"ultra_below(U, "+
					"    λi:D. &1 * ((h - &0) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))) - d, "+
					"    «cost»)",
				By(
					system,
					abelian,
					size,
					sector,
					bound,
					term_circuit.TermTapDeficitLower.At(
						U,
						K,
						ν,
						p,
						C,
						Z,
						S,
						l,
						t,
						X,
						I,
						arg.TermAs[Real]("&0"),
						h,
						arg.TermAs[Nat]("1"),
						arg.TermAs[Fun[D, Real]]("λi:D. d"))))
			capacity := arg.Have(
				"Express this capacity in units of the coefficient alphabet",
				"&1 * ((h - &0) * sector_width(I, {depth_site(&1)}) * log(&card(X.carrier))) = «capacity»",
				ByArith(length))
			arg.Show(
				"Use the vector capacity in the lower bound",
				By(price, capacity))
		}),
})}
