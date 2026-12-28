package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagonalMean — the diagonal weights of a block of tables are
// nonzero, and their mean logarithm is at least n ν(γ) times the column gain
// bound of CompositionMinGain: the weight of a table is γ to the sum of the
// gains of its n columns, its logarithm is that sum times ν(γ), and the
// bijection of the labels with the tables of row totals m carries the sum
// and the count of the terms to the tables, where CompositionMinGain bounds
// the mean gain of a column.
var DiagonalMean = diagonalMeanThm{family.Add(registry.ProofEntry{
	Name: "DiagonalMean",
	Key:  "prop_e1fd74e3efc9f3f2",
	Reading: "The labels a ∈ Q are indexed by ψ as the tables of n columns whose row i has the " +
		"total m(i); the gain of a column is the smaller of its two block sums less B, in natural " +
		"numbers. integral_valued(K, ν, γ) makes every power of γ a nonzero element of nonnegative " +
		"log-absolute value, so the mean is well defined and the bound is read at ν(γ) ≥ 0.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀γ:A. " +
			"∀n k M B:num. " +
			"∀m:(num → num). " +
			"∀Q:set(D). " +
			"∀ψ:(D → num → num → num).",
		Hypotheses: []string{
			"integral_valued(K, ν, γ)",
			"0 < n",
			"0 < k",
			"∀i:num. i < 2 * k ⇒ M ≤ m(i)",
			"finite(Q)",
			"injective_on(Q, ψ)",
			"image(ψ, Q) = «tables»",
		},
		Conclusion: "(∀a:D. a ∈ Q ⇒ «weight»(a) ∈ K.carrier ∧ «weight»(a) ≠ K.zero) ∧ " +
			"&n * ν(γ) * (&M * (&k * (&1 - &binomial(2 * k, k) / &4 ^ k)) / (&n + &k) - &k - &B) ≤ " +
			"(Σ_{a∈Q} ν(«weight»(a))) / &card(Q)",
		Abbrev: Abbrev{
			{Name: "pow", Text: "λp:num. monoid_pow(K.mul, K.one, γ, p)"},
			{Name: "weight", Text: "λa:D. «pow»(Σ_{c<n} conv_gain(k, B, λi:num. ψ(a, i, c)))"},
			{Name: "tables", Text: "indexed_functions({r:num | r < 2 * k}, " +
				"    λi:num. λc:num. 0, " +
				"    λi:num. weak_compositions(n, m(i)))"},
			{Name: "score", Text: "λw:(num → num → num). " +
				"    Σ_{c<n} &(nat_min(Σ_{i<k} w(i, c), Σ_{i<k} w(k + i, c)) - B)"},
		},
	},
		func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			γ *Expr[A],
			integral Fact,
			n, k, M, B *Expr[Nat],
			columns, width Fact,
			m *Arrow[Nat, Nat],
			totals Fact,
			Q *Expr[Set[D]],
			finite Fact,
			ψ *Expr[Fun3[D, Nat, Nat, Nat]],
			injective, onto Fact,
		) {
			scale := arg.Conjuncts(
				arg.Unfolded(integral, IntegralValuedDef),
				"ν is an ultrametric log-absolute value on K",
				"γ lies in the field",
				"γ is nonzero",
				"γ has nonnegative log-absolute value")
			valuation, nonzero, nonnegative := scale[0], scale[2], scale[3]
			γm := arg.MemberOf[on.Any](γ, scale[1])
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			multiplicative := comm_ring.MulMonoidOn.Read(field.RingOn.Read(isField))
			powers := comm_monoid.PowIn.Read(multiplicative)
			units := arg.Have(
				"Every power of γ is nonzero in the field",
				"∀p:num. «pow»(p) ∈ K.carrier ∧ «pow»(p) ≠ K.zero",
				arg.ForEach(func(p *Expr[Nat]) Action {
					return By(γm, nonzero, powers.At(γm, p), field.PowEqZeroOn.Read(isField).At(γm, p))
				}))
			logPower := arg.Have(
				"The logarithm counts the factors of γ",
				"∀p:num. ν(«pow»(p)) = &p * ν(γ)",
				Derive(func(b *Argument) {
					p := b.FixAs[Nat]("p")
					b.Induct(p)
					b.Base(
						"The empty product has logarithm zero",
						ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation), comm_monoid.MonoidPowDef))
					b.Step(
						"Multiplication by γ adds its logarithm",
						func(c *Argument, ih Fact) {
							c.Show(
								"Apply the product law to the two nonzero factors",
								ByArith(
									ih,
									γm,
									nonzero,
									units.At(p),
									comm_monoid.MonoidPowDef,
									ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(γm, powers.At(γm, p))))
						})
				}))
			logWeight := arg.Have(
				"The logarithm of a weight is the sum of the column gains scaled by ν(γ)",
				"(λa:D. ν(«weight»(a))) = λa:D. («score» ∘ ψ)(a) * ν(γ)",
				Funext(),
				Simp(Fwd(logPower), Fwd(functions.ComposeApply), Fwd(ConvGainDef)),
				Derive(func(b *Argument) {
					b.FixAs[D]("a")
					gain := b.BigOpAs[Nat, Nat](
						"Σ_{c<n} (nat_min(Σ_{i<k} ψ(a, i, c), Σ_{i<k} ψ(a, k + i, c)) - B)")
					b.Show(
						"Embed the finite sum of gains in the reals",
						By(num_segment.FiniteBelowStrict.At(n), real_sum.RealOfNatSum.At(gain.Range(), gain.Summand())))
				}))
			score := arg.TermAs[Fun[Op[Nat], Real]]("«score»")
			sum := arg.Have(
				"Sum over tables using their unique labels and extract the common logarithm",
				"(Σ_{a∈Q} ν(«weight»(a))) = (Σ_{w∈«tables»} «score»(w)) * ν(γ)",
				By(
					logWeight,
					onto,
					injective,
					real_sum.Image.At(Q, ψ, score),
					real_sum.ScalarRight.At(ν.Apply(γ), arg.TermAs[Fun[D, Real]]("«score» ∘ ψ"), Q)))
			count := arg.Have(
				"The same bijection preserves the denominator",
				"card(«tables») = card(Q)",
				By(finite, onto, injective, cardinality.CardImageInj.At(ψ, Q)))
			rescale := arg.Have(
				"Pass from the mean per column to the mean logarithm per table",
				"∀x y:real. &n * ν(γ) * (x / (&n * y)) = x * ν(γ) / y",
				Derive(func(b *Argument) {
					b.FixAs[Real]("x")
					y := b.FixAs[Real]("y")
					b.Show(
						"Factor the reciprocal and cancel the positive column count",
						Simp(Fwd(real_field.RealDivDef)),
						ByArith(columns, field.InvMul.Read(real_field.Field).At(b.TermAs[Real]("&n"), y)))
				}))
			arg.Show(
				"Each diagonal entry is nonzero and the gain estimate bounds the mean",
				SplitConj(
					Case(
						"Each weight is a power of γ",
						By(units)),
					Case(
						"Scale the column estimate by the nonnegative factor n ν(γ)",
						ByArith(
							columns,
							width,
							totals,
							nonnegative,
							count,
							sum,
							rescale.At(arg.TermAs[Real]("Σ_{w∈«tables»} «score»(w)"), arg.TermAs[Real]("&card(Q)")),
							weak_compositions.CompositionMinGain.At(n, k, M, B, m)))))
		}),
})}
