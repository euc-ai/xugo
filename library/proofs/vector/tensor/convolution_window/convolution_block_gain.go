package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// blockScalar is the Go spelling of the type rational_function(complex), the
// scalars of a window system: the carrier of the field of rational functions
// over the complex numbers.
type blockScalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]

// BlockGain — a source Y that restricts to the diagonal scaling
// of a block T at the sites J is priced at least the sum over J of the gain
// of the site less its span cost above the price of T: the table bijection
// of each site makes its diagonal weights nonzero with a mean logarithm
// bounded below by DiagonalMean, the determinant bound of
// window_penalty charges the scaled block that mean less the cost of
// spanning the matrix units, and the restriction prices the scaled block
// below the source.
var BlockGain = blockGainThm{family.Add(registry.ProofEntry{
	Name: "BlockGain",
	Key:  "prop_5fad1888d2c83888",
	Reading: "The field is the rational functions in d variables over the number field E, with " +
		"the Gauss valuation and the Gauss extension of the price functional p at the weights w. " +
		"At each active site s the labels Q(s) are indexed by φ(s) as the tables of n columns with " +
		"row totals m(s), every total at least M(s); the diagonal weight of a label is γ(s) to the " +
		"sum of the gains of its columns, and «scaled» acts by these weights on the diagonal of T.",
	Build: family.Theorem(Statement{
		Binders: "∀H p:(site_tensor(complex, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀d:num. " +
			"∀w:(num → real). " +
			"∀S J:set(num → real). " +
			"∀Q:((num → real) → set(num → num)). " +
			"∀T:site_tensor(rational_function(complex), num → real). " +
			"∀W:set((num → real) → (num → num) → (num → num) → rational_function(complex)). " +
			"∀e:((num → real) → real). " +
			"∀Y:site_tensor(rational_function(complex), num → real). " +
			"∀n k B:num. " +
			"∀m:((num → real) → num → num). " +
			"∀M:((num → real) → num). " +
			"∀φ:((num → real) → (num → num) → num → num → num). " +
			"∀γ:((num → real) → rational_function(complex)).",
		Hypotheses: []string{
			"adelic_comparison(H)",
			"price_system_functional(H, p)",
			"nf_host(E)",
			"S ⊆ vec_plane",
			"S ≠ ∅",
			"site_tensor_on(«R», S, T)",
			"site_nonzero(«R», T)",
			"J ⊆ S",
			"∀s:(num → real). s ∈ J ⇒ Q(s) ⊆ T.labels(s)",
			"∀y:((num → real) → num → num). ∀s:(num → real). " +
				"    T.coeff(y) ≠ multivariate_rational_field(E, d).zero ∧ s ∈ J ⇒ y(s) ∈ Q(s)",
			"∀U:((num → real) → (num → num) → (num → num) → rational_function(complex)). " +
				"    U ∈ W ⇒ " +
				"    (∀s:(num → real). " +
				"        s ∈ J ⇒ valued_isometry(multivariate_rational_field(E, d), «ν», Q(s), U(s))) ∧ " +
				"    site_compensated(multivariate_rational_field(E, d), " +
				"        «ν», " +
				"        S ∖ J, " +
				"        site_act(«R», J, Q, U, T), " +
				"        T) ∧ " +
				"    site_compensated(multivariate_rational_field(E, d), «ν», S ∖ J, T, site_act(«R», J, Q, U, T))",
			"∀s:(num → real). " +
				"    s ∈ J ⇒ " +
				"    matrix_unit_span(multivariate_rational_field(E, d), «ν», Q(s), {U(s) | U | U ∈ W}, e(s))",
			"finite(J)",
			"0 < n",
			"0 < k",
			"tensor_functional(multivariate_rational_field(E, d), «ν», «P»)",
			"∀s:(num → real). " +
				"    s ∈ J ⇒ " +
				"    integral_valued(multivariate_rational_field(E, d), «ν», γ(s)) ∧ " +
				"    (∀i:num. i < 2 * k ⇒ M(s) ≤ m(s, i)) ∧ " +
				"    finite(Q(s)) ∧ " +
				"    injective_on(Q(s), φ(s)) ∧ " +
				"    image(φ(s), Q(s)) = " +
				"    indexed_functions({r:num | r < 2 * k}, " +
				"        λi:num. λc:num. 0, " +
				"        λi:num. weak_compositions(n, m(s, i)))",
			"site_nonzero(«R», «scaled»)",
			"simultaneous_restriction(multivariate_rational_field(E, d), " +
				"    «ν», " +
				"    S, " +
				"    {0}, " +
				"    λi:num. «scaled», " +
				"    λi:num. Y)",
		},
		Conclusion: "Σ_{s∈J} («gain»(s) - e(s)) ≤ «P»(Y) - «P»(T)",
		Abbrev: Abbrev{
			{Name: "R", Text: "field_ring(multivariate_rational_field(E, d))"},
			{Name: "ν", Text: "gauss_valuation(E, d, p, w)"},
			{Name: "P", Text: "gauss_extension(E, d, p, w)"},
			{Name: "c", Text: "λs:(num → real). λa:(num → num). " +
				"    monoid_pow(multivariate_rational_field(E, d).mul, " +
				"        multivariate_rational_field(E, d).one, " +
				"        γ(s), " +
				"        Σ_{r<n} conv_gain(k, B, λi:num. φ(s, a, i, r)))"},
			{Name: "scaled", Text: "site_act(«R», " +
				"    J, " +
				"    Q, " +
				"    λs:(num → real). λa b:(num → num). " +
				"        COND(a = b, «c»(s, a), multivariate_rational_field(E, d).zero), " +
				"    T)"},
			{Name: "gain", Text: "λs:(num → real). " +
				"    &n * «ν»(γ(s)) * (&M(s) * (&k * (&1 - &binomial(2 * k, k) / &4 ^ k)) / (&n + &k) - &k - &B)"},
			{Name: "mean", Text: "λs:(num → real). (Σ_{a∈Q(s)} «ν»(«c»(s, a))) / &card(Q(s))"},
		},
	}, func(
		a *Argument,
		H, p *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		E *Expr[FieldOps[Complex]],
		d *Expr[Nat],
		w *Arrow[Nat, Real],
		S, J *Expr[Set[Fun[Nat, Real]]],
		Q *Arrow[Fun[Nat, Real], Set[Fun[Nat, Nat]]],
		T *Expr[SiteTensor[blockScalar, Fun[Nat, Real]]],
		W *Expr[Set[Fun3[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat], blockScalar]]],
		e *Arrow[Fun[Nat, Real], Real],
		Y *Expr[SiteTensor[blockScalar, Fun[Nat, Real]]],
		n, k, B *Expr[Nat],
		m *Arrow[Fun[Nat, Real], Fun[Nat, Nat]],
		M *Arrow[Fun[Nat, Real], Nat],
		φ *Arrow[Fun[Nat, Real], Fun3[Fun[Nat, Nat], Nat, Nat, Nat]],
		γ *Arrow[Fun[Nat, Real], blockScalar],
		adelic, prices, host, plane, nonempty Fact,
		blockOn, blockNonzero, active, labels, support Fact,
		compensated, span, finite, columns, width, functional, tables Fact,
		scaledNonzero, restriction Fact,
	) {
		K := a.TermAs[FieldOps[blockScalar]]("multivariate_rational_field(E, d)")
		ν := a.TermAs[Fun[blockScalar, Real]]("«ν»")
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		diagonal := a.Have(
			"The table labelling at each active site gives nonzero "+
				"weights and a lower bound for their mean logarithm",
			Statement{
				Binders:    "∀s:(num → real).",
				Hypotheses: []string{"s ∈ J"},
				Conclusion: "(∀a:(num → num). " +
					"    a ∈ Q(s) ⇒ " +
					"    «c»(s, a) ∈ multivariate_rational_field(E, d).carrier ∧ " +
					"    «c»(s, a) ≠ multivariate_rational_field(E, d).zero) ∧ " +
					"«gain»(s) ≤ «mean»(s)",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				inJ := b.Assume()
				b.Show(
					"Use the common lower bound on the row totals at this site",
					By(
						inJ,
						tables.At(s),
						columns,
						width,
						DiagonalMean.At(
							K, ν,
							γ.Apply(s), n, k, M.Apply(s), B, m.Apply(s), Q.Apply(s), φ.Apply(s))))
			}))
		net := a.Have(
			"Deduct the same span cost from both sides at each site",
			"∀s:(num → real). s ∈ J ⇒ «gain»(s) - e(s) ≤ «mean»(s) - e(s)",
			Derive(func(b *Argument) {
				s := b.FixAs[Fun[Nat, Real]]("s")
				inJ := b.Assume()
				b.Show(
					"Subtract the cost from the mean logarithm bound",
					ByArith(inJ, diagonal.At(s)))
			}))
		total := a.Have(
			"Sum the net gains over the active sites",
			"Σ_{s∈J} («gain»(s) - e(s)) ≤ Σ_{s∈J} («mean»(s) - e(s))",
			By(finite, net, real_sum.Monotone))
		determinant := a.Have(
			"Diagonal scaling raises the price by at least the sum of the mean logarithms less the span costs",
			"Σ_{s∈J} («mean»(s) - e(s)) ≤ «P»(«scaled») - «P»(T)",
			Derive(func(b *Argument) {
				units := b.Have(
					"Every label in the supported alphabet has a nonzero diagonal entry",
					Statement{
						Binders:    "∀s:(num → real). ∀a:(num → num).",
						Hypotheses: []string{"s ∈ J", "a ∈ Q(s)"},
						Conclusion: "«c»(s, a) ∈ multivariate_rational_field(E, d).carrier ∧ " +
							"«c»(s, a) ≠ multivariate_rational_field(E, d).zero",
					},
					By(diagonal))
				c := b.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], blockScalar]]("«c»")
				b.Show(
					"Use the compensated family that spans the matrix units on the support of the block",
					By(
						prices,
						host,
						plane,
						nonempty,
						blockOn,
						blockNonzero,
						active,
						labels,
						support,
						compensated,
						span,
						units,
						window_penalty.SiteDeterminantBound.Read(adelic).At(p, E, d, w, S, J, Q, T, W, e, c)))
			}))
		scaled := a.TermAs[SiteTensor[blockScalar, Fun[Nat, Real]]]("«scaled»")
		overField := a.Have(
			"Forget the valuation bound on the maps restricting the source to the scaled block",
			"site_restriction(«R», S, «scaled», Y)",
			By(restriction, simultaneous_restriction.SimultaneousRestrictionOverField))
		sourceOn := a.Have(
			"The single-index restriction starts from a tensor on S",
			"site_tensor_on(«R», S, Y)",
			By(restriction, simultaneous_restriction.SimultaneousRestrictionOneIndex.At(K, ν, S, scaled, Y)))
		ring := field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(valuation))
		scaledOn := a.Have(
			"The restriction is again a tensor on S",
			"site_tensor_on(«R», S, «scaled»)",
			By(overField, site_tensor.RestrictionOn.Read(ring)))
		sourceNonzero := a.Have(
			"The source has a nonzero restriction and hence is nonzero",
			"site_nonzero(«R», Y)",
			By(overField, scaledNonzero, site_tensor.RestrictionNonzero.Read(ring)))
		a.Show(
			"Restriction bounds the price of the scaled block by the price of the source",
			ByArith(
				total,
				determinant,
				plane,
				nonempty,
				scaledOn,
				scaledNonzero,
				sourceOn,
				sourceNonzero,
				restriction,
				tensor_functional.TensorFunctionalRestriction.Read(functional).At(S, scaled, Y)))
	}),
})}
