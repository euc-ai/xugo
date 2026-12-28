// factor.go — a restriction through truncations of a family of tensors lifts to tensors that carry
// the family as a factor.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionFactor — a restriction through truncations from U to V lifts to one from W to
// W', where W(e) is of the factor form over U(φ(e)) and W'(e) over V(φ(e)), along the same legs
// ρ(j), j < m, with the same factor G(e). At a target level n let r be the source level the given
// restriction takes, and truncate W at r + n. Its grouping at t is relabelled, site by site and the
// same for every e, to the product of U(φ(e)) truncated at r and grouped at v with the other factor:
// the other legs of W truncated at n, coefficient G(e), grouped at t
// (GroupFactorMergeRestriction); the given chain of maps carries U's grouping to V's for every e at
// once, so it carries the products too (simultaneous_restriction.SimultaneousRestrictionProductFactor), the other factor
// having common labels (GroupFactorOther); and the product with V's grouping is relabelled to W'
// truncated at n and grouped at t (GroupFactorRelabelRestriction). The three compose.
var TruncationRestrictionFactor = truncationRestrictionFactorThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionFactor",
	Key:  "prop_4823c0062623aff8",
	Reading: "The legs ρ(j) of W stand at the sites of the legs of U, the W(e) have " +
		"common labels, only the label of zero from the leg M on, and W'(e) carries the " +
		"labels of W(e) off the legs ρ(j); the factor takes its values in K. The lift " +
		"is on any finite set of sites holding S and the sites of W's legs below M.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(B). " +
			"∀E:set(D). " +
			"∀P:set(Z). " +
			"∀U V:(D → site_tensor(A, num)). " +
			"∀W W':(Z → site_tensor(A, num)). " +
			"∀v t:(num → B). " +
			"∀φ:(Z → D). " +
			"∀ρ:(num → num). " +
			"∀m M:num. " +
			"∀G:(Z → (num → num → num) → A).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"truncation_restriction(K, ν, S, E, V, v, U, v)",
			"∀e:Z. e ∈ P ⇒ φ(e) ∈ E",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W(e), U(φ(e)), ρ, m, G(e))",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W'(e), V(φ(e)), ρ, m, G(e))",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ W(d).labels = W(e).labels",
			"∀e:D. ∀y:(num → num → num). e ∈ E ⇒ U(e).coeff(y) ∈ K.carrier",
			"∀j:num. j < m ⇒ ρ(j) < M ∧ t(ρ(j)) = v(j)",
			"∀e:Z. ∀k:num. e ∈ P ∧ M ≤ k ⇒ W(e).labels(k) = {λk:num. 0}",
			"∀e:Z. ∀k:num. e ∈ P ∧ (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ W'(e).labels(k) = W(e).labels(k)",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ G(e, y) ∈ K.carrier",
			"finite(T)",
			"S ⊆ T",
			"∀k:num. k < M ⇒ t(k) ∈ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, P, W', t, W, t)",
		Abbrev: Abbrev{
			// V(φ(e)) truncated at n and grouped at v times the other factor at n.
			{Name: "targetProduct", Text: "λn:num. λe:Z. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), n, V(φ(e))), v), " +
				"        «groupedOther»(n, e))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S, T *Expr[Set[B]],
		E *Expr[Set[D]],
		P *Expr[Set[Z]],
		U, V *Arrow[D, SiteTensor[A, Nat]],
		W, Wʹ *Arrow[Z, SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		φ *Arrow[Z, D],
		ρ *Arrow[Nat, Nat],
		m, M *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		given, intoE, formsW, formsWʹ, sameLabelsW, coeffU, legsBelow, highW, otherLegs, coeffG, finiteT, sitesInT,
		placedInT Fact,
	) {
		levels := a.Unfolded(given, TruncationRestrictionDef)
		coeffAlong := a.Have(
			"the coefficients of the members U(φ(e)), e in P, lie in K",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ U(φ(e)).coeff(y) ∈ K.carrier",
			By(coeffU, intoE))
		legsInRange := a.Have(
			"the legs ρ(j) lie below M",
			"∀j:num. j < m ⇒ ρ(j) < M",
			By(legsBelow))
		a.Show(
			"for every target level n the source level r + n "+
				"serves, r the level the given restriction takes for n",
			Unfold(TruncationRestrictionDef),
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]()
				r, source := b.ObtainAs[Nat](
					"the given restriction takes a source level r for the target level n",
					"∃r:num. "+
						"    simultaneous_restriction(K, "+
						"        ν, "+
						"        S, "+
						"        E, "+
						"        λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, V(e)), v), "+
						"        λe:D. site_group(field_ring(K), site_truncate(field_ring(K), r, U(e)), v))",
					By(levels.At(n)))
				b.Take(b.TermAs[Nat]("r + n"))
				sourceOnT := b.Have(
					"at the members φ(e), U's grouping at the level r lies on S, so on T",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ P"},
						Conclusion: "site_tensor_on(field_ring(K), " +
							"    T, " +
							"    site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
					},
					By(
						source,
						simultaneous_restriction.SimultaneousRestrictionSourceOn,
						intoE,
						sitesInT,
						finiteT,
						site_tensor.OnMono))
				other := b.Conjuncts(
					GroupPremises(
						isField,
						sameLabelsW,
						legsInRange,
						highW,
						coeffG,
						finiteT,
						placedInT,
						At(GroupFactorOther, K, T, P, W, t, ρ, m, M, G, n)),
					"the other factor's groupings lie on T",
					"and carry the same labels")
				otherOn, otherFormat := other[0], other[1]

				// The middle: the given chain, read at the members φ(e), on T, times the other factor.
				reindexed := b.Have(
					"read at the members φ(e), e in P, the given chain carries U's grouping at r to V's at n",
					"simultaneous_restriction(K, "+
						"    ν, "+
						"    S, "+
						"    P, "+
						"    λe:Z. site_group(field_ring(K), site_truncate(field_ring(K), n, V(φ(e))), v), "+
						"    λe:Z. site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
					By(
						intoE,
						source,
						At(
							simultaneous_restriction.SimultaneousRestrictionReindex,
							K,
							ν,
							S,
							P,
							E,
							φ,
							b.TermAs[Fun[D, SiteTensor[A, B]]](
								"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, V(e)), v)"),
							b.TermAs[Fun[D, SiteTensor[A, B]]](
								"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), r, U(e)), v)"))))
				widened := b.Have(
					"and it does on the larger set of sites T",
					"simultaneous_restriction(K, "+
						"    ν, "+
						"    T, "+
						"    P, "+
						"    λe:Z. site_group(field_ring(K), site_truncate(field_ring(K), n, V(φ(e))), v), "+
						"    λe:Z. site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
					By(sitesInT, finiteT, reindexed, simultaneous_restriction.SimultaneousRestrictionSites))
				lifted := b.Have(
					"multiplied by the other factor, which has common labels on T, the members restrict on T",
					"simultaneous_restriction(K, ν, T, P, λe:Z. «targetProduct»(n, e), λe:Z. «sourceProduct»(r, n, e))",
					By(
						isField,
						widened,
						otherOn,
						otherFormat,
						simultaneous_restriction.SimultaneousRestrictionProductFactor))

				// The source side: W truncated at r + n and grouped at t, merged from the product at r.
				merged := b.Conjuncts(
					GroupPremises(
						isField,
						oneIntegral,
						formsW,
						sameLabelsW,
						coeffAlong,
						legsBelow,
						highW,
						coeffG,
						finiteT,
						placedInT,
						sourceOnT,
						At(GroupFactorMergeRestriction, K, ν, T, P, U, W, v, t, φ, ρ, m, M, G, r, n)),
					"relabelled by the merge, W truncated at r + n and grouped at t restricts to the product at r",
					"the products at r have common labels")
				sourceRelabel, sourceProductFormat := merged[0], merged[1]

				// The target side: W' truncated at n and grouped at t, split into the product at n.
				targetProducts := b.Have(
					"V's products lie on T with common labels, as the restriction from the source products shows",
					"(∀e:Z. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «targetProduct»(n, e))) ∧ "+
						"(∀d e:Z. d ∈ P ∧ e ∈ P ⇒ «targetProduct»(n, d).labels = «targetProduct»(n, e).labels)",
					By(
						isField,
						lifted,
						sourceProductFormat,
						At(
							simultaneous_restriction.SimultaneousRestrictionTargetFormat,
							K,
							ν,
							T,
							P,
							b.Term("λe:Z. «targetProduct»(n, e)"),
							b.Term("λe:Z. «sourceProduct»(r, n, e)"))))
				products := b.Conjuncts(
					targetProducts,
					"V's products lie on T",
					"V's products have common labels")
				productsOn, productsFormat := products[0], products[1]
				targetRelabel := b.Have(
					"relabelled by the split, V's product at n restricts to W' truncated at n and grouped at t",
					"simultaneous_restriction(K, ν, T, P, λe:Z. «targetGroup»(n, e), λe:Z. «targetProduct»(n, e))",
					By(
						isField,
						oneIntegral,
						formsWʹ,
						legsBelow,
						highW,
						otherLegs,
						finiteT,
						placedInT,
						productsOn,
						productsFormat,
						At(
							GroupFactorRelabelRestriction,
							K,
							ν,
							T,
							P,
							W,
							Wʹ,
							b.TermAs[Fun[Z, SiteTensor[A, Nat]]]("λe:Z. V(φ(e))"),
							v,
							t,
							ρ,
							m,
							M,
							G,
							n)))
				toSource := b.Have(
					"so W' truncated at n restricts from the product at r",
					"simultaneous_restriction(K, ν, T, P, λe:Z. «targetGroup»(n, e), λe:Z. «sourceProduct»(r, n, e))",
					By(
						targetRelabel,
						lifted,
						At(
							simultaneous_restriction.SimultaneousRestrictionCompose,
							K,
							ν,
							T,
							P,
							b.Term("λe:Z. «targetGroup»(n, e)"),
							b.Term("λe:Z. «targetProduct»(n, e)"),
							b.Term("λe:Z. «sourceProduct»(r, n, e)"))))
				b.Show(
					"and from W truncated at r + n, through the product at r",
					By(
						toSource,
						sourceRelabel,
						At(
							simultaneous_restriction.SimultaneousRestrictionCompose,
							K,
							ν,
							T,
							P,
							b.Term("λe:Z. «targetGroup»(n, e)"),
							b.Term("λe:Z. «sourceProduct»(r, n, e)"),
							b.Term("λe:Z. «sourceGroup»(r + n, e)"))))
			}))
	}),
})}
