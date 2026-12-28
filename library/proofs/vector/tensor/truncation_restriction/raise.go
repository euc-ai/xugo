// raise.go — a restriction through truncations of two families over one index set gives one over
// any index set sent into it, the families read along the map, and reads its families on the index
// set only.
//
// The source of a restriction through truncations at every level, and the restriction kept when the
// source is truncated at a higher level.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionReindex — a restriction through truncations of X to Y over the index set F
// gives one over any index set E sent into F by f, the families read along f: for a target level n
// the restriction gives a source level m, and the truncations of X at n and of Y at m, read along f,
// restrict over E (simultaneous_restriction.SimultaneousRestrictionReindex).
var TruncationRestrictionReindex = truncationRestrictionReindexThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionReindex",
	Key:  "prop_878f11ee7f6f3709",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(C). " +
			"∀F:set(D). " +
			"∀f:(C → D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v w:(num → B).",
		Hypotheses: []string{
			"∀e:C. e ∈ E ⇒ f(e) ∈ F",
			"truncation_restriction(K, ν, S, F, X, v, Y, w)",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, λe:C. X(f(e)), v, λe:C. Y(f(e)), w)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[C]],
		F *Expr[Set[D]],
		f *Arrow[C, D],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		into, restricted Fact,
	) {
		levels := a.Unfolded(restricted, TruncationRestrictionDef)
		a.Do(Unfold(TruncationRestrictionDef))
		n := a.FixAs[Nat]("n")
		m, atN := a.UnpackAs[Nat](levels.At(n), "m")
		a.Take(m)
		a.Show(
			"read along f, the truncations of X at n and of Y at m restrict over E",
			By(
				into,
				atN,
				At(
					simultaneous_restriction.SimultaneousRestrictionReindex,
					K,
					ν,
					S,
					E,
					F,
					f,
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w)"))))
	}),
})}

// TruncationRestrictionOnIndexSet — a restriction through truncations reads its two families on the
// index set only: where X restricts from Y, any X₁ that agrees with X on E restricts from any Y₁
// that agrees with Y there. At each target level the source level stays, and on E the truncations
// of X₁ and Y₁ are those of X and Y (simultaneous_restriction.SimultaneousRestrictionOnIndexSet).
var TruncationRestrictionOnIndexSet = truncationRestrictionOnIndexSetThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionOnIndexSet",
	Key:  "prop_ba5c50c7c6fcefc",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y X₁ Y₁:(D → site_tensor(A, num)). " +
			"∀v w:(num → B).",
		Hypotheses: []string{
			"truncation_restriction(K, ν, S, E, X, v, Y, w)",
			"∀e:D. e ∈ E ⇒ X₁(e) = X(e) ∧ Y₁(e) = Y(e)",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X₁, v, Y₁, w)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y, X1, Y1 *Arrow[D, SiteTensor[A, Nat]],
		v, w *Arrow[Nat, B],
		restricted, agree Fact,
	) {
		levels := a.Unfolded(restricted, TruncationRestrictionDef)
		a.Do(Unfold(TruncationRestrictionDef))
		n := a.FixAs[Nat]("n")
		m, atN := a.UnpackAs[Nat](levels.At(n), "m")
		a.Take(m)
		a.Show(
			"on E the truncations of X₁ at n and of Y₁ at m are those of X and Y",
			By(
				agree,
				atN,
				simultaneous_restriction.SimultaneousRestrictionOnIndexSet.At(
					K,
					ν,
					S,
					E,
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X(e)), v)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y(e)), w)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), n, X₁(e)), v)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]](
						"λe:D. site_group(field_ring(K), site_truncate(field_ring(K), m, Y₁(e)), w)"))))
	}),
})}

// TruncationRestrictionSourceOn — where X restricts from Y through truncations, the two carry the
// same labels and the Y(e) have common labels and coefficients in K, every truncation of Y(e),
// grouped at its sites, is a tensor on S: X's truncation at the same level is the target of a
// simultaneous restriction, so it lies on S, and Y's has the same labels, coefficients of Y or zero,
// and zero off the choices of its labels.
var TruncationRestrictionSourceOn = truncationRestrictionSourceOnThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionSourceOn",
	Key:  "prop_ac16f3ea0d398ff9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v:(num → B). " +
			"∀k:num. " +
			"∀e:D.",
		Hypotheses: []string{
			"field_on(K)",
			"truncation_restriction(K, ν, S, E, X, v, Y, v)",
			"∀d:D. d ∈ E ⇒ X(d).labels = Y(d).labels",
			"∀c d:D. c ∈ E ∧ d ∈ E ⇒ Y(c).labels = Y(d).labels",
			"∀d:D. ∀y:(num → num → num). d ∈ E ⇒ Y(d).coeff(y) ∈ K.carrier",
			"e ∈ E",
		},
		Conclusion: "site_tensor_on(field_ring(K), S, «grouped»(k, Y(e)))",
		Abbrev: Abbrev{
			// A tensor truncated at a level and grouped at the sites v.
			{Name: "grouped", Text: "λk:num. λT:site_tensor(A, num). " +
				"    site_group(field_ring(K), site_truncate(field_ring(K), k, T), v)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v *Arrow[Nat, B],
		k *Expr[Nat],
		e *Expr[D],
		restricted, sameXY, formatY, coeffY, inE Fact,
	) {
		ringK := field.RingOn.Read(isField)
		high, toHigh := a.ObtainAs[Nat](
			"the restriction takes some source level for the target level k",
			"∃h:num. simultaneous_restriction(K, ν, S, E, λe:D. «grouped»(k, X(e)), λe:D. «grouped»(h, Y(e)))",
			By(restricted, TruncationRestrictionDef))
		sameLabels := a.Have(
			"truncated at a level and grouped, X(e) and Y(e) carry the same labels",
			"∀l:num. ∀e:D. e ∈ E ⇒ «grouped»(l, X(e)).labels = «grouped»(l, Y(e)).labels",
			By(sameXY, tensor_family.SiteTruncateLegLabels, index_placement.GroupSameLabels))
		formatHigh := a.Have(
			"and the Y(e) have common labels at every level",
			"∀l:num. ∀d e:D. d ∈ E ∧ e ∈ E ⇒ «grouped»(l, Y(d)).labels = «grouped»(l, Y(e)).labels",
			By(formatY, tensor_family.SiteTruncateLegLabels, index_placement.GroupSameLabels))
		highX := a.Have(
			"X truncated at k and grouped lies on S, the target of that restriction",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «grouped»(k, X(e)))",
			By(
				isField,
				toHigh,
				formatHigh.At(high),
				At(
					simultaneous_restriction.SimultaneousRestrictionTargetFormat,
					K,
					ν,
					S,
					E,
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. «grouped»(k, X(e))"),
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. «grouped»(h, Y(e))"))))
		coeffIn := a.Have(
			"Y truncated and grouped has its coefficients in K",
			"∀d:D. ∀z:(B → num → num). d ∈ E ⇒ «grouped»(k, Y(d)).coeff(z) ∈ K.carrier",
			Derive(func(b *Argument) {
				d := b.FixAs[D]("d")
				z := b.FixAs[Fun2[B, Nat, Nat]]("z")
				member := b.Assume()
				truncated := b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), k, Y(d))")
				b.Show(
					"a grouping of a truncation of Y(d)",
					By(
						At(Read(index_placement.GroupCoeffIn, ringK), truncated, v, z),
						At(Read(tensor_family.SiteTruncateCoeffIn, ringK), k, b.TermAs[SiteTensor[A, Nat]]("Y(d)")),
						coeffY.At(d),
						member))
			}))
		offChoices := a.Have(
			"and zero off the choices of its labels",
			Statement{
				Binders:    "∀d:D. ∀z:(B → num → num).",
				Hypotheses: []string{"∃b:B. z(b) ∉ «grouped»(k, Y(d)).labels(b)"},
				Conclusion: "«grouped»(k, Y(d)).coeff(z) = K.zero",
			},
			Simp(
				Fwd(index_placement.SiteGroupDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef)),
			BySets())
		labelsOn := a.Have(
			"a tensor with the labels of one on S, its coefficients "+
				"in K and zero off the choices of its labels, lies on S",
			Statement{
				Binders: "∀T U:site_tensor(A, B).",
				Hypotheses: []string{
					"site_tensor_on(field_ring(K), S, T)",
					"U.labels = T.labels",
					"∀z:(B → num → num). U.coeff(z) ∈ K.carrier",
					"∀z:(B → num → num). (∃b:B. z(b) ∉ U.labels(b)) ⇒ U.coeff(z) = K.zero",
				},
				Conclusion: "site_tensor_on(field_ring(K), S, U)",
			},
			Simp(Fwd(site_tensor.SiteTensorOnDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets())
		a.Show(
			"Y's truncation has the labels of X's, coefficients in K, and zero off its choices",
			By(
				highX.At(e),
				inE,
				sameLabels.At(k, e),
				coeffIn.At(e),
				offChoices.At(e),
				At(
					labelsOn,
					a.TermAs[SiteTensor[A, B]]("«grouped»(k, X(e))"),
					a.TermAs[SiteTensor[A, B]]("«grouped»(k, Y(e))"))))
	}),
})}

// TruncationRestrictionRaise — a chain that takes Y's truncation at r to X's at n also starts from
// Y's truncation at any higher level rʹ, when the Y(e) have common labels and their truncations at
// rʹ, grouped at their sites, are tensors on S: cutting such a tensor down to its truncation at r
// keeps the labels of the lower level and the coefficients there, an integral restriction, and the
// given chain follows.
var TruncationRestrictionRaise = truncationRestrictionRaiseThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionRaise",
	Key:  "prop_92b4ebd7c60c56f2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀v:(num → B). " +
			"∀n r rʹ:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «grouped»(rʹ, Y(e)))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels",
			"simultaneous_restriction(K, ν, S, E, λe:D. «grouped»(n, X(e)), λe:D. «grouped»(r, Y(e)))",
			"r ≤ rʹ",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. «grouped»(n, X(e)), " +
			"    λe:D. «grouped»(rʹ, Y(e)))",
		Abbrev: Abbrev{
			// A tensor truncated at a level and grouped at the sites v.
			{Name: "grouped", Text: "λk:num. λT:site_tensor(A, num). " +
				"    site_group(field_ring(K), site_truncate(field_ring(K), k, T), v)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		S *Expr[Set[B]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		v *Arrow[Nat, B],
		n, r, rʹ *Expr[Nat],
		highY, formatY, chain, raised Fact,
	) {
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		formatHigh := a.Have(
			"truncated at a level and grouped, the Y(e) have common labels",
			"∀k:num. ∀d e:D. d ∈ E ∧ e ∈ E ⇒ «grouped»(k, Y(d)).labels = «grouped»(k, Y(e)).labels",
			By(formatY, tensor_family.SiteTruncateLegLabels, index_placement.GroupSameLabels))
		lowY := a.Have(
			"Y truncated at r and grouped lies on S, the source of the given chain",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «grouped»(r, Y(e)))",
			By(chain, simultaneous_restriction.SimultaneousRestrictionSourceOn))
		cut := a.Have(
			"Y truncated at r and grouped is a cut of Y truncated at rʹ and grouped",
			"∀e:D. site_cut(«grouped»(r, Y(e)), «grouped»(rʹ, Y(e)))",
			Derive(func(b *Argument) {
				b.FixAs[D]("e")
				b.Show(
					"the truncation at r is a cut of the truncation at rʹ, and grouping keeps a cut",
					By(
						raised,
						tensor_family.SiteTruncateCut.At(ops, r, rʹ, b.TermAs[SiteTensor[A, Nat]]("Y(e)")),
						At(
							index_placement.GroupCut,
							ops,
							b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, Y(e))"),
							b.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), rʹ, Y(e))"),
							v)))
			}))
		projected := a.Have(
			"cutting Y down from the level rʹ to r is an integral restriction",
			"simultaneous_restriction(K, ν, S, E, λe:D. «grouped»(r, Y(e)), λe:D. «grouped»(rʹ, Y(e)))",
			By(
				isField,
				oneIntegral,
				lowY,
				highY,
				formatHigh,
				cut,
				simultaneous_restriction.SimultaneousRestrictionSublabelsFamily))
		a.Show(
			"the given chain follows the cut",
			By(chain, projected, simultaneous_restriction.SimultaneousRestrictionCompose))
	}),
})}
