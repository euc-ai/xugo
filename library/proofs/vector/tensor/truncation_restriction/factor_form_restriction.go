// factor_form_restriction.go — families of tensors of the factor form (site_factor_form), each W(e)
// reading a tensor U on its legs ρ(j), j < m, times a factor G(e) on the others: the other factor,
// W's other legs truncated with coefficient G, grouped at its sites; the form kept under truncation;
// and the two relabellings as simultaneous restrictions, from W's grouping to the product of the
// groupings of U and of the other factor, and from that product to the grouping.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupFactorOther — the other factor of a family W of the factor form, W(e)'s legs off the ρ(j)
// truncated at n with coefficient G(e), grouped at t: a family of tensors on T with common labels,
// where the W(e) have common labels, only the label `λk. 0` from the leg M on, and their legs below M
// sit at sites of the finite set T and G(e) takes its values in K. Its labels are finitely many on
// each leg and `λk. 0` from the leg M on, and its coefficients, G's or zero, lie in K
// (index_placement.GroupOnWords); the labels are read off W's.
var GroupFactorOther = groupFactorOtherThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorOther",
	Key:  "prop_4e3242c068207902",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀T:set(B). " +
			"∀P:set(Z). " +
			"∀W:(Z → site_tensor(A, num)). " +
			"∀t:(num → B). " +
			"∀ρ:(num → num). " +
			"∀m M:num. " +
			"∀G:(Z → (num → num → num) → A). " +
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ W(d).labels = W(e).labels",
			"∀j:num. j < m ⇒ ρ(j) < M",
			"∀e:Z. ∀k:num. e ∈ P ∧ M ≤ k ⇒ W(e).labels(k) = {λk:num. 0}",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ G(e, y) ∈ K.carrier",
			"finite(T)",
			"∀k:num. k < M ⇒ t(k) ∈ T",
		},
		Conclusion: "(∀e:Z. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «groupedOther»(n, e))) ∧ " +
			"(∀d e:Z. d ∈ P ∧ e ∈ P ⇒ «groupedOther»(n, d).labels = «groupedOther»(n, e).labels)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		T *Expr[Set[B]],
		P *Expr[Set[Z]],
		W *Arrow[Z, SiteTensor[A, Nat]],
		t *Arrow[Nat, B],
		ρ *Arrow[Nat, Nat],
		m, M *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		n *Expr[Nat],
		sameLabelsW, legsBelow, highW, coeffG, finiteT, placedInT Fact,
	) {
		ring := field.RingOn.Read(isField)
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		legsInM := a.Have(
			"the legs ρ(j) lie below M",
			"∀i:num. i ∈ «factorLegs» ⇒ i < M",
			BySets(legsBelow))
		placedM := a.Have(
			"the legs below M sit at sites of T",
			"image(t, {i:num | i < M}) ⊆ T",
			BySets(placedInT))
		truncFinite := truncationFiniteLeg(a)
		groupLabels := groupingReadsLabels(a)
		truncatedLabels := truncationReadsLabels(a)
		otherLabelsFinite := a.Have(
			"the factor has finitely many labels on each leg",
			"∀e:Z. ∀i:num. finite(«otherLabels»(n, e, i))",
			By(tensor_family.SiteTruncateLabelsFinite, finite_set.FiniteSing))
		otherOffM := a.Have(
			"from the leg M on the factor carries only λk. 0",
			"∀e:Z. ∀i:num. e ∈ P ∧ i ∉ {i:num | i < M} ⇒ «otherLabels»(n, e, i) = {λk:num. 0}",
			Derive(func(c *Argument) {
				e := c.Fix()
				i := c.FixAs[Nat]()
				high := c.Assume()
				c.Show(
					"the leg i is no ρ(j), and W(e) carries only λk. 0 there",
					By(
						high,
						legsInM.At(i),
						highW.At(e, i),
						truncFinite.At(c.TermAs[SiteTensor[A, Nat]]("W(e)"), i, n),
						finite_set.FiniteSing,
						nat_order.NotLessThan.At(i, M)))
			}))
		otherIn := a.Have(
			"the factor's coefficients lie in K",
			"∀e:Z. e ∈ P ⇒ ∀y:(num → num → num). «otherFactor»(n, e).coeff(y) ∈ K.carrier",
			By(coeffG, comm_ring.ZeroIn.Read(ring), site_tensor.SiteCoeffDef))
		otherOn := a.Have(
			"grouped at t, the factor lies on T",
			"∀e:Z. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «groupedOther»(n, e))",
			Derive(func(c *Argument) {
				e := c.Fix()
				inP := c.Assume()
				factor := c.TermAs[SiteTensor[A, Nat]]("«otherFactor»(n, e)")
				c.Show(
					"its labels are finite, λk. 0 from the leg M on, and its grouping's coefficients lie in K",
					By(
						ring,
						inP,
						num_segment.FiniteBelowStrict.At(M),
						finiteT,
						placedM,
						otherLabelsFinite.At(e),
						otherOffM.At(e),
						At(Read(index_placement.GroupCoeffIn, ring), factor, t),
						otherIn.At(e),
						site_tensor.SiteLabelsDef,
						At(index_placement.GroupOnWords, ops, c.TermAs[Set[Nat]]("{i:num | i < M}"), T, factor, t)))
			}))
		otherFormat := a.Have(
			"the factor's grouping carries the same labels for every e of P",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ «groupedOther»(n, d).labels = «groupedOther»(n, e).labels",
			Derive(func(c *Argument) {
				d := c.Fix()
				e := c.Fix()
				both := c.Assume()
				sameW := c.Have(
					"W(d) and W(e) carry the same labels, and so do their truncations at n",
					"site_truncate(field_ring(K), n, W(d)).labels = site_truncate(field_ring(K), n, W(e)).labels",
					By(
						both,
						sameLabelsW.At(d, e),
						truncatedLabels.At(c.TermAs[SiteTensor[A, Nat]]("W(d)"), c.TermAs[SiteTensor[A, Nat]]("W(e)"), n)))
				sameFactor := c.Have(
					"so the factors at d and e carry the same labels",
					"«otherFactor»(n, d).labels = «otherFactor»(n, e).labels",
					sameW.Rw(),
					By(site_tensor.SiteLabelsDef))
				c.Show(
					"and so do their groupings at t",
					By(
						sameFactor,
						groupLabels.At(
							c.TermAs[SiteTensor[A, Nat]]("«otherFactor»(n, d)"),
							c.TermAs[SiteTensor[A, Nat]]("«otherFactor»(n, e)"),
							t)))
			}))
		a.Show(
			"the factor's groupings lie on T and carry the same labels",
			By(otherOn, otherFormat))
	}),
})}

// GroupFactorTruncate — truncation keeps the factor form: where X's coefficient is Y's on the legs
// ρ(j), j < m, times G(e), which reads only the other legs, the coefficient of X truncated at c is,
// at a choice of its labels that reads a choice of Y's labels truncated at d on the legs ρ(j) and a
// choice of the other factor's labels on the others, that of Y truncated at d times the other
// factor's. Both truncations keep their coefficients at a choice of their labels, and the other
// factor's is G(e) at the choice read off the legs ρ(j), which is G(e) at the choice.
var GroupFactorTruncate = groupFactorTruncateThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorTruncate",
	Key:  "prop_58c0a70d15877675",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀W:(Z → site_tensor(A, num)). " +
			"∀ρ:(num → num). " +
			"∀m:num. " +
			"∀G:(Z → (num → num → num) → A). " +
			"∀n:num. " +
			"∀e:Z. " +
			"∀X Y:site_tensor(A, num). " +
			"∀c d:num. " +
			"∀y:(num → num → num).",
		Hypotheses: []string{
			"∀u z:(num → num → num). (∀k:num. (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ u(k) = z(k)) ⇒ G(e, u) = G(e, z)",
			"∀z:(num → num → num). X.coeff(z) = K.mul(Y.coeff(«first»(z)), G(e, z))",
			"∀i:num. y(i) ∈ site_truncate(field_ring(K), c, X).labels(i)",
			"∀j:num. «first»(y, j) ∈ site_truncate(field_ring(K), d, Y).labels(j)",
			"∀i:num. «rest»(y, i) ∈ «otherFactor»(n, e).labels(i)",
		},
		Conclusion: "site_truncate(field_ring(K), c, X).coeff(y) = " +
			"K.mul(site_truncate(field_ring(K), d, Y).coeff(«first»(y)), «otherFactor»(n, e).coeff(«rest»(y)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		W *Arrow[Z, SiteTensor[A, Nat]],
		ρ *Arrow[Nat, Nat],
		m *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		n *Expr[Nat],
		e *Expr[Z],
		X, Y *Expr[SiteTensor[A, Nat]],
		c, d *Expr[Nat],
		y *Expr[Op[Nat]],
		readsOthers, factorForm, choice, firstChoice, restChoice Fact,
	) {
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		first := a.TermAs[Op[Nat]]("«first»(y)")
		restOf := a.TermAs[Op[Nat]]("«rest»(y)")
		restReads := a.Have(
			"y off the legs ρ(j) agrees with y on the other legs",
			"∀k:num. (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ «rest»(y, k) = y(k)",
			BySets())
		a.Show(
			"both truncations keep their coefficients, and the "+
				"factor's is G(e) off the legs ρ(j), which is G(e, y)",
			By(
				At(tensor_family.SiteTruncateCoeffAtLabels, ops, c, X, y),
				choice,
				At(tensor_family.SiteTruncateCoeffAtLabels, ops, d, Y, first),
				firstChoice,
				factorForm.At(y),
				restChoice,
				site_tensor.SiteCoeffDef,
				site_tensor.SiteLabelsDef,
				readsOthers.At(restOf, y),
				restReads))
	}),
})}

// GroupFactorMergeRestriction — for a family W with common labels, each W(e) of the factor form over
// U(φ(e)) with a factor G(e) in K, the products of U(φ(e)) truncated at r and grouped at v with the
// other factor at n are a simultaneous integral restriction, on T, of the W(e) truncated at r + n
// and grouped at t, and the products have common labels. The legs ρ(j) stand at the sites of U's
// legs, W(e) carries only the label `λk. 0` from the leg M on, and its legs below M stand at sites
// of the finite set T. At each e the merge sends the labels of the product to labels of W's
// grouping with the product's coefficient there (index_placement.GroupFactorMerge, the truncations
// keeping the factor form); both families lie on T with common labels; so the merge, the same for
// every e, is a renaming of labels (simultaneous_restriction.SimultaneousRestrictionLabelMap).
var GroupFactorMergeRestriction = groupFactorMergeRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorMergeRestriction",
	Key:  "prop_c8e8ebc08d5ae625",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀T:set(B). " +
			"∀P:set(Z). " +
			"∀U:(D → site_tensor(A, num)). " +
			"∀W:(Z → site_tensor(A, num)). " +
			"∀v t:(num → B). " +
			"∀φ:(Z → D). " +
			"∀ρ:(num → num). " +
			"∀m M:num. " +
			"∀G:(Z → (num → num → num) → A). " +
			"∀r n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W(e), U(φ(e)), ρ, m, G(e))",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ W(d).labels = W(e).labels",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ U(φ(e)).coeff(y) ∈ K.carrier",
			"∀j:num. j < m ⇒ ρ(j) < M ∧ t(ρ(j)) = v(j)",
			"∀e:Z. ∀k:num. e ∈ P ∧ M ≤ k ⇒ W(e).labels(k) = {λk:num. 0}",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ G(e, y) ∈ K.carrier",
			"finite(T)",
			"∀k:num. k < M ⇒ t(k) ∈ T",
			"∀e:Z. " +
				"    e ∈ P ⇒ " +
				"    site_tensor_on(field_ring(K), " +
				"        T, " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    T, " +
			"    P, " +
			"    λe:Z. «sourceProduct»(r, n, e), " +
			"    λe:Z. «sourceGroup»(r + n, e)) ∧ " +
			"(∀d e:Z. d ∈ P ∧ e ∈ P ⇒ «sourceProduct»(r, n, d).labels = «sourceProduct»(r, n, e).labels)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		T *Expr[Set[B]],
		P *Expr[Set[Z]],
		U *Arrow[D, SiteTensor[A, Nat]],
		W *Arrow[Z, SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		φ *Arrow[Z, D],
		ρ *Arrow[Nat, Nat],
		m, M *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		r, n *Expr[Nat],
		forms, sameLabelsW, coeffU, legsBelow, highW, coeffG, finiteT, placedInT, sourceOnT Fact,
	) {
		ring := field.RingOn.Read(isField)
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		below := a.TermAs[Set[Nat]]("{j:num | j < m}")
		level := a.TermAs[Nat]("r + n")
		legSites := a.Have(
			"the leg ρ(j) sits at v(j)",
			"∀j:num. j < m ⇒ t(ρ(j)) = v(j)",
			By(legsBelow))
		placedM := a.Have(
			"the legs below M sit at sites of T",
			"image(t, {i:num | i < M}) ⊆ T",
			BySets(placedInT))
		truncLabels := truncationLegLabels(a)
		truncFinite := truncationFiniteLeg(a)
		coeffW := a.Have(
			"W's coefficients lie in K",
			"∀e:Z. e ∈ P ⇒ ∀y:(num → num → num). W(e).coeff(y) ∈ K.carrier",
			Derive(func(b *Argument) {
				e := b.Fix()
				inP := b.Assume()
				form := factorFormClauses(b, inP, forms.At(e))
				b.Show(
					"each is a coefficient of U(φ(e)) times a value of G(e), both in K",
					By(form.coefficient, inP, coeffU, coeffG, comm_ring.MulIn.Read(ring)))
			}))
		sameU := a.Have(
			"the members U(φ(e)), e in P, carry the same labels",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ U(φ(d)).labels = U(φ(e)).labels",
			Derive(func(b *Argument) {
				d := b.Fix()
				e := b.Fix()
				both := b.Assume()
				indices := b.Conjuncts(
					both,
					"d is an index of P",
					"e is an index of P")
				atD := factorFormClauses(b, indices[0], forms.At(d))
				atE := factorFormClauses(b, indices[1], forms.At(e))
				b.Do(Funext())
				j := b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m both read W's labels at ρ(j), which agree",
					func(c *Argument, isBelow Fact) {
						c.Show(
							"W(d) and W(e) carry the same labels",
							By(both, isBelow, atD.legLabels.At(j), atE.legLabels.At(j), sameLabelsW.At(d, e)))
					})
				b.Otherwise(
					"from m on both carry only λk. 0",
					func(c *Argument, notBelow Fact) {
						c.Show(
							"U carries only λk. 0 from the leg m on",
							By(Normalized, notBelow, atD.pastLegs.At(j), atE.pastLegs.At(j), nat_order.NotLessThan.At(j, m)))
					})
			}))
		groupLabels := groupingReadsLabels(a)
		productLabels := productReadsLabels(a)
		truncatedLabels := truncationReadsLabels(a)
		mergeZero := a.Have(
			"the merge of the label λk. 0 packs to λk. 0",
			"label_pack(«merged»(λk:num. 0)) = λk:num. 0",
			By(index_placement.LabelPackZero))
		legsInRange := a.Have(
			"the legs ρ(j) lie below M",
			"∀j:num. j < m ⇒ ρ(j) < M",
			By(legsBelow))
		other := a.Conjuncts(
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
		belowLevel := a.Have(
			"both r and n lie below r + n",
			"r ≤ r + n ∧ n ≤ r + n",
			ByArith())
		zeroOnLegs := a.Have(
			"at the legs ρ(j) the factor carries only λk. 0",
			"∀e:Z. ∀j:num. j < m ⇒ «otherFactor»(n, e).labels(ρ(j)) = {λk:num. 0}",
			Derive(func(c *Argument) {
				c.Fix()
				j := c.FixAs[Nat]()
				isBelow := c.Assume()
				c.Show(
					"ρ(j) is a leg ρ(j)",
					By(isBelow, site_tensor.SiteLabelsDef, set_image.FunInImage.At(ρ, below, j)))
			}))
		merging := a.Have(
			"at each e of P the merge carries the product at r to W truncated at r + n and grouped at t",
			Statement{
				Binders:    "∀e:Z.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "(∀s:B. ∀x:(num → num). " +
					"    x ∈ «sourceProduct»(r, n, e).labels(s) ⇒ " +
					"    label_pack(«merged»(x)) ∈ «sourceGroup»(r + n, e).labels(s)) ∧ " +
					"(∀z:(B → num → num). " +
					"    (∀s:B. z(s) ∈ «sourceProduct»(r, n, e).labels(s)) ⇒ " +
					"    «sourceProduct»(r, n, e).coeff(z) = " +
					"    «sourceGroup»(r + n, e).coeff(λs:B. label_pack(«merged»(z(s)))))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				inP := c.Assume()
				form := factorFormClauses(c, inP, forms.At(e))
				We := c.TermAs[SiteTensor[A, Nat]]("W(e)")
				Ue := c.TermAs[SiteTensor[A, Nat]]("U(φ(e))")
				truncatedW := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r + n, W(e))")
				truncatedU := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, U(φ(e)))")
				factor := c.TermAs[SiteTensor[A, Nat]]("«otherFactor»(n, e)")
				highU := c.Have(
					"from the leg m on U(φ(e)) truncated at r carries only λk. 0",
					"∀j:num. m ≤ j ⇒ site_truncate(field_ring(K), r, U(φ(e))).labels(j) = {λk:num. 0}",
					By(form.pastLegs, truncFinite, finite_set.FiniteSing))
				uInW := c.Have(
					"U(φ(e))'s labels at j truncated at r lie among W(e)'s at ρ(j) truncated at r + n",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < m",
						},
						Conclusion: "site_truncate(field_ring(K), r, U(φ(e))).labels(j) ⊆ " +
							"site_truncate(field_ring(K), r + n, W(e)).labels(ρ(j))",
					},
					By(
						form.legLabels,
						truncLabels,
						belowLevel,
						tensor_family.SiteTruncateCut.At(ops, r, level, We),
						site_tensor.SiteCutDef))
				zeroAtLegs := zeroOnLegs.At(e)
				otherInW := c.Have(
					"off the legs ρ(j) the factor's labels lie among W(e)'s truncated at r + n",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∉ «factorLegs»",
						},
						Conclusion: "«otherFactor»(n, e).labels(i) ⊆ site_truncate(field_ring(K), r + n, W(e)).labels(i)",
					},
					By(
						site_tensor.SiteLabelsDef,
						belowLevel,
						tensor_family.SiteTruncateCut.At(ops, n, level, We),
						site_tensor.SiteCutDef))
				factoredW := c.Have(
					"W(e) truncated at r + n is U(φ(e)) truncated at r times the factor on its choices",
					Statement{
						Binders: "∀y:(num → num → num).",
						Hypotheses: []string{
							"∀i:num. y(i) ∈ site_truncate(field_ring(K), r + n, W(e)).labels(i)",
							"∀j:num. «first»(y, j) ∈ site_truncate(field_ring(K), r, U(φ(e))).labels(j)",
							"∀i:num. «rest»(y, i) ∈ «otherFactor»(n, e).labels(i)",
						},
						Conclusion: "site_truncate(field_ring(K), r + n, W(e)).coeff(y) = " +
							"site_truncate(field_ring(K), r, U(φ(e))).coeff(«first»(y)) * «otherFactor»(n, e).coeff(«rest»(y))",
					},
					By(
						form.coefficient,
						form.factorReads,
						At(GroupFactorTruncate, K, W, ρ, m, G, n, e, We, Ue, level, r)))
				c.Show(
					"by GroupFactorMerge",
					By(
						form.oneToOne,
						legSites,
						highU,
						uInW,
						zeroAtLegs,
						otherInW,
						factoredW,
						At(index_placement.GroupFactorMerge, ops, truncatedW, truncatedU, factor, v, t, ρ, m)))
			}))
		sourceTensors := a.Have(
			"on T lie both the product at r and W truncated at r + n and grouped at t",
			Statement{
				Binders: "∀e:Z.",
				Hypotheses: []string{
					"e ∈ P",
				},
				Conclusion: "site_tensor_on(field_ring(K), T, «sourceProduct»(r, n, e)) ∧ " +
					"site_tensor_on(field_ring(K), T, «sourceGroup»(r + n, e))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				inP := c.Assume()
				truncatedW := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r + n, W(e))")
				groupedU := c.Have(
					"U(φ(e)) grouped at r lies on T",
					"site_tensor_on(field_ring(K), "+
						"    T, "+
						"    site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
					By(inP, sourceOnT))
				highTruncated := c.Have(
					"from the leg M on W(e) truncated at r + n carries only λk. 0",
					"∀i:num. i ∉ {i:num | i < M} ⇒ site_truncate(field_ring(K), r + n, W(e)).labels(i) = {λk:num. 0}",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						high := d.Assume()
						d.Show(
							"W(e) carries only λk. 0 at the leg i",
							By(
								high,
								inP,
								highW.At(e, i),
								truncFinite.At(d.TermAs[SiteTensor[A, Nat]]("W(e)"), i, level),
								finite_set.FiniteSing,
								nat_order.NotLessThan.At(i, M)))
					}))
				c.Show(
					"the product of tensors on T, and a grouping whose coefficients lie in K",
					By(
						groupedU,
						otherOn.At(e),
						inP,
						ring,
						site_tensor.ProductOn.Read(ring),
						num_segment.FiniteBelowStrict.At(M),
						finiteT,
						placedM,
						tensor_family.SiteTruncateLabelsFinite,
						highTruncated,
						At(Read(index_placement.GroupCoeffIn, ring), truncatedW, t),
						At(Read(tensor_family.SiteTruncateCoeffIn, ring), level, c.TermAs[SiteTensor[A, Nat]]("W(e)")),
						coeffW.At(e),
						At(index_placement.GroupOnWords, ops, c.TermAs[Set[Nat]]("{i:num | i < M}"), T, truncatedW, t)))
			}))
		sourceFormats := a.Have(
			"both carry the same labels for every e of P",
			Statement{
				Binders: "∀d e:Z.",
				Hypotheses: []string{
					"d ∈ P",
					"e ∈ P",
				},
				Conclusion: "«sourceProduct»(r, n, d).labels = «sourceProduct»(r, n, e).labels ∧ " +
					"«sourceGroup»(r + n, d).labels = «sourceGroup»(r + n, e).labels",
			},
			Derive(func(c *Argument) {
				d := c.Fix()
				e := c.Fix()
				both := c.Assume()
				atD := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, U(φ(d)))")
				atE := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, U(φ(e)))")
				sameTruncatedU := c.Have(
					"U(φ(d)) and U(φ(e)) truncated at r carry the same labels",
					"site_truncate(field_ring(K), r, U(φ(d))).labels = site_truncate(field_ring(K), r, U(φ(e))).labels",
					By(
						both,
						sameU.At(d, e),
						truncatedLabels.At(
							c.TermAs[SiteTensor[A, Nat]]("U(φ(d))"), c.TermAs[SiteTensor[A, Nat]]("U(φ(e))"), r)))
				sameGroupedU := c.Have(
					"so do their groupings at v",
					"site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(d))), v).labels = "+
						"site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v).labels",
					By(sameTruncatedU, groupLabels.At(atD, atE, v)))
				sameTruncatedW := c.Have(
					"W(d) and W(e) truncated at r + n carry the same labels",
					"site_truncate(field_ring(K), r + n, W(d)).labels = "+
						"site_truncate(field_ring(K), r + n, W(e)).labels",
					By(
						both,
						sameLabelsW.At(d, e),
						truncatedLabels.At(
							c.TermAs[SiteTensor[A, Nat]]("W(d)"), c.TermAs[SiteTensor[A, Nat]]("W(e)"), level)))
				c.Show(
					"the products' factors and the groupings' tensors carry the same labels",
					By(
						sameGroupedU,
						both,
						otherFormat.At(d, e),
						productLabels,
						sameTruncatedW,
						groupLabels.At(
							c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r + n, W(d))"),
							c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r + n, W(e))"),
							t)))
			}))
		mergedLabels := a.Have(
			"at a site of T the merge sends a label of the product at r to one of W truncated at r + n",
			Statement{
				Binders: "∀e:Z. ∀s:B. ∀u:(num → num).",
				Hypotheses: []string{
					"e ∈ P",
					"s ∈ T",
					"u ∈ «sourceProduct»(r, n, e).labels(s)",
				},
				Conclusion: "label_pack(«merged»(u)) ∈ «sourceGroup»(r + n, e).labels(s)",
			},
			By(merging))
		mergedCoefficients := a.Have(
			"at a choice of the product's labels on T its coefficient is W's at the merged choice",
			Statement{
				Binders: "∀e:Z. ∀y:(B → num → num).",
				Hypotheses: []string{
					"e ∈ P",
					"y ∈ indexed_functions(T, λs:B. λk:num. 0, «sourceProduct»(r, n, e).labels)",
				},
				Conclusion: "«sourceProduct»(r, n, e).coeff(y) = " +
					"«sourceGroup»(r + n, e).coeff(λs:B. COND(s ∈ T, label_pack(«merged»(y(s))), λk:num. 0))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				c.FixAs[Fun2[B, Nat, Nat]]()
				given := c.Conjuncts(
					c.Assume(),
					"e is an index of P",
					"y is a choice of the product's labels on T")
				inP, choiceY := given[0], given[1]
				onT := c.Conjuncts(
					GroupPremises(inP, sourceTensors.At(e)),
					"the product lies on T",
					"the grouping lies on T")
				productOnT := onT[0]
				wordFacts := c.Have(
					"y reads a label of the product at every site, and λk. 0 off T",
					"(∀s:B. y(s) ∈ «sourceProduct»(r, n, e).labels(s)) ∧ (∀s:B. s ∉ T ⇒ y(s) = λk:num. 0)",
					By(
						productOnT,
						choiceY,
						site_tensor.WordsOfFormat.At(ops, T, c.TermAs[SiteTensor[A, B]]("«sourceProduct»(r, n, e)"))))
				word := c.Conjuncts(
					wordFacts,
					"y reads a label at every site",
					"off T y reads λk. 0")
				readsLabels, zeroOffT := word[0], word[1]
				offT := c.Have(
					"off T the merged choice reads the merge of λk. 0, which packs to λk. 0",
					"(λs:B. COND(s ∈ T, label_pack(«merged»(y(s))), λk:num. 0)) = (λs:B. label_pack(«merged»(y(s))))",
					By(zeroOffT, mergeZero))
				c.Show(
					"by the merge at e",
					offT.Rw(),
					By(readsLabels, merging.At(e), inP))
			}))
		sourceRelabel := a.Have(
			"relabelled by the merge, W truncated at r + n and grouped at t restricts to the product at r",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    T, "+
				"    P, "+
				"    λe:Z. «sourceProduct»(r, n, e), "+
				"    λe:Z. «sourceGroup»(r + n, e))",
			By(
				isField,
				oneIntegral,
				sourceTensors,
				sourceFormats,
				mergedLabels,
				mergedCoefficients,
				At(
					simultaneous_restriction.SimultaneousRestrictionLabelMap,
					K,
					ν,
					T,
					P,
					a.Term("λe:Z. «sourceProduct»(r, n, e)"),
					a.Term("λe:Z. «sourceGroup»(r + n, e)"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Fun[Nat, Nat]]]("λs:B. λx:(num → num). label_pack(«merged»(x))"))))
		a.Show(
			"the restriction, and the common labels of the products",
			By(sourceRelabel, sourceFormats))
	}),
})}

// GroupFactorRelabelRestriction — for a family W', each W'(e) of the factor form over V(e) with the
// factor G(e) and carrying the labels of W(e) on the legs that are no ρ(j), the W'(e) truncated at n
// and grouped at t are a simultaneous integral restriction, on T, of the products of V(e) truncated
// at n and grouped at v with the other factor of W at n, when these products are tensors on T with
// common labels. At each e the grouping is the product relabelled: its labels are the merges of the
// product's, and its coefficient at a choice of its labels is the product's at the split choice
// (index_placement.GroupFactorRelabel, the truncation keeping the factor form); so the grouping
// lies on T, the groupings have common labels, and the split, the same for every e, is a renaming
// of labels (simultaneous_restriction.SimultaneousRestrictionLabelMap).
var GroupFactorRelabelRestriction = groupFactorRelabelRestrictionThm{family.Add(registry.ProofEntry{
	Name: "GroupFactorRelabelRestriction",
	Key:  "prop_f785b2d35a559582",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀T:set(B). " +
			"∀P:set(Z). " +
			"∀W W' V:(Z → site_tensor(A, num)). " +
			"∀v t:(num → B). " +
			"∀ρ:(num → num). " +
			"∀m M:num. " +
			"∀G:(Z → (num → num → num) → A). " +
			"∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W'(e), V(e), ρ, m, G(e))",
			"∀j:num. j < m ⇒ ρ(j) < M ∧ t(ρ(j)) = v(j)",
			"∀e:Z. ∀k:num. e ∈ P ∧ M ≤ k ⇒ W(e).labels(k) = {λk:num. 0}",
			"∀e:Z. ∀k:num. e ∈ P ∧ (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ W'(e).labels(k) = W(e).labels(k)",
			"finite(T)",
			"∀k:num. k < M ⇒ t(k) ∈ T",
			"∀e:Z. e ∈ P ⇒ site_tensor_on(field_ring(K), T, «targetProduct»(n, e))",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ «targetProduct»(n, d).labels = «targetProduct»(n, e).labels",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    T, " +
			"    P, " +
			"    λe:Z. «targetGroup»(n, e), " +
			"    λe:Z. «targetProduct»(n, e))",
		Abbrev: Abbrev{
			// V(e) truncated at n and grouped at v times the other factor at n.
			{Name: "targetProduct", Text: "λn:num. λe:Z. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), n, V(e)), v), " +
				"        «groupedOther»(n, e))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		T *Expr[Set[B]],
		P *Expr[Set[Z]],
		W, Wʹ, V *Arrow[Z, SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		ρ *Arrow[Nat, Nat],
		m, M *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		n *Expr[Nat],
		forms, legsBelow, highW, otherLegs, finiteT, placedInT, productsOn, productsFormat Fact,
	) {
		ring := field.RingOn.Read(isField)
		ops := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		below := a.TermAs[Set[Nat]]("{j:num | j < m}")
		legSites := a.Have(
			"the leg ρ(j) sits at v(j)",
			"∀j:num. j < m ⇒ t(ρ(j)) = v(j)",
			By(legsBelow))
		legsInM := a.Have(
			"the legs ρ(j) lie below M",
			"∀i:num. i ∈ «factorLegs» ⇒ i < M",
			BySets(legsBelow))
		notLeg := a.Have(
			"a leg off the image of ρ is no ρ(j)",
			"∀k:num. k ∉ «factorLegs» ⇒ (∀j:num. j < m ⇒ k ≠ ρ(j))",
			BySets())
		placedM := a.Have(
			"the legs below M sit at sites of T",
			"image(t, {i:num | i < M}) ⊆ T",
			BySets(placedInT))
		truncLabels := truncationLegLabels(a)
		truncFinite := truncationFiniteLeg(a)
		mergesFormat := a.Have(
			"two families of labels that are the images of equal families under one map are equal",
			Statement{
				Binders: "∀X Y Xʹ Yʹ:site_tensor(A, B). ∀f:((num → num) → num → num).",
				Hypotheses: []string{
					"∀s:B. X.labels(s) = image(f, Y.labels(s))",
					"∀s:B. Xʹ.labels(s) = image(f, Yʹ.labels(s))",
					"Y.labels = Yʹ.labels",
				},
				Conclusion: "X.labels = Xʹ.labels",
			},
			Derive(func(b *Argument) {
				for range 4 {
					b.FixAs[SiteTensor[A, B]]()
				}
				b.FixAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]()
				images := b.Assume()
				b.Show(
					"at every site the two are the images of one set",
					By(images))
			}))
		mergeLabel := a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λx:(num → num). label_pack(«merged»(x))")
		splitZero := a.Have(
			"the split of the label λk. 0 is λk. 0",
			"«split»(λk:num. 0) = λk:num. 0",
			By(index_placement.LabelPackZero, site_tensor.LabelPairZero))
		zeroOnLegs := a.Have(
			"at the legs ρ(j) the factor carries only λk. 0",
			"∀e:Z. ∀j:num. j < m ⇒ «otherFactor»(n, e).labels(ρ(j)) = {λk:num. 0}",
			Derive(func(c *Argument) {
				c.Fix()
				j := c.FixAs[Nat]()
				isBelow := c.Assume()
				c.Show(
					"ρ(j) is a leg ρ(j)",
					By(isBelow, site_tensor.SiteLabelsDef, set_image.FunInImage.At(ρ, below, j)))
			}))
		relabeling := a.Have(
			"at each e of P, W' truncated at n and grouped at t is the product at n relabelled",
			Statement{
				Binders:    "∀e:Z.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "(∀s:B. " +
					"    «targetGroup»(n, e).labels(s) = " +
					"    image(λx:(num → num). label_pack(«merged»(x)), «targetProduct»(n, e).labels(s))) ∧ " +
					"(∀s:B. ∀x:(num → num). " +
					"    x ∈ «targetGroup»(n, e).labels(s) ⇒ «split»(x) ∈ «targetProduct»(n, e).labels(s)) ∧ " +
					"(∀y:(B → num → num). " +
					"    (∀s:B. y(s) ∈ «targetGroup»(n, e).labels(s)) ⇒ " +
					"    «targetGroup»(n, e).coeff(y) = «targetProduct»(n, e).coeff(λs:B. «split»(y(s))))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				inP := c.Assume()
				form := factorFormClauses(c, inP, forms.At(e))
				We := c.TermAs[SiteTensor[A, Nat]]("W(e)")
				Wʹe := c.TermAs[SiteTensor[A, Nat]]("W'(e)")
				Ve := c.TermAs[SiteTensor[A, Nat]]("V(e)")
				truncatedWʹ := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, W'(e))")
				truncatedV := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, V(e))")
				factor := c.TermAs[SiteTensor[A, Nat]]("«otherFactor»(n, e)")
				highV := c.Have(
					"from the leg m on V(e) truncated at n carries only λk. 0",
					"∀j:num. m ≤ j ⇒ site_truncate(field_ring(K), n, V(e)).labels(j) = {λk:num. 0}",
					By(form.pastLegs, truncFinite, finite_set.FiniteSing))
				legsV := c.Have(
					"at the leg ρ(j) W'(e) truncated at n carries V(e)'s labels at j truncated at n",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < m",
						},
						Conclusion: "site_truncate(field_ring(K), n, W'(e)).labels(ρ(j)) = " +
							"site_truncate(field_ring(K), n, V(e)).labels(j)",
					},
					By(form.legLabels, truncLabels))
				offLegs := c.Have(
					"off the legs ρ(j) W'(e) truncated at n carries the factor's labels",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∉ «factorLegs»",
						},
						Conclusion: "site_truncate(field_ring(K), n, W'(e)).labels(i) = «otherFactor»(n, e).labels(i)",
					},
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						off := d.Assume()
						d.Show(
							"there W'(e) carries W(e)'s labels",
							By(
								off,
								inP,
								notLeg.At(i),
								otherLegs.At(e, i),
								truncLabels.At(Wʹe, We, i, i, n),
								site_tensor.SiteLabelsDef))
					}))
				factoredWʹ := c.Have(
					"W'(e) truncated at n is V(e) truncated at n times the factor on its choices",
					Statement{
						Binders: "∀y:(num → num → num).",
						Hypotheses: []string{
							"∀i:num. y(i) ∈ site_truncate(field_ring(K), n, W'(e)).labels(i)",
							"∀j:num. «first»(y, j) ∈ site_truncate(field_ring(K), n, V(e)).labels(j)",
							"∀i:num. «rest»(y, i) ∈ «otherFactor»(n, e).labels(i)",
						},
						Conclusion: "site_truncate(field_ring(K), n, W'(e)).coeff(y) = " +
							"site_truncate(field_ring(K), n, V(e)).coeff(«first»(y)) * «otherFactor»(n, e).coeff(«rest»(y))",
					},
					By(form.coefficient, form.factorReads, At(GroupFactorTruncate, K, W, ρ, m, G, n, e, Wʹe, Ve, n, n)))
				c.Show(
					"by GroupFactorRelabel",
					By(
						form.oneToOne,
						legSites,
						highV,
						legsV,
						zeroOnLegs.At(e),
						offLegs,
						factoredWʹ,
						At(index_placement.GroupFactorRelabel, ops, truncatedWʹ, truncatedV, factor, v, t, ρ, m)))
			}))
		targetTensors := a.Have(
			"on T lie both W' truncated at n and grouped at t and V's product",
			Statement{
				Binders: "∀e:Z.",
				Hypotheses: []string{
					"e ∈ P",
				},
				Conclusion: "site_tensor_on(field_ring(K), T, «targetGroup»(n, e)) ∧ " +
					"site_tensor_on(field_ring(K), T, «targetProduct»(n, e))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				inP := c.Assume()
				truncatedWʹ := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, W'(e))")
				relabel := c.Conjuncts(
					GroupPremises(inP, relabeling.At(e)),
					"its labels are the merges of the product's",
					"its labels split into the product's",
					"its coefficients are the product's at the split")
				coefficientsSplit := relabel[2]
				highWʹ := c.Have(
					"from the leg M on W'(e) truncated at n carries only λk. 0",
					"∀i:num. i ∉ {i:num | i < M} ⇒ site_truncate(field_ring(K), n, W'(e)).labels(i) = {λk:num. 0}",
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]()
						high := d.Assume()
						d.Show(
							"the leg i is no ρ(j), so W'(e) carries W(e)'s labels there, only λk. 0",
							By(
								high,
								inP,
								legsInM.At(i),
								notLeg.At(i),
								otherLegs.At(e, i),
								highW.At(e, i),
								truncFinite.At(c.TermAs[SiteTensor[A, Nat]]("W'(e)"), i, n),
								finite_set.FiniteSing,
								nat_order.NotLessThan.At(i, M)))
					}))
				wordsIn := c.Have(
					"at a choice of its labels its coefficient is the product's at the split, in K",
					Statement{
						Binders: "∀z:(B → num → num).",
						Hypotheses: []string{
							"∀s:B. z(s) ∈ «targetGroup»(n, e).labels(s)",
						},
						Conclusion: "«targetGroup»(n, e).coeff(z) ∈ K.carrier",
					},
					Derive(func(d *Argument) {
						z := d.FixAs[Fun2[B, Nat, Nat]]()
						labelled := d.Assume()
						d.Show(
							"the product lies on T, so its coefficients lie in K",
							By(
								coefficientsSplit.At(z),
								labelled,
								productsOn.At(e),
								inP,
								At(
									site_tensor.OnCoeffIn.Read(ring),
									T,
									d.TermAs[SiteTensor[A, B]]("«targetProduct»(n, e)"),
									d.TermAs[Fun2[B, Nat, Nat]]("λs:B. «split»(z(s))"))))
					}))
				finiteLabels := c.Have(
					"W'(e) truncated at n has finitely many labels on each leg",
					"∀i:num. finite(site_truncate(field_ring(K), n, W'(e)).labels(i))",
					By(tensor_family.SiteTruncateLabelsFinite))
				c.Show(
					"W' truncated at n and grouped at t has its coefficients in K at its choices",
					By(
						ring,
						num_segment.FiniteBelowStrict.At(M),
						finiteT,
						placedM,
						finiteLabels,
						highWʹ,
						wordsIn,
						productsOn.At(e),
						inP,
						At(index_placement.GroupOnWords, ops, c.TermAs[Set[Nat]]("{i:num | i < M}"), T, truncatedWʹ, t)))
			}))
		targetFormats := a.Have(
			"both carry the same labels for every e of P",
			Statement{
				Binders: "∀d e:Z.",
				Hypotheses: []string{
					"d ∈ P",
					"e ∈ P",
				},
				Conclusion: "«targetGroup»(n, d).labels = «targetGroup»(n, e).labels ∧ " +
					"«targetProduct»(n, d).labels = «targetProduct»(n, e).labels",
			},
			Derive(func(c *Argument) {
				d := c.Fix()
				e := c.Fix()
				both := c.Assume()
				pair := c.Conjuncts(
					both,
					"d is an index of P",
					"e is an index of P")
				dInP, eInP := pair[0], pair[1]
				atD := c.Conjuncts(
					GroupPremises(dInP, relabeling.At(d)),
					"W'(d)'s labels",
					"its splits",
					"its coefficients")
				labelsAtD := atD[0]
				atE := c.Conjuncts(
					GroupPremises(eInP, relabeling.At(e)),
					"W'(e)'s labels",
					"its splits",
					"its coefficients")
				labelsAtE := atE[0]
				sameProducts := c.Have(
					"V's products at d and e carry the same labels",
					"«targetProduct»(n, d).labels = «targetProduct»(n, e).labels",
					By(both, productsFormat.At(d, e)))
				sameGroups := c.Have(
					"the merges of the same labels are the same labels",
					"«targetGroup»(n, d).labels = «targetGroup»(n, e).labels",
					By(
						labelsAtD,
						labelsAtE,
						sameProducts,
						mergesFormat.At(
							c.TermAs[SiteTensor[A, B]]("«targetGroup»(n, d)"),
							c.TermAs[SiteTensor[A, B]]("«targetProduct»(n, d)"),
							c.TermAs[SiteTensor[A, B]]("«targetGroup»(n, e)"),
							c.TermAs[SiteTensor[A, B]]("«targetProduct»(n, e)"),
							mergeLabel)))
				c.Show(
					"so the groupings and the products carry the same labels",
					By(sameGroups, sameProducts))
			}))
		splitLabels := a.Have(
			"at a site of T the split sends a label of W' truncated at n to one of V's product",
			Statement{
				Binders: "∀e:Z. ∀s:B. ∀u:(num → num).",
				Hypotheses: []string{
					"e ∈ P",
					"s ∈ T",
					"u ∈ «targetGroup»(n, e).labels(s)",
				},
				Conclusion: "«split»(u) ∈ «targetProduct»(n, e).labels(s)",
			},
			By(relabeling))
		splitCoefficients := a.Have(
			"at a choice of its labels on T its coefficient is the product's at the split choice",
			Statement{
				Binders: "∀e:Z. ∀y:(B → num → num).",
				Hypotheses: []string{
					"e ∈ P",
					"y ∈ indexed_functions(T, λs:B. λk:num. 0, «targetGroup»(n, e).labels)",
				},
				Conclusion: "«targetGroup»(n, e).coeff(y) = " +
					"«targetProduct»(n, e).coeff(λs:B. COND(s ∈ T, «split»(y(s)), λk:num. 0))",
			},
			Derive(func(c *Argument) {
				e := c.Fix()
				c.FixAs[Fun2[B, Nat, Nat]]()
				given := c.Conjuncts(
					c.Assume(),
					"e is an index of P",
					"y is a choice of W''s labels on T")
				inP, choiceY := given[0], given[1]
				onT := c.Conjuncts(
					GroupPremises(inP, targetTensors.At(e)),
					"the grouping lies on T",
					"the product lies on T")
				groupingOnT := onT[0]
				wordFacts := c.Have(
					"y reads a label of the grouping at every site, and λk. 0 off T",
					"(∀s:B. y(s) ∈ «targetGroup»(n, e).labels(s)) ∧ (∀s:B. s ∉ T ⇒ y(s) = λk:num. 0)",
					By(
						groupingOnT,
						choiceY,
						site_tensor.WordsOfFormat.At(ops, T, c.TermAs[SiteTensor[A, B]]("«targetGroup»(n, e)"))))
				word := c.Conjuncts(
					wordFacts,
					"y reads a label at every site",
					"off T y reads λk. 0")
				readsLabels, zeroOffT := word[0], word[1]
				offT := c.Have(
					"off T the split choice reads the split of λk. 0, which is λk. 0",
					"(λs:B. COND(s ∈ T, «split»(y(s)), λk:num. 0)) = (λs:B. «split»(y(s)))",
					By(zeroOffT, splitZero))
				c.Show(
					"by the relabelling at e",
					offT.Rw(),
					By(readsLabels, relabeling.At(e), inP))
			}))
		a.Show(
			"relabelled by the split, the products restrict to W' truncated at n and grouped at t",
			By(
				isField,
				oneIntegral,
				targetTensors,
				targetFormats,
				splitLabels,
				splitCoefficients,
				At(
					simultaneous_restriction.SimultaneousRestrictionLabelMap,
					K,
					ν,
					T,
					P,
					a.Term("λe:Z. «targetGroup»(n, e)"),
					a.Term("λe:Z. «targetProduct»(n, e)"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Fun[Nat, Nat]]]("λs:B. λx:(num → num). «split»(x)"))))
	}),
})}
