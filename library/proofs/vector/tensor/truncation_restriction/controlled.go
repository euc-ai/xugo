// controlled.go — finitely many restrictions through truncations, run on the blocks a control
// factor reads, lift to tensors that carry the family as a factor.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionControlled — finitely many restrictions through truncations from U, one to
// V(c) for each control value c of Γ, lift together to one from W to W', where W(e) is of the factor
// form over U(φ(e)) and W'(e) over V(κ(e), φ(e)), along the same legs ρ(j), j < m, with the same
// factor G(e), provided the factor carries a leg at every site of S whose label codes κ(e). At a
// target level n let r lie above the source levels the given restrictions take, which each chain
// still serves from r (TruncationRestrictionRaise, U's truncation at r lying on S by
// TruncationRestrictionSourceOn), and truncate W at r + n. Its grouping is relabelled to the product
// of U(φ(e)) truncated at r with the other factor at n (GroupFactorMergeRestriction); the chains for
// the values of Γ are run on the blocks of the product the control legs read, each map by its block
// matrix (simultaneous_restriction.SimultaneousRestrictionControlled); and the product with V(κ(e), φ(e)) is relabelled to W'
// truncated at n (GroupFactorRelabelRestriction).
var TruncationRestrictionControlled = truncationRestrictionControlledThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionControlled",
	Key:  "prop_a8eba92c22ddd40d",
	Reading: "The member e of P takes the restriction for the control value κ(e). The legs " +
		"ι(s) of W at the sites s of S, off the legs ρ(j), carry the code γ(κ(e)) wherever the " +
		"factor is not zero, and γ tells the values of Γ apart. The labels of V(c) are those of U.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(B). " +
			"∀E:set(D). " +
			"∀P:set(Z). " +
			"∀Γ:set(C). " +
			"∀U:(D → site_tensor(A, num)). " +
			"∀V:(C → D → site_tensor(A, num)). " +
			"∀W W':(Z → site_tensor(A, num)). " +
			"∀v t:(num → B). " +
			"∀φ:(Z → D). " +
			"∀κ:(Z → C). " +
			"∀ρ:(num → num). " +
			"∀m M:num. " +
			"∀G:(Z → (num → num → num) → A). " +
			"∀ι:(B → num). " +
			"∀γ:(C → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(Γ)",
			"∀c:C. c ∈ Γ ⇒ truncation_restriction(K, ν, S, E, V(c), v, U, v)",
			"∀c:C. ∀d:D. c ∈ Γ ∧ d ∈ E ⇒ V(c, d).labels = U(d).labels",
			"∀e:Z. e ∈ P ⇒ φ(e) ∈ E ∧ κ(e) ∈ Γ",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W(e), U(φ(e)), ρ, m, G(e))",
			"∀e:Z. e ∈ P ⇒ site_factor_form(field_ring(K), W'(e), V(κ(e), φ(e)), ρ, m, G(e))",
			"∀d e:Z. d ∈ P ∧ e ∈ P ⇒ W(d).labels = W(e).labels",
			"∀e:D. ∀y:(num → num → num). e ∈ E ⇒ U(e).coeff(y) ∈ K.carrier",
			"∀j:num. j < m ⇒ ρ(j) < M ∧ t(ρ(j)) = v(j)",
			"∀e:Z. ∀k:num. e ∈ P ∧ M ≤ k ⇒ W(e).labels(k) = {λk:num. 0}",
			"∀e:Z. ∀k:num. e ∈ P ∧ (∀j:num. j < m ⇒ k ≠ ρ(j)) ⇒ W'(e).labels(k) = W(e).labels(k)",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ G(e, y) ∈ K.carrier",
			"∀s:B. s ∈ S ⇒ t(ι(s)) = s ∧ (∀j:num. j < m ⇒ ι(s) ≠ ρ(j))",
			"∀e:Z. ∀y:(num → num → num). ∀s:B. e ∈ P ∧ s ∈ S ∧ G(e, y) ≠ K.zero ⇒ y(ι(s)) = γ(κ(e))",
			"∀c d:C. c ∈ Γ ∧ d ∈ Γ ∧ γ(c) = γ(d) ⇒ c = d",
			"finite(T)",
			"S ⊆ T",
			"∀k:num. k < M ⇒ t(k) ∈ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, P, W', t, W, t)",
		Abbrev: Abbrev{
			// V(κ(e), φ(e)) truncated at n and grouped at v times the other factor at n.
			{Name: "targetProduct", Text: "λn:num. λe:Z. " +
				"    site_product(field_ring(K), " +
				"        site_group(field_ring(K), site_truncate(field_ring(K), n, V(κ(e), φ(e))), v), " +
				"        «groupedOther»(n, e))"},
			// A tensor truncated at a level and grouped at v; the control value a label of the factor
			// reads at a site of S, off the leg ι(s): the value of Γ it codes, or any value of Γ.
			{Name: "groupedAt", Text: "λk:num. λX:site_tensor(A, num). " +
				"    site_group(field_ring(K), site_truncate(field_ring(K), k, X), v)"},
			{Name: "reading", Text: "λs:B. λq:(num → num). εc:C. " +
				"    c ∈ Γ ∧ (γ(c) = «unpack»(q, ι(s)) ∨ ¬(∃d:C. d ∈ Γ ∧ γ(d) = «unpack»(q, ι(s))))"},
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
		Γ *Expr[Set[C]],
		U *Arrow[D, SiteTensor[A, Nat]],
		V *Arrow2[C, D, SiteTensor[A, Nat]],
		W, Wʹ *Arrow[Z, SiteTensor[A, Nat]],
		v, t *Arrow[Nat, B],
		φ *Arrow[Z, D],
		κ *Arrow[Z, C],
		ρ *Arrow[Nat, Nat],
		m, M *Expr[Nat],
		G *Arrow2[Z, Fun2[Nat, Nat, Nat], A],
		ι *Arrow[B, Nat],
		γ *Arrow[C, Fun[Nat, Nat]],
		finiteΓ, given, sameUV, intoE, formsW, formsWʹ, sameLabelsW, coeffU, legsBelow, highW, otherLegs, coeffG,
		controlLegs, controlRead, codeInjective, finiteT, sitesInT, placedInT Fact,
	) {
		truncatedLabels := truncationReadsLabels(a)
		groupLabels := groupingReadsLabels(a)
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
				atD := factorFormClauses(b, indices[0], formsW.At(d))
				atE := factorFormClauses(b, indices[1], formsW.At(e))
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
		legsInRange := a.Have(
			"the legs ρ(j) lie below M",
			"∀j:num. j < m ⇒ ρ(j) < M",
			By(legsBelow))
		coeffAlong := a.Have(
			"the coefficients of the members U(φ(e)), e in P, lie in K",
			"∀e:Z. ∀y:(num → num → num). e ∈ P ⇒ U(φ(e)).coeff(y) ∈ K.carrier",
			By(coeffU, intoE))
		a.Show(
			"for every target level n the source level r + n serves, "+
				"r a level above those the given restrictions take for n",
			Unfold(TruncationRestrictionDef),
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]()
				levels := b.Have(
					"each given restriction takes a source level for the target level n",
					Statement{
						Binders: "∀c:C.",
						Hypotheses: []string{
							"c ∈ Γ",
						},
						Conclusion: "∃r:num. " +
							"    simultaneous_restriction(K, " +
							"        ν, " +
							"        S, " +
							"        E, " +
							"        λd:D. «groupedAt»(n, V(c, d)), " +
							"        λd:D. «groupedAt»(r, U(d)))",
					},
					By(given, TruncationRestrictionDef))
				_, chosen := b.ObtainAs[Fun[C, Nat]](
					"choose one for each value of Γ",
					"∃ℓ:(C → num). ∀c:C. "+
						"    c ∈ Γ ⇒ "+
						"    simultaneous_restriction(K, "+
						"        ν, "+
						"        S, "+
						"        E, "+
						"        λd:D. «groupedAt»(n, V(c, d)), "+
						"        λd:D. «groupedAt»(ℓ(c), U(d)))",
					By(levels))
				r, bounded := b.ObtainAs[Nat](
					"the finitely many chosen levels lie in an interval from 0 to some r",
					"∃r:num. image(ℓ, Γ) ⊆ 0 .. r",
					By(finiteΓ, finite_set.FiniteImage, num_segment.FiniteIffBounded))
				above := b.Have(
					"so each chosen level is at most r",
					"∀c:C. c ∈ Γ ⇒ ℓ(c) ≤ r",
					BySets(bounded, num_segment.MembershipFromZero))
				b.Take(b.TermAs[Nat]("r + n"))
				alongU := b.Term("λe:Z. U(φ(e))")
				fromP := b.Have(
					"each given restriction, read at the members φ(e), e in P",
					"∀c:C. c ∈ Γ ⇒ truncation_restriction(K, ν, S, P, λe:Z. V(c, φ(e)), v, λe:Z. U(φ(e)), v)",
					Derive(func(c *Argument) {
						c.FixAs[C]("c")
						inΓ := c.Assume()
						fromE := c.Have(
							"the restriction to V(c)",
							"truncation_restriction(K, ν, S, E, V(c), v, U, v)",
							By(inΓ, given, TruncationRestrictionDef))
						c.Show(
							"read along φ, which sends P into E",
							By(
								fromE,
								intoE,
								At(
									TruncationRestrictionReindex,
									K,
									ν,
									S,
									P,
									E,
									φ,
									c.TermAs[Fun[D, SiteTensor[A, Nat]]]("V(c)"),
									U,
									v,
									v)))
					}))
				sourceOn := b.Have(
					"U(φ(e)) truncated at r and grouped lies on S, the source of the restriction for κ(e)",
					"∀e:Z. e ∈ P ⇒ site_tensor_on(field_ring(K), S, «groupedAt»(r, U(φ(e))))",
					Derive(func(c *Argument) {
						c.Fix("e")
						inP := c.Assume()
						sameAtκ := c.Have(
							"V(κ(e)) carries U's labels at the members φ(f), f in P",
							"∀f:Z. f ∈ P ⇒ V(κ(e), φ(f)).labels = U(φ(f)).labels",
							By(inP, intoE, sameUV))
						atκ := c.Have(
							"the restriction for κ(e)",
							"truncation_restriction(K, ν, S, P, λf:Z. V(κ(e), φ(f)), v, λf:Z. U(φ(f)), v)",
							By(inP, intoE, fromP))
						c.Show(
							"at e",
							By(
								isField,
								atκ,
								sameAtκ,
								sameU,
								coeffAlong,
								inP,
								At(
									TruncationRestrictionSourceOn,
									K,
									ν,
									S,
									P,
									c.Term("λf:Z. V(κ(e), φ(f))"),
									alongU,
									v,
									r,
									c.Term("e"))))
					}))
				raised := b.Have(
					"read at the members φ(e), e in P, each chain serves from U's grouping at r",
					Statement{
						Binders: "∀c:C.",
						Hypotheses: []string{
							"c ∈ Γ",
						},
						Conclusion: "simultaneous_restriction(K, " +
							"    ν, " +
							"    S, " +
							"    P, " +
							"    λe:Z. «groupedAt»(n, V(c, φ(e))), " +
							"    λe:Z. «groupedAt»(r, U(φ(e))))",
					},
					Derive(func(c *Argument) {
						c.FixAs[C]("c")
						inΓ := c.Assume()
						chainP := c.Have(
							"its chain at the chosen level, read at the members φ(e)",
							"simultaneous_restriction(K, "+
								"    ν, "+
								"    S, "+
								"    P, "+
								"    λe:Z. «groupedAt»(n, V(c, φ(e))), "+
								"    λe:Z. «groupedAt»(ℓ(c), U(φ(e))))",
							By(
								inΓ,
								chosen,
								intoE,
								At(
									simultaneous_restriction.SimultaneousRestrictionReindex,
									K,
									ν,
									S,
									P,
									E,
									φ,
									c.TermAs[Fun[D, SiteTensor[A, B]]]("λd:D. «groupedAt»(n, V(c, d))"),
									c.TermAs[Fun[D, SiteTensor[A, B]]]("λd:D. «groupedAt»(ℓ(c), U(d))"))))
						c.Show(
							"raised to the level r",
							By(
								isField,
								oneIntegral,
								sourceOn,
								sameU,
								chainP,
								above,
								inΓ,
								At(
									TruncationRestrictionRaise,
									K,
									ν,
									S,
									P,
									c.Term("λe:Z. V(c, φ(e))"),
									alongU,
									v,
									n,
									c.TermAs[Nat]("ℓ(c)"),
									r)))
					}))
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

				// The middle: the chains run on the blocks the other factor's control legs read.
				formatX := b.Have(
					"V's groupings at n have common labels, those of U",
					Statement{
						Binders: "∀c d:C. ∀e f:Z.",
						Hypotheses: []string{
							"c ∈ Γ",
							"d ∈ Γ",
							"e ∈ P",
							"f ∈ P",
						},
						Conclusion: "«groupedAt»(n, V(c, φ(e))).labels = «groupedAt»(n, V(d, φ(f))).labels",
					},
					Derive(func(c *Argument) {
						c.FixAs[C]("c")
						c.FixAs[C]("d")
						c.Fix("e")
						c.Fix("f")
						given := c.Assume()
						atE := c.TermAs[SiteTensor[A, Nat]]("V(c, φ(e))")
						atF := c.TermAs[SiteTensor[A, Nat]]("V(d, φ(f))")
						same := c.Have(
							"both carry U's labels, which agree on P",
							"V(c, φ(e)).labels = V(d, φ(f)).labels",
							By(given, intoE, sameUV, sameU))
						c.Show(
							"so do their truncations at n and their groupings",
							By(
								same,
								truncatedLabels.At(atE, atF, n),
								groupLabels.At(
									c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, V(c, φ(e)))"),
									c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, V(d, φ(f)))"),
									v)))
					}))
				formats := b.Have(
					"and so do U's at r, and the factor's groupings",
					Statement{
						Binders: "∀e f:Z.",
						Hypotheses: []string{
							"e ∈ P",
							"f ∈ P",
						},
						Conclusion: "«groupedAt»(r, U(φ(e))).labels = «groupedAt»(r, U(φ(f))).labels ∧ " +
							"«groupedOther»(n, e).labels = «groupedOther»(n, f).labels",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						f := c.Fix("f")
						given := c.Assume()
						c.Show(
							"U's labels agree on P, and the other factor has common labels",
							By(
								given,
								sameU.At(e, f),
								otherFormat.At(e, f),
								truncatedLabels.At(
									c.TermAs[SiteTensor[A, Nat]]("U(φ(e))"),
									c.TermAs[SiteTensor[A, Nat]]("U(φ(f))"),
									r),
								groupLabels.At(
									c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, U(φ(e)))"),
									c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), r, U(φ(f)))"),
									v)))
					}))
				controls := b.Have(
					"each member takes a value of Γ, and its factor lies on T",
					"∀e:Z. e ∈ P ⇒ κ(e) ∈ Γ ∧ site_tensor_on(field_ring(K), T, «groupedOther»(n, e))",
					By(intoE, otherOn))
				readingIn := b.Have(
					"a label of the factor reads a value of Γ at every site of S",
					Statement{
						Binders: "∀e:Z. ∀s:B. ∀q:(num → num).",
						Hypotheses: []string{
							"e ∈ P",
							"s ∈ S",
							"q ∈ «groupedOther»(n, e).labels(s)",
						},
						Conclusion: "«reading»(s, q) ∈ Γ",
					},
					By(intoE))
				readingControl := b.Have(
					"where the factor is not zero its labels read κ(e) at every site of S",
					Statement{
						Binders: "∀e:Z. ∀z:(B → num → num). ∀s:B.",
						Hypotheses: []string{
							"e ∈ P",
							"s ∈ S",
							"«groupedOther»(n, e).coeff(z) ≠ K.zero",
						},
						Conclusion: "«reading»(s, z(s)) = κ(e)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.FixAs[Fun2[B, Nat, Nat]]("z")
						s := c.FixAs[B]("s")
						given := c.Conjuncts(
							c.Assume(),
							"e is a member of P",
							"s is a site of S",
							"the factor's grouping is not zero at z")
						inP, inS, loud := given[0], given[1], given[2]
						read := c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λj:num. z(t(i), num_pair(i, j))")
						nonzero := c.Have(
							"so G(e) is not zero at the choice z reads",
							"G(e, λi:num. λj:num. z(t(i), num_pair(i, j))) ≠ K.zero",
							By(loud, index_placement.SiteGroupDef, site_tensor.SiteCoeffDef))
						coded := c.Have(
							"and the leg ι(s), placed at s, carries the code of κ(e) in z(s)",
							"«unpack»(z(s), ι(s)) = γ(κ(e))",
							By(inP, inS, nonzero, controlLegs.At(s), controlRead.At(c.Term("e"), read, s)))
						c.Show(
							"the value of Γ with that code is κ(e)",
							By(coded, inP, intoE, codeInjective))
					}))
				lifted := b.Have(
					"the chains, run on the blocks the factor's control legs read, carry U's products at r to V's at n",
					"simultaneous_restriction(K, ν, T, P, λe:Z. «targetProduct»(n, e), λe:Z. «sourceProduct»(r, n, e))",
					By(
						isField,
						oneIntegral,
						finiteΓ,
						sitesInT,
						finiteT,
						raised,
						formatX,
						formats,
						controls,
						readingIn,
						readingControl,
						At(
							simultaneous_restriction.SimultaneousRestrictionControlled,
							K,
							ν,
							S,
							T,
							P,
							Γ,
							b.Term("λc:C. λe:Z. «groupedAt»(n, V(c, φ(e)))"),
							b.Term("λe:Z. «groupedAt»(r, U(φ(e)))"),
							b.Term("λe:Z. «groupedOther»(n, e)"),
							κ,
							b.TermAs[Fun2[B, Fun[Nat, Nat], C]]("«reading»"))))

				// The source side: W truncated at r + n and grouped at t, merged from the product at r.
				sourceOnT := b.Have(
					"U(φ(e)) grouped at r lies on S, so on T",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ P"},
						Conclusion: "site_tensor_on(field_ring(K), " +
							"    T, " +
							"    site_group(field_ring(K), site_truncate(field_ring(K), r, U(φ(e))), v))",
					},
					By(sourceOn, sitesInT, finiteT, site_tensor.OnMono))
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
							b.TermAs[Fun[Z, SiteTensor[A, Nat]]]("λe:Z. V(κ(e), φ(e))"),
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
