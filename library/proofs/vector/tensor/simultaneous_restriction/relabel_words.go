// relabel_words.go — relabeling the words of a family site by site is a simultaneous integral
// restriction.

package simultaneous_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SimultaneousRestrictionWords — the basis tensors of the words v(e) are a simultaneous integral
// restriction of those of the words w(e) when, at each site of S, the letter of v(e) is determined
// by the letter of w(e), the same way for every e. At one site a map of labels has a matrix of
// zeros and ones, which carries each word to the word relabeled there (site_tensor.WordMap); the
// sites of S are relabeled one at a time, by induction on the finite set of the sites done.
var SimultaneousRestrictionWords = simultaneousRestrictionWordsThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionWords",
	Key:  "prop_47845894e2d5e395",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀L N:(B → set(num → num)). " +
			"∀w v:(D → B → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"∀s:B. finite(L(s)) ∧ finite(N(s))",
			"∀s:B. s ∉ S ⇒ L(s) = {λk:num. 0} ∧ N(s) = {λk:num. 0}",
			"∀e:D. ∀s:B. e ∈ E ⇒ w(e, s) ∈ L(s) ∧ v(e, s) ∈ N(s)",
			"∀e f:D. ∀s:B. e ∈ E ∧ f ∈ E ∧ s ∈ S ∧ w(e, s) = w(f, s) ⇒ v(e, s) = v(f, s)",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    S, " +
			"    E, " +
			"    λe:D. site_word(field_ring(K), N, v(e)), " +
			"    λe:D. site_word(field_ring(K), L, w(e)))",
		Abbrev: Abbrev{
			// The word of e relabeled at the sites of T: there the labels N and the letters of v(e),
			// elsewhere the labels L and the letters of w(e).
			{Name: "partly", Text: "λT:set(B). λe:D. " +
				"    site_word(field_ring(K), λs:B. COND(s ∈ T, N(s), L(s)), λs:B. COND(s ∈ T, v(e, s), w(e, s)))"},
			// The word of e relabeled at the sites of J, then at the site x by the map ψ of labels.
			{Name: "moved", Text: "λJ:set(B). λx:B. λψ:((num → num) → num → num). λe:D. " +
				"    site_word(field_ring(K), " +
				"        λt:B. COND(t = x, N(x), COND(t ∈ J, N(t), L(t))), " +
				"        λt:B. COND(t = x, ψ(COND(x ∈ J, v(e, x), w(e, x))), COND(t ∈ J, v(e, t), w(e, t))))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Relabeling the words of a family at one site t, by a map ψ of labels into the new labels N
		// there, is one integral site map applied to every member.
		oneSite := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀L:(B → set(num → num)). " +
				"∀w:(D → B → num → num). " +
				"∀t:B. " +
				"∀N:set(num → num). " +
				"∀ψ:((num → num) → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"ν(K.one) ≤ &0",
				"t ∈ S",
				"finite(N)",
				"finite(L(t))",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, site_word(field_ring(K), L, w(e)))",
				"∀e:D. ∀s:B. e ∈ E ⇒ w(e, s) ∈ L(s)",
				"∀e:D. e ∈ E ⇒ ψ(w(e, t)) ∈ N",
			},
			Conclusion: "simultaneous_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    E, " +
				"    λe:D. " +
				"        site_word(field_ring(K), " +
				"            λs:B. COND(s = t, N, L(s)), " +
				"            λs:B. COND(s = t, ψ(w(e, t)), w(e, s))), " +
				"    λe:D. site_word(field_ring(K), L, w(e)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[B]],
			E *Expr[Set[D]],
			L *Arrow[B, Set[Fun[Nat, Nat]]],
			w *Expr[Fun3[D, B, Nat, Nat]],
			t *Expr[B],
			N *Expr[Set[Fun[Nat, Nat]]],
			ψ *Arrow2[Fun[Nat, Nat], Nat, Nat],
			isField field.FieldFact[on.K],
			integralOne, active, finiteNew, finiteOld, wordsOn, choices, image Fact,
		) {
			ring := field.RingOn.Read(isField)
			mapped := a.Have(
				"at each member the relabeled word is the map at t, by the matrix of ψ, of the word",
				Statement{
					Binders:    "∀e:D.",
					Hypotheses: []string{"e ∈ E"},
					Conclusion: "site_word(field_ring(K), " +
						"    λs:B. COND(s = t, N, L(s)), " +
						"    λs:B. COND(s = t, ψ(w(e, t)), w(e, s))) = " +
						"site_map(field_ring(K), t, N, label_matrix(field_ring(K), ψ), site_word(field_ring(K), L, w(e)))",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inE := b.Assume()
					b.Show(
						"the matrix of a map of labels carries a word to the word relabeled at the site",
						By(
							finiteOld,
							choices.At(e),
							image.At(e),
							inE,
							At(Read(site_tensor.WordMap, ring), L, b.TermAs[Fun2[B, Nat, Nat]]("w(e)"), t, N, ψ)))
				}))
			integral := a.Have(
				"the entries of the matrix of ψ, zero and one, are integral",
				"∀u v:(num → num). "+
					"    label_matrix(field_ring(K), ψ, u, v) ∈ K.carrier ∧ "+
					"    (label_matrix(field_ring(K), ψ, u, v) = K.zero ∨ "+
					"        ν(label_matrix(field_ring(K), ψ, u, v)) ≤ &0)",
				By(
					comm_ring.ZeroIn.Read(ring),
					comm_ring.OneIn.Read(ring),
					integralOne,
					site_tensor.LabelMatrixDef,
					field.FieldRingDef,
					module_record.RingZeroDef,
					module_record.RingOneDef,
					module_record.RingCarrierDef))
			words := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_word(field_ring(K), L, w(e))")
			itself := a.Have(
				"the family of the words restricts from itself",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    E, "+
					"    λe:D. site_word(field_ring(K), L, w(e)), "+
					"    λe:D. site_word(field_ring(K), L, w(e)))",
				By(wordsOn, At(SimultaneousRestrictionRefl, K, ν, S, E, words, words)))
			a.Show(
				"and the one integral map at t, onto N, carries it to the relabeled family",
				By(
					itself,
					active,
					finiteNew,
					integral,
					mapped,
					At(
						SimultaneousRestrictionMap,
						K,
						ν,
						S,
						E,
						t,
						N,
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("label_matrix(field_ring(K), ψ)"),
						a.TermAs[Fun[D, SiteTensor[A, B]]](
							"λe:D. "+
								"    site_word(field_ring(K), λs:B. COND(s = t, N, L(s)), λs:B. COND(s = t, ψ(w(e, t)), w(e, s)))"),
						words,
						words)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S *Expr[Set[B]],
			E *Expr[Set[D]],
			L, N *Arrow[B, Set[Fun[Nat, Nat]]],
			w, v *Expr[Fun3[D, B, Nat, Nat]],
			isField field.FieldFact[on.K],
			integralOne, finiteS, finiteLabels, offS, choices, determined Fact,
		) {
			ring := field.RingOn.Read(isField)
			partlyOn := a.Have(
				"whatever sites are relabeled, the words are tensors on S",
				"∀T:set(B). ∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «partly»(T, e))",
				Derive(func(b *Argument) {
					b.FixAs[Set[B]]("T")
					e := b.FixAs[D]("e")
					inE := b.Assume()
					eachSite := b.Have(
						"at each site the letter of the word is one of the labels there",
						"∀s:B. COND(s ∈ T, v(e, s), w(e, s)) ∈ COND(s ∈ T, N(s), L(s))",
						By(choices.At(e), inE))
					offSites := b.Have(
						"and off S it is the zero label",
						"∀s:B. s ∉ S ⇒ COND(s ∈ T, v(e, s), w(e, s)) = λk:num. 0",
						BySets(offS, choices.At(e), inE))
					choice := b.Have(
						"so the word is a choice of the labels on S",
						"(λs:B. COND(s ∈ T, v(e, s), w(e, s))) ∈ "+
							"indexed_functions(S, λs:B. λk:num. 0, λs:B. COND(s ∈ T, N(s), L(s)))",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(eachSite, offSites))
					format := b.Have(
						"the labels are finitely many at each site, and the zero label alone off S",
						"(∀s:B. finite(COND(s ∈ T, N(s), L(s)))) ∧ (∀s:B. s ∉ S ⇒ COND(s ∈ T, N(s), L(s)) = {λk:num. 0})",
						By(offS, finiteLabels))
					b.Show(
						"so its basis tensor is a tensor on S",
						By(
							finiteS,
							format,
							choice,
							site_tensor.SiteWordOn.Read(ring).At(
								S,
								b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("λs:B. COND(s ∈ T, N(s), L(s))"),
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. COND(s ∈ T, v(e, s), w(e, s))"))))
				}))
			relabeled := a.Have(
				"relabeling the sites of a finite subset T of S is a simultaneous integral restriction",
				Statement{
					Binders:    "∀T:set(B).",
					Hypotheses: []string{"finite(T)"},
					Conclusion: "T ⊆ S ⇒ " +
						"simultaneous_restriction(K, ν, S, E, «partly»(T), λe:D. site_word(field_ring(K), L, w(e)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Set[B]]("T")
					finiteT := b.Assume()
					b.Show(
						"by induction on the finite set T of the sites relabeled",
						ByInduction(finite_set.FiniteInductFresh, finiteT,
							Case(
								"with no site relabeled the two families agree",
								Derive(func(c *Argument) {
									c.Assume()
									wordsOn := c.Have(
										"the words are tensors on S",
										"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, site_word(field_ring(K), L, w(e)))",
										BySets(partlyOn.At(c.TermAs[Set[B]]("∅"))))
									unchanged := c.Have(
										"with no site relabeled every word is as it was",
										"∀e:D. e ∈ E ⇒ «partly»(∅, e) = site_word(field_ring(K), L, w(e))",
										BySets())
									c.Show(
										"and a family restricts from a family of tensors on S it agrees with",
										By(
											wordsOn,
											unchanged,
											At(
												SimultaneousRestrictionRefl,
												K,
												ν,
												S,
												E,
												c.TermAs[Fun[D, SiteTensor[A, B]]]("«partly»(∅)"),
												c.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_word(field_ring(K), L, w(e))"))))
								})),
							Case(
								"one more site x, outside the sites J already relabeled, is one more site map",
								Derive(func(c *Argument) {
									x := c.FixAs[B]("x")
									J := c.FixAs[Set[B]]("J")
									step := c.Conjuncts(
										c.Assume(),
										"relabeling the sites of J is a restriction, where J lies in S",
										"x is a new site",
										"J is finite")
									earlier, fresh := step[0], step[1]
									within := c.Assume()
									inS := c.Have(
										"x is a site of S",
										"x ∈ S",
										BySets(within))
									onJ := c.Have(
										"the family relabeled on J restricts from the words, J lying in S",
										"simultaneous_restriction(K, ν, S, E, «partly»(J), λe:D. site_word(field_ring(K), L, w(e)))",
										BySets(within, earlier))
									perLabel := c.Have(
										"at x the new label is determined by the old one",
										"∀u:(num → num). ∃l:(num → num). ∀e:D. e ∈ E ∧ w(e, x) = u ⇒ v(e, x) = l",
										By(determined, inS))
									ψ, relabel := c.ObtainAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
										"a map ψ of labels takes the old label at x to the new one",
										"∃ψ:((num → num) → num → num). ∀u:(num → num). ∀e:D. e ∈ E ∧ w(e, x) = u ⇒ v(e, x) = ψ(u)",
										By(perLabel))
									formats := c.Have(
										"the labels at x are finitely many, and the words relabeled on J choose the labels relabeled on J",
										"finite(N(x)) ∧ "+
											"finite(COND(x ∈ J, N(x), L(x))) ∧ "+
											"(∀e:D. ∀t:B. e ∈ E ⇒ COND(t ∈ J, v(e, t), w(e, t)) ∈ COND(t ∈ J, N(t), L(t)))",
										By(finiteLabels, choices))
									image := c.Have(
										"ψ takes the label at x of each word relabeled on J to a new label at x",
										"∀e:D. e ∈ E ⇒ ψ(COND(x ∈ J, v(e, x), w(e, x))) ∈ N(x)",
										Derive(func(d *Argument) {
											e := d.FixAs[D]("e")
											inE := d.Assume()
											d.Show(
												"x being new, the label there is still that of w(e), which ψ takes to that of v(e)",
												By(Normalized, choices.At(e, x), relabel.At(d.TermAs[Fun[Nat, Nat]]("w(e, x)"), e), inE, fresh))
										}))
									oneMore := c.Have(
										"relabeling at x, by ψ, the family relabeled on J is a simultaneous integral restriction",
										"simultaneous_restriction(K, ν, S, E, «moved»(J, x, ψ), «partly»(J))",
										By(
											isField,
											integralOne,
											inS,
											formats,
											partlyOn.At(J),
											image,
											At(
												oneSite,
												K,
												ν,
												S,
												E,
												c.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("λt:B. COND(t ∈ J, N(t), L(t))"),
												c.TermAs[Fun3[D, B, Nat, Nat]]("λe:D. λt:B. COND(t ∈ J, v(e, t), w(e, t))"),
												x,
												c.TermAs[Set[Fun[Nat, Nat]]]("N(x)"),
												ψ)))
									same := c.Have(
										"on the family, relabeling on J and then at x is relabeling on J with x",
										"∀e:D. e ∈ E ⇒ «partly»(insert(x, J), e) = «moved»(J, x, ψ, e)",
										Derive(func(d *Argument) {
											e := d.FixAs[D]("e")
											inE := d.Assume()
											labels := d.Have(
												"the labels agree at every site",
												"∀t:B. COND(t ∈ insert(x, J), N(t), L(t)) = COND(t = x, N(x), COND(t ∈ J, N(t), L(t)))",
												BySets())
											letters := d.Have(
												"and so do the letters, ψ giving the new letter at x",
												"∀t:B. "+
													"    COND(t ∈ insert(x, J), v(e, t), w(e, t)) = "+
													"    COND(t = x, ψ(COND(x ∈ J, v(e, x), w(e, x))), COND(t ∈ J, v(e, t), w(e, t)))",
												BySets(relabel.At(d.TermAs[Fun[Nat, Nat]]("w(e, x)"), e), fresh, inE))
											d.Show(
												"a word is its labels and its letters",
												By(labels, letters))
										}))
									stepUp := c.Have(
										"so the family relabeled on J with x restricts from the one relabeled on J",
										"simultaneous_restriction(K, ν, S, E, «partly»(insert(x, J)), «partly»(J))",
										By(oneMore, same, SimultaneousRestrictionOnIndexSet))
									c.Show(
										"and, the restrictions composed, from the words",
										By(stepUp, onJ, SimultaneousRestrictionCompose))
								}))))
				}))
			outside := a.Have(
				"off S the old and the new labels and letters agree",
				"(∀s:B. N(s) = COND(s ∈ S, N(s), L(s))) ∧ "+
					"(∀e:D. ∀s:B. e ∈ E ⇒ v(e, s) = COND(s ∈ S, v(e, s), w(e, s)))",
				BySets(offS, choices))
			whole := a.Have(
				"so the words v(e) are the words relabeled on all of S",
				"∀e:D. e ∈ E ⇒ site_word(field_ring(K), N, v(e)) = «partly»(S, e)",
				By(outside))
			all := a.Have(
				"relabeling all of S is a simultaneous integral restriction",
				"simultaneous_restriction(K, ν, S, E, «partly»(S), λe:D. site_word(field_ring(K), L, w(e)))",
				BySets(relabeled.At(S), finiteS))
			a.Show(
				"and on the family it gives the words v(e)",
				By(all, whole, SimultaneousRestrictionOnIndexSet))
		})
	}),
})}

// SimultaneousRestrictionOneSite — two families of tensors on numbered legs, every leg standing at
// the one site b, restrict simultaneously grouped at b when one map ψ of choices carries every
// choice of labels of a member of the first family to a choice of labels of its partner with the
// same coefficient. Grouped at b, a choice of the grouped labels is the pack of a choice of labels
// of the legs, with that choice's coefficient (GroupChoices); so ψ read through the packing renames
// the labels at b of the first family into those of the second, and a renaming of labels the same
// for every member is a simultaneous restriction (SimultaneousRestrictionLabelMap).
var SimultaneousRestrictionOneSite = simultaneousRestrictionOneSiteThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousRestrictionOneSite",
	Key:  "prop_6ffb89ec0b20f7a9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀b:B. " +
			"∀x:(num → B). " +
			"∀I J:set(num). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀ψ:((num → num → num) → num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀j:num. x(j) = b",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), I, X(e)) ∧ site_tensor_on(field_ring(K), J, Y(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ X(d).labels = X(e).labels ∧ Y(d).labels = Y(e).labels",
			"∀e:D. ∀t:(num → num → num). " +
				"    e ∈ E ∧ t ∈ indexed_functions(I, λi:num. λk:num. 0, X(e).labels) ⇒ " +
				"    ψ(t) ∈ indexed_functions(J, λi:num. λk:num. 0, Y(e).labels) ∧ " +
				"    X(e).coeff(t) = Y(e).coeff(ψ(t))",
		},
		Conclusion: "simultaneous_restriction(K, " +
			"    ν, " +
			"    {b}, " +
			"    E, " +
			"    λe:D. site_group(field_ring(K), X(e), x), " +
			"    λe:D. site_group(field_ring(K), Y(e), x))",
		Abbrev: Abbrev{
			// The pack of a choice of labels of the legs, at b, the zero label elsewhere.
			{Name: "packed", Text: "λt:(num → num → num). λs:B. COND(s = b, label_pack(t), λk:num. 0)"},
			// ψ read through the packing: a packed label at s unpacked, carried by ψ and packed again.
			{Name: "relabel", Text: "λs:B. λw:(num → num). label_pack(ψ(λi:num. λj:num. w(num_pair(i, j))))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		oneIntegral Fact,
		b *Expr[B],
		x *Arrow[Nat, B],
		oneSite Fact,
		I, J *Expr[Set[Nat]],
		E *Expr[Set[D]],
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		onBoth, sameLabels Fact,
		ψ *Arrow[Op[Nat], Op[Nat]],
		lifted Fact,
	) {
		ring := field.RingOn.Read(isField)
		R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		atB := a.TermAs[Set[B]]("{b}")
		intoSite := a.Have(
			"the legs of both families stand at b",
			"image(x, I) ⊆ {b} ∧ image(x, J) ⊆ {b}",
			BySets(oneSite))
		packAtB := a.Have(
			"every leg stands at b, so a choice packed at its "+
				"sites is its pack at b and the zero label elsewhere",
			"(λt:(num → num → num). λs:B. label_pack(λi:num. COND(x(i) = s, t(i), λk:num. 0))) = «packed»",
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Op[Nat]]("t")
				s := c.FixAs[B]("s")
				c.Fix()
				c.Cases(Equal(s, b))
				c.When(
					"at b every leg is read",
					func(d *Argument, atSite Fact) {
						d.Show(
							"so the pack is the pack of t",
							By(oneSite, atSite))
					})
				c.Otherwise(
					"away from b no leg is read",
					func(d *Argument, away Fact) {
						d.Show(
							"so the pack is that of the zero choice, the zero label",
							By(oneSite, away, index_placement.LabelPackZero))
					})
			}))
		unpacked := a.Have(
			"unpacking a packed choice gives it back",
			"∀t:(num → num → num). (λi:num. λj:num. label_pack(t, num_pair(i, j))) = t",
			By(index_placement.LabelPackEval))
		grouped := a.Have(
			"grouped at b, a member's choices are the packs of "+
				"its choices on the legs, with their coefficients",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "image(«packed», indexed_functions(I, λi:num. λk:num. 0, X(e).labels)) = " +
					"indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), X(e), x).labels) ∧ " +
					"(∀t:(num → num → num). " +
					"    t ∈ indexed_functions(I, λi:num. λk:num. 0, X(e).labels) ⇒ " +
					"    site_group(field_ring(K), X(e), x).coeff(«packed»(t)) = X(e).coeff(t)) ∧ " +
					"image(«packed», indexed_functions(J, λi:num. λk:num. 0, Y(e).labels)) = " +
					"indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), Y(e), x).labels) ∧ " +
					"(∀t:(num → num → num). " +
					"    t ∈ indexed_functions(J, λi:num. λk:num. 0, Y(e).labels) ⇒ " +
					"    site_group(field_ring(K), Y(e), x).coeff(«packed»(t)) = Y(e).coeff(t))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				onE := c.Conjuncts(
					GroupPremises(inE, onBoth.At(e)),
					"X(e) is a tensor on I",
					"Y(e) is a tensor on J")
				onI, onJ := onE[0], onE[1]
				offI := c.Have(
					"off I the member X(e) carries the zero label alone",
					"∀i:num. i ∉ I ⇒ X(e).labels(i) = {λk:num. 0}",
					By(onI, site_tensor.SiteTensorOnDef))
				offJ := c.Have(
					"off J the member Y(e) carries the zero label alone",
					"∀i:num. i ∉ J ⇒ Y(e).labels(i) = {λk:num. 0}",
					By(onJ, site_tensor.SiteTensorOnDef))
				c.Show(
					"the packed choices of each family grouped at the one site b",
					packAtB.RwRev(),
					By(
						offI,
						offJ,
						intoSite,
						index_placement.GroupChoices.At(R, I, atB, X.Apply(e), x),
						index_placement.GroupChoices.At(R, J, atB, Y.Apply(e), x)))
			}))
		onSite := a.Have(
			"grouped at b, the members of both families are tensors on {b}",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_tensor_on(field_ring(K), {b}, site_group(field_ring(K), X(e), x)) ∧ " +
					"site_tensor_on(field_ring(K), {b}, site_group(field_ring(K), Y(e), x))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				c.Show(
					"a grouping is a tensor on the sites of the legs, which lie in {b}",
					By(
						onBoth.At(e),
						inE,
						intoSite,
						index_placement.GroupOn.Read(ring),
						site_tensor.OnMono,
						finite_set.FiniteSing.At(b)))
			}))
		groupedLabels := a.Have(
			"the grouped members of each family carry the same labels, as the members do",
			Statement{
				Binders:    "∀d e:D.",
				Hypotheses: []string{"d ∈ E ∧ e ∈ E"},
				Conclusion: "site_group(field_ring(K), X(d), x).labels = " +
					"site_group(field_ring(K), X(e), x).labels ∧ " +
					"site_group(field_ring(K), Y(d), x).labels = site_group(field_ring(K), Y(e), x).labels",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[D]("d")
				e := c.FixAs[D]("e")
				both := c.Assume()
				labels := c.Conjuncts(
					GroupPremises(both, sameLabels.At(d, e)),
					"X(d) and X(e) carry the same labels",
					"and so do Y(d) and Y(e)")
				sameX, sameY := labels[0], labels[1]
				ops := c.Term("field_ring(K)")
				c.Show(
					"a grouping reads only the labels of the tensor it groups",
					By(
						sameX,
						sameY,
						At(index_placement.GroupSameLabels, ops, c.Term("X(d)"), c.Term("X(e)"), x),
						At(index_placement.GroupSameLabels, ops, c.Term("Y(d)"), c.Term("Y(e)"), x)))
			}))
		choiceOf := a.Have(
			"a choice of the grouped labels of X(e) at b is the pack of a choice of X(e)'s labels on the legs",
			Statement{
				Binders: "∀e:D. ∀y:(B → num → num).",
				Hypotheses: []string{
					"e ∈ E",
					"y ∈ indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), X(e), x).labels)",
				},
				Conclusion: "∃t:(num → num → num). " +
					"    t ∈ indexed_functions(I, λi:num. λk:num. 0, X(e).labels) ∧ y = «packed»(t)",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				y := c.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				given := c.Conjuncts(
					c.Assume(),
					"e is an index",
					"y is a choice of the grouped labels of X(e)")
				inE, choiceY := given[0], given[1]
				inImage := c.Have(
					"so y is the pack of a choice of the legs",
					"y ∈ image(«packed», indexed_functions(I, λi:num. λk:num. 0, X(e).labels))",
					By(grouped.At(e), inE, choiceY))
				c.Show(
					"which is what the image of the packing is",
					By(
						inImage,
						set_basic.InImage.At(
							c.TermAs[Fun[Op[Nat], Fun[B, Fun[Nat, Nat]]]]("«packed»"),
							c.TermAs[Set[Op[Nat]]]("indexed_functions(I, λi:num. λk:num. 0, X(e).labels)"),
							y)))
			}))
		labelsCarried := a.Have(
			"the relabeling sends a grouped label of X(e) at b to a grouped label of Y(e) there",
			Statement{
				Binders: "∀e:D. ∀s:B. ∀w:(num → num).",
				Hypotheses: []string{
					"e ∈ E",
					"s ∈ {b}",
					"w ∈ site_group(field_ring(K), X(e), x).labels(s)",
				},
				Conclusion: "«relabel»(s, w) ∈ site_group(field_ring(K), Y(e), x).labels(s)",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				c.FixAs[B]("s")
				w := c.FixAs[Fun[Nat, Nat]]("w")
				given := c.Conjuncts(
					c.Assume(),
					"e is an index",
					"s is the site b",
					"w is a grouped label of X(e) at s")
				inE, isSiteB := given[0], given[1]
				atSite := c.Have(
					"the site is b",
					"s = b",
					BySets(isSiteB))
				c.Do(atSite.Rw())
				labelAtB := c.Hyp("w ∈ site_group(field_ring(K), X(e), x).labels(b)")
				everywhere := c.Have(
					"w is a grouped label of X(e) at every site of {b}",
					"∀i:B. i ∈ {b} ⇒ w ∈ site_group(field_ring(K), X(e), x).labels(i)",
					Derive(func(d *Argument) {
						d.FixAs[B]("i")
						isB := d.Have(
							"a site of {b} is b",
							"i = b",
							BySets(d.Assume()))
						d.Show(
							"where w is a grouped label",
							isB.Rw(),
							By(labelAtB))
					}))
				single := c.TermAs[Fun[B, Fun[Nat, Nat]]]("override_on({b}, λs:B. w, λs:B. λk:num. 0)")
				choice := c.Have(
					"so w at b, the zero label elsewhere, is a choice of the grouped labels of X(e)",
					"override_on({b}, λs:B. w, λs:B. λk:num. 0) ∈ "+
						"indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), X(e), x).labels)",
					By(
						everywhere,
						indexed_functions.OverrideIndexedFunctions.At(
							atB,
							c.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. w"),
							c.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0"),
							c.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("site_group(field_ring(K), X(e), x).labels"))))
				t, packs := c.ObtainAs[Op[Nat]](
					"the pack of a choice t of X(e)'s labels on the legs",
					"∃t:(num → num → num). "+
						"    t ∈ indexed_functions(I, λi:num. λk:num. 0, X(e).labels) ∧ "+
						"    override_on({b}, λs:B. w, λs:B. λk:num. 0) = «packed»(t)",
					By(choiceOf.At(e, single), inE, choice))
				parts := c.Conjuncts(
					packs,
					"t is a choice of X(e)'s labels on the legs",
					"whose pack is the choice of w at b")
				choiceT, packOfT := parts[0], parts[1]
				atPoint := c.Have(
					"read at b, the two choices give w and the pack of t",
					"override_on({b}, λs:B. w, λs:B. λk:num. 0, b) = «packed»(t, b)",
					By(packOfT))
				isPack := c.Have(
					"so w is the pack of t",
					"w = label_pack(t)",
					BySets(atPoint, functions.OverrideOnDef))
				image := c.Have(
					"ψ carries t to a choice of Y(e)'s labels on the legs",
					"ψ(t) ∈ indexed_functions(J, λi:num. λk:num. 0, Y(e).labels)",
					By(lifted.At(e, t), inE, choiceT))
				imagePacked := c.Have(
					"whose pack is a choice of the grouped labels of Y(e)",
					"«packed»(ψ(t)) ∈ "+
						"indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), Y(e), x).labels)",
					By(
						grouped.At(e),
						inE,
						image,
						set_basic.InImage.At(
							c.TermAs[Fun[Op[Nat], Fun[B, Fun[Nat, Nat]]]]("«packed»"),
							c.TermAs[Set[Op[Nat]]]("indexed_functions(J, λi:num. λk:num. 0, Y(e).labels)"),
							c.TermAs[Fun[B, Fun[Nat, Nat]]]("«packed»(ψ(t))"))))
				atB := c.Have(
					"read at b, the pack of ψ(t) is a grouped label of Y(e)",
					"label_pack(ψ(t)) ∈ site_group(field_ring(K), Y(e), x).labels(b)",
					By(
						imagePacked,
						set_basic.InSing.At(b, b),
						indexed_functions.IndexedFunctionsCoordinate.At(
							atB,
							c.TermAs[Fun[B, Fun[Nat, Nat]]]("λs:B. λk:num. 0"),
							c.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("site_group(field_ring(K), Y(e), x).labels"),
							b,
							c.TermAs[Fun[B, Fun[Nat, Nat]]]("«packed»(ψ(t))"))))
				c.Show(
					"and the relabeling of w is that pack",
					isPack.Rw(),
					By(unpacked.At(t), atB))
				_ = w
			}))
		coefficients := a.Have(
			"each grouped member of the first family has at a choice of its "+
				"labels the coefficient its partner has at the relabeled choice",
			Statement{
				Binders: "∀e:D. ∀y:(B → num → num).",
				Hypotheses: []string{
					"e ∈ E",
					"y ∈ indexed_functions({b}, λs:B. λk:num. 0, site_group(field_ring(K), X(e), x).labels)",
				},
				Conclusion: "site_group(field_ring(K), X(e), x).coeff(y) = " +
					"site_group(field_ring(K), Y(e), x).coeff(λs:B. COND(s ∈ {b}, «relabel»(s, y(s)), λk:num. 0))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				y := c.FixAs[Fun[B, Fun[Nat, Nat]]]("y")
				given := c.Conjuncts(
					c.Assume(),
					"e is an index",
					"y is a choice of the grouped labels of X(e)")
				inE, choiceY := given[0], given[1]
				t, packs := c.ObtainAs[Op[Nat]](
					"y is the pack of a choice t of X(e)'s labels on the legs",
					"∃t:(num → num → num). t ∈ indexed_functions(I, λi:num. λk:num. 0, X(e).labels) ∧ y = «packed»(t)",
					By(choiceOf.At(e, y), inE, choiceY))
				parts := c.Conjuncts(
					packs,
					"t is a choice of X(e)'s labels on the legs",
					"y is its pack")
				choiceT, packOfT := parts[0], parts[1]
				relabeled := c.Have(
					"relabeled at b, the pack of t is the pack of ψ(t)",
					"(λs:B. COND(s ∈ {b}, «relabel»(s, «packed»(t, s)), λk:num. 0)) = «packed»(ψ(t))",
					Funext(),
					Derive(func(d *Argument) {
						s := d.FixAs[B]("s")
						d.Fix()
						d.Cases(Equal(s, b))
						d.When(
							"at b the relabeling unpacks t and applies ψ, unpacking the pack of t giving t back",
							BySets(unpacked.At(t)))
						d.Otherwise(
							"away from b both are the zero label",
							func(f *Argument, away Fact) {
								f.Show(
									"as s is not in {b}",
									BySets(away))
							})
					}))
				carried := c.Conjuncts(
					GroupPremises(inE, choiceT, lifted.At(e, t)),
					"ψ(t) is a choice of Y(e)'s labels on the legs",
					"with the coefficient X(e) has at t")
				imageChoice, imageCoefficient := carried[0], carried[1]
				groupedE := c.Conjuncts(
					GroupPremises(inE, grouped.At(e)),
					"the packs of X(e)'s choices are the grouped choices",
					"with the coefficients of X(e)",
					"the packs of Y(e)'s choices are the grouped choices",
					"with the coefficients of Y(e)")
				coefficientsX, coefficientsY := groupedE[1], groupedE[3]
				c.Show(
					"so the two grouped coefficients are those of X(e) at t and of Y(e) at ψ(t)",
					packOfT.Rw(),
					relabeled.Rw(),
					By(
						coefficientsX.At(t),
						coefficientsY.At(c.TermAs[Op[Nat]]("ψ(t)")),
						choiceT,
						imageChoice,
						imageCoefficient))
			}))
		a.Show(
			"a renaming of the grouped labels at b the same for every member is a simultaneous restriction",
			By(
				isField,
				oneIntegral,
				onSite,
				groupedLabels,
				labelsCarried,
				coefficients,
				At(SimultaneousRestrictionLabelMap,
					K,
					ν,
					atB,
					E,
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), X(e), x)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), Y(e), x)"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Fun[Nat, Nat]]]("«relabel»"))))
	}),
})}
