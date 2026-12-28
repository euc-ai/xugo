// reindex_free_tap.go — a rear index of a variable at a point between two rear indices of the same
// variable adds nothing to the lettered tensor's value: it copies a letter the tensor already
// carries, and the copy can be moved to the site of either of the two at no cost.

package cone_reindex

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// LetteredCopyCoefficient — when the pair listed at N has the variable of the pair listed at l < N,
// the lettered tensor of the first N + 1 pairs reads, at a choice w of labels, the lettered tensor
// of the first N pairs at w with λk. 0 on the rear index C.legs + N where w's labels on the rear
// indices C.legs + N and C.legs + l agree, and zero where they differ. Assignment by assignment, the
// body is read on the legs alone, and the longer word of letters is spelled exactly when the two
// rear indices carry one label and the shorter word is spelled, both rear indices carrying the
// assignment's letter of the one variable.
var LetteredCopyCoefficient = letteredCopyCoefficientThm{family.Add(registry.ProofEntry{
	Name: "LetteredCopyCoefficient",
	Key:  "prop_76b082f46d412721",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N l:num. " +
			"∀w:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"l < N",
			"fst(δ(l)) = fst(δ(N))",
		},
		Conclusion: "cone_lettered(K, C, δ, N + 1).coeff(w) = " +
			"COND(w(C.legs + N) = w(C.legs + l), " +
			"    cone_lettered(K, C, δ, N).coeff(λj:num. COND(j = C.legs + N, λk:num. 0, w(j))), " +
			"    K.zero)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N, l *Expr[Nat],
		w *Arrow2[Nat, Nat, Nat],
		isField, context, below, sameVariable Fact,
	) {
		a.Do(Simp(
			Fwd(cone_value.ConeLetteredDef),
			Fwd(site_tensor.SiteCoeffDef),
			Fwd(tensor_family.SiteFamilySumDef)))
		words := a.Have(
			"an assignment spells the longer word exactly when the labels at "+
				"C.legs + N and C.legs + l agree and it spells the shorter word",
			"∀e:(num → num). "+
				"    (λj:num. w(C.legs + j)) = "+
				"    (λh:num. COND(h < N + 1, number_label(e(fst(δ(h)))), λk:num. 0)) ⇔ "+
				"    w(C.legs + N) = w(C.legs + l) ∧ "+
				"    (λj:num. COND(C.legs + j = C.legs + N, λk:num. 0, w(C.legs + j))) = "+
				"    (λh:num. COND(h < N, number_label(e(fst(δ(h)))), λk:num. 0))",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("e")
				b.Iff()
				b.Forward(
					"the longer word puts the letter of the one variable at C.legs "+
						"+ N and at C.legs + l, and the shorter word everywhere else",
					func(c *Argument, longer Fact) {
						pointwise := c.Have(
							"the longer word, index by index",
							"∀j:num. w(C.legs + j) = COND(j < N + 1, number_label(e(fst(δ(j)))), λk:num. 0)",
							By(longer))
						numerals := c.Have(
							"N and l both lie below N + 1, and N not below N",
							"N < N + 1 ∧ l < N + 1 ∧ ¬(N < N)",
							ByArith(below))
						agree := c.Have(
							"the labels at C.legs + N and C.legs + l are the letter of the one variable",
							"w(C.legs + N) = w(C.legs + l)",
							By(sameVariable, pointwise, numerals))
						shorter := c.Have(
							"and the longer word, the new rear index cleared, is the shorter word",
							"(λj:num. COND(C.legs + j = C.legs + N, λk:num. 0, w(C.legs + j))) = "+
								"(λh:num. COND(h < N, number_label(e(fst(δ(h)))), λk:num. 0))",
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.FixAs[Nat]("k")
								d.Cases(d.Term("j = N"))
								d.When(
									"at the new rear index both sides are λk. 0",
									func(e *Argument, atNew Fact) {
										e.Show(
											"λk. 0 on both sides",
											By(Normalized, atNew, numerals))
									})
								d.Otherwise(
									"elsewhere the shorter word is the longer one",
									func(e *Argument, other Fact) {
										shift := e.Have(
											"an index other than N",
											"C.legs + j ≠ C.legs + N ∧ (j < N + 1 ⇔ j < N)",
											ByArith(other))
										e.Show(
											"the longer word's letter",
											By(pointwise.At(j), shift))
									})
							}))
						c.Show(
							"both",
							By(agree, shorter))
					})
				b.Backward(
					"where the labels agree and the shorter word is spelled, the new rear "+
						"index carries the letter of the variable of l, which is that of N",
					func(c *Argument, both Fact) {
						given := c.Conjuncts(
							both,
							"the labels at C.legs + N and C.legs + l agree",
							"the shorter word")
						pointwise := c.Have(
							"the shorter word, index by index",
							"∀j:num. "+
								"    COND(C.legs + j = C.legs + N, λk:num. 0, w(C.legs + j)) = "+
								"    COND(j < N, number_label(e(fst(δ(j)))), λk:num. 0)",
							By(given[1]))
						c.Show(
							"the longer word, index by index",
							Funext(),
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.FixAs[Nat]("k")
								d.Cases(d.Term("j = N"))
								d.When(
									"at the new rear index, w's label is that at C.legs + l, the letter of l's variable",
									func(e *Argument, atNew Fact) {
										numerals := e.Have(
											"N lies below N + 1, and l is not N",
											"N < N + 1 ∧ l ≠ N ∧ C.legs + l ≠ C.legs + N",
											ByArith(below))
										e.Show(
											"the letter of the one variable",
											By(pointwise.At(l), below, given[0], atNew, sameVariable, numerals))
									})
								d.Otherwise(
									"elsewhere the shorter word is the longer one",
									func(e *Argument, other Fact) {
										shift := e.Have(
											"an index other than N",
											"C.legs + j ≠ C.legs + N ∧ (j < N + 1 ⇔ j < N)",
											ByArith(other))
										e.Show(
											"the shorter word's letter",
											By(pointwise.At(j), shift))
									})
							}))
					})
			}))
		legs := a.Have(
			"on the legs the new rear index is not read",
			"(λj:num. COND(j < C.legs, COND(j = C.legs + N, λk:num. 0, w(j)), λk:num. 0)) = "+
				"(λj:num. COND(j < C.legs, w(j), λk:num. 0))",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				b.Cases(b.Term("j < C.legs"))
				b.When(
					"a leg is not the new rear index",
					func(c *Argument, leg Fact) {
						notNew := c.Have(
							"so j is not C.legs + N",
							"j ≠ C.legs + N",
							ByArith(leg))
						c.Show(
							"both read w at j",
							By(notNew, leg))
					})
				b.Otherwise(
					"past the legs both read λk. 0",
					func(c *Argument, past Fact) {
						c.Show(
							"both λk. 0",
							By(past))
					})
			}))
		a.Cases(a.Term("w(C.legs + N) = w(C.legs + l)"))
		a.When(
			"where the labels agree, the two sums agree term by term",
			func(b *Argument, agree Fact) {
				b.Show(
					"term by term",
					By(words, legs, agree))
			})
		a.Otherwise(
			"where they differ, no assignment spells the longer word, and the sum is zero",
			func(b *Argument, differ Fact) {
				vanish := b.Have(
					"every term of the longer sum is zero",
					Statement{
						Binders:    "∀e:(num → num).",
						Hypotheses: []string{"e ∈ cone_assignments(C)"},
						Conclusion: "C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) * " +
							"COND( " +
							"    (λj:num. w(C.legs + j)) = (λh:num. COND(h < N + 1, number_label(e(fst(δ(h)))), λk:num. 0)), " +
							"    K.one, " +
							"    K.zero) = " +
							"K.zero",
					},
					Derive(func(c *Argument) {
						e := c.FixAs[Fun[Nat, Nat]]("e")
						assigned := c.Assume()
						c.Show(
							"the word is not spelled, and the coefficient lies in K",
							ByArith(
								isField,
								differ,
								words.At(e),
								assigned,
								context,
								cone_context.ConeCoeffInField.At(
									K,
									ν,
									C,
									e,
									c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, w(j), λk:num. 0)"))))
					}))
				ring := field.RingOn.Read(isField)
				finite := b.Have(
					"there are finitely many assignments",
					"finite(cone_assignments(C))",
					By(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)))
				zero := b.Have(
					"so the longer sum is zero",
					"module_sum(K.add, "+
						"    K.zero, "+
						"    cone_assignments(C), "+
						"    λe:(num → num). "+
						"        C.body(e).coeff(λj:num. COND(j < C.legs, w(j), λk:num. 0)) * "+
						"        COND((λj:num. w(C.legs + j)) = "+
						"            (λh:num. COND(h < N + 1, number_label(e(fst(δ(h)))), λk:num. 0)), "+
						"            K.one, "+
						"            K.zero)) = "+
						"K.zero",
					ByModuleSum(ring, finite, vanish))
				b.Show(
					"both sides are zero",
					By(differ, zero))
			})
	}),
})}

// LetteredFreeTap — a rear index of the variable shared by the pairs listed at l₁ and l₂ below N,
// at a point on the segment between their points, adds nothing: the lettered tensor of the first N
// + 1 pairs, its rear indices at r times their pairs' points, is nonzero with that of the first N and
// has its value. The new index copies the letter of the index of l₁ and of l₂
// (LetteredCopyCoefficient), so the shorter tensor is the longer with it summed out, which does not
// raise the value (tensor_functional.CopiedIndexForget). Moving the copy to the site of l₁, or of l₂, leaves the value
// that of the shorter tensor (tensor_functional.CopiedIndexAtSite), and its value at the point between is at most the
// combination of those two (tensor_functional.TensorFunctionalConvexity).
var LetteredFreeTap = letteredFreeTapThm{family.Add(registry.ProofEntry{
	Name: "LetteredFreeTap",
	Key:  "prop_c934d3f30d21b79f",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N l₁ l₂:num. " +
			"∀z:(num → num → real). " +
			"∀r t:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"∀l:num. l < N + 1 ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
			"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
			"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N))",
			"l₁ < N",
			"l₂ < N",
			"fst(δ(l₁)) = fst(δ(N))",
			"fst(δ(l₂)) = fst(δ(N))",
			"&0 ≤ t",
			"t ≤ &1",
			"∀k:num. snd(δ(N), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k)",
		},
		Conclusion: "site_nonzero(field_ring(K), cone_lettered(K, C, δ, N + 1)) ∧ " +
			"p(site_group(field_ring(K), " +
			"        cone_lettered(K, C, δ, N + 1), " +
			"        cone_rear_placement(C, δ, N + 1, z, r))) = " +
			"p(site_group(field_ring(K), cone_lettered(K, C, δ, N), cone_rear_placement(C, δ, N, z, r)))",
		Abbrev: Abbrev{
			{Name: "shorter", Text: "cone_lettered(K, C, δ, N)"},
			{Name: "longer", Text: "cone_lettered(K, C, δ, N + 1)"},
			{Name: "placed", Text: "cone_rear_placement(C, δ, N + 1, z, r)"},
			{Name: "indices", Text: "{j:num | j < C.legs + (N + 1)}"},
			{Name: "atPair", Text: "λh:num. λi:num. λk:num. " +
				"    COND(i = C.legs + N, r * snd(δ(h), k), «placed»(i, k))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The longer tensor copies, at the new rear index C.legs + N, the rear index of a pair h below
		// N that shares the variable of the pair at N: the shorter tensor has the one label λk. 0
		// there, the longer the letters of that variable, the two have the same labels elsewhere, and
		// the longer reads the shorter's coefficient where the two indices carry one label.
		copiesIndex := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀δ:(num → prod(num, num → real)). " +
				"∀N h:num.",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"h < N",
				"fst(δ(h)) = fst(δ(N))",
			},
			Conclusion: "index_copy(field_ring(K), «indices», «shorter», «longer», C.legs + N, C.legs + h)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, h *Expr[Nat],
			isField, context, below, same Fact,
		) {
			q, assignment := a.ObtainAs[Fun[Nat, Nat]](
				"an assignment q of C",
				"∃q:(num → num). q ∈ cone_assignments(C)",
				BySets(context, cone_context.ConeAssignmentsFinite.At(K, ν, C)))
			letters := a.Have(
				"the labels of both: the body's at a leg, the letters of a "+
					"listed pair's variable at its rear index, and λk. 0 past them",
				"«shorter».labels = "+
					"(λj:num. "+
					"    COND(j < C.legs, "+
					"        C.body(q).labels(j), "+
					"        COND(j - C.legs < N, "+
					"            {number_label(a) | a | a ∈ C.alphabet(fst(δ(j - C.legs)))}, "+
					"            {λk:num. 0}))) ∧ "+
					"«longer».labels = "+
					"(λj:num. "+
					"    COND(j < C.legs, "+
					"        C.body(q).labels(j), "+
					"        COND(j - C.legs < N + 1, "+
					"            {number_label(a) | a | a ∈ C.alphabet(fst(δ(j - C.legs)))}, "+
					"            {λk:num. 0})))",
				By(
					assignment,
					context,
					cone_value.ConeLetteredLabels.At(K, ν, C, δ, N, q),
					cone_value.ConeLetteredLabels.At(K, ν, C, δ, a.TermAs[Nat]("N + 1"), q)))
			labels := a.Conjuncts(
				letters,
				"the labels of the shorter tensor",
				"the labels of the longer tensor")
			newPlace := a.Have(
				"C.legs + N is past the legs, the rear index of the pair at N",
				"¬(C.legs + N < C.legs) ∧ C.legs + N - C.legs = N ∧ ¬(N < N)",
				ByArith())
			newIndex := a.Have(
				"the shorter tensor has the one label λk. 0 at the new rear index C.legs + N",
				"«shorter».labels(C.legs + N) = {λk:num. 0}",
				labels[0].Rw(),
				By(newPlace))
			copiedLabels := a.Have(
				"at the new rear index the longer tensor has the letters of the variable of h",
				"«longer».labels(C.legs + N) = «shorter».labels(C.legs + h)",
				Derive(func(b *Argument) {
					places := b.Have(
						"the rear indices of the pairs at N and at h are past the legs",
						"¬(C.legs + N < C.legs) ∧ ¬(C.legs + h < C.legs) ∧ N < N + 1",
						ByArith(below))
					atN := b.Have(
						"the rear index of N numbers the pair at N",
						"C.legs + N - C.legs = N",
						ByArith())
					atH := b.Have(
						"the rear index of h numbers the pair at h",
						"C.legs + h - C.legs = h",
						ByArith())
					b.Show(
						"the letters of one variable on both sides",
						labels[0].Rw(),
						labels[1].Rw(),
						atN.Rw(),
						atH.Rw(),
						same.Rw(),
						By(places, below))
				}))
			otherLabels := a.Have(
				"elsewhere the two tensors have the same labels",
				"∀j:num. j ≠ C.legs + N ⇒ «longer».labels(j) = «shorter».labels(j)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					other := b.Assume()
					place := b.Have(
						"a leg, or a rear index other than the new one",
						"j < C.legs ∨ (j - C.legs < N + 1 ⇔ j - C.legs < N)",
						ByArith(other))
					b.Show(
						"so the same labels",
						By(labels[0], labels[1], place))
				}))
			copies := a.Have(
				"the longer tensor reads the shorter's coefficient where the two rear indices carry one label",
				"∀w:(num → num → num). "+
					"    «longer».coeff(w) = "+
					"    COND(w(C.legs + N) = w(C.legs + h), "+
					"        «shorter».coeff(λj:num. COND(j = C.legs + N, λk:num. 0, w(j))), "+
					"        field_ring(K).zero)",
				Derive(func(b *Argument) {
					w := b.FixAs[Fun2[Nat, Nat, Nat]]("w")
					b.Show(
						"by the copy of the letter",
						By(
							isField,
							context,
							below,
							same,
							field.FieldRingDef,
							At(LetteredCopyCoefficient, K, ν, C, δ, N, h, w)))
				}))
			places := a.Have(
				"the two rear indices are indices of the longer tensor, and apart",
				"C.legs + N ∈ «indices» ∧ C.legs + h ∈ «indices» ∧ C.legs + h ≠ C.legs + N",
				ByArith(below))
			a.Show(
				"so the new rear index copies the rear index of h",
				Simp(Fwd(site_tensor.IndexCopyDef)),
				By(places, newIndex, copiedLabels, otherLabels, copies))
		})
		// The shorter tensor has only the label λk. 0 past its own indices, so it stands the same
		// placed for N + 1 pairs, or with the new rear index moved to r times the point of a pair h,
		// as placed for N pairs: the placements agree below the new rear index.
		shorterPlaced := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀C:cone_context(A). " +
				"∀δ:(num → prod(num, num → real)). " +
				"∀N:num. " +
				"∀z:(num → num → real). " +
				"∀r:real. " +
				"∀h:num.",
			Hypotheses: []string{
				"site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, «shorter»)",
			},
			Conclusion: "site_group(field_ring(K), «shorter», «placed») = " +
				"site_group(field_ring(K), «shorter», cone_rear_placement(C, δ, N, z, r)) ∧ " +
				"site_group(field_ring(K), «shorter», «atPair»(h)) = " +
				"site_group(field_ring(K), «shorter», cone_rear_placement(C, δ, N, z, r))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N *Expr[Nat],
			z *Arrow2[Nat, Nat, Real],
			r *Expr[Real],
			h *Expr[Nat],
			onShorter Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			shorter := a.TermAs[SiteTensor[A, Nat]]("«shorter»")
			agreeBelow := a.Have(
				"below the new rear index the two placements agree",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {j:num | j < C.legs + N}"},
					Conclusion: "«placed»(i) = cone_rear_placement(C, δ, N, z, r, i) ∧ i ≠ C.legs + N",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					index := b.Assume()
					place := b.Have(
						"a leg, or a rear index of a pair below N",
						"i ≠ C.legs + N ∧ (i < C.legs ∨ (C.legs + (i - C.legs) = i ∧ i - C.legs < N ∧ i - C.legs < N + 1))",
						ByArith(index))
					offset := b.TermAs[Nat]("i - C.legs")
					b.Show(
						"both put it at its site, or at r times its pair's point",
						By(
							place,
							cone_value.ConeRearPlacementEval.At(C, δ, b.TermAs[Nat]("N + 1"), z, r, i),
							cone_value.ConeRearPlacementEval.At(C, δ, N, z, r, i),
							cone_value.ConeRearPlacementEval.At(C, δ, b.TermAs[Nat]("N + 1"), z, r, offset),
							cone_value.ConeRearPlacementEval.At(C, δ, N, z, r, offset)))
				}))
			outside := a.Have(
				"past its own indices the shorter tensor has the one label λk. 0",
				"∀i:num. i ∉ {j:num | j < C.legs + N} ⇒ «shorter».labels(i) = {λk:num. 0}",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					off := b.Assume()
					b.Show(
						"a tensor on its indices",
						By(
							off,
							onShorter,
							site_tensor.OnOutside.At(fieldRing, a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"), shorter, i)))
				}))
			samePlacement := a.Have(
				"so the shorter tensor placed for N + 1 pairs is the one placed for N pairs",
				"site_group(field_ring(K), «shorter», «placed») = "+
					"site_group(field_ring(K), «shorter», cone_rear_placement(C, δ, N, z, r))",
				By(
					outside,
					agreeBelow,
					index_placement.GroupCongruence.At(
						fieldRing,
						a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"),
						shorter,
						a.TermAs[Fun2[Nat, Nat, Real]]("«placed»"),
						a.TermAs[Fun2[Nat, Nat, Real]]("cone_rear_placement(C, δ, N, z, r)"))))
			endBelow := a.Have(
				"below the new rear index the placement with that index moved is the placement for N pairs",
				"∀i:num. i ∈ {j:num | j < C.legs + N} ⇒ «atPair»(h, i) = cone_rear_placement(C, δ, N, z, r, i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					index := b.Assume()
					b.Show(
						"the new index is not moved there",
						By(agreeBelow.At(i), index))
				}))
			endPlacement := a.Have(
				"and there the shorter tensor stands as placed for N pairs",
				"site_group(field_ring(K), «shorter», «atPair»(h)) = "+
					"site_group(field_ring(K), «shorter», cone_rear_placement(C, δ, N, z, r))",
				By(
					outside,
					endBelow,
					index_placement.GroupCongruence.At(
						fieldRing,
						a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"),
						shorter,
						a.TermAs[Fun2[Nat, Nat, Real]]("«atPair»(h)"),
						a.TermAs[Fun2[Nat, Nat, Real]]("cone_rear_placement(C, δ, N, z, r)"))))
			a.Show(
				"both placements of the shorter tensor are the placement for N pairs",
				By(samePlacement, endPlacement))
		})
		// The rear indices of the pairs at N, l₁ and l₂ and the placements of the indices: they stand
		// in the plane, also with the new rear index moved to r times the point of l₁ or of l₂, where
		// it stands beside the index it copies; and the point of N being the mix of the points of l₁
		// and l₂ with weights 1 − t and t, the placement is the mix of those two end placements.
		ends := ctx.Lemma(Statement{
			Binders: "∀C:cone_context(A). " +
				"∀δ:(num → prod(num, num → real)). " +
				"∀N l₁ l₂:num. " +
				"∀z:(num → num → real). " +
				"∀r t:real.",
			Hypotheses: []string{
				"∀l:num. l < N + 1 ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
				"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
				"l₁ < N",
				"l₂ < N",
				"∀k:num. snd(δ(N), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k)",
			},
			Conclusion: "(∀i:num. i ∈ «indices» ⇒ «placed»(i) ∈ vec_plane) ∧ " +
				"(∀i:num. i ∈ «indices» ⇒ «atPair»(l₁, i) ∈ vec_plane ∧ «atPair»(l₂, i) ∈ vec_plane) ∧ " +
				"«atPair»(l₁, C.legs + N) = «atPair»(l₁, C.legs + l₁) ∧ " +
				"«atPair»(l₂, C.legs + N) = «atPair»(l₂, C.legs + l₂) ∧ " +
				"(λi:num. λk:num. (&1 - t) * «atPair»(l₁, i, k) + t * «atPair»(l₂, i, k)) = «placed»",
		}, func(
			a *Argument,
			C *Expr[ConeContext[A]],
			δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, l1, l2 *Expr[Nat],
			z *Arrow2[Nat, Nat, Real],
			r, t *Expr[Real],
			listed, legsInPlane, below1, below2, between Fact,
		) {
			pairPlaces := a.Have(
				"the rear indices of the pairs at N, l₁ and l₂ are indices "+
					"of the longer tensor, those of l₁ and l₂ other than that of N",
				"C.legs + N ∈ «indices» ∧ "+
					"C.legs + l₁ ∈ «indices» ∧ "+
					"C.legs + l₂ ∈ «indices» ∧ "+
					"C.legs + l₁ ≠ C.legs + N ∧ "+
					"C.legs + l₂ ≠ C.legs + N",
				ByArith(below1, below2))
			inPlane := a.Have(
				"the longer tensor's indices stand in the plane, and so do r times the points of l₁ and l₂",
				"(λk:num. r * snd(δ(l₁), k)) ∈ vec_plane ∧ "+
					"(λk:num. r * snd(δ(l₂), k)) ∈ vec_plane ∧ "+
					"(∀i:num. i ∈ «indices» ⇒ «placed»(i) ∈ vec_plane)",
				Derive(func(b *Argument) {
					up := b.Have(
						"l₁ and l₂ are listed",
						"l₁ < N + 1 ∧ l₂ < N + 1",
						ByArith(below1, below2))
					points := b.Have(
						"r times a listed point lies in the plane",
						"(λk:num. r * snd(δ(l₁), k)) ∈ vec_plane ∧ (λk:num. r * snd(δ(l₂), k)) ∈ vec_plane",
						By(
							listed,
							up,
							euclidean.PlaneScale.At(r, a.TermAs[Fun[Nat, Real]]("snd(δ(l₁))")),
							euclidean.PlaneScale.At(r, a.TermAs[Fun[Nat, Real]]("snd(δ(l₂))"))))
					placedIn := b.Have(
						"a leg stands at its site, a rear index at r times its pair's point",
						"∀i:num. i ∈ «indices» ⇒ «placed»(i) ∈ vec_plane",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							index := c.Assume()
							c.Cases(c.Term("i < C.legs"))
							c.When(
								"a leg stands at its site",
								func(d *Argument, leg Fact) {
									d.Show(
										"which lies in the plane",
										By(legsInPlane, leg, cone_value.ConeRearPlacementEval.At(C, δ, d.TermAs[Nat]("N + 1"), z, r, i)))
								})
							c.Otherwise(
								"a rear index stands at r times its pair's point",
								func(d *Argument, rear Fact) {
									place := d.Have(
										"the index is past the legs and numbers a listed pair",
										"C.legs + (i - C.legs) = i ∧ i - C.legs < N + 1",
										ByArith(rear, index))
									offset := d.TermAs[Nat]("i - C.legs")
									d.Show(
										"which lies in the plane",
										By(
											listed.At(offset),
											place,
											cone_value.ConeRearPlacementEval.At(C, δ, d.TermAs[Nat]("N + 1"), z, r, offset),
											euclidean.PlaneScale.At(r, d.TermAs[Fun[Nat, Real]]("snd(δ(i - C.legs))"))))
								})
						}))
					b.Show(
						"all three",
						By(points, placedIn))
				}))
			rearPairs := a.Have(
				"the three pairs are listed below N + 1",
				"l₁ < N + 1 ∧ l₂ < N + 1 ∧ N < N + 1",
				ByArith(below1, below2))
			pairPoints := a.Have(
				"the rear indices of l₁, l₂ and N stand at r times their points",
				"«placed»(C.legs + l₁) = (λk:num. r * snd(δ(l₁), k)) ∧ "+
					"«placed»(C.legs + l₂) = (λk:num. r * snd(δ(l₂), k)) ∧ "+
					"«placed»(C.legs + N) = (λk:num. r * snd(δ(N), k))",
				By(
					rearPairs,
					cone_value.ConeRearPlacementEval.At(C, δ, a.TermAs[Nat]("N + 1"), z, r, l1),
					cone_value.ConeRearPlacementEval.At(C, δ, a.TermAs[Nat]("N + 1"), z, r, l2),
					cone_value.ConeRearPlacementEval.At(C, δ, a.TermAs[Nat]("N + 1"), z, r, N)))
			atPairs := a.Have(
				"with the new index moved to the site of l₁, or of l₂, the indices "+
					"still stand in the plane, the new index beside the one it copies",
				"(∀i:num. i ∈ «indices» ⇒ «atPair»(l₁, i) ∈ vec_plane ∧ «atPair»(l₂, i) ∈ vec_plane) ∧ "+
					"«atPair»(l₁, C.legs + N) = «atPair»(l₁, C.legs + l₁) ∧ "+
					"«atPair»(l₂, C.legs + N) = «atPair»(l₂, C.legs + l₂)",
				Derive(func(b *Argument) {
					plane := b.Have(
						"in the plane",
						"∀i:num. i ∈ «indices» ⇒ «atPair»(l₁, i) ∈ vec_plane ∧ «atPair»(l₂, i) ∈ vec_plane",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							index := c.Assume()
							c.Cases(c.Term("i = C.legs + N"))
							c.When(
								"the new index stands at r times the point of l₁, or of l₂",
								func(d *Argument, atNew Fact) {
									d.Show(
										"those lie in the plane",
										By(atNew, inPlane))
								})
							c.Otherwise(
								"any other index stands where it stood",
								func(d *Argument, other Fact) {
									d.Show(
										"in the plane",
										By(other, index, inPlane))
								})
						}))
					b.Show(
						"and beside its original",
						By(plane, pairPoints, pairPlaces))
				}))
			mixed := a.Have(
				"the placement of the longer tensor mixes the two end placements with weights 1 − t and t",
				"(λi:num. λk:num. (&1 - t) * «atPair»(l₁, i, k) + t * «atPair»(l₂, i, k)) = «placed»",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					k := b.FixAs[Nat]("k")
					b.Cases(b.Term("i = C.legs + N"))
					b.When(
						"the new index stands at r times the mix of the points of l₁ and l₂",
						func(c *Argument, atNew Fact) {
							value := c.Have(
								"there the placement is r times the point of N",
								"«placed»(i, k) = r * snd(δ(N), k)",
								By(Normalized, atNew, pairPoints))
							c.Show(
								"r times the mix",
								ByArith(between.At(k), atNew, value))
						})
					b.Otherwise(
						"every other index stands at the same site at both ends",
						func(c *Argument, other Fact) {
							c.Show(
								"the mix of one point with itself",
								ByArith(other))
						})
				}))
			a.Show(
				"the placements in the plane, the copy beside its original, and the mix",
				By(inPlane, atPairs, mixed))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
			N, l1, l2 *Expr[Nat],
			z *Arrow2[Nat, Nat, Real],
			r, t *Expr[Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context, finiteLegs, listed, legsInPlane, nonzero, below1, below2, same1, same2, from, upTo, between Fact,
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(
				tensor_functional.TensorFunctionalValuation.Read(functional))
			fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
			shorter := a.TermAs[SiteTensor[A, Nat]]("«shorter»")
			longer := a.TermAs[SiteTensor[A, Nat]]("«longer»")
			indices := a.TermAs[Set[Nat]]("«indices»")
			earlier := a.Have(
				"the pairs below N have variables of C",
				"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					lower := b.Assume()
					up := b.Have(
						"l lies below N + 1",
						"l < N + 1",
						ByArith(lower))
					b.Show(
						"so it is one of the listed pairs",
						By(listed.At(l), up))
				}))
			formats := a.Have(
				"both lettered tensors are tensors on the legs and the rear indices of the first N + 1 pairs",
				"site_tensor_on(field_ring(K), «indices», «longer») ∧ "+
					"site_tensor_on(field_ring(K), {j:num | j < C.legs + N}, «shorter»)",
				By(
					finiteLegs,
					listed,
					earlier,
					isField,
					context,
					cone_value.ConeLetteredOn.At(K, ν, C, δ, a.TermAs[Nat]("N + 1")),
					cone_value.ConeLetteredOn.At(K, ν, C, δ, N)))
			within := a.Have(
				"an index below C.legs + N lies below C.legs + (N + 1)",
				"∀j:num. j < C.legs + N ⇒ j < C.legs + (N + 1)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					lower := b.Assume()
					b.Show(
						"one more",
						ByArith(lower))
				}))
			onIndices := a.Have(
				"so the shorter tensor is a tensor on the rear indices of the first N + 1 pairs as well",
				"site_tensor_on(field_ring(K), «indices», «shorter»)",
				BySets(
					within,
					formats,
					site_tensor.OnMono.At(fieldRing, a.TermAs[Set[Nat]]("{j:num | j < C.legs + N}"), indices, shorter),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("C.legs + (N + 1)"))))
			copyFirst := a.Have(
				"the new rear index copies the rear index of l₁",
				"index_copy(field_ring(K), «indices», «shorter», «longer», C.legs + N, C.legs + l₁)",
				By(isField, context, below1, same1, At(copiesIndex, K, ν, C, δ, N, l1)))
			copySecond := a.Have(
				"and that of l₂",
				"index_copy(field_ring(K), «indices», «shorter», «longer», C.legs + N, C.legs + l₂)",
				By(isField, context, below2, same2, At(copiesIndex, K, ν, C, δ, N, l2)))
			placements := a.Conjuncts(
				GroupPremises(listed, legsInPlane, below1, below2, between, At(ends, C, δ, N, l1, l2, z, r, t)),
				"the longer tensor's indices stand in the plane",
				"and still do with the new index moved to the site of l₁, or of l₂",
				"where it stands beside the index of l₁",
				"or of l₂",
				"and the placement mixes the two end placements with weights 1 − t and t")
			inPlane, endsInPlane, besideFirst, besideSecond, mixed :=
				placements[0],
				placements[1],
				placements[2],
				placements[3],
				placements[4]
			lower := a.Have(
				"the longer tensor is nonzero and, the new index summed out, at least the shorter",
				"site_nonzero(field_ring(K), «longer») ∧ "+
					"p(site_group(field_ring(K), «shorter», «placed»)) ≤ "+
					"p(site_group(field_ring(K), «longer», «placed»))",
				By(
					functional,
					formats,
					onIndices,
					nonzero,
					copyFirst,
					inPlane,
					At(
						tensor_functional.CopiedIndexForget,
						K,
						ν,
						p,
						indices,
						shorter,
						longer,
						a.TermAs[Nat]("C.legs + N"),
						a.TermAs[Nat]("C.legs + l₁"),
						a.TermAs[Fun2[Nat, Nat, Real]]("«placed»"))))
			endValues := a.Have(
				"at each end the copy beside its original adds nothing",
				"p(site_group(field_ring(K), «longer», «atPair»(l₁))) = "+
					"p(site_group(field_ring(K), «shorter», «atPair»(l₁))) ∧ "+
					"p(site_group(field_ring(K), «longer», «atPair»(l₂))) = "+
					"p(site_group(field_ring(K), «shorter», «atPair»(l₂)))",
				By(
					functional,
					formats,
					onIndices,
					nonzero,
					copyFirst,
					copySecond,
					endsInPlane,
					besideFirst,
					besideSecond,
					At(
						tensor_functional.CopiedIndexAtSite,
						K,
						ν,
						p,
						indices,
						shorter,
						longer,
						a.TermAs[Nat]("C.legs + N"),
						a.TermAs[Nat]("C.legs + l₁"),
						a.TermAs[Fun2[Nat, Nat, Real]]("«atPair»(l₁)")),
					At(
						tensor_functional.CopiedIndexAtSite,
						K,
						ν,
						p,
						indices,
						shorter,
						longer,
						a.TermAs[Nat]("C.legs + N"),
						a.TermAs[Nat]("C.legs + l₂"),
						a.TermAs[Fun2[Nat, Nat, Real]]("«atPair»(l₂)"))))
			atFirst := a.Conjuncts(
				GroupPremises(formats, At(shorterPlaced, K, C, δ, N, z, r, l1)),
				"the shorter tensor placed for N + 1 pairs is the one placed for N pairs",
				"and so it is with the new index moved to the site of l₁")
			atSecond := a.Conjuncts(
				GroupPremises(formats, At(shorterPlaced, K, C, δ, N, z, r, l2)),
				"the shorter tensor placed for N + 1 pairs is the one placed for N pairs",
				"and so it is with the new index moved to the site of l₂")
			upper := a.Have(
				"the functional is convex along the placements, so the longer "+
					"tensor's value is at most the mix of its values at the two ends",
				"p(site_group(field_ring(K), «longer», «placed»)) ≤ "+
					"(&1 - t) * p(site_group(field_ring(K), «longer», «atPair»(l₁))) + "+
					"t * p(site_group(field_ring(K), «longer», «atPair»(l₂)))",
				By(
					functional,
					mixed,
					lower,
					endsInPlane,
					formats,
					from,
					upTo,
					tensor_functional.TensorFunctionalConvexity.At(
						K,
						ν,
						p,
						indices,
						longer,
						a.TermAs[Fun2[Nat, Nat, Real]]("«atPair»(l₁)"),
						a.TermAs[Fun2[Nat, Nat, Real]]("«atPair»(l₂)"),
						t)))
			a.Show(
				"the longer tensor is nonzero, and its value is between the shorter's and the mix of the shorter's",
				ByArith(atFirst[0], atFirst[1], atSecond[1], upTo, endValues, from, upper, lower))
		})
	}),
})}

// LetteredFreeTaps — rear indices added after the first N, each of the variable shared by two pairs
// below N at a point on the segment between their points, add nothing: the lettered tensor of the
// first N + M pairs is nonzero with that of the first N and has its value. By induction on M, each
// new index a free tap of the tensor before it (LetteredFreeTap), its two pairs below N.
var LetteredFreeTaps = letteredFreeTapsThm{family.Add(registry.ProofEntry{
	Name: "LetteredFreeTaps",
	Key:  "prop_c6245f1216eec11",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
			"∀z:(num → num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
			"∀l:num. l < N + M ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
			"∀j:num. j < C.legs ⇒ z(j) ∈ vec_plane",
			"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N))",
			"∀l:num. " +
				"    N ≤ l ∧ l < N + M ⇒ " +
				"    (∃l₁ l₂:num. ∃t:real. " +
				"        l₁ < N ∧ " +
				"        l₂ < N ∧ " +
				"        fst(δ(l₁)) = fst(δ(l)) ∧ " +
				"        fst(δ(l₂)) = fst(δ(l)) ∧ " +
				"        &0 ≤ t ∧ " +
				"        t ≤ &1 ∧ " +
				"        (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k)))",
		},
		Conclusion: "site_nonzero(field_ring(K), cone_lettered(K, C, δ, N + M)) ∧ " +
			"p(site_group(field_ring(K), " +
			"        cone_lettered(K, C, δ, N + M), " +
			"        cone_rear_placement(C, δ, N + M, z, r))) = " +
			"p(site_group(field_ring(K), cone_lettered(K, C, δ, N), cone_rear_placement(C, δ, N, z, r)))",
	}, func(a *Argument) {
		a.Induct("M")
		a.Base(
			"with no pair added the two tensors are one",
			func(b *Argument) {
				b.FixAs[FieldOps[A]]("K")
				b.FixAs[Fun[A, Real]]("ν")
				b.FixAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p")
				b.FixAs[ConeContext[A]]("C")
				b.FixAs[Fun[Nat, Prod[Nat, Fun[Nat, Real]]]]("δ")
				b.FixAs[Nat]("N")
				b.FixAs[Fun2[Nat, Nat, Real]]("z")
				b.FixAs[Real]("r")
				given := b.Conjuncts(
					b.Assume(),
					"p is a tensor functional",
					"C is a context",
					"with finitely many labels on every leg",
					"the pairs below N + 0 are listed",
					"the legs stand in the plane",
					"the lettered tensor of the first N pairs is nonzero",
					"and no pair lies between N and N + 0")
				noneAdded := b.Have(
					"N + 0 is N",
					"N + 0 = N",
					ByArith())
				b.Show(
					"the tensor of the first N pairs is nonzero",
					noneAdded.Rw(),
					By(given[5]))
			})
		a.Step(
			"one pair more: the tensor of the first N + M pairs has the "+
				"value of the first N, and the pair at N + M is a free tap of it",
			func(b *Argument, previous Fact) {
				K := b.FixAs[FieldOps[A]]("K")
				ν := b.FixAs[Fun[A, Real]]("ν")
				p := b.FixAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p")
				C := b.FixAs[ConeContext[A]]("C")
				δ := b.FixAs[Fun[Nat, Prod[Nat, Fun[Nat, Real]]]]("δ")
				N := b.FixAs[Nat]("N")
				z := b.FixAs[Fun2[Nat, Nat, Real]]("z")
				r := b.FixAs[Real]("r")
				given := b.Conjuncts(
					b.Assume(),
					"p is a tensor functional",
					"C is a context",
					"with finitely many labels on every leg",
					"the pairs below N + suc(M) are listed",
					"the legs stand in the plane",
					"the lettered tensor of the first N pairs is nonzero",
					"and each pair from N to N + suc(M) lies between two pairs below N of its variable")
				functional, context, finiteLegs, listed, legsInPlane, nonzero, extended :=
					given[0], given[1], given[2], given[3], given[4], given[5], given[6]
				oneMore := b.Have(
					"N + suc(M) is N + M + 1",
					"N + suc(M) = N + M + 1",
					ByArith())
				bounds := b.Have(
					"the first N + M pairs are among the first N + suc(M), and N + M is one of those from N on",
					"(∀l:num. l < N + M ⇒ l < N + suc(M)) ∧ N ≤ N + M ∧ N + M < N + suc(M)",
					ByArith())
				restricted := b.Have(
					"so the first N + M pairs are listed, and each from N on lies between two pairs below N",
					"(∀l:num. l < N + M ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane) ∧ "+
						"(∀l:num. "+
						"    N ≤ l ∧ l < N + M ⇒ "+
						"    (∃l₁ l₂:num. ∃t:real. "+
						"        l₁ < N ∧ "+
						"        l₂ < N ∧ "+
						"        fst(δ(l₁)) = fst(δ(l)) ∧ "+
						"        fst(δ(l₂)) = fst(δ(l)) ∧ "+
						"        &0 ≤ t ∧ "+
						"        t ≤ &1 ∧ "+
						"        (∀k:num. snd(δ(l), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k))))",
					By(bounds, listed, extended))
				upToM := b.Have(
					"the tensor of the first N + M pairs is nonzero and has the value of the first N",
					"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N + M)) ∧ "+
						"p(site_group(field_ring(K), "+
						"        cone_lettered(K, C, δ, N + M), "+
						"        cone_rear_placement(C, δ, N + M, z, r))) = "+
						"p(site_group(field_ring(K), cone_lettered(K, C, δ, N), cone_rear_placement(C, δ, N, z, r)))",
					By(
						previous.At(K, ν, p, C, δ, N, z, r),
						functional,
						context,
						finiteLegs,
						legsInPlane,
						nonzero,
						restricted))
				l1, l2, t, mix := b.Obtain3As[Nat, Nat, Real](
					"the pair at N + M lies between the pairs at l₁ and l₂ below N, of its variable",
					"∃l₁ l₂:num. ∃t:real. "+
						"    l₁ < N ∧ "+
						"    l₂ < N ∧ "+
						"    fst(δ(l₁)) = fst(δ(N + M)) ∧ "+
						"    fst(δ(l₂)) = fst(δ(N + M)) ∧ "+
						"    &0 ≤ t ∧ "+
						"    t ≤ &1 ∧ "+
						"    (∀k:num. snd(δ(N + M), k) = (&1 - t) * snd(δ(l₁), k) + t * snd(δ(l₂), k))",
					By(extended.At(b.TermAs[Nat]("N + M")), bounds))
				lowered := b.Have(
					"l₁ and l₂ lie below N + M",
					"l₁ < N + M ∧ l₂ < N + M",
					ByArith(mix))
				listedAll := b.Have(
					"the first N + M + 1 pairs are listed",
					"∀l:num. l < N + M + 1 ⇒ fst(δ(l)) < C.arity ∧ snd(δ(l)) ∈ vec_plane",
					By(Normalized, oneMore, listed))
				tapped := b.Have(
					"the pair at N + M is a free tap of the tensor of the first N + M pairs",
					"site_nonzero(field_ring(K), cone_lettered(K, C, δ, N + M + 1)) ∧ "+
						"p(site_group(field_ring(K), "+
						"        cone_lettered(K, C, δ, N + M + 1), "+
						"        cone_rear_placement(C, δ, N + M + 1, z, r))) = "+
						"p(site_group(field_ring(K), "+
						"        cone_lettered(K, C, δ, N + M), "+
						"        cone_rear_placement(C, δ, N + M, z, r)))",
					By(
						functional,
						context,
						finiteLegs,
						listedAll,
						legsInPlane,
						upToM,
						lowered,
						mix,
						At(LetteredFreeTap, K, ν, p, C, δ, b.TermAs[Nat]("N + M"), l1, l2, z, r, t)))
				b.Show(
					"so the tensor of the first N + suc(M) pairs has it too",
					oneMore.Rw(),
					By(upToM, tapped))
			})
	}),
})}
