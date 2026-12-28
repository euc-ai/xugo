// word_legs_restriction.go — a family of words whose legs read, at the same
// sites and letter for letter, legs of a second family of words is a
// restriction of it under truncation.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionWordLegs — two families of words over an index set E:
// X(e) the word of the letters u(e) in the format L on m legs placed at the
// sites v, and Y(e) the word of the letters w(e) in the format N on n legs at
// the sites t, each format finite on its legs and the zero label beyond them.
// When ρ sends each of the m legs of the first to a leg of the second at the
// same site with the same letter, be it one of the n or a leg beyond them,
// the family X is a restriction of the family Y under truncation, on a finite
// set S holding the sites of the m legs and of the n: the Y(e) restrict to
// the X(e). Grouped at its sites, each family is the family of the basis
// tensors of its packed letters (index_placement.GroupWord), in a format
// finite at every site and trivial off S
// (index_placement.PackedFormatFinite); the packed letter of Y at an index of
// E determines that of X, since each of the m legs of X reads a leg of Y
// standing at the same site, so the basis tensors of Y restrict
// simultaneously to those of X (SimultaneousRestrictionWords), and words of
// finite formats are their own truncations (TruncationRestrictionFinite).
var TruncationRestrictionWordLegs = truncationRestrictionWordLegsThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionWordLegs",
	Key:  "prop_9cc1888e5dc6e6e1",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S:set(B). " +
			"∀E:set(D). " +
			"∀X Y:(D → site_tensor(A, num)). " +
			"∀L N:(num → set(num → num)). " +
			"∀u w:(D → num → num → num). " +
			"∀v t:(num → B). " +
			"∀ρ:(num → num). " +
			"∀m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"finite(S)",
			"image(v, {j:num | j < m}) ⊆ S",
			"image(t, {j:num | j < n}) ⊆ S",
			"∀j:num. j < m ⇒ finite(L(j))",
			"∀j:num. m ≤ j ⇒ L(j) = {λk:num. 0}",
			"∀j:num. j < n ⇒ finite(N(j))",
			"∀j:num. n ≤ j ⇒ N(j) = {λk:num. 0}",
			"∀e:D. ∀j:num. e ∈ E ⇒ u(e, j) ∈ L(j)",
			"∀e:D. ∀j:num. e ∈ E ⇒ w(e, j) ∈ N(j)",
			"∀j:num. j < m ⇒ t(ρ(j)) = v(j)",
			"∀e:D. ∀j:num. e ∈ E ∧ j < m ⇒ w(e, ρ(j)) = u(e, j)",
			"∀e:D. e ∈ E ⇒ X(e) = site_word(field_ring(K), L, u(e))",
			"∀e:D. e ∈ E ⇒ Y(e) = site_word(field_ring(K), N, w(e))",
		},
		Conclusion: "truncation_restriction(K, ν, S, E, X, v, Y, t)",
		Abbrev: Abbrev{
			// The packed labels of each format at a site, and the packed letters of each word there.
			{Name: "packsL", Text: "λs:B. " +
				"    {label_pack(y) | y | y ∈ indexed_functions({i:num | v(i) = s}, λi:num. λk:num. 0, L)}"},
			{Name: "packsN", Text: "λs:B. " +
				"    {label_pack(y) | y | y ∈ indexed_functions({i:num | t(i) = s}, λi:num. λk:num. 0, N)}"},
			{Name: "packU", Text: "λe:D. λs:B. label_pack(λi:num. COND(v(i) = s, u(e, i), λk:num. 0))"},
			{Name: "packW", Text: "λe:D. λs:B. label_pack(λi:num. COND(t(i) = s, w(e, i), λk:num. 0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A label, and a choice of one label at every leg.
		type label = Fun[Nat, Nat]
		type choice = Fun[Nat, label]

		// One family of words, the X(e) of the letters u(e) in the format L on m legs placed at the
		// sites v: its labels are finite on every leg, and grouped at its sites it is the family of
		// the words of its packed letters, in a packed format that is finite at every site, the zero
		// label off S, and holds the packed letters.
		groupedFamily := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀S:set(B). " +
				"∀E:set(D). " +
				"∀X:(D → site_tensor(A, num)). " +
				"∀L:(num → set(num → num)). " +
				"∀u:(D → num → num → num). " +
				"∀v:(num → B). " +
				"∀m:num.",
			Hypotheses: []string{
				"field_on(K)",
				"image(v, {j:num | j < m}) ⊆ S",
				"∀j:num. j < m ⇒ finite(L(j))",
				"∀j:num. m ≤ j ⇒ L(j) = {λk:num. 0}",
				"∀e:D. ∀j:num. e ∈ E ⇒ u(e, j) ∈ L(j)",
				"∀e:D. e ∈ E ⇒ X(e) = site_word(field_ring(K), L, u(e))",
			},
			Conclusion: "(∀e:D. ∀j:num. e ∈ E ⇒ finite(X(e).labels(j))) ∧ " +
				"(∀e:D. " +
				"    e ∈ E ⇒ " +
				"    site_group(field_ring(K), X(e), v) = site_word(field_ring(K), «packsL», «packU»(e))) ∧ " +
				"(∀s:B. finite(«packsL»(s))) ∧ " +
				"(∀s:B. s ∉ S ⇒ «packsL»(s) = {λk:num. 0}) ∧ " +
				"(∀e:D. ∀s:B. e ∈ E ⇒ «packU»(e, s) ∈ «packsL»(s))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			S *Expr[Set[B]],
			E *Expr[Set[D]],
			X *Arrow[D, SiteTensor[A, Nat]],
			L *Arrow[Nat, Set[Fun[Nat, Nat]]],
			u *Arrow2[D, Nat, Fun[Nat, Nat]],
			v *Arrow[Nat, B],
			m *Expr[Nat],
			sites, finiteOnLegs, zeroBeyond, letters, word Fact,
		) {
			ring := field.RingOn.Read(isField)
			legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
			offLegs := a.Have(
				"off the m legs the format is the zero label",
				"∀i:num. i ∉ {j:num | j < m} ⇒ L(i) = {λk:num. 0}",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					beyond := b.Assume()
					b.Show(
						"such a leg is m or more",
						ByArith(beyond, zeroBeyond.At(i)))
				}))
			finiteFormat := a.Have(
				"and the format is finite on every leg",
				"∀j:num. finite(L(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					beyond := b.Unless(
						b.TermAs[Bool]("j < m"),
						"one of the m legs has finitely many labels",
						Given(func(c *Argument, leg Fact) {
							c.Do(By(leg, finiteOnLegs.At(j)))
						}))
					single := b.Have(
						"a leg beyond them has the one zero label",
						"L(j) = {λk:num. 0}",
						ByArith(beyond, zeroBeyond.At(j)))
					b.Show(
						"and a singleton is finite",
						single.Rw(),
						By(finite_set.FiniteSing))
				}))
			labels := a.Have(
				"on the index set the format of the words is L, finite on every leg",
				"∀e:D. ∀j:num. e ∈ E ⇒ finite(X(e).labels(j))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					j := b.FixAs[Nat]("j")
					inE := b.Assume()
					isWord := b.Have(
						"X(e) is the word of u(e)",
						"X(e) = site_word(field_ring(K), L, u(e))",
						By(inE, word.At(e)))
					b.Show(
						"a word's format is the one it is written in",
						isWord.Rw(),
						By(finiteFormat.At(j), site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
				}))
			choices := a.Have(
				"at an index of E the letters are a choice of the format on the m legs",
				"∀e:D. e ∈ E ⇒ u(e) ∈ indexed_functions({j:num | j < m}, λi:num. λk:num. 0, L)",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inE := b.Assume()
					b.Show(
						"a label of the format on every leg, so the zero label off the m legs",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(inE, letters.At(e), offLegs))
				}))
			grouped := a.Have(
				"grouped at the legs' sites, each word is the word of its packed letters in the packed format",
				"∀e:D. e ∈ E ⇒ site_group(field_ring(K), X(e), v) = site_word(field_ring(K), «packsL», «packU»(e))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inE := b.Assume()
					b.Show(
						"grouping the word of a choice on finitely many legs packs the choice",
						By(
							inE,
							word.At(e),
							choices.At(e),
							finiteFormat,
							offLegs,
							index_placement.GroupWord.Read(ring).At(legs, L, b.TermAs[choice]("u(e)"), v),
							num_segment.FiniteBelowStrict.At(m)))
				}))
			packed := a.Conjuncts(
				GroupPremises(finiteOnLegs, zeroBeyond, sites, index_placement.PackedFormatFinite.At(L, v, S, m)),
				"the packed format is finite at every site",
				"and the zero label off S")
			lettersIn := a.Have(
				"at an index of E the packed letters lie in the packed format at every site",
				"∀e:D. ∀s:B. e ∈ E ⇒ «packU»(e, s) ∈ «packsL»(s)",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					b.FixAs[B]("s")
					inE := b.Assume()
					placed := b.Have(
						"the letters of u(e) on the legs standing at s are a choice of L there",
						"(λi:num. COND(v(i) = s, u(e, i), λk:num. 0)) ∈ "+
							"indexed_functions({i:num | v(i) = s}, λi:num. λk:num. 0, L)",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						By(inE, letters.At(e)))
					b.Show(
						"the pack of a choice is a packed label",
						BySets(placed))
				}))
			a.Show(
				"finite labels, the grouped words, and the packed format with the packed letters in it",
				By(labels, grouped, packed[0], packed[1], lettersIn))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			valuationOne Fact,
			S *Expr[Set[B]],
			finiteS Fact,
			E *Expr[Set[D]],
			X, Y *Arrow[D, SiteTensor[A, Nat]],
			L, N *Arrow[Nat, Set[Fun[Nat, Nat]]],
			u, w *Arrow2[D, Nat, Fun[Nat, Nat]],
			v, t *Arrow[Nat, B],
			ρ *Arrow[Nat, Nat],
			m, n *Expr[Nat],
			sitesV, sitesT, finiteL, zeroL, finiteN, zeroN, inL, inN, sameSite, sameLetter, wordX, wordY Fact,
		) {
			familyX := a.Conjuncts(
				GroupPremises(
					isField, sitesV, finiteL, zeroL, inL, wordX, At(groupedFamily, K, S, E, X, L, u, v, m)),
				"on the index set the labels of X are finite on every leg",
				"grouped at v, each X(e) is the word of its packed letters in the packed format of L",
				"the packed format of L is finite at every site",
				"and the zero label off S",
				"and at an index of E it holds the packed letters of X at every site")
			legsFiniteX, groupedX, packsFiniteL, packsZeroL, packedLettersX :=
				familyX[0], familyX[1], familyX[2], familyX[3], familyX[4]
			familyY := a.Conjuncts(
				GroupPremises(
					isField, sitesT, finiteN, zeroN, inN, wordY, At(groupedFamily, K, S, E, Y, N, w, t, n)),
				"on the index set the labels of Y are finite on every leg",
				"grouped at t, each Y(e) is the word of its packed letters in the packed format of N",
				"the packed format of N is finite at every site",
				"and the zero label off S",
				"and at an index of E it holds the packed letters of Y at every site")
			legsFiniteY, groupedY, packsFiniteN, packsZeroN, packedLettersY :=
				familyY[0], familyY[1], familyY[2], familyY[3], familyY[4]
			determines := a.Have(
				"at a site of S the packed letter of Y at an index of E determines that of X",
				Statement{
					Binders:    "∀e f:D. ∀s:B.",
					Hypotheses: []string{"e ∈ E", "f ∈ E", "s ∈ S", "«packW»(e, s) = «packW»(f, s)"},
					Conclusion: "«packU»(e, s) = «packU»(f, s)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					f := b.FixAs[D]("f")
					b.FixAs[B]("s")
					given := b.Conjuncts(
						b.Assume(),
						"e is an index of E",
						"and so is f",
						"s is a site of S",
						"the packed letters of Y at e and at f agree at s")
					eInE, fInE, agree := given[0], given[1], given[3]
					lettersW := b.Have(
						"on the legs standing at s the letters of w(e) and w(f) agree",
						"∀i:num. t(i) = s ⇒ w(e, i) = w(f, i)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							atS := c.Assume()
							c.Show(
								"read at the places of the leg i, the two packs agree",
								Funext(),
								Derive(func(d *Argument) {
									p := d.FixAs[Nat]("p")
									d.Show(
										"the place (i, p) of each pack",
										By(
											agree,
											atS,
											index_placement.LabelPackEval.At(
												d.TermAs[choice]("λi:num. COND(t(i) = s, w(e, i), λk:num. 0)"), i, p),
											index_placement.LabelPackEval.At(
												d.TermAs[choice]("λi:num. COND(t(i) = s, w(f, i), λk:num. 0)"), i, p)))
								}))
						}))
					lettersU := b.Have(
						"so do the letters of u(e) and u(f) on the legs standing at s",
						"∀i:num. v(i) = s ⇒ u(e, i) = u(f, i)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							atS := c.Assume()
							c.Cases(c.TermAs[Bool]("i < m"))
							c.When(
								"one of the m legs of X reads the leg ρ(i) of Y, which stands at the same site",
								func(d *Argument, leg Fact) {
									d.Show(
										"the letters of Y agree there",
										By(
											Normalized,
											leg,
											atS,
											eInE,
											fInE,
											sameSite.At(i),
											sameLetter.At(e, i),
											sameLetter.At(f, i),
											lettersW.At(ρ.Apply(i))))
								})
							c.Otherwise(
								"beyond the m legs both letters are zero",
								func(d *Argument, beyond Fact) {
									single := d.Have(
										"the format there is the one zero label",
										"L(i) = {λk:num. 0}",
										ByArith(beyond, zeroL.At(i)))
									d.Show(
										"and both letters are labels of the format",
										BySets(single, eInE, fInE, inL.At(e, i), inL.At(f, i)))
								})
						}))
					same := b.Have(
						"so the letters of u(e) and u(f) placed at s are one function of the legs",
						"(λi:num. COND(v(i) = s, u(e, i), λk:num. 0)) = (λi:num. COND(v(i) = s, u(f, i), λk:num. 0))",
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Show(
								"at a leg standing at s the letters agree, elsewhere both are zero",
								By(Normalized, lettersU.At(i)))
						}))
					b.Show(
						"and their packs are one",
						By(same))
				}))
			words := a.Have(
				"the words of the packed letters of Y restrict simultaneously to those of X",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    E, "+
					"    λe:D. site_word(field_ring(K), «packsL», «packU»(e)), "+
					"    λe:D. site_word(field_ring(K), «packsN», «packW»(e)))",
				By(
					isField,
					valuationOne,
					finiteS,
					packsFiniteN,
					packsFiniteL,
					packsZeroN,
					packsZeroL,
					packedLettersY,
					packedLettersX,
					determines,
					At(simultaneous_restriction.SimultaneousRestrictionWords,
						K,
						ν,
						S,
						E,
						a.TermAs[Fun[B, Set[label]]]("«packsN»"),
						a.TermAs[Fun[B, Set[label]]]("«packsL»"),
						a.TermAs[Fun2[D, B, label]]("«packW»"),
						a.TermAs[Fun2[D, B, label]]("«packU»"))))
			groupedWords := a.Have(
				"so the grouped words of Y restrict simultaneously to the grouped words of X",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    S, "+
					"    E, "+
					"    λe:D. site_group(field_ring(K), X(e), v), "+
					"    λe:D. site_group(field_ring(K), Y(e), t))",
				By(
					words,
					groupedX,
					groupedY,
					At(simultaneous_restriction.SimultaneousRestrictionOnIndexSet,
						K,
						ν,
						S,
						E,
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_word(field_ring(K), «packsL», «packU»(e))"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_word(field_ring(K), «packsN», «packW»(e))"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), X(e), v)"),
						a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), Y(e), t)"))))
			a.Show(
				"words of finite formats are their own truncations",
				By(legsFiniteX, legsFiniteY, groupedWords, At(TruncationRestrictionFinite, K, ν, S, E, X, Y, v, t)))
		})
	}),
})}
