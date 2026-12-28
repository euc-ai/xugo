// relabel.go — words whose legs all stand at one site, relabeled by one map of their choices,
// restrict to the relabeled words through truncations.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionRelabel — two families of words on finitely many legs, all standing at the
// one site b, the word of a choice v(e) of the labels L and the word of its image φ(v(e)) under one
// map φ of choices into the labels N: the second family restricts from the first through
// truncations. Grouped at b, a word is the word of its packed choice, so one map at b, whose matrix
// sends the pack of a choice to the pack of its image with the entries one and zero, carries each
// grouped word of the first family to the grouped word of the second; the matrix is integral as
// ν(one) is at most zero, and with finitely many labels on every leg a truncation is the word
// itself.
var TruncationRestrictionRelabel = truncationRestrictionRelabelThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionRelabel",
	Key:  "prop_23d0f0d8a3f9188a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀b:B. " +
			"∀x:(num → B). " +
			"∀m:num. " +
			"∀L N:(num → set(num → num)). " +
			"∀E:set(D). " +
			"∀v:(D → num → num → num). " +
			"∀φ:((num → num → num) → num → num → num). " +
			"∀X Y:(D → site_tensor(A, num)).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"∀j:num. x(j) = b",
			"∀j:num. finite(L(j))",
			"∀j:num. finite(N(j))",
			"∀j:num. m ≤ j ⇒ L(j) = {λk:num. 0}",
			"∀j:num. m ≤ j ⇒ N(j) = {λk:num. 0}",
			"∀e:D. ∀j:num. e ∈ E ⇒ v(e, j) ∈ L(j)",
			"∀e:D. ∀j:num. e ∈ E ⇒ φ(v(e), j) ∈ N(j)",
			"∀e:D. e ∈ E ⇒ Y(e) = site_word(field_ring(K), L, v(e))",
			"∀e:D. e ∈ E ⇒ X(e) = site_word(field_ring(K), N, φ(v(e)))",
		},
		Conclusion: "truncation_restriction(K, ν, {b}, E, X, x, Y, x)",
		Abbrev: Abbrev{
			// A choice of labels of the legs packed at the site s, the zero label at the legs placed
			// elsewhere; the labels a format P has when its legs are grouped at their sites; the map φ
			// read on packed choices; and the zero tensor of a format.
			{Name: "packed", Text: "λu:(num → num → num). λs:B. " +
				"    label_pack(λi:num. COND(x(i) = s, u(i), λk:num. 0))"},
			{Name: "grouped", Text: "λP:(num → set(num → num)). λt:B. " +
				"    {label_pack(y) | y | y ∈ indexed_functions({i:num | x(i) = t}, λi:num. λk:num. 0, P)}"},
			{Name: "relabel", Text: "λp:(num → num). label_pack(φ(λi j:num. p(num_pair(i, j))))"},
			{Name: "zeroOf", Text: "λP:(num → set(num → num)). " +
				"    site_tensor_of(P, λy:(num → num → num). K.zero)"},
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
		m *Expr[Nat],
		L, N *Arrow[Nat, Set[Fun[Nat, Nat]]],
		finiteL, finiteN, beyondL, beyondN Fact,
		E *Expr[Set[D]],
		v *Arrow[D, Op[Nat]],
		φ *Arrow[Op[Nat], Op[Nat]],
		labelsL, labelsN Fact,
		X, Y *Arrow[D, SiteTensor[A, Nat]],
		sourceWords, targetWords Fact,
	) {
		ring := field.RingOn.Read(isField)
		R := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		finiteLegs := num_segment.FiniteBelowStrict.At(m)
		outsideL := a.Have(
			"off the first m legs L carries the zero label alone",
			"∀i:num. i ∉ {j:num | j < m} ⇒ L(i) = {λk:num. 0}",
			ByArith(beyondL))
		outsideN := a.Have(
			"and so does N",
			"∀i:num. i ∉ {j:num | j < m} ⇒ N(i) = {λk:num. 0}",
			ByArith(beyondN))
		choiceL := a.Have(
			"each v(e) reads a label of L on every leg and the "+
				"zero label past the first m, so it is a choice of L",
			"∀e:D. e ∈ E ⇒ v(e) ∈ indexed_functions({j:num | j < m}, λj:num. λk:num. 0, L)",
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				c.Show(
					"leg by leg",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelsL.At(e), inE, outsideL))
			}))
		choiceN := a.Have(
			"and each φ(v(e)) is a choice of N",
			"∀e:D. e ∈ E ⇒ φ(v(e)) ∈ indexed_functions({j:num | j < m}, λj:num. λk:num. 0, N)",
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				c.Show(
					"leg by leg",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(labelsN.At(e), inE, outsideN))
			}))
		grouped := a.Have(
			"grouped at the sites, each word of the two families is the word of its packed choice",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_group(field_ring(K), Y(e), x) = " +
					"site_word(field_ring(K), «grouped»(L), «packed»(v(e))) ∧ " +
					"site_group(field_ring(K), X(e), x) = site_word(field_ring(K), «grouped»(N), «packed»(φ(v(e))))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				c.Show(
					"by the grouped word of a choice",
					By(
						sourceWords.At(e),
						targetWords.At(e),
						choiceL.At(e),
						choiceN.At(e),
						inE,
						outsideL,
						outsideN,
						finiteL,
						finiteN,
						finiteLegs,
						At(Read(index_placement.GroupWord, ring), legs, L, v.Apply(e), x),
						At(Read(index_placement.GroupWord, ring), legs, N, c.TermAs[Op[Nat]]("φ(v(e))"), x)))
			}))
		packedAt := a.Have(
			"all legs stand at b, so a packed choice is the packed word at b and the zero label elsewhere",
			"∀u:(num → num → num). «packed»(u, b) = label_pack(u) ∧ (∀t:B. t ≠ b ⇒ «packed»(u, t) = λk:num. 0)",
			By(oneSite, index_placement.LabelPackZero))
		unpacked := a.Have(
			"the relabeling reads a packed word as the word it packs",
			"∀u:(num → num → num). «relabel»(label_pack(u)) = label_pack(φ(u))",
			Derive(func(c *Argument) {
				c.FixAs[Op[Nat]]("u")
				back := c.Have(
					"unpacking a packed word gives it back",
					"(λi j:num. label_pack(u, num_pair(i, j))) = u",
					Funext(),
					By(index_placement.LabelPackEval))
				c.Show(
					"so the relabeling is φ under the packing",
					By(Normalized, back))
			}))
		labelsOff := a.Have(
			"off b no leg stands, so there both formats group to the zero label alone",
			"∀t:B. t ≠ b ⇒ «grouped»(L, t) = «grouped»(N, t)",
			Derive(func(c *Argument) {
				c.FixAs[B]("t")
				away := c.Assume()
				none := c.Have(
					"no leg stands at t",
					"{i:num | x(i) = t} = ∅",
					BySets(oneSite, away))
				c.Show(
					"so a choice there is the zero choice in either format",
					By(none, indexed_functions.IndexedFunctionsEmpty))
			}))
		finiteGrouped := a.Have(
			"a format with finitely many labels on finitely many legs groups to finitely many labels at b",
			Statement{
				Binders: "∀P:(num → set(num → num)).",
				Hypotheses: []string{
					"∀j:num. finite(P(j))",
					"∀i:num. i ∉ {j:num | j < m} ⇒ P(i) = {λk:num. 0}",
				},
				Conclusion: "finite(«grouped»(P, b))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("P")
				format := c.Assume()
				zeroOn := c.Have(
					"the zero tensor of the format is a tensor on the legs",
					"site_tensor_on(field_ring(K), {j:num | j < m}, «zeroOf»(P))",
					Simp(
						Fwd(site_tensor.SiteTensorOnDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					By(Normalized, format, finiteLegs, comm_ring.ZeroIn.Read(ring)))
				zero := c.TermAs[SiteTensor[A, Nat]]("«zeroOf»(P)")
				groupedOn := c.Have(
					"so its grouping is a tensor on the sites",
					"site_tensor_on(field_ring(K), "+
						"    image(x, {j:num | j < m}), "+
						"    site_group(field_ring(K), «zeroOf»(P), x))",
					By(zeroOn, index_placement.GroupOn.Read(ring).At(legs, zero, x)))
				labelsAt := c.Have(
					"whose labels at b are the grouped format",
					"site_group(field_ring(K), «zeroOf»(P), x).labels(b) = «grouped»(P, b)",
					By(index_placement.SiteGroupDef, site_tensor.SiteLabelsDef))
				c.Show(
					"a tensor on finitely many sites has finitely many labels at each",
					By(groupedOn, labelsAt, site_tensor.OnLabelsFinite))
			}))
		inGrouped := a.Have(
			"a packed choice of a format is a choice of the grouped format",
			Statement{
				Binders: "∀P:(num → set(num → num)). ∀u:(num → num → num). ∀t:B.",
				Hypotheses: []string{
					"∀i:num. i ∉ {j:num | j < m} ⇒ P(i) = {λk:num. 0}",
					"u ∈ indexed_functions({j:num | j < m}, λj:num. λk:num. 0, P)",
				},
				Conclusion: "«packed»(u, t) ∈ «grouped»(P, t)",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("P")
				c.FixAs[Op[Nat]]("u")
				t := c.FixAs[B]("t")
				given := c.Conjuncts(
					c.Assume(),
					"the format is trivial off the legs",
					"u is a choice of it")
				trivialOff, choiceU := given[0], given[1]
				choice := c.Simplified(choiceU, Fwd(indexed_functions.IndexedFunctionsDef))
				placed := c.Have(
					"u read at the legs standing at t is a choice of those legs",
					"(λi:num. COND(x(i) = t, u(i), λk:num. 0)) ∈ "+
						"indexed_functions({i:num | x(i) = t}, λi:num. λk:num. 0, P)",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(trivialOff, choice))
				labelsAt := c.Have(
					"the grouped format is the grouping of the zero tensor's labels",
					"site_group(field_ring(K), «zeroOf»(P), x).labels(t) = «grouped»(P, t)",
					By(index_placement.SiteGroupDef, site_tensor.SiteLabelsDef))
				c.Show(
					"so its pack is a label of the grouping at t",
					By(
						placed,
						labelsAt,
						site_tensor.SiteLabelsDef,
						At(
							index_placement.SiteGroupLabelPack,
							R,
							c.TermAs[SiteTensor[A, Nat]]("«zeroOf»(P)"),
							x,
							t,
							c.TermAs[Op[Nat]]("λi:num. COND(x(i) = t, u(i), λk:num. 0)"))))
			}))
		labelsEq := a.Have(
			"replacing the grouped labels of L at b by those of N gives the grouped format of N",
			"(λt:B. COND(t = b, «grouped»(N, b), «grouped»(L, t))) = «grouped»(N)",
			Funext(),
			Derive(func(c *Argument) {
				t := c.FixAs[B]("t")
				c.Fix()
				c.Cases(Equal(t, b))
				c.When(
					"at b the two read N",
					func(d *Argument, atB Fact) {
						d.Show(
							"by the definition of the replacement",
							atB.Rw(),
							Basic())
					})
				c.Otherwise(
					"away from b the two formats agree",
					func(d *Argument, away Fact) {
						d.Show(
							"as both are the zero label alone",
							By(away, labelsOff))
					})
			}))
		wordEq := a.Have(
			"relabeling a packed choice at b gives the packed image of the choice",
			"∀u:(num → num → num). "+
				"    (λt:B. COND(t = b, «relabel»(«packed»(u, b)), «packed»(u, t))) = «packed»(φ(u))",
			Derive(func(c *Argument) {
				c.FixAs[Op[Nat]]("u")
				c.Show(
					"site by site",
					Funext(),
					Derive(func(d *Argument) {
						t := d.FixAs[B]("t")
						d.Fix()
						d.Cases(Equal(t, b))
						d.When(
							"at b the relabeled pack is the pack of the image",
							func(e *Argument, atB Fact) {
								e.Show(
									"as the relabeling is φ under the packing",
									atB.Rw(),
									By(packedAt, unpacked))
							})
						d.Otherwise(
							"away from b both are the zero label",
							func(e *Argument, away Fact) {
								e.Show(
									"since no leg stands there",
									By(away, packedAt))
							})
					}))
			}))
		mapStep := a.Have(
			"one map at b carries each grouped word of the first family to that of the second",
			Statement{
				Binders:    "∀e:D.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "site_group(field_ring(K), X(e), x) = " +
					"site_map(field_ring(K), " +
					"    b, " +
					"    «grouped»(N, b), " +
					"    label_matrix(field_ring(K), «relabel»), " +
					"    site_group(field_ring(K), Y(e), x))",
			},
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				word := c.TermAs[Op[Nat]]("v(e)")
				finiteSource := c.Have(
					"the grouped labels of L at b are finitely many",
					"finite(«grouped»(L, b))",
					By(finiteGrouped, finiteL, outsideL))
				sourceLabels := c.Have(
					"the pack of v(e) is a choice of the grouped labels of L",
					"∀t:B. «packed»(v(e), t) ∈ «grouped»(L, t)",
					By(inGrouped, outsideL, choiceL.At(e), inE))
				relabeledAt := c.Have(
					"at b the relabeled pack of v(e) is the pack of its image",
					"«relabel»(«packed»(v(e), b)) = «packed»(φ(v(e)), b)",
					By(packedAt, unpacked))
				targetLabel := c.Have(
					"which is a grouped label of N",
					"«packed»(φ(v(e)), b) ∈ «grouped»(N, b)",
					By(inGrouped, outsideN, choiceN.At(e), inE))
				relabeledIn := c.Have(
					"so the relabeled pack lies in the grouped labels of N at b",
					"«relabel»(«packed»(v(e), b)) ∈ «grouped»(N, b)",
					By(relabeledAt, targetLabel))
				moved := c.Have(
					"the map at b carries the grouped word of v(e) to that of its image",
					"site_map(field_ring(K), "+
						"    b, "+
						"    «grouped»(N, b), "+
						"    label_matrix(field_ring(K), «relabel»), "+
						"    site_word(field_ring(K), «grouped»(L), «packed»(v(e)))) = "+
						"site_word(field_ring(K), «grouped»(N), «packed»(φ(v(e))))",
					By(
						finiteSource,
						sourceLabels,
						relabeledIn,
						labelsEq,
						wordEq.At(word),
						At(
							Read(site_tensor.WordMap, ring),
							c.TermAs[Fun[B, Set[Fun[Nat, Nat]]]]("«grouped»(L)"),
							c.TermAs[Fun2[B, Nat, Nat]]("«packed»(v(e))"),
							b,
							c.TermAs[Set[Fun[Nat, Nat]]]("«grouped»(N, b)"),
							c.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«relabel»"))))
				c.Show(
					"the two families grouped are these words",
					By(moved, grouped.At(e), inE))
			}))
		intoSite := a.Have(
			"the legs all stand at b",
			"image(x, {j:num | j < m}) ⊆ {b}",
			BySets(oneSite))
		sourceOn := a.Have(
			"each grouped word of the first family is a tensor at b",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), {b}, site_group(field_ring(K), Y(e), x))",
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				inE := c.Assume()
				wordOn := c.Have(
					"its word is a tensor on the legs",
					"site_tensor_on(field_ring(K), {j:num | j < m}, Y(e))",
					By(
						sourceWords.At(e),
						choiceL.At(e),
						inE,
						outsideL,
						finiteL,
						finiteLegs,
						site_tensor.SiteWordOn.Read(ring).At(legs, L, v.Apply(e))))
				grouping := c.TermAs[SiteTensor[A, B]]("site_group(field_ring(K), Y(e), x)")
				c.Show(
					"so its grouping is a tensor on the sites of the legs, which lie in {b}",
					By(
						wordOn,
						intoSite,
						index_placement.GroupOn.Read(ring).At(legs, Y.Apply(e), x),
						site_tensor.OnMono.At(
							R, c.TermAs[Set[B]]("image(x, {j:num | j < m})"), c.TermAs[Set[B]]("{b}"), grouping),
						finite_set.FiniteSing.At(b)))
			}))
		integralMatrix := a.Have(
			"the entries of the matrix, one and zero, lie in K and are integral",
			"∀p q:(num → num). "+
				"    label_matrix(field_ring(K), «relabel», p, q) ∈ K.carrier ∧ "+
				"    (label_matrix(field_ring(K), «relabel», p, q) = K.zero ∨ "+
				"        ν(label_matrix(field_ring(K), «relabel», p, q)) ≤ &0)",
			By(
				oneIntegral,
				site_tensor.LabelMatrixDef,
				comm_ring.OneIn.Read(ring),
				comm_ring.ZeroIn.Read(ring)))
		finiteTarget := a.Have(
			"the grouped labels of N at b are finitely many",
			"finite(«grouped»(N, b))",
			By(finiteGrouped, finiteN, outsideN))
		oneSiteSet := a.TermAs[Set[B]]("{b}")
		groupedY := a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), Y(e), x)")
		itself := a.Have(
			"the grouped first family restricts from itself",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    {b}, "+
				"    E, "+
				"    λe:D. site_group(field_ring(K), Y(e), x), "+
				"    λe:D. site_group(field_ring(K), Y(e), x))",
			By(
				sourceOn,
				At(simultaneous_restriction.SimultaneousRestrictionRefl, K, ν, oneSiteSet, E, groupedY, groupedY)))
		simultaneous := a.Have(
			"so the grouped second family restricts from the grouped first, by the one integral map at b",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    {b}, "+
				"    E, "+
				"    λe:D. site_group(field_ring(K), X(e), x), "+
				"    λe:D. site_group(field_ring(K), Y(e), x))",
			By(
				itself,
				finiteTarget,
				integralMatrix,
				mapStep,
				set_basic.InSing,
				At(
					simultaneous_restriction.SimultaneousRestrictionMap,
					K,
					ν,
					oneSiteSet,
					E,
					b,
					a.TermAs[Set[Fun[Nat, Nat]]]("«grouped»(N, b)"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("label_matrix(field_ring(K), «relabel»)"),
					a.TermAs[Fun[D, SiteTensor[A, B]]]("λe:D. site_group(field_ring(K), X(e), x)"),
					groupedY,
					groupedY)))
		finiteFormats := a.Have(
			"every word of the two families has finitely many labels on every leg",
			"∀e:D. ∀j:num. e ∈ E ⇒ finite(X(e).labels(j)) ∧ finite(Y(e).labels(j))",
			Derive(func(c *Argument) {
				e := c.FixAs[D]("e")
				j := c.FixAs[Nat]("j")
				inE := c.Assume()
				labels := c.Have(
					"a word carries its format",
					"site_word(field_ring(K), N, φ(v(e))).labels = N ∧ site_word(field_ring(K), L, v(e)).labels = L",
					By(site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
				c.Show(
					"and the formats are finite",
					By(Normalized, targetWords.At(e), sourceWords.At(e), inE, finiteL.At(j), finiteN.At(j), labels))
			}))
		a.Show(
			"with finitely many labels on every leg, restriction "+
				"through truncations is the simultaneous restriction",
			By(
				finiteFormats,
				simultaneous,
				TruncationRestrictionFinite.At(K, ν, a.TermAs[Set[B]]("{b}"), E, X, Y, x, x)))
	}),
})}
