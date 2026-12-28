// probe_tap.go — the tap at a site read off its definition; the tap is a
// probe, with its seed value and its length; and the tap of a group at the
// site of a leg occurs in a context whose leg carries the labels of the
// group's elements and reads the value there.

package cone_probe

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTapData — the tap probe at the site a on the group X with the port sector I, read off its
// definition: its context has the port for its one variable, with the carrier of X for alphabet and
// I for sector, and one leg, at a; and its body at an assignment is the word that carries on that
// leg the label of the port's letter.
var ProbeTapData = probeTapDataThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapData",
	Key:  "prop_eae90e6933e63315",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀a:(num → real).",
		Conclusion: "«tap».context.arity = 1 ∧ " +
			"(∀i:num. «tap».context.alphabet(i) = X.carrier) ∧ " +
			"(∀i:num. «tap».context.sector(i) = I) ∧ " +
			"«tap».context.legs = 1 ∧ " +
			"(∀j:num. «tap».context.site(j) = a) ∧ " +
			"(∀z:(num → num). " +
			"    «tap».context.body(z) = " +
			"    site_word(field_ring(K), «letters», λj:num. COND(j < 1, number_label(z(0)), λn:num. 0)))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "probe_tap(K, X, I, a)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		a *Arrow[Nat, Real],
	) {
		arg.Show(
			"the tap read off its definition",
			By(
				ProbeTapDef,
				ProbeContextDef,
				cone_translation.ConeLabelDef,
				cone_context.ConeArityDef,
				cone_context.ConeAlphabetDef,
				cone_context.ConeSectorDef,
				cone_context.ConeLegsDef,
				cone_context.ConeSiteDef,
				cone_context.ConeBodyDef))
	}),
})}

// tapWords holds what the tap at the site a on the group X reads off its definition, and the terms
// the relabelings of its words are cited at.
type tapWords struct {
	isGroup  group.GroupFact[on.Any] // X is a group
	identity Fact                    // the identity is a letter, so the alphabet is not empty
	// the tap reads its one variable on X, and its body at an assignment is the word of the letter
	data          Fact
	finiteLetters Fact // every leg carries finitely many labels
	beyondLetters Fact // past the first leg only the empty label
	letterOf      Fact // an assignment's letter is a letter of X
	// all of the tap's legs stand at a, its one leg carrying the word of the letter
	tapParts   Fact
	letterWord Fact // the word of a letter reads a label of every leg
	wordLabels Fact // so the word of an assignment reads a label of every leg
	wordLetter Fact // the word of an assignment shows its letter

	sites     *Expr[Set[Fun[Nat, Real]]]
	letters   *Expr[Fun[Nat, Set[Fun[Nat, Nat]]]]
	tapSites  *Expr[Fun[Nat, Fun[Nat, Real]]]
	assigned  *Expr[Set[Fun[Nat, Nat]]]
	words     *Expr[Fun[Fun[Nat, Nat], Op[Nat]]]
	untouched *Expr[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]
	one       *Expr[Nat]
}

// tapWordFacts reads the tap at a on the finite abelian group X off its definition: its one variable
// on X, its one leg at a, and its body at an assignment the word of the assignment's letter.
func tapWordFacts(arg *Argument, abelian, finiteGroup Fact) tapWords {
	isGroup := abelian_group.GroupOn.Read(abelian)
	identity := arg.Have(
		"the identity is a letter, so the alphabet is not empty",
		"X.one ∈ X.carrier ∧ X.carrier ≠ ∅",
		BySets(isGroup, group.OneIn.Read(isGroup)))
	data := arg.Have(
		"the tap reads its one variable on X, and its body at an assignment is the word of the letter",
		"«tap».context = «label» ∧ "+
			"«tap».group = (λi:num. X) ∧ "+
			"«label».arity = 1 ∧ "+
			"«label».alphabet = (λi:num. X.carrier) ∧ "+
			"«label».sector = (λi:num. I) ∧ "+
			"«label».legs = 1 ∧ "+
			"«label».site = (λj:num. a) ∧ "+
			"(∀z:(num → num). «label».body(z) = site_word(field_ring(K), «letters», «word»(z)))",
		By(ProbeTapDef, cone_translation.ConeLabelDef))
	image := arg.Have(
		"the labels of the letters are the image of the alphabet",
		"{number_label(c) | c | c ∈ X.carrier} = image(λc:num. number_label(c), X.carrier)",
		BySets())
	finiteLetters := arg.Have(
		"every leg carries finitely many labels",
		"∀j:num. finite(«letters»(j))",
		By(
			finiteGroup,
			image,
			finite_set.FiniteImage.At(
				arg.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λc:num. number_label(c)"), arg.TermAs[Set[Nat]]("X.carrier")),
			finite_set.FiniteSing.At(arg.TermAs[Fun[Nat, Nat]]("λn:num. 0"))))
	beyondLetters := arg.Have(
		"past the first leg only the empty label",
		"∀j:num. 1 ≤ j ⇒ «letters»(j) = {λn:num. 0}",
		ByArith())
	assignments := arg.Have(
		"the assignments give the one variable a letter",
		"cone_assignments(«label») = indexed_functions({i:num | i < 1}, λi:num. 0, λi:num. X.carrier)",
		Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(cone_translation.ConeLabelDef)),
		Refl())
	letterOf := arg.Have(
		"an assignment's letter is a letter of X",
		"∀e:(num → num). e ∈ cone_assignments(«tap».context) ⇒ e(0) ∈ X.carrier",
		By(
			assignments,
			data,
			At(
				indexed_functions.IndexedFunctionsCoordinate,
				arg.TermAs[Set[Nat]]("{i:num | i < 1}"),
				arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
				arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. X.carrier"),
				arg.TermAs[Nat]("0"))))
	tapParts := arg.Have(
		"all of the tap's legs stand at a, its one leg carrying the word of the letter",
		"(∀j:num. «tap».context.site(j) = a) ∧ "+
			"(∀e:(num → num). «tap».context.body(e) = site_word(field_ring(K), «letters», «word»(e))) ∧ "+
			"«tap».context.legs = 1",
		By(data))
	letterWord := arg.Have(
		"the word of a letter reads a label of every leg",
		"∀c:num. c ∈ X.carrier ⇒ ∀j:num. COND(j < 1, number_label(c), λn:num. 0) ∈ «letters»(j)",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("c")
			letter := b.Assume()
			b.FixAs[Nat]("j")
			labelled := b.Have(
				"the label of the letter is a label of the first leg",
				"number_label(c) ∈ {number_label(c₁) | c₁ | c₁ ∈ X.carrier}",
				BySets(letter))
			b.Cases(b.Term("j < 1"))
			b.When(
				"the first leg carries the letter's label",
				func(c *Argument, first Fact) {
					c.Show(
						"so the word reads a label there",
						ByArith(first, labelled))
				})
			b.Otherwise(
				"a later leg carries the empty label alone",
				func(c *Argument, later Fact) {
					c.Show(
						"which the word reads there",
						BySets(later))
				})
		}))
	wordLabels := arg.Have(
		"so the word of an assignment reads a label of every leg",
		"∀e:(num → num). ∀j:num. e ∈ cone_assignments(«tap».context) ⇒ «word»(e, j) ∈ «letters»(j)",
		Derive(func(b *Argument) {
			e := b.FixAs[Fun[Nat, Nat]]("e")
			j := b.FixAs[Nat]("j")
			assignment := b.Assume()
			b.Show(
				"at its letter",
				By(letterOf.At(e), assignment, letterWord.At(b.TermAs[Nat]("e(0)"), j)))
		}))
	wordLetter := arg.Have(
		"the word of an assignment shows its letter",
		"∀e:(num → num). «word»(e, 0, 0) = e(0)",
		Simp(Fwd(site_tensor.NumberLabelDef)),
		ByArith())
	letters := arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«letters»")
	tapSites := arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("«tap».context.site")
	assigned := arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«tap».context)")
	words := arg.TermAs[Fun[Fun[Nat, Nat], Op[Nat]]]("«word»")
	untouched := arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
		"λz:(num → num). «tap».context.body(z)")
	one := arg.TermAs[Nat]("1")
	return tapWords{
		isGroup:       isGroup,
		identity:      identity,
		data:          data,
		finiteLetters: finiteLetters,
		beyondLetters: beyondLetters,
		letterOf:      letterOf,
		tapParts:      tapParts,
		letterWord:    letterWord,
		wordLabels:    wordLabels,
		wordLetter:    wordLetter,
		sites:         arg.TermAs[Set[Fun[Nat, Real]]]("{a}"),
		letters:       letters,
		tapSites:      tapSites,
		assigned:      assigned,
		words:         words,
		untouched:     untouched,
		one:           one,
	}
}

// tapField holds what the relabelings of a tap's words read of the valued field and of the site.
type tapField[Car on.Carrier] struct {
	isField     field.FieldFact[Car]        // K is a field
	ring        comm_ring.CommRingFact[Car] // and so a ring
	oneIntegral Fact                        // ν vanishes at one, so one is integral
	siteInPlane Fact                        // the one site lies in the plane
}

// tapFieldFacts reads the field, its ring and the integrality of one off the valuation, and puts the
// one site in the plane.
func tapFieldFacts[Car on.Carrier](
	arg *Argument,
	valuation ultrametric_log_abs.UltrametricLogAbsFact[Car],
	inPlane Fact,
) tapField[Car] {
	isField := ultrametric_log_abs.LogAbsField.Read(valuation)
	oneIntegral := arg.Have(
		"ν vanishes at one, so one is integral",
		"ν(K.one) ≤ &0",
		ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
	siteInPlane := arg.Have(
		"the one site lies in the plane",
		"{a} ⊆ vec_plane",
		BySets(inPlane))
	return tapField[Car]{
		isField:     isField,
		ring:        field.RingOn.Read(isField),
		oneIntegral: oneIntegral,
		siteInPlane: siteInPlane,
	}
}

// ProbeTapOn — the tap at a site is a probe on any finite abelian group with any port sector, of seed
// value zero and of length the width of the site in the sector times the logarithm of the group's
// order. The body of the tap at a letter is the word of that letter on its one leg, so shift, sign
// and shear each relabel the words by one map of their choices, all legs standing at the site, and
// a relabeling is an integral restriction through truncations (TruncationRestrictionRelabel). The
// seeds fix the letter at the identity: a context (ProbeSeedsContext) with no variable, whose value
// is p at its one grouped word, which restricts to and from the unit by relabelings, so p there is p
// at the unit, zero. The length is then the value of the tap's context (ConeLabelValue).
var ProbeTapOn = probeTapOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapOn",
	Key:  "prop_5792a27b2815d525",
	Reading: "The tap at a site is a probe on any finite abelian group with " +
		"any port sector. Its seed value is zero and its length is the width of " +
		"the site in the sector times the logarithm of the group's order.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
			"a ∈ vec_plane",
		},
		Conclusion: "probe_on(K, ν, X, I, probe_tap(K, X, I, a)) ∧ " +
			"probe_seed_value(K, p, probe_tap(K, X, I, a)) = &0 ∧ " +
			"probe_length(K, p, probe_tap(K, X, I, a)) = sector_width(I, {a}) * log(&card(X.carrier))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "probe_tap(K, X, I, a)"},
			{Name: "label", Text: "cone_label(K, X.carrier, I, 1, λj:num. a)"},
			{Name: "word", Text: "λz:(num → num). λj:num. COND(j < 1, number_label(z(0)), λn:num. 0)"},
			{Name: "pairWord", Text: "λz w:(num → num). λj:num. COND(j < 1, «word»(z, j), «word»(w, j - 1))"},
			{Name: "shear", Text: "λu:(num → num → num). λj:num. " +
				"    COND(j < 1, u(j), «word»(λi:num. X.mul(u(1, 0), u(0, 0)), j - 1))"},
			{Name: "seeds", Text: "probe_seeds(probe_tap(K, X, I, a))"},
			{Name: "seedWord", Text: "site_word(field_ring(K), «letters», «word»(λi:num. X.one))"},
			{Name: "unitWord", Text: "site_word(field_ring(K), λj:num. {λk:num. 0}, λj:num. λk:num. 0)"},
			{Name: "seedTerm", Text: "site_group(field_ring(K), «seedWord», λj:num. a)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Shifting by an assignment d relabels each letter z as z·d, on the one site a.
		shift := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀a:(num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"a ∈ vec_plane",
			},
			Conclusion: "∀d:(num → num). " +
				"    d ∈ cone_assignments(«tap».context) ⇒ " +
				"    ∃S:set(num → real). " +
				"        S ⊆ vec_plane ∧ " +
				"        cone_symmetry(K, ν, S, «tap».context, λz:(num → num). probe_add(«tap», z, d))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a *Arrow[Nat, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			abelian, finiteGroup, inPlane Fact,
		) {
			t := tapWordFacts(arg, abelian, finiteGroup)
			k := tapFieldFacts(arg, valuation, inPlane)
			arg.FixAs[Fun[Nat, Nat]]("d")
			inAssignments := arg.Assume()
			arg.Take(t.sites)
			shiftLetter := arg.Have(
				"d's letter is a letter, and so is each shifted letter",
				"d(0) ∈ X.carrier ∧ "+
					"(∀e:(num → num). e ∈ cone_assignments(«tap».context) ⇒ X.mul(e(0), d(0)) ∈ X.carrier)",
				By(inAssignments, t.letterOf, group.MulIn.Read(t.isGroup)))
			shifted := arg.Have(
				"the body at a shifted assignment is the word of the shifted letter",
				"∀e:(num → num). "+
					"    «tap».context.body(probe_add(«tap», e, d)) = "+
					"    site_word(field_ring(K), "+
					"        «letters», "+
					"        (λu:(num → num → num). λj:num. "+
					"            COND(j < 1, number_label(X.mul(u(0, 0), d(0))), λn:num. 0))(«word»(e)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("e")
					b.Show(
						"by the sum of assignments and the tap's body",
						Simp(
							Fwd(ProbeAddDef),
							Fwd(ProbeTapDef),
							Fwd(cone_translation.ConeLabelDef),
							Fwd(site_tensor.NumberLabelDef)),
						ByArith())
				}))
			shiftedLabels := arg.Have(
				"the shifted word reads a label of every leg",
				Statement{
					Binders:    "∀e:(num → num). ∀j:num.",
					Hypotheses: []string{"e ∈ cone_assignments(«tap».context)"},
					Conclusion: "(λu:(num → num → num). λj:num. " +
						"    COND(j < 1, number_label(X.mul(u(0, 0), d(0))), λn:num. 0))(«word»(e), j) ∈ " +
						"«letters»(j)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[Fun[Nat, Nat]]("e")
					j := b.FixAs[Nat]("j")
					assignment := b.Assume()
					b.Show(
						"at the shifted letter",
						By(
							t.wordLetter.At(e),
							shiftLetter,
							assignment,
							t.letterWord.At(b.TermAs[Nat]("X.mul(e(0), d(0))"), j)))
				}))
			arg.Show(
				"one site, and the shift is a relabeling of the words",
				Simp(Fwd(cone_restriction.ConeSymmetryDef)),
				By(
					k.siteInPlane,
					k.isField,
					k.oneIntegral,
					t.tapParts,
					t.finiteLetters,
					t.beyondLetters,
					t.wordLabels,
					shiftedLabels,
					shifted,
					At(
						truncation_restriction.TruncationRestrictionRelabel,
						K, ν, a, t.tapSites, t.one, t.letters, t.letters, t.assigned, t.words,
						arg.TermAs[Fun[Op[Nat], Op[Nat]]](
							"λu:(num → num → num). λj:num. COND(j < 1, number_label(X.mul(u(0, 0), d(0))), λn:num. 0)"),
						arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λz:(num → num). «tap».context.body(probe_add(«tap», z, d))"),
						t.untouched)))
		})
		// The sign relabels each letter z as its inverse.
		sign := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀a:(num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"a ∈ vec_plane",
			},
			Conclusion: "∃S:set(num → real). " +
				"    S ⊆ vec_plane ∧ cone_symmetry(K, ν, S, «tap».context, λz:(num → num). probe_neg(«tap», z))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a *Arrow[Nat, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			abelian, finiteGroup, inPlane Fact,
		) {
			t := tapWordFacts(arg, abelian, finiteGroup)
			k := tapFieldFacts(arg, valuation, inPlane)
			arg.Take(t.sites)
			inverted := arg.Have(
				"the body at the opposite assignment is the word of the inverse letter",
				"∀e:(num → num). "+
					"    «tap».context.body(probe_neg(«tap», e)) = "+
					"    site_word(field_ring(K), "+
					"        «letters», "+
					"        (λu:(num → num → num). λj:num. COND(j < 1, number_label(X.inv(u(0, 0))), λn:num. 0))( "+
					"            «word»(e)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("e")
					b.Show(
						"by the opposite of assignments and the tap's body",
						Simp(
							Fwd(ProbeNegDef),
							Fwd(ProbeTapDef),
							Fwd(cone_translation.ConeLabelDef),
							Fwd(site_tensor.NumberLabelDef)),
						ByArith())
				}))
			invertedLabels := arg.Have(
				"the inverted word reads a label of every leg",
				Statement{
					Binders:    "∀e:(num → num). ∀j:num.",
					Hypotheses: []string{"e ∈ cone_assignments(«tap».context)"},
					Conclusion: "(λu:(num → num → num). λj:num. " +
						"    COND(j < 1, number_label(X.inv(u(0, 0))), λn:num. 0))(«word»(e), j) ∈ " +
						"«letters»(j)",
				},
				Derive(func(b *Argument) {
					e := b.FixAs[Fun[Nat, Nat]]("e")
					j := b.FixAs[Nat]("j")
					assignment := b.Assume()
					inverse := b.Have(
						"the inverse letter is a letter",
						"X.inv(e(0)) ∈ X.carrier",
						By(t.letterOf.At(e), assignment, group.InvIn.Read(t.isGroup)))
					b.Show(
						"at the inverse letter",
						By(t.wordLetter.At(e), inverse, t.letterWord.At(b.TermAs[Nat]("X.inv(e(0))"), j)))
				}))
			arg.Show(
				"one site, and the sign is a relabeling of the words",
				Simp(Fwd(cone_restriction.ConeSymmetryDef)),
				By(
					k.siteInPlane,
					k.isField,
					k.oneIntegral,
					t.tapParts,
					t.finiteLetters,
					t.beyondLetters,
					t.wordLabels,
					invertedLabels,
					inverted,
					At(
						truncation_restriction.TruncationRestrictionRelabel,
						K, ν, a, t.tapSites, t.one, t.letters, t.letters, t.assigned, t.words,
						arg.TermAs[Fun[Op[Nat], Op[Nat]]](
							"λu:(num → num → num). λj:num. COND(j < 1, number_label(X.inv(u(0, 0))), λn:num. 0)"),
						arg.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
							"λz:(num → num). «tap».context.body(probe_neg(«tap», z))"),
						t.untouched)))
		})
		// The shear relabels the second letter of a pair of words as its product with the first.
		shear := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀a:(num → real).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"a ∈ vec_plane",
			},
			Conclusion: "∃S:set(num → real). " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        {w:prod(num → num, num → num) | " +
				"            fst(w) ∈ cone_assignments(«tap».context) ∧ " +
				"            snd(w) ∈ cone_assignments(«tap».context)}, " +
				"        λw:prod(num → num, num → num). " +
				"            site_juxtapose(field_ring(K), " +
				"                «tap».context.legs, " +
				"                «tap».context.body(fst(w)), " +
				"                «tap».context.body(probe_add(«tap», snd(w), fst(w)))), " +
				"        λj:num. " +
				"            COND(j < «tap».context.legs, " +
				"                «tap».context.site(j), " +
				"                «tap».context.site(j - «tap».context.legs)), " +
				"        λw:prod(num → num, num → num). " +
				"            site_juxtapose(field_ring(K), " +
				"                «tap».context.legs, " +
				"                «tap».context.body(fst(w)), " +
				"                «tap».context.body(snd(w))), " +
				"        λj:num. " +
				"            COND(j < «tap».context.legs, " +
				"                «tap».context.site(j), " +
				"                «tap».context.site(j - «tap».context.legs)))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a *Arrow[Nat, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			abelian, finiteGroup, inPlane Fact,
		) {
			t := tapWordFacts(arg, abelian, finiteGroup)
			k := tapFieldFacts(arg, valuation, inPlane)
			beyondWord := arg.Have(
				"past the first leg a word reads the empty label",
				"∀z:(num → num). ∀j:num. 1 ≤ j ⇒ «word»(z, j) = (λk:num. 0)",
				ByArith())
			juxtaposed := arg.Have(
				"two bodies side by side are the word of the two letters on two legs",
				"∀u v:(num → num). "+
					"    site_juxtapose(field_ring(K), "+
					"        «tap».context.legs, "+
					"        «tap».context.body(u), "+
					"        «tap».context.body(v)) = "+
					"    site_word(field_ring(K), «pairLetters», «pairWord»(u, v))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("u")
					b.FixAs[Fun[Nat, Nat]]("v")
					b.Show(
						"by the words side by side",
						By(
							t.tapParts,
							beyondWord,
							At(Read(tensor_family.SiteJuxtaposeWords, k.ring), t.one, t.letters, t.letters,
								b.TermAs[Op[Nat]]("«word»(u)"), b.TermAs[Op[Nat]]("«word»(v)"))))
				}))
			sheared := arg.Have(
				"shearing the pair (z, z') to (z, z'·z) is one map of the pair words",
				"∀w:prod(num → num, num → num). "+
					"    «pairWord»(fst(w), probe_add(«tap», snd(w), fst(w))) = «shear»(«pairWord»(fst(w), snd(w)))",
				Derive(func(b *Argument) {
					b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
					b.Show(
						"leg by leg",
						Funext(),
						Simp(
							Fwd(ProbeAddDef),
							Fwd(ProbeTapDef),
							Fwd(cone_translation.ConeLabelDef),
							Fwd(site_tensor.NumberLabelDef)),
						ByArith())
				}))
			pairLabels := arg.Have(
				"a pair word of two letters reads a label of every leg",
				Statement{
					Binders:    "∀u v:(num → num).",
					Hypotheses: []string{"u(0) ∈ X.carrier ∧ v(0) ∈ X.carrier"},
					Conclusion: "∀j:num. «pairWord»(u, v, j) ∈ «pairLetters»(j)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("u")
					b.FixAs[Fun[Nat, Nat]]("v")
					both := b.Assume()
					j := b.FixAs[Nat]("j")
					b.Cases(b.Term("j < 1"))
					b.When(
						"the first leg reads the first letter",
						func(c *Argument, first Fact) {
							c.Show(
								"a label of the first leg",
								By(first, both, t.letterWord.At(c.TermAs[Nat]("u(0)"), j)))
						})
					b.Otherwise(
						"a later leg j reads the second word at j - 1",
						func(c *Argument, later Fact) {
							c.Show(
								"a label of that leg",
								By(later, both, t.letterWord.At(c.TermAs[Nat]("v(0)"), c.TermAs[Nat]("j - 1"))))
						})
				}))
			finitePairs := arg.Have(
				"the pair letters are finitely many on every leg",
				"∀j:num. finite(«pairLetters»(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Show(
						"as the letters are",
						By(t.finiteLetters.At(j), t.finiteLetters.At(b.TermAs[Nat]("j - 1"))))
				}))
			beyondPairs := arg.Have(
				"past two legs only the empty label",
				"∀j:num. 2 ≤ j ⇒ «pairLetters»(j) = {λn:num. 0}",
				ByArith())
			pairs := arg.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]](
				"{w:prod(num → num, num → num) | " +
					"    fst(w) ∈ cone_assignments(«tap».context) ∧ snd(w) ∈ cone_assignments(«tap».context)}")
			pairLetters := arg.Have(
				"a pair of assignments carries letters, and so does the sheared second one",
				Statement{
					Binders: "∀w:prod(num → num, num → num).",
					Hypotheses: []string{
						"w ∈ " +
							"{w:prod(num → num, num → num) | " +
							"    fst(w) ∈ cone_assignments(«tap».context) ∧ snd(w) ∈ cone_assignments(«tap».context)}",
					},
					Conclusion: "fst(w)(0) ∈ X.carrier ∧ " +
						"snd(w)(0) ∈ X.carrier ∧ " +
						"probe_add(«tap», snd(w), fst(w))(0) ∈ X.carrier",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
					paired := b.Assume()
					b.Show(
						"by the group's product",
						Simp(Fwd(ProbeAddDef), Fwd(ProbeTapDef), Fwd(cone_translation.ConeLabelDef)),
						By(paired, t.letterOf, group.MulIn.Read(t.isGroup)))
				}))
			pairWords := arg.Have(
				"so the pair word and the sheared pair word read labels of every leg",
				Statement{
					Binders: "∀w:prod(num → num, num → num). ∀j:num.",
					Hypotheses: []string{
						"w ∈ " +
							"{w:prod(num → num, num → num) | " +
							"    fst(w) ∈ cone_assignments(«tap».context) ∧ snd(w) ∈ cone_assignments(«tap».context)}",
					},
					Conclusion: "«pairWord»(fst(w), snd(w), j) ∈ «pairLetters»(j) ∧ " +
						"«shear»(«pairWord»(fst(w), snd(w)), j) ∈ «pairLetters»(j)",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
					j := b.FixAs[Nat]("j")
					paired := b.Assume()
					first := b.TermAs[Fun[Nat, Nat]]("fst(w)")
					b.Show(
						"at the letters of the pair and of the sheared pair",
						By(
							pairLetters.At(w),
							paired,
							pairLabels.At(first, b.TermAs[Fun[Nat, Nat]]("snd(w)"), j),
							pairLabels.At(first, b.TermAs[Fun[Nat, Nat]]("probe_add(«tap», snd(w), fst(w))"), j),
							sheared.At(w)))
				}))
			shearedBodies := arg.Have(
				"the sheared bodies side by side are the word of the sheared pair word",
				"∀w:prod(num → num, num → num). "+
					"    site_juxtapose(field_ring(K), "+
					"        «tap».context.legs, "+
					"        «tap».context.body(fst(w)), "+
					"        «tap».context.body(probe_add(«tap», snd(w), fst(w)))) = "+
					"    site_word(field_ring(K), «pairLetters», «shear»(«pairWord»(fst(w), snd(w))))",
				By(juxtaposed, sheared))
			pairSites := arg.Have(
				"two legs side by side stand at a",
				"∀j:num. "+
					"    COND(j < «tap».context.legs, "+
					"        «tap».context.site(j), "+
					"        «tap».context.site(j - «tap».context.legs)) = "+
					"    a",
				By(t.tapParts))
			arg.Take(t.sites)
			pairLegs := arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«pairLetters»")
			arg.Show(
				"one site, and the shear is a relabeling of the pair words",
				By(
					k.siteInPlane,
					k.isField,
					k.oneIntegral,
					pairSites,
					finitePairs,
					beyondPairs,
					pairWords,
					juxtaposed,
					shearedBodies,
					At(
						truncation_restriction.TruncationRestrictionRelabel,
						K, ν, a,
						arg.TermAs[Fun[Nat, Fun[Nat, Real]]](
							"λj:num. "+
								"    COND(j < «tap».context.legs, "+
								"        «tap».context.site(j), "+
								"        «tap».context.site(j - «tap».context.legs))"),
						arg.TermAs[Nat]("2"),
						pairLegs, pairLegs, pairs,
						arg.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Op[Nat]]](
							"λw:prod(num → num, num → num). «pairWord»(fst(w), snd(w))"),
						arg.TermAs[Fun[Op[Nat], Op[Nat]]]("«shear»"),
						arg.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
							"λw:prod(num → num, num → num). "+
								"    site_juxtapose(field_ring(K), "+
								"        «tap».context.legs, "+
								"        «tap».context.body(fst(w)), "+
								"        «tap».context.body(probe_add(«tap», snd(w), fst(w))))"),
						arg.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
							"λw:prod(num → num, num → num). "+
								"    site_juxtapose(field_ring(K), "+
								"        «tap».context.legs, "+
								"        «tap».context.body(fst(w)), "+
								"        «tap».context.body(snd(w)))"))))
		})
		// The seeds of the tap fix the letter at the identity: a context with no variable, whose value is p
		// at its one grouped word, and that word and the unit restrict to each other by relabelings.
		seedsZero := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀X:group_ops(num). " +
				"∀I:prod(real, real). " +
				"∀a:(num → real).",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"abelian_group_on(X)",
				"finite(X.carrier)",
				"a ∈ vec_plane",
				"probe_on(K, ν, X, I, «tap»)",
			},
			Conclusion: "probe_seed_value(K, p, «tap») = &0",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a *Arrow[Nat, Real],
			functional, abelian, finiteGroup, inPlane, probeOn Fact,
		) {
			t := tapWordFacts(arg, abelian, finiteGroup)
			k := tapFieldFacts(arg, tensor_functional.TensorFunctionalValuation.Read(functional), inPlane)
			noSeed := arg.Have(
				"no number lies below 1 - 1",
				"∀i:num. ¬(i < 1 - 1)",
				ByArith())
			noVariable := arg.Have(
				"so the seeds have no variable to index",
				"{i:num | i < 1 - 1} = ∅",
				BySets(noSeed))
			seedData := arg.Have(
				"the seeds fix the letter at the identity: no variable, one leg at a, and the word of the identity",
				"«seeds».arity = 0 ∧ "+
					"«seeds».legs = 1 ∧ "+
					"«seeds».site = (λj:num. a) ∧ "+
					"(∀y:(num → num). «seeds».body(y) = «seedWord») ∧ "+
					"cone_assignments(«seeds») = {λi:num. 0}",
				Simp(
					Fwd(ProbeSeedsDef),
					Fwd(ProbeTapDef),
					Fwd(cone_translation.ConeLabelDef),
					Fwd(cone_context.ConeAssignmentsDef)),
				ByArith(noVariable, indexed_functions.IndexedFunctionsEmpty))
			identityLabel := arg.Have(
				"the identity's label is a label of the first leg",
				"number_label(X.one) ∈ {number_label(c) | c | c ∈ X.carrier}",
				BySets(t.identity))
			seedChoice := arg.Have(
				"the word of the identity is a choice of the letters",
				"«word»(λi:num. X.one) ∈ indexed_functions({j:num | j < 1}, λj:num. λk:num. 0, «letters»)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				By(identityLabel))
			seedWordOn := arg.Have(
				"the seed word is a nonzero tensor on the one leg",
				"site_tensor_on(field_ring(K), {j:num | j < 1}, «seedWord») ∧ "+
					"site_nonzero(field_ring(K), «seedWord»)",
				ByArith(
					seedChoice,
					t.finiteLetters,
					t.beyondLetters,
					num_segment.FiniteBelowStrict.At(t.one),
					site_tensor.SiteWordOn.Read(k.ring).At(
						arg.TermAs[Set[Nat]]("{j:num | j < 1}"), t.letters, arg.TermAs[Op[Nat]]("«word»(λi:num. X.one)")),
					site_tensor.SiteWordDef,
					site_tensor.SiteCoeffDef,
					site_tensor.SiteNonzeroDef,
					field.OneNotZeroOn.Read(k.isField)))
			seedWordParts := arg.Conjuncts(
				seedWordOn,
				"the seed word is a tensor on the leg",
				"and nonzero")
			seedsContext := arg.Have(
				"the seeds of a probe are a context",
				"cone_context_on(K, ν, «seeds»)",
				By(probeOn, ProbeSeedsContext))
			seedValue := arg.Have(
				"with no variable and finite legs the seeds' value is p at their one grouped word",
				"cone_value(K, p, «seeds») = p(«seedTerm»)",
				By(
					functional,
					seedsContext,
					seedData,
					t.finiteLetters,
					cone_value.ConeValueNoVariables.At(K, ν, p, arg.TermAs[ConeContext[A]]("«seeds»")),
					cone_context.ConeTermDef,
					site_tensor.SiteWordDef,
					site_tensor.SiteLabelsDef))
			trivialLegs := arg.Have(
				"the unit word's legs carry the empty label alone, and the seed word reads letters",
				"(∀j:num. finite({λk:num. 0})) ∧ "+
					"(∀j:num. 1 ≤ j ⇒ {λk:num. 0} = {λk:num. 0}) ∧ "+
					"(∀e:num. ∀j:num. e ∈ {0} ⇒ (λk:num. 0) ∈ {λk:num. 0}) ∧ "+
					"(∀e:num. ∀j:num. e ∈ {0} ⇒ COND(j < 1, number_label(X.one), λn:num. 0) ∈ «letters»(j))",
				By(
					t.identity,
					t.letterWord,
					finite_set.FiniteSing.At(arg.TermAs[Fun[Nat, Nat]]("λk:num. 0")),
					set_basic.InSing))
			atSite := arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. a")
			trivial := arg.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("λj:num. {λk:num. 0}")
			zeroIndex := arg.TermAs[Set[Nat]]("{0}")
			seedUp := arg.Have(
				"the unit word restricts to the seed word, relabeling the empty label as the identity's",
				"truncation_restriction(K, "+
					"    ν, "+
					"    {a}, "+
					"    {0}, "+
					"    λe:num. «seedWord», "+
					"    λj:num. a, "+
					"    λe:num. «unitWord», "+
					"    λj:num. a)",
				By(
					k.isField,
					k.oneIntegral,
					t.finiteLetters,
					t.beyondLetters,
					trivialLegs,
					At(
						truncation_restriction.TruncationRestrictionRelabel,
						K, ν, a, atSite, t.one, trivial, t.letters, zeroIndex,
						arg.TermAs[Fun[Nat, Op[Nat]]]("λe:num. λj:num. λk:num. 0"),
						arg.TermAs[Fun[Op[Nat], Op[Nat]]]("λu:(num → num → num). «word»(λi:num. X.one)"),
						arg.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. «seedWord»"),
						arg.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. «unitWord»"))))
			seedDown := arg.Have(
				"and the seed word restricts to the unit word, relabeling the identity's label as the empty label",
				"truncation_restriction(K, "+
					"    ν, "+
					"    {a}, "+
					"    {0}, "+
					"    λe:num. «unitWord», "+
					"    λj:num. a, "+
					"    λe:num. «seedWord», "+
					"    λj:num. a)",
				By(
					k.isField,
					k.oneIntegral,
					t.finiteLetters,
					t.beyondLetters,
					trivialLegs,
					t.identity,
					t.letterWord,
					set_basic.InSing,
					At(
						truncation_restriction.TruncationRestrictionRelabel,
						K, ν, a, atSite, t.one, t.letters, trivial, zeroIndex,
						arg.TermAs[Fun[Nat, Op[Nat]]]("λe:num. «word»(λi:num. X.one)"),
						arg.TermAs[Fun[Op[Nat], Op[Nat]]]("λu:(num → num → num). λj:num. λk:num. 0"),
						arg.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. «unitWord»"),
						arg.TermAs[Fun[Nat, SiteTensor[A, Nat]]]("λe:num. «seedWord»"))))
			unitWord := arg.Have(
				"the unit word is the unit, and grouped it stays the unit",
				"«unitWord» = site_unit⟨A:A, B:num⟩(field_ring(K)) ∧ "+
					"site_group(field_ring(K), «unitWord», λj:num. a) = site_unit(field_ring(K))",
				By(
					site_tensor.SiteUnitDef,
					site_tensor.SiteWordDef,
					index_placement.GroupUnit.At(arg.TermAs[module_record.RingOps[A]]("field_ring(K)"), atSite)))
			bothWays := arg.Have(
				"so the seed term and the unit restrict to each other simultaneously",
				"simultaneous_restriction(K, "+
					"    ν, "+
					"    {a}, "+
					"    {0}, "+
					"    λe:num. «seedTerm», "+
					"    λe:num. site_unit(field_ring(K))) ∧ "+
					"simultaneous_restriction(K, ν, {a}, {0}, λe:num. site_unit(field_ring(K)), λe:num. «seedTerm»)",
				By(
					seedUp,
					seedDown,
					unitWord,
					t.finiteLetters,
					trivialLegs,
					truncation_restriction.TruncationRestrictionFinite,
					site_tensor.SiteWordDef,
					site_tensor.SiteLabelsDef))
			intoSite := arg.Have(
				"the one leg stands at a",
				"image(λj:num. a, {j:num | j < 1}) ⊆ {a}",
				BySets())
			seedWordTerm := arg.TermAs[SiteTensor[A, Nat]]("«seedWord»")
			legs := arg.TermAs[Set[Nat]]("{j:num | j < 1}")
			seedTermOn := arg.Have(
				"the seed term is a tensor at a",
				"site_tensor_on(field_ring(K), {a}, «seedTerm»)",
				By(
					seedWordParts[0],
					intoSite,
					index_placement.GroupOn.Read(k.ring).At(legs, seedWordTerm, atSite),
					site_tensor.OnMono.At(arg.TermAs[module_record.RingOps[A]]("field_ring(K)"),
						arg.TermAs[Set[Fun[Nat, Real]]]("image(λj:num. a, {j:num | j < 1})"), t.sites,
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«seedTerm»")),
					finite_set.FiniteSing.At(a)))
			seedLabels := arg.Have(
				"the seed word carries the letters",
				"«seedWord».labels = «letters»",
				By(site_tensor.SiteWordDef, site_tensor.SiteLabelsDef))
			seedLegsOff := arg.Have(
				"so it carries the empty label alone off its one leg",
				"∀i:num. i ∉ {j:num | j < 1} ⇒ «seedWord».labels(i) = {λk:num. 0}",
				ByArith(seedLabels, t.beyondLetters))
			seedOffChoices := arg.Have(
				"a tensor on the leg vanishes off the choices of its labels",
				Statement{
					Binders: "∀t:(num → num → num).",
					Hypotheses: []string{
						"t ∉ indexed_functions({j:num | j < 1}, λi:num. λk:num. 0, «seedWord».labels)",
					},
					Conclusion: "«seedWord».coeff(t) = K.zero",
				},
				By(seedWordParts[0], site_tensor.OnOffChoiceZero))
			seedAtWord := arg.Have(
				"the seed word is one at the identity's word",
				"«seedWord».coeff(«word»(λi:num. X.one)) ≠ K.zero",
				By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef, field.OneNotZeroOn.Read(k.isField)))
			seedTermNonzero := arg.Have(
				"so the grouped seed word is nonzero",
				"site_nonzero(field_ring(K), «seedTerm»)",
				By(
					seedLegsOff,
					seedOffChoices,
					seedAtWord,
					At(
						index_placement.GroupNonzero,
						arg.TermAs[module_record.RingOps[A]]("field_ring(K)"),
						legs,
						seedWordTerm,
						atSite,
						arg.TermAs[Op[Nat]]("«word»(λi:num. X.one)"))))
			unitOn := arg.Have(
				"the unit is a nonzero tensor at a",
				"site_tensor_on(field_ring(K), {a}, site_unit(field_ring(K))) ∧ "+
					"site_nonzero(field_ring(K), site_unit⟨A:A, B:num → real⟩(field_ring(K)))",
				By(
					finite_set.FiniteSing.At(a),
					site_tensor.UnitOn.Read(k.ring).At(t.sites),
					site_tensor.UnitNonzero,
					field.OneNotZeroOn.Read(k.isField)))
			oneSite := arg.Have(
				"{a} is not empty",
				"{a} ≠ ∅",
				BySets())
			seedZero := arg.Have(
				"p takes one value at mutual restrictions, and at the unit that value is zero",
				"p(«seedTerm») = &0",
				ByArith(
					k.siteInPlane,
					oneSite,
					seedTermOn,
					seedTermNonzero,
					unitOn,
					bothWays,
					finite_set.FiniteSing.At(a),
					tensor_functional.TensorFunctionalRestriction.Read(functional).At(
						t.sites,
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«seedTerm»"),
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))")),
					tensor_functional.TensorFunctionalRestriction.Read(functional).At(
						t.sites,
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_unit(field_ring(K))"),
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«seedTerm»")),
					tensor_functional.TensorFunctionalDiagonal.At(K, ν, p, t.sites),
					functional))
			arg.Show(
				"so the seed value of the tap is zero",
				By(seedValue, seedZero, ProbeSeedValueDef))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			a *Arrow[Nat, Real],
			functional, abelian, finiteGroup, sector, inPlane Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			t := tapWordFacts(arg, abelian, finiteGroup)
			label := arg.Have(
				"the tap's context is a context, of value the width of the site times the logarithm of the order",
				"cone_context_on(K, ν, «label») ∧ "+
					"cone_value(K, p, «label») = sector_width(I, {a | j:num | j < 1}) * log(&card(X.carrier))",
				By(
					functional,
					finiteGroup,
					t.identity,
					sector,
					inPlane,
					cone_translation.ConeLabelValue.At(
						K,
						ν,
						p,
						arg.TermAs[Set[Nat]]("X.carrier"),
						I,
						arg.TermAs[Nat]("1"),
						arg.TermAs[Fun[Nat, Fun[Nat, Real]]]("λj:num. a"))))
			probeOn := arg.Have(
				"the tap is a probe on X with the sector I",
				"probe_on(K, ν, X, I, «tap»)",
				By(
					ProbeOn,
					label,
					abelian,
					t.data,
					GroupPremises(valuation, abelian, finiteGroup, inPlane, At(shift, K, ν, X, I, a)),
					GroupPremises(valuation, abelian, finiteGroup, inPlane, At(sign, K, ν, X, I, a)),
					GroupPremises(valuation, abelian, finiteGroup, inPlane, At(shear, K, ν, X, I, a))))
			seedValueZero := arg.Have(
				"the seeds of the tap have value zero",
				"probe_seed_value(K, p, «tap») = &0",
				By(functional, abelian, finiteGroup, inPlane, probeOn, At(seedsZero, K, ν, p, X, I, a)))
			someIndex := arg.Have(
				"some index lies below 1",
				"∃j:num. j < 1",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Nat]("0"))
					b.Show(
						"0 does",
						ByArith())
				}))
			oneSiteSet := arg.Have(
				"the sites of the one leg are {a}",
				"{a | j:num | j < 1} = {a}",
				BySets(someIndex))
			length := arg.Have(
				"so the length is the value of the tap's context",
				"probe_length(K, p, «tap») = sector_width(I, {a}) * log(&card(X.carrier))",
				ByArith(label, t.data, seedValueZero, oneSiteSet, ProbeLengthDef))
			arg.Show(
				"the tap is a probe of seed value zero and of that length",
				By(probeOn, seedValueZero, length))
		})
	}),
})}

// ProbeTapOccurs — where a leg j of a context carries the labels of the
// elements of X and every nonzero coefficient reads on it the label of the
// value f, the tap of X at the site of the leg occurs in the context at f. The
// tap's one leg is sent to j and it has no seed to read; the cofactor of a
// coefficient is the coefficient read with the label of f on j, which is the
// coefficient itself where the leg reads that label, and where it reads another
// the coefficient and the tap's both vanish.
var ProbeTapOccurs = probeTapOccursThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapOccurs",
	Key:  "prop_d932333d847fe64d",
	Reading: "A context that reads a value on one of its legs, the leg carrying the " +
		"labels of the elements of a group, holds the tap of that group at the site of " +
		"the leg: the tap occurs in the context at the value, with any port sector.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀f:((num → num) → num). " +
			"∀j:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"j < C.legs",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(C) ⇒ C.body(x).labels(j) = {number_label(c) | c | c ∈ X.carrier}",
			"∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = number_label(f(x))",
		},
		Conclusion: "probe_occurs(K, C, probe_tap(K, X, I, C.site(j)), f)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context Fact,
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		f *Arrow[Fun[Nat, Nat], Nat],
		j *Expr[Nat],
		leg, labels, reads Fact,
	) {
		zero := a.Have(
			"zero lies in K",
			"K.zero ∈ K.carrier",
			By(comm_ring.ZeroIn.Read(field.RingOn.Read(isField))))
		a.Show(
			"the tap's leg goes to the leg j, and the cofactor is the coefficient with the label of f on j",
			Unfold(ProbeOccursDef),
			Witness(a.TermAs[Fun[Nat, Nat]]("λi:num. j")),
			Witness(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λi:num. λx:(num → num). 0")),
			Witness(a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]](
				"λx:(num → num). λy:(num → num → num). "+
					"    COND(x ∈ cone_assignments(C), "+
					"        C.body(x).coeff(λi:num. COND(i = j, number_label(f(x)), y(i))), "+
					"        K.zero)")),
			Unfold(ProbeOccurrenceDef),
			SplitConjAll(
				Case(
					"the tap's one leg is sent injectively",
					Simp(Fwd(functions.InjectiveOnDef)),
					ByArith()),
				Case(
					"to the leg j, at its site",
					By(leg)),
				Case(
					"the tap has no seed to read",
					ByArith()),
				Case(
					"the cofactor lies in K",
					By(isField, context, zero, cone_context.ConeCoeffInField)),
				Case(
					"the cofactor does not read the leg j",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("x")
						b.FixAs[Op[Nat]]("y")
						b.FixAs[Op[Nat]]("z")
						agree := b.Assume()
						same := b.Have(
							"with the label of f on j the two agree everywhere",
							"(λi:num. COND(i = j, number_label(f(x)), y(i))) = (λi:num. COND(i = j, number_label(f(x)), z(i)))",
							By(agree))
						b.Show(
							"so the cofactors are one",
							By(same))
					})),
				Case(
					"at an assignment the leg j carries the tap's labels, "+
						"and a coefficient is the tap's times the cofactor",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Op[Nat]]("y")
						member := b.Assume()
						b.Do(SplitConj(
							Case(
								"the leg j carries the labels of the elements of X",
								By(labels, member)),
							Case(
								"the coefficient is the tap's times the cofactor",
								Derive(func(c *Argument) {
									c.Cases(c.TermAs[Bool]("y(j) = number_label(f(x))"))
									c.When(
										"where the leg reads the label of f, the tap reads it and the cofactor is the coefficient",
										func(d *Argument, here Fact) {
											words := d.Have(
												"the tap's word is the one read, and the label of f on j changes nothing",
												"(λk:num. COND(k < 1, y(j), λn:num. 0)) = (λk:num. COND(k < 1, number_label(f(x)), λn:num. 0)) ∧ "+
													"(λi:num. COND(i = j, number_label(f(x)), y(i))) = y",
												By(here))
											d.Show(
												"so the product is one times the coefficient",
												Simp(Fwd(words)),
												ByArith(field.RingOn.Read(isField), member, context, cone_context.ConeCoeffInField))
										})
									c.Otherwise(
										"where it reads another label, the coefficient and the tap's both vanish",
										func(d *Argument, other Fact) {
											vanishes := d.Have(
												"the coefficient is zero",
												"C.body(x).coeff(y) = K.zero",
												By(other, reads.At(x, y), member))
											port := d.Have(
												"the tap reads at its leg what the leg j reads",
												Statement{
													Hypotheses: []string{
														"(λk:num. COND(k < 1, y(j), λn:num. 0)) = (λk:num. COND(k < 1, number_label(f(x)), λn:num. 0))",
													},
													Conclusion: "y(j) = number_label(f(x))",
												},
												Derive(func(e *Argument) {
													same := e.Assume()
													pointwise := e.Have(
														"the two words agree at every leg",
														"∀i:num. COND(i < 1, y(j), λn:num. 0) = COND(i < 1, number_label(f(x)), λn:num. 0)",
														By(same))
													e.Show(
														"and so at the tap's leg 0",
														By(pointwise.At(e.TermAs[Nat]("0"))))
												}))
											tap := d.Have(
												"so the tap's word is not the one read",
												"(λk:num. COND(k < 1, y(j), λn:num. 0)) ≠ (λk:num. COND(k < 1, number_label(f(x)), λn:num. 0))",
												By(other, port))
											d.Show(
												"so the product is zero times the cofactor",
												Simp(Fwd(vanishes), Fwd(tap)),
												ByArith(field.RingOn.Read(isField), member, context, cone_context.ConeCoeffInField))
										})
								}))))
					}))))
	}),
})}
