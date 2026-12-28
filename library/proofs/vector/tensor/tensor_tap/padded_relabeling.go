// padded_relabeling.go — the one-time pad read leg by leg: T beside the diagonal of q letters on
// the letter legs is the padded tensor, once each pad's letter is the diagonal's letter shifted
// back by the tap T reads explicitly at the pad's site.
//
// T placed at z beside the diagonal of q letters placed on its letter legs is relabeled, site by
// site, into any tensor F that reads T's coefficient times the diagonal's at each choice with every
// pad's letter shifted back by the tap T reads at the pad's site.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedShiftedCoefficient — at a choice u of T's labels and a choice v of labels of the diagonal of
// q letters on the letter legs (m and the pads), T's coefficient times the diagonal's is the padded
// tensor's coefficient at u beside v with each pad's letter shifted back, modulo q, by the tap g that T
// reads explicitly at the pad's site. Where T vanishes at u both sides vanish. Elsewhere g(u) is below
// q and is read at every site of Z, and the padded tensor asks for a pad letter c with g(u) plus c
// modulo q at m and c on every pad: c is the letter at m shifted back, and the pads carry c exactly
// when v carries one letter on every letter leg, shifting back and «cycle» undoing each other below q.
var PaddedShiftedCoefficient = paddedShiftedCoefficientThm{family.Add(registry.ProofEntry{
	Name: "PaddedShiftedCoefficient",
	Key:  "prop_478df9fad7a75a8f",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀J:((num → real) → num). " +
			"∀u v:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"∀c:(num → real). " +
				"    c ∈ Z ⇒ " +
				"    J(c) < m ∧ " +
				"    z(J(c)) = c ∧ " +
				"    (∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ y(J(c)) = number_label(g(y)))",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"∀i:num. u(i) ∈ T.labels(i)",
			"∀i:num. v(i) ∈ «diagonal».labels(i)",
		},
		Conclusion: "T.coeff(u) * «diagonal».coeff(v) = «padded».coeff(«shifted»(u, v))",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The letter legs: the tap m and the pads m + 1 + j at the sites of Z.
			{Name: "letters", Text: "{j:num | j = m ∨ (m < j ∧ j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z)}"},
			// d - h modulo q, for d and h below q; d itself when h is not below q.
			{Name: "back", Text: "λd h:num. COND(h < q, COND(h ≤ d, d - h, d + q - h), d)"},
			// The diagonal of q letters on the letter legs.
			{Name: "diagonal", Text: "site_diagonal(field_ring(K), «letters», number_labels(q))"},
			// t on T's legs, and on each pad the letter of e shifted back by the explicit tap of t
			// at the pad's site.
			{Name: "shifted", Text: "λt e:(num → num → num). λi:num. " +
				"    COND(i < m, " +
				"        t(i), " +
				"        COND(m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z, " +
				"            number_label(«back»(e(i, 0), t(J(z(i - (m + 1))), 0))), " +
				"            e(i)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		J *Arrow[Fun[Nat, Real], Nat],
		u, v *Arrow2[Nat, Nat, Nat],
		onT, taps, below, uChoice, vChoice Fact,
	) {
		ring := field.RingOn.Read(isField)
		legs := a.TermAs[Set[Nat]]("{j:num | j < m}")
		zero := a.TermAs[Nat]("0")
		pastLegs := a.Have(
			"u carries the empty label from m on, T being a tensor on the legs below m",
			"∀i:num. ¬(i < m) ⇒ u(i) = (λk:num. 0)",
			BySets(
				uChoice,
				onT,
				At(
					site_tensor.OnOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
					a.TermAs[RingOps[A]]("field_ring(K)"),
					legs,
					T)))
		cutBack := a.Have(
			"cut at m, the shifted choice is u again",
			"«cut»(«shifted»(u, v)) = u",
			Funext(),
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"below m the shifted choice is u",
					func(c *Argument, before Fact) {
						c.Show(
							"both read u",
							By(before))
					})
				b.Otherwise(
					"from m on both are the empty label",
					func(c *Argument, past Fact) {
						c.Show(
							"u carries the empty label there",
							By(past, pastLegs.At(j)))
					})
			}))
		letterLegs := a.Have(
			"v carries a letter below q on each letter leg and the empty label on every other leg",
			"∀i:num. "+
				"    (i ∈ «letters» ⇒ ∃e:num. e < q ∧ v(i) = number_label(e)) ∧ "+
				"    (i ∉ «letters» ⇒ v(i) = (λk:num. 0))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i ∈ «letters»"))
				b.When(
					"on a letter leg the diagonal has the q letters",
					func(c *Argument, letter Fact) {
						labels := c.Have(
							"the diagonal's labels there are the numbers below q",
							"«diagonal».labels(i) = number_labels(q)",
							By(letter, site_tensor.SiteDiagonalDef))
						c.Show(
							"so v carries one of them",
							BySets(letter, labels, vChoice.At(i)))
					})
				b.Otherwise(
					"off the letter legs the diagonal has the empty label alone",
					func(c *Argument, off Fact) {
						labels := c.Have(
							"the diagonal's labels there are the empty label alone",
							"«diagonal».labels(i) = {λk:num. 0}",
							By(off, site_tensor.SiteDiagonalDef))
						c.Show(
							"so v carries it",
							BySets(off, labels, vChoice.At(i)))
					})
			}))
		atM := a.Have(
			"m is a letter leg, where v carries one of the q letters",
			"m ∈ «letters» ∧ v(m) ∈ number_labels(q)",
			BySets(letterLegs.At(m)))
		offLetters := a.Have(
			"and off the letter legs v carries the empty label",
			"∀s:num. s ∉ «letters» ⇒ v(s) = λk:num. 0",
			By(letterLegs))
		diagonalCoefficient := a.Have(
			"so the diagonal's coefficient at v is one where v "+
				"carries one letter on the letter legs and zero elsewhere",
			"«diagonal».coeff(v) = COND(∀i:num. i ∈ «letters» ⇒ v(i) = v(m), K.one, K.zero)",
			By(
				atM,
				offLetters,
				field.FieldRingDef,
				At(
					site_tensor.DiagonalCoefficientAtChoice,
					a.TermAs[RingOps[A]]("field_ring(K)"),
					a.TermAs[Set[Nat]]("«letters»"),
					a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)"),
					v,
					m)))
		identities := a.Have(
			"T's coefficient at u is an element of K, kept by one and killed by zero",
			"T.coeff(u) ∈ K.carrier ∧ T.coeff(u) * K.one = T.coeff(u) ∧ T.coeff(u) * K.zero = K.zero",
			ByArith(isField, onT, site_tensor.OnCoeffIn.Read(ring).At(legs, T, u)))
		a.Do(
			diagonalCoefficient.Rw(),
			Simp(Fwd(site_tensor.SiteCoeffDef)),
			cutBack.Rw())
		a.Cases(a.TermAs[Bool]("T.coeff(u) = K.zero"))
		a.When(
			"where T vanishes at u both sides are zero",
			func(b *Argument, vanishes Fact) {
				b.Show(
					"zero times anything is zero",
					By(vanishes, identities))
			})
		a.Otherwise(
			"where T does not vanish at u, the pads hold one letter exactly when v holds one",
			func(b *Argument, nonzero Fact) {
				reads := b.Have(
					"g(u) is below q, and T reads it at the explicit tap of every site of Z",
					"g(u) < q ∧ (∀c:(num → real). c ∈ Z ⇒ u(J(c), 0) = g(u))",
					By(nonzero, below.At(u), taps, site_tensor.NumberLabelDef))
				shiftedLegs := b.Have(
					"the shifted choice reads v at m, v shifted back by g(u) "+
						"on the pads, and the empty label on the other legs past m",
					"«shifted»(u, v, m) = v(m) ∧ "+
						"(∀j:num. "+
						"    j < m ∧ z(j) ∈ Z ⇒ "+
						"    «shifted»(u, v, m + 1 + j) = number_label(«back»(v(m + 1 + j, 0), g(u)))) ∧ "+
						"(∀j:num. m < j ∧ ¬(j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z) ⇒ «shifted»(u, v, j) = (λk:num. 0))",
					SplitConjAll(
						Case(
							"m is neither below m nor a pad",
							Arith(),
							Basic()),
						Case(
							"a pad reads its letter shifted back by the tap at its site",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("j")
								pad := c.Assume()
								c.Show(
									"m + 1 + j - (m + 1) is j",
									ByArith(pad, reads))
							})),
						Case(
							"another leg past m is no letter leg, where v carries the empty label",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								other := c.Assume()
								offLetters := c.Have(
									"j is past m and no letter leg",
									"¬(j < m) ∧ j ∉ «letters»",
									ByArith(other))
								c.Show(
									"so the shifted choice reads v there",
									By(offLetters, letterLegs.At(j)))
							}))))
				legParts := b.Conjuncts(
					shiftedLegs,
					"the shifted choice reads v at m",
					"v shifted back on the pads",
					"and the empty label on the other legs past m")
				toPad := b.Have(
					"one letter e on the letter legs gives the pad letter e shifted back by g(u)",
					Statement{
						Hypotheses: []string{
							"∀i:num. i ∈ «letters» ⇒ v(i) = v(m)",
						},
						Conclusion: "∃c:num. " +
							"    c < q ∧ " +
							"    «shifted»(u, v, m) = number_label(«cycle»(g(u), c)) ∧ " +
							"    (∀j:num. j < m ∧ z(j) ∈ Z ⇒ «shifted»(u, v, m + 1 + j) = number_label(c))",
					},
					Derive(func(c *Argument) {
						same := c.Assume()
						atM := c.Have(
							"v carries a letter below q at m",
							"∃e:num. e < q ∧ v(m) = number_label(e)",
							BySets(letterLegs.At(m)))
						e, letterAtM := c.UnpackAs[Nat](atM, "e")
						c.Take(c.TermAs[Nat]("«back»(e, g(u))"))
						c.Show(
							"g(u) plus e shifted back is e, and every pad carries e shifted back",
							SplitConjAll(
								Case(
									"e shifted back is below q",
									ByArith(letterAtM)),
								Case(
									"g(u) plus e shifted back, modulo q, is e",
									ByArith(letterAtM, reads, legParts[0])),
								Case(
									"each pad carries e, shifted back to the pad letter",
									Derive(func(d *Argument) {
										j := d.FixAs[Nat]("j")
										pad := d.Assume()
										index := d.Have(
											"m + 1 + j is a letter leg",
											"m + 1 + j ∈ «letters» ∧ m + 1 + j - (m + 1) = j",
											ByArith(pad))
										letter := d.Have(
											"v carries e there",
											"v(m + 1 + j, 0) = e",
											By(index, same.At(d.TermAs[Nat]("m + 1 + j")), letterAtM, At(site_tensor.NumberLabelDef, e, zero)))
										d.Show(
											"so the pad carries e shifted back",
											By(pad, legParts[1].At(j), letter))
									}))))
					}))
				fromPad := b.Have(
					"a pad letter c with the letter at m equal to g(u) plus c gives one letter on the letter legs",
					"(∃c:num. "+
						"    c < q ∧ "+
						"    «shifted»(u, v, m) = number_label(«cycle»(g(u), c)) ∧ "+
						"    (∀j:num. j < m ∧ z(j) ∈ Z ⇒ «shifted»(u, v, m + 1 + j) = number_label(c))) ⇒ "+
						"(∀i:num. i ∈ «letters» ⇒ v(i) = v(m))",
					Derive(func(c *Argument) {
						padded := c.Assume()
						_, padLetter := c.UnpackAs[Nat](padded, "c")
						padParts := c.Conjuncts(
							padLetter,
							"c is below q",
							"the letter at m is g(u) plus c",
							"and every pad carries c")
						i := c.FixAs[Nat]("i")
						letter := c.Assume()
						c.Cases(Equal(i, m))
						c.When(
							"at m there is nothing to show",
							func(d *Argument, atM Fact) {
								d.Show(
									"i is m",
									By(Normalized, atM))
							})
						c.Otherwise(
							"a pad carries the letter g(u) plus c",
							func(d *Argument, notM Fact) {
								index := d.Have(
									"i is the pad m + 1 + j of j = i - (m + 1)",
									"i - (m + 1) < m ∧ z(i - (m + 1)) ∈ Z ∧ m + 1 + (i - (m + 1)) = i",
									ByArith(letter, notM))
								j := d.TermAs[Nat]("i - (m + 1)")
								sameLabel := d.Have(
									"the pad at i carries c and v's letter there shifted back",
									"number_label(«back»(v(i, 0), g(u))) = number_label(c)",
									By(index, padParts[2].At(j), legParts[1].At(j)))
								shiftedBack := d.Have(
									"so v's letter at i, shifted back by g(u), is c",
									"«back»(v(i, 0), g(u)) = c",
									By(sameLabel, site_tensor.NumberLabelDef))
								atI := d.Have(
									"v carries a letter below q at i",
									"∃e:num. e < q ∧ v(i) = number_label(e)",
									BySets(letter, letterLegs.At(i)))
								e, letterAtI := d.UnpackAs[Nat](atI, "e")
								reading := d.Have(
									"v's letter at i is e",
									"v(i, 0) = e",
									ByArith(letterAtI, At(site_tensor.NumberLabelDef, e, zero)))
								cycled := d.Have(
									"so e is g(u) plus c, shifting back and «cycle» undoing each other below q",
									"e = «cycle»(g(u), c)",
									ByArith(padParts[0], reading, shiftedBack, letterAtI, reads))
								d.Show(
									"which is the letter at m",
									By(legParts[0], padParts[1], cycled, letterAtI))
							})
					}))
				b.Cases(b.TermAs[Bool]("∀i:num. i ∈ «letters» ⇒ v(i) = v(m)"))
				b.When(
					"one letter on the letter legs: both sides are T's coefficient",
					func(c *Argument, same Fact) {
						c.Show(
							"the pad letter exists",
							By(same, toPad, shiftedLegs, identities))
					})
				b.Otherwise(
					"otherwise no pad letter works, and both sides are zero",
					func(c *Argument, differ Fact) {
						noPad := c.Have(
							"no pad letter",
							"¬(∃c:num. "+
								"        c < q ∧ "+
								"        «shifted»(u, v, m) = number_label(«cycle»(g(u), c)) ∧ "+
								"        (∀j:num. j < m ∧ z(j) ∈ Z ⇒ «shifted»(u, v, m + 1 + j) = number_label(c)))",
							By(differ, fromPad))
						c.Show(
							"T's coefficient times zero",
							Simp(Fwd(differ), Fwd(noPad)),
							By(identities))
					})
			})
	}),
})}

// PaddedRelabeling — at each site s the map «relabel» reads a label of T placed at z beside the
// diagonal of q letters placed on the letter legs as the pair of two choices, t of T's labels and e
// of the diagonal's, and packs their merge: t below m, and on each pad at s the letter of e shifted
// back by the letter t carries at the leg J(s) that taps s. It relabels the pair onto F placed by
// «placement» (site_tensor.SiteRelabelingDef): it sends the labels at s into those of F, onto them
// (a pad's letter shifted forward again is the preimage), and keeps coefficients: the merge of the
// two halves of a choice is the shifted pair of T's choice and the diagonal's, where F's coefficient
// is T's times the diagonal's.
var PaddedRelabeling = paddedRelabelingThm{family.Add(registry.ProofEntry{
	Name: "PaddedRelabeling",
	Key:  "prop_ddcc52b8044fa026",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀m q:num. " +
			"∀z:(num → num → real). " +
			"∀Z:set(num → real). " +
			"∀x:(num → real). " +
			"∀J:((num → real) → num). " +
			"∀T F:site_tensor(A, num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"∀c:(num → real). c ∈ Z ⇒ J(c) < m ∧ z(J(c)) = c",
			"∀i:num. F.labels(i) = COND(i < m, T.labels(i), «diagonal».labels(i))",
			"∀u v:(num → num → num). " +
				"    (∀i:num. u(i) ∈ T.labels(i)) ∧ (∀i:num. v(i) ∈ «diagonal».labels(i)) ⇒ " +
				"    T.coeff(u) * «diagonal».coeff(v) = F.coeff(«shifted»(u, v))",
		},
		Conclusion: "site_relabeling(«relabel», «paired», «placed»)",
		Abbrev: Abbrev{
			// The letter legs: the tap m and the pads m + 1 + j at the sites of Z.
			{Name: "letters", Text: "{j:num | j = m ∨ (m < j ∧ j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z)}"},
			// The diagonal of q letters on the letter legs.
			{Name: "diagonal", Text: "site_diagonal(field_ring(K), «letters», number_labels(q))"},
			// d - h modulo q, for d and h below q; d itself when h is not below q.
			{Name: "back", Text: "λd h:num. COND(h < q, COND(h ≤ d, d - h, d + q - h), d)"},
			// c + h modulo q, for c and h below q; c itself when h is not below q.
			{Name: "forth", Text: "λc h:num. COND(h < q, COND(h + c < q, h + c, h + c - q), c)"},
			// t on T's legs, and on each pad the letter of e shifted back by the explicit tap of t
			// at the pad's site.
			{Name: "shifted", Text: "λt e:(num → num → num). λi:num. " +
				"    COND(i < m, " +
				"        t(i), " +
				"        COND(m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z, " +
				"            number_label(«back»(e(i, 0), t(J(z(i - (m + 1))), 0))), " +
				"            e(i)))"},
			// T's legs at z, the tap at x, each pad at the site of the leg it pads.
			{Name: "placement", Text: "λj:num. COND(j < m, z(j), COND(j = m, x, z(j - (m + 1))))"},
			// The leg i is a pad standing at s.
			{Name: "padAt", Text: "λs:(num → real). λi:num. " +
				"    m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z ∧ z(i - (m + 1)) = s"},
			// t on T's legs, and on the pads standing at s the letter of e shifted back by the tap of
			// t at the leg J(s).
			{Name: "merged", Text: "λs:(num → real). λt e:(num → num → num). λi:num. " +
				"    COND(i < m, t(i), COND(«padAt»(s, i), number_label(«back»(e(i, 0), t(J(s), 0))), e(i)))"},
			// A label at s read as its two halves, unpacked, merged and packed again.
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack( " +
				"        «merged»(s, λi j:num. w(2 * num_pair(i, j)), λi j:num. w(2 * num_pair(i, j) + 1)))"},
			// T placed at z beside the diagonal placed by «placement».
			{Name: "paired", Text: "site_product(field_ring(K), " +
				"    site_group(field_ring(K), T, z), " +
				"    site_group(field_ring(K), «diagonal», «placement»))"},
			// F placed by «placement».
			{Name: "placed", Text: "site_group(field_ring(K), F, «placement»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			relabelPair := ctx.Lemma(
				"∀m q:num. "+
					"∀z:(num → num → real). "+
					"∀Z:set(num → real). "+
					"∀J:((num → real) → num). "+
					"∀s:(num → real). "+
					"∀t e:(num → num → num). "+
					"    «relabel»(s, label_pair(label_pack(t), label_pack(e))) = label_pack(«merged»(s, t, e))",
				func(
					a *Argument,
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					J *Arrow[Fun[Nat, Real], Nat],
					s *Arrow[Nat, Real],
					t, e *Arrow2[Nat, Nat, Nat],
				) {
					a.Show(
						"the halves of the pair are the packs of t and e, which unpack to t and e",
						Simp(Fwd(site_tensor.LabelPairEval), Fwd(index_placement.LabelPackEval)),
						Basic())
				})
			unpacked := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀T:site_tensor(A, num). ∀x:(num → B). ∀b:B. ∀w:(num → num).",
				Hypotheses: []string{"w ∈ site_group(R, T, x).labels(b)"},
				Conclusion: "(λi j:num. w(num_pair(i, j))) ∈ " +
					"indexed_functions({i:num | x(i) = b}, λi:num. λk:num. 0, T.labels)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					T *Expr[SiteTensor[A, Nat]],
					x *Arrow[Nat, B],
					b *Expr[B],
					w *Arrow[Nat, Nat],
					label Fact,
				) {
					_, packed := a.Unpack(a.Simplified(label, Fwd(index_placement.SiteGroupLabel)), "y")
					parts := a.Conjuncts(
						packed,
						"y is a choice of labels of the legs placed at b",
						"w is its pack")
					a.Show(
						"unpacking the pack of y gives y back",
						Simp(Fwd(parts[1]), Fwd(index_placement.LabelPackEval)),
						By(parts[0]))
				})
			pairLabel := ctx.Lemma(Statement{
				Binders:    "∀R:ring_ops(A). ∀T U:site_tensor(A, B). ∀s:B. ∀u v:(num → num).",
				Hypotheses: []string{"u ∈ T.labels(s)", "v ∈ U.labels(s)"},
				Conclusion: "label_pair(u, v) ∈ site_product(R, T, U).labels(s)",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					T, U *Expr[SiteTensor[A, B]],
					s *Expr[B],
					u, v *Arrow[Nat, Nat],
					uIn, vIn Fact,
				) {
					a.Show(
						"the labels of the product at s are the pairs of the factors' labels there",
						Simp(Fwd(site_tensor.SiteProductDef)),
						BySets(uIn, vIn))
				})
			mergedChoice := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀m q:num. " +
					"∀z:(num → num → real). " +
					"∀Z:set(num → real). " +
					"∀x:(num → real). " +
					"∀J:((num → real) → num). " +
					"∀T F:site_tensor(A, num). " +
					"∀s:(num → real). " +
					"∀t e:(num → num → num).",
				Hypotheses: []string{
					"∀i:num. F.labels(i) = COND(i < m, T.labels(i), «diagonal».labels(i))",
					"t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, T.labels)",
					"e ∈ indexed_functions({i:num | «placement»(i) = s}, λi:num. λk:num. 0, «diagonal».labels)",
				},
				Conclusion: "«merged»(s, t, e) ∈ " +
					"indexed_functions({i:num | «placement»(i) = s}, λi:num. λk:num. 0, F.labels)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real],
					J *Arrow[Fun[Nat, Real], Nat],
					T, F *Expr[SiteTensor[A, Nat]],
					s *Arrow[Nat, Real],
					t, e *Arrow2[Nat, Nat, Nat],
					labelsF, tChoice, eChoice Fact,
				) {
					pointwise := a.Have(
						"leg by leg, the merge carries a label of F at a leg placed at s and the empty label elsewhere",
						"∀i:num. "+
							"    («placement»(i) = s ⇒ «merged»(s, t, e, i) ∈ F.labels(i)) ∧ "+
							"    («placement»(i) ≠ s ⇒ «merged»(s, t, e, i) = (λk:num. 0))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < m"))
							b.When(
								"below m the merge is t, and «placement» places the leg where z does",
								func(c *Argument, below Fact) {
									c.Show(
										"t carries T's labels on the legs z places at s",
										ByIndex(below, labelsF.At(i), tChoice))
								})
							b.Otherwise(
								"from m on, the merge is e off the pads at s",
								func(c *Argument, notBelow Fact) {
									c.Cases(c.TermAs[Bool]("«padAt»(s, i)"))
									c.When(
										"a pad at s carries the letter of e shifted back",
										func(d *Argument, pad Fact) {
											padLeg := d.Have(
												"the pad stands at s and is a letter leg",
												"«placement»(i) = s ∧ i ∈ «letters»",
												ByArith(pad))
											letterLabels := d.Have(
												"there the diagonal has the q letters",
												"«diagonal».labels(i) = number_labels(q)",
												By(padLeg, site_tensor.SiteDiagonalDef))
											eLabel := d.Have(
												"e carries one of them",
												"e(i) ∈ «diagonal».labels(i)",
												ByIndex(eChoice, padLeg))
											letter := d.Have(
												"a letter c below q",
												"∃c:num. c < q ∧ e(i) = number_label(c)",
												BySets(eLabel, letterLabels))
											cTerm, cFacts := d.UnpackAs[Nat](letter, "c")
											mergedValue := d.Have(
												"the merge carries c shifted back by the tap of t at J(s)",
												"«merged»(s, t, e, i) = number_label(«back»(c, t(J(s), 0)))",
												By(notBelow, pad, cFacts, At(site_tensor.NumberLabelDef, cTerm, d.TermAs[Nat]("0"))))
											backBelow := d.Have(
												"a letter below q",
												"«back»(c, t(J(s), 0)) < q",
												ByArith(cFacts))
											labelsAt := d.Have(
												"F has the q letters there too",
												"F.labels(i) = number_labels(q)",
												By(notBelow, labelsF.At(i), letterLabels))
											d.Show(
												"so the merge carries one of F's letters at the pad",
												Simp(Fwd(mergedValue), Fwd(labelsAt)),
												SplitConj(
													Case(
														"the shifted letter is one of the q letters",
														BySets(backBelow)),
													Case(
														"the pad stands at s",
														By(notBelow, padLeg))))
										})
									c.Otherwise(
										"off the pads at s the merge is e, and F has the diagonal's labels",
										func(d *Argument, notPad Fact) {
											eAt := d.Have(
												"e carries the diagonal's labels on the legs placed at s",
												"(«placement»(i) = s ⇒ e(i) ∈ «diagonal».labels(i)) ∧ («placement»(i) ≠ s ⇒ e(i) = (λk:num. 0))",
												ByIndex(eChoice))
											d.Show(
												"the merge is e there",
												By(notBelow, notPad, eAt, labelsF.At(i)))
										})
								})
						}))
					a.Show(
						"a choice of F's labels on the legs placed at s",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(pointwise))
				})
			into := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀m q:num. " +
					"∀z:(num → num → real). " +
					"∀Z:set(num → real). " +
					"∀x:(num → real). " +
					"∀J:((num → real) → num). " +
					"∀T F:site_tensor(A, num). " +
					"∀s:(num → real). " +
					"∀w:(num → num).",
				Hypotheses: []string{
					"∀i:num. F.labels(i) = COND(i < m, T.labels(i), «diagonal».labels(i))",
					"w ∈ «paired».labels(s)",
				},
				Conclusion: "«relabel»(s, w) ∈ «placed».labels(s)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real],
					J *Arrow[Fun[Nat, Real], Nat],
					T, F *Expr[SiteTensor[A, Nat]],
					s *Arrow[Nat, Real],
					w *Arrow[Nat, Nat],
					labelsF, paired Fact,
				) {
					ring := a.TermAs[RingOps[A]]("field_ring(K)")
					halves := a.Have(
						"the halves of w are labels of T placed at z and of the diagonal placed by «placement»",
						"(λk:num. w(2 * k)) ∈ site_group(field_ring(K), T, z).labels(s) ∧ "+
							"(λk:num. w(2 * k + 1)) ∈ site_group(field_ring(K), «diagonal», «placement»).labels(s)",
						By(paired, site_tensor.ProductLabelHalves))
					choices := a.Have(
						"unpacked, they are choices of labels of the legs placed at s",
						"(λi j:num. w(2 * num_pair(i, j))) ∈ "+
							"indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, T.labels) ∧ "+
							"(λi j:num. w(2 * num_pair(i, j) + 1)) ∈ "+
							"indexed_functions({i:num | «placement»(i) = s}, λi:num. λk:num. 0, «diagonal».labels)",
						By(
							halves,
							At(unpacked, ring, T, z, s, a.TermAs[Fun[Nat, Nat]]("λk:num. w(2 * k)")),
							At(
								unpacked,
								ring,
								a.TermAs[SiteTensor[A, Nat]]("«diagonal»"),
								a.TermAs[Fun2[Nat, Nat, Real]]("«placement»"),
								s,
								a.TermAs[Fun[Nat, Nat]]("λk:num. w(2 * k + 1)"))))
					a.Show(
						"their merge is a choice of F's labels there, and «relabel» packs it",
						By(
							labelsF,
							choices,
							At(
								mergedChoice,
								K,
								m,
								q,
								z,
								Z,
								x,
								J,
								T,
								F,
								s,
								a.TermAs[Op[Nat]]("λi j:num. w(2 * num_pair(i, j))"),
								a.TermAs[Op[Nat]]("λi j:num. w(2 * num_pair(i, j) + 1)")),
							index_placement.SiteGroupLabelPack))
				})
			coefficients := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀m q:num. " +
					"∀z:(num → num → real). " +
					"∀Z:set(num → real). " +
					"∀x:(num → real). " +
					"∀J:((num → real) → num). " +
					"∀T F:site_tensor(A, num). " +
					"∀y:((num → real) → num → num).",
				Hypotheses: []string{
					"∀c:(num → real). c ∈ Z ⇒ J(c) < m ∧ z(J(c)) = c",
					"∀i:num. F.labels(i) = COND(i < m, T.labels(i), «diagonal».labels(i))",
					"∀u v:(num → num → num). " +
						"    (∀i:num. u(i) ∈ T.labels(i)) ∧ (∀i:num. v(i) ∈ «diagonal».labels(i)) ⇒ " +
						"    T.coeff(u) * «diagonal».coeff(v) = F.coeff(«shifted»(u, v))",
					"∀s:(num → real). y(s) ∈ «paired».labels(s)",
				},
				Conclusion: "«paired».coeff(y) = «placed».coeff(λs:(num → real). «relabel»(s, y(s)))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real],
					J *Arrow[Fun[Nat, Real], Nat],
					T, F *Expr[SiteTensor[A, Nat]],
					y *Arrow2[Fun[Nat, Real], Nat, Nat],
					taps, labelsF, shiftedCoefficients, pairedChoice Fact,
				) {
					ring := a.TermAs[RingOps[A]]("field_ring(K)")
					diagonal := a.TermAs[SiteTensor[A, Nat]]("«diagonal»")
					placement := a.TermAs[Fun2[Nat, Nat, Real]]("«placement»")
					components := a.Have(
						"the halves of y are choices of labels of the two "+
							"placed factors, whose coefficients «paired» multiplies",
						"(∀s:(num → real). (λk:num. y(s, 2 * k)) ∈ site_group(field_ring(K), T, z).labels(s)) ∧ "+
							"(∀s:(num → real). "+
							"    (λk:num. y(s, 2 * k + 1)) ∈ site_group(field_ring(K), «diagonal», «placement»).labels(s)) ∧ "+
							"«paired».coeff(y) = "+
							"field_ring(K).mul(site_group(field_ring(K), T, z).coeff(λs:(num → real). λk:num. y(s, 2 * k)), "+
							"    site_group(field_ring(K), «diagonal», «placement»).coeff( "+
							"        λs:(num → real). λk:num. y(s, 2 * k + 1)))",
						By(pairedChoice, site_tensor.ProductWordComponents))
					halves := a.Conjuncts(
						components,
						"the even halves are labels of T placed at z",
						"the odd halves are labels of the diagonal placed by «placement»",
						"«paired» multiplies the two placed coefficients")
					product := a.Have(
						"so «paired» has T's coefficient at the even halves times the diagonal's at the odd halves",
						"«paired».coeff(y) = "+
							"T.coeff(λi k:num. y(z(i), 2 * num_pair(i, k))) * "+
							"«diagonal».coeff(λi k:num. y(«placement»(i), 2 * num_pair(i, k) + 1))",
						By(
							halves[2],
							halves[0],
							halves[1],
							At(
								index_placement.GroupLabelCoefficient,
								ring,
								T,
								z,
								a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). λk:num. y(s, 2 * k)")),
							At(
								index_placement.GroupLabelCoefficient,
								ring,
								diagonal,
								placement,
								a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). λk:num. y(s, 2 * k + 1)")),
							field.FieldRingDef,
							module_record.RingMulDef))
					relabeled := a.Have(
						"each relabeled label is a label of F placed",
						"∀s:(num → real). «relabel»(s, y(s)) ∈ «placed».labels(s)",
						By(labelsF, pairedChoice, At(into, K, m, q, z, Z, x, J, T, F)))
					shifted := a.Have(
						"leg by leg, the relabeled labels read at «placement» are the shifted pair of the halves",
						"(λi k:num. «relabel»(«placement»(i), y(«placement»(i)), num_pair(i, k))) = "+
							"«shifted»(λi k:num. y(z(i), 2 * num_pair(i, k)), "+
							"    λi k:num. y(«placement»(i), 2 * num_pair(i, k) + 1))",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.FixAs[Nat]("k")
							b.Cases(b.TermAs[Bool]("i < m"))
							b.When(
								"below m both read the even half at z(i)",
								func(c *Argument, below Fact) {
									c.Show(
										"«placement» places i at z(i)",
										Simp(Fwd(index_placement.LabelPackEval)),
										By(below))
								})
							b.Otherwise(
								"from m on",
								func(c *Argument, notBelow Fact) {
									c.Cases(c.TermAs[Bool]("m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z"))
									c.When(
										"a pad: both shift back by the tap at the pad's site, z(J(c)) = c",
										func(d *Argument, pad Fact) {
											padSite := d.Have(
												"the pad stands where its leg does",
												"«placement»(i) = z(i - (m + 1))",
												ByArith(notBelow, pad))
											d.Show(
												"the tap at the pad's site is read at the leg J taps it with",
												Simp(Fwd(index_placement.LabelPackEval)),
												By(notBelow, pad, padSite, taps.At(d.TermAs[Fun[Nat, Real]]("z(i - (m + 1))"))))
										})
									c.Otherwise(
										"elsewhere both read the odd half",
										func(d *Argument, notPad Fact) {
											d.Show(
												"the odd half at «placement»(i)",
												Simp(Fwd(index_placement.LabelPackEval)),
												By(notBelow, notPad))
										})
								})
						}))
					evenChoice := a.Have(
						"the even halves read at each leg are a choice of T's labels",
						"∀i:num. (λk:num. y(z(i), 2 * num_pair(i, k))) ∈ T.labels(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							site := b.TermAs[Fun[Nat, Real]]("z(i)")
							fibre := b.Have(
								"at the site of i the even half unpacks to a choice of the legs placed there",
								"(λl j:num. y(z(i), 2 * num_pair(l, j))) ∈ "+
									"indexed_functions({l:num | z(l) = z(i)}, λl:num. λk:num. 0, T.labels)",
								By(
									halves[0].At(site),
									At(unpacked, ring, T, z, site, b.TermAs[Fun[Nat, Nat]]("λk:num. y(z(i), 2 * k)"))))
							b.Show(
								"i is one of those legs",
								By(
									fibre,
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(
											TypeBinder.BindA[Fun[Nat, Nat]](),
											TypeBinder.BindI[Nat]()),
										b.TermAs[Set[Nat]]("{l:num | z(l) = z(i)}"),
										b.TermAs[Op[Nat]]("λl:num. λk:num. 0"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("T.labels"),
										i,
										b.TermAs[Op[Nat]]("λl j:num. y(z(i), 2 * num_pair(l, j))"))))
						}))
					oddChoice := a.Have(
						"the odd halves read at each leg are a choice of the diagonal's labels",
						"∀i:num. (λk:num. y(«placement»(i), 2 * num_pair(i, k) + 1)) ∈ «diagonal».labels(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							site := b.TermAs[Fun[Nat, Real]]("«placement»(i)")
							fibre := b.Have(
								"at the site of i the odd half unpacks to a choice of the legs placed there",
								"(λl j:num. y(«placement»(i), 2 * num_pair(l, j) + 1)) ∈ "+
									"indexed_functions({l:num | «placement»(l) = «placement»(i)}, "+
									"    λl:num. λk:num. 0, "+
									"    «diagonal».labels)",
								By(
									halves[1].At(site),
									At(
										unpacked,
										ring,
										diagonal,
										placement,
										site,
										b.TermAs[Fun[Nat, Nat]]("λk:num. y(«placement»(i), 2 * k + 1)"))))
							b.Show(
								"i is one of those legs",
								By(
									fibre,
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(
											TypeBinder.BindA[Fun[Nat, Nat]](),
											TypeBinder.BindI[Nat]()),
										b.TermAs[Set[Nat]]("{l:num | «placement»(l) = «placement»(i)}"),
										b.TermAs[Op[Nat]]("λl:num. λk:num. 0"),
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«diagonal».labels"),
										i,
										b.TermAs[Op[Nat]]("λl j:num. y(«placement»(i), 2 * num_pair(l, j) + 1)"))))
						}))
					a.Show(
						"F placed has, at the relabeled labels, F's coefficient "+
							"at the shifted pair: T's times the diagonal's",
						By(
							product,
							shiftedCoefficients.At(
								a.TermAs[Op[Nat]]("λi k:num. y(z(i), 2 * num_pair(i, k))"),
								a.TermAs[Op[Nat]]("λi k:num. y(«placement»(i), 2 * num_pair(i, k) + 1)")),
							evenChoice,
							oddChoice,
							shifted,
							relabeled,
							At(
								index_placement.GroupLabelCoefficient,
								ring,
								F,
								placement,
								a.TermAs[Fun2[Fun[Nat, Real], Nat, Nat]]("λs:(num → real). «relabel»(s, y(s))"))))
				})
			onto := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀m q:num. " +
					"∀z:(num → num → real). " +
					"∀Z:set(num → real). " +
					"∀x:(num → real). " +
					"∀J:((num → real) → num). " +
					"∀T F:site_tensor(A, num). " +
					"∀s:(num → real). " +
					"∀w:(num → num).",
				Hypotheses: []string{
					"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
					"∀c:(num → real). c ∈ Z ⇒ J(c) < m ∧ z(J(c)) = c",
					"∀i:num. F.labels(i) = COND(i < m, T.labels(i), «diagonal».labels(i))",
					"w ∈ «placed».labels(s)",
				},
				Conclusion: "∃u:(num → num). u ∈ «paired».labels(s) ∧ «relabel»(s, u) = w",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real],
					J *Arrow[Fun[Nat, Real], Nat],
					T, F *Expr[SiteTensor[A, Nat]],
					s *Arrow[Nat, Real],
					w *Arrow[Nat, Nat],
					onT, taps, labelsF, label Fact,
				) {
					_, packed := a.Unpack(a.Simplified(label, Fwd(index_placement.SiteGroupLabel)), "y")
					yParts := a.Conjuncts(
						packed,
						"y is a choice of F's labels on the legs placed at s",
						"w is its pack")
					yAt := a.Have(
						"leg by leg, y carries a label of F at a leg placed at s and the empty label elsewhere",
						"∀i:num. («placement»(i) = s ⇒ y(i) ∈ F.labels(i)) ∧ («placement»(i) ≠ s ⇒ y(i) = (λk:num. 0))",
						ByIndex(yParts[0]))
					t, tDef := a.LetAs[Op[Nat]]("t", "λi:num. COND(i < m, y(i), λk:num. 0)")
					e, eDef := a.LetAs[Op[Nat]](
						"e",
						"λi:num. "+
							"    COND(i < m, λk:num. 0, COND(«padAt»(s, i), number_label(«forth»(y(i, 0), y(J(s), 0))), y(i)))")
					tAt := a.Have(
						"t carries T's labels on the legs z places at s and the empty label elsewhere",
						"∀i:num. (z(i) = s ⇒ t(i) ∈ T.labels(i)) ∧ (z(i) ≠ s ⇒ t(i) = (λk:num. 0))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < m"))
							b.When(
								"below m, t is y, and «placement» places i where z does",
								func(c *Argument, below Fact) {
									c.Show(
										"F has T's labels there",
										By(below, tDef, labelsF.At(i), yAt.At(i)))
								})
							b.Otherwise(
								"from m on, t carries the empty label, the one label of T past its legs",
								func(c *Argument, notBelow Fact) {
									c.Show(
										"T is a tensor on the legs below m",
										BySets(
											notBelow,
											tDef,
											onT,
											At(
												site_tensor.OnOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
												c.TermAs[RingOps[A]]("field_ring(K)"),
												c.TermAs[Set[Nat]]("{j:num | j < m}"),
												T,
												i)))
								})
						}))
					eAt := a.Have(
						"e carries the diagonal's labels on the legs placed at s and the empty label elsewhere",
						"∀i:num. "+
							"    («placement»(i) = s ⇒ e(i) ∈ «diagonal».labels(i)) ∧ "+
							"    («placement»(i) ≠ s ⇒ e(i) = (λk:num. 0))",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i < m"))
							b.When(
								"below m, e carries the empty label, the one label of the diagonal off the letter legs",
								func(c *Argument, below Fact) {
									offLetters := c.Have(
										"i is no letter leg",
										"i ∉ «letters»",
										ByArith(below))
									zeroLabel := c.Have(
										"so the diagonal has the empty label alone there",
										"«diagonal».labels(i) = {λk:num. 0}",
										By(offLetters, site_tensor.SiteDiagonalDef))
									eZero := c.Have(
										"and e carries it",
										"e(i) = (λk:num. 0)",
										By(below, eDef))
									c.Show(
										"either way e is the empty label there",
										BySets(zeroLabel, eZero))
								})
							b.Otherwise(
								"from m on",
								func(c *Argument, notBelow Fact) {
									c.Cases(c.TermAs[Bool]("«padAt»(s, i)"))
									c.When(
										"a pad at s: e carries y's letter shifted forward by the tap",
										func(d *Argument, pad Fact) {
											padSite := d.Have(
												"the pad stands at s",
												"«placement»(i) = s",
												ByArith(pad))
											letterLabels := d.Have(
												"the diagonal has the q letters there",
												"«diagonal».labels(i) = number_labels(q)",
												By(pad, site_tensor.SiteDiagonalDef))
											labelsAt := d.Have(
												"and so has F",
												"F.labels(i) = number_labels(q)",
												By(notBelow, pad, labelsF.At(i), site_tensor.SiteDiagonalDef))
											letter := d.Have(
												"so y carries a letter c below q there",
												"∃c:num. c < q ∧ y(i) = number_label(c)",
												BySets(padSite, labelsAt, yAt.At(i)))
											cTerm, cFacts := d.UnpackAs[Nat](letter, "c")
											eValue := d.Have(
												"e carries c shifted forward by the tap of y at J(s)",
												"e(i) = number_label(«forth»(c, y(J(s), 0)))",
												By(notBelow, pad, eDef, cFacts, At(site_tensor.NumberLabelDef, cTerm, d.TermAs[Nat]("0"))))
											forthBelow := d.Have(
												"a letter below q",
												"«forth»(c, y(J(s), 0)) < q",
												ByArith(cFacts))
											d.Show(
												"one of the q letters",
												Simp(Fwd(eValue), Fwd(letterLabels), Fwd(padSite)),
												BySets(forthBelow))
										})
									c.Otherwise(
										"off the pads at s, e is y, and F has the diagonal's labels",
										func(d *Argument, notPad Fact) {
											same := d.Have(
												"e is y there, and F's labels are the diagonal's",
												"e(i) = y(i) ∧ F.labels(i) = «diagonal».labels(i)",
												By(notBelow, notPad, eDef, labelsF.At(i)))
											d.Show(
												"y carries F's labels on the legs placed at s",
												By(same, yAt.At(i)))
										})
								})
						}))
					choices := a.Have(
						"so t and e are choices of labels of the legs placed at s",
						"t ∈ indexed_functions({i:num | z(i) = s}, λi:num. λk:num. 0, T.labels) ∧ "+
							"e ∈ indexed_functions({i:num | «placement»(i) = s}, λi:num. λk:num. 0, «diagonal».labels)",
						Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
						BySets(tAt, eAt))
					packs := a.Have(
						"their packs are labels of T placed at z and of the diagonal placed by «placement»",
						"label_pack(t) ∈ site_group(field_ring(K), T, z).labels(s) ∧ "+
							"label_pack(e) ∈ site_group(field_ring(K), «diagonal», «placement»).labels(s)",
						By(choices, index_placement.SiteGroupLabelPack))
					pairIn := a.Have(
						"so the pair of the packs is a label of «paired»",
						"label_pair(label_pack(t), label_pack(e)) ∈ «paired».labels(s)",
						By(packs, pairLabel))
					merge := a.Have(
						"merging t and e gives y back: a letter shifted forward and back again is itself",
						"«merged»(s, t, e) = y",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.FixAs[Nat]("k")
							b.Cases(b.TermAs[Bool]("i < m"))
							b.When(
								"below m the merge is t, which is y",
								func(c *Argument, below Fact) {
									c.Show(
										"t is y below m",
										By(below, tDef))
								})
							b.Otherwise(
								"from m on",
								func(c *Argument, notBelow Fact) {
									c.Cases(c.TermAs[Bool]("«padAt»(s, i)"))
									c.When(
										"a pad at s: back undoes forth",
										func(d *Argument, pad Fact) {
											padLeg := d.Have(
												"the pad stands at s, is a letter leg, and s is tapped below m",
												"«placement»(i) = s ∧ i ∈ «letters» ∧ J(s) < m",
												ByArith(pad, taps.At(s)))
											labelsAt := d.Have(
												"F has the q letters there",
												"F.labels(i) = number_labels(q)",
												By(notBelow, padLeg, labelsF.At(i), site_tensor.SiteDiagonalDef))
											letter := d.Have(
												"so y carries a letter c below q there",
												"∃c:num. c < q ∧ y(i) = number_label(c)",
												BySets(labelsAt, padLeg, yAt.At(i)))
											cTerm, cFacts := d.UnpackAs[Nat](letter, "c")
											forthTerm := d.TermAs[Nat]("«forth»(c, y(J(s), 0))")
											zero := d.TermAs[Nat]("0")
											eLetter := d.Have(
												"e carries c shifted forward",
												"e(i, 0) = «forth»(c, y(J(s), 0))",
												By(
													notBelow,
													pad,
													eDef,
													cFacts,
													At(site_tensor.NumberLabelDef, cTerm, zero),
													At(site_tensor.NumberLabelDef, forthTerm, zero)))
											backForth := d.Have(
												"shifting back by the same tap returns c",
												"«back»(«forth»(c, y(J(s), 0)), y(J(s), 0)) = c",
												ByArith(cFacts))
											tTap := d.Have(
												"t reads y's tap at J(s), a leg below m",
												"t(J(s), 0) = y(J(s), 0)",
												By(padLeg, tDef))
											d.Show(
												"the merge carries c, which is y's letter",
												Simp(Fwd(eLetter), Fwd(tTap), Fwd(backForth)),
												By(pad, cFacts))
										})
									c.Otherwise(
										"off the pads at s the merge is e, which is y",
										func(d *Argument, notPad Fact) {
											d.Show(
												"e is y there",
												By(notBelow, notPad, eDef))
										})
								})
						}))
					a.Take(a.TermAs[Fun[Nat, Nat]]("label_pair(label_pack(t), label_pack(e))"))
					a.Show(
						"the pair relabels to the pack of the merge, which is w",
						By(pairIn, merge, yParts[1], At(relabelPair, m, q, z, Z, J, s, t, e)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					m, q *Expr[Nat],
					z *Arrow2[Nat, Nat, Real],
					Z *Expr[Set[Fun[Nat, Real]]],
					x *Arrow[Nat, Real],
					J *Arrow[Fun[Nat, Real], Nat],
					T, F *Expr[SiteTensor[A, Nat]],
					onT, taps, labelsF, shiftedCoefficients Fact,
				) {
					a.Show(
						"«relabel» maps the labels at each site into F's, onto them, and keeps coefficients",
						Simp(Fwd(site_tensor.SiteRelabelingDef)),
						By(
							onT,
							taps,
							labelsF,
							shiftedCoefficients,
							At(into, K, m, q, z, Z, x, J, T, F),
							At(onto, K, m, q, z, Z, x, J, T, F),
							At(coefficients, K, m, q, z, Z, x, J, T, F)))
				})
		}),
})}
