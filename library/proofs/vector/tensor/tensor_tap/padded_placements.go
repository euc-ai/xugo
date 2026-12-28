// padded_placements.go — the padded tensor placed with its tap at a point a of Z and its pads moved
// by a vector v: the value of T plus the width of Z times log q.
//
// The padded tensor placed with its tap at b and its pads moved by b - a, a point a of Z: the value
// of T with one tap at b plus the width of Z times log q.
//
// The padded tensor placed with its tap at a point x of the plane and its pads at the sites they
// copy: the value of T plus the width of Z with x times log q.

package tensor_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedPlacementShift — the padded tensor, its pads placed at the points of Z moved by v and its
// letter leg m at a, has the value of T plus the width of Z times log q. At a, where the leg j₀ of T
// reads g, moving the letter of m back by g modulo q turns the padded tensor into T set beside the
// diagonal of q letters on the pads (tensor_functional.LegRelabeledValue, the coefficients agreeing); the two blocks
// add (tensor_functional.JuxtaposedPlacedValue), the diagonal is priced at the width of its sites (tensor_functional.GroupedDiagonalValue),
// and those sites are Z moved by v, a being (a - v) + v, which has the width of Z (PlaneWidthTranslate).
var PaddedPlacementShift = paddedPlacementShiftThm{family.Add(registry.ProofEntry{
	Name: "PaddedPlacementShift",
	Key:  "prop_3205405a17fcc657",
	Reading: "With explicit taps of g, a value below q, at the sites of a finite " +
		"set Z, the tensor T beside a one-time pad of q letters, the copies of the " +
		"pad at the sites of Z moved by v and g plus the pad tapped at a point a of " +
		"Z with a - v in Z, has the value of T plus the width of Z times log q.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a v:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"(λk:num. a(k) - v(k)) ∈ Z",
			"v ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), " +
			"        «padded», " +
			"        λj:num. COND(j < m, z(j), COND(j = m, a, λk:num. z(j - (m + 1), k) + v(k))))) = " +
			"p(site_group(field_ring(K), T, z)) + plane_width(Z) * log(&q)",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The placement of the padded tensor's legs.
			{Name: "placement", Text: "λj:num. " +
				"    COND(j < m, z(j), COND(j = m, a, λk:num. z(j - (m + 1), k) + v(k)))"},
			// The letter legs in the diagonal's own numbering: 0 for the tap m, and k for the pad of the
			// leg k - 1 standing in Z.
			{Name: "letterLegs", Text: "{k:num | k < m + 1 ∧ (k = 0 ∨ z(k - 1) ∈ Z)}"},
			{Name: "letterDiagonal", Text: "site_diagonal(field_ring(K), «letterLegs», number_labels(q))"},
			// T beside the diagonal of q letters on the letter legs.
			{Name: "beside", Text: "site_juxtapose(field_ring(K), m, T, «letterDiagonal»)"},
			// The sites of the diagonal's legs: a for the letter leg, z(k - 1) moved by v for a pad.
			{Name: "padSites", Text: "λk:num. COND(k = 0, a, λl:num. z(k - 1, l) + v(l))"},
			// The letter c moved by h modulo q, for h below q, and moved back.
			{Name: "step", Text: "λh c:num. COND(h < q, «cycle»(h, c), c)"},
			{Name: "unstep", Text: "λh e:num. COND(h < q, COND(h ≤ e, e - h, e + q - h), e)"},
			// Z moved by v.
			{Name: "shifted", Text: "{λk:num. u(k) + v(k) | u | u ∈ Z}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// T set beside the diagonal of q letters on the pads has at a choice t of its labels the
		// coefficient of the padded tensor at t with the letter of m moved by g, when the leg i reads g
		// on T's support and g is below q there. Both coefficients are T's at the cut of t where the
		// pads of the legs in Z repeat the letter of m, and zero elsewhere: the diagonal reads its
		// letters equal; the padded tensor reads its letter of m as g + c modulo q with each pad c,
		// which pins c to the letter of m, moving a letter by g modulo q being one-to-one.
		lettersCoefficient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀m q i:num. " +
				"∀T:site_tensor(A, num). " +
				"∀z:(num → num → real). " +
				"∀g:((num → num → num) → num). " +
				"∀Z:set(num → real). " +
				"∀t:(num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
				"i < m",
				"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ y(i) = number_label(g(y))",
				"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
				"∀j:num. t(j) ∈ «beside».labels(j)",
			},
			Conclusion: "«beside».coeff(t) = «padded».coeff(«moved»)",
			Abbrev: Abbrev{
				// t with the letter of m moved by the letter of i.
				{Name: "moved", Text: "λj:num. λk:num. COND(j = m ∧ k = 0, «step»(t(i, 0), t(m, 0)), t(j, k))"},
				// The pads of the legs in Z repeat the label of m.
				{Name: "agree", Text: "∀j:num. j < m ∧ z(j) ∈ Z ⇒ t(m + 1 + j) = t(m)"},
				// The diagonal's condition at t past m: one letter at every pad, the empty label elsewhere.
				{Name: "diagonalReads", Text: "∃l:(num → num). " +
					"    l ∈ number_labels(q) ∧ (λj:num. t(m + j)) = (λs:num. COND(s ∈ «letterLegs», l, λk:num. 0))"},
				// The padded tensor's condition at «moved», its components read.
				{Name: "padReads", Text: "(∃c:num. " +
					"    c < q ∧ " +
					"    (λk:num. COND(k = 0, «step»(t(i, 0), t(m, 0)), t(m, k))) = " +
					"    number_label(«cycle»(g(«cut»(t)), c)) ∧ " +
					"    (∀j:num. " +
					"        j < m ∧ z(j) ∈ Z ⇒ " +
					"        (λk:num. COND(m + 1 + j = m ∧ k = 0, «step»(t(i, 0), t(m, 0)), t(m + 1 + j, k))) = " +
					"        number_label(c))) ∧ " +
					"(∀j:num. " +
					"    m < j ∧ (¬(j < m + 1 + m) ∨ z(j - (m + 1)) ∉ Z) ⇒ " +
					"    (λk:num. COND(j = m ∧ k = 0, «step»(t(i, 0), t(m, 0)), t(j, k))) = (λk:num. 0))"},
			},
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			m, q, i *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			g *Arrow[Fun2[Nat, Nat, Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			t *Arrow2[Nat, Nat, Nat],
			isField field.FieldFact[on.K],
			onT, iBelow, reading, gBelow, choice Fact,
		) {
			ring := field.RingOn.Read(isField)
			labels := a.Have(
				"the letters have T's labels below m, the q letters "+
					"at the pads past m, and the empty label elsewhere",
				"«beside».labels = "+
					"(λj:num. COND(j < m, T.labels(j), COND(j - m ∈ «letterLegs», number_labels(q), {λk:num. 0})))",
				Simp(
					Fwd(tensor_family.SiteJuxtaposeDef),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteLabelsDef)),
				Basic())
			lettersAtM := a.Have(
				"the leg m is the pad 0, with the q letters",
				"«beside».labels(m) = number_labels(q)",
				Simp(
					Fwd(tensor_family.SiteJuxtaposeDef),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteLabelsDef)),
				ByArith())
			letterM := a.Have(
				"so t carries a letter at m",
				"t(m) ∈ number_labels(q)",
				BySets(choice.At(m), lettersAtM))
			letter := a.Have(
				"the letter t(m, 0), below q",
				"t(m, 0) < q ∧ t(m) = number_label(t(m, 0))",
				By(letterM, site_tensor.NumberLabelsDef, site_tensor.NumberLabelDef))
			zeros := a.Have(
				"past m, off the pads, t is the empty label",
				"∀j:num. m < j ∧ ¬(j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z) ⇒ t(j) = (λk:num. 0)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					off := b.Assume()
					offset := b.Have(
						"j - m is a diagonal leg past 0 that is no pad",
						"j - m - 1 = j - (m + 1) ∧ ¬(j - m = 0) ∧ (j - m < m + 1 ⇔ j < m + 1 + m) ∧ ¬(j < m)",
						ByArith(off))
					parts := b.Conjuncts(
						offset,
						"its offset",
						"past 0",
						"the bound",
						"past T's legs")
					offsetIs, notZero, inRange, pastT := parts[0], parts[1], parts[2], parts[3]
					trivial := b.Have(
						"so the letters have the empty label alone at j",
						"«beside».labels(j) = {λk:num. 0}",
						labels.Rw(),
						By(pastT, notZero, inRange, offsetIs, off))
					b.Show(
						"which t carries",
						BySets(choice.At(j), trivial))
				}))
			coefficientIn := a.Have(
				"T's coefficient at the cut of t lies in K",
				"T.coeff(«cut»(t)) ∈ K.carrier",
				By(onT, site_tensor.OnCoeffIn.Read(ring), field.FieldRingDef))
			diagonalAgrees := a.Have(
				"the diagonal reads one letter at all the pads exactly "+
					"where the pads of the legs in Z repeat the letter of m",
				"«diagonalReads» ⇔ «agree»",
				Derive(func(b *Argument) {
					b.Iff()
					b.Forward(
						"a letter l read at every pad is read at the pad 0, the letter of m",
						func(c *Argument, reads Fact) {
							_, diagonal := c.Unpack(reads, "l")
							parts := c.Conjuncts(
								diagonal,
								"l is a letter",
								"t reads l at the pads")
							readsL := parts[1]
							c.FixAs[Nat]("j")
							pad := c.Assume()
							offset := c.Have(
								"1 + j is a pad, and m + (1 + j) the index of its leg",
								"m + (1 + j) = m + 1 + j ∧ m + 0 = m ∧ 1 + j - 1 = j ∧ 1 + j < m + 1 ∧ ¬(1 + j = 0) ∧ 0 < m + 1",
								ByArith(pad))
							pointwise := c.Have(
								"past m, t reads l at the pads and the empty label off them",
								"∀s:num. t(m + s) = COND(s ∈ «letterLegs», l, λk:num. 0)",
								By(readsL))
							c.Show(
								"both read l, at the pads 0 and 1 + j",
								By(pointwise.At(c.TermAs[Nat]("0")), pointwise.At(c.TermAs[Nat]("1 + j")), pad, offset))
						})
					b.Backward(
						"where the pads agree, the diagonal reads the letter t(m)",
						func(c *Argument, agree Fact) {
							c.Take(c.TermAs[Fun[Nat, Nat]]("t(m)"))
							same := c.Have(
								"past m, t reads t(m) at the pads and the empty label off them",
								"(λj:num. t(m + j)) = (λs:num. COND(s ∈ «letterLegs», t(m), λk:num. 0))",
								Funext(),
								Derive(func(d *Argument) {
									d.FixAs[Nat]("j")
									d.FixAs[Nat]("k")
									d.Cases(d.TermAs[Bool]("j = 0"))
									d.When(
										"at 0 both read t(m)",
										func(e *Argument, atZero Fact) {
											e.Show(
												"the pad 0",
												atZero.Rw(),
												ByArith())
										})
									d.Otherwise(
										"past 0, the pad of the leg j - 1 or no pad",
										func(e *Argument, pastZero Fact) {
											offset := e.Have(
												"m + j is the index m + 1 + (j - 1)",
												"m + 1 + (j - 1) = m + j ∧ "+
													"m < m + j ∧ "+
													"m + j - (m + 1) = j - 1 ∧ "+
													"(m + j < m + 1 + m ⇔ j - 1 < m) ∧ "+
													"(j < m + 1 ⇔ j - 1 < m)",
												ByArith(pastZero))
											e.Cases(e.TermAs[Bool]("j - 1 < m ∧ z(j - 1) ∈ Z"))
											e.When(
												"the pad of a leg in Z repeats t(m)",
												func(f *Argument, pad Fact) {
													f.Show(
														"as the pads agree",
														By(pastZero, agree.At(f.TermAs[Nat]("j - 1")), pad, offset))
												})
											e.Otherwise(
												"no pad, so the empty label",
												func(f *Argument, noPad Fact) {
													f.Show(
														"t is the empty label there",
														By(pastZero, noPad, zeros.At(f.TermAs[Nat]("m + j")), offset))
												})
										})
								}))
							c.Show(
								"t(m) is a letter",
								By(letterM, same))
						})
				}))
			lettersValue := a.Have(
				"the letters read T's coefficient at the cut of t where the pads agree, and zero elsewhere",
				"«beside».coeff(t) = COND(«agree», T.coeff(«cut»(t)), K.zero)",
				Simp(
					Fwd(tensor_family.SiteJuxtaposeDef),
					Fwd(site_tensor.SiteDiagonalDef),
					Fwd(site_tensor.SiteCoeffDef)),
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("«agree»"))
					b.When(
						"where the pads agree, the diagonal's coefficient is one",
						func(c *Argument, agree Fact) {
							reads := c.Have(
								"the diagonal reads its letter at every pad",
								"«diagonalReads»",
								By(diagonalAgrees, agree))
							c.Show(
								"T's coefficient times one",
								ByArith(isField, agree, reads, coefficientIn))
						})
					b.Otherwise(
						"where they do not, it is zero",
						func(c *Argument, differ Fact) {
							vanish := c.Have(
								"both conditions fail",
								"COND(«diagonalReads», K.one, K.zero) = K.zero ∧ COND(«agree», T.coeff(«cut»(t)), K.zero) = K.zero",
								By(differ, diagonalAgrees))
							parts := c.Conjuncts(
								vanish,
								"the diagonal reads zero",
								"so does the right side")
							diagonalZero, rightZero := parts[0], parts[1]
							c.Show(
								"T's coefficient times zero",
								rightZero.Rw(),
								diagonalZero.Rw(),
								ByArith(isField, coefficientIn))
						})
				}))
			cutMoved := a.Have(
				"moving the letter of m leaves the cut of t",
				"«cut»(«moved») = «cut»(t)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.FixAs[Nat]("k")
					b.Cases(b.TermAs[Bool]("j < m"))
					b.When(
						"a leg of T is not m",
						func(c *Argument, below Fact) {
							c.Show(
								"its label is kept",
								ByArith(below))
						})
					b.Otherwise(
						"past T's legs the cut reads the empty label",
						func(c *Argument, past Fact) {
							c.Show(
								"on both sides",
								By(past))
						})
				}))
			paddedValue := a.Have(
				"the padded tensor at the moved t reads the same",
				"«padded».coeff(«moved») = COND(«agree», T.coeff(«cut»(t)), K.zero)",
				Simp(Fwd(site_tensor.SiteCoeffDef)),
				cutMoved.Rw(),
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("T.coeff(«cut»(t)) = K.zero"))
					b.When(
						"where T's coefficient is zero both sides are",
						func(c *Argument, vanishes Fact) {
							c.Show(
								"zero",
								vanishes.Rw(),
								Basic())
						})
					b.Otherwise(
						"elsewhere the leg i reads g below q, and the pad of the padded tensor is the letter of m",
						func(c *Argument, support Fact) {
							read := c.Have(
								"the leg i of t reads g at the cut of t",
								"g(«cut»(t)) < q ∧ t(i, 0) = g(«cut»(t))",
								By(
									site_tensor.NumberLabelDef,
									support,
									gBelow.At(c.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(t)")),
									reading.At(c.TermAs[Fun2[Nat, Nat, Nat]]("«cut»(t)")),
									iBelow))
							movedLetter := c.Have(
								"so the moved letter of m is t(m, 0) moved by g",
								"(λk:num. COND(k = 0, «step»(t(i, 0), t(m, 0)), t(m, k))) = "+
									"number_label(«cycle»(g(«cut»(t)), t(m, 0)))",
								Funext(),
								By(site_tensor.NumberLabelDef, read, letter))
							c.Cases(c.TermAs[Bool]("«agree»"))
							c.When(
								"where the pads agree, the padded tensor's pad is t(m, 0)",
								func(d *Argument, agree Fact) {
									letterPad := d.Have(
										"the letter of m is the pad t(m, 0) moved by g, and each pad of a leg in Z is t(m, 0)",
										"∃c:num. "+
											"    c < q ∧ "+
											"    (λk:num. COND(k = 0, «step»(t(i, 0), t(m, 0)), t(m, k))) = "+
											"    number_label(«cycle»(g(«cut»(t)), c)) ∧ "+
											"    (∀j:num. "+
											"        j < m ∧ z(j) ∈ Z ⇒ "+
											"        (λk:num. COND(m + 1 + j = m ∧ k = 0, «step»(t(i, 0), t(m, 0)), t(m + 1 + j, k))) = "+
											"        number_label(c))",
										Derive(func(e *Argument) {
											e.Take(e.TermAs[Nat]("t(m, 0)"))
											notM := e.Have(
												"no pad is the leg m",
												"∀j:num. ¬(m + 1 + j = m)",
												ByArith())
											e.Show(
												"as the pads agree",
												By(notM, agree, movedLetter, letter))
										}))
									zeroPast := d.Have(
										"past m, off the pads, the moved t is the empty label",
										Statement{
											Binders: "∀j:num.",
											Hypotheses: []string{
												"m < j",
												"¬(j < m + 1 + m) ∨ z(j - (m + 1)) ∉ Z",
											},
											Conclusion: "(λk:num. COND(j = m ∧ k = 0, «step»(t(i, 0), t(m, 0)), t(j, k))) = (λk:num. 0)",
										},
										Derive(func(e *Argument) {
											j := e.FixAs[Nat]("j")
											off := e.Assume()
											notM := e.Have(
												"j is not m",
												"¬(j = m)",
												ByArith(off))
											e.Show(
												"t is the empty label there",
												By(notM, zeros.At(j), off))
										}))
									padReads := d.Have(
										"so the padded tensor's condition holds",
										"«padReads»",
										By(letterPad, zeroPast))
									d.Show(
										"both read T's coefficient",
										By(agree, padReads))
								})
							c.Otherwise(
								"where they do not, the padded tensor's condition fails",
								func(d *Argument, differ Fact) {
									d.Cases(d.TermAs[Bool]("«padReads»"))
									d.When(
										"a pad c would make the pads agree",
										func(e *Argument, padReads Fact) {
											parts := e.Conjuncts(
												padReads,
												"the pad c",
												"zero past the pads")
											padLetter := parts[0]
											_, padded := e.Unpack(padLetter, "c")
											padParts := e.Conjuncts(
												padded,
												"c is a letter",
												"the letter of m is c moved by g",
												"each pad of a leg in Z is c")
											cLetter, letterMoved, padsAreC := padParts[0], padParts[1], padParts[2]
											sameCycle := e.Have(
												"g moves c and t(m, 0) to one letter",
												"«cycle»(g(«cut»(t)), t(m, 0)) = «cycle»(g(«cut»(t)), c)",
												By(movedLetter, letterMoved, site_tensor.NumberLabelInjective))
											samePad := e.Have(
												"moving letters below q by g is one-to-one, so c is t(m, 0)",
												"c = t(m, 0)",
												ByArith(cLetter, sameCycle, read, letter))
											agree := e.Have(
												"then the pads agree",
												"«agree»",
												Derive(func(f *Argument) {
													j := f.FixAs[Nat]("j")
													pad := f.Assume()
													notM := f.Have(
														"the pad of j is not the leg m",
														"¬(m + 1 + j = m)",
														ByArith())
													f.Show(
														"it carries the label of c, which is t(m)",
														By(notM, padsAreC.At(j), samePad, pad, letter))
												}))
											e.Show(
												"which they do not",
												By(differ, agree))
										})
									d.Otherwise(
										"so both read zero",
										func(e *Argument, notPadReads Fact) {
											e.Show(
												"zero",
												By(differ, notPadReads))
										})
								})
						})
				}))
			a.Show(
				"so the two coefficients agree",
				By(lettersValue, paddedValue))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			m, q *Expr[Nat],
			T *Expr[SiteTensor[A, Nat]],
			z *Arrow2[Nat, Nat, Real],
			g *Arrow[Fun2[Nat, Nat, Nat], Nat],
			Z *Expr[Set[Fun[Nat, Real]]],
			a, v *Expr[Fun[Nat, Real]],
			functional tensor_functional.TensorFunctionalFact[on.K],
			onT, nonzeroT, planeZ, taps, gBelow, aIn, backIn, planeV Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			readsZ := arg.Unfolded(taps, site_tensor.SiteExplicitTapsDef)
			finiteZ := arg.Have(
				"Z is finite, each of its points the site of one of the m legs of T",
				"finite(Z)",
				By(
					taps,
					site_tensor.SiteExplicitTapsFinite.At(arg.TermAs[RingOps[A]]("field_ring(K)"), m, T, z, g, Z)))
			j0, reads := arg.ObtainAs[Nat](
				"the leg j₀ of T standing at a, where T reads g",
				"∃j:num. "+
					"    j < m ∧ z(j) = a ∧ (∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ y(j) = number_label(g(y)))",
				By(aIn, readsZ.At(a)),
				Named("j₀"))
			reading := arg.Conjuncts(
				reads,
				"j₀ is a leg of T",
				"standing at a",
				"where T reads g")
			legJ0, atA, readsG := reading[0], reading[1], reading[2]
			y, support := arg.UnpackAs[Fun2[Nat, Nat, Nat]](
				arg.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "y")
			positive := arg.Have(
				"q is positive: g is below q where T is not zero",
				"0 < q",
				ByArith(support, gBelow.At(y)))
			padsBelow := arg.Have(
				"the pads are legs below m + 1",
				"«letterLegs» ⊆ {k:num | k < m + 1}",
				BySets())
			diagonal := arg.Have(
				"the diagonal of q letters on the pads is a nonzero tensor on the legs below m + 1",
				"site_tensor_on(field_ring(K), {k:num | k < m + 1}, «letterDiagonal») ∧ "+
					"site_nonzero(field_ring(K), «letterDiagonal»)",
				ByArith(
					positive,
					padsBelow,
					site_tensor.DiagonalOn.Read(ring),
					num_segment.FiniteBelowStrict,
					site_tensor.NumberLabelsCard.At(q),
					cardinality.CardEqZero.At(arg.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")),
					site_tensor.DiagonalNonzero,
					field.OneNotZeroOn.Read(isField)))
			relabeled := arg.Have(
				"moving the letter of m by g at a, where j₀ reads g, carries the letters onto the padded tensor",
				"p(site_group(field_ring(K), «padded», «placement»)) = "+
					"p(site_group(field_ring(K), «beside», «placement»))",
				Derive(func(stage *Argument) {
					keepsLetters := stage.Have(
						"moving a letter by h modulo q keeps the letters below q",
						"∀h c:num. c < q ⇒ «step»(h, c) < q",
						ByArith())
					reachesLetters := stage.Have(
						"and reaches every letter e below q, from e moved back by h",
						"∀h e:num. e < q ⇒ ∃c:num. c < q ∧ «step»(h, c) = e",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("h")
							b.FixAs[Nat]("e")
							small := b.Assume()
							b.Take(b.TermAs[Nat]("«unstep»(h, e)"))
							b.Show(
								"moved back and then forth, e is e again",
								ByArith(small))
						}))
					letters := stage.Have(
						"set beside T, a nonzero tensor on the legs below m + (m + 1)",
						"site_tensor_on(field_ring(K), {j:num | j < m + (m + 1)}, «beside») ∧ "+
							"site_nonzero(field_ring(K), «beside»)",
						By(
							onT,
							nonzeroT,
							diagonal,
							tensor_family.SiteJuxtaposeOn.Read(ring),
							tensor_family.SiteJuxtaposeNonzero.Read(field.FieldIntegralDomain.Read(isField))))
					labels := stage.Have(
						"the padded tensor has the labels of the letters: the q letters at m and at the pads past m",
						"«padded».labels = «beside».labels",
						Simp(
							Fwd(tensor_family.SiteJuxtaposeDef),
							Fwd(site_tensor.SiteDiagonalDef),
							Fwd(site_tensor.SiteLabelsDef)),
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.FixAs[Fun[Nat, Nat]]("w")
							b.Cases(b.TermAs[Bool]("j < m"))
							b.When(
								"a leg of T has T's labels in both",
								func(c *Argument, leg Fact) {
									c.Show(
										"T's labels",
										By(leg))
								})
							b.Otherwise(
								"past T's legs, the index j is the leg j - m of the diagonal",
								func(c *Argument, past Fact) {
									offset := c.Have(
										"j - m is 0 at m, and past m the pad of the leg j - (m + 1)",
										"j - m - 1 = j - (m + 1) ∧ "+
											"(j - m < m + 1 ⇔ j < m + 1 + m) ∧ "+
											"(j - m = 0 ⇔ j = m) ∧ "+
											"(m < j ⇔ ¬(j = m)) ∧ "+
											"0 < m + 1",
										ByArith(past))
									c.Show(
										"the q letters at the pads, the empty label elsewhere",
										By(past, offset))
								})
						}))
					paddedCoefficients := stage.Have(
						"the padded tensor's coefficients lie in K",
						"∀y:(num → num → num). «padded».coeff(y) ∈ K.carrier",
						By(
							isField,
							onT,
							gBelow,
							At(PaddedTensorOn, K, m, q, T, z, g, Z),
							site_tensor.OnCoeffIn.Read(ring),
							field.FieldRingDef))
					placementPlane := stage.Have(
						"every leg is placed in the plane: T's at z, m at a, the pads at points of Z moved by v",
						"∀j:num. j < m + (m + 1) ⇒ «placement»(j) ∈ vec_plane",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							below := b.Assume()
							b.Cases(b.TermAs[Bool]("j < m"))
							b.When(
								"a leg of T at z",
								func(c *Argument, leg Fact) {
									c.Show(
										"in the plane",
										By(planeZ, leg))
								})
							b.Otherwise(
								"m at a, a pad at a point of Z moved by v",
								func(c *Argument, past Fact) {
									c.Cases(c.TermAs[Bool]("j = m"))
									c.When(
										"m stands at a, the site of the leg j₀",
										func(d *Argument, atM Fact) {
											d.Show(
												"in the plane",
												By(Normalized, past, atM, planeZ.At(j0), legJ0, atA))
										})
									c.Otherwise(
										"a pad stands at the site of the leg j - (m + 1) moved by v",
										func(d *Argument, pad Fact) {
											leg := d.Have(
												"j - (m + 1) is a leg of T",
												"j - (m + 1) < m",
												ByArith(past, pad, below))
											d.Show(
												"a point of the plane moved by v",
												By(
													past,
													pad,
													planeZ.At(d.TermAs[Nat]("j - (m + 1)")),
													leg,
													planeV,
													At(euclidean.PlaneAdd, d.TermAs[Fun[Nat, Real]]("z(j - (m + 1))"), v)))
										})
								})
						}))
					sameSite := stage.Have(
						"j₀ and m are placed at one site, a",
						"«placement»(j₀) = «placement»(m)",
						ByArith(legJ0, atA))
					distinct := stage.Have(
						"m is a leg below m + (m + 1), and j₀ is not m",
						"m < m + (m + 1) ∧ j₀ ≠ m",
						ByArith(legJ0))
					lettersAtM := stage.Have(
						"the leg m of the letters carries the q letters",
						"«beside».labels(m) = number_labels(q)",
						Simp(
							Fwd(tensor_family.SiteJuxtaposeDef),
							Fwd(site_tensor.SiteDiagonalDef),
							Fwd(site_tensor.SiteLabelsDef)),
						ByArith())
					matched := stage.Have(
						"at a choice of their labels the letters read the "+
							"padded tensor's coefficient with the letter of m moved",
						Statement{
							Binders: "∀t:(num → num → num).",
							Hypotheses: []string{
								"∀j:num. t(j) ∈ «beside».labels(j)",
							},
							Conclusion: "«beside».coeff(t) = " +
								"«padded».coeff(λj:num. λk:num. COND(j = m ∧ k = 0, «step»(t(j₀, 0), t(m, 0)), t(j, k)))",
						},
						By(isField, onT, legJ0, readsG, gBelow, At(lettersCoefficient, K, m, q, j0, T, z, g, Z)))
					stage.Show(
						"relabeling one leg by a letter read beside it at its site keeps the value",
						By(
							functional,
							letters,
							labels,
							paddedCoefficients,
							placementPlane,
							distinct,
							sameSite,
							lettersAtM,
							keepsLetters,
							reachesLetters,
							matched,
							At(
								tensor_functional.LegRelabeledValue,
								K,
								ν,
								p,
								stage.TermAs[Set[Nat]]("{j:num | j < m + (m + 1)}"),
								m,
								j0,
								q,
								stage.TermAs[SiteTensor[A, Nat]]("«padded»"),
								stage.TermAs[SiteTensor[A, Nat]]("«beside»"),
								stage.TermAs[Fun2[Nat, Nat, Real]]("«placement»"),
								stage.TermAs[Op[Nat]]("«step»"))))
				}))
			padPlane := arg.Have(
				"the diagonal's legs are placed in the plane",
				"∀k:num. k < m + 1 ⇒ «padSites»(k) ∈ vec_plane",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("k = 0"))
					b.When(
						"the letter leg at a, the site of j₀",
						func(c *Argument, zero Fact) {
							c.Show(
								"in the plane",
								By(Normalized, zero, atA, planeZ.At(j0), legJ0))
						})
					b.Otherwise(
						"a pad at the site of the leg k - 1 moved by v",
						func(c *Argument, pad Fact) {
							leg := c.Have(
								"k - 1 is a leg of T",
								"k - 1 < m",
								ByArith(pad, below))
							c.Show(
								"a point of the plane moved by v",
								By(
									pad,
									planeZ.At(c.TermAs[Nat]("k - 1")),
									leg,
									planeV,
									At(euclidean.PlaneAdd, c.TermAs[Fun[Nat, Real]]("z(k - 1)"), v)))
						})
				}))
			juxtaposed := arg.Have(
				"T and the diagonal side by side have the sum of their values, each placed at its sites",
				"p(site_group(field_ring(K), «beside», «placement»)) = "+
					"p(site_group(field_ring(K), T, z)) + p(site_group(field_ring(K), «letterDiagonal», «padSites»))",
				Derive(func(stage *Argument) {
					placed := stage.Have(
						"the placement puts T's legs at z and the diagonal's past them at their sites",
						"«placement» = (λj:num. COND(j < m, z(j), «padSites»(j - m)))",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.FixAs[Nat]("k")
							offset := b.Have(
								"past T's legs, j - m is 0 at m and one more than the leg of a pad",
								"¬(j < m) ⇒ (j = m ⇔ j - m = 0) ∧ j - m - 1 = j - (m + 1)",
								ByArith())
							b.Show(
								"pointwise",
								By(offset))
						}))
					stage.Show(
						"the functional adds on two nonzero tensors placed side by side",
						By(
							functional,
							onT,
							nonzeroT,
							diagonal,
							planeZ,
							padPlane,
							placed,
							At(
								tensor_functional.JuxtaposedPlacedValue,
								K,
								ν,
								p,
								m,
								stage.TermAs[Nat]("m + 1"),
								T,
								stage.TermAs[SiteTensor[A, Nat]]("«letterDiagonal»"),
								z,
								stage.TermAs[Fun2[Nat, Nat, Real]]("«padSites»"))))
				}))
			diagonalValue := arg.Have(
				"the diagonal is priced at the width of its sites times log q",
				"p(site_group(field_ring(K), «letterDiagonal», «padSites»)) = "+
					"plane_width(image(«padSites», «letterLegs»)) * log(&q)",
				Derive(func(stage *Argument) {
					finitePads := stage.Have(
						"finitely many pads",
						"finite(«letterLegs»)",
						By(padsBelow, finite_set.FiniteSubset, num_segment.FiniteBelowStrict))
					onePad := stage.Have(
						"the legs below m + 1 include 0",
						"0 < m + 1",
						ByArith())
					nonemptyPads := stage.Have(
						"so 0 is a pad",
						"«letterLegs» ≠ ∅",
						BySets(onePad))
					padsPlane := stage.Have(
						"each placed in the plane",
						"∀k:num. k ∈ «letterLegs» ⇒ «padSites»(k) ∈ vec_plane",
						By(padsBelow, padPlane))
					stage.Show(
						"a diagonal of q letters placed in the plane is priced at the width of its sites times log q",
						By(
							functional,
							finitePads,
							nonemptyPads,
							padsPlane,
							positive,
							At(
								tensor_functional.GroupedDiagonalValue,
								K,
								ν,
								p,
								stage.TermAs[Set[Nat]]("«letterLegs»"),
								q,
								stage.TermAs[Fun2[Nat, Nat, Real]]("«padSites»"))))
				}))
			back := arg.Have(
				"a is a - v moved by v",
				"a = (λk:num. (a(k) - v(k)) + v(k))",
				Funext(),
				ByArith())
			sites := arg.Have(
				"the diagonal's sites are the points of Z moved by v",
				"image(«padSites», «letterLegs») = «shifted»",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("x")
					b.Iff()
					b.Forward(
						"a site of a pad is a point of Z moved by v",
						func(c *Argument, site Fact) {
							_, at := c.Unpack(c.Simplified(site, Fwd(set_basic.InImage)), "k")
							c.Cases(c.TermAs[Bool]("k = 0"))
							c.When(
								"the letter leg stands at a, which is a - v moved by v",
								func(d *Argument, zero Fact) {
									d.Show(
										"a - v is a point of Z",
										By(zero, at, back, backIn))
								})
							c.Otherwise(
								"a pad stands at z(k - 1) moved by v, a point of Z",
								func(d *Argument, pad Fact) {
									d.Show(
										"z(k - 1) is a point of Z",
										By(pad, at))
								})
						})
					b.Backward(
						"a point of Z moved by v is the site of the pad of the leg standing at it",
						func(c *Argument, moved Fact) {
							u, shift := c.UnpackAs[Fun[Nat, Real]](moved, "u")
							parts := c.Conjuncts(
								shift,
								"u is a point of Z",
								"x is u moved by v")
							uInZ, xMoved := parts[0], parts[1]
							_, leg := c.ObtainAs[Nat](
								"the leg of T standing at u",
								"∃j:num. j < m ∧ z(j) = u",
								By(uInZ, readsZ.At(u)),
								Named("j"))
							index := c.Have(
								"j + 1 is the pad of the leg j",
								"j + 1 - 1 = j ∧ j + 1 < m + 1 ∧ ¬(j + 1 = 0)",
								ByArith(leg))
							c.Show(
								"the site of the pad j + 1",
								By(
									index,
									leg,
									xMoved,
									uInZ,
									set_image.FunInImage.At(
										c.TermAs[Fun2[Nat, Nat, Real]]("«padSites»"),
										c.TermAs[Set[Nat]]("«letterLegs»"),
										c.TermAs[Nat]("j + 1"))))
						})
				}))
			width := arg.Have(
				"moving Z by v keeps its width",
				"plane_width(«shifted») = plane_width(Z)",
				Derive(func(stage *Argument) {
					nonemptyZ := stage.Have(
						"Z has the point a",
						"Z ≠ ∅",
						BySets(aIn))
					stage.Show(
						"translating a finite nonempty set keeps its width",
						By(finiteZ, nonemptyZ, At(tensor_mean_width.PlaneWidthTranslate, Z, v)))
				}))
			arg.Show(
				"so the padded tensor has the value of T plus the width of Z times log q",
				By(relabeled, juxtaposed, diagonalValue, sites, width))
		})
	}),
})}

// PaddedPlacementTap — T beside a one-time pad of q letters, its pads at the points of Z moved by
// b - a for a point a = z(j₀) of Z and its tap at b, has the value of T with one tap of g at b, plus
// the width of Z times log q. The pad of j₀ lands at b beside the tap: relabeling the tap's letter
// g + c modulo q by the pad letter c there gives back g (tensor_functional.LegRelabeledValue), which
// turns the padded tensor into T with one tap beside the diagonal of q letters on the pads
// (PaddedTapCoefficient), placed as that tensor is and at the points of Z moved by b - a. Side by side
// the two add (tensor_functional.JuxtaposedPlacedValue); the diagonal is worth the width of its sites
// times log q (tensor_functional.GroupedDiagonalValue), and Z moved by b - a has the width of Z
// (PlaneWidthTranslate).
var PaddedPlacementTap = paddedPlacementTapThm{family.Add(registry.ProofEntry{
	Name: "PaddedPlacementTap",
	Key:  "prop_ae0f696bfc9991f8",
	Reading: "With explicit taps of g, a value below q, at the sites of a finite set " +
		"Z, the tensor T beside a one-time pad of q letters, the copies of the pad at " +
		"the sites of Z moved by b - a for a point a of Z and g plus the pad tapped at " +
		"b, has the value of U, T with one tap of g at b, plus the width of Z times log q.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀a b:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"a ∈ Z",
			"b ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), " +
			"        «padded», " +
			"        λj:num. COND(j < m, z(j), COND(j = m, b, λk:num. z(j - (m + 1), k) + b(k) - a(k))))) = " +
			"p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) + " +
			"plane_width(Z) * log(&q)",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The diagonal of q letters on the pads, numbered by the legs j of T whose point z(j) is in Z.
			{Name: "padDiagonal", Text: "site_diagonal(field_ring(K), " +
				"    {j:num | j < m ∧ z(j) ∈ Z}, " +
				"    number_labels(q))"},
			// T with one tap on the legs up to m, the diagonal on the pads m + 1 + j.
			{Name: "beside", Text: "site_juxtapose(field_ring(K), m + 1, «tapped»(1), «padDiagonal»)"},
			// The point z(j) moved by b - a.
			{Name: "moved", Text: "λj:num. λk:num. z(j, k) + (b(k) - a(k))"},
			// A letter c moved by h modulo q for h below q, kept for any other h; and its inverse.
			{Name: "step", Text: "λh c:num. COND(h < q, «cycle»(h, c), c)"},
			{Name: "unstep", Text: "λh e:num. COND(h < q, COND(h ≤ e, e - h, e + q - h), e)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		a, b *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, plane, explicit, below, aIn, bPlane Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		taps := arg.Unfolded(explicit, site_tensor.SiteExplicitTapsDef)
		finiteZ := arg.Have(
			"Z is finite, each of its points the site of one of the m legs of T",
			"finite(Z)",
			By(
				explicit,
				site_tensor.SiteExplicitTapsFinite.At(arg.TermAs[RingOps[A]]("field_ring(K)"), m, T, z, g, Z)))
		U := arg.TermAs[SiteTensor[A, Nat]]("«tapped»(1)")
		domain := field.FieldIntegralDomain.Read(isField)
		fieldRing := arg.TermAs[RingOps[A]]("field_ring(K)")
		onU := arg.Have(
			"T with one tap of g is a tensor on the m + 1 legs",
			"site_tensor_on(field_ring(K), {j:num | j < m + 1}, «tapped»(1))",
			By(isField, onT, below, At(tensor_family.TappedTensorOn, K, m, q, arg.TermAs[Nat]("1"), T, g)))
		once := arg.Conjuncts(
			At(tensor_family.SiteTappedOnce, fieldRing, m, q, T, g),
			"T with one tap has T's labels below m",
			"the q letters at the tap",
			"and T's coefficient at the cut where the tap carries g, zero elsewhere")
		sameLabels, lettersM := once[0], once[1]
		legs := arg.TermAs[Set[Nat]]("{j:num | j < m}")
		padLegs := arg.TermAs[Set[Nat]]("{j:num | j < m ∧ z(j) ∈ Z}")
		letters := arg.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		pads := arg.TermAs[SiteTensor[A, Nat]]("«padDiagonal»")
		moved := arg.TermAs[Fun2[Nat, Nat, Real]]("«moved»")
		front := arg.TermAs[Nat]("m + 1")
		zero := arg.TermAs[Real]("&0")
		two := arg.TermAs[Nat]("2")
		j0, legOfA := arg.UnpackAs[Nat](GroupPremises(aIn, taps.At(a)), "j₀")
		leg := arg.Conjuncts(
			legOfA,
			"a is the point of a leg j₀ of T",
			"z(j₀) = a",
			"where T reads its tap")
		legJ0, atA := leg[0], leg[1]
		padsOn := arg.Have(
			"the diagonal of q letters on the legs of T at points of Z is a tensor on T's legs",
			"site_tensor_on(field_ring(K), {j:num | j < m}, «padDiagonal»)",
			BySets(
				site_tensor.DiagonalOn.Read(ring).At(legs, padLegs, letters),
				num_segment.FiniteBelowStrict,
				site_tensor.NumberLabelsCard))
		t, nonzeroAt := arg.UnpackAs[Op[Nat]](arg.Unfolded(nonzeroT, site_tensor.SiteNonzeroDef), "t")
		someLetter := arg.Have(
			"q is not zero, the tap at a choice t where T does not vanish being below q",
			"0 < q",
			ByArith(nonzeroAt, below.At(t)))
		uNonzero := arg.Have(
			"T with one tap of g is not zero, T not being zero",
			"site_nonzero(field_ring(K), «tapped»(1))",
			By(onT, nonzeroT, At(tensor_family.TappedTensorNonzero, K, m, q, arg.TermAs[Nat]("1"), T, g)))
		padsNonzero := arg.Have(
			"the diagonal on the pads is not zero",
			"site_nonzero(field_ring(K), «padDiagonal»)",
			Derive(func(stage *Argument) {
				nontrivial := stage.Have(
					"one is not zero in K, and some number label is below q",
					"K.one ≠ K.zero ∧ number_labels(q) ≠ ∅",
					SplitConj(
						Case(
							"K is a field",
							ByArith(isField)),
						Case(
							"the label of 0 is one",
							BySets(someLetter))))
				stage.Show(
					"the diagonal of the q letters, of which there is one, is not zero",
					By(nontrivial, site_tensor.DiagonalNonzero.At(fieldRing, padLegs, letters)))
			}))
		aPlane := arg.Have(
			"a = z(j₀) is in the plane",
			"a ∈ vec_plane",
			By(Normalized, legJ0, atA, plane.At(j0)))
		movedPlane := arg.Have(
			"each point of T's legs moved by b - a stays in the plane",
			"∀j:num. j < m ⇒ «moved»(j) ∈ vec_plane",
			Derive(func(e *Argument) {
				j := e.FixAs[Nat]("j")
				legJ := e.Assume()
				vanishes := e.Have(
					"from the index two on z(j), b and a vanish, and so does z(j) moved by b - a",
					"∀k:num. 2 ≤ k ⇒ z(j, k) + (b(k) - a(k)) = &0",
					ByArith(
						legJ,
						plane.At(j),
						bPlane,
						aPlane,
						At(vec_space.VecDef, zero, two, e.TermAs[Fun[Nat, Real]]("z(j)")),
						At(vec_space.VecDef, zero, two, b),
						At(vec_space.VecDef, zero, two, a)))
				e.Show(
					"so it is a point of the plane",
					By(vanishes, vec_space.VecDef))
			}))
		x, xDef := arg.LetAs[Fun2[Nat, Nat, Real]](
			"x",
			"λj:num. COND(j < m, z(j), COND(j = m, b, λk:num. z(j - (m + 1), k) + b(k) - a(k)))")
		placed := arg.Have(
			"x places the legs of T with one tap as that tensor "+
				"is placed and the pads at their points moved by b - a",
			"x = (λj:num. COND(j < m + 1, COND(j < m, z(j), b), «moved»(j - (m + 1))))",
			xDef.Rw(),
			Funext(),
			Derive(func(e *Argument) {
				j := e.FixAs[Nat]("j")
				e.FixAs[Nat]("k")
				e.Cases(e.TermAs[Bool]("j < m"))
				e.When(
					"on T's legs both place z(j)",
					func(f *Argument, before Fact) {
						f.Show(
							"j is below m + 1",
							ByArith(before))
					})
				e.Otherwise(
					"from m on",
					func(f *Argument, past Fact) {
						f.Cases(Equal(j, m))
						f.When(
							"at m both place b",
							func(r *Argument, atM Fact) {
								r.Show(
									"m is below m + 1",
									ByArith(atM))
							})
						f.Otherwise(
							"past m both place z(j - (m + 1)) moved by b - a",
							func(r *Argument, notM Fact) {
								r.Show(
									"z(j - (m + 1), k) + b(k) - a(k) is z(j - (m + 1), k) + (b(k) - a(k))",
									ByArith(past, notM))
							})
					})
			}))
		relabeled := arg.Have(
			"relabeled at m by the letter of the pad of j₀ beside it at b, the pair is worth the padded tensor",
			"p(site_group(field_ring(K), «beside», x)) = p(site_group(field_ring(K), «padded», x))",
			Derive(func(stage *Argument) {
				joined := stage.TermAs[SiteTensor[A, Nat]]("«beside»")
				padded := stage.TermAs[SiteTensor[A, Nat]]("«padded»")
				pad := stage.TermAs[Nat]("m + 1 + j₀")
				index := stage.Have(
					"the pad m + 1 + j₀ of j₀ lies past m and below m + 1 + m",
					"m < m + 1 + j₀ ∧ m + 1 + j₀ < m + 1 + m ∧ m + 1 + j₀ - (m + 1) = j₀",
					ByArith(legJ0))
				padOfA := stage.Have(
					"and its point z(j₀) = a is in Z",
					"z(m + 1 + j₀ - (m + 1)) ∈ Z",
					By(Normalized, atA, aIn, index))
				coefficients := stage.Have(
					"relabeled at m by the letter of the pad m + 1 + j₀, the pair has the padded coefficients",
					Statement{
						Binders: "∀y:(num → num → num). ∀h c:num.",
						Hypotheses: []string{
							"∀i:num. y(i) ∈ «beside».labels(i)",
							"y(m) = number_label(h)",
							"y(m + 1 + j₀) = number_label(c)",
						},
						Conclusion: "«beside».coeff(y) = " +
							"«padded».coeff(λi:num. COND(i = m, number_label(«cycle»(h, c)), y(i)))",
					},
					By(isField, onT, below, index, padOfA, At(PaddedTapCoefficient, K, m, pad, q, T, z, g, Z)))
				pointwiseLabels := stage.Have(
					"the pair carries the padded tensor's labels at every leg",
					"∀j:num. «beside».labels(j) = «padded».labels(j)",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						e.Do(Simp(
							Fwd(tensor_family.SiteJuxtaposeDef),
							Fwd(site_tensor.SiteLabelsDef),
							Fwd(site_tensor.SiteDiagonalDef)))
						e.Cases(e.TermAs[Bool]("j < m"))
						e.When(
							"on T's legs T with one tap carries T's labels",
							func(f *Argument, before Fact) {
								f.Show(
									"j is below m + 1",
									ByArith(before, sameLabels.At(j)))
							})
						e.Otherwise(
							"from m on",
							func(f *Argument, past Fact) {
								f.Cases(Equal(j, m))
								f.When(
									"at m both carry the q number labels",
									func(r *Argument, atM Fact) {
										r.Show(
											"the labels of T with one tap at m",
											ByArith(atM, lettersM))
									})
								f.Otherwise(
									"past m both carry the q number labels on the pads and the empty label elsewhere",
									func(r *Argument, notM Fact) {
										r.Show(
											"j - (m + 1) is a leg of the diagonal's letters exactly when j is a pad",
											ByArith(Normalized, past, notM))
									})
							})
					}))
				sameLabelsAll := stage.Have(
					"so the two carry one label function",
					"«padded».labels = «beside».labels",
					By(pointwiseLabels))
				joinedLetters := stage.Have(
					"the pair carries the q number labels at m and at the pad m + 1 + j₀",
					"«beside».labels(m) = number_labels(q) ∧ «beside».labels(m + 1 + j₀) = number_labels(q)",
					ByArith(
						lettersM,
						legJ0,
						atA,
						aIn,
						tensor_family.SiteJuxtaposeDef,
						site_tensor.SiteLabelsDef,
						site_tensor.SiteDiagonalDef))
				joinedOn := stage.Have(
					"T with one tap beside it is a tensor on the legs below m + 1 + m",
					"site_tensor_on(field_ring(K), {j:num | j < m + 1 + m}, «beside»)",
					By(onU, padsOn, tensor_family.SiteJuxtaposeOn.Read(ring).At(front, m, U, pads)))
				paddedOn := stage.Have(
					"and so is the padded tensor",
					"site_tensor_on(field_ring(K), {j:num | j < m + 1 + m}, «padded»)",
					By(isField, onT, below, At(PaddedTensorOn, K, m, q, T, z, g, Z)))
				joinedNonzero := stage.Have(
					"and neither is the pair",
					"site_nonzero(field_ring(K), «beside»)",
					By(
						onU,
						padsOn,
						uNonzero,
						padsNonzero,
						tensor_family.SiteJuxtaposeNonzero.Read(domain).At(front, m, U, pads)))
				inPlane := stage.Have(
					"every leg below m + 1 + m is placed in the plane",
					"∀j:num. j < m + 1 + m ⇒ x(j) ∈ vec_plane",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						legJ := e.Assume()
						e.Do(placed.Rw())
						e.Cases(e.TermAs[Bool]("j < m"))
						e.When(
							"T's legs at the points z(j)",
							func(f *Argument, before Fact) {
								f.Show(
									"z(j) is in the plane",
									ByArith(before, plane.At(j)))
							})
						e.Otherwise(
							"from m on",
							func(f *Argument, past Fact) {
								f.Cases(Equal(j, m))
								f.When(
									"the tap at b",
									func(r *Argument, atM Fact) {
										r.Show(
											"b is in the plane",
											ByArith(atM, bPlane))
									})
								f.Otherwise(
									"the pads at the moved points",
									func(r *Argument, notM Fact) {
										r.Show(
											"z(j - (m + 1)) moved by b - a is in the plane",
											ByArith(past, notM, legJ, movedPlane.At(r.TermAs[Nat]("j - (m + 1)"))))
									})
							})
					}))
				meets := stage.Have(
					"the pad of j₀ stands at b, z(j₀) being a, beside the tap",
					"x(m + 1 + j₀) = x(m)",
					placed.Rw(),
					Funext(),
					ByArith(legJ0, atA, index))
				apart := stage.Have(
					"m is a leg, and the pad of j₀ is another",
					"m ∈ {j:num | j < m + 1 + m} ∧ m + 1 + j₀ ≠ m",
					ByArith(index))
				keepsLetters := stage.Have(
					"moving a letter by h modulo q keeps the letters below q",
					"∀h c:num. c < q ⇒ «step»(h, c) < q",
					ByArith())
				reachesLetters := stage.Have(
					"and reaches every letter e below q, from e moved back by h",
					"∀h e:num. e < q ⇒ ∃c:num. c < q ∧ «step»(h, c) = e",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("h")
						e.FixAs[Nat]("e")
						small := e.Assume()
						e.Take(e.TermAs[Nat]("«unstep»(h, e)"))
						e.Show(
							"moved back and then forth, e is e again",
							ByArith(small))
					}))
				paddedCoefficients := stage.Have(
					"the padded tensor's coefficients lie in K",
					"∀y:(num → num → num). «padded».coeff(y) ∈ K.carrier",
					By(paddedOn, site_tensor.OnCoeffIn.Read(ring), field.FieldRingDef))
				matched := stage.Have(
					"at a choice of its labels the pair reads the padded "+
						"coefficient with the letter of m moved by the letter of the pad",
					Statement{
						Binders:    "∀u:(num → num → num).",
						Hypotheses: []string{"∀j:num. u(j) ∈ «beside».labels(j)"},
						Conclusion: "«beside».coeff(u) = " +
							"«padded».coeff(λj:num. λk:num. COND(j = m ∧ k = 0, «step»(u(m + 1 + j₀, 0), u(m, 0)), u(j, k)))",
					},
					Derive(func(e *Argument) {
						u := e.FixAs[Op[Nat]]("u")
						choice := e.Assume()
						letters := e.Have(
							"u carries a letter below q at m and at the pad",
							"u(m) ∈ number_labels(q) ∧ u(m + 1 + j₀) ∈ number_labels(q)",
							BySets(choice.At(m), choice.At(pad), joinedLetters))
						h, atM := e.ObtainAs[Nat](
							"the letter h of m",
							"∃h:num. h < q ∧ u(m) = number_label(h)",
							BySets(letters),
							Named("h"))
						c, atPad := e.ObtainAs[Nat](
							"the letter c of the pad",
							"∃c:num. c < q ∧ u(m + 1 + j₀) = number_label(c)",
							BySets(letters),
							Named("c"))
						entryM := e.Have(
							"the label of h reads h at the index 0",
							"u(m, 0) = h",
							By(atM, site_tensor.NumberLabelDef))
						entryPad := e.Have(
							"and the label of c reads c",
							"u(m + 1 + j₀, 0) = c",
							By(atPad, site_tensor.NumberLabelDef))
						stepped := e.Have(
							"moving h by c, a letter below q, is adding the two modulo q",
							"«step»(c, h) = «cycle»(h, c)",
							ByArith(atPad))
						relettered := e.Have(
							"so moving the letter of m gives m the label of h + c modulo q",
							"(λj:num. λk:num. COND(j = m ∧ k = 0, «cycle»(h, c), u(j, k))) = "+
								"(λi:num. COND(i = m, number_label(«cycle»(h, c)), u(i)))",
							Funext(),
							By(atM, site_tensor.NumberLabelDef))
						e.Show(
							"where the pair has the padded coefficient",
							entryM.Rw(),
							entryPad.Rw(),
							stepped.Rw(),
							relettered.Rw(),
							By(choice, atM, atPad, coefficients.At(u, h, c)))
					}))
				stage.Show(
					"relabeling one leg by a letter read beside it at its site keeps the value",
					By(
						functional,
						joinedOn,
						joinedNonzero,
						sameLabelsAll,
						paddedCoefficients,
						inPlane,
						apart,
						meets,
						joinedLetters,
						keepsLetters,
						reachesLetters,
						matched,
						At(
							tensor_functional.LegRelabeledValue,
							K,
							ν,
							p,
							stage.TermAs[Set[Nat]]("{j:num | j < m + 1 + m}"),
							m,
							pad,
							q,
							padded,
							joined,
							x,
							stage.TermAs[Op[Nat]]("«step»"))))
			}))
		split := arg.Have(
			"placed so, the pair is worth T with one tap placed as "+
				"in the claim plus the diagonal placed at the moved points",
			"p(site_group(field_ring(K), «beside», x)) = "+
				"p(site_group(field_ring(K), «tapped»(1), λj:num. COND(j < m, z(j), b))) + "+
				"p(site_group(field_ring(K), «padDiagonal», «moved»))",
			Derive(func(stage *Argument) {
				frontPlane := stage.Have(
					"the legs of T with one tap stand in the plane, at the points z(j) and at b",
					"∀j:num. j < m + 1 ⇒ COND(j < m, z(j), b) ∈ vec_plane",
					Derive(func(e *Argument) {
						j := e.FixAs[Nat]("j")
						e.Assume()
						e.Cases(e.TermAs[Bool]("j < m"))
						e.When(
							"at z(j)",
							func(f *Argument, before Fact) {
								f.Show(
									"z(j) is in the plane",
									By(before, plane.At(j)))
							})
						e.Otherwise(
							"at b",
							func(f *Argument, past Fact) {
								f.Show(
									"b is in the plane",
									By(past, bPlane))
							})
					}))
				stage.Show(
					"the functional adds on two nonzero tensors placed side by side",
					By(
						functional,
						onU,
						uNonzero,
						padsOn,
						padsNonzero,
						frontPlane,
						movedPlane,
						placed,
						At(
							tensor_functional.JuxtaposedPlacedValue,
							K,
							ν,
							p,
							front,
							m,
							U,
							pads,
							stage.TermAs[Fun2[Nat, Nat, Real]]("λj:num. COND(j < m, z(j), b)"),
							moved)))
			}))
		diagonalValue := arg.Have(
			"the diagonal placed at the moved points is worth the width of their image times log q",
			"p(site_group(field_ring(K), «padDiagonal», «moved»)) = "+
				"plane_width(image(«moved», {j:num | j < m ∧ z(j) ∈ Z})) * log(&q)",
			Derive(func(stage *Argument) {
				padSites := stage.Have(
					"the legs at points of Z are finitely many, j₀ among them",
					"finite({j:num | j < m ∧ z(j) ∈ Z}) ∧ {j:num | j < m ∧ z(j) ∈ Z} ≠ ∅",
					BySets(legJ0, atA, aIn, num_segment.FiniteBelowStrict.At(m), finite_set.FiniteSubset))
				stage.Show(
					"a diagonal of q letters placed in the plane is priced at the width of its sites times log q",
					By(
						functional,
						padSites,
						movedPlane,
						someLetter,
						At(tensor_functional.GroupedDiagonalValue, K, ν, p, padLegs, q, moved)))
			}))
		width := arg.Have(
			"the moved points have the width of Z",
			"plane_width(image(«moved», {j:num | j < m ∧ z(j) ∈ Z})) = plane_width(Z)",
			Derive(func(stage *Argument) {
				translate := stage.Have(
					"the moved points are the points of Z moved by b - a, every point of Z being the point of a leg",
					"image(«moved», {j:num | j < m ∧ z(j) ∈ Z}) = {λk:num. u(k) + (b(k) - a(k)) | u | u ∈ Z}",
					BySets(taps))
				nonemptyZ := stage.Have(
					"Z holds a",
					"Z ≠ ∅",
					BySets(aIn))
				stage.Show(
					"translating a finite nonempty set keeps its width",
					translate.Rw(),
					By(
						finiteZ,
						nonemptyZ,
						tensor_mean_width.PlaneWidthTranslate.At(Z, stage.TermAs[Fun[Nat, Real]]("λk:num. b(k) - a(k)"))))
			}))
		arg.Show(
			"together, the padded tensor is worth T with one tap plus the width of Z times log q",
			ByArith(relabeled, split, diagonalValue, width))
	}),
})}

// PaddedPlacementWidth — T beside a one-time pad of q letters, the pad copied at the sites of Z and
// g plus the pad tapped at x, placed in the plane, has the value of T plus the width of Z with x
// times log q. Shifting each pad's letter back by the tap T reads at the pad's site relabels T
// placed beside the diagonal of q letters on the letter legs into the padded tensor placed
// (PaddedRelabeling, tensor_functional.RelabeledPlacedValue); the functional adds on that product
// (tensor_functional.TensorFunctionalProduct) and prices the diagonal at the width of the sites of the letter legs,
// Z with x, times log q (tensor_functional.GroupedDiagonalValue).
var PaddedPlacementWidth = paddedPlacementWidthThm{family.Add(registry.ProofEntry{
	Name: "PaddedPlacementWidth",
	Key:  "prop_f0096fa290285300",
	Reading: "With explicit taps of g, a value below q, at the sites of a set Z, the tensor T " +
		"beside a one-time pad of q letters, the pad copied at the sites of Z and g plus the pad " +
		"tapped at a site x of the plane, has the value of T plus the width of Z with x times log q.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀m q:num. " +
			"∀T:site_tensor(A, num). " +
			"∀z:(num → num → real). " +
			"∀g:((num → num → num) → num). " +
			"∀Z:set(num → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"site_tensor_on(field_ring(K), {j:num | j < m}, T)",
			"site_nonzero(field_ring(K), T)",
			"∀j:num. j < m ⇒ z(j) ∈ vec_plane",
			"site_explicit_taps(field_ring(K), m, T, z, g, Z)",
			"∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ g(y) < q",
			"x ∈ vec_plane",
		},
		Conclusion: "p(site_group(field_ring(K), " +
			"        «padded», " +
			"        λj:num. COND(j < m, z(j), COND(j = m, x, z(j - (m + 1)))))) = " +
			"p(site_group(field_ring(K), T, z)) + plane_width(Z ∪ {x}) * log(&q)",
		Abbrev: Abbrev{
			// A choice of labels kept on the first m indices, the empty label past them.
			{Name: "cut", Text: "λy:(num → num → num). λj:num. COND(j < m, y(j), λk:num. 0)"},
			// The letter legs: the tap m and the pads m + 1 + j at the sites of Z.
			{Name: "letterLegs", Text: "{j:num | j = m ∨ (m < j ∧ j < m + 1 + m ∧ z(j - (m + 1)) ∈ Z)}"},
			// The diagonal of q letters on the letter legs.
			{Name: "letterDiagonal", Text: "site_diagonal(field_ring(K), «letterLegs», number_labels(q))"},
			// d - h modulo q, for d and h below q; d itself when h is not below q.
			{Name: "back", Text: "λd h:num. COND(h < q, COND(h ≤ d, d - h, d + q - h), d)"},
			// T's legs at z, the tap at x, each pad at the site of the leg it pads.
			{Name: "placement", Text: "λj:num. COND(j < m, z(j), COND(j = m, x, z(j - (m + 1))))"},
			// The sites of the legs.
			{Name: "sites", Text: "image(«placement», {j:num | j < m + 1 + m})"},
			// t on T's legs, and on the pads standing at s the letter of e shifted back by the tap of
			// t at the leg J(s), J being the choice the proof makes of a leg of T that stands at each
			// point of Z and reads g there.
			{Name: "merged", Text: "λs:(num → real). λt e:(num → num → num). λi:num. " +
				"    COND(i < m, " +
				"        t(i), " +
				"        COND(m < i ∧ i < m + 1 + m ∧ z(i - (m + 1)) ∈ Z ∧ z(i - (m + 1)) = s, " +
				"            number_label(«back»(e(i, 0), t(J(s), 0))), " +
				"            e(i)))"},
			// A label at s read as its two halves, unpacked, merged and packed again.
			{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
				"    label_pack( " +
				"        «merged»(s, λi j:num. w(2 * num_pair(i, j)), λi j:num. w(2 * num_pair(i, j) + 1)))"},
			// T placed at z beside the diagonal placed by «placement».
			{Name: "paired", Text: "site_product(field_ring(K), " +
				"    site_group(field_ring(K), T, z), " +
				"    site_group(field_ring(K), «letterDiagonal», «placement»))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		m, q *Expr[Nat],
		T *Expr[SiteTensor[A, Nat]],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Op[Nat], Nat],
		Z *Expr[Set[Fun[Nat, Real]]],
		x *Arrow[Nat, Real],
		functional tensor_functional.TensorFunctionalFact[on.K],
		onT, nonzeroT, planeZ, explicit, gBelow, planeX Fact,
	) {
		taps := a.Unfolded(explicit, site_tensor.SiteExplicitTapsDef)
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		domain := field.FieldIntegralDomain.Read(isField)
		y0, nonzeroAt := a.ObtainAs[Op[Nat]](
			"a choice y₀ of labels where T does not vanish",
			"∃y:(num → num → num). T.coeff(y) ≠ K.zero",
			By(Normalized, nonzeroT, site_tensor.SiteNonzeroDef, field.FieldRingDef, module_record.RingZeroDef),
			Named("y₀"))
		positive := a.Have(
			"so q is positive, g(y₀) lying below it",
			"0 < q",
			ByArith(nonzeroAt, gBelow.At(y0)))
		J, tapLegs := a.ObtainAs[Fun[Fun[Nat, Real], Nat]](
			"for each site c of Z a leg J(c) standing at c where T reads g explicitly",
			"∃J:((num → real) → num). ∀c:(num → real). "+
				"    c ∈ Z ⇒ "+
				"    J(c) < m ∧ "+
				"    z(J(c)) = c ∧ "+
				"    (∀y:(num → num → num). T.coeff(y) ≠ K.zero ⇒ y(J(c)) = number_label(g(y)))",
			By(taps))
		padded := a.TermAs[SiteTensor[A, Nat]]("«padded»")
		relabeling := a.Have(
			"shifting each pad back by the tap at its site "+
				"relabels T beside the diagonal into the padded tensor",
			"site_relabeling(«relabel», «paired», site_group(field_ring(K), «padded», «placement»))",
			Derive(func(stage *Argument) {
				labels := stage.Have(
					"the padded tensor has T's labels below m and the diagonal's from m on",
					"∀i:num. «padded».labels(i) = COND(i < m, T.labels(i), «letterDiagonal».labels(i))",
					By(site_tensor.SiteDiagonalDef))
				stage.Show(
					"the relabeling into the padded tensor and its coefficients at the shifted labels",
					By(
						onT,
						tapLegs,
						labels,
						isField,
						gBelow,
						At(PaddedRelabeling, K, m, q, z, Z, x, J, T, padded),
						At(PaddedShiftedCoefficient, K, m, q, T, z, g, Z, J)))
			}))
		placementPlane := a.Have(
			"every leg stands in the plane",
			"∀j:num. j < m + 1 + m ⇒ «placement»(j) ∈ vec_plane",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				within := b.Assume()
				b.Cases(b.TermAs[Bool]("j < m"))
				b.When(
					"a leg of T stands at z(j)",
					func(c *Argument, legOfT Fact) {
						c.Show(
							"a site of T's legs",
							By(legOfT, planeZ.At(j)))
					})
				b.Otherwise(
					"past T's legs",
					func(c *Argument, notBelow Fact) {
						c.Cases(c.TermAs[Bool]("j = m"))
						c.When(
							"the tap stands at x",
							func(d *Argument, tap Fact) {
								d.Show(
									"x is in the plane",
									By(notBelow, tap, planeX))
							})
						c.Otherwise(
							"a pad stands at the site of the leg j - (m + 1)",
							func(d *Argument, notTap Fact) {
								leg := d.Have(
									"which is a leg of T",
									"j - (m + 1) < m",
									ByArith(notBelow, notTap, within))
								d.Show(
									"a site of T's legs",
									By(notBelow, notTap, leg, planeZ.At(d.TermAs[Nat]("j - (m + 1)"))))
							})
					})
			}))
		legs := a.TermAs[Set[Nat]]("{j:num | j < m + 1 + m}")
		placement := a.TermAs[Fun2[Nat, Nat, Real]]("«placement»")
		sites := a.TermAs[Set[Fun[Nat, Real]]]("«sites»")
		siteSet := a.Have(
			"the legs stand at finitely many sites, at one at least",
			"finite(«sites») ∧ «sites» ≠ ∅",
			Derive(func(stage *Argument) {
				tapLeg := stage.Have(
					"the tap m is a leg",
					"m < m + 1 + m",
					ByArith())
				stage.Show(
					"the image of the finitely many legs, the tap among them",
					BySets(
						tapLeg,
						num_segment.FiniteBelowStrict.At(stage.TermAs[Nat]("m + 1 + m")),
						finite_set.FiniteImageNonempty.At(legs, placement)))
			}))
		planeSites := a.Have(
			"all of them in the plane",
			"«sites» ⊆ vec_plane",
			Simp(Fwd(set_image.ImageSubsetIff)),
			By(placementPlane))
		lettersBelow := a.Have(
			"the letter legs are legs",
			"∀j:num. j ∈ «letterLegs» ⇒ j < m + 1 + m",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				letter := b.Assume()
				b.Show(
					"the tap and the pads stand below m + 1 + m",
					ByArith(letter))
			}))
		lettersLegs := a.Have(
			"so they are among the legs",
			"«letterLegs» ⊆ {j:num | j < m + 1 + m}",
			BySets(lettersBelow))
		lettersFinite := a.Have(
			"so there are finitely many letter legs",
			"finite(«letterLegs»)",
			By(
				lettersLegs,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("m + 1 + m")),
				At(finite_set.FiniteSubset, a.TermAs[Set[Nat]]("«letterLegs»"), legs)))
		tPlaced := a.Have(
			"T placed at z is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), T, z)) ∧ "+
				"site_nonzero(field_ring(K), site_group(field_ring(K), T, z))",
			Derive(func(stage *Argument) {
				tSites := stage.Have(
					"T's legs stand among the sites, «placement» putting them where z does",
					"image(z, {j:num | j < m}) ⊆ «sites»",
					Simp(Fwd(set_image.ImageSubsetIff)),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						legOfT := b.Assume()
						within := b.Have(
							"j is a leg",
							"j < m + 1 + m",
							ByArith(legOfT))
						b.Show(
							"z(j) is «placement»(j)",
							By(legOfT, within, At(set_image.FunInImage, placement, legs, j)))
					}))
				stage.Show(
					"a nonzero tensor on legs that stand among the sites is, grouped, a nonzero tensor on the sites",
					By(
						tSites,
						siteSet,
						onT,
						nonzeroT,
						index_placement.GroupOn.Read(ring),
						site_tensor.OnMono,
						index_placement.GroupSiteNonzero))
			}))
		numberLabels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		letters := a.TermAs[Set[Nat]]("«letterLegs»")
		diagonal := a.TermAs[SiteTensor[A, Nat]]("«letterDiagonal»")
		count := site_tensor.NumberLabelsCard.At(q)
		dOn := a.Have(
			"the diagonal placed by «placement» is a tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», site_group(field_ring(K), «letterDiagonal», «placement»))",
			Derive(func(stage *Argument) {
				letterSites := stage.Have(
					"they stand at sites of the legs",
					"image(«placement», «letterLegs») ⊆ «sites»",
					By(lettersLegs, At(set_image.ImageSubset, placement, stage.TermAs[Set[Nat]]("«letterLegs»"), legs)))
				stage.Show(
					"the diagonal on the letter legs, grouped at their sites, which are among the sites",
					By(
						lettersFinite,
						letterSites,
						siteSet,
						site_tensor.NumberedDiagonalOn.Read(ring).At(letters, q),
						index_placement.GroupOn.Read(ring).At(letters, diagonal, placement),
						At(
							site_tensor.OnMono,
							stage.TermAs[RingOps[A]]("field_ring(K)"),
							stage.TermAs[Set[Fun[Nat, Real]]]("image(«placement», «letterLegs»)"),
							sites,
							stage.TermAs[SiteTensor[A, Fun[Nat, Real]]](
								"site_group(field_ring(K), «letterDiagonal», «placement»)"))))
			}))
		dNonzero := a.Have(
			"and a nonzero one, q being positive",
			"site_nonzero(field_ring(K), site_group(field_ring(K), «letterDiagonal», «placement»))",
			ByArith(
				lettersFinite,
				positive,
				count,
				cardinality.CardEqZero.At(numberLabels),
				index_placement.GroupSiteNonzero,
				site_tensor.NumberedDiagonalOn.Read(ring),
				site_tensor.DiagonalNonzero,
				field.OneNotZeroOn.Read(isField)))
		pairedFacts := a.Have(
			"so their product is a nonzero tensor on the sites",
			"site_tensor_on(field_ring(K), «sites», «paired») ∧ site_nonzero(field_ring(K), «paired»)",
			ByStructure(ring, domain, tPlaced, dOn, dNonzero))
		relabeledValue := a.Have(
			"relabeled, it has the value of the padded tensor placed",
			"p(«paired») = p(site_group(field_ring(K), «padded», «placement»))",
			Derive(func(stage *Argument) {
				placedSites := stage.Have(
					"the padded tensor's legs stand at the sites",
					"image(«placement», {j:num | j < m + 1 + m}) ⊆ «sites»",
					BySets())
				pairedTerm := stage.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«paired»")
				paddedOn := stage.Have(
					"the padded tensor is a tensor on its legs",
					"site_tensor_on(field_ring(K), {j:num | j < m + 1 + m}, «padded»)",
					By(isField, onT, gBelow, At(PaddedTensorOn, K, m, q, T, z, g, Z)))
				stage.Show(
					"tensors related by a relabeling of their labels at each site have one value",
					By(
						functional,
						planeSites,
						siteSet,
						pairedFacts,
						placedSites,
						relabeling,
						paddedOn,
						At(
							tensor_functional.RelabeledPlacedValue,
							K,
							ν,
							p,
							sites,
							pairedTerm,
							legs,
							padded,
							placement,
							stage.TermAs[Fun2[Fun[Nat, Real], Fun[Nat, Nat], Fun[Nat, Nat]]]("«relabel»"))))
			}))
		widthValue := a.Have(
			"the diagonal placed is priced at the width of Z with x times log q",
			"p(site_group(field_ring(K), «letterDiagonal», «placement»)) = plane_width(Z ∪ {x}) * log(&q)",
			Derive(func(stage *Argument) {
				letterImage := stage.Have(
					"the letter legs stand at the sites of Z and at x",
					"image(«placement», «letterLegs») = Z ∪ {x}",
					Derive(func(stage *Argument) {
						tapSite := stage.Have(
							"the tap m is a letter leg, standing at x",
							"m ∈ «letterLegs» ∧ «placement»(m) = x",
							ByArith())
						padFor := stage.Have(
							"each site c of Z has its pad m + 1 + J(c) standing at c",
							"∀c:(num → real). c ∈ Z ⇒ m + 1 + J(c) ∈ «letterLegs» ∧ «placement»(m + 1 + J(c)) = c",
							Derive(func(b *Argument) {
								c := b.FixAs[Fun[Nat, Real]]("c")
								inZ := b.Assume()
								b.Show(
									"J(c) is a leg below m standing at c",
									ByArith(inZ, tapLegs.At(c)))
							}))
						letterLegs := stage.Have(
							"a letter leg is the tap at x or a pad at a site of Z",
							"∀i:num. i ∈ «letterLegs» ⇒ «placement»(i) = x ∨ «placement»(i) ∈ Z",
							Derive(func(b *Argument) {
								b.FixAs[Nat]("i")
								letter := b.Assume()
								b.Cases(b.TermAs[Bool]("i = m"))
								b.When(
									"the tap stands at x",
									func(c *Argument, tap Fact) {
										c.Show(
											"«placement»(m) = x",
											ByArith(tap))
									})
								b.Otherwise(
									"a pad stands at the site of its leg, a site of Z",
									func(c *Argument, notTap Fact) {
										pad := c.Have(
											"the pad's site",
											"«placement»(i) = z(i - (m + 1)) ∧ z(i - (m + 1)) ∈ Z",
											ByArith(notTap, letter))
										c.Show(
											"a site of Z",
											By(pad))
									})
							}))
						stage.Show(
							"each point of Z and x is the site of a letter leg, and each letter leg stands at one of them",
							BySets(padFor, tapSite, letterLegs))
					}))
				diagonalValue := stage.Have(
					"the diagonal placed has the width of the letter legs' sites times log q",
					"p(site_group(field_ring(K), «letterDiagonal», «placement»)) = "+
						"plane_width(image(«placement», «letterLegs»)) * log(&q)",
					Derive(func(stage *Argument) {
						lettersNonempty := stage.Have(
							"and the tap among them",
							"«letterLegs» ≠ ∅",
							BySets())
						letterPlane := stage.Have(
							"in the plane",
							"∀i:num. i ∈ «letterLegs» ⇒ «placement»(i) ∈ vec_plane",
							By(lettersBelow, placementPlane))
						stage.Show(
							"a diagonal of q letters placed in the plane is priced at the width of its sites times log q",
							By(
								functional,
								lettersFinite,
								lettersNonempty,
								letterPlane,
								positive,
								At(
									tensor_functional.GroupedDiagonalValue,
									K,
									ν,
									p,
									stage.TermAs[Set[Nat]]("«letterLegs»"),
									q,
									placement)))
					}))
				stage.Show(
					"the sites of the letter legs are Z with x",
					By(diagonalValue, letterImage))
			}))
		a.Show(
			"the functional adds on the product: T's value plus the diagonal's",
			ByArith(
				relabeledValue,
				widthValue,
				planeSites,
				siteSet,
				tPlaced,
				dOn,
				dNonzero,
				tensor_functional.TensorFunctionalProduct.Read(functional).At(
					sites,
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]]("site_group(field_ring(K), T, z)"),
					a.TermAs[SiteTensor[A, Fun[Nat, Real]]](
						"site_group(field_ring(K), «letterDiagonal», «placement»)"))))
	}),
})}
