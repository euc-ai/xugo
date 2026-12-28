// label_rear_value.go — the value at a radius of the context of one variable tapped at k
// sites: its tensor with rear taps has the coefficients of the indicator of the words of
// the assignments, which share the one letter among the sites and the rear points, so p
// prices it at log q times the width of those points.

package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/spectral_prices"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLabelRearValue — the value at the radius r of one variable with q letters and the sector
// I, tapped at k > 0 sites a(j) of the plane, is log q times the width of the sites with the
// rear points of I at r, less the width of the origin with those rear points. No leg is infinite,
// so the value is p at the tensor with rear taps less the rear reference (cone_value.ConeFiniteLegsValue),
// the reference of the one variable being log q times the second width. The tensor with rear
// taps has the coefficients of the indicator of the words of the assignments (cone_value.ConeBackedCoefficient,
// cone_value.ConeBackedTapCoefficient), so p takes one value at the two (tensor_functional.SameCoefficientsValue); the word of
// an assignment shows its letter at every site and every rear point and nowhere else, so p prices
// the indicator at log q times the diagonal price of those points over log 2
// (spectral_prices.PriceSharedLetters), and the diagonal price is the width times log 2
// (tensor_functional.TensorFunctionalDiagonal).
var ConeLabelRearValue = coneLabelRearValueThm{family.Add(registry.ProofEntry{
	Name: "ConeLabelRearValue",
	Key:  "prop_b9dac3d39d53a68c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀Q:set(num). " +
			"∀I:prod(real, real). " +
			"∀k:num. " +
			"∀a:(num → num → real). " +
			"∀r:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"finite(Q)",
			"Q ≠ ∅",
			"fst(I) < snd(I)",
			"0 < k",
			"∀j:num. j < k ⇒ a(j) ∈ vec_plane",
		},
		Conclusion: "cone_rear_value(K, p, «label», r) = " +
			"(plane_width(«sites») - plane_width({λi:num. &0} ∪ sector_rear_points(I, r))) * log(&card(Q))",
		Abbrev: Abbrev{
			{Name: "label", Text: "cone_label(K, Q, I, k, a)"},
			{Name: "sites", Text: "{a(j) | j | j < k} ∪ sector_rear_points(I, r)"},
			{Name: "assigned", Text: "indexed_functions({i:num | i < 1}, λi:num. 0, λi:num. Q)"},
			{Name: "letters", Text: "λj:num. COND(j < k, {number_label(c) | c | c ∈ Q}, {λn:num. 0})"},
			{Name: "shown", Text: "λx:(num → num). λj:num. COND(j < k, number_label(x(0)), λn:num. 0)"},
			{Name: "legs", Text: "λx:(num → num). λs:(num → real). λi:num. " +
				"    COND(a(i) = s, COND(i < k, number_label(x(0)), λn:num. 0), λn:num. 0)"},
			{Name: "word", Text: "λx:(num → num). λs:(num → real). " +
				"    label_pair(label_pack(«legs»(x, s)), cone_rear_word(«label», r, x, s))"},
			{Name: "backed", Text: "cone_backed(K, cone_truncate(K, 0, «label»), r)"},
			{Name: "indicator", Text: "site_indicator(field_ring(K), cone_assignments(«label»), «word»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The tensor with rear taps has the coefficients of the indicator of the words of the
		// assignments, once the truncated body at an assignment is the word showing its letter on
		// every leg: a coefficient of the tensor with rear taps is one of a truncated body, at the
		// tap of its assignment, and the word of a letter is one at that letter's labels alone.
		coefficients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀Q:set(num). " +
				"∀I:prod(real, real). " +
				"∀k:num. " +
				"∀a:(num → num → real). " +
				"∀r:real.",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, «label»)",
				"∀x:(num → num). " +
					"    x ∈ cone_assignments(«label») ⇒ " +
					"    site_truncate(field_ring(K), 0, «label».body(x)) = " +
					"    site_word(field_ring(K), «letters», «shown»(x))",
			},
			Conclusion: "∀z:((num → real) → num → num). «backed».coeff(z) = «indicator».coeff(z)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			Q *Expr[Set[Nat]],
			I *Expr[Prod[Real, Real]],
			k *Expr[Nat],
			a *Arrow2[Nat, Nat, Real],
			r *Expr[Real],
			isField field.FieldFact[on.K],
			context, truncated Fact,
		) {
			label := arg.TermAs[ConeContext[A]]("«label»")
			zero := arg.TermAs[Nat]("0")
			coefficientAt := arg.Have(
				"at an assignment x the truncated body is one at the word of x and zero elsewhere",
				Statement{
					Binders:    "∀x:(num → num). ∀t:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«label»)"},
					Conclusion: "site_truncate(field_ring(K), 0, «label».body(x)).coeff(t) = " +
						"COND(t = «shown»(x), K.one, K.zero)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("x")
					b.FixAs[Op[Nat]]("t")
					assignment := b.Assume()
					atX := b.Have(
						"at x the truncated body is the word of x",
						"site_truncate(field_ring(K), 0, «label».body(x)) = "+
							"site_word(field_ring(K), "+
							"    λj:num. COND(j < k, {number_label(c) | c | c ∈ Q}, {λn:num. 0}), "+
							"    λj:num. COND(j < k, number_label(x(0)), λn:num. 0))",
						By(assignment, truncated))
					b.Show(
						"the word's coefficient is one at the word and zero elsewhere",
						atX.Rw(),
						Simp(Fwd(site_tensor.SiteWordDef), Fwd(site_tensor.SiteCoeffDef)),
						Refl())
				}))
			z := arg.FixAs[Fun2[Fun[Nat, Real], Nat, Nat]]("z")
			arg.Cases(arg.TermAs[Bool]("∃x:(num → num). x ∈ cone_assignments(«label») ∧ z = «word»(x)"))
			arg.When(
				"z is the word of an assignment x, where both coefficients are one",
				func(c *Argument, isWord Fact) {
					x, atX := c.UnpackAs[Fun[Nat, Nat]](isWord, "x")
					parts := c.Conjuncts(
						atX,
						"x is an assignment",
						"z is its word")
					shown := c.TermAs[Op[Nat]]("«shown»(x)")
					one := c.Have(
						"the truncated body at x has the coefficient one at the word of x",
						"site_truncate(field_ring(K), 0, «label».body(x)).coeff(«shown»(x)) = K.one",
						By(parts[0], coefficientAt.At(x, shown)))
					backedOne := c.Have(
						"the tensor with rear taps is one at the word of x, the tap of x at its word",
						"«backed».coeff(«word»(x)) = K.one",
						By(
							one,
							parts[0],
							isField,
							context,
							field.OneNotZeroOn.Read(isField),
							cone_value.ConeBackedTapCoefficient.At(K, ν, label, r, zero, x, shown)))
					wordOf := c.Have(
						"the word of x is the word of an assignment",
						"∃y:(num → num). y ∈ cone_assignments(«label») ∧ «word»(x) = «word»(y)",
						Derive(func(d *Argument) {
							d.Take(x)
							d.Show(
								"x is one",
								By(parts[0]))
						}))
					indicatorOne := c.Have(
						"so the indicator is one there too",
						"«indicator».coeff(«word»(x)) = K.one",
						Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
						By(wordOf))
					c.Show(
						"so both coefficients are one",
						parts[1].Rw(),
						By(backedOne, indicatorOne))
				})
			arg.Otherwise(
				"z is the word of no assignment: the indicator "+
					"vanishes there, and so does the tensor with rear taps",
				func(c *Argument, noWord Fact) {
					vanishing := c.Have(
						"a nonzero coefficient of the tensor with rear taps sits at the tap of an assignment at its word",
						"«backed».coeff(z) = K.zero",
						Derive(func(d *Argument) {
							nonzero := d.SupposeNot()
							owner, _, from := d.Unpack2As[Fun[Nat, Nat], Op[Nat]](
								GroupPremises(
									isField, context, nonzero, cone_value.ConeBackedCoefficient.At(K, ν, label, r, zero, z)),
								"x",
								"t")
							parts := d.Conjuncts(
								from,
								"x is an assignment",
								"t is a choice of labels of the truncated body at x",
								"where its coefficient is nonzero",
								"z is the tap of x at t",
								"of that coefficient")
							atWord := d.Have(
								"the truncated body at x is the word of x, nonzero only there",
								"t = «shown»(x)",
								By(parts[0], parts[2], coefficientAt, field.OneNotZeroOn.Read(isField)))
							isWordOfX := d.Have(
								"so z is the word of x",
								"z = «word»(x)",
								By(parts[3], atWord))
							some := d.Have(
								"so z is the word of an assignment",
								"∃x:(num → num). x ∈ cone_assignments(«label») ∧ z = «word»(x)",
								Derive(func(e *Argument) {
									e.Take(owner)
									e.Show(
										"x is that assignment",
										By(parts[0], isWordOfX))
								}))
							d.Show(
								"which it is not",
								By(some, noWord))
						}))
					empty := c.Have(
						"and the indicator vanishes off the words of the assignments",
						"«indicator».coeff(z) = K.zero",
						Simp(Fwd(site_tensor.SiteIndicatorDef), Fwd(site_tensor.SiteCoeffDef)),
						By(noWord))
					c.Show(
						"so both coefficients are zero",
						By(vanishing, empty))
				})
		})
		// The words of the assignments share the one letter among the sites and the rear points:
		// off them every word is empty, and at any point the words of two assignments agree
		// exactly when their letters do or the point is none of them.
		words := ctx.Lemma(
			"∀K:field_ops(A). ∀Q:set(num). ∀I:prod(real, real). ∀k:num. ∀a:(num → num → real). ∀r:real. "+
				"    (∀x:(num → num). ∀s:(num → real). "+
				"        x ∈ cone_assignments(«label») ∧ s ∉ «sites» ∪ {λi:num. &0} ⇒ "+
				"        «word»(x, s) = (λn:num. 0)) ∧ "+
				"    (∀x y:(num → num). ∀s:(num → real). "+
				"        x ∈ cone_assignments(«label») ∧ y ∈ cone_assignments(«label») ⇒ "+
				"        («word»(x, s) = «word»(y, s) ⇔ (∀i:num. i < 1 ∧ s ∈ «sites» ⇒ x(i) = y(i))))",
			func(
				arg *Argument,
				K *Expr[FieldOps[A]],
				Q *Expr[Set[Nat]],
				I *Expr[Prod[Real, Real]],
				k *Expr[Nat],
				a *Arrow2[Nat, Nat, Real],
				r *Expr[Real],
			) {
				label := arg.TermAs[ConeContext[A]]("«label»")
				zero := arg.TermAs[Nat]("0")
				assigned := arg.Conjuncts(
					At(ConeLabelAssignments, K, Q, I, k, a),
					"the assignments give the one variable a letter of Q",
					"and two assignments with one letter are one")
				separated := assigned[1]
				belowOne := arg.Have(
					"the one number below 1 is 0",
					"∀i:num. i < 1 ⇔ i = 0",
					ByArith())
				offSites := arg.Have(
					"off the sites and the rear points a word shows the empty label",
					"∀x:(num → num). ∀s:(num → real). s ∉ «sites» ⇒ «word»(x, s) = (λn:num. 0)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						s := b.FixAs[Fun[Nat, Real]]("s")
						off := b.Assume()
						noLeg := b.Have(
							"no leg stands at s, so the packed letters are empty",
							"«legs»(x, s) = (λi:num. λn:num. 0)",
							BySets(off))
						notRear := b.Have(
							"s is no rear point of the one sector",
							"∀i:num. i < 1 ⇒ s ∉ sector_rear_points(I, r)",
							BySets(off))
						noRear := b.Have(
							"so the rear word is empty",
							"cone_rear_word(«label», r, x, s) = (λn:num. 0)",
							By(notRear, cone_value.ConeRearWordOff.At(label, r, x, s)))
						b.Show(
							"and the pair of two empty labels is empty",
							By(noLeg, noRear, index_placement.LabelPackZero, site_tensor.LabelPairZero))
					}))
				offAll := arg.Have(
					"so off the sites with the origin every word of an assignment is empty",
					Statement{
						Binders:    "∀x:(num → num). ∀s:(num → real).",
						Hypotheses: []string{"x ∈ cone_assignments(«label»)", "s ∉ «sites» ∪ {λi:num. &0}"},
						Conclusion: "«word»(x, s) = (λn:num. 0)",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						s := b.FixAs[Fun[Nat, Real]]("s")
						off := b.Conjuncts(
							b.Assume(),
							"x is an assignment",
							"s is no site")
						notSite := b.Have(
							"s is none of the sites",
							"s ∉ «sites»",
							BySets(off[1]))
						b.Show(
							"so the word there is empty",
							By(notSite, offSites.At(x, s)))
					}))
				reads := arg.Have(
					"at a site the word of an assignment reads its letter",
					"∀x y:(num → num). ∀s:(num → real). s ∈ «sites» ∧ «word»(x, s) = «word»(y, s) ⇒ x(0) = y(0)",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						b.FixAs[Fun[Nat, Real]]("s")
						parts := b.Conjuncts(
							b.Assume(),
							"s is a site",
							"the words agree at s")
						halves := b.Have(
							"so the letters packed at the legs at s agree, and so do the rear words",
							"label_pack(«legs»(x, s)) = label_pack(«legs»(y, s)) ∧ "+
								"cone_rear_word(«label», r, x, s) = cone_rear_word(«label», r, y, s)",
							By(parts[1], site_tensor.LabelPairInjective))
						b.Cases(b.TermAs[Bool]("s ∈ {a(j) | j | j < k}"))
						b.When(
							"a leg stands at s, and the pack reads the letter there",
							func(c *Argument, atLeg Fact) {
								j, leg := c.ObtainAs[Nat](
									"a leg j < k at s",
									"∃j:num. j < k ∧ s = a(j)",
									BySets(atLeg))
								c.Show(
									"the pack holds the letter's label at the leg j",
									By(
										halves,
										leg,
										index_placement.LabelPackEval.At(c.TermAs[Op[Nat]]("«legs»(x, s)"), j, zero),
										index_placement.LabelPackEval.At(c.TermAs[Op[Nat]]("«legs»(y, s)"), j, zero),
										site_tensor.NumberLabelDef))
							})
						b.Otherwise(
							"s is a rear point, where the rear word reads the letter",
							func(c *Argument, noLeg Fact) {
								rearPoint := c.Have(
									"s is a rear point of the sector",
									"s ∈ sector_rear_points(I, r)",
									BySets(parts[0], noLeg))
								rears := c.Conjuncts(
									halves,
									"the packed letters agree",
									"the rear words agree")
								unpacked := c.Simplified(rears[1], Fwd(cone_value.ConeRearWordDef), Fwd(ConeLabelDef))
								c.Show(
									"the rear word packs the letter of the one variable",
									By(
										rearPoint,
										unpacked,
										index_placement.PackedLetters.At(
											c.TermAs[Set[Nat]]("λi:num. i < 1 ∧ s ∈ sector_rear_points(I, r)"),
											x,
											y)))
							})
					}))
				pattern := arg.Have(
					"the words of two assignments agree at a site exactly when the letter agrees or the site is none",
					Statement{
						Binders:    "∀x y:(num → num). ∀s:(num → real).",
						Hypotheses: []string{"x ∈ cone_assignments(«label») ∧ y ∈ cone_assignments(«label»)"},
						Conclusion: "«word»(x, s) = «word»(y, s) ⇔ (∀i:num. i < 1 ∧ s ∈ «sites» ⇒ x(i) = y(i))",
					},
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						y := b.FixAs[Fun[Nat, Nat]]("y")
						s := b.FixAs[Fun[Nat, Real]]("s")
						both := b.Assume()
						b.Cases(b.TermAs[Bool]("s ∈ «sites»"))
						b.Otherwise(
							"off the sites both words are empty",
							func(c *Argument, off Fact) {
								emptyX := c.Have(
									"the word of x at s is empty",
									"«word»(x, s) = (λn:num. 0)",
									By(off, offSites.At(x, s)))
								emptyY := c.Have(
									"and so is the word of y",
									"«word»(y, s) = (λn:num. 0)",
									By(off, offSites.At(y, s)))
								vacuous := c.Have(
									"and nothing is asked of the letters at s",
									"∀i:num. i < 1 ∧ s ∈ «sites» ⇒ x(i) = y(i)",
									By(off))
								c.Iff()
								c.Forward(
									"the right side holds whatever the words",
									func(d *Argument, _ Fact) {
										d.Show(
											"nothing is asked",
											By(vacuous))
									})
								c.Backward(
									"the words are both empty",
									func(d *Argument) {
										d.Show(
											"so they agree",
											emptyX.Rw(),
											emptyY.Rw(),
											Basic())
									})
							})
						b.When(
							"at a site the words agree exactly when the letters do",
							func(c *Argument, at Fact) {
								c.Iff()
								c.Forward(
									"agreeing words at a site read one letter",
									func(d *Argument, agree Fact) {
										d.Show(
											"the one variable is 0, and its letter agrees",
											ByArith(belowOne, at, agree, reads.At(x, y, s)))
									})
								c.Backward(
									"one letter makes one assignment, so one word",
									func(d *Argument, letters Fact) {
										one := d.Have(
											"the letters agree",
											"x(0) = y(0)",
											By(letters, at))
										d.Show(
											"so the assignments, and their words, are one",
											By(both, one, separated))
									})
							})
					}))
				arg.Show(
					"so the words are empty off the sites and agree where the letters do",
					By(offAll, pattern))
			})
		// The indicator of the words is an integral tensor on the sites with the origin, and p
		// prices it at log q times the width of the sites: the words share the one letter among
		// the sites, so the price is the diagonal price of the sites times log q over log 2.
		price := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀Q:set(num). " +
				"∀I:prod(real, real). " +
				"∀k:num. " +
				"∀a:(num → num → real). " +
				"∀r:real.",
			Hypotheses: []string{
				"tensor_functional(K, ν, p)",
				"cone_context_on(K, ν, «label»)",
				"finite(Q)",
				"Q ≠ ∅",
				"finite(«sites» ∪ {λi:num. &0})",
				"«sites» ∪ {λi:num. &0} ⊆ vec_plane",
				"«sites» ≠ ∅",
			},
			Conclusion: "site_tensor_on(«integers», «sites» ∪ {λi:num. &0}, «indicator») ∧ " +
				"p(«indicator») = plane_width(«sites») * log(&card(Q))",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			Q *Expr[Set[Nat]],
			I *Expr[Prod[Real, Real]],
			k *Expr[Nat],
			a *Arrow2[Nat, Nat, Real],
			r *Expr[Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			context, finiteQ, nonemptyQ, finiteSites, planeSites, someSites Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			label := arg.TermAs[ConeContext[A]]("«label»")
			zero := arg.TermAs[Nat]("0")
			word := arg.TermAs[Fun3[Fun[Nat, Nat], Fun[Nat, Real], Nat, Nat]]("«word»")
			sites := arg.TermAs[Set[Fun[Nat, Real]]]("«sites»")
			onSites := arg.TermAs[Set[Fun[Nat, Real]]]("«sites» ∪ {λi:num. &0}")
			assigned := arg.Conjuncts(
				At(ConeLabelAssignments, K, Q, I, k, a),
				"the assignments give the one variable a letter of Q",
				"and two assignments with one letter are one")
			assignments := assigned[0]
			shared := arg.Conjuncts(
				At(ctx.AtTypeVars(words, TypeBinder.BindA[A]()), K, Q, I, k, a, r),
				"off the sites with the origin every word of an assignment is empty",
				"and the words of two assignments agree at a point "+
					"exactly when the letter agrees or the point is no site")
			offAll, pattern := shared[0], shared[1]
			spectral := arg.Conjuncts(
				GroupPremises(functional, tensor_functional.IntegralSpectralPrices.At(K, ν, p)),
				"the integral elements form an integral domain",
				"on which p is a spectral price on the plane",
				"pricing the distance of two points of the plane at their distance times log 2")
			domain, prices := spectral[0], spectral[1]
			integers := arg.Have(
				"the integral elements form a ring",
				"comm_ring_on(«integers»)",
				By(valuation, ultrametric_log_abs.IntegralElementsRing.At(K, ν)))
			twoPoints := arg.Have(
				"the plane has two distinct points",
				"∃u v:(num → real). u ∈ vec_plane ∧ v ∈ vec_plane ∧ u ≠ v",
				Cite(euclidean.PlaneTwoPoints))
			overIntegers := arg.Have(
				"the indicator over the integral elements is the one over K, the two rings sharing one and zero",
				"site_indicator(«integers», cone_assignments(«label»), «word») = «indicator»",
				Simp(
					Fwd(site_tensor.SiteIndicatorDef),
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RingOneDef),
					Fwd(module_record.RingZeroDef)),
				Basic())
			indicatorOn := arg.Have(
				"the indicator is an integral tensor on the sites with the origin",
				"site_tensor_on(«integers», «sites» ∪ {λi:num. &0}, «indicator»)",
				overIntegers.RwRev(),
				By(
					finiteSites,
					offAll,
					context,
					cone_context.ConeAssignmentsFinite.At(K, ν, label),
					site_tensor.IndicatorOn.Read(integers).At(
						onSites, arg.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«label»)"), word)))
			legSites := arg.Have(
				"the sites of the legs and the rear points alone "+
					"are finitely many points of the plane, at least one",
				"finite(«sites») ∧ «sites» ⊆ vec_plane ∧ «sites» ≠ ∅",
				BySets(finiteSites, planeSites, someSites, finite_set.FiniteUnion))
			variable := arg.Have(
				"the one variable has a finite nonempty alphabet, and its sites are sites",
				"∀i:num. i < 1 ⇒ finite(Q) ∧ Q ≠ ∅ ∧ «sites» ⊆ «sites» ∪ {λi:num. &0}",
				BySets(finiteQ, nonemptyQ))
			priced := arg.TermAs[Fun[Nat, Real]](
				"λi:num. price_diversity(«integers», p, «sites») * log(&card(Q)) / log(&2)")
			summed := arg.Have(
				"the shared letter is priced at the sum, over the one variable, of the "+
					"diagonal price of the sites times the log of the alphabet over log 2",
				"p(«indicator») = Σ_{i<1} price_diversity(«integers», p, «sites») * log(&card(Q)) / log(&2)",
				overIntegers.RwRev(),
				Simp(Fwd(assignments)),
				By(
					prices,
					twoPoints,
					finiteSites,
					planeSites,
					variable,
					arg.Simplified(offAll, Fwd(assignments)),
					arg.Simplified(pattern, Fwd(assignments)),
					spectral_prices.PriceSharedLetters.Read(domain).At(
						arg.TermAs[Set[Fun[Nat, Real]]]("vec_plane"),
						p,
						onSites,
						arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. Q"),
						arg.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("λi:num. «sites»"),
						arg.TermAs[Nat]("1"),
						word)))
			diversity := arg.Have(
				"the diagonal price of the sites is their width times log 2",
				"price_diversity(«integers», p, «sites») = plane_width(«sites») * log(&2)",
				By(
					functional,
					legSites,
					spectral_prices.PriceDiversityDef,
					tensor_functional.IntegralSiteOperations.At[A, Fun[Nat, Real]](K, ν),
					tensor_functional.TensorFunctionalDiagonal.At(K, ν, p, sites)))
			logTwo := arg.Have(
				"2 exceeds 1, so its log is positive",
				"&0 < log(&2)",
				By(real_exp_log.LogPos.At(arg.TermAs[Real]("&2"))))
			core := arg.Have(
				"the sum has the one term, so p prices the indicator at log q times the width of the sites",
				"p(«indicator») = plane_width(«sites») * log(&card(Q))",
				ByArith(
					summed,
					real_sum.SumBelowPeelFirst.At(zero, priced),
					real_sum.BelowClauses.At(priced),
					diversity,
					logTwo))
			arg.Show(
				"so the indicator is an integral tensor on the sites with the origin at that price",
				By(indicatorOn, core))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			Q *Expr[Set[Nat]],
			finiteQ, nonemptyQ Fact,
			I *Expr[Prod[Real, Real]],
			sector Fact,
			k *Expr[Nat],
			someLeg Fact,
			a *Arrow2[Nat, Nat, Real],
			inPlane Fact,
			r *Expr[Real],
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			label := arg.TermAs[ConeContext[A]]("«label»")
			zero := arg.TermAs[Nat]("0")
			onSites := arg.TermAs[Set[Fun[Nat, Real]]]("«sites» ∪ {λi:num. &0}")
			described := arg.Conjuncts(
				GroupPremises(
					isField, finiteQ, nonemptyQ, sector, someLeg, inPlane, At(ConeLabelContext, K, ν, Q, I, k, a)),
				"the label is a context",
				"its legs carry finitely many labels",
				"and its body is nonzero at every assignment")
			context, finiteLegs, nonzeroBodies := described[0], described[1], described[2]
			values := GroupPremises(finiteLegs, nonzeroBodies, cone_value.ConeFiniteLegsValue.At(K, p, label))
			backedValue := arg.Have(
				"with finite legs the value at r is p at the tensor with "+
					"rear taps of the truncation at 0, less the rear reference",
				"cone_rear_value(K, p, «label», r) = p(«backed») - cone_rear_reference(«label», r)",
				By(values, cone_value.ConeBackedValueTruncation.At(K, p, label, zero, r)))
			term := arg.TermAs[Fun[Nat, Real]](
				"λi:num. log(&card(Q)) * plane_width({λn:num. &0} ∪ sector_rear_points(I, r))")
			reference := arg.Have(
				"the rear reference of the one variable is log q "+
					"times the width of the origin with the rear points",
				"cone_rear_reference(«label», r) = "+
					"log(&card(Q)) * plane_width({λi:num. &0} ∪ sector_rear_points(I, r))",
				Simp(Fwd(cone_value.ConeRearReferenceDef), Fwd(ConeLabelDef)),
				ByArith(real_sum.SumBelowPeelFirst.At(zero, term), real_sum.BelowClauses.At(term)))
			truncated := arg.Have(
				"at an assignment the truncation of the body at 0 is "+
					"the body, the word showing the letter on every leg",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«label»)"},
					Conclusion: "site_truncate(field_ring(K), 0, «label».body(x)) = " +
						"site_word(field_ring(K), «letters», «shown»(x))",
				},
				By(values, cone_context.ConeTruncateDef, ConeLabelDef))
			onLegs := arg.Have(
				"at an assignment the body is a tensor on the legs",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«label»)"},
					Conclusion: "site_tensor_on(field_ring(K), {j:num | j < k}, «label».body(x))",
				},
				By(context, finiteLegs, cone_context.ConeBodyOnLegs, ConeLabelDef))
			level := arg.Have(
				"so 0 is a level: the truncated bodies are the bodies, nonzero tensors on the legs",
				"cone_level(K, «label», 0)",
				Simp(Fwd(cone_context.ConeLevelDef)),
				By(truncated, nonzeroBodies, onLegs))
			backedOn := arg.Conjuncts(
				GroupPremises(isField, context, level, cone_value.ConeBackedOnSites.At(K, ν, label, zero, r)),
				"the tensor with rear taps is a tensor on the sites of the legs, the rear points and the origin",
				"and is not zero")
			belowOne := arg.Have(
				"the one number below 1 is 0",
				"∀i:num. i < 1 ⇔ i = 0",
				ByArith())
			rearSites := arg.Have(
				"its rear sites are the rear points of I and the origin",
				"cone_rear_sites(«label», r) = sector_rear_points(I, r) ∪ {λi:num. &0}",
				Simp(Fwd(cone_value.ConeRearSitesDef), Fwd(ConeLabelDef)),
				BySets(belowOne))
			siteSets := arg.Have(
				"so its sites are the sites of the legs, the rear points and the origin",
				"cone_sites(«label», r) = «sites» ∪ {λi:num. &0}",
				Simp(Fwd(cone_value.ConeSitesDef), Fwd(cone_value.ConeRearSitesDef), Fwd(ConeLabelDef)),
				BySets(belowOne))
			backedOnSites := arg.Have(
				"so the tensor with rear taps is a tensor on the sites with the origin",
				"site_tensor_on(field_ring(K), «sites» ∪ {λi:num. &0}, «backed»)",
				By(backedOn[0], siteSets))
			finiteSites := arg.Have(
				"the sites are finitely many",
				"finite(«sites» ∪ {λi:num. &0})",
				By(backedOnSites, site_tensor.OnFinite))
			planeParts := arg.Have(
				"the sites and the origin are points of the plane",
				"«sites» ⊆ vec_plane ∧ {λi:num. &0} ⊆ vec_plane",
				BySets(inPlane, rearSites, cone_value.ConeRearSites.At(label, r)))
			planeSites := arg.Have(
				"and so is their union",
				"«sites» ∪ {λi:num. &0} ⊆ vec_plane",
				BySets(planeParts))
			someSite := arg.Have(
				"the first leg is a site",
				"a(0) ∈ «sites»",
				BySets(someLeg))
			someSites := arg.Have(
				"so there are sites",
				"«sites» ≠ ∅",
				BySets(someSite))
			nonemptySites := arg.Have(
				"and so there are sites with the origin",
				"«sites» ∪ {λi:num. &0} ≠ ∅",
				BySets(someSite))
			priced := arg.Conjuncts(
				GroupPremises(
					functional,
					context,
					finiteQ,
					nonemptyQ,
					finiteSites,
					planeSites,
					someSites,
					At(ctx.AtTypeVars(price, TypeBinder.BindA[A]()), K, ν, p, Q, I, k, a, r)),
				"the indicator of the words of the assignments is an integral tensor on the sites with the origin",
				"which p prices at log q times the width of the sites")
			sameValue := arg.Have(
				"p takes one value at the tensor with rear taps and the indicator, their coefficients being one",
				"p(«backed») = p(«indicator»)",
				By(
					functional,
					planeSites,
					nonemptySites,
					backedOnSites,
					backedOn[1],
					priced[0],
					GroupPremises(
						isField,
						context,
						truncated,
						At(ctx.AtTypeVars(coefficients, TypeBinder.BindA[A]()), K, ν, Q, I, k, a, r)),
					At(
						tensor_functional.SameCoefficientsValue,
						K,
						ν,
						p,
						onSites,
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«backed»"),
						arg.TermAs[SiteTensor[A, Fun[Nat, Real]]]("«indicator»"))))
			arg.Show(
				"so the value at r is log q times the difference of the two widths",
				ByArith(backedValue, reference, sameValue, priced[1]))
		})
	}),
})}
