package cut_rank

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

type siteLabel = Fun[Nat, Nat]
type siteWord = Fun[B, siteLabel]

// UnitRestrictsFromNonzero extracts one nonzero coefficient and rescales it
// at a site of the tensor to obtain the multiplicative unit.
var UnitRestrictsFromNonzero = unitRestrictsFromNonzeroThm{family.Add(registry.ProofEntry{
	Name: "UnitRestrictsFromNonzero",
	Key:  "prop_ad7a9e3cf6369737",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(A). ∀J:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(field_ring(F), J, T)",
			"site_nonzero(field_ring(F), T)",
		},
		Conclusion: "site_restriction(field_ring(F), J, site_unit(field_ring(F)), T)",
		Abbrev: Abbrev{
			{Name: "labelZero", Text: "λk:num. 0"},
			{Name: "wordZero", Text: "λt:B. «labelZero»"},
			{Name: "oneLabel", Text: "λt:B. {«labelZero»}"},
			{Name: "single", Text: "λR:ring_ops(A). λc:A. " +
				"    site_tensor_of(«oneLabel», λx:(B → num → num). COND(x = «wordZero», c, R.zero))"},
			{Name: "chosenWord", Text: "λJ:set(B). λy:(B → num → num). λt:B. COND(t ∈ J, y(t), «labelZero»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		oneChoice := ctx.Lemma(Statement{
			Binders:    "∀J:set(B).",
			Conclusion: "indexed_functions(J, «wordZero», «oneLabel») = {«wordZero»}",
		}, func(a *Argument, J *Expr[Set[B]]) {
			a.Show(
				"a word with the zero label at every site is the zero word",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(set_basic.Extension)),
				BySets())
		})

		extract := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀J:set(B). ∀T:site_tensor(A, B). ∀y:(B → num → num).",
			Hypotheses: []string{"site_tensor_on(R, J, T)", "y ∈ indexed_functions(J, «wordZero», T.labels)"},
			Conclusion: "site_restriction(R, J, «single»(R, T.coeff(y)), T)",
		}, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]], T *Expr[SiteTensor[A, B]],
			y *Arrow2[B, Nat, Nat], onT, yChoice Fact) {
			ring := a.TermAs[RingOps[A]]("R")
			zeroWord := a.TermAs[siteWord]("«wordZero»")
			labelsT := a.TermAs[Fun[B, Set[siteLabel]]]("T.labels")
			single := a.TermAs[SiteTensor[A, B]]("«single»(R, T.coeff(y))")
			zero := a.TermAs[siteLabel]("«labelZero»")
			choices := At(oneChoice, J)
			finite := site_tensor.OnFinite.Read(onT)

			finiteLabels := a.Have(
				"every singleton label set is finite",
				"∀t:B. finite(«single»(R, T.coeff(y)).labels(t))",
				Simp(Fwd(site_tensor.SiteLabelsDef)),
				By(finite_set.FiniteSing.At(zero)))
			outsideLabels := a.Have(
				"inactive sites have the zero label",
				"∀t:B. t ∉ J ⇒ «single»(R, T.coeff(y)).labels(t) = {«labelZero»}",
				Simp(Fwd(site_tensor.SiteLabelsDef)),
				Basic())
			inCarrier := a.Have(
				"at each word the coefficient is either the extracted scalar or zero",
				"∀x:(B → num → num). «single»(R, T.coeff(y)).coeff(x) ∈ R.carrier",
				Simp(Fwd(site_tensor.SiteCoeffDef)),
				By(onT, At(site_tensor.OnCoeffIn.Read(R), J, T, y), comm_ring.ZeroIn.Read(R)))
			vanishes := a.Have(
				"the singleton tensor vanishes outside its allowed word",
				Statement{
					Binders:    "∀x:(B → num → num).",
					Hypotheses: []string{"x ∉ indexed_functions(J, «wordZero», «single»(R, T.coeff(y)).labels)"},
					Conclusion: "«single»(R, T.coeff(y)).coeff(x) = R.zero",
				},
				Derive(func(b *Argument) {
					b.FixAs[siteWord]()
					outside := b.Simplified(b.Assume(), Fwd(site_tensor.SiteLabelsDef))
					differs := b.Have(
						"the word differs from the singleton word",
						"x ≠ «wordZero»",
						By(outside, choices, set_basic.InSing.At(b.TermAs[siteWord]("x"), zeroWord)))
					b.Show(
						"the coefficient is zero",
						Simp(Fwd(site_tensor.SiteCoeffDef)),
						By(differs))
				}))
			onSingle := a.Have(
				"the extracted singleton is a tensor on the same sites",
				"site_tensor_on(R, J, «single»(R, T.coeff(y)))",
				By(
					finite,
					finiteLabels,
					outsideLabels,
					inCarrier,
					vanishes,
					At(site_tensor.SiteTensorOnDef, ring, J, single)))

			recovered := a.Have(
				"the chosen labels extended by zero give the original word",
				"«chosenWord»(J, y) = y",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[B]()
					b.FixAs[Nat]()
					b.Cases(b.TermAs[Bool]("t ∈ J"))
					b.When(
						"at active sites retain the original label",
						Basic())
					b.Otherwise(
						"at inactive sites the original word is already zero",
						func(c *Argument, _ Fact) {
							c.Show(
								"both labels are zero",
								BySets(yChoice, At(indexed_functions.IndexedFunctionsInactive, J, zeroWord, labelsT, t, y)))
						})
				}))
			activeLabels := a.Have(
				"the original word takes a valid label at each active site",
				"∀t:B. t ∈ J ⇒ y(t) ∈ T.labels(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]()
					active := b.Assume()
					b.Show(
						"read the original choice at the active site",
						By(active, yChoice, At(indexed_functions.IndexedFunctionsCoordinate, J, zeroWord, labelsT, t, y)))
				}))
			copied := a.Have(
				"the unique word is sent to the chosen coefficient",
				Statement{
					Binders:    "∀x:(B → num → num).",
					Hypotheses: []string{"x ∈ indexed_functions(J, «wordZero», «single»(R, T.coeff(y)).labels)"},
					Conclusion: "«single»(R, T.coeff(y)).coeff(x) = T.coeff(«chosenWord»(J, y))",
				},
				Derive(func(b *Argument) {
					b.FixAs[siteWord]()
					choice := b.Simplified(b.Assume(), Fwd(site_tensor.SiteLabelsDef))
					only := b.Have(
						"the singleton admits just the zero word",
						"x = «wordZero»",
						By(choice, choices, set_basic.InSing.At(b.TermAs[siteWord]("x"), zeroWord)))
					b.Show(
						"the coefficient at that word is the extracted one",
						only.Rw(),
						recovered.Rw(),
						Simp(Fwd(site_tensor.SiteCoeffDef)),
						Basic())
				}))
			a.Show(
				"restrict by selecting the original label at each site",
				By(
					onT,
					onSingle,
					activeLabels,
					copied,
					At(site_tensor.RestrictionByLabelMap.Read(R), J, single, T,
						a.TermAs[Fun2[B, siteLabel, siteLabel]]("λt:B. λu:(num → num). y(t)"))))
		})

		scale := ctx.Lemma(Statement{
			Binders:    "∀R:comm_ring_on(A). ∀s:B. ∀c d:A.",
			Hypotheses: []string{"d * c = R.one"},
			Conclusion: "site_map(R, s, {«labelZero»}, λv u:(num → num). d, «single»(R, c)) = site_unit(R)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			s *Expr[B],
			c, d *Expr[A],
			inverse Fact,
		) {
			a.Show(
				"the rescaled tensor has the unit labels and coefficients",
				Simp(
					Fwd(site_tensor.SiteMapDef),
					Fwd(site_tensor.SiteUnitDef),
					Fwd(site_tensor.SiteTensorData.Inj),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(site_tensor.SiteCoeffDef)),
				SplitConj(
					Case(
						"the changed label set is still the zero label at every site",
						Basic()),
					Case(
						"the coefficient at the zero word is d · c and zero elsewhere",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[siteWord]("y")
							support := b.Have(
								"the map reads just the zero word",
								"y(s) ∈ {«labelZero»} ∧ (∀t:B. t ≠ s ⇒ y(t) ∈ {«labelZero»}) ⇔ (∀t:B. ∀k:num. y(t, k) = 0)",
								BySets())
							b.Do(support.Rw())
							b.Cases(b.TermAs[Bool]("y = «wordZero»"))
							b.When(
								"rescale the extracted coefficient at the zero word",
								func(e *Argument, isZero Fact) {
									e.Do(isZero.Rw())
									single := e.TermAs[Set[siteLabel]]("{«labelZero»}")
									zero := e.TermAs[siteLabel]("«labelZero»")
									summand := e.TermAs[Fun[siteLabel, A]](
										"λu:(num → num). d * COND((λt:B. COND(t = s, u, «labelZero»)) = «wordZero», c, R.zero)")
									e.Show(
										"the sum over the one label is d · c, which is one",
										By(
											inverse,
											comm_ring.OneIn.Read(R),
											set_order.SubsetRefl.At(single),
											set_basic.InSing.At(zero, zero),
											At(finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(R)), single, zero, summand)))
								})
							b.Otherwise(
								"off the zero word both coefficients vanish",
								func(e *Argument, nonzero Fact) {
									e.Show(
										"neither coefficient test holds",
										By(nonzero))
								})
						}))))
		})

		return ctx.Theorem(headline, func(a *Argument, F field.FieldFact[on.F], J *Expr[Set[B]],
			T *Expr[SiteTensor[A, B]], nonempty, onT, nonzero Fact) {
			s, active := a.ObtainAs[B](
				"choose a site for rescaling",
				"∃s:B. s ∈ J",
				BySets(nonempty))
			x, coefficient := a.UnpackAs[siteWord](
				a.Unfolded(nonzero, site_tensor.SiteNonzeroDef), "x")
			ring := a.TermAs[RingOps[A]]("field_ring(F)")
			ringFact := field.RingOn.Read(F)
			choice := a.Have(
				"a nonzero coefficient occurs at admissible labels",
				"x ∈ indexed_functions(J, «wordZero», T.labels)",
				By(onT, coefficient, At(site_tensor.OnOffChoiceZero, ring, J, T, x)))
			c := a.TermAs[A]("T.coeff(x)")
			d := a.TermAs[A]("F.inv(T.coeff(x))")
			zero := a.TermAs[siteLabel]("«labelZero»")
			labels := a.TermAs[Set[siteLabel]]("{«labelZero»}")
			matrix := a.TermAs[Fun2[siteLabel, siteLabel, A]]("λv u:(num → num). F.inv(T.coeff(x))")
			extracted := a.TermAs[SiteTensor[A, B]]("«single»(field_ring(F), T.coeff(x))")
			a.Show(
				"extract the coefficient and multiply it by its inverse at the chosen site",
				By(
					ringFact,
					onT,
					choice,
					coefficient,
					active,
					At(site_tensor.OnChoiceCoeff, ring, J, T, x),
					At(field.InvIn.Read(F), c),
					At(field.MulLeftInverseOn.Read(F), c),
					finite_set.FiniteSing.At(zero),
					At(extract, ring, J, T, x),
					At(scale, ring, s, c, d),
					At(site_tensor.RestrictionMap, ring, J, s, labels, matrix, extracted, T)))
		})
	}),
})}

// PairMinorRestrictsDiagonal extracts the binary diagonal from a nonsingular
// minor on two sites by multiplying the selected rows by the inverse minor.
var PairMinorRestrictsDiagonal = pairMinorRestrictsDiagonalThm{family.Add(registry.ProofEntry{
	Name: "PairMinorRestrictsDiagonal",
	Key:  "prop_e617d33af1364f88",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(A). ∀s t:B. ∀T:site_tensor(A, B). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"s ≠ t",
			"site_tensor_on(field_ring(F), {s, t}, T)",
			"x ∈ «Words»({s, t}, T.labels)",
			"y ∈ «Words»({s, t}, T.labels)",
			"«cutMinor»(T, {s}, x, y) ≠ field_ring(F).zero",
		},
		Conclusion: "site_restriction(field_ring(F), " +
			"    {s, t}, " +
			"    site_diagonal(field_ring(F), {s, t}, number_labels(2)), " +
			"    T)",
		Abbrev: Abbrev{
			{Name: "minorWord", Text: "λs t:B. λa b:(num → num). λk:B. " +
				"    COND(k = s, a, COND(k = t, b, λi:num. 0))"},
			{Name: "minorEntry", Text: "λT:site_tensor(A, B). λs t:B. λa b:(num → num). " +
				"    T.coeff(«minorWord»(s, t, a, b))"},
			{Name: "minorScale", Text: "λF:field_ops(A). λT:site_tensor(A, B). λs t:B. λa b c e:(num → num). " +
				"    F.inv(F.sub(F.mul(«minorEntry»(T, s, t, a, c), «minorEntry»(T, s, t, b, e)), " +
				"            F.mul(«minorEntry»(T, s, t, a, e), «minorEntry»(T, s, t, b, c))))"},
			{Name: "minorRow", Text: "λF:field_ops(A). " +
				"λT:site_tensor(A, B). " +
				"λs t:B. " +
				"λa b c e l:(num → num). " +
				"λv w:(num → num). " +
				"    COND(w = a, " +
				"        F.mul(COND(v = l, «minorEntry»(T, s, t, b, e), F.neg(«minorEntry»(T, s, t, b, c))), " +
				"            «minorScale»(F, T, s, t, a, b, c, e)), " +
				"        COND(w = b, " +
				"            F.mul(COND(v = l, F.neg(«minorEntry»(T, s, t, a, e)), «minorEntry»(T, s, t, a, c)), " +
				"                «minorScale»(F, T, s, t, a, b, c, e)), " +
				"            field_ring(F).zero))"},
			{Name: "minorMapped", Text: "λF:field_ops(A). " +
				"λT:site_tensor(A, B). " +
				"λs t:B. " +
				"λa b c e l h:(num → num). " +
				"    site_map(field_ring(F), s, {l, h}, «minorRow»(F, T, s, t, a, b, c, e, l), T)"},
		},
	}, provePairMinorRestriction),
})}

// wordFromTwoSites — a word on two distinct sites s and t is the two-site word of its labels at s and
// at t.
func wordFromTwoSites(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀s t:B. ∀L:(B → set(num → num)). ∀x:(B → num → num).",
		Hypotheses: []string{"s ≠ t", "x ∈ «Words»({s, t}, L)"},
		Conclusion: "x = «minorWord»(s, t, x(s), x(t))",
	}, func(
		a *Argument,
		s, t *Expr[B],
		L *Arrow2[B, siteLabel, Bool],
		x *Arrow2[B, Nat, Nat],
		distinct, choice Fact,
	) {
		a.Show(
			"the two chosen labels determine the padded word",
			Funext(),
			Derive(func(b *Argument) {
				k := b.FixAs[B]("k")
				b.Cases(b.Term("k ∈ {s, t}"))
				b.When(
					"on the two sites the word reads its chosen label",
					func(c *Argument, inside Fact) {
						c.Show(
							"select the corresponding component",
							BySets(inside, distinct))
					})
				b.Otherwise(
					"outside the two sites the word is padded with zero labels",
					func(c *Argument, outside Fact) {
						c.Show(
							"use the inactive-coordinate rule",
							BySets(
								outside,
								choice,
								indexed_functions.IndexedFunctionsInactive.At(c.TermAs[Set[B]]("{s, t}"),
									c.TermAs[siteWord]("λk:B. λi:num. 0"), L, k, x)))
					})
			}))
	})
}

// minorInverseMatrix — over a field, a two-by-two matrix with entries a, b, c, d and nonzero
// determinant has a left inverse with entries in the field: its adjugate divided by the determinant.
func minorInverseMatrix(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀a b c d:A.",
		Hypotheses: []string{
			"a ∈ F.carrier",
			"b ∈ F.carrier",
			"c ∈ F.carrier",
			"d ∈ F.carrier",
			"a * d - b * c ≠ F.zero",
		},
		Conclusion: "d * F.inv(a * d - b * c) ∈ F.carrier ∧ " +
			"-b * F.inv(a * d - b * c) ∈ F.carrier ∧ " +
			"-c * F.inv(a * d - b * c) ∈ F.carrier ∧ " +
			"a * F.inv(a * d - b * c) ∈ F.carrier ∧ " +
			"d * F.inv(a * d - b * c) * a + -b * F.inv(a * d - b * c) * c = field_ring(F).one ∧ " +
			"d * F.inv(a * d - b * c) * b + -b * F.inv(a * d - b * c) * d = field_ring(F).zero ∧ " +
			"-c * F.inv(a * d - b * c) * a + a * F.inv(a * d - b * c) * c = field_ring(F).zero ∧ " +
			"-c * F.inv(a * d - b * c) * b + a * F.inv(a * d - b * c) * d = field_ring(F).one",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		a, b, c, d *Expr[A],
		inA, inB, inC, inD, nonzero Fact,
	) {
		fieldOps := arg.TermAs[FieldOps[A]]("F")
		R := arg.TermAs[RingOps[A]]("field_ring(F)")
		det := arg.TermAs[A]("a * d - b * c")
		inv := arg.TermAs[A]("F.inv(a * d - b * c)")
		ad := arg.TermAs[A]("a * d")
		bc := arg.TermAs[A]("b * c")
		ring := arg.Have(
			"the field operations give a commutative ring",
			"comm_ring_on(field_ring(F))",
			By(F, field.RingOn.At(fieldOps)))
		determinant := arg.Have(
			"the determinant lies in the field carrier",
			"a * d - b * c ∈ F.carrier",
			By(
				F,
				ring,
				inA,
				inB,
				inC,
				inD,
				comm_ring.MulIn.At(R, a, d),
				comm_ring.MulIn.At(R, b, c),
				comm_ring.SubIn.At(R, ad, bc)))
		inverse := arg.Have(
			"the inverse determinant lies in the carrier",
			"F.inv(a * d - b * c) ∈ F.carrier",
			By(F, determinant, field.InvIn.At(fieldOps, det)))
		unit := arg.Have(
			"the determinant times its inverse equals one",
			"(a * d - b * c) * F.inv(a * d - b * c) = F.one",
			By(F, determinant, nonzero, field.MulRightInverseOn.At(fieldOps, det)))
		arg.Do(SplitConjAll(
			Case(
				"the first diagonal entry lies in the field",
				By(F, ring, inD, inverse, comm_ring.MulIn.At(R, d, inv))),
			Case(
				"the first off-diagonal entry lies in the field",
				By(
					F,
					ring,
					inB,
					inverse,
					comm_ring.NegIn.At(R, b),
					comm_ring.MulIn.At(R, arg.TermAs[A]("-b"), inv))),
			Case(
				"the second off-diagonal entry lies in the field",
				By(
					F,
					ring,
					inC,
					inverse,
					comm_ring.NegIn.At(R, c),
					comm_ring.MulIn.At(R, arg.TermAs[A]("-c"), inv))),
			Case(
				"the second diagonal entry lies in the field",
				By(F, ring, inA, inverse, comm_ring.MulIn.At(R, a, inv))),
			Case(
				"the first row gives unit weight in the first column",
				ByArith(F, inA, inB, inC, inD, inverse, unit)),
			Case(
				"the first row cancels in the second column",
				ByArith(F, inB, inD, inverse)),
			Case(
				"the second row cancels in the first column",
				ByArith(F, inA, inC, inverse)),
			Case(
				"the second row gives unit weight in the second column",
				ByArith(F, inA, inB, inC, inD, inverse, unit)),
		))
	})
}

// minorRowSum — a sum over a finite set of labels of a function that vanishes off two distinct labels
// u and v is its value at u plus its value at v.
func minorRowSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀L:set(num → num). ∀f:((num → num) → A). ∀u v:(num → num).",
		Hypotheses: []string{
			"finite(L)", "u ≠ v", "u ∈ L", "v ∈ L",
			"∀w:(num → num). w ∈ L ⇒ f(w) ∈ R.carrier",
			"∀w:(num → num). w ∈ L ∧ w ≠ u ∧ w ≠ v ⇒ f(w) = R.zero",
		},
		Conclusion: "module_sum(R.add, R.zero, L, f) = f(u) + f(v)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		L *Expr[Set[siteLabel]],
		f *Arrow[siteLabel, A],
		u, v *Arrow[Nat, Nat],
		finite, distinct, hasU, hasV, carrier, outside Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		values := a.TermAs[Set[A]]("R.carrier")
		add := a.TermAs[Op[A]]("R.add")
		zero := a.TermAs[A]("R.zero")
		single := a.TermAs[Set[siteLabel]]("{v}")
		pair := a.TermAs[Set[siteLabel]]("{u, v}")
		additive := comm_ring.AddMonoidOn.At(ring)
		contained := a.Have(
			"the two surviving labels belong to the row",
			"{u, v} ⊆ L",
			By(hasU, hasV, set_order.SingSubset.At(L, v), set_order.InsertSubset.At(single, L, u)))
		supported := a.Have(
			"all terms off the two selected labels vanish",
			"∀w:(num → num). w ∈ L ∧ w ∉ {u, v} ⇒ f(w) = R.zero",
			BySets(outside))
		reduced := a.Have(
			"discard the vanishing terms",
			"module_sum(R.add, R.zero, L, f) = module_sum(R.add, R.zero, {u, v}, f)",
			By(
				R,
				finite,
				carrier,
				contained,
				supported,
				additive,
				finite_sum.ModuleSumSupport.At(values, add, zero, L, pair, f)))
		a.Show(
			"the sum over the two surviving labels is their two terms",
			By(
				reduced,
				distinct,
				hasU,
				hasV,
				At(carrier, u),
				At(carrier, v),
				comm_ring.PairSum.Read(R).At(f, u, v)))
	})
}

// minorMapCoefficient — a map at the site s of a tensor on {s, t} has at the two-site word of a and b
// the sum over the labels u at s of M(a, u) times the tensor's coefficient at the word of u and b.
func minorMapCoefficient(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀s t:B. " +
			"∀T:site_tensor(A, B). " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀a b:(num → num).",
		Hypotheses: []string{"s ≠ t", "site_tensor_on(R, {s, t}, T)", "a ∈ L", "b ∈ T.labels(t)"},
		Conclusion: "site_map(R, s, L, M, T).coeff(«minorWord»(s, t, a, b)) = " +
			"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). M(a, u) * «minorEntry»(T, s, t, u, b))",
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		s, t *Expr[B],
		T *Expr[SiteTensor[A, B]],
		L *Expr[Set[siteLabel]],
		M *Arrow[siteLabel, Fun[siteLabel, A]],
		a, b *Arrow[Nat, Nat],
		distinct, tensor, firstLabel, secondLabel Fact,
	) {
		pair := arg.TermAs[Set[B]]("{s, t}")
		otherLabels := arg.Have(
			"the label on the second site and the padded labels remain admissible",
			"∀k:B. k ≠ s ⇒ «minorWord»(s, t, a, b, k) ∈ T.labels(k)",
			Derive(func(d *Argument) {
				k := d.FixAs[B]("k")
				other := d.Assume()
				d.Cases(d.Term("k = t"))
				d.When(
					"the second site has a label of the original tensor",
					func(e *Argument, atT Fact) {
						e.Show(
							"read the second label",
							BySets(other, atT, secondLabel))
					})
				d.Otherwise(
					"the other sites are outside the pair",
					func(e *Argument, notT Fact) {
						outside := e.Have(
							"the site is inactive",
							"k ∉ {s, t}",
							BySets(other, notT))
						padded := e.Have(
							"the inactive label set contains only the default",
							"T.labels(k) = {λi:num. 0}",
							By(tensor, outside, site_tensor.OnOutside.At(R, pair, T, k)))
						e.Show(
							"use the padded label outside the two sites",
							BySets(other, notT, padded))
					})
			}))
		mapped := arg.Have(
			"the local map sums over replacements of the first label",
			"site_map(R, s, L, M, T).coeff(«minorWord»(s, t, a, b)) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    T.labels(s), "+
				"    λu:(num → num). M(a, u) * T.coeff(λk:B. COND(k = s, u, «minorWord»(s, t, a, b, k))))",
			Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteCoeffDef)),
			By(distinct, firstLabel, otherLabels))
		changed := arg.Have(
			"replacing the first letter gives the new two-site word",
			"∀u:(num → num). (λk:B. COND(k = s, u, «minorWord»(s, t, a, b, k))) = «minorWord»(s, t, u, b)",
			Derive(func(d *Argument) {
				d.FixAs[siteLabel]("u")
				d.Show(
					"read both words at an arbitrary site",
					Funext(),
					BySets())
			}))
		before := arg.TermAs[Fun[siteLabel, A]](
			"λu:(num → num). R.mul(M(a, u), T.coeff(λk:B. COND(k = s, u, «minorWord»(s, t, a, b, k))))")
		after := arg.TermAs[Fun[siteLabel, A]](
			"λu:(num → num). R.mul(M(a, u), «minorEntry»(T, s, t, u, b))")
		arg.Show(
			"evaluate each summand at the replaced word",
			By(
				mapped,
				changed,
				finite_sum.ModuleSumCongruence.At(arg.TermAs[Op[A]]("R.add"),
					arg.TermAs[A]("R.zero"), arg.TermAs[Set[siteLabel]]("T.labels(s)"), before, after)))
	})
}

// minorSparseCoefficient — where the row of the map at v vanishes off two labels a and b, that sum has
// two terms, the one at a and the one at b.
func minorSparseCoefficient(ctx *Script, readRow, sum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀s t:B. " +
			"∀T:site_tensor(A, B). " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A). " +
			"∀a b v w:(num → num).",
		Hypotheses: []string{
			"s ≠ t", "site_tensor_on(R, {s, t}, T)", "a ≠ b", "a ∈ T.labels(s)", "b ∈ T.labels(s)",
			"v ∈ L", "w ∈ T.labels(t)", "∀p q:(num → num). M(p, q) ∈ R.carrier",
			"∀u:(num → num). u ≠ a ∧ u ≠ b ⇒ M(v, u) = R.zero",
		},
		Conclusion: "site_map(R, s, L, M, T).coeff(«minorWord»(s, t, v, w)) = " +
			"M(v, a) * «minorEntry»(T, s, t, a, w) + M(v, b) * «minorEntry»(T, s, t, b, w)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		s, t *Expr[B],
		T *Expr[SiteTensor[A, B]],
		L *Expr[Set[siteLabel]],
		M *Arrow2[siteLabel, siteLabel, A],
		a, b, v, w *Arrow[Nat, Nat],
		distinct, tensor, distinctRows, inA, inB, inV, inW, entries, outside Fact,
	) {
		ring := arg.TermAs[RingOps[A]]("R")
		pair := arg.TermAs[Set[B]]("{s, t}")
		rows := arg.TermAs[Set[siteLabel]]("T.labels(s)")
		summands := arg.TermAs[Fun[siteLabel, A]]("λu:(num → num). M(v, u) * «minorEntry»(T, s, t, u, w)")
		mapped := arg.Have(
			"read the mapped row as a sum over the original labels",
			"site_map(R, s, L, M, T).coeff(«minorWord»(s, t, v, w)) = "+
				"module_sum(R.add, R.zero, T.labels(s), λu:(num → num). M(v, u) * «minorEntry»(T, s, t, u, w))",
			By(distinct, tensor, inV, inW, At(readRow, ring, s, t, T, L, M, v, w)))
		finite := arg.Have(
			"the first site has finitely many labels",
			"finite(T.labels(s))",
			By(tensor, site_tensor.OnLabelsFinite.At(ring, pair, T, s)))
		inRing := arg.Have(
			"each product in the row lies in the ring carrier",
			"∀u:(num → num). M(v, u) * «minorEntry»(T, s, t, u, w) ∈ R.carrier",
			Derive(func(d *Argument) {
				u := d.FixAs[siteLabel]("u")
				word := d.TermAs[siteWord]("«minorWord»(s, t, u, w)")
				coefficient := d.TermAs[A]("«minorEntry»(T, s, t, u, w)")
				d.Show(
					"multiply a row entry by a tensor coefficient",
					By(
						R,
						tensor,
						At(entries, v, u),
						site_tensor.OnCoeffIn.At(ring, pair, T, word),
						comm_ring.MulIn.At(ring, d.TermAs[A]("M(v, u)"), coefficient)))
			}))
		vanishing := arg.Have(
			"only the two selected rows contribute",
			"∀u:(num → num). u ∈ T.labels(s) ∧ u ≠ a ∧ u ≠ b ⇒ M(v, u) * «minorEntry»(T, s, t, u, w) = R.zero",
			Derive(func(d *Argument) {
				u := d.FixAs[siteLabel]("u")
				off := d.Assume()
				coeff := d.TermAs[A]("«minorEntry»(T, s, t, u, w)")
				d.Show(
					"zero row entries contribute zero",
					By(
						R,
						tensor,
						off,
						At(outside, u),
						site_tensor.OnCoeffIn.At(ring, pair, T, d.TermAs[siteWord]("«minorWord»(s, t, u, w)")),
						comm_ring.MulLeftZeroOn.At(ring, coeff)))
			}))
		arg.Show(
			"keep only the two supported summands",
			By(
				R,
				mapped,
				finite,
				distinctRows,
				inA,
				inB,
				inRing,
				vanishing,
				At(sum, ring, rows, summands, a, b)))
	})
}

// minorDiagonalWords — the two numbered labels are number_label(0) and number_label(1), which differ;
// and the diagonal on {s, t} has coefficient one at a two-site word whose labels agree, zero elsewhere.
func minorDiagonalWords(ctx *Script) (labels, entry *GoalStackNode) {
	labels = ctx.Lemma("number_labels(2) = {number_label(0), number_label(1)} ∧ "+
		"number_label(0) ≠ number_label(1)", func(a *Argument) {
		low := a.TermAs[siteLabel]("number_label(0)")
		high := a.TermAs[siteLabel]("number_label(1)")
		two := a.TermAs[Nat]("2")
		pair := a.TermAs[Set[siteLabel]]("{number_label(0), number_label(1)}")
		labels := a.TermAs[Set[siteLabel]]("number_labels(2)")
		atZero := a.Have(
			"the two labels take different values at zero",
			"number_label(0, 0) ≠ number_label(1, 0)",
			Simp(Fwd(site_tensor.NumberLabelDef)),
			ByArith())
		distinct := a.Have(
			"the two labels are distinct",
			"number_label(0) ≠ number_label(1)",
			By(Normalized, atZero))
		lowIndex := a.Have(
			"the first label has index zero",
			"∃n:num. n < 2 ∧ number_label(0) = number_label(n)",
			Witness(a.Term("0")),
			ByArith())
		highIndex := a.Have(
			"the second label has index one",
			"∃n:num. n < 2 ∧ number_label(1) = number_label(n)",
			Witness(a.Term("1")),
			ByArith())
		inLow := a.Have(
			"zero is one of the two labels",
			"number_label(0) ∈ number_labels(2)",
			Simp(Fwd(site_tensor.NumberLabelsDef)),
			BySets(lowIndex))
		inHigh := a.Have(
			"one is one of the two labels",
			"number_label(1) ∈ number_labels(2)",
			Simp(Fwd(site_tensor.NumberLabelsDef)),
			BySets(highIndex))
		subset := a.Have(
			"both labels belong to the standard two-label set",
			"{number_label(0), number_label(1)} ⊆ number_labels(2)",
			BySets(inLow, inHigh))
		size := a.Have(
			"the displayed pair has size two",
			"card({number_label(0), number_label(1)}) = 2",
			By(distinct, cardinality.HasSizePair.At(low, high), cardinality.HasSizeDef.At(pair, two)))
		a.Show(
			"the two displayed labels exhaust the standard set",
			By(
				distinct,
				subset,
				size,
				site_tensor.NumberLabelsCard.At(two),
				cardinality.CardSubsetEq.At(pair, labels)))
	})
	entry = ctx.Lemma(Statement{
		Binders:    "∀R:ring_ops(A). ∀s t:B. ∀L:set(num → num). ∀a b:(num → num).",
		Hypotheses: []string{"s ≠ t", "a ∈ L"},
		Conclusion: "site_diagonal(R, {s, t}, L).coeff(«minorWord»(s, t, a, b)) = " +
			"COND(a = b, R.one, R.zero)",
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		s, t *Expr[B],
		L *Expr[Set[siteLabel]],
		a, b *Arrow[Nat, Nat],
		distinct, inA Fact,
	) {
		sameLabel := arg.Have(
			"the word is a diagonal word exactly when the labels coincide",
			"(∃u:(num → num). u ∈ L ∧ «minorWord»(s, t, a, b) = (λk:B. COND(k ∈ {s, t}, u, λi:num. 0))) ⇔ "+
				"a = b",
			Derive(func(c *Argument) {
				c.Iff()
				c.Forward(
					"the repeated label equals both chosen labels",
					func(d *Argument, constant Fact) {
						_, repeated := d.Unpack(constant, "u")
						d.Show(
							"read the word at each of the two distinct sites",
							BySets(repeated, distinct))
					})
				c.Backward(
					"repeat the first label on the two sites",
					func(d *Argument, equal Fact) {
						d.Take(a)
						d.Show(
							"the repeated label gives the word",
							BySets(distinct, equal, inA))
					})
			}))
		arg.Show(
			"read the diagonal coefficient from the common-label criterion",
			Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
			By(sameLabel))
	})
	return
}

// minorMappedIdentity — mapping the site s by the inverse of a nonsingular two-by-two minor gives a
// tensor on {s, t}, a restriction of T, whose minor at the new labels l, h is the identity matrix.
func minorMappedIdentity(
	ctx *Script,
	inverseMatrix, sparseCoefficient *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀s t:B. ∀T:site_tensor(A, B). ∀a b c e l h:(num → num).",
		Hypotheses: []string{
			"s ≠ t", "a ≠ b", "site_tensor_on(field_ring(F), {s, t}, T)",
			"a ∈ T.labels(s)", "b ∈ T.labels(s)", "c ∈ T.labels(t)", "e ∈ T.labels(t)",
			"«minorEntry»(T, s, t, a, c) * «minorEntry»(T, s, t, b, e) - " +
				"«minorEntry»(T, s, t, a, e) * «minorEntry»(T, s, t, b, c) ≠ " +
				"field_ring(F).zero",
		},
		Conclusion: "site_tensor_on(field_ring(F), " +
			"    {s, t}, " +
			"    «minorMapped»(F, T, s, t, a, b, c, e, l, h)) ∧ " +
			"site_restriction(field_ring(F), {s, t}, «minorMapped»(F, T, s, t, a, b, c, e, l, h), T) ∧ " +
			"(∀v w:(num → num). " +
			"    v ∈ {l, h} ∧ w ∈ {l, h} ⇒ " +
			"    «minorEntry»(«minorMapped»(F, T, s, t, a, b, c, e, l, h), s, t, v, COND(w = l, c, e)) = " +
			"    COND(v = w, field_ring(F).one, field_ring(F).zero))",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		s, t *Expr[B],
		T *Expr[SiteTensor[A, B]],
		a, b, c, e, l, h *Arrow[Nat, Nat],
		distinct, distinctRows, tensor, inA, inB, inC, inE, nonsingular Fact,
	) {
		fieldOps := arg.TermAs[FieldOps[A]]("F")
		R := arg.TermAs[RingOps[A]]("field_ring(F)")
		sites := arg.TermAs[Set[B]]("{s, t}")
		labels := arg.TermAs[Set[siteLabel]]("{l, h}")
		row := arg.TermAs[Fun[siteLabel, Fun[siteLabel, A]]]("«minorRow»(F, T, s, t, a, b, c, e, l)")
		m00 := arg.TermAs[A]("«minorEntry»(T, s, t, a, c)")
		m01 := arg.TermAs[A]("«minorEntry»(T, s, t, a, e)")
		m10 := arg.TermAs[A]("«minorEntry»(T, s, t, b, c)")
		m11 := arg.TermAs[A]("«minorEntry»(T, s, t, b, e)")
		ring := arg.Have(
			"use the operations of the coefficient field",
			"comm_ring_on(field_ring(F))",
			By(F, field.RingOn.At(fieldOps)))
		finiteness := arg.Have(
			"the output labels and the pair of sites form finite sets",
			"finite({l, h}) ∧ finite({s, t}) ∧ s ∈ {s, t}",
			BySets(finite_set.FiniteSing, finite_set.FiniteInsert))
		entries := arg.Have(
			"all four matrix entries are in the field carrier",
			"«minorEntry»(T, s, t, a, c) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, a, e) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, b, c) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, b, e) ∈ field_ring(F).carrier",
			By(
				ring,
				tensor,
				site_tensor.OnCoeffIn.At(R, sites, T, arg.TermAs[siteWord]("«minorWord»(s, t, a, c)")),
				site_tensor.OnCoeffIn.At(R, sites, T, arg.TermAs[siteWord]("«minorWord»(s, t, a, e)")),
				site_tensor.OnCoeffIn.At(R, sites, T, arg.TermAs[siteWord]("«minorWord»(s, t, b, c)")),
				site_tensor.OnCoeffIn.At(R, sites, T, arg.TermAs[siteWord]("«minorWord»(s, t, b, e)"))))
		adjugate := arg.Conjuncts(
			GroupPremises(F, entries, nonsingular, At(inverseMatrix, fieldOps, m00, m01, m10, m11)),
			"m11 over the determinant lies in the field",
			"−m01 over the determinant lies in the field",
			"−m10 over the determinant lies in the field",
			"m00 over the determinant lies in the field",
			"the inverse's first row meets the minor's first column in one",
			"the inverse's first row meets the minor's second column in zero",
			"the inverse's second row meets the minor's first column in zero",
			"the inverse's second row meets the minor's second column in one")
		mapCarrier := arg.Have(
			"all local map entries lie in the field carrier",
			"∀v w:(num → num). «minorRow»(F, T, s, t, a, b, c, e, l, v, w) ∈ field_ring(F).carrier",
			By(F, ring, adjugate[0], adjugate[1], adjugate[2], adjugate[3], comm_ring.ZeroIn.At(R)))
		mapOn := arg.Have(
			"the adjugate map preserves the two-site tensor format",
			"site_tensor_on(field_ring(F), {s, t}, «minorMapped»(F, T, s, t, a, b, c, e, l, h))",
			By(ring, tensor, finiteness, mapCarrier, site_tensor.MapOn.At(R, sites, s, labels, row, T)))
		mapRestricts := arg.Have(
			"the local adjugate map is a restriction",
			"site_restriction(field_ring(F), {s, t}, «minorMapped»(F, T, s, t, a, b, c, e, l, h), T)",
			By(
				tensor,
				finiteness,
				mapCarrier,
				site_tensor.RestrictionRefl.At(R, sites, T),
				site_tensor.RestrictionMap.At(R, sites, s, labels, row, T, T)))
		coefficients := arg.Have(
			"the selected columns of the mapped tensor form the identity",
			Statement{
				Binders: "∀v w:(num → num).",
				Hypotheses: []string{
					"v ∈ {l, h}",
					"w ∈ {l, h}",
				},
				Conclusion: "«minorEntry»(«minorMapped»(F, T, s, t, a, b, c, e, l, h), " +
					"    s, " +
					"    t, " +
					"    v, " +
					"    COND(w = l, c, e)) = " +
					"COND(v = w, field_ring(F).one, field_ring(F).zero)",
			},
			Derive(func(d *Argument) {
				v := d.FixAs[siteLabel]("v")
				d.FixAs[siteLabel]("w")
				selected := d.Assume()
				column := d.TermAs[siteLabel]("COND(w = l, c, e)")
				allowedColumn := d.Have(
					"each decoded column is a label of the original tensor",
					"COND(w = l, c, e) ∈ T.labels(t)",
					By(inC, inE))
				zeroOutside := d.Have(
					"the local map is supported on the two selected rows",
					"∀u:(num → num). u ≠ a ∧ u ≠ b ⇒ «minorRow»(F, T, s, t, a, b, c, e, l, v, u) = field_ring(F).zero",
					BySets())
				action := d.Have(
					"evaluate the mapped coefficient using the two adjugate entries",
					"«minorEntry»(«minorMapped»(F, T, s, t, a, b, c, e, l, h), s, t, v, COND(w = l, c, e)) = "+
						"«minorRow»(F, T, s, t, a, b, c, e, l, v, a) * «minorEntry»(T, s, t, a, COND(w = l, c, e)) + "+
						"«minorRow»(F, T, s, t, a, b, c, e, l, v, b) * «minorEntry»(T, s, t, b, COND(w = l, c, e))",
					By(
						ring,
						distinct,
						tensor,
						distinctRows,
						inA,
						inB,
						selected,
						allowedColumn,
						mapCarrier,
						zeroOutside,
						At(sparseCoefficient, R, s, t, T, labels, row, a, b, v, column)))
				d.Cases(d.Term("v = l"))
				d.When(
					"use the first row of the inverse minor",
					func(f *Argument, first Fact) {
						f.Cases(f.Term("w = l"))
						f.When(
							"the first row selects the first column",
							func(g *Argument, same Fact) {
								g.Show(
									"the first diagonal coefficient is one",
									By(distinctRows, action, first, same, adjugate[4]))
							})
						f.Otherwise(
							"the first row cancels the second column",
							func(g *Argument, other Fact) {
								g.Show(
									"the mixed coefficient vanishes",
									By(distinctRows, action, first, other, adjugate[5]))
							})
					})
				d.Otherwise(
					"use the second row of the inverse minor",
					func(f *Argument, second Fact) {
						f.Cases(f.Term("w = l"))
						f.When(
							"the second row cancels the first column",
							func(g *Argument, other Fact) {
								g.Show(
									"the other mixed coefficient vanishes",
									By(distinctRows, action, second, other, adjugate[6]))
							})
						f.Otherwise(
							"the second row selects the second column",
							func(g *Argument, same Fact) {
								equal := g.Have(
									"both labels denote the second row and column",
									"v = w",
									BySets(selected, second, same))
								g.Show(
									"the second diagonal coefficient is one",
									By(distinctRows, action, second, same, equal, adjugate[7]))
							})
					})
			}))
		arg.Show(
			"the mapped tensor is a valid restriction with identity coefficients on the selected columns",
			By(mapOn, mapRestricts, coefficients))
	})
}

// restrictMinorIdentity — a tensor on two sites with a nonsingular two-by-two minor has the diagonal
// on two labels l, h as a restriction: the mapped tensor above, read at the identity minor.
func restrictMinorIdentity(
	ctx *Script,
	mappedIdentity, readWord, readDiagonal *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀s t:B. ∀T:site_tensor(A, B). ∀a b c e l h:(num → num).",
		Hypotheses: []string{
			"s ≠ t", "a ≠ b", "site_tensor_on(field_ring(F), {s, t}, T)",
			"a ∈ T.labels(s)", "b ∈ T.labels(s)", "c ∈ T.labels(t)", "e ∈ T.labels(t)",
			"«minorEntry»(T, s, t, a, c) * «minorEntry»(T, s, t, b, e) - " +
				"«minorEntry»(T, s, t, a, e) * «minorEntry»(T, s, t, b, c) ≠ " +
				"field_ring(F).zero",
		},
		Conclusion: "site_restriction(field_ring(F), " +
			"    {s, t}, " +
			"    site_diagonal(field_ring(F), {s, t}, {l, h}), " +
			"    T)",
	}, func(
		arg *Argument,
		F field.FieldFact[on.F],
		s, t *Expr[B],
		T *Expr[SiteTensor[A, B]],
		a, b, c, e, l, h *Arrow[Nat, Nat],
		distinct, distinctRows, tensor, inA, inB, inC, inE, nonsingular Fact,
	) {
		fieldOps := arg.TermAs[FieldOps[A]]("F")
		ring := arg.TermAs[RingOps[A]]("field_ring(F)")
		pair := arg.TermAs[Set[B]]("{s, t}")
		labels := arg.TermAs[Set[siteLabel]]("{l, h}")
		mapped := arg.TermAs[SiteTensor[A, B]]("«minorMapped»(F, T, s, t, a, b, c, e, l, h)")
		diagonal := arg.TermAs[SiteTensor[A, B]]("site_diagonal(field_ring(F), {s, t}, {l, h})")
		copyLabels := arg.TermAs[Fun[B, Fun[siteLabel, siteLabel]]](
			"λk:B. λv:(num → num). COND(k = s, v, COND(v = l, c, e))")
		defaultLabel := arg.TermAs[siteWord]("λk:B. λi:num. 0")
		ringOn := arg.Have(
			"the field gives a commutative coefficient ring",
			"comm_ring_on(field_ring(F))",
			By(F, field.RingOn.At(fieldOps)))
		mappedFacts := arg.Conjuncts(
			GroupPremises(
				F,
				distinct,
				distinctRows,
				tensor,
				inA,
				inB,
				inC,
				inE,
				nonsingular,
				At(mappedIdentity, fieldOps, s, t, T, a, b, c, e, l, h)),
			"the transformed tensor lies on the two sites",
			"it is a restriction of T",
			"its minor on the chosen columns is the identity")
		finite := arg.Have(
			"both sites and both output labels form finite sets",
			"finite({s, t}) ∧ finite({l, h})",
			SplitConjAll(
				Case(
					"the site pair is finite",
					By(finite_set.FiniteSing.At(t), finite_set.FiniteInsert.At(s, arg.TermAs[Set[B]]("{t}")))),
				Case(
					"the output label pair is finite",
					By(finite_set.FiniteSing.At(h), finite_set.FiniteInsert.At(l, arg.TermAs[Set[siteLabel]]("{h}")))),
			))
		diagonalOn := arg.Have(
			"the binary diagonal is a tensor on the pair",
			"site_tensor_on(field_ring(F), {s, t}, site_diagonal(field_ring(F), {s, t}, {l, h}))",
			By(
				ringOn,
				finite,
				set_order.SubsetRefl.At(pair),
				site_tensor.DiagonalOn.At(ring, pair, pair, labels)))
		diagonalLabels := arg.Have(
			"the diagonal has the two output labels on both sites",
			"∀k:B. k ∈ {s, t} ⇒ site_diagonal(field_ring(F), {s, t}, {l, h}).labels(k) = {l, h}",
			Derive(func(d *Argument) {
				d.FixAs[B]("k")
				onPair := d.Assume()
				d.Show(
					"the active-label branch is the output pair",
					Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteLabelsDef)),
					By(onPair))
			}))
		copyAllowed := arg.Have(
			"at the second site read the old column label selected by the new label",
			Statement{
				Binders: "∀k:B. ∀v:(num → num).",
				Hypotheses: []string{
					"k ∈ {s, t}",
					"v ∈ site_diagonal(field_ring(F), {s, t}, {l, h}).labels(k)",
				},
				Conclusion: "COND(k = s, v, COND(v = l, c, e)) ∈ " +
					"«minorMapped»(F, T, s, t, a, b, c, e, l, h).labels(k)",
			},
			Derive(func(d *Argument) {
				k := d.FixAs[B]("k")
				d.FixAs[siteLabel]("v")
				givenLabel := d.Assume()
				d.Cases(d.Term("k = s"))
				d.When(
					"at the first site keep the new row label",
					func(f *Argument, first Fact) {
						f.Show(
							"the row map provides that label",
							Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
							By(first, givenLabel, At(diagonalLabels, k)))
					})
				d.Otherwise(
					"at the second site use the corresponding old column label",
					func(f *Argument, second Fact) {
						atT := f.Have(
							"the other site is the second site",
							"k = t",
							BySets(givenLabel, second))
						f.Show(
							"both original column labels are available",
							Simp(Fwd(site_tensor.SiteMapDef), Fwd(site_tensor.SiteLabelsDef)),
							By(inC, inE, second, atT))
					})
			}))
		copyCoefficients := arg.Have(
			"copying the two selected columns gives the diagonal coefficients",
			Statement{
				Binders: "∀y:(B → num → num).",
				Hypotheses: []string{
					"y ∈ «Words»({s, t}, site_diagonal(field_ring(F), {s, t}, {l, h}).labels)",
				},
				Conclusion: "site_diagonal(field_ring(F), {s, t}, {l, h}).coeff(y) = " +
					"«minorMapped»(F, T, s, t, a, b, c, e, l, h).coeff( " +
					"    λk:B. COND(k ∈ {s, t}, COND(k = s, y(k), COND(y(k) = l, c, e)), λi:num. 0))",
			},
			Derive(func(d *Argument) {
				y := d.FixAs[siteWord]("y")
				valid := d.Assume()
				labelSets := d.TermAs[Fun[B, Set[siteLabel]]](
					"site_diagonal(field_ring(F), {s, t}, {l, h}).labels")
				left := d.TermAs[siteLabel]("y(s)")
				right := d.TermAs[siteLabel]("y(t)")
				inSites := d.Have(
					"both sites lie in the pair",
					"s ∈ {s, t} ∧ t ∈ {s, t}",
					BySets())
				chosen := d.Have(
					"both coordinates are permitted diagonal labels",
					"y(s) ∈ {l, h} ∧ y(t) ∈ {l, h}",
					By(
						valid,
						inSites,
						At(diagonalLabels, s),
						At(diagonalLabels, t),
						indexed_functions.IndexedFunctionsCoordinate.At(pair, defaultLabel, labelSets, s, y),
						indexed_functions.IndexedFunctionsCoordinate.At(pair, defaultLabel, labelSets, t, y)))
				original := d.Have(
					"recover the input word from its two labels",
					"y = «minorWord»(s, t, y(s), y(t))",
					By(distinct, valid, At(readWord, s, t, labelSets, y)))
				copied := d.Have(
					"copying preserves the first label and decodes the second",
					"(λk:B. COND(k ∈ {s, t}, COND(k = s, y(k), COND(y(k) = l, c, e)), λi:num. 0)) = "+
						"«minorWord»(s, t, y(s), COND(y(t) = l, c, e))",
					Funext(),
					BySets())
				diagValue := d.Have(
					"the diagonal coefficient indicates equality of the labels",
					"«minorEntry»(site_diagonal(field_ring(F), {s, t}, {l, h}), s, t, y(s), y(t)) = "+
						"COND(y(s) = y(t), field_ring(F).one, field_ring(F).zero)",
					By(distinct, chosen, At(readDiagonal, ring, s, t, labels, left, right)))
				mappedValue := d.Have(
					"the identity minor has the same coefficient",
					"«minorEntry»(«minorMapped»(F, T, s, t, a, b, c, e, l, h), s, t, y(s), COND(y(t) = l, c, e)) = "+
						"COND(y(s) = y(t), field_ring(F).one, field_ring(F).zero)",
					By(chosen, At(mappedFacts[2], left, right)))
				d.Show(
					"replace both words by their two-site readings",
					By(Normalized, original, copied, diagValue, mappedValue))
			}))
		selectColumns := arg.Have(
			"the label-copy map restricts the transformed tensor to the diagonal",
			"site_restriction(field_ring(F), "+
				"    {s, t}, "+
				"    site_diagonal(field_ring(F), {s, t}, {l, h}), "+
				"    «minorMapped»(F, T, s, t, a, b, c, e, l, h))",
			By(
				ringOn,
				diagonalOn,
				mappedFacts[0],
				copyAllowed,
				copyCoefficients,
				site_tensor.RestrictionByLabelMap.At(ring, pair, diagonal, mapped, copyLabels)))
		arg.Show(
			"compose the label copy with the adjugate action",
			By(selectColumns, mappedFacts[1], site_tensor.RestrictionTrans.At(ring, pair, diagonal, mapped, T)))
	})
}

// provePairMinorRestriction — the proof of PairMinorRestrictsDiagonal: the two words give the rows
// x(s), y(s) and the columns x(t), y(t) of a nonsingular minor, and restrictMinorIdentity at the two
// numbered labels gives the binary diagonal.
func provePairMinorRestriction(ctx *Script, headline string) *GoalStackNode {
	readWord := wordFromTwoSites(ctx)
	inverseMatrix := minorInverseMatrix(ctx)
	sum := minorRowSum(ctx)
	readRow := minorMapCoefficient(ctx)
	sparseCoefficient := minorSparseCoefficient(ctx, readRow, sum)
	standardLabels, diagonalEntry := minorDiagonalWords(ctx)
	identity := minorMappedIdentity(ctx, inverseMatrix, sparseCoefficient)
	restrict := restrictMinorIdentity(ctx, identity, readWord, diagonalEntry)

	return ctx.Theorem(headline, func(
		a *Argument,
		F field.FieldFact[on.F],
		s, t *Expr[B],
		T *Expr[SiteTensor[A, B]],
		x, y *Arrow2[B, Nat, Nat],
		distinct, tensor, xWord, yWord, nonsingular Fact,
	) {
		ring := a.TermAs[RingOps[A]]("field_ring(F)")
		fieldOps := a.TermAs[FieldOps[A]]("F")
		pair := a.TermAs[Set[B]]("{s, t}")
		single := a.TermAs[Set[B]]("{s}")
		pad := a.TermAs[siteWord]("λk:B. λi:num. 0")
		labels := a.TermAs[Fun[B, Set[siteLabel]]]("T.labels")
		xs := a.TermAs[siteLabel]("x(s)")
		ys := a.TermAs[siteLabel]("y(s)")
		xt := a.TermAs[siteLabel]("x(t)")
		yt := a.TermAs[siteLabel]("y(t)")
		xy := a.TermAs[siteWord]("«splice»({s}, x, y)")
		yx := a.TermAs[siteWord]("«splice»({s}, y, x)")
		low := a.TermAs[siteLabel]("number_label(0)")
		high := a.TermAs[siteLabel]("number_label(1)")

		bothSites := a.Have(
			"both sites belong to the pair",
			"s ∈ {s, t} ∧ t ∈ {s, t}",
			BySets())
		selected := a.Have(
			"the words choose permissible row and column labels",
			"x(s) ∈ T.labels(s) ∧ y(s) ∈ T.labels(s) ∧ x(t) ∈ T.labels(t) ∧ y(t) ∈ T.labels(t)",
			SplitConjAll(
				Case(
					"the first row is a tensor label",
					By(xWord, bothSites, indexed_functions.IndexedFunctionsCoordinate.At(pair, pad, labels, s, x))),
				Case(
					"the second row is a tensor label",
					By(yWord, bothSites, indexed_functions.IndexedFunctionsCoordinate.At(pair, pad, labels, s, y))),
				Case(
					"the first column is a tensor label",
					By(xWord, bothSites, indexed_functions.IndexedFunctionsCoordinate.At(pair, pad, labels, t, x))),
				Case(
					"the second column is a tensor label",
					By(yWord, bothSites, indexed_functions.IndexedFunctionsCoordinate.At(pair, pad, labels, t, y))),
			))
		left := a.Have(
			"the first word has the first row and column",
			"x = «minorWord»(s, t, x(s), x(t))",
			By(distinct, xWord, At(readWord, s, t, labels, x)))
		right := a.Have(
			"the second word has the second row and column",
			"y = «minorWord»(s, t, y(s), y(t))",
			By(distinct, yWord, At(readWord, s, t, labels, y)))
		mixedXY := a.Have(
			"the first mixed word still uses permissible labels",
			"«splice»({s}, x, y) ∈ «Words»({s, t}, T.labels)",
			By(xWord, yWord, indexed_functions.SplicedWord.At(pair, single, labels, x, y)))
		mixedYX := a.Have(
			"the second mixed word still uses permissible labels",
			"«splice»({s}, y, x) ∈ «Words»({s, t}, T.labels)",
			By(xWord, yWord, indexed_functions.SplicedWord.At(pair, single, labels, y, x)))
		mixedLabelsXY := a.Have(
			"the first splice chooses the first row and second column",
			"«splice»({s}, x, y)(s) = x(s) ∧ «splice»({s}, x, y)(t) = y(t)",
			BySets(distinct))
		mixedLabelsYX := a.Have(
			"the second splice chooses the second row and first column",
			"«splice»({s}, y, x)(s) = y(s) ∧ «splice»({s}, y, x)(t) = x(t)",
			BySets(distinct))
		crossLeft := a.Have(
			"the first splice is the off-diagonal word",
			"«splice»({s}, x, y) = «minorWord»(s, t, x(s), y(t))",
			By(Normalized, distinct, mixedXY, mixedLabelsXY, At(readWord, s, t, labels, xy)))
		crossRight := a.Have(
			"the second splice is the other off-diagonal word",
			"«splice»({s}, y, x) = «minorWord»(s, t, y(s), x(t))",
			By(Normalized, distinct, mixedYX, mixedLabelsYX, At(readWord, s, t, labels, yx)))
		determinant := a.Have(
			"the selected two-row and two-column determinant is nonzero",
			"«minorEntry»(T, s, t, x(s), x(t)) * «minorEntry»(T, s, t, y(s), y(t)) - "+
				"«minorEntry»(T, s, t, x(s), y(t)) * «minorEntry»(T, s, t, y(s), x(t)) ≠ "+
				"field_ring(F).zero",
			By(nonsingular, left, right, crossLeft, crossRight))
		carrierRing := a.Have(
			"the field gives the coefficient ring",
			"comm_ring_on(field_ring(F))",
			By(F, field.RingOn.At(fieldOps)))
		coefficients := a.Have(
			"the four entries of the selected minor belong to the coefficient field",
			"«minorEntry»(T, s, t, x(s), x(t)) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, x(s), y(t)) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, y(s), x(t)) ∈ field_ring(F).carrier ∧ "+
				"«minorEntry»(T, s, t, y(s), y(t)) ∈ field_ring(F).carrier",
			SplitConjAll(
				Case(
					"the first diagonal entry belongs to the field",
					By(
						carrierRing,
						tensor,
						site_tensor.OnCoeffIn.At(ring, pair, T, a.TermAs[siteWord]("«minorWord»(s, t, x(s), x(t))")))),
				Case(
					"the first off-diagonal entry belongs to the field",
					By(
						carrierRing,
						tensor,
						site_tensor.OnCoeffIn.At(ring, pair, T, a.TermAs[siteWord]("«minorWord»(s, t, x(s), y(t))")))),
				Case(
					"the second off-diagonal entry belongs to the field",
					By(
						carrierRing,
						tensor,
						site_tensor.OnCoeffIn.At(ring, pair, T, a.TermAs[siteWord]("«minorWord»(s, t, y(s), x(t))")))),
				Case(
					"the second diagonal entry belongs to the field",
					By(
						carrierRing,
						tensor,
						site_tensor.OnCoeffIn.At(ring, pair, T, a.TermAs[siteWord]("«minorWord»(s, t, y(s), y(t))")))),
			))
		rowDistinct := a.Have(
			"equal row labels would make the determinant vanish",
			"x(s) ≠ y(s)",
			Derive(func(b *Argument) {
				negated := b.SupposeNot()
				zero := b.Have(
					"with the two rows equal, the two products cancel by commutativity",
					"«minorEntry»(T, s, t, x(s), x(t)) * «minorEntry»(T, s, t, y(s), y(t)) - "+
						"«minorEntry»(T, s, t, x(s), y(t)) * «minorEntry»(T, s, t, y(s), x(t)) = "+
						"field_ring(F).zero",
					ByArith(F, negated, coefficients))
				b.Show(
					"this contradicts the nonsingular minor",
					By(zero, determinant))
			}))
		labelled := a.Have(
			"the row inverse and column relabelling give the binary diagonal",
			"site_restriction(field_ring(F), "+
				"    {s, t}, "+
				"    site_diagonal(field_ring(F), {s, t}, {number_label(0), number_label(1)}), "+
				"    T)",
			By(
				F,
				distinct,
				tensor,
				selected,
				determinant,
				rowDistinct,
				standardLabels,
				At(restrict, fieldOps, s, t, T, xs, ys, xt, yt, low, high)))
		a.Show(
			"use the standard labels for the binary diagonal",
			By(standardLabels, labelled))
	})
}
