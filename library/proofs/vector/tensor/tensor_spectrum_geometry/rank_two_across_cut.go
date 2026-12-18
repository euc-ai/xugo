package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// VanishingCutMinorsFactor — a tensor over a field all of whose two-by-two minors across a set S of
// sites vanish factors across S, as p(y on S) · q(y off S). Where some coefficient T(w) is
// not zero it serves as a pivot: p(x) = T(x on S, w off S) and q(x) = T(w on S, x off S) / T(w), and
// the vanishing minor at y and w is exactly T(y) = p · q. Where every coefficient is zero, p = q = 0.
var VanishingCutMinorsFactor = vanishingCutMinorsFactorThm{family.Add(registry.ProofEntry{
	Name: "VanishingCutMinorsFactor",
	Key:  "prop_21e309b6cc50d168",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"∀x y:(B → num → num). " +
				"    x ∈ «words»(J, T.labels) ∧ y ∈ «words»(J, T.labels) ⇒ " +
				"    «cutMinor»(T, S, x, y) = field_ring(F).zero",
		},
		Conclusion: "site_cut_factorization(field_ring(F), J, S, {0}, T)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "splice", Text: "λS:set(B). λx y:(B → num → num). λt:B. COND(t ∈ S, x(t), y(t))"},
			{Name: "cutMinor", Text: "λT:site_tensor(A, B). λS:set(B). λx y:(B → num → num). " +
				"    T.coeff(x) * T.coeff(y) - T.coeff(«splice»(S, x, y)) * T.coeff(«splice»(S, y, x))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		onT, minorsVanish Fact,
	) {
		ring := field.RingOn.Read(F)
		coefficients := site_tensor.OnCoeffIn.Read(ring).AsFact()
		a.Do(CutFactorizationSingleton.Read(ring).At(J, S, a.TermAs[Nat]("0"), T).Rw())
		a.Cases(
			a.TermAs[Bool]("∃w:(B → num → num). w ∈ «words»(J, T.labels) ∧ T.coeff(w) ≠ field_ring(F).zero"))
		a.When(
			"a word w with T(w) ≠ 0 is a pivot: p(x) = T(x on S, w off S), q(x) = T(w on S, x off S) / T(w)",
			func(b *Argument, pivotExists Fact) {
				w, pivotFacts := b.Unpack(pivotExists, "w")
				pivot := b.Conjuncts(
					pivotFacts,
					"w is a word of T",
					"T(w) is not zero")
				wordW, nonzero := pivot[0], pivot[1]
				pivotIn := b.MemberOf[on.F](b.TermAs[A]("T.coeff(w)"), GroupPremises(onT, coefficients.At(J, T, w)))
				inverse := field.InvIn.Read(F).At(pivotIn)
				unit := b.Have(
					"T(w) is invertible",
					"T.coeff(w) * F.inv(T.coeff(w)) = F.one",
					By(nonzero, field.MulRightInverseOn.Read(F).At(pivotIn)))
				b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λx:(B → num → num). T.coeff(«splice»(S, x, w))"))
				b.Take(b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
					"λx:(B → num → num). T.coeff(«splice»(S, w, x)) * F.inv(T.coeff(w))"))
				b.Show(
					"the two factors lie in F and multiply to T",
					SplitConj(
						Case(
							"p(x) and q(x) are coefficients of T, the second times the inverse pivot",
							Derive(func(c *Argument) {
								c.FixAs[Fun2[B, Nat, Nat]]("x")
								left := c.MemberOf[on.F](
									c.TermAs[A]("T.coeff(«splice»(S, x, w))"),
									GroupPremises(onT, coefficients.At(J, T, c.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, w)"))))
								right := c.MemberOf[on.F](
									c.TermAs[A]("T.coeff(«splice»(S, w, x))"),
									GroupPremises(onT, coefficients.At(J, T, c.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, w, x)"))))
								c.Show(
									"both lie in F",
									By(left, comm_ring.MulIn.Read(ring).At(right, inverse)))
							})),
						Case(
							"at a word y the vanishing minor at y and w is T(y) = p · q",
							Derive(func(c *Argument) {
								y := c.FixAs[Fun2[B, Nat, Nat]]("y")
								wordY := c.Assume()
								onS := c.Have(
									"on S the normalized word is the word",
									"«splice»(S, normalize_on(S, λk:num. 0, y), w) = «splice»(S, y, w)",
									Simp(Fwd(functions.NormalizeOnDef)),
									Funext(),
									BySets())
								offS := c.Have(
									"off S too: on J ∖ S it is the word, and off J both are the default",
									"«splice»(S, w, normalize_on(J ∖ S, λk:num. 0, y)) = «splice»(S, w, y)",
									Simp(Fwd(functions.NormalizeOnDef)),
									Funext(),
									Derive(func(d *Argument) {
										t := d.FixAs[B]("t")
										d.Show(
											"read y at t",
											BySets(
												wordY,
												indexed_functions.IndexedFunctionsInactive.At(
													J,
													d.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0"),
													d.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels"),
													t,
													y)))
									}))
								entries := c.Have(
									"the coefficients at y and at the two spliced words lie in F",
									"T.coeff(y) ∈ F.carrier ∧ "+
										"T.coeff(«splice»(S, y, w)) ∈ F.carrier ∧ "+
										"T.coeff(«splice»(S, w, y)) ∈ F.carrier",
									By(
										onT,
										coefficients.At(J, T, y),
										coefficients.At(J, T, c.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, w)")),
										coefficients.At(J, T, c.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, w, y)"))))
								c.Show(
									"cancel the pivot in the vanishing minor at y and w",
									Simp(Fwd(onS), Fwd(offS)),
									ByArith(
										F,
										entries,
										pivotIn,
										inverse,
										Scaled(c.TermAs[A]("F.inv(T.coeff(w))"), GroupPremises(wordY, wordW, minorsVanish.At(y, w))),
										Scaled(c.TermAs[A]("T.coeff(y)"), unit)))
							}))))
			})
		a.Otherwise(
			"every coefficient is zero, and so are the factors p = q = 0",
			func(b *Argument, noPivot Fact) {
				zero := b.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λx:(B → num → num). field_ring(F).zero")
				b.Take(zero)
				b.Take(zero)
				b.Show(
					"zero lies in F, and every coefficient is the product of zeros",
					SplitConj(
						Case(
							"zero lies in F",
							By(comm_ring.ZeroIn.Read(ring))),
						Case(
							"T(y) = 0 = 0 · 0 at every word y",
							Derive(func(c *Argument) {
								c.FixAs[Fun2[B, Nat, Nat]]("y")
								wordY := c.Assume()
								vanishes := c.Have(
									"T(y) is zero",
									"T.coeff(y) = field_ring(F).zero",
									By(noPivot, wordY))
								c.Show(
									"so it is 0 · 0",
									ByArith(F, vanishes))
							}))))
			})
	}),
})}

// CutMinorRestrictsDiagonal — a tensor over a field with a nonzero two-by-two minor across a cut S of
// its sites restricts to the binary diagonal on a site of S and a site off S. By induction on the
// number of sites: while one side of the cut has two sites, contracting one of them keeps a nonzero
// minor on fewer sites; when both sides are single sites, the minor is the nonsingular two-site minor.
var CutMinorRestrictsDiagonal = cutMinorRestrictsDiagonalThm{family.Add(registry.ProofEntry{
	Name: "CutMinorRestrictsDiagonal",
	Key:  "prop_9ae0013d393698b7",
	Build: family.Sections(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"S ≠ ∅",
			"J ∖ S ≠ ∅",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
			"«cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ " +
			"    t ∈ J ∖ S ∧ " +
			"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), T)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "splice", Text: "λS:set(B). λx y:(B → num → num). λt:B. COND(t ∈ S, x(t), y(t))"},
			{Name: "update", Text: "λx:(B → num → num). λs:B. λu:(num → num). λt:B. COND(t = s, u, x(t))"},
			{Name: "cutMinor", Text: "λT:site_tensor(A, B). λS:set(B). λx y:(B → num → num). " +
				"    T.coeff(x) * T.coeff(y) - T.coeff(«splice»(S, x, y)) * T.coeff(«splice»(S, y, x))"},
			{Name: "sliceSum", Text: "λR:ring_ops(A). " +
				"λT:site_tensor(A, B). " +
				"λs:B. " +
				"λK:set(num → num). " +
				"λx:(B → num → num). " +
				"    module_sum(R.add, R.zero, K, λu:(num → num). T.coeff(«update»(x, s, u)))"},
			{Name: "sliceMinor", Text: "λR:ring_ops(A). " +
				"λT:site_tensor(A, B). " +
				"λs:B. " +
				"λK:set(num → num). " +
				"λS:set(B). " +
				"λx y:(B → num → num). " +
				"    R.sub(R.mul(«sliceSum»(R, T, s, K, x), «sliceSum»(R, T, s, K, y)), " +
				"        R.mul(«sliceSum»(R, T, s, K, «splice»(S, x, y)), " +
				"            «sliceSum»(R, T, s, K, «splice»(S, y, x))))"},
		},
	}, proveCutMinorRestrictsDiagonal),
})}

// cutWordMoves — the two moves the reduction makes on a word: giving a site the default label, which
// leaves a word of any label function agreeing away from that site on the remaining sites, and giving
// an active site another of its labels.
func cutWordMoves(ctx *Script) (withoutSite, withLabel *GoalStackNode) {
	withoutSite = ctx.Lemma(Statement{
		Binders: "∀J:set(B). ∀L M:(B → set(num → num)). ∀s:B. ∀x:(B → num → num).",
		Hypotheses: []string{
			"∀t:B. t ≠ s ⇒ M(t) = L(t)",
			"x ∈ «words»(J, L)",
		},
		Conclusion: "«update»(x, s, λk:num. 0) ∈ «words»(J ∖ {s}, M)",
	}, func(
		a *Argument,
		J *Expr[Set[B]],
		L, M *Arrow2[B, Fun[Nat, Nat], Bool],
		s *Expr[B],
		x *Arrow2[B, Nat, Nat],
		sameAway, word Fact,
	) {
		a.Show(
			"away from s the labels of x are labels of M, and at s it takes the default",
			word.Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(word, sameAway))
	})
	withLabel = ctx.Lemma(Statement{
		Binders: "∀J:set(B). ∀L:(B → set(num → num)). ∀s:B. ∀u:(num → num). ∀x:(B → num → num).",
		Hypotheses: []string{
			"s ∈ J",
			"u ∈ L(s)",
			"x ∈ «words»(J, L)",
		},
		Conclusion: "«update»(x, s, u) ∈ «words»(J, L)",
	}, func(
		a *Argument,
		J *Expr[Set[B]],
		L *Arrow[B, Set[Fun[Nat, Nat]]],
		s *Expr[B],
		u *Arrow[Nat, Nat],
		x *Arrow2[B, Nat, Nat],
		active, label, word Fact,
	) {
		a.Show(
			"the new label at s is one of its labels, and x is unchanged elsewhere",
			word.Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(active, word, label))
	})
	return
}

// sliceSumReadings — a slice sum over one label is the coefficient at that label, and over two
// distinct labels the sum of the two coefficients.
func sliceSumReadings(ctx *Script) (oneLabel, twoLabels *GoalStackNode) {
	oneLabel = ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀u:(num → num). " +
			"∀x:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "«sliceSum»(R, T, s, {u}, x) = T.coeff(«update»(x, s, u))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u *Arrow[Nat, Nat],
		x *Arrow2[B, Nat, Nat],
		onT Fact,
	) {
		single := a.TermAs[Set[Fun[Nat, Nat]]]("{u}")
		additive := comm_ring.AddMonoidOn.Read(R)
		a.Show(
			"a sum over the one label u is its one term",
			By(
				onT,
				additive,
				site_tensor.OnCoeffIn.Read(R).AsFact().At(J, T, a.TermAs[Fun2[B, Nat, Nat]]("«update»(x, s, u)")),
				finite_sum.ModuleSumSingle.Read(additive).AsFact().At(
					single,
					u,
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λv:(num → num). T.coeff(«update»(x, s, v))")),
				set_order.SubsetRefl.At(single),
				set_basic.InSing.At(u, u)))
	})
	twoLabels = ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀u v:(num → num). " +
			"∀x:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "u ≠ v"},
		Conclusion: "«sliceSum»(R, T, s, {u, v}, x) = " +
			"T.coeff(«update»(x, s, u)) + T.coeff(«update»(x, s, v))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u, v *Arrow[Nat, Nat],
		x *Arrow2[B, Nat, Nat],
		onT, distinct Fact,
	) {
		coefficients := site_tensor.OnCoeffIn.Read(R).AsFact()
		a.Show(
			"a sum over two distinct labels is the sum of their terms",
			By(
				R,
				onT,
				distinct,
				coefficients.At(J, T, a.TermAs[Fun2[B, Nat, Nat]]("«update»(x, s, u)")),
				coefficients.At(J, T, a.TermAs[Fun2[B, Nat, Nat]]("«update»(x, s, v)")),
				comm_ring.PairSum.At(
					a.TermAs[RingOps[A]]("R"),
					a.TermAs[Fun[Fun[Nat, Nat], A]]("λw:(num → num). T.coeff(«update»(x, s, w))"),
					u,
					v)))
	})
	return
}

// sliceMinorReadings — the minor of a slice over one label u is the cut minor of the words given the
// label u at s; over two labels it is the minor of the summed coefficients; and where both words
// already carry the label u at s, the slice over u keeps their cut minor.
func sliceMinorReadings(
	ctx *Script,
	oneLabel, twoLabels *GoalStackNode,
) (oneLabelMinor, twoLabelMinor, sameLabelMinor *GoalStackNode) {
	oneLabelMinor = ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀u:(num → num). " +
			"∀x y:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)"},
		Conclusion: "«sliceMinor»(R, T, s, {u}, S, x, y) = " +
			"T.coeff(«update»(x, s, u)) * T.coeff(«update»(y, s, u)) - " +
			"T.coeff(«update»(«splice»(S, x, y), s, u)) * T.coeff(«update»(«splice»(S, y, x), s, u))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u *Arrow[Nat, Nat],
		x, y *Arrow2[B, Nat, Nat],
		onT Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		xy := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, y)")
		yx := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, x)")
		a.Show(
			"each of the four slice sums over {u} is its one term",
			By(
				R,
				onT,
				At(oneLabel, ring, J, T, s, u, x),
				At(oneLabel, ring, J, T, s, u, y),
				At(oneLabel, ring, J, T, s, u, xy),
				At(oneLabel, ring, J, T, s, u, yx)))
	})
	twoLabelMinor = ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀u v:(num → num). " +
			"∀x y:(B → num → num).",
		Hypotheses: []string{"site_tensor_on(R, J, T)", "u ≠ v"},
		Conclusion: "«sliceMinor»(R, T, s, {u, v}, S, x, y) = " +
			"(T.coeff(«update»(x, s, u)) + T.coeff(«update»(x, s, v))) * " +
			"(T.coeff(«update»(y, s, u)) + T.coeff(«update»(y, s, v))) - " +
			"(T.coeff(«update»(«splice»(S, x, y), s, u)) + T.coeff(«update»(«splice»(S, x, y), s, v))) * " +
			"(T.coeff(«update»(«splice»(S, y, x), s, u)) + T.coeff(«update»(«splice»(S, y, x), s, v)))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u, v *Arrow[Nat, Nat],
		x, y *Arrow2[B, Nat, Nat],
		onT, distinct Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		xy := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, y)")
		yx := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, x)")
		a.Show(
			"each of the four slice sums over {u, v} is the sum of its two terms",
			By(
				R,
				onT,
				distinct,
				At(twoLabels, ring, J, T, s, u, v, x),
				At(twoLabels, ring, J, T, s, u, v, y),
				At(twoLabels, ring, J, T, s, u, v, xy),
				At(twoLabels, ring, J, T, s, u, v, yx)))
	})
	sameLabelMinor = ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀u:(num → num). " +
			"∀x y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"x(s) = u",
			"y(s) = u",
		},
		Conclusion: "«sliceMinor»(R, T, s, {u}, S, x, y) = «cutMinor»(T, S, x, y)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		u *Arrow[Nat, Nat],
		x, y *Arrow2[B, Nat, Nat],
		onT, labelX, labelY Fact,
	) {
		restored := a.Have(
			"x and y already carry the label u at s, and so do their two splices",
			"«update»(x, s, u) = x ∧ "+
				"«update»(y, s, u) = y ∧ "+
				"«update»(«splice»(S, x, y), s, u) = «splice»(S, x, y) ∧ "+
				"«update»(«splice»(S, y, x), s, u) = «splice»(S, y, x)",
			SplitConjAll(
				Case(
					"x is unchanged",
					Funext(),
					BySets(labelX)),
				Case(
					"y is unchanged",
					Funext(),
					BySets(labelY)),
				Case(
					"the first splice is unchanged",
					Funext(),
					BySets(labelX, labelY)),
				Case(
					"the second splice is unchanged",
					Funext(),
					BySets(labelX, labelY))))
		a.Show(
			"the slice over u reads the four coefficients of the cut minor",
			By(R, onT, restored, At(oneLabelMinor, a.TermAs[RingOps[A]]("R"), J, S, T, s, u, x, y)))
	})
	return
}

// contractedCutMinor — contracting an active site s of a tensor against the indicator of a set K of
// its labels gives a restriction on the remaining sites whose cut minor across S ∖ {s}, at the words
// given the default label at s, is the minor of the slice sums.
func contractedCutMinor(ctx *Script, withoutSite *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀s:B. " +
			"∀K:set(num → num). " +
			"∀x y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"s ∈ J",
			"K ⊆ T.labels(s)",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
		},
		Conclusion: "∃U:site_tensor(A, B). " +
			"    site_tensor_on(R, J ∖ {s}, U) ∧ " +
			"    site_restriction(R, J, U, T) ∧ " +
			"    «update»(x, s, λk:num. 0) ∈ «words»(J ∖ {s}, U.labels) ∧ " +
			"    «update»(y, s, λk:num. 0) ∈ «words»(J ∖ {s}, U.labels) ∧ " +
			"    «cutMinor»(U, S ∖ {s}, «update»(x, s, λk:num. 0), «update»(y, s, λk:num. 0)) = " +
			"    «sliceMinor»(R, T, s, K, S, x, y)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		s *Expr[B],
		K *Expr[Set[Fun[Nat, Nat]]],
		x, y *Arrow2[B, Nat, Nat],
		onT, active, selected, wordX, wordY Fact,
	) {
		ring := a.TermAs[RingOps[A]]("R")
		labelsT := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
		U, slice := a.ObtainAs[SiteTensor[A, B]](
			"contract the site s against the indicator of K",
			"∃U:site_tensor(A, B). "+
				"    site_tensor_on(R, J ∖ {s}, U) ∧ "+
				"    site_restriction(R, J, U, T) ∧ "+
				"    (∀t:B. t ≠ s ⇒ U.labels(t) = T.labels(t)) ∧ "+
				"    (∀w:(B → num → num). w ∈ «words»(J ∖ {s}, U.labels) ⇒ U.coeff(w) = «sliceSum»(R, T, s, K, w))",
			By(R, onT, active, selected, site_tensor.SiteSliceRestriction.At(ring, J, T, s, K)))
		parts := a.Conjuncts(
			slice,
			"U is a tensor on J ∖ {s}",
			"U is a restriction of T",
			"U keeps the labels of T away from s",
			"U reads the slice sums")
		onU, restricts, sameAway, sums := parts[0], parts[1], parts[2], parts[3]
		sliced := a.Have(
			"a word of T given the default label at s is a word of U, where U reads its slice sum",
			Statement{
				Binders:    "∀w:(B → num → num).",
				Hypotheses: []string{"w ∈ «words»(J, T.labels)"},
				Conclusion: "«update»(w, s, λk:num. 0) ∈ «words»(J ∖ {s}, U.labels) ∧ " +
					"U.coeff(«update»(w, s, λk:num. 0)) = «sliceSum»(R, T, s, K, w)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun2[B, Nat, Nat]]("w")
				word := b.Assume()
				inU := b.Have(
					"w with the default label at s is a word of U",
					"«update»(w, s, λk:num. 0) ∈ «words»(J ∖ {s}, U.labels)",
					By(
						word,
						sameAway,
						At(withoutSite, J, labelsT, b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("U.labels"), s, w)))
				restored := b.Have(
					"a label set at s forgets the default label set there before",
					"∀u:(num → num). T.coeff(«update»(«update»(w, s, λk:num. 0), s, u)) = T.coeff(«update»(w, s, u))",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("u")
						same := c.Have(
							"the two words agree",
							"«update»(«update»(w, s, λk:num. 0), s, u) = «update»(w, s, u)",
							Funext(),
							BySets())
						c.Show(
							"so do their coefficients",
							By(same))
					}))
				b.Show(
					"U reads the slice sum at the word",
					By(
						inU,
						sums.At(b.TermAs[Fun2[B, Nat, Nat]]("«update»(w, s, λk:num. 0)")),
						restored,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							K,
							b.TermAs[Fun[Fun[Nat, Nat], A]](
								"λu:(num → num). T.coeff(«update»(«update»(w, s, λk:num. 0), s, u))"),
							b.TermAs[Fun[Fun[Nat, Nat], A]]("λu:(num → num). T.coeff(«update»(w, s, u))"))))
			}))
		xy := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, y)")
		yx := a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, x)")
		wordXY := a.Have(
			"the first splice is a word of T",
			"«splice»(S, x, y) ∈ «words»(J, T.labels)",
			By(wordX, wordY, indexed_functions.SplicedWord.At(J, S, labelsT, x, y)))
		wordYX := a.Have(
			"the second splice is a word of T",
			"«splice»(S, y, x) ∈ «words»(J, T.labels)",
			By(wordX, wordY, indexed_functions.SplicedWord.At(J, S, labelsT, y, x)))
		commute := a.Have(
			"giving s the default label commutes with splicing, along S ∖ {s}",
			"«update»(«splice»(S, x, y), s, λk:num. 0) = "+
				"«splice»(S ∖ {s}, «update»(x, s, λk:num. 0), «update»(y, s, λk:num. 0)) ∧ "+
				"«update»(«splice»(S, y, x), s, λk:num. 0) = "+
				"«splice»(S ∖ {s}, «update»(y, s, λk:num. 0), «update»(x, s, λk:num. 0))",
			SplitConjAll(
				Case(
					"for the first splice",
					Funext(),
					BySets()),
				Case(
					"for the second splice",
					Funext(),
					BySets())))
		a.Take(U)
		a.Show(
			"U and the two words given the default label at s carry the slice minor",
			By(
				onU,
				restricts,
				commute,
				wordX,
				wordY,
				wordXY,
				wordYX,
				sliced.At(x),
				sliced.At(y),
				sliced.At(xy),
				sliced.At(yx)))
	})
}

// contractOneSite — while the side S of a cut has two sites i ≠ j, some site of S can be contracted,
// S keeping a site, with a nonzero cut minor surviving on the remaining sites. Suppose every such
// contraction kills every slice minor. The slices at the labels x(i) and y(i) of the site i, and
// their sum, then have zero minor; with the nonzero minor at x and y, the four-vector law makes the
// minor at x and z nonzero, where z reads x on S ∖ {i}, y(i) at i and y off S. But x and z share
// their label at j, and the slice at that label keeps their minor, which vanishes.
func contractOneSite(
	ctx *Script,
	withLabel, oneLabelMinor, twoLabelMinor, sameLabelMinor, sliceCutMinor *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀i j:B. ∀x y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"i ∈ S",
			"j ∈ S",
			"i ≠ j",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
			"«cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
		},
		Conclusion: "∃k:B. ∃U:site_tensor(A, B). ∃v w:(B → num → num). " +
			"    k ∈ S ∧ " +
			"    S ∖ {k} ≠ ∅ ∧ " +
			"    site_tensor_on(field_ring(F), J ∖ {k}, U) ∧ " +
			"    site_restriction(field_ring(F), J, U, T) ∧ " +
			"    v ∈ «words»(J ∖ {k}, U.labels) ∧ " +
			"    w ∈ «words»(J ∖ {k}, U.labels) ∧ " +
			"    «cutMinor»(U, S ∖ {k}, v, w) ≠ field_ring(F).zero",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		i, j *Expr[B],
		x, y *Arrow2[B, Nat, Nat],
		onT, part, iInS, jInS, distinct, wordX, wordY, minor Fact,
	) {
		ring := field.RingOn.Read(F)
		R := a.TermAs[RingOps[A]]("field_ring(F)")
		pad := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		labelsT := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
		coefficients := site_tensor.OnCoeffIn.Read(ring).AsFact()
		k, K, v, w, nonzeroSlice := a.Obtain4As[B, Set[Fun[Nat, Nat]], Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]](
			"some site k of S, leaving S nonempty, has a slice with a nonzero minor",
			"∃k:B. ∃K:set(num → num). ∃v w:(B → num → num). "+
				"    k ∈ S ∧ "+
				"    S ∖ {k} ≠ ∅ ∧ "+
				"    K ⊆ T.labels(k) ∧ "+
				"    v ∈ «words»(J, T.labels) ∧ "+
				"    w ∈ «words»(J, T.labels) ∧ "+
				"    «sliceMinor»(field_ring(F), T, k, K, S, v, w) ≠ field_ring(F).zero",
			Derive(func(b *Argument) {
				noSlice := b.SupposeNot()
				vanish := b.Have(
					"then every slice minor at a site of S that leaves S nonempty vanishes",
					Statement{
						Binders: "∀k:B. ∀K:set(num → num). ∀v w:(B → num → num).",
						Hypotheses: []string{
							"k ∈ S",
							"S ∖ {k} ≠ ∅",
							"K ⊆ T.labels(k)",
							"v ∈ «words»(J, T.labels)",
							"w ∈ «words»(J, T.labels)",
						},
						Conclusion: "«sliceMinor»(field_ring(F), T, k, K, S, v, w) = field_ring(F).zero",
					},
					By(noSlice))
				sites := b.Have(
					"removing i or j leaves S nonempty, and both are sites of T",
					"S ∖ {i} ≠ ∅ ∧ S ∖ {j} ≠ ∅ ∧ i ∈ J ∧ j ∈ J",
					BySets(part, iInS, jInS, distinct))
				labels := b.Have(
					"x(i), y(i) and x(j) are labels of T",
					"x(i) ∈ T.labels(i) ∧ y(i) ∈ T.labels(i) ∧ x(j) ∈ T.labels(j)",
					By(
						wordX,
						wordY,
						sites,
						indexed_functions.IndexedFunctionsCoordinate.At(J, pad, labelsT, i, x),
						indexed_functions.IndexedFunctionsCoordinate.At(J, pad, labelsT, i, y),
						indexed_functions.IndexedFunctionsCoordinate.At(J, pad, labelsT, j, x)))
				labelsAtI := b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(i)")
				selections := b.Have(
					"so the labels x(i), y(i), both, and x(j) can be selected",
					"{x(i)} ⊆ T.labels(i) ∧ {y(i)} ⊆ T.labels(i) ∧ {x(i), y(i)} ⊆ T.labels(i) ∧ {x(j)} ⊆ T.labels(j)",
					By(
						labels,
						set_order.SingSubset.At(labelsAtI, b.TermAs[Fun[Nat, Nat]]("x(i)")),
						set_order.SingSubset.At(labelsAtI, b.TermAs[Fun[Nat, Nat]]("y(i)")),
						set_order.SingSubset.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("T.labels(j)"), b.TermAs[Fun[Nat, Nat]]("x(j)")),
						set_order.InsertSubset.At(
							b.TermAs[Set[Fun[Nat, Nat]]]("{y(i)}"), labelsAtI, b.TermAs[Fun[Nat, Nat]]("x(i)"))))
				unchanged := b.Have(
					"each word keeps its own label at i, and so does a splice along S, which contains i",
					"«update»(x, i, x(i)) = x ∧ "+
						"«update»(y, i, y(i)) = y ∧ "+
						"«update»(«splice»(S, x, y), i, x(i)) = «splice»(S, x, y) ∧ "+
						"«update»(«splice»(S, y, x), i, y(i)) = «splice»(S, y, x)",
					SplitConjAll(
						Case(
							"x is unchanged",
							Funext(),
							BySets()),
						Case(
							"y is unchanged",
							Funext(),
							BySets()),
						Case(
							"the first splice is unchanged",
							Funext(),
							BySets(iInS)),
						Case(
							"the second splice is unchanged",
							Funext(),
							BySets(iInS))))
				xi := b.TermAs[Fun[Nat, Nat]]("x(i)")
				yi := b.TermAs[Fun[Nat, Nat]]("y(i)")
				firstSlice := b.Have(
					"the slice at the label x(i) has zero minor",
					"T.coeff(x) * T.coeff(«update»(y, i, x(i))) - "+
						"T.coeff(«splice»(S, x, y)) * T.coeff(«update»(«splice»(S, y, x), i, x(i))) = "+
						"field_ring(F).zero",
					By(
						F,
						ring,
						onT,
						iInS,
						sites,
						selections,
						wordX,
						wordY,
						unchanged,
						vanish.At(i, b.TermAs[Set[Fun[Nat, Nat]]]("{x(i)}"), x, y),
						At(oneLabelMinor, R, J, S, T, i, xi, x, y)))
				secondSlice := b.Have(
					"the slice at the label y(i) has zero minor",
					"T.coeff(«update»(x, i, y(i))) * T.coeff(y) - "+
						"T.coeff(«update»(«splice»(S, x, y), i, y(i))) * T.coeff(«splice»(S, y, x)) = "+
						"field_ring(F).zero",
					By(
						F,
						ring,
						onT,
						iInS,
						sites,
						selections,
						wordX,
						wordY,
						unchanged,
						vanish.At(i, b.TermAs[Set[Fun[Nat, Nat]]]("{y(i)}"), x, y),
						At(oneLabelMinor, R, J, S, T, i, yi, x, y)))
				twoLabels := b.Have(
					"the labels x(i) and y(i) differ, or the first slice would be the nonzero minor at x and y",
					"x(i) ≠ y(i)",
					Derive(func(c *Argument) {
						same := c.SupposeNot()
						restored := c.Have(
							"were they equal, y and the second splice would already carry the label x(i) at i",
							"«update»(y, i, x(i)) = y ∧ «update»(«splice»(S, y, x), i, x(i)) = «splice»(S, y, x)",
							SplitConjAll(
								Case(
									"y is unchanged",
									Funext(),
									BySets(same)),
								Case(
									"the second splice is unchanged",
									Funext(),
									BySets(same, iInS))))
						c.Show(
							"and the first slice would have the nonzero minor at x and y",
							By(minor, firstSlice, restored))
					}))
				sumSlice := b.Have(
					"the slice at both labels has zero minor",
					"(T.coeff(x) + T.coeff(«update»(x, i, y(i)))) * (T.coeff(«update»(y, i, x(i))) + T.coeff(y)) - "+
						"(T.coeff(«splice»(S, x, y)) + T.coeff(«update»(«splice»(S, x, y), i, y(i)))) * "+
						"(T.coeff(«update»(«splice»(S, y, x), i, x(i))) + T.coeff(«splice»(S, y, x))) = "+
						"field_ring(F).zero",
					By(
						F,
						ring,
						onT,
						iInS,
						sites,
						selections,
						wordX,
						wordY,
						unchanged,
						twoLabels,
						vanish.At(i, b.TermAs[Set[Fun[Nat, Nat]]]("{x(i), y(i)}"), x, y),
						At(twoLabelMinor, R, J, S, T, i, xi, yi, x, y)))
				xy := b.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, y)")
				yx := b.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, x)")
				xAtY := b.TermAs[Fun2[B, Nat, Nat]]("«update»(x, i, y(i))")
				yAtX := b.TermAs[Fun2[B, Nat, Nat]]("«update»(y, i, x(i))")
				xyAtY := b.TermAs[Fun2[B, Nat, Nat]]("«update»(«splice»(S, x, y), i, y(i))")
				yxAtX := b.TermAs[Fun2[B, Nat, Nat]]("«update»(«splice»(S, y, x), i, x(i))")
				entries := b.Have(
					"the eight coefficients lie in F",
					"T.coeff(x) ∈ F.carrier ∧ "+
						"T.coeff(«splice»(S, x, y)) ∈ F.carrier ∧ "+
						"T.coeff(«update»(«splice»(S, y, x), i, x(i))) ∈ F.carrier ∧ "+
						"T.coeff(«update»(y, i, x(i))) ∈ F.carrier ∧ "+
						"T.coeff(«update»(x, i, y(i))) ∈ F.carrier ∧ "+
						"T.coeff(«update»(«splice»(S, x, y), i, y(i))) ∈ F.carrier ∧ "+
						"T.coeff(«splice»(S, y, x)) ∈ F.carrier ∧ "+
						"T.coeff(y) ∈ F.carrier",
					By(
						onT,
						coefficients.At(J, T, x),
						coefficients.At(J, T, xy),
						coefficients.At(J, T, yxAtX),
						coefficients.At(J, T, yAtX),
						coefficients.At(J, T, xAtY),
						coefficients.At(J, T, xyAtY),
						coefficients.At(J, T, yx),
						coefficients.At(J, T, y)))
				newRows := b.Have(
					"by the four-vector law x has a nonzero minor against "+
						"z, which reads x on S ∖ {i}, y(i) at i and y off S",
					"T.coeff(x) * T.coeff(«update»(«splice»(S, x, y), i, y(i))) - "+
						"T.coeff(«splice»(S, x, y)) * T.coeff(«update»(x, i, y(i))) ≠ "+
						"field_ring(F).zero",
					By(
						F,
						entries,
						firstSlice,
						secondSlice,
						sumSlice,
						minor,
						field.SingularSumRowMinor.At(
							b.TermAs[FieldOps[A]]("F"),
							b.TermAs[A]("T.coeff(x)"),
							b.TermAs[A]("T.coeff(«splice»(S, x, y))"),
							b.TermAs[A]("T.coeff(«update»(«splice»(S, y, x), i, x(i)))"),
							b.TermAs[A]("T.coeff(«update»(y, i, x(i)))"),
							b.TermAs[A]("T.coeff(«update»(x, i, y(i)))"),
							b.TermAs[A]("T.coeff(«update»(«splice»(S, x, y), i, y(i)))"),
							b.TermAs[A]("T.coeff(«splice»(S, y, x))"),
							b.TermAs[A]("T.coeff(y)"))))
				wordZ := b.Have(
					"z is a word of T",
					"«update»(«splice»(S, x, y), i, y(i)) ∈ «words»(J, T.labels)",
					By(
						sites,
						labels,
						wordX,
						wordY,
						indexed_functions.SplicedWord.At(J, S, labelsT, x, y),
						At(withLabel, J, labelsT, i, yi, xy)))
				xOnS := b.Have(
					"x on S and z off S is x on S and y off S",
					"«splice»(S, x, «update»(«splice»(S, x, y), i, y(i))) = «splice»(S, x, y)",
					Funext(),
					BySets(iInS))
				zOnS := b.Have(
					"z on S and x off S is x with the label y(i) at i",
					"«splice»(S, «update»(«splice»(S, x, y), i, y(i)), x) = «update»(x, i, y(i))",
					Funext(),
					BySets(iInS))
				sameAtJ := b.Have(
					"x and z share their label at j",
					"«update»(«splice»(S, x, y), i, y(i))(j) = x(j)",
					BySets(jInS, distinct))
				zMinor := b.Have(
					"the slice at their shared label x(j) keeps the cut minor of x and z, which therefore vanishes",
					"«cutMinor»(T, S, x, «update»(«splice»(S, x, y), i, y(i))) = field_ring(F).zero",
					By(
						F,
						ring,
						onT,
						jInS,
						sites,
						selections,
						wordX,
						wordZ,
						sameAtJ,
						vanish.At(j, b.TermAs[Set[Fun[Nat, Nat]]]("{x(j)}"), x, xyAtY),
						At(sameLabelMinor, R, J, S, T, j, b.TermAs[Fun[Nat, Nat]]("x(j)"), x, xyAtY)))
				b.Show(
					"that minor is the nonzero minor of the first rows",
					By(newRows, b.Simplified(zMinor, Fwd(xOnS), Fwd(zOnS))))
			}))
		parts := a.Conjuncts(
			nonzeroSlice,
			"k lies in S",
			"S keeps a site without k",
			"K is a set of labels at k",
			"v is a word of T",
			"w is a word of T",
			"the slice minor at v and w is not zero")
		activeK := a.Have(
			"k is a site of T",
			"k ∈ J",
			BySets(part, parts[0]))
		U, contracted := a.ObtainAs[SiteTensor[A, B]](
			"contract the site k against the indicator of K",
			"∃U:site_tensor(A, B). "+
				"    site_tensor_on(field_ring(F), J ∖ {k}, U) ∧ "+
				"    site_restriction(field_ring(F), J, U, T) ∧ "+
				"    «update»(v, k, λn:num. 0) ∈ «words»(J ∖ {k}, U.labels) ∧ "+
				"    «update»(w, k, λn:num. 0) ∈ «words»(J ∖ {k}, U.labels) ∧ "+
				"    «cutMinor»(U, S ∖ {k}, «update»(v, k, λn:num. 0), «update»(w, k, λn:num. 0)) = "+
				"    «sliceMinor»(field_ring(F), T, k, K, S, v, w)",
			By(ring, onT, activeK, parts[2], parts[3], parts[4], At(sliceCutMinor, R, J, S, T, k, K, v, w)))
		a.Take(k)
		a.Take(U)
		a.Take(a.TermAs[Fun2[B, Nat, Nat]]("«update»(v, k, λn:num. 0)"))
		a.Take(a.TermAs[Fun2[B, Nat, Nat]]("«update»(w, k, λn:num. 0)"))
		a.Show(
			"U and v, w with the default label at k carry the nonzero slice minor",
			By(parts[0], parts[1], parts[5], contracted))
	})
}

// cutSymmetry — exchanging the two sides of a cut: for words, splicing along J ∖ S is splicing the
// other way along S, so the cut minor across J ∖ S is the cut minor across S with its products
// exchanged; and a binary diagonal joining the two sides joins them either way round.
func cutSymmetry(ctx *Script) (swapMinor, swapDiagonal *GoalStackNode) {
	complementSplice := ctx.Lemma(Statement{
		Binders: "∀J S:set(B). ∀L:(B → set(num → num)). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"x ∈ «words»(J, L)",
			"y ∈ «words»(J, L)",
		},
		Conclusion: "«splice»(J ∖ S, x, y) = «splice»(S, y, x)",
	}, func(
		a *Argument,
		J, S *Expr[Set[B]],
		L *Arrow2[B, Fun[Nat, Nat], Bool],
		x, y *Arrow2[B, Nat, Nat],
		part, wordX, wordY Fact,
	) {
		pad := a.TermAs[Fun2[B, Nat, Nat]]("λt:B. λk:num. 0")
		a.Show(
			"on J the two splices read the same word, and off J both words take the default label",
			Funext(),
			Derive(func(b *Argument) {
				t := b.FixAs[B]("t")
				b.Show(
					"at the site t",
					BySets(
						part,
						wordX,
						wordY,
						indexed_functions.IndexedFunctionsInactive.At(J, pad, L, t, x),
						indexed_functions.IndexedFunctionsInactive.At(J, pad, L, t, y)))
			}))
	})
	swapMinor = ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
			"«cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
		},
		Conclusion: "«cutMinor»(T, J ∖ S, x, y) ≠ field_ring(F).zero",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		x, y *Arrow2[B, Nat, Nat],
		onT, part, wordX, wordY, minor Fact,
	) {
		labelsT := a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("T.labels")
		coefficients := site_tensor.OnCoeffIn.Read(field.RingOn.Read(F)).AsFact()
		swapXY := a.Have(
			"splicing x and y along J ∖ S is splicing y and x along S",
			"«splice»(J ∖ S, x, y) = «splice»(S, y, x)",
			By(part, wordX, wordY, At(complementSplice, J, S, labelsT, x, y)))
		swapYX := a.Have(
			"and splicing y and x along J ∖ S is splicing x and y along S",
			"«splice»(J ∖ S, y, x) = «splice»(S, x, y)",
			By(part, wordX, wordY, At(complementSplice, J, S, labelsT, y, x)))
		entries := a.Have(
			"the four coefficients lie in F",
			"T.coeff(x) ∈ F.carrier ∧ "+
				"T.coeff(«splice»(S, x, y)) ∈ F.carrier ∧ "+
				"T.coeff(«splice»(S, y, x)) ∈ F.carrier ∧ "+
				"T.coeff(y) ∈ F.carrier",
			By(
				onT,
				coefficients.At(J, T, x),
				coefficients.At(J, T, a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, x, y)")),
				coefficients.At(J, T, a.TermAs[Fun2[B, Nat, Nat]]("«splice»(S, y, x)")),
				coefficients.At(J, T, y)))
		a.Show(
			"so the exchanged minor is the same minor, its two products exchanged",
			Simp(Fwd(swapXY), Fwd(swapYX)),
			ByArith(F, entries, minor))
	})
	swapDiagonal = ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀J S:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"∃s t:B. " +
				"    s ∈ J ∖ S ∧ " +
				"    t ∈ J ∖ (J ∖ S) ∧ " +
				"    site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), T)",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ t ∈ J ∖ S ∧ site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		exchanged Fact,
	) {
		s, t, diagonal := a.Unpack2As[B, B](exchanged, "s", "t")
		a.Take(t)
		a.Take(s)
		pair := a.Have(
			"the pair {s, t} is the pair {t, s}",
			"{s, t} = {t, s}",
			BySets())
		a.Show(
			"t lies in S, s off it, and the diagonal on {t, s} is the one on {s, t}",
			SplitConjAll(
				Case(
					"t lies in S",
					BySets(diagonal)),
				Case(
					"s lies off S",
					BySets(diagonal)),
				Case(
					"the diagonal restricts to T",
					By(Normalized, pair, diagonal))))
	})
	return
}

// liftDiagonal — a binary diagonal joining the two sides of a cut of K that restricts to U, where U
// restricts to T on the larger set of sites J, joins the two sides of the cut of J it lies in and
// restricts to T.
func liftDiagonal(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀J K S P:set(B). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"finite(J)",
			"K ⊆ J",
			"P ⊆ S",
			"K ∖ P ⊆ J ∖ S",
			"site_restriction(R, J, U, T)",
			"∃s t:B. s ∈ P ∧ t ∈ K ∖ P ∧ site_restriction(R, K, site_diagonal(R, {s, t}, number_labels(2)), U)",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ t ∈ J ∖ S ∧ site_restriction(R, J, site_diagonal(R, {s, t}, number_labels(2)), T)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, K, S, P *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		finiteJ, inside, partP, offP, restricts, pairExists Fact,
	) {
		s, t, pair := a.Unpack2As[B, B](pairExists, "s", "t")
		diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, {s, t}, number_labels(2))")
		a.Take(s)
		a.Take(t)
		a.Show(
			"s lies in S, t off it, and the diagonal restricts to U on J, hence to T",
			SplitConjAll(
				Case(
					"s lies in S",
					BySets(partP, pair)),
				Case(
					"t lies off S",
					BySets(offP, pair)),
				Case(
					"the diagonal restricts to T",
					By(
						finiteJ,
						inside,
						pair,
						restricts,
						site_tensor.RestrictionMono.At(R, K, J, diagonal, U),
						site_tensor.RestrictionTrans.At(R, J, diagonal, U, T)))))
	})
}

// contractionStep — the inductive step: where S has two sites, contracting one of them keeps a
// nonzero cut minor on fewer sites, whose binary diagonal by induction lifts back through the
// restriction.
func contractionStep(ctx *Script, contract, lift *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B). ∀x y:(B → num → num). ∀i j:B.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"J ∖ S ≠ ∅",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
			"«cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
			"i ∈ S",
			"j ∈ S",
			"i ≠ j",
			"∀K P:set(B). ∀U:site_tensor(A, B). ∀v w:(B → num → num). " +
				"    card(K) < card(J) ∧ " +
				"    site_tensor_on(field_ring(F), K, U) ∧ " +
				"    P ⊆ K ∧ " +
				"    P ≠ ∅ ∧ " +
				"    K ∖ P ≠ ∅ ∧ " +
				"    v ∈ «words»(K, U.labels) ∧ " +
				"    w ∈ «words»(K, U.labels) ∧ " +
				"    «cutMinor»(U, P, v, w) ≠ field_ring(F).zero ⇒ " +
				"    ∃s t:B. " +
				"        s ∈ P ∧ " +
				"        t ∈ K ∖ P ∧ " +
				"        site_restriction(field_ring(F), " +
				"            K, " +
				"            site_diagonal(field_ring(F), {s, t}, number_labels(2)), " +
				"            U)",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ " +
			"    t ∈ J ∖ S ∧ " +
			"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), T)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		x, y *Arrow2[B, Nat, Nat],
		i, j *Expr[B],
		onT, part, complement, wordX, wordY, minor, iInS, jInS, distinct, fewerSites Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(F)")
		_, U, v, w, contracted := a.Obtain4As[B, SiteTensor[A, B], Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]](
			"contract a site k of S, keeping a nonzero cut minor on the remaining sites",
			"∃k:B. ∃U:site_tensor(A, B). ∃v w:(B → num → num). "+
				"    k ∈ S ∧ "+
				"    S ∖ {k} ≠ ∅ ∧ "+
				"    site_tensor_on(field_ring(F), J ∖ {k}, U) ∧ "+
				"    site_restriction(field_ring(F), J, U, T) ∧ "+
				"    v ∈ «words»(J ∖ {k}, U.labels) ∧ "+
				"    w ∈ «words»(J ∖ {k}, U.labels) ∧ "+
				"    «cutMinor»(U, S ∖ {k}, v, w) ≠ field_ring(F).zero",
			By(
				F,
				onT,
				part,
				iInS,
				jInS,
				distinct,
				wordX,
				wordY,
				minor,
				At(contract, a.TermAs[FieldOps[A]]("F"), J, S, T, i, j, x, y)))
		remaining := a.TermAs[Set[B]]("J ∖ {k}")
		finiteJ := a.Have(
			"T lives on finitely many sites",
			"finite(J)",
			By(onT, site_tensor.OnFinite.At(R, J, T)))
		proper := a.Have(
			"k is one of the sites",
			"J ∖ {k} ⊊ J",
			BySets(part, contracted))
		fewer := a.Have(
			"so J ∖ {k} has fewer sites than J",
			"card(J ∖ {k}) < card(J)",
			By(finiteJ, proper, cardinality.CardPsubset.At(remaining, J)))
		smallerCut := a.Have(
			"removing k from both sides leaves the side off S as it was",
			"J ∖ {k} ⊆ J ∧ "+
				"S ∖ {k} ⊆ S ∧ "+
				"S ∖ {k} ⊆ J ∖ {k} ∧ "+
				"J ∖ {k} ∖ (S ∖ {k}) ⊆ J ∖ S ∧ "+
				"J ∖ {k} ∖ (S ∖ {k}) = J ∖ S",
			BySets(part, contracted))
		smallerDiagonal := a.Have(
			"by induction the cut S ∖ {k} of J ∖ {k} restricts U to a binary diagonal across it",
			"∃s t:B. "+
				"    s ∈ S ∖ {k} ∧ "+
				"    t ∈ J ∖ {k} ∖ (S ∖ {k}) ∧ "+
				"    site_restriction(field_ring(F), "+
				"        J ∖ {k}, "+
				"        site_diagonal(field_ring(F), {s, t}, number_labels(2)), "+
				"        U)",
			By(
				complement,
				fewer,
				smallerCut,
				contracted,
				fewerSites.At(remaining, a.TermAs[Set[B]]("S ∖ {k}"), U, v, w)))
		a.Show(
			"and the diagonal lifts through the restriction of T to U",
			By(
				contracted,
				finiteJ,
				smallerCut,
				smallerDiagonal,
				At(lift, R, J, remaining, S, a.TermAs[Set[B]]("S ∖ {k}"), T, U)))
	})
}

// cutMinorInduction — the theorem on n sites, by strong induction on n: where S has two sites the
// contraction step applies; where only J ∖ S has, the step applies to the exchanged cut; and where
// both sides are single sites the minor is the nonsingular two-site minor.
func cutMinorInduction(ctx *Script, step, swapMinor, swapDiagonal *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). ∀n:num. ∀J S:set(B). ∀T:site_tensor(A, B). ∀x y:(B → num → num).",
		Hypotheses: []string{
			"card(J) = n",
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"S ≠ ∅",
			"J ∖ S ≠ ∅",
			"x ∈ «words»(J, T.labels)",
			"y ∈ «words»(J, T.labels)",
			"«cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ " +
			"    t ∈ J ∖ S ∧ " +
			"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), T)",
	}, func(a *Argument, F field.FieldFact[on.F]) {
		fieldOps := a.TermAs[FieldOps[A]]("F")
		a.Show(
			"by strong induction on the number n of sites",
			ByInduction(
				nat_order.StrongInduction,
				Case(
					"the theorem on every cut of fewer sites gives it on n sites",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("n")
						fewer := b.Assume()
						J := b.FixAs[Set[B]]("J")
						S := b.FixAs[Set[B]]("S")
						T := b.FixAs[SiteTensor[A, B]]("T")
						x := b.FixAs[Fun2[B, Nat, Nat]]("x")
						y := b.FixAs[Fun2[B, Nat, Nat]]("y")
						given := b.Assume()
						parts := b.Conjuncts(
							given,
							"J has n sites",
							"T is a tensor on J",
							"S is a part of J",
							"S has a site",
							"J ∖ S has a site",
							"x is a word of T",
							"y is a word of T",
							"the cut minor at x and y is not zero")
						count, onT, part, nonempty, complement, wordX, wordY, minor :=
							parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6], parts[7]
						fewerSites := b.Have(
							"by induction the theorem holds on every cut of fewer sites than J",
							Statement{
								Binders: "∀K P:set(B). ∀U:site_tensor(A, B). ∀v w:(B → num → num).",
								Hypotheses: []string{
									"card(K) < card(J)",
									"site_tensor_on(field_ring(F), K, U)",
									"P ⊆ K",
									"P ≠ ∅",
									"K ∖ P ≠ ∅",
									"v ∈ «words»(K, U.labels)",
									"w ∈ «words»(K, U.labels)",
									"«cutMinor»(U, P, v, w) ≠ field_ring(F).zero",
								},
								Conclusion: "∃s t:B. " +
									"    s ∈ P ∧ " +
									"    t ∈ K ∖ P ∧ " +
									"    site_restriction(field_ring(F), K, site_diagonal(field_ring(F), {s, t}, number_labels(2)), U)",
							},
							Derive(func(c *Argument) {
								K := c.FixAs[Set[B]]("K")
								P := c.FixAs[Set[B]]("P")
								U := c.FixAs[SiteTensor[A, B]]("U")
								v := c.FixAs[Fun2[B, Nat, Nat]]("v")
								w := c.FixAs[Fun2[B, Nat, Nat]]("w")
								smaller := c.Assume()
								below := c.Have(
									"K has fewer than n sites",
									"card(K) < n",
									ByArith(smaller, count))
								c.Show(
									"so the induction hypothesis applies at card(K)",
									By(smaller, below, fewer.At(c.TermAs[Nat]("card(K)"), K, P, U, v, w)))
							}))
						b.Cases(b.TermAs[Bool]("∃i j:B. i ∈ S ∧ j ∈ S ∧ i ≠ j"))
						b.When(
							"S has two sites: contract one of them",
							func(c *Argument, twoInS Fact) {
								i, j, sites := c.Unpack2As[B, B](twoInS, "i", "j")
								c.Show(
									"by the contraction step",
									By(
										F,
										onT,
										part,
										complement,
										wordX,
										wordY,
										minor,
										sites,
										fewerSites,
										At(step, fieldOps, J, S, T, x, y, i, j)))
							})
						b.Otherwise(
							"S is a single site",
							func(c *Argument, oneInS Fact) {
								c.Cases(c.TermAs[Bool]("∃i j:B. i ∈ J ∖ S ∧ j ∈ J ∖ S ∧ i ≠ j"))
								c.When(
									"J ∖ S has two sites: exchange the sides of the cut",
									func(d *Argument, twoOffS Fact) {
										i, j, sites := d.Unpack2As[B, B](twoOffS, "i", "j")
										exchangedCut := d.Have(
											"J ∖ S is a cut of J with both sides nonempty",
											"J ∖ S ⊆ J ∧ J ∖ S ≠ ∅ ∧ J ∖ (J ∖ S) ≠ ∅",
											BySets(part, nonempty, complement))
										exchangedMinor := d.Have(
											"the cut minor is not zero across the exchanged cut either",
											"«cutMinor»(T, J ∖ S, x, y) ≠ field_ring(F).zero",
											By(F, onT, part, wordX, wordY, minor, At(swapMinor, fieldOps, J, S, T, x, y)))
										exchangedDiagonal := d.Have(
											"so the contraction step applies to the exchanged cut",
											"∃s t:B. "+
												"    s ∈ J ∖ S ∧ "+
												"    t ∈ J ∖ (J ∖ S) ∧ "+
												"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), T)",
											By(
												F,
												onT,
												exchangedCut,
												wordX,
												wordY,
												exchangedMinor,
												sites,
												fewerSites,
												At(step, fieldOps, J, d.TermAs[Set[B]]("J ∖ S"), T, x, y, i, j)))
										d.Show(
											"and its diagonal joins the two sides either way round",
											By(exchangedDiagonal, At(swapDiagonal, d.TermAs[RingOps[A]]("field_ring(F)"), J, S, T)))
									})
								c.Otherwise(
									"both sides are single sites: the nonsingular two-site minor",
									func(d *Argument, oneOffS Fact) {
										s, t, chosen := d.Obtain2As[B, B](
											"choose the site of S and the site off S",
											"∃s t:B. s ∈ S ∧ t ∈ J ∖ S",
											By(
												nonempty,
												complement,
												set_basic.MemberNotEmpty.At(S),
												set_basic.MemberNotEmpty.At(d.TermAs[Set[B]]("J ∖ S"))))
										pair := d.Have(
											"S = {s} and J ∖ S = {t}, so J = {s, t}",
											"s ≠ t ∧ S = {s} ∧ J = {s, t}",
											BySets(chosen, oneInS, oneOffS, part))
										d.Take(s)
										d.Take(t)
										d.Show(
											"on the two sites the nonzero minor gives the binary diagonal",
											By(
												F,
												chosen,
												pair,
												onT,
												wordX,
												wordY,
												minor,
												PairMinorRestrictsDiagonal.At(fieldOps, s, t, T, x, y)))
									})
							})
					}))))
	})
}

func proveCutMinorRestrictsDiagonal(ctx *Script, headline string) *GoalStackNode {
	withoutSite, withLabel := cutWordMoves(ctx)
	oneLabel, twoLabels := sliceSumReadings(ctx)
	oneLabelMinor, twoLabelMinor, sameLabelMinor := sliceMinorReadings(ctx, oneLabel, twoLabels)
	sliceCutMinor := contractedCutMinor(ctx, withoutSite)
	contract := contractOneSite(
		ctx, withLabel, oneLabelMinor, twoLabelMinor, sameLabelMinor, sliceCutMinor)
	swapMinor, swapDiagonal := cutSymmetry(ctx)
	step := contractionStep(ctx, contract, liftDiagonal(ctx))
	induction := cutMinorInduction(ctx, step, swapMinor, swapDiagonal)

	return ctx.Theorem(headline, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		x, y *Arrow2[B, Nat, Nat],
		onT, part, nonempty, complement, wordX, wordY, minor Fact,
	) {
		a.Show(
			"by induction on the number of sites",
			By(
				F,
				onT,
				part,
				nonempty,
				complement,
				wordX,
				wordY,
				minor,
				At(induction, a.TermAs[FieldOps[A]]("F"), a.TermAs[Nat]("card(J)"), J, S, T, x, y)))
	})
}

// RankTwoAcrossCut — a tensor over a field that does not factor through a single index across a cut
// S of its sites, with both sides nonempty, restricts to the binary diagonal on a site of S and a
// site off S: some two-by-two minor across the cut is nonzero, or the tensor would factor through
// one index, and a nonzero cut minor restricts to that diagonal.
var RankTwoAcrossCut = rankTwoAcrossCutThm{family.Add(registry.ProofEntry{
	Name: "RankTwoAcrossCut",
	Key:  "prop_45f5503373dc652e",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀J S:set(B). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(F), J, T)",
			"S ⊆ J",
			"S ≠ ∅",
			"J ∖ S ≠ ∅",
			"¬site_cut_factorization(field_ring(F), J, S, {0}, T)",
		},
		Conclusion: "∃s t:B. " +
			"    s ∈ S ∧ " +
			"    t ∈ J ∖ S ∧ " +
			"    site_restriction(field_ring(F), J, site_diagonal(field_ring(F), {s, t}, number_labels(2)), T)",
		Abbrev: Abbrev{
			{Name: "words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
				"    indexed_functions(J, λt:B. λk:num. 0, L)"},
			{Name: "splice", Text: "λS:set(B). λx y:(B → num → num). λt:B. COND(t ∈ S, x(t), y(t))"},
			{Name: "cutMinor", Text: "λT:site_tensor(A, B). λS:set(B). λx y:(B → num → num). " +
				"    T.coeff(x) * T.coeff(y) - T.coeff(«splice»(S, x, y)) * T.coeff(«splice»(S, y, x))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		onT, part, nonempty, complement, noFactorization Fact,
	) {
		x, y, minor := a.Obtain2As[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]](
			"some cut minor of T is nonzero, or T would factor across the cut",
			"∃x y:(B → num → num). "+
				"    x ∈ «words»(J, T.labels) ∧ "+
				"    y ∈ «words»(J, T.labels) ∧ "+
				"    «cutMinor»(T, S, x, y) ≠ field_ring(F).zero",
			Derive(func(b *Argument) {
				noMinor := b.SupposeNot()
				minorsVanish := b.Have(
					"then every cut minor vanishes",
					Statement{
						Binders:    "∀x y:(B → num → num).",
						Hypotheses: []string{"x ∈ «words»(J, T.labels)", "y ∈ «words»(J, T.labels)"},
						Conclusion: "«cutMinor»(T, S, x, y) = field_ring(F).zero",
					},
					By(noMinor))
				b.Show(
					"and T factors across the cut",
					By(
						F,
						noFactorization,
						onT,
						minorsVanish,
						VanishingCutMinorsFactor.At(b.TermAs[FieldOps[A]]("F"), J, S, T)))
			}))
		a.Show(
			"a nonzero cut minor restricts to a binary diagonal across the cut",
			By(
				F,
				onT,
				part,
				nonempty,
				complement,
				minor,
				CutMinorRestrictsDiagonal.At(a.TermAs[FieldOps[A]]("F"), J, S, T, x, y)))
	}),
})}
