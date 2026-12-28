package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_penalty"
	"github.com/euc-ai/xugo/library/registry"
)

// BackedRestriction sums a simultaneous restriction after pairing
// each term with its rear word. The even coordinates recover the front labels,
// so the scale factor is common to every summand at a given coefficient.
// The resulting diagonal action preserves a nonzero coefficient of the block.
var BackedRestriction = backedRestrictionThm{family.Add(registry.ProofEntry{
	Name: "BackedRestriction",
	Key:  "prop_8c10ef131406d49c",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S J:set(B). " +
			"∀E:set(D). " +
			"∀X Y W:(D → site_tensor(A, B)). " +
			"∀Q:(B → set(num → num)). " +
			"∀c:(B → (num → num) → A).",
		Hypotheses: []string{
			"field_on(K)",
			"finite(S)",
			"J ⊆ S",
			"finite(E)",
			"E ≠ ∅",
			"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, X(e)) ∧ site_tensor_on(field_ring(K), S, W(e))",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ Y(d).labels = Y(e).labels ∧ W(d).labels = W(e).labels",
			"∀s:B. s ∈ J ⇒ finite(Q(s)) ∧ (∀u:(num → num). c(s, u) ∈ K.carrier ∧ c(s, u) ≠ K.zero)",
			"∀y:(B → num → num). ∀s:B. «sum»(X).coeff(y) ≠ K.zero ∧ s ∈ J ⇒ y(s) ∈ Q(s)",
			"site_nonzero(field_ring(K), «sum»(X))",
			"simultaneous_restriction(K, ν, S, E, «scaled», Y)",
		},
		Conclusion: "simultaneous_restriction(K, ν, S, {0}, λi:num. «diag», λi:num. «sum»(Y)) ∧ " +
			"site_nonzero(field_ring(K), «diag»)",
		Abbrev: Abbrev{
			{Name: "terms", Text: "λV:(D → site_tensor(A, B)). λe:D. site_product(field_ring(K), V(e), W(e))"},
			{Name: "sum", Text: "λV:(D → site_tensor(A, B)). site_family_sum(field_ring(K), E, «terms»(V))"},
			{Name: "wt", Text: "λy:(B → num → num). module_sum(K.mul, K.one, J, λs:B. c(s, y(s)))"},
			{Name: "scaled", Text: "λe:D. " +
				"    site_tensor_of(X(e).labels, λy:(B → num → num). K.mul(«wt»(y), X(e).coeff(y)))"},
			{Name: "even", Text: "λy:(B → num → num). λs:B. λi:num. y(s, 2 * i)"},
			{Name: "odd", Text: "λy:(B → num → num). λs:B. λi:num. y(s, 2 * i + 1)"},
			{Name: "weights", Text: "λs:B. λa:(num → num). c(s, λi:num. a(2 * i))"},
			{Name: "diag", Text: "site_act(field_ring(K), " +
				"    J, " +
				"    Q, " +
				"    λs:B. λa b:(num → num). COND(a = b, «weights»(s, a), K.zero), " +
				"    «sum»(X))"},
			{Name: "pairProducts", Text: "module_sum(K.mul, K.one, J, λs:B. K.mul(f(s), K.inv(f(s))))"},
			{Name: "weighted", Text: "site_tensor_of(T.labels, λx:(B → num → num). R.mul(h(x), T.coeff(x)))"},
			{Name: "M", Text: "λs:B. λa b:(num → num). COND(a = b, c(s, a), R.zero)"},
			{Name: "weight", Text: "module_sum(R.mul, R.one, J, λs:B. c(s, y(s)))"},
			{Name: "factor", Text: "λu:(B → num → num). λs:B. «M»(s, y(s), u(s))"},
			{Name: "product", Text: "λu:(B → num → num). module_sum(R.mul, R.one, J, «factor»(u))"},
			{Name: "term", Text: "λu:(B → num → num). R.mul(«product»(u), T.coeff(u))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type word = Fun2[B, Nat, Nat]
		type familyOfTensors = Fun[D, SiteTensor[A, B]]

		nonzeroProduct := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀J:set(B). ∀f:(B → A).",
			Hypotheses: []string{
				"field_on(K)",
				"finite(J)",
				"∀s:B. s ∈ J ⇒ f(s) ∈ K.carrier ∧ f(s) ≠ K.zero",
			},
			Conclusion: "module_sum(K.mul, K.one, J, f) ∈ K.carrier ∧ module_sum(K.mul, K.one, J, f) ≠ K.zero",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			J *Expr[Set[B]],
			f *Arrow[B, A],
			isField field.FieldFact[on.K],
			finite, factors Fact,
		) {
			mul := comm_ring.MulMonoidOn.Read(field.RingOn.Read(isField))
			pairs := a.Have(
				"Pair each factor with its inverse",
				"∀s:B. s ∈ J ⇒ f(s) ∈ K.carrier ∧ K.inv(f(s)) ∈ K.carrier ∧ f(s) * K.inv(f(s)) = K.one",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					inJ := b.Assume()
					b.Show(
						"Each nonzero factor cancels",
						By(
							inJ,
							factors.At(s),
							field.InvIn.Read(isField).AsFact().At(f.Apply(s)),
							field.MulRightInverseOn.Read(isField).AsFact().At(f.Apply(s))))
				}))
			one := a.Have(
				"All paired factors are one",
				"«pairProducts» = K.one",
				ByModuleSum(mul, finite, pairs))
			split := a.Have(
				"Separate the product of inverses",
				"«pairProducts» = module_sum(K.mul, K.one, J, f) * module_sum(K.mul, K.one, J, λs:B. K.inv(f(s)))",
				ByModuleSum(mul, finite, pairs))
			productIn := finite_sum.ModuleSumIn.Read(mul)
			a.Show(
				"A product with an inverse is nonzero",
				ByArith(
					isField,
					finite,
					pairs,
					one,
					split,
					productIn.At(J, f),
					productIn.At(J, a.TermAs[Fun[B, A]]("λs:B. K.inv(f(s))"))))
		})
		frontWeight := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀S:set(B). " +
				"∀T W:site_tensor(A, B). " +
				"∀h:((B → num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"site_tensor_on(R, S, T)",
				"site_tensor_on(R, S, W)",
				"h(«even»(y)) ∈ R.carrier",
			},
			Conclusion: "site_product(R, «weighted», W).coeff(y) = " +
				"h(«even»(y)) * site_product(R, T, W).coeff(y)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			S *Expr[Set[B]],
			T, W *Expr[SiteTensor[A, B]],
			h *Arrow[word, A],
			y *Expr[word],
			comm comm_ring.CommRingFact[on.R],
			onT, onW, weightIn Fact,
		) {
			a.Do(Simp(
				Fwd(site_tensor.SiteProductDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(site_tensor.SiteLabelsDef)))
			front := a.TermAs[word]("«even»(y)")
			a.Cases(a.TermAs[Bool](
				"∀s:B. ∃u v:(num → num). u ∈ T.labels(s) ∧ v ∈ W.labels(s) ∧ y(s) = label_pair(u, v)"))
			a.When(
				"The two projections give the front and rear coefficients",
				func(b *Argument, paired Fact) {
					coeff := site_tensor.OnCoeffIn.Read(comm)
					b.Show(
						"Associate the weight with the full product",
						ByArith(
							comm,
							paired,
							weightIn,
							onT,
							onW,
							coeff.At(S, T, front),
							coeff.At(S, W, b.TermAs[word]("«odd»(y)"))))
				})
			a.Otherwise(
				"An invalid pair gives zero on both sides",
				func(b *Argument, invalid Fact) {
					b.Show(
						"The weight multiplies zero",
						By(invalid, weightIn, comm_ring.MulRightZeroOn.Read(comm).AsFact().At(h.Apply(front))))
				})
		})
		diagonalCoeff := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀J:set(B). " +
				"∀Q:(B → set(num → num)). " +
				"∀T:site_tensor(A, B). " +
				"∀c:(B → (num → num) → A). " +
				"∀y:(B → num → num).",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"finite(J)",
				"∀s:B. s ∈ J ⇒ finite(Q(s))",
				"∀s:B. s ∈ J ⇒ c(s, y(s)) ∈ R.carrier",
				"∀u:(B → num → num). T.coeff(u) ∈ R.carrier",
				"∀s:B. T.coeff(y) ≠ R.zero ∧ s ∈ J ⇒ y(s) ∈ Q(s)",
			},
			Conclusion: "site_act(R, J, Q, «M», T).coeff(y) = «weight» * T.coeff(y)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			J *Expr[Set[B]],
			Q *Arrow[B, Set[Fun[Nat, Nat]]],
			T *Expr[SiteTensor[A, B]],
			c *Arrow2[B, Fun[Nat, Nat], A],
			y *Expr[word],
			comm comm_ring.CommRingFact[on.R],
			finite, alphabets, weights, coefficients, support Fact,
		) {
			mul := comm_ring.MulMonoidOn.Read(comm)
			a.Do(Simp(Fwd(window_penalty.SiteActDef), Fwd(site_tensor.SiteCoeffDef)))
			a.Cases(a.TermAs[Bool]("∀s:B. s ∈ J ⇒ y(s) ∈ Q(s)"))
			a.When(
				"The prescribed labels allow the original word",
				func(b *Argument, allowed Fact) {
					choices := b.Have(
						"There are finitely many replacements and one leaves the word unchanged",
						"finite(indexed_functions(J, y, Q)) ∧ y ∈ indexed_functions(J, y, Q)",
						BySets(
							finite,
							alphabets,
							allowed,
							indexed_functions.IndexedFunctionsFinite.At(J, y, Q),
							indexed_functions.IndexedFunctionsDef.At(J, y, Q)))
					entries := b.Have(
						"Each matrix entry is zero or the row weight",
						"∀u:(B → num → num). ∀s:B. s ∈ J ⇒ «factor»(u, s) ∈ R.carrier",
						By(weights, comm_ring.ZeroIn.Read(comm)))
					terms := b.Have(
						"Every term in the coefficient sum belongs to the ring",
						"∀u:(B → num → num). u ∈ indexed_functions(J, y, Q) ⇒ «term»(u) ∈ R.carrier",
						Derive(func(d *Argument) {
							u := d.FixAs[word]("u")
							d.Show(
								"Multiply the matrix entries and the input coefficient",
								By(
									finite,
									entries.At(u),
									coefficients.At(u),
									finite_sum.ModuleSumIn.Read(mul).At(J, d.TermAs[Fun[B, A]]("«factor»(u)")),
									comm_ring.MulIn.Read(comm).AsFact().At(d.TermAs[A]("«product»(u)"), d.TermAs[A]("T.coeff(u)"))))
						}))
					off := b.Have(
						"Every different choice has a zero matrix entry",
						"∀u:(B → num → num). u ∈ indexed_functions(J, y, Q) ∧ u ≠ y ⇒ «term»(u) = R.zero",
						Derive(func(d *Argument) {
							u := d.FixAs[word]("u")
							changed := d.Assume()
							s, mismatch := d.ObtainAs[B](
								"The choice agrees with y outside J, so a label differs inside J",
								"∃s:B. s ∈ J ∧ y(s) ≠ u(s)",
								By(choices, changed, indexed_functions.IndexedFunctionsExtensional.At(J, y, Q, y, u)))
							d.Show(
								"The zero at that site annihilates the product",
								By(
									finite,
									entries.At(u),
									coefficients.At(u),
									mismatch,
									comm_ring.MulLeftZeroOn.Read(comm),
									finite_sum.ModuleSumAbsorbing.Read(mul).At(
										J, s, d.TermAs[A]("R.zero"), d.TermAs[Fun[B, A]]("«factor»(u)"))))
						}))
					only := b.Have(
						"Only the original word contributes",
						"module_sum(R.add, R.zero, indexed_functions(J, y, Q), «term») = «term»(y)",
						By(
							terms,
							off,
							choices,
							finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(comm)).At(
								b.TermAs[Set[word]]("indexed_functions(J, y, Q)"), y, b.TermAs[Fun[word, A]]("«term»"))))
					b.Show(
						"Read the diagonal entries at y",
						By(allowed, only))
				})
			a.Otherwise(
				"The support condition forces a zero coefficient outside the alphabets",
				func(b *Argument, outside Fact) {
					weightIn := b.Have(
						"The product of the row weights belongs to the ring",
						"«weight» ∈ R.carrier",
						ByModuleSum(mul, finite, weights))
					b.Show(
						"The action and the weighted coefficient both vanish",
						By(
							outside,
							support,
							weightIn,
							comm_ring.MulRightZeroOn.Read(comm).AsFact().At(b.TermAs[A]("«weight»"))))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			S, J *Expr[Set[B]],
			E *Expr[Set[D]],
			X, Y, W *Arrow[D, SiteTensor[A, B]],
			Q *Arrow[B, Set[Fun[Nat, Nat]]],
			c *Arrow2[B, Fun[Nat, Nat], A],
			isField field.FieldFact[on.K],
			finiteS, active, finiteE, nonempty, formats, shared, alphabets Fact,
			support, nonzero, restriction Fact,
		) {
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			comm := field.RingOn.Read(isField)
			scaled := a.TermAs[familyOfTensors]("«scaled»")
			block := a.TermAs[SiteTensor[A, B]]("«sum»(X)")
			diag := a.TermAs[SiteTensor[A, B]]("«diag»")
			backed := a.TermAs[familyOfTensors]("«terms»(X)")
			finiteJ := a.Have(
				"Only finitely many sites are active",
				"finite(J)",
				By(finiteS, active, finite_set.FiniteSubset))
			weights := a.Have(
				"The weight of every front word is a product of nonzero factors",
				"∀y:(B → num → num). «wt»(y) ∈ K.carrier ∧ «wt»(y) ≠ K.zero",
				Derive(func(b *Argument) {
					b.FixAs[word]("y")
					b.Show(
						"Take one factor per active site",
						By(isField, finiteJ, alphabets, At(nonzeroProduct, K, J, b.TermAs[Fun[B, A]]("λs:B. c(s, y(s))"))))
				}))
			backedOn := a.Have(
				"Pairing a term with its rear word preserves the format",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, «terms»(X, e))",
				Derive(func(b *Argument) {
					e := b.FixAs[D]("e")
					inE := b.Assume()
					b.Show(
						"Both factors have sites S",
						ByStructure(comm, inE, formats.At(e)))
				}))
			coeff := site_tensor.OnCoeffIn.Read(comm)
			blockIn := a.Have(
				"The block has field coefficients",
				"∀y:(B → num → num). «sum»(X).coeff(y) ∈ K.carrier",
				a.ForEach(func(y *Expr[word]) Action {
					return By(
						finiteE,
						nonempty,
						backedOn,
						tensor_family.SiteFamilySumOn.Read(comm).At(S, E, backed),
						coeff.At(S, block, y))
				}))
			byAction := a.Have(
				"The diagonal action reads the front labels of the paired word",
				"∀y:(B → num → num). «diag».coeff(y) = K.mul(«wt»(«even»(y)), «sum»(X).coeff(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[word]("y")
					rows := b.Have(
						"The active rows have finite alphabets and field entries",
						"∀s:B. s ∈ J ⇒ finite(Q(s)) ∧ «weights»(s, y(s)) ∈ K.carrier",
						b.ForEach(func(s *Expr[B]) Action { return By(alphabets.At(s)) }))
					b.Show(
						"Apply the diagonal coefficient formula to the supported block",
						By(
							comm,
							finiteJ,
							rows,
							support.At(y),
							blockIn,
							At(diagonalCoeff, R, J, Q, block, b.TermAs[Fun2[B, Fun[Nat, Nat], A]]("«weights»"), y)))
				}))
			bySum := a.Have(
				"Scaling before pairing gives the same weight at every assignment",
				"∀y:(B → num → num). "+
					"    «sum»(«scaled»).coeff(y) = field_ring(K).mul(«wt»(«even»(y)), «sum»(X).coeff(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[word]("y")
					front := b.TermAs[word]("«even»(y)")
					wt := b.TermAs[Fun[word, A]]("«wt»")
					each := b.Have(
						"Take the weight out of the front factor of each paired tensor",
						Statement{
							Binders:    "∀e:D.",
							Hypotheses: []string{"e ∈ E"},
							Conclusion: "«terms»(«scaled», e).coeff(y) = " +
								"field_ring(K).mul(«wt»(«even»(y)), «terms»(X, e).coeff(y))",
						},
						b.ForEach(func(e *Expr[D]) Action {
							return By(
								comm,
								formats.At(e),
								weights.At(front),
								At(frontWeight, R, S, X.Apply(e), W.Apply(e), wt, y))
						}))
					termsIn := b.Have(
						"The unscaled summands lie in the ring",
						"∀e:D. e ∈ E ⇒ «terms»(X, e).coeff(y) ∈ field_ring(K).carrier",
						Derive(func(d *Argument) {
							e := d.FixAs[D]("e")
							d.Show(
								"Use the paired tensor format",
								By(backedOn.At(e), coeff.At(S, d.TermAs[SiteTensor[A, B]]("«terms»(X, e)"), y)))
						}))
					b.Show(
						"Distribute the common weight over the family sum",
						By(
							each,
							finiteE,
							termsIn,
							weights.At(front),
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[A]]("field_ring(K).add"), b.TermAs[A]("field_ring(K).zero"), E,
								b.TermAs[Fun[D, A]]("λe:D. «terms»(«scaled», e).coeff(y)"),
								b.TermAs[Fun[D, A]]("λe:D. field_ring(K).mul(«wt»(«even»(y)), «terms»(X, e).coeff(y))")),
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(comm)).AsFact().At(
								E, b.TermAs[A]("«wt»(«even»(y))"), b.TermAs[Fun[D, A]]("λe:D. «terms»(X, e).coeff(y)")),
							tensor_family.SiteFamilySumCoeff.At(R, E, b.TermAs[familyOfTensors]("«terms»(«scaled»)"), y),
							tensor_family.SiteFamilySumCoeff.At(R, E, backed, y)))
				}))
			labels := a.Have(
				"Both constructions keep the union of paired label sets",
				"«sum»(«scaled»).labels = «diag».labels",
				Simp(
					Fwd(window_penalty.SiteActDef),
					Fwd(tensor_family.SiteFamilySumDef),
					Fwd(site_tensor.SiteProductDef),
					Fwd(site_tensor.SiteLabelsDef)),
				Refl())
			same := a.Have(
				"The sum of the scaled terms is exactly the diagonal action",
				"«sum»(«scaled») = «diag»",
				By(
					bySum,
					byAction,
					labels,
					At(site_tensor.SiteTensorData.Ext, a.TermAs[SiteTensor[A, B]]("«sum»(«scaled»)"), diag)))
			survives := a.Have(
				"The diagonal action preserves a nonzero coefficient",
				"site_nonzero(field_ring(K), «diag»)",
				Derive(func(b *Argument) {
					y, witness := b.ObtainAs[word](
						"Choose a nonzero coefficient of the original block",
						"∃y:(B → num → num). «sum»(X).coeff(y) ≠ K.zero",
						By(nonzero, site_tensor.SiteNonzeroDef.At(R, block)))
					kept := b.Have(
						"The coefficient and its weight are both nonzero",
						"«diag».coeff(y) ≠ K.zero",
						ByArith(isField, witness, byAction.At(y), blockIn.At(y), weights.At(b.TermAs[word]("«even»(y)"))))
					b.Show(
						"Use the same word",
						By(kept, site_tensor.SiteNonzeroDef.At(R, diag)))
				}))
			rearOn := a.Have(
				"Each assignment carries a rear tensor on S",
				"∀e:D. e ∈ E ⇒ site_tensor_on(field_ring(K), S, W(e))",
				a.ForEach(func(e *Expr[D]) Action { return By(formats.At(e)) }))
			restricted := a.Have(
				"Summing the restriction against the rear tensors restricts the diagonal action to the sum of Y",
				"simultaneous_restriction(K, ν, S, {0}, λi:num. «diag», λi:num. «sum»(Y))",
				By(
					finiteS,
					finiteE,
					nonempty,
					rearOn,
					shared,
					restriction,
					same,
					set_order.SubsetRefl.At(S),
					simultaneous_restriction.SimultaneousRestrictionSum.Read(isField).At(ν, S, S, E, scaled, Y, W)))
			a.Show(
				"The restriction and the nonzero coefficient are the two claims",
				By(restricted, survives))
		})
	}),
})}
