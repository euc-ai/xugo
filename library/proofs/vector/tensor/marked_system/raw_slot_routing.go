package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotRouting sends two tagged slots to the sum of their degrees.
// The first degree parametrizes each lift fibre over its convolution interval.
var RawSlotRouting = rawSlotRoutingThm{family.Add(registry.ProofEntry{
	Name: "RawSlotRouting",
	Key:  "prop_f20c884d71a68ad4",
	Build: family.Theorem(Statement{
		Binders: "∀L:num.",
		Conclusion: "finite(slot_positions(L)) ∧ " +
			"image(«route», «pairs») ⊆ slot_positions(2 * L) ∧ " +
			"(∀m:num. injective_on(«interval»(m), «split»(m)) ∧ «fibre»(m) = image(«split»(m), «interval»(m)))",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "set_cross(slot_positions(L), slot_positions(L))"},
			{Name: "interval", Text: "λm:num. {i:num | i < L ∧ i ≤ m ∧ m - i < L}"},
			{Name: "split", Text: "λm i:num. ((i, 0), (m - i, 0))"},
			{Name: "fibre", Text: "λm:num. " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs» ∧ «route»(p) = (m, 0)}"},
			{Name: "index", Text: "λp:prod(prod(num, num), prod(num, num)). fst(fst(p))"},
		},
	},
		func(a *Argument, L *Expr[Nat]) {
			type slot = Prod[Nat, Nat]
			type slotPair = Prod[slot, slot]

			tags := a.Have(
				"The lift interval omits the endpoint and the remainder interval includes it",
				"∀n i t:num. (i, t) ∈ slot_positions(n) ⇔ (i < n ∧ t = 0) ∨ (i ≤ n ∧ t = 1)",
				Simp(Fwd(SlotPositionsDef)),
				BySets(pairs.PairEq))
			bounds := a.Have(
				"Every degree is at most L and each lift degree is strictly smaller",
				"∀q:prod(num, num). q ∈ slot_positions(L) ⇒ fst(q) ≤ L ∧ (snd(q) = 0 ⇒ fst(q) < L)",
				Derive(func(b *Argument) {
					q := b.FixAs[slot]()
					active := b.Assume()
					b.Show(
						"Read the interval at the tag of q",
						ByArith(active, tags.At(L, b.TermAs[Nat]("fst(q)"), b.TermAs[Nat]("snd(q)")), pairs.PairEta.At(q)))
				}))

			a.Show(
				"Route all pairs and identify exactly those that give a lift",
				SplitConjAll(
					Case(
						"The two tagged intervals form a finite union",
						Simp(Fwd(SlotPositionsDef)),
						By(
							num_segment.FiniteBelowStrict.At(L),
							num_segment.FiniteBelow.At(L),
							finite_set.FiniteImage,
							finite_set.FiniteUnionImp)),
					Case(
						"Two lifts have degree sum below 2L and every other sum is at most 2L",
						Simp(Fwd(set_image.ImageSubsetIff), Fwd(set_product.InCrossProjections), Fwd(tags)),
						Derive(func(b *Argument) {
							b.FixAs[slotPair]("p")
							b.Show(
								"Add the bounds for the two slots",
								ByArith(bounds.At(b.TermAs[slot]("fst(p)")), bounds.At(b.TermAs[slot]("snd(p)"))))
						})),
					Case(
						"Projection to the first degree inverts the splitting of m",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("m")
							recoverPair := b.Have(
								"Each pair in the lift fibre is determined by its first degree",
								Statement{
									Binders:    "∀p:prod(prod(num, num), prod(num, num)).",
									Hypotheses: []string{"p ∈ «fibre»(m)"},
									Conclusion: "«index»(p) ∈ «interval»(m) ∧ «split»(m, «index»(p)) = p",
								},
								Derive(func(c *Argument) {
									p := c.FixAs[slotPair]()
									inFibre := c.Assume()
									route := c.Simplified(inFibre, Fwd(set_product.InCrossProjections), Fwd(pairs.PairEq))
									left := c.TermAs[slot]("fst(p)")
									right := c.TermAs[slot]("snd(p)")
									degrees := c.Have(
										"Both tags vanish and subtraction recovers the second degree",
										"«index»(p) ∈ «interval»(m) ∧ snd(fst(p)) = 0 ∧ snd(snd(p)) = 0 ∧ fst(snd(p)) = m - «index»(p)",
										ByArith(route, bounds.At(left), bounds.At(right)))
									c.Show(
										"Reassemble the two lifts from their coordinates",
										By(Normalized, degrees, pairs.PairEta.At(left), pairs.PairEta.At(right), pairs.PairEta.At(p)))
								}))
							recoverIndex := b.Have(
								"Splitting m gives two lifts routed to m and preserves the first degree",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i ∈ «interval»(m)"},
									Conclusion: "«split»(m, i) ∈ «pairs» ∧ " +
										"«route»(«split»(m, i)) = (m, 0) ∧ " +
										"«index»(«split»(m, i)) = i",
								},
								Simp(Fwd(set_product.InCross), Fwd(pairs.PairEq), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(tags)),
								ByArith())
							b.Show(
								"These inverse maps give the required bijection",
								By(
									recoverIndex,
									recoverPair,
									functions.TwoSidedInverseBijection.At(
										b.TermAs[Set[Nat]]("«interval»(m)"),
										b.TermAs[Set[slotPair]]("«fibre»(m)"),
										b.TermAs[Fun[Nat, slotPair]]("«split»(m)"),
										b.TermAs[Fun[slotPair, Nat]]("«index»"))))
						}))))
		}),
})}

// GateSumFibres — a biadditive gate on two finite sums collects the pairwise
// outputs by their target slots. Each partial map is a group homomorphism,
// so expanding both inputs also covers empty index sets.
var GateSumFibres = gateSumFibresThm{family.Add(registry.ProofEntry{
	Name: "GateSumFibres",
	Key:  "prop_367a8074556f477a",
	Build: family.Theorem(Statement{
		Binders: "∀X Y Q:group_ops(num). " +
			"∀β:(num → num → num). " +
			"∀S:set(I). " +
			"∀T:set(E). " +
			"∀W:set(D). " +
			"∀a:(I → num). " +
			"∀b:(E → num). " +
			"∀f:(prod(I, E) → D).",
		Hypotheses: []string{
			"abelian_group_on(X)",
			"abelian_group_on(Y)",
			"abelian_group_on(Q)",
			"gate_biadditive(X, Y, Q, β)",
			"finite(S)",
			"finite(T)",
			"finite(W)",
			"∀i:I. i ∈ S ⇒ a(i) ∈ X.carrier",
			"∀j:E. j ∈ T ⇒ b(j) ∈ Y.carrier",
			"image(f, set_cross(S, T)) ⊆ W",
		},
		Conclusion: "β(«A», «B») = " +
			"module_sum(Q.mul, " +
			"    Q.one, " +
			"    W, " +
			"    λw:D. module_sum(Q.mul, Q.one, {p:prod(I, E) | p ∈ set_cross(S, T) ∧ f(p) = w}, «pairTerm»))",
		Abbrev: Abbrev{
			{Name: "A", Text: "module_sum(X.mul, X.one, S, a)"},
			{Name: "B", Text: "module_sum(Y.mul, Y.one, T, b)"},
			{Name: "atB", Text: "λx:num. β(x, «B»)"},
			{Name: "pairTerm", Text: "λp:prod(I, E). β(a(fst(p)), b(snd(p)))"},
		},
	},
		func(
			arg *Argument,
			X, Y, Q *Expr[GroupOps[Nat]],
			β *Arrow2[Nat, Nat, Nat],
			S *Expr[Set[I]],
			T *Expr[Set[E]],
			W *Expr[Set[D]],
			a *Arrow[I, Nat],
			b *Arrow[E, Nat],
			f *Arrow[Prod[I, E], D],
			groupX, groupY, groupQ, gate, finiteS, finiteT, finiteW, aIn, bIn, slots Fact,
		) {
			gateLaw := term_circuit.GateBiadditiveDef.At(X, Y, Q, β)
			sumX := abelian_group.MonoidOn.Read(groupX)
			sumY := abelian_group.MonoidOn.Read(groupY)
			sumQ := abelian_group.MonoidOn.Read(groupQ)
			target := abelian_group.GroupOn.Read(groupQ)

			totalIn := arg.Have(
				"The right input sum lies in Y",
				"«B» ∈ Y.carrier",
				ByModuleSum(sumY, finiteT, bIn))
			left := arg.Have(
				"Holding the right input sum fixed gives a homomorphism on X",
				"group_homomorphism(X, Q, «atB»)",
				By(
					abelian_group.GroupOn.Read(groupX),
					target,
					gate,
					totalIn,
					gateLaw,
					group_homomorphism.GroupHomomorphism))
			row := arg.Have(
				"Each fixed left input sends the right sum to the sum of its row",
				"∀x:num. x ∈ X.carrier ⇒ «atB»(x) = module_sum(Q.mul, Q.one, T, λj:E. β(x, b(j)))",
				Derive(func(r *Argument) {
					r.FixAs[Nat]("x")
					xIn := r.Assume()
					right := r.Have(
						"The gate at x is a homomorphism on Y",
						"group_homomorphism(Y, Q, β(x))",
						By(
							abelian_group.GroupOn.Read(groupY),
							target,
							gate,
							xIn,
							gateLaw,
							group_homomorphism.GroupHomomorphism))
					r.Show(
						"Pass this homomorphism through the finite sum",
						ByModuleSum(
							sumY,
							group_homomorphism.MapOne.Read(right),
							group_homomorphism.MapMul.Read(right),
							finiteT,
							bIn))
				}))
			outputs := arg.Have(
				"All pairwise outputs lie in Q",
				"∀i:I. ∀j:E. i ∈ S ∧ j ∈ T ⇒ β(a(i), b(j)) ∈ Q.carrier",
				By(aIn, bIn, gate, gateLaw))

			arg.Show(
				"Sum first by rows and then by target slots",
				CalcEq(
					Leg(
						arg.TermAs[Nat]("module_sum(Q.mul, Q.one, S, λi:I. «atB»(a(i)))"),
						"Distribute over the left input sum",
						By(
							group_homomorphism.MapOne.Read(left),
							group_homomorphism.MapMul.Read(left),
							finiteS,
							aIn,
							finite_sum.ModuleSumMonoidHomomorphism.Read(sumX).At(
								arg.TermAs[Op[Nat]]("Q.mul"),
								arg.TermAs[Nat]("Q.one"),
								arg.TermAs[Fun[Nat, Nat]]("«atB»"), S, a))),
					Leg(
						arg.TermAs[Nat](
							"module_sum(Q.mul, Q.one, S, λi:I. module_sum(Q.mul, Q.one, T, λj:E. β(a(i), b(j))))"),
						"Expand the right input in each row",
						ByModuleSum(aIn, row)),
					Leg(
						arg.TermAs[Nat]("module_sum(Q.mul, Q.one, set_cross(S, T), «pairTerm»)"),
						"The rows enumerate the rectangle once",
						ByModuleSum(sumQ, finiteS, finiteT, outputs)),
					FinalLeg(
						"Collect each pair at its image in W",
						By(
							finiteW,
							finiteS,
							finiteT,
							outputs,
							slots,
							finite_set.FiniteProduct,
							set_product.InCrossProjections,
							finite_sum.ModuleSumFibres.Read(sumQ)))))
		}),
})}

// RawSlotLeadingSum projects the input pairs of one lift slot to the
// coefficient of degree m. Reindex by the first input degree and project
// term by term. Preservation of the identity covers the empty fibre.
var RawSlotLeadingSum = rawSlotLeadingSumThm{family.Add(registry.ProofEntry{
	Name: "RawSlotLeadingSum",
	Key:  "prop_ac5a3860103f5a97",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(num). " +
			"∀L m:num. " +
			"∀M:set(num). " +
			"∀op:(num → num → num). " +
			"∀z:num. " +
			"∀π a b:(num → num). " +
			"∀d:(I → num). " +
			"∀e:(num → I).",
		Hypotheses: []string{
			"comm_monoid_on(M, op, z)",
			"π(z) = F.zero",
			"∀x y:num. x ∈ M ∧ y ∈ M ⇒ π(op(x, y)) = F.add(π(x), π(y))",
			"injective_on(«indices», e)",
			"∀i:num. i < L ∧ i ≤ m ∧ m - i < L ⇒ d(e(i)) ∈ M ∧ π(d(e(i))) = F.mul(a(i), b(m - i))",
		},
		Conclusion: "π(module_sum(op, z, image(e, «indices»), d)) = field_convolution(F, L, a, b, m)",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{i:num | i < L ∧ i ≤ m ∧ m - i < L}"},
		},
	},
		func(
			arg *Argument,
			F *Expr[FieldOps[Nat]],
			L, m *Expr[Nat],
			M *Expr[Set[Nat]],
			op *Arrow2[Nat, Nat, Nat],
			z *Expr[Nat],
			π, a, b *Arrow[Nat, Nat],
			d *Arrow[I, Nat],
			e *Arrow[Nat, I],
			monoid, identity, addition, injective, products Fact,
		) {
			indices := arg.TermAs[Set[Nat]]("«indices»")
			finite := arg.Have(
				"The first input degree is bounded by the input length",
				"finite(«indices»)",
				BySets(
					num_segment.FiniteBelowStrict.At(L),
					finite_set.FiniteSubset.At(indices, arg.TermAs[Set[Nat]]("{i:num | i < L}"))))
			arg.Show(
				"Sum the products whose degrees add to m",
				CalcEq(
					Leg(
						arg.TermAs[Nat]("π(module_sum(op, z, «indices», λi:num. d(e(i))))"),
						"Count each input pair once by its first degree",
						Congr(),
						ByModuleSum(monoid, finite, injective, products)),
					Leg(
						arg.TermAs[Nat]("module_sum(F.add, F.zero, «indices», λi:num. π(d(e(i))))"),
						"Projection takes the sum in the fibre to the sum of the coefficients",
						ByModuleSum(monoid, identity, addition, finite, products)),
					FinalLeg(
						"Each projected term is the product of the two input coefficients",
						Unfold(FieldConvolutionDef),
						ByModuleSum(products))))
		}),
})}
