package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

func leafSlotSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:num. ∀Q:group_ops(num). ∀U:(prod(num, num) → num).",
		Hypotheses: []string{
			"abelian_group_on(Q)",
			"∀j:num. j < L ⇒ U((j, 0)) ∈ Q.carrier ∧ U((j, 1)) = Q.one",
			"U((L, 1)) ∈ Q.carrier",
		},
		Conclusion: "module_sum(Q.mul, Q.one, slot_positions(L), U) = " +
			"Q.mul(module_sum(Q.mul, Q.one, {j:num | j < L}, λj:num. U((j, 0))), U((L, 1)))",
	},
		func(
			a *Argument,
			L *Expr[Nat],
			Q *Expr[GroupOps[Nat]],
			U *Arrow[Prod[Nat, Nat], Nat],
			abelian, below, last Fact,
		) {
			monoid := abelian_group.MonoidOn.Read(abelian)
			tags := a.Have(
				"Distinct tags separate the finite lists and preserve the lift indices",
				"finite(«first») ∧ "+
					"finite(«second») ∧ "+
					"disjoint(«first», «second») ∧ "+
					"injective_on({i:num | i < L}, λi:num. (i, 0))",
				BySets(
					num_segment.FiniteBelowStrict.At(L),
					num_segment.FiniteBelow.At(L),
					finite_set.FiniteImage,
					functions.InjectiveOnDef,
					pairs.PairEq,
					nat_arith.OneNotZero))
			remainders := a.Have(
				"Only the final remainder can differ from the identity",
				"∀i:num. i ≤ L ⇒ U((i, 1)) ∈ Q.carrier ∧ (i ≠ L ⇒ U((i, 1)) = Q.one)",
				By(
					Normalized,
					group.OneIn.Read(abelian_group.GroupOn.Read(abelian)),
					below,
					last,
					nat_order.LessEqSplit))
			support := a.Have(
				"All slots take values in Q and the second list is supported at its endpoint",
				"(L, 1) ∈ «second» ∧ "+
					"(∀p:prod(num, num). p ∈ «second» ∧ p ≠ (L, 1) ⇒ U(p) = Q.one) ∧ "+
					"(∀p:prod(num, num). p ∈ «first» ∨ p ∈ «second» ⇒ U(p) ∈ Q.carrier)",
				BySets(below, remainders, nat_order.LessEqRefl))
			lifts := a.Have(
				"Sum the first list in order of degree",
				"module_sum(Q.mul, Q.one, «first», U) = "+
					"module_sum(Q.mul, Q.one, {j:num | j < L}, λj:num. U((j, 0)))",
				ByModuleSum(monoid, below, tags, num_segment.FiniteBelowStrict.At(L)))
			tail := a.Have(
				"The second sum reduces to the final remainder",
				"module_sum(Q.mul, Q.one, «second», U) = U((L, 1))",
				ByModuleSum(monoid, tags, support))
			a.Show(
				"Add the two sums over disjoint sets of slots",
				Simp(Fwd(SlotPositionsDef)),
				By(
					lifts,
					tail,
					support,
					tags,
					finite_sum.ModuleSumDisjointUnion.Read(monoid).At(
						a.TermAs[Set[Prod[Nat, Nat]]]("«first»"), a.TermAs[Set[Prod[Nat, Nat]]]("«second»"), U)))
		})
}

func leafPrefixImage(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀N:num. " +
			"∀Q:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀v:(num → num → complex). " +
			"∀k:num.",
		Hypotheses: []string{
			"abelian_group_on(Q)",
			"Q.carrier = image(f, batch_vectors(E, N))",
			"∀z y:(num → complex). " +
				"    z ∈ batch_vectors(E, N) ∧ y ∈ batch_vectors(E, N) ⇒ " +
				"    f(λi:num. z(i) + y(i)) = Q.mul(f(z), f(y))",
			"∀j:num. j < k ⇒ v(j) ∈ batch_vectors(E, N)",
			"∀j:num. j ≤ k ⇒ «prefix»(j) ∈ batch_vectors(E, N)",
		},
		Conclusion: "f(«prefix»(k)) = module_sum(Q.mul, Q.one, {j:num | j < k}, λj:num. f(v(j)))",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			Q *Expr[GroupOps[Nat]],
			f *Arrow[Fun[Nat, Complex], Nat],
			v *Arrow2[Nat, Nat, Complex],
			abelian, image, additive Fact,
		) {
			complexSum := finite_sum.ModuleSumBelowClauses.Read(
				comm_ring.AddMonoidOn.Read(complex_field.CommRingOn))
			imageSum := finite_sum.ModuleSumBelowClauses.Read(abelian_group.MonoidOn.Read(abelian)).At(
				a.TermAs[Fun[Nat, Nat]]("λj:num. f(v(j))"))
			a.Induct("k")
			a.Base(
				"The image of the empty sum is the identity",
				func(b *Argument) {
					prefixes := b.Assume()
					empty := b.Have(
						"Each empty coordinate sum vanishes",
						"∀i:num. «prefix»(0, i) = &0",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"Use the initial value of the complex sum",
								By(complexSum.At(c.TermAs[Fun[Nat, Complex]]("λj:num. v(j, i)"))))
						}))
					doubled := b.Have(
						"Adding the empty prefix to itself leaves it fixed",
						"(λi:num. «prefix»(0, i) + «prefix»(0, i)) = «prefix»(0)",
						Funext(),
						ByArith(empty))
					inside := b.Have(
						"The empty prefix lies in the domain and its image in Q",
						"«prefix»(0) ∈ batch_vectors(E, N) ∧ f(«prefix»(0)) ∈ Q.carrier",
						BySets(prefixes, image, nat_order.LessEqRefl))
					zero := b.TermAs[Fun[Nat, Complex]]("«prefix»(0)")
					b.Show(
						"Additivity makes its image idempotent in the group",
						By(
							doubled,
							inside,
							additive.At(zero, zero),
							group.IdempotentIsOneOn.Read(abelian_group.GroupOn.Read(abelian)).AsFact().At(f.Apply(zero)),
							imageSum))
				})
			a.Step(
				"Append one vector and its image",
				func(b *Argument, ih Fact) {
					longer := b.Conjuncts(
						b.Assume(),
						"Each summand lies in the domain",
						"Each prefix lies in the domain")
					shorter := b.Have(
						"The shorter list satisfies the same conditions and both addends lie in the domain",
						"(∀j:num. j < k ⇒ v(j) ∈ batch_vectors(E, N)) ∧ "+
							"(∀j:num. j ≤ k ⇒ «prefix»(j) ∈ batch_vectors(E, N)) ∧ "+
							"v(k) ∈ batch_vectors(E, N) ∧ "+
							"«prefix»(k) ∈ batch_vectors(E, N)",
						ByArith(longer[0], longer[1]))
					entries := b.Have(
						"All image summands lie in Q",
						"∀j:num. j < suc(k) ⇒ f(v(j)) ∈ Q.carrier",
						BySets(image, longer[0]))
					appendTerm := b.Have(
						"Each coordinate sum gains the last coordinate",
						"∀i:num. «prefix»(suc(k), i) = «prefix»(k, i) + v(k, i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Show(
								"Split the complex sum at k",
								By(complexSum.At(c.TermAs[Fun[Nat, Complex]]("λj:num. v(j, i)")), set_basic.InUniv.Inst[Complex]()))
						}))
					appendImage := b.Have(
						"Apply additivity to the prefix and the last vector",
						"f(«prefix»(suc(k))) = Q.mul(f(«prefix»(k)), f(v(k)))",
						By(
							appendTerm,
							shorter,
							additive.At(b.TermAs[Fun[Nat, Complex]]("«prefix»(k)"), b.TermAs[Fun[Nat, Complex]]("v(k)"))))
					previous := b.Have(
						"The shorter prefix already maps to the sum of the first k images",
						"f(«prefix»(k)) = module_sum(Q.mul, Q.one, {j:num | j < k}, λj:num. f(v(j)))",
						By(ih, shorter))
					b.Show(
						"Use the same recursion for the sum in Q",
						By(entries, previous, appendImage, imageSum))
				})
		})
}

// RawSlotLeafValue encodes a digit expansion at a leaf. The first list
// carries the images of the chosen lifts and recovers their residues.
// Placing the entire remainder at the last slot restores the original value.
var RawSlotLeafValue = rawSlotLeafValueThm{family.Add(registry.ProofEntry{
	Name: "RawSlotLeafValue",
	Key:  "prop_51e8a7091f82d491",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N L:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀Q:group_ops(num). " +
			"∀A:(num → group_ops(num)). " +
			"∀ρ:(complex → num). " +
			"∀π:(num → num → num). " +
			"∀X:group_ops(num). " +
			"∀u:(prod(num, num) → num → num). " +
			"∀σ:(num → num). " +
			"∀w d:(num → complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"abelian_group_on(Q)",
			"Q.carrier = image(f, batch_vectors(E, N))",
			"∀v y:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ y ∈ batch_vectors(E, N) ⇒ " +
				"    f(λi:num. v(i) + y(i)) = Q.mul(f(v), f(y))",
			"∀j:num. j ≤ L ⇒ A(j).carrier = image(f, «ideal»(j)) ∧ A(j).one = Q.one",
			"∀j:num. ∀c:complex. j < L ∧ c ∈ nf_integers(E).carrier ⇒ π(j, f(«lift»(j, c))) = ρ(c)",
			"raw_slot_coding(L, A, X, λx:num. λi:num. u((i, 0), x), λx:num. λi:num. u((i, 1), x))",
			"∀x:num. " +
				"    x ∈ X.carrier ⇒ " +
				"    σ(x) = module_sum(Q.mul, Q.one, slot_positions(L), λa:prod(num, num). u(a, x))",
			"∀j:num. j < L ⇒ d(j) ∈ nf_integers(E).carrier",
			"«rest» ∈ «ideal»(L)",
		},
		Conclusion: "∃x:num. " +
			"    x ∈ X.carrier ∧ " +
			"    σ(x) = f(w) ∧ " +
			"    (∀j:num. " +
			"        j < L ⇒ " +
			"        u((j, 0), x) = «liftImages»(j) ∧ π(j, u((j, 0), x)) = ρ(d(j)) ∧ u((j, 1), x) = Q.one) ∧ " +
			"    u((L, 1), x) = f(«rest»)",
		Abbrev: Abbrev{
			{Name: "first", Text: "image(λi:num. (i, 0), {i:num | i < L})"},
			{Name: "second", Text: "image(λi:num. (i, 1), {i:num | i ≤ L})"},
			{Name: "prefix", Text: "λm i:num. module_sum(complex_add, &0, {j:num | j < m}, λj:num. v(j, i))"},
			{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
				"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "point", Text: "λj:num. «lift»(j, d(j))"},
			{Name: "sum", Text: "λk i:num. " +
				"    module_sum(complex_add, &0, {j:num | j < k}, λj:num. «point»(j, i))"},
			{Name: "rest", Text: "λi:num. w(i) - «sum»(L, i)"},
			{Name: "ideal", Text: "λj:num. batch_digit_ideal(E, P, N, j)"},
			{Name: "liftImages", Text: "λj:num. f(«point»(j))"},
			{Name: "remainders", Text: "λj:num. COND(j = L, f(«rest»), Q.one)"},
			{Name: "liftSum", Text: "module_sum(Q.mul, Q.one, {j:num | j < L}, «liftImages»)"},
			{Name: "firstSum", Text: "module_sum(Q.mul, Q.one, {j:num | j < L}, λj:num. u((j, 0), x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		slotSum := leafSlotSum(ctx)
		prefixImage := leafPrefixImage(ctx)
		return ctx.Theorem(headline,
			func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				N, L *Expr[Nat],
				δ *Expr[Complex],
				f *Arrow[Fun[Nat, Complex], Nat],
				Q *Expr[GroupOps[Nat]],
				A *Arrow[Nat, GroupOps[Nat]],
				ρ *Arrow[Complex, Nat],
				π *Arrow2[Nat, Nat, Nat],
				X *Expr[GroupOps[Nat]],
				u *Arrow[Prod[Nat, Nat], Fun[Nat, Nat]],
				σ *Arrow[Nat, Nat],
				w, d *Arrow[Nat, Complex],
				host, prime, width, integral, nonzero, order Fact,
				abelian, image, additive, levels, leading Fact,
				coding, total, digits, remainder Fact,
			) {
				lifts := a.Have(
					"Each digit lift belongs to the ideal at its own degree",
					"∀j:num. j < L ⇒ «point»(j) ∈ «ideal»(j)",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						position := b.Have(
							"Division locates the coordinate and the power of δ",
							"j = div(j, N) * N + rem(j, N) ∧ rem(j, N) < N",
							By(width, nat_div_mod.Division.At(j, N)))
						b.Show(
							"Apply the single digit lift at that position",
							By(
								host,
								prime,
								integral,
								nonzero,
								order,
								below,
								position,
								digits.At(j),
								BatchDigitLift.At(
									E, P, N, b.TermAs[Nat]("div(j, N)"), b.TermAs[Nat]("rem(j, N)"), j, δ, d.Apply(j))))
					}))
				prefixes := a.Have(
					"Every prefix synthesizes a batch vector",
					"∀k:num. k ≤ L ⇒ «sum»(k) ∈ batch_vectors(E, N)",
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						through := b.Assume()
						initial := b.Have(
							"The first k digits are integral",
							"∀j:num. j < k ⇒ d(j) ∈ nf_integers(E).carrier",
							ByArith(through, digits))
						b.Show(
							"Synthesize the first k digits",
							By(host, prime, width, integral, nonzero, order, initial, BatchDigitSynthesis.At(E, P, N, δ, d, k)))
					}))
				domain := a.Have(
					"Every digit ideal consists of batch vectors with images in Q",
					"∀k:num. ∀y:(num → complex). y ∈ «ideal»(k) ⇒ y ∈ batch_vectors(E, N) ∧ f(y) ∈ Q.carrier",
					Simp(Fwd(BatchDigitIdealDef)),
					BySets(image))
				points := a.Have(
					"Each lift and its image belong to the respective carriers",
					"∀j:num. j < L ⇒ «point»(j) ∈ batch_vectors(E, N) ∧ «liftImages»(j) ∈ Q.carrier",
					By(domain, lifts))
				tail := a.Have(
					"The same holds for the remainder",
					"«rest» ∈ batch_vectors(E, N) ∧ f(«rest») ∈ Q.carrier",
					By(domain, remainder))
				mapped := a.Have(
					"The sum of the lifted digits maps to the sum of their images",
					"f(«sum»(L)) = «liftSum»",
					By(
						abelian,
						additive,
						points,
						prefixes,
						image,
						At(prefixImage, E, N, Q, f, a.TermAs[Fun2[Nat, Nat, Complex]]("«point»"), L)))
				reconstruct := a.Have(
					"The remainder restores each coordinate of w",
					"(λi:num. «sum»(L, i) + «rest»(i)) = w",
					Funext(),
					ByArith())
				rest := a.TermAs[Fun[Nat, Complex]]("«rest»")
				value := a.Have(
					"Adding the remainder image gives the required value",
					"Q.mul(«liftSum», f(«rest»)) = f(w)",
					By(
						prefixes.At(L),
						reconstruct,
						mapped,
						tail,
						additive.At(a.TermAs[Fun[Nat, Complex]]("«sum»(L)"), rest),
						nat_order.LessEqRefl))

				admissible := a.Have(
					"The lift images form an admissible first list",
					"∀j:num. j < L ⇒ «liftImages»(j) ∈ A(j).carrier",
					BySets(lifts, levels, nat_order.LessEqOfLessThan))
				parts := a.Conjuncts(
					a.Unfolded(coding, RawSlotCodingDef),
					"The coding group is abelian",
					"The coding group is finite",
					"Each factor is finite and abelian",
					"The lift projections are additive",
					"The remainder projections are additive",
					"Every admissible pair of lists has a unique code")
				factors, encode := parts[2], parts[5]
				endpoint := a.Have(
					"The remainder image belongs to the last factor",
					"f(«rest») ∈ A(L).carrier",
					By(
						levels.At(L),
						remainder,
						nat_order.LessEqRefl.At(L),
						set_image.FunInImage.At(f, a.TermAs[Set[Fun[Nat, Complex]]]("«ideal»(L)"), rest)))
				padding := a.Have(
					"Fill the earlier remainder slots with the common identity",
					"∀j:num. j ≤ L ⇒ «remainders»(j) ∈ A(j).carrier",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						through := b.Assume()
						b.Show(
							"Each factor contains its identity and the last factor admits the endpoint",
							By(
								through,
								endpoint,
								factors.At(j),
								levels.At(j),
								abelian_group.GroupOn.At(A.Apply(j)),
								group.OneIn.At(A.Apply(j))))
					}))
				x, code := a.ObtainAs[Nat](
					"Encode the lift images and the padded remainder",
					"∃x:num. "+
						"    x ∈ X.carrier ∧ "+
						"    (∀j:num. j < L ⇒ u((j, 0), x) = «liftImages»(j)) ∧ "+
						"    (∀j:num. j ≤ L ⇒ u((j, 1), x) = «remainders»(j))",
					By(
						encode.At(a.TermAs[Fun[Nat, Nat]]("«liftImages»"), a.TermAs[Fun[Nat, Nat]]("«remainders»")),
						admissible,
						padding))
				a.Take(x)
				lists := a.Conjuncts(
					code,
					"The code lies in X",
					"The first list records the lift images",
					"The second list records the padded remainder")
				inside, first, second := lists[0], lists[1], lists[2]
				last := a.Have(
					"The endpoint contributes the image of the remainder",
					"u((L, 1), x) = f(«rest») ∧ u((L, 1), x) ∈ Q.carrier",
					By(second.At(L), tail, nat_order.LessEqRefl.At(L)))
				earlier := a.Have(
					"At every earlier degree only the lift can contribute",
					"∀j:num. j < L ⇒ u((j, 0), x) ∈ Q.carrier ∧ u((j, 1), x) = Q.one",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						before := b.Have(
							"This degree belongs to the second list and misses its endpoint",
							"j ≤ L ∧ j ≠ L",
							ByArith(below))
						b.Show(
							"Read both lists at this degree",
							By(first.At(j), points.At(j), second.At(j), below, before))
					}))
				split := a.Have(
					"The total splits into the first list sum and the endpoint",
					"σ(x) = Q.mul(«firstSum», u((L, 1), x))",
					By(
						abelian,
						earlier,
						inside,
						last,
						total.At(x),
						At(slotSum, L, Q, a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). u(p, x)"))))
				identified := a.Have(
					"The first list sums to the lift image sum",
					"«firstSum» = «liftSum»",
					ByModuleSum(first))
				result := a.Have(
					"The code recovers the image of w",
					"σ(x) = f(w)",
					By(split, identified, value, last))
				residues := a.Have(
					"The leading projections recover the chosen residues",
					"∀j:num. j < L ⇒ π(j, u((j, 0), x)) = ρ(d(j))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						b.Show(
							"Project the lift of this digit",
							By(leading.At(j, d.Apply(j)), first.At(j), digits.At(j), below))
					}))
				a.Show(
					"The code has the prescribed value, lift residues and final remainder",
					By(residues, first, earlier, result, inside, last))
			})
	}),
})}
