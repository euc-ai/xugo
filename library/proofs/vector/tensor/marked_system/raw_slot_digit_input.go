package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotDigitInput encodes each leaf letter by its lifted digits and
// terminal remainder. The sum and residue vector recover the prescribed
// readings. Each lift uses just its own digit, and the terminal remainder
// is read at a depth reached by every digit in the sector.
var RawSlotDigitInput = rawSlotDigitInputThm{family.Add(registry.ProofEntry{
	Name: "RawSlotDigitInput",
	Key:  "prop_7085388f03bcc77",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N L:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀Q:group_ops(num). " +
			"∀A₁:(num → group_ops(num)). " +
			"∀ρ:(complex → num). " +
			"∀π:(num → num → num). " +
			"∀X:group_ops(num). " +
			"∀u:(prod(num, num) → num → num). " +
			"∀σ φ:(num → num). " +
			"∀F:field_ops(num). " +
			"∀V:group_ops(num). " +
			"∀ψ:(num → num → num). " +
			"∀B:set(num). " +
			"∀w:(num → num → complex). " +
			"∀e:(num → complex). " +
			"∀v:(num → num → num). " +
			"∀m:num. " +
			"∀R:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀t:(num → real). " +
			"∀J:prod(real, real). " +
			"∀M:real. " +
			"∀ι:(num → num). " +
			"∀a:((num → num) → num). " +
			"∀y:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fresh_inputs(m, R, I, t, M)",
			"0 < L",
			"fst(J) < snd(J)",
			"leaf_letters(L, m, R, I, t, J, ι, B, v, a, V, ψ, y)",
			"digit_quotient(E, P, N, δ, Q, f)",
			"digit_layers(L, E, P, N, δ, f, Q, A₁, π, ρ)",
			"slot_group(L, Q, A₁, π, V, ψ, X, u, σ, φ)",
			"field_on(F)",
			"vector_coding(F, L, V, ψ)",
			"finite(V.carrier)",
			"letter_digits(L, E, P, N, δ, ρ, B, w, e, v)",
		},
		Conclusion: "∃g:(num → num). " +
			"    (∀i:D. ∀x:(num → num). " +
			"        x ∈ «words» ⇒ g(a(x)) ∈ X.carrier ∧ σ(g(a(x))) = «batch»(x) ∧ φ(g(a(x))) = y(i, x)) ∧ " +
			"    probe_limit_supplied(U, K, ν, p, «base», «tapped»(Q, &0), λi:D. «batch») ∧ " +
			"    probe_limit_supplied(U, K, ν, p, «base», «tapped»(V, &0), y) ∧ " +
			"    (∀z:real. " +
			"        probe_limit_tempered(U, K, ν, p, «placed»(z), λi:D. X, J, «code»(g)) ∧ " +
			"        probe_limit_supplied(U, K, ν, p, «placed»(z), «tapped»(X, -|z|), «code»(g)) ∧ " +
			"        (∀s:prod(num, num). " +
			"            s ∈ slot_positions(L) ⇒ " +
			"            probe_limit_supplied(U, " +
			"                K, " +
			"                ν, " +
			"                p, " +
			"                «placed»(z), " +
			"                «tapped»(Q, «depth»(z, s)), " +
			"                «read»(g, s))))",
		Abbrev: Abbrev{
			{Name: "depth", Text: "λz:real. λs:prod(num, num). " +
				"    (COND(snd(s) = 0, &0, COND(z < &0, &1, &1 / M)) - &fst(s) / &L) * z - &0 * |z|"},
			{Name: "letters", Text: "λj:num. R(j).carrier"},
			{Name: "base", Text: "λi:D. fresh_context(K(i), m, «letters», I)"},
			{Name: "rates", Text: "∀j:num. j < m ⇒ &0 ≤ t(j) ∧ t(j) ≤ &1 - &1 / M"},
			{Name: "locations", Text: "∀j:num. j < L ⇒ ι(j) < m ∧ I(ι(j)) = J ∧ t(ι(j)) = &j / &L"},
			{Name: "uniform", Text: "λx x₁:(num → num). ∀j:num. j < m ∧ I(j) = J ⇒ x(j) = x₁(j)"},
			{Name: "agree", Text: "λz h:real. λx x₁:(num → num). ∀j:num. " +
				"    j < m ∧ I(j) = J ∧ h ≤ -t(j) * z ⇒ x(j) = x₁(j)"},
			{Name: "words", Text: "indexed_functions({j:num | j < m}, λj:num. 0, «letters»)"},
			{Name: "tapped", Text: "λY:group_ops(num). λh:real. λi:D. probe_tap(K(i), Y, J, depth_site(h))"},
			{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
				"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "digits", Text: "λb j:num. e(v(b, j))"},
			{Name: "residual", Text: "λb i:num. " +
				"    w(b, i) - module_sum(complex_add, &0, {j:num | j < L}, λj:num. «lift»(j, «digits»(b, j), i))"},
			{Name: "batch", Text: "λx:(num → num). f(w(a(x)))"},
			{Name: "placed", Text: "λz:real. λi:D. cone_place(«base»(i), λj:num. depth_site(-t(j) * z))"},
			{Name: "encodes", Text: "λb q:num. " +
				"    q ∈ X.carrier ∧ " +
				"    σ(q) = f(w(b)) ∧ " +
				"    (∀j:num. " +
				"        j < L ⇒ " +
				"        u((j, 0), q) = f(«lift»(j, «digits»(b, j))) ∧ " +
				"        π(j, u((j, 0), q)) = ρ(«digits»(b, j)) ∧ " +
				"        u((j, 1), q) = Q.one) ∧ " +
				"    u((L, 1), q) = f(«residual»(b))"},
			{Name: "code", Text: "λg:(num → num). λi:D. λx:(num → num). g(a(x))"},
			{Name: "read", Text: "λg:(num → num). λs:prod(num, num). λi:D. λx:(num → num). u(s, g(a(x)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			depthBounds := ctx.Lemma(Statement{
				Binders: "∀L:num. ∀M z t:real.",
				Hypotheses: []string{
					"0 < L",
					"&1 ≤ M",
					"&0 ≤ t",
					"t ≤ &1 - &1 / M",
				},
				Conclusion: "-|z| ≤ -t * z ∧ «depth»(z, (L, 1)) ≤ -t * z",
			},
				func(a *Argument, L *Expr[Nat], M, z, t *Expr[Real], length, scale, lower, upper Fact) {
					a.Do(Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
					a.Cases(a.TermAs[Bool]("z < &0"))
					a.When(
						"For a negative slope the terminal depth is zero",
						func(b *Argument, negative Fact) {
							b.Show(
								"Every rate is nonnegative",
								ByArith(negative, length, scale, lower, upper))
						})
					a.Otherwise(
						"For a nonnegative slope the terminal gain is one over M",
						func(b *Argument, nonnegative Fact) {
							b.Show(
								"Apply the common upper bound on the rates",
								ByArith(nonnegative, length, scale, lower, upper))
						})
				})

			slotTags := ctx.Lemma(Statement{
				Binders: "∀L:num. ∀s:prod(num, num).",
				Hypotheses: []string{
					"s ∈ slot_positions(L)",
				},
				Conclusion: "fst(s) < L ∧ s = (fst(s), 0) ∨ (fst(s) ≤ L ∧ s = (fst(s), 1))",
			},
				func(a *Argument, L *Expr[Nat], s *Expr[Prod[Nat, Nat]], active Fact) {
					tags := a.Have(
						"The first list stops before L and the second includes L",
						"∀i k:num. (i, k) ∈ slot_positions(L) ⇔ i < L ∧ k = 0 ∨ i ≤ L ∧ k = 1",
						Simp(Fwd(SlotPositionsDef)),
						BySets(pairs.PairEq))
					a.Show(
						"Read the degree and tag of the given slot",
						By(
							Normalized,
							active,
							tags.At(a.TermAs[Nat]("fst(s)"), a.TermAs[Nat]("snd(s)")),
							pairs.PairEta.At(s)))
				})

			slotValue := ctx.Lemma(Statement{
				Binders: "∀L:num. " +
					"∀A₁:(num → group_ops(num)). " +
					"∀Q X:group_ops(num). " +
					"∀u:(prod(num, num) → num → num). " +
					"∀s:prod(num, num). " +
					"∀b:num.",
				Hypotheses: []string{
					"raw_slot_coding(L, A₁, X, λx:num. λi:num. u((i, 0), x), λx:num. λi:num. u((i, 1), x))",
					"∀j:num. j ≤ L ⇒ A₁(j).carrier ⊆ Q.carrier",
					"s ∈ slot_positions(L)",
					"b ∈ X.carrier",
				},
				Conclusion: "u(s, b) ∈ Q.carrier",
			},
				func(
					a *Argument,
					L *Expr[Nat],
					A1 *Arrow[Nat, GroupOps[Nat]],
					Q, X *Expr[GroupOps[Nat]],
					u *Arrow2[Prod[Nat, Nat], Nat, Nat],
					s *Expr[Prod[Nat, Nat]],
					b *Expr[Nat],
					coding, inclusion, active, member Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(coding, RawSlotCodingDef),
						"Slot tuples form an abelian group",
						"The group is finite",
						"The layers are finite abelian groups",
						"Lifts project to their layers",
						"Remainders project to their layers",
						"The projections determine a unique tuple")
					j := a.TermAs[Nat]("fst(s)")
					tags := a.Have(
						"A slot belongs to one of the two lists",
						"fst(s) < L ∧ s = (fst(s), 0) ∨ fst(s) ≤ L ∧ s = (fst(s), 1)",
						By(active, At(slotTags, L, s)))
					layer := a.Have(
						"Both projections take values in the layer of the indicated degree",
						"fst(s) ≤ L ∧ u(s, b) ∈ A₁(fst(s)).carrier",
						By(
							Normalized,
							tags,
							member,
							laws[3].At(j),
							laws[4].At(j),
							group_homomorphism.MapIn.At(X, A1.Apply(j), a.TermAs[Fun[Nat, Nat]]("u((fst(s), 0))"), b),
							group_homomorphism.MapIn.At(X, A1.Apply(j), a.TermAs[Fun[Nat, Nat]]("u((fst(s), 1))"), b),
							nat_order.LessEqOfLessThan.At(j, L)))
					a.Show(
						"The layer lies in Q",
						BySets(layer, inclusion.At(j)))
				})

			zeroPlacement := ctx.Lemma("∀K:(D → field_ops(A)). "+
				"∀m:num. "+
				"∀R:(num → group_ops(num)). "+
				"∀I:(num → prod(real, real)). "+
				"    (λi:D. cone_place(«base»(i), λj:num. depth_site(&0))) = «base»",
				func(
					a *Argument,
					K *Arrow[D, FieldOps[A]],
					m *Expr[Nat],
					R *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
				) {
					a.Show(
						"At depth zero the sites are the original zero functions",
						Simp(
							Fwd(cone_context.ConePlaceDef),
							Fwd(convolution_window.FreshContextDef),
							Fwd(plane_sector.DepthSiteDef)),
						Basic())
				})

			slotLocality := ctx.Lemma(Statement{
				Binders: "∀L m:num. " +
					"∀M z:real. " +
					"∀I:(num → prod(real, real)). " +
					"∀t:(num → real). " +
					"∀J:prod(real, real). " +
					"∀ι:(num → num). " +
					"∀s:prod(num, num). " +
					"∀x x₁:(num → num). " +
					"∀u:(prod(num, num) → num → num). " +
					"∀b c:num.",
				Hypotheses: []string{
					"0 < L",
					"&1 ≤ M",
					"«rates»",
					"«locations»",
					"s ∈ slot_positions(L)",
					"«uniform»(x, x₁) ⇒ b = c",
					"∀j:num. j < L ∧ x(ι(j)) = x₁(ι(j)) ⇒ u((j, 0), b) = u((j, 0), c)",
					"∀j:num. j < L ⇒ u((j, 1), b) = u((j, 1), c)",
					"«agree»(z, «depth»(z, s), x, x₁)",
				},
				Conclusion: "u(s, b) = u(s, c)",
			},
				func(
					a *Argument,
					L, m *Expr[Nat],
					M, z *Expr[Real],
					I *Arrow[Nat, Prod[Real, Real]],
					t *Arrow[Nat, Real],
					J *Expr[Prod[Real, Real]],
					ι *Arrow[Nat, Nat],
					s *Expr[Prod[Nat, Nat]],
					x, x1 *Arrow[Nat, Nat],
					u *Arrow2[Prod[Nat, Nat], Nat, Nat],
					b, c *Expr[Nat],
					length, scale, rates, locations, active, whole, lifts, remainder, agree Fact,
				) {
					j := a.TermAs[Nat]("fst(s)")
					second := a.Unless(
						a.TermAs[Bool]("fst(s) < L ∧ s = (fst(s), 0)"),
						"A lift reads just its own digit",
						Given(func(d *Argument, first Fact) {
							depth := d.Have(
								"The requested depth is exactly the placement of this digit",
								"«depth»(z, s) = -t(ι(fst(s))) * z",
								ByArith(first, locations.At(j), pairs.Snd.At(j, ctx.Nat(0))))
							d.Show(
								"Agreement at the selected coordinate suffices",
								ByArith(first, depth, locations.At(j), agree.At(ι.Apply(j)), lifts.At(j)))
						}))
					early := a.Unless(
						a.TermAs[Bool]("s = (L, 1)"),
						"The last remainder can use the whole sector",
						Given(func(d *Argument, last Fact) {
							same := d.Have(
								"Every digit of the sector reaches the terminal depth",
								"«uniform»(x, x₁)",
								Derive(func(f *Argument) {
									k := f.FixAs[Nat]("k")
									f.Show(
										"Apply the common depth bounds to this rate",
										By(f.Assume(), last, agree.At(k), length, scale, rates.At(k), At(depthBounds, L, M, z, t.Apply(k))))
								}))
							d.Show(
								"The full codes agree",
								By(same, whole))
						}))
					a.Show(
						"All earlier remainders are constant",
						By(early, second, active, remainder.At(j), At(slotTags, L, s), nat_order.LessEqSplit.At(j, L)))
				})

			freshTap := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀m:num. " +
					"∀R:(num → group_ops(num)). " +
					"∀I:(num → prod(real, real)). " +
					"∀Y:group_ops(num). " +
					"∀J:prod(real, real). " +
					"∀g:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"∀j:num. j < m ⇒ abelian_group_on(R(j)) ∧ finite(«letters»(j)) ∧ fst(I(j)) < snd(I(j))",
					"fst(J) < snd(J)",
					"abelian_group_on(Y)",
					"finite(Y.carrier)",
					"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ g(i, x) ∈ Y.carrier",
					"∀i:D. ∀x x₁:(num → num). x ∈ «words» ∧ x₁ ∈ «words» ∧ «uniform»(x, x₁) ⇒ g(i, x) = g(i, x₁)",
				},
				Conclusion: "probe_limit_supplied(U, K, ν, p, «base», «tapped»(Y, &0), g)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					m *Expr[Nat],
					R *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					Y *Expr[GroupOps[Nat]],
					J *Expr[Prod[Real, Real]],
					g *Arrow2[D, Fun[Nat, Nat], Nat],
					system, inputs, width, abelian, finite, values, determined Fact,
				) {
					a.Show(
						"Place every input at zero and read the whole sector",
						By(
							system,
							inputs,
							width,
							abelian,
							finite,
							values,
							determined,
							At(zeroPlacement, K, m, R, I),
							FreshPlacedFunctionTap.At(
								U, K, ν, p, m, R, I, a.TermAs[Fun[Nat, Real]]("λj:num. &0"), Y, J, a.TermAs[Real]("&0"), g)))
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					N, L *Expr[Nat],
					δ *Expr[Complex],
					f *Arrow[Fun[Nat, Complex], Nat],
					Q *Expr[GroupOps[Nat]],
					A1 *Arrow[Nat, GroupOps[Nat]],
					ρ *Arrow[Complex, Nat],
					π *Arrow2[Nat, Nat, Nat],
					X *Expr[GroupOps[Nat]],
					u *Arrow2[Prod[Nat, Nat], Nat, Nat],
					σ, φ *Arrow[Nat, Nat],
					F *Expr[FieldOps[Nat]],
					V *Expr[GroupOps[Nat]],
					ψ *Arrow2[Nat, Nat, Nat],
					B *Expr[Set[Nat]],
					w *Arrow2[Nat, Nat, Complex],
					e *Arrow[Nat, Complex],
					v *Arrow2[Nat, Nat, Nat],
					m *Expr[Nat],
					R *Arrow[Nat, GroupOps[Nat]],
					I *Arrow[Nat, Prod[Real, Real]],
					t *Arrow[Nat, Real],
					J *Expr[Prod[Real, Real]],
					M *Expr[Real],
					ι *Arrow[Nat, Nat],
					a *Arrow[Fun[Nat, Nat], Nat],
					y *Arrow2[D, Fun[Nat, Nat], Nat],
					system, fresh, length, width, leaf, quotient, layered, slotted Fact,
					field, vectors, finiteV, lettered Fact,
				) {
					inputData := arg.Conjuncts(
						arg.Unfolded(fresh, FreshInputsDef),
						"The rate bound is at least one",
						"Every input has a finite abelian group on a nondegenerate sector",
						"Every rate lies between zero and one less the reciprocal of the bound")
					scale, inputs, rates := inputData[0], inputData[1], inputData[2]
					leafData := arg.Conjuncts(
						arg.Unfolded(leaf, LeafLettersDef),
						"Each digit is read at an input of the sector at its own rate",
						"A word has a letter whose digits it carries",
						"The letter depends only on the inputs of the sector",
						"The label lies in the vector group with the digits for coordinates")
					locations, letters, sector, outputs := leafData[0], leafData[1], leafData[2], leafData[3]
					quotientData := arg.Conjuncts(
						arg.Unfolded(quotient, DigitQuotientDef),
						"The base field is a host",
						"The place is a prime of it",
						"The batch length is positive",
						"The shift is integral",
						"The shift is nonzero",
						"The shift has order one at the prime",
						"The quotient is abelian",
						"The quotient is finite",
						"The quotient is the image of the batch vectors",
						"The quotient map is additive")
					host, prime, size, integral, nonzero, order :=
						quotientData[0], quotientData[1], quotientData[2], quotientData[3], quotientData[4], quotientData[5]
					abelianQ, finiteQ, image, additive :=
						quotientData[6], quotientData[7], quotientData[8], quotientData[9]
					layerData := arg.Conjuncts(
						arg.Unfolded(layered, DigitLayersDef),
						"Each layer is the image of its digit ideal with the identity of the quotient",
						"The leading coefficient of a lift is the residue of its coefficient")
					layers, residues := layerData[0], layerData[1]
					slotData := arg.Conjuncts(
						arg.Unfolded(slotted, SlotGroupDef),
						"The slot projections code the group freely",
						"The total is the product of all the slots",
						"The slot group is abelian",
						"The slot group is finite",
						"The vector map is additive",
						"The vector coordinates read the leading coefficients of the lifted slots")
					coding, total, abelianX, finiteX, projection, decode :=
						slotData[0], slotData[1], slotData[2], slotData[3], slotData[4], slotData[5]
					letterData := arg.Conjuncts(
						arg.Unfolded(lettered, LetterDigitsDef),
						"Every letter carries a batch vector",
						"The digits of a letter are lifted residues and its remainder lies in the last ideal")
					batches, digits := letterData[0], letterData[1]
					each := arg.Have(
						"Encode each letter by its lifted digits and the final residual",
						"∀b:num. b ∈ B ⇒ ∃q:num. «encodes»(b, q)",
						Derive(func(d *Argument) {
							b := d.FixAs[Nat]("b")
							member := d.Assume()
							expansion := d.Have(
								"The lifts are integral and their error lies in the last ideal",
								"(∀j:num. j < L ⇒ «digits»(b, j) ∈ nf_integers(E).carrier) ∧ "+
									"«residual»(b) ∈ batch_digit_ideal(E, P, N, L)",
								By(member, digits.At(b)))
							d.Show(
								"Put the error in the terminal slot",
								By(
									host,
									prime,
									size,
									integral,
									nonzero,
									order,
									abelianQ,
									image,
									additive,
									layers,
									residues,
									coding,
									total,
									expansion,
									RawSlotLeafValue.At(
										E,
										P,
										N,
										L,
										δ,
										f,
										Q,
										A1,
										ρ,
										π,
										X,
										u,
										σ,
										d.TermAs[Fun[Nat, Complex]]("w(b)"),
										d.TermAs[Fun[Nat, Complex]]("«digits»(b)"))))
						}))
					g, encoded := arg.ObtainAs[Fun[Nat, Nat]](
						"Choose one code for each letter",
						"∃g:(num → num). ∀b:num. b ∈ B ⇒ «encodes»(b, g(b))",
						By(each))
					finiteF := arg.Have(
						"The zeroth coordinate maps the finite vector group onto the field",
						"finite(F.carrier)",
						By(
							Normalized,
							vectors,
							length,
							finiteV,
							VectorCodingRange.At(F, L, V, ψ, ctx.Nat(0)),
							finite_set.FiniteImage.At(
								arg.TermAs[Fun[Nat, Nat]]("λb:num. ψ(b, 0)"), arg.TermAs[Set[Nat]]("V.carrier"))))
					separate := arg.Have(
						"The vector group is abelian and its coordinates separate points",
						"abelian_group_on(V) ∧ "+
							"(∀b c:num. b ∈ V.carrier ∧ c ∈ V.carrier ∧ (∀j:num. j < L ⇒ ψ(b, j) = ψ(c, j)) ⇒ b = c)",
						By(field, finiteF, vectors, VectorCodingProjections.At(F, L, V, ψ)))
					readings := arg.Have(
						"The code recovers both the batch and its relabeled residue vector",
						Statement{
							Binders:    "∀i:D. ∀x:(num → num).",
							Hypotheses: []string{"x ∈ «words»"},
							Conclusion: "g(a(x)) ∈ X.carrier ∧ σ(g(a(x))) = «batch»(x) ∧ φ(g(a(x))) = y(i, x)",
						},
						Derive(func(d *Argument) {
							i := d.FixAs[D]("i")
							x := d.FixAs[Fun[Nat, Nat]]("x")
							word := d.Assume()
							letter := a.Apply(x)
							value := d.TermAs[Nat]("g(a(x))")
							coordinates := d.Have(
								"Reducing the lifted digit recovers the prescribed coordinate",
								"∀j:num. j < L ⇒ ψ(φ(g(a(x))), j) = ψ(y(i, x), j)",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									c.Show(
										"The lifted residue and the output both read the digit at ι(j)",
										By(
											word,
											c.Assume(),
											letters.At(x),
											encoded.At(letter),
											decode.At(value, j),
											digits.At(letter),
											outputs.At(i, x)))
								}))
							d.Show(
								"The two vectors belong to V and agree at all coordinates",
								By(
									word,
									letters.At(x),
									encoded.At(letter),
									projection,
									outputs.At(i, x),
									coordinates,
									separate,
									group_homomorphism.MapIn.At(X, V, φ, value)))
						}))
					arg.Take(g)
					arg.Show(
						"Read the same code in the fresh and placed contexts",
						SplitConjAll(
							Case(
								"The pointwise identities hold on every assignment",
								By(readings)),
							Case(
								"Agreement on J fixes the letter and hence its batch",
								Derive(func(d *Argument) {
									values := d.Have(
										"Each batch maps into the quotient",
										"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ «batch»(x) ∈ Q.carrier",
										BySets(letters, batches, image))
									d.Show(
										"Read the batch at zero depth",
										By(
											system,
											inputs,
											width,
											abelianQ,
											finiteQ,
											values,
											sector,
											At(freshTap, U, K, ν, p, m, R, I, Q, J, d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «batch»"))))
								})),
							Case(
								"Agreement on J fixes the same letter, whose code projects to the vector",
								By(
									system,
									inputs,
									width,
									separate,
									finiteV,
									outputs,
									readings,
									sector,
									At(freshTap, U, K, ν, p, m, R, I, V, J, y))),
							Case(
								"Place each digit at its scaled depth",
								Derive(func(d *Argument) {
									z := d.FixAs[Real]("z")
									sites := d.TermAs[Fun[Nat, Real]]("λj:num. -t(j) * z")
									d.Show(
										"Read the tuple and then its individual slots",
										SplitConj(
											Case(
												"The entire tuple is tempered and supplied at the common depth",
												Derive(func(c *Argument) {
													visible := c.Have(
														"Every digit reaches the common depth",
														"∀j:num. j < m ⇒ -|z| ≤ -t(j) * z",
														Derive(func(b *Argument) {
															j := b.FixAs[Nat]("j")
															b.Show(
																"Apply the rate bounds",
																By(length, scale, b.Assume(), rates.At(j), At(depthBounds, L, M, z, t.Apply(j))))
														}))
													valid := c.Have(
														"Each assignment gives a slot tuple",
														"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ g(a(x)) ∈ X.carrier",
														By(readings))
													determined := c.Have(
														"Agreement at the common depth determines the tuple",
														Statement{
															Binders:    "∀i:D. ∀x x₁:(num → num).",
															Hypotheses: []string{"x ∈ «words»", "x₁ ∈ «words»", "«agree»(z, -|z|, x, x₁)"},
															Conclusion: "g(a(x)) = g(a(x₁))",
														},
														Derive(func(b *Argument) {
															b.FixAs[D]("i")
															x := b.FixAs[Fun[Nat, Nat]]("x")
															x1 := b.FixAs[Fun[Nat, Nat]]("x₁")
															agree := b.Assume()
															all := b.Have(
																"The assignments agree throughout J",
																"«uniform»(x, x₁)",
																Derive(func(r *Argument) {
																	j := r.FixAs[Nat]("j")
																	r.Show(
																		"Read this coordinate at the common depth",
																		By(r.Assume(), agree, visible.At(j)))
																}))
															b.Show(
																"The sector determines the letter",
																By(all, sector.At(x, x1), agree))
														}))
													c.Show(
														"Apply the fresh function tap to the chosen code",
														By(
															system,
															inputs,
															width,
															abelianX,
															finiteX,
															valid,
															determined,
															FreshPlacedFunctionTap.At(
																U,
																K,
																ν,
																p,
																m,
																R,
																I,
																sites,
																X,
																J,
																c.TermAs[Real]("-|z|"),
																c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«code»(g)"))))
												})),
											Case(
												"Each slot has its own depth",
												Derive(func(c *Argument) {
													s := c.FixAs[Prod[Nat, Nat]]("s")
													active := c.Assume()
													contained := c.Have(
														"Every ideal maps into the batch quotient",
														"∀j:num. j ≤ L ⇒ A₁(j).carrier ⊆ Q.carrier",
														BySets(layers, image, BatchDigitIdealDef))
													values := c.Have(
														"Every slot value belongs to Q",
														"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ u(s, g(a(x))) ∈ Q.carrier",
														Derive(func(b *Argument) {
															b.FixAs[D]("i")
															x := b.FixAs[Fun[Nat, Nat]]("x")
															b.Show(
																"The coded slot lies in its own layer",
																By(
																	coding,
																	contained,
																	active,
																	b.Assume(),
																	letters.At(x),
																	encoded.At(a.Apply(x)),
																	At(slotValue, L, A1, Q, X, u, s, b.TermAs[Nat]("g(a(x))"))))
														}))
													determined := c.Have(
														"Visible digits determine this slot",
														Statement{
															Binders:    "∀i:D. ∀x x₁:(num → num).",
															Hypotheses: []string{"x ∈ «words»", "x₁ ∈ «words»", "«agree»(z, «depth»(z, s), x, x₁)"},
															Conclusion: "u(s, g(a(x))) = u(s, g(a(x₁)))",
														},
														Derive(func(b *Argument) {
															b.FixAs[D]("i")
															x := b.FixAs[Fun[Nat, Nat]]("x")
															x1 := b.FixAs[Fun[Nat, Nat]]("x₁")
															agree := b.Assume()
															early := b.Have(
																"Equal digits have the same fixed lifts and earlier remainders are identities",
																"(∀j:num. j < L ∧ x(ι(j)) = x₁(ι(j)) ⇒ u((j, 0), g(a(x))) = u((j, 0), g(a(x₁)))) ∧ "+
																	"(∀j:num. j < L ⇒ u((j, 1), g(a(x))) = u((j, 1), g(a(x₁))))",
																By(agree, letters.At(x), letters.At(x1), encoded.At(a.Apply(x)), encoded.At(a.Apply(x1))))
															whole := b.Have(
																"The whole sector determines the code",
																"«uniform»(x, x₁) ⇒ g(a(x)) = g(a(x₁))",
																By(agree, sector.At(x, x1)))
															b.Show(
																"Use the lift, constant or terminal reading according to the tag and degree",
																By(
																	length,
																	scale,
																	rates,
																	locations,
																	active,
																	agree,
																	whole,
																	early,
																	At(
																		slotLocality,
																		L,
																		m,
																		M,
																		z,
																		I,
																		t,
																		J,
																		ι,
																		s,
																		x,
																		x1,
																		u,
																		b.TermAs[Nat]("g(a(x))"),
																		b.TermAs[Nat]("g(a(x₁))"))))
														}))
													c.Show(
														"Tap this slot at its prescribed depth",
														By(
															system,
															inputs,
															width,
															abelianQ,
															finiteQ,
															values,
															determined,
															FreshPlacedFunctionTap.At(
																U,
																K,
																ν,
																p,
																m,
																R,
																I,
																sites,
																Q,
																J,
																c.TermAs[Real]("«depth»(z, s)"),
																c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«read»(g, s)"))))
												}))))
								}))))
				})
		}),
})}
