package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// higherDigitsVanish compares a representative at a higher level with
// one for the identity. Their difference lies in the next ideal.
func higherDigitsVanish(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N j:num. " +
			"∀Q Y:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀τ:(num → num). " +
			"∀l x:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"Q.one ∈ «H»(j + 1)",
			"group_homomorphism(Q, Y, τ)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    (τ(f(v)) = τ(f(w)) ⇔ «diff»(v, w) ∈ «I»(j + 1))",
			"j < l",
			"x ∈ «H»(l)",
		},
		Conclusion: "τ(x) = Y.one",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, j *Expr[Nat],
			Q, Y *Expr[GroupOps[Nat]],
			f *Arrow[Fun[Nat, Complex], Nat],
			τ *Arrow[Nat, Nat],
			l, x *Expr[Nat],
			host, unit, hom, kernel, above, member Fact,
		) {
			w, representsUnit := a.ObtainAs[Fun[Nat, Complex]](
				"Represent the identity in the next ideal",
				"∃w:(num → complex). Q.one = f(w) ∧ w ∈ «I»(j + 1)",
				By(
					unit,
					set_basic.InImage.At(f, a.TermAs[Set[Fun[Nat, Complex]]]("«I»(j + 1)"), a.TermAs[Nat]("Q.one"))))
			v, representsX := a.ObtainAs[Fun[Nat, Complex]](
				"Choose a representative at level l",
				"∃v:(num → complex). x = f(v) ∧ v ∈ «I»(l)",
				By(member, set_basic.InImage.At(f, a.TermAs[Set[Fun[Nat, Complex]]]("«I»(l)"), x)))
			next := a.TermAs[Nat]("j + 1")
			inNext := a.Have(
				"The higher level lies in the next ideal",
				"v ∈ «I»(j + 1)",
				ByArith(above, representsX, BatchDigitIdealAntitone.At(E, P, N, next, l, v)))
			vector := a.Have(
				"Every element of this ideal is an integral batch vector",
				"∀u:(num → complex). u ∈ «I»(j + 1) ⇒ u ∈ batch_vectors(E, N)",
				Simp(Fwd(BatchDigitIdealDef)),
				BySets())
			same := a.Have(
				"The difference lies in the next ideal, so the truncated codes agree",
				"τ(f(v)) = τ(f(w))",
				By(
					host,
					inNext,
					representsUnit,
					vector.At(v),
					vector.At(w),
					kernel.At(v, w),
					BatchDigitIdealAdditive.At(E, P, N, next, v, w)))
			a.Show(
				"Truncation preserves the identity",
				By(same, representsX, representsUnit, group_homomorphism.MapOne.Read(hom)))
		})
}

// digitImageProduct uses only the filtration, so it also applies when
// the product reaches the last level and has no leading digit.
func digitImageProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N i j:num. " +
			"∀δ:complex. " +
			"∀f:((num → complex) → num). " +
			"∀β:(num → num → num). " +
			"∀x y:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ «O»",
			"nf_order(E, P, δ) = 1",
			"∀v w:(num → complex). v ∈ «I»(i) ∧ w ∈ «I»(j) ⇒ f(«prod»(v, w)) = β(f(v), f(w))",
			"x ∈ «H»(i)",
			"y ∈ «H»(j)",
		},
		Conclusion: "β(x, y) ∈ «H»(i + j)",
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, i, j *Expr[Nat],
			δ *Expr[Complex],
			f *Arrow[Fun[Nat, Complex], Nat],
			β *Arrow2[Nat, Nat, Nat],
			x, y *Expr[Nat],
			host, integral, order, product, xIn, yIn Fact,
		) {
			v, representsX := a.ObtainAs[Fun[Nat, Complex]](
				"Choose a representative of x at level i",
				"∃v:(num → complex). x = f(v) ∧ v ∈ «I»(i)",
				By(xIn, set_basic.InImage.At(f, a.TermAs[Set[Fun[Nat, Complex]]]("«I»(i)"), x)))
			w, representsY := a.ObtainAs[Fun[Nat, Complex]](
				"Choose a representative of y at level j",
				"∃w:(num → complex). y = f(w) ∧ w ∈ «I»(j)",
				By(yIn, set_basic.InImage.At(f, a.TermAs[Set[Fun[Nat, Complex]]]("«I»(j)"), y)))
			weight := a.Have(
				"The uniformizer has weight N",
				"δ = &0 ∨ &N ≤ &N * real_of_int(nf_order(E, P, δ)) + &0",
				ByArith(order, real_int.OfNumBridge.At(ctx.Nat(1))))
			filtered := a.Have(
				"The product of representatives lies at level i + j",
				"«prod»(v, w) ∈ «I»(i + j)",
				By(
					host,
					integral,
					weight,
					representsX,
					representsY,
					BatchDigitFiltration.At(E, P, N, i, j, δ, v, w)))
			a.Show(
				"Its code is the product of the two given codes",
				By(
					representsX,
					representsY,
					filtered,
					product.At(v, w),
					set_image.FunInImage.At(
						f, a.TermAs[Set[Fun[Nat, Complex]]]("«I»(i + j)"), a.TermAs[Fun[Nat, Complex]]("«prod»(v, w)"))))
		})
}

// residueConvolutions fixes all vector codes before choosing the gates,
// so the output of each gate uses the same code as inputs of twice the length.
func residueConvolutions(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀F:field_on(num).",
		Hypotheses: []string{"finite(F.carrier)"},
		Conclusion: "∃V:(num → group_ops(num)). ∃ψ γ:(num → num → num → num). " +
			"    (∀l:num. vector_coding(F, l, V(l), ψ(l)) ∧ finite(V(l).carrier)) ∧ " +
			"    (∀l:num. «convolution»(F, V, ψ, l, γ(l)))",
	}, func(a *Argument, F field.FieldFact[on.F], finite Fact) {
		each := a.Have(
			"A finite alphabet codes the vectors of each length",
			"∀l:num. ∃X:group_ops(num). ∃χ:(num → num → num). vector_coding(F, l, X, χ) ∧ finite(X.carrier)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				b.Show(
					"Use the finite residue field",
					By(finite, VectorCodingExists.Read(F).At(l)))
			}))
		V, ψ, codes := a.Obtain2As[Fun[Nat, GroupOps[Nat]], Fun3[Nat, Nat, Nat, Nat]](
			"Choose one coding at each length",
			"∃V:(num → group_ops(num)). ∃ψ:(num → num → num → num). ∀l:num. "+
				"    vector_coding(F, l, V(l), ψ(l)) ∧ finite(V(l).carrier)",
			By(each))
		gates := a.Have(
			"Convolution in length l takes values in length 2l",
			"∀l:num. ∃g:(num → num → num). «convolution»(F, V, ψ, l, g)",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				twice := b.TermAs[Nat]("2 * l")
				X, Z := b.TermAs[GroupOps[Nat]]("V(l)"), b.TermAs[GroupOps[Nat]]("V(2 * l)")
				χ, υ := b.TermAs[Op[Nat]]("ψ(l)"), b.TermAs[Op[Nat]]("ψ(2 * l)")
				b.Show(
					"Use the same code on the two input spaces",
					By(codes.At(l), codes.At(twice), VectorConvolutionGate.Read(F).At(l, X, X, Z, χ, χ, υ)))
			}))
		γ, convolution := a.ObtainAs[Fun3[Nat, Nat, Nat, Nat]](
			"Choose a gate for every input length",
			"∃γ:(num → num → num → num). ∀l:num. «convolution»(F, V, ψ, l, γ(l))",
			By(gates))
		a.Take(V)
		a.Take(ψ)
		a.Take(γ)
		a.Show(
			"The chosen convolution gates act on these codes",
			By(codes, convolution))
	})
}

// RawPrimeSlotData constructs the slot data of a finite quotient at a
// prime: the residue field with its reduction, the digit grades and the
// digit truncations through the depth, and the residue codes. Truncation
// is defined on the whole quotient. On the subgroup at level j it factors
// through the leading coefficient at that level. Vector codes over the
// residue field support convolution at each length.
var RawPrimeSlotData = rawPrimeSlotDataThm{family.Add(registry.ProofEntry{
	Name: "RawPrimeSlotData",
	Key:  "prop_7a2b19b8519a3f58",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N m:num. " +
			"∀δ:complex. " +
			"∀Q:group_ops(num). " +
			"∀f:((num → complex) → num). " +
			"∀β:(num → num → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ «O»",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"Q.carrier = image(f, batch_vectors(E, N))",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ∧ f(v) = f(w) ⇒ «diff»(v, w) ∈ «I»(m)",
			"«addition»(Q, f)",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«prod»(v, w)) = β(f(v), f(w))",
		},
		Conclusion: "∃F:field_ops(num). " +
			"∃ρ:(complex → num). " +
			"∃A Y:(num → group_ops(num)). " +
			"∃π τ ι:(num → num → num). " +
			"∃V:(num → group_ops(num)). " +
			"∃ψ γ:(num → num → num → num). " +
			"    field_on(F) ∧ " +
			"    finite(F.carrier) ∧ " +
			"    card(F.carrier) = number_ideal_norm(field_ring(E), P) ∧ " +
			"    image(ρ, «O») = F.carrier ∧ " +
			"    (∀c d:complex. c ∈ «O» ∧ d ∈ «O» ⇒ (ρ(c) = ρ(d) ⇔ c - d ∈ P)) ∧ " +
			"    digit_grades(m, E, P, N, f, Q, β, A, F, π) ∧ " +
			"    digit_truncations(m, E, N, δ, f, Q, F, ρ, A, Y, π, τ, ι) ∧ " +
			"    residue_codes(F, V, ψ, γ)",
		Abbrev: Abbrev{
			{Name: "I", Text: "λk:num. batch_digit_ideal(E, P, N, k)"},
			{Name: "H", Text: "λk:num. image(f, «I»(k))"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "O", Text: "nf_integers(E).carrier"},
			{Name: "prod", Text: "λu v:(num → complex). batch_product(N, δ, u, v)"},
			{Name: "G", Text: "λk:num. restrict_group(Q, «H»(k))"},
			{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
				"    COND(i = rem(j, N), c * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "K", Text: "λD:field_ops(num). additive_group(field_ring(D))"},
			{Name: "addition", Text: "λZ:group_ops(num). λh:((num → complex) → num). ∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ " +
				"    h(λi:num. v(i) + w(i)) = Z.mul(h(v), h(w))"},
			{Name: "leading", Text: "λj:num. λp:(num → num). ∀v:(num → complex). ∀c:complex. " +
				"    v ∈ «I»(j) ∧ c ∈ «O» ∧ «diff»(v, «lift»(j, c)) ∈ «I»(j + 1) ⇒ p(f(v)) = ρ(c)"},
			{Name: "layer", Text: "λj:num. λZ:group_ops(num). λt e p:(num → num). " +
				"    abelian_group_on(Z) ∧ " +
				"    finite(Z.carrier) ∧ " +
				"    group_homomorphism(Q, Z, t) ∧ " +
				"    group_homomorphism(«G»(j), «K»(F), p) ∧ " +
				"    injective_on(F.carrier, e) ∧ " +
				"    (∀x:num. x ∈ «H»(j) ⇒ t(x) = e(p(x))) ∧ " +
				"    (∀l x:num. j < l ∧ x ∈ «H»(l) ⇒ t(x) = Z.one) ∧ " +
				"    (∀c:complex. c ∈ «O» ⇒ p(f(«lift»(j, c))) = ρ(c)) ∧ " +
				"    «leading»(j, p)"},
			{Name: "convolution", Text: "λD:field_ops(num). " +
				"λW:(num → group_ops(num)). " +
				"λχ:(num → num → num → num). " +
				"λl:num. " +
				"λg:(num → num → num). " +
				"    gate_biadditive(W(l), W(l), W(2 * l), g) ∧ " +
				"    (∀x y:num. " +
				"        x ∈ W(l).carrier ∧ y ∈ W(l).carrier ⇒ " +
				"        g(x, y) ∈ W(2 * l).carrier ∧ " +
				"        χ(2 * l, g(x, y)) = field_convolution(D, l, χ(l, x), χ(l, y)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			vanish := higherDigitsVanish(ctx)
			filtered := digitImageProduct(ctx)
			convolutions := residueConvolutions(ctx)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					N, m *Expr[Nat],
					δ *Expr[Complex],
					Q *Expr[GroupOps[Nat]],
					f *Arrow[Fun[Nat, Complex], Nat],
					β *Arrow2[Nat, Nat, Nat],
					host, prime, width, integral, nonzero, order Fact,
					abelian, finite, rangeQ, separated, additive, multiplicative Fact,
				) {
					F, ρ, residue := a.Unpack2As[FieldOps[Nat], Fun[Complex, Nat]](
						GroupPremises(host, prime, number_field_places.ResidueFieldCoding.At(E, P)), "F", "ρ")
					laws := a.Conjuncts(
						residue,
						"The residues form a field",
						"The residue field is finite",
						"The size is the ideal norm",
						"Every residue has an integral lift",
						"Reduction detects congruence and preserves addition and multiplication")
					fieldF, finiteF, rangeF, reduction := laws[0], laws[1], laws[3], laws[4]
					K := a.TermAs[GroupOps[Nat]]("«K»(F)")
					groupK := abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(field.RingOn.Read(fieldF)))
					residues := a.Have(
						"View reduction as an additive quotient with kernel P",
						"image(ρ, «O») = «K»(F).carrier ∧ "+
							"(∀c d:complex. c ∈ «O» ∧ d ∈ «O» ⇒ (ρ(c) = ρ(d) ⇔ c - d ∈ P) ∧ ρ(c + d) = «K»(F).mul(ρ(c), ρ(d)))",
						By(rangeF, reduction))
					intoQ := a.Have(
						"Every integral vector maps into Q",
						"image(f, batch_vectors(E, N)) ⊆ Q.carrier",
						BySets(rangeQ))
					subgroups := a.Have(
						"Each digit ideal gives a finite abelian subgroup of Q",
						"∀j:num. "+
							"    subgroup(Q, «H»(j)) ∧ "+
							"    abelian_group_on(«G»(j)) ∧ "+
							"    finite(«G»(j).carrier) ∧ "+
							"    group_homomorphism(«G»(j), Q, λz:num. z)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Show(
								"Restrict Q to the image of the ideal",
								By(host, abelian, finite, intoQ, additive, BatchDigitSubgroup.At(E, P, N, j, Q, f)))
						}))

					each := a.Have(
						"At each digit, truncate the quotient and read the leading coefficient",
						"∀j:num. j < m ⇒ ∃Y:group_ops(num). ∃τ ι π:(num → num). «layer»(j, Y, τ, ι, π)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							below := b.Assume()
							Y, τ, ι, π, maps := b.Unpack4As[GroupOps[Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]](
								GroupPremises(
									host,
									prime,
									width,
									below,
									integral,
									nonzero,
									order,
									abelian,
									finite,
									rangeQ,
									separated,
									additive,
									groupK,
									residues,
									BatchDigitLayerMaps.At(E, P, N, m, j, δ, Q, K, f, ρ)), "Y", "τ", "ι", "π")
							data := b.Conjuncts(
								maps,
								"The short quotient is abelian",
								"The short quotient is finite",
								"Truncation is a homomorphism",
								"Truncation is onto",
								"Truncated codes agree exactly modulo the next ideal",
								"The residue embedding is a homomorphism",
								"The residue embedding is injective",
								"The leading coefficient is additive",
								"On this level truncation factors through the leading coefficient",
								"A representative congruent to a lift has the corresponding residue")
							shortAbelian, shortFinite, hom := data[0], data[1], data[2]
							kernel, embeddingInjective := data[4], data[6]
							leadingAdditive, factorization, leading := data[7], data[8], data[9]
							next := b.TermAs[Nat]("j + 1")
							unit := b.Have(
								"The next image contains the identity",
								"Q.one ∈ «H»(j + 1)",
								By(subgroups.At(next), group.SubgroupOne.At(Q, b.TermAs[Set[Nat]]("«H»(j + 1)"))))
							trivial := b.Have(
								"Truncation kills every higher level",
								"∀l x:num. j < l ∧ x ∈ «H»(l) ⇒ τ(x) = Y.one",
								Derive(func(d *Argument) {
									l := d.FixAs[Nat]("l")
									x := d.FixAs[Nat]("x")
									higher := d.Assume()
									d.Show(
										"Compare x with the identity modulo the next ideal",
										By(host, unit, hom, kernel, higher, At(vanish, E, P, N, j, Q, Y, f, τ, l, x)))
								}))
							lifted := b.Have(
								"A monomial lift reads back as its coefficient modulo P",
								"∀c:complex. c ∈ «O» ⇒ π(f(«lift»(j, c))) = ρ(c)",
								Derive(func(d *Argument) {
									c := d.FixAs[Complex]("c")
									coefficient := d.Assume()
									t, s := d.TermAs[Nat]("div(j, N)"), d.TermAs[Nat]("rem(j, N)")
									lift := d.TermAs[Fun[Nat, Complex]]("«lift»(j, c)")
									atLevel := d.Have(
										"The lift lies in the ideal at level j",
										"«lift»(j, c) ∈ «I»(j)",
										By(
											host,
											prime,
											width,
											integral,
											nonzero,
											order,
											coefficient,
											nat_div_mod.Division.At(j, N),
											BatchDigitLift.At(E, P, N, t, s, j, δ, c)))
									vector := d.Have(
										"The lift is an integral vector",
										"«lift»(j, c) ∈ batch_vectors(E, N)",
										BySets(atLevel, BatchDigitIdealDef.At(E, P, N, j)))
									d.Show(
										"The lift agrees with itself modulo the next ideal",
										By(coefficient, atLevel, vector, kernel.At(lift, lift), leading.At(lift, c)))
								}))
							b.Take(Y)
							b.Take(τ)
							b.Take(ι)
							b.Take(π)
							b.Show(
								"The factorization, vanishing and lift laws hold for the same maps",
								By(
									shortAbelian,
									shortFinite,
									hom,
									leadingAdditive,
									embeddingInjective,
									factorization,
									trivial,
									lifted,
									leading))
						}))
					Y, τ, ι, π, layers := a.Obtain4As[Fun[Nat, GroupOps[Nat]], Op[Nat], Op[Nat], Op[Nat]](
						"Choose these maps simultaneously on all levels below m",
						"∃Y:(num → group_ops(num)). ∃τ ι π:(num → num → num). ∀j:num. "+
							"    j < m ⇒ «layer»(j, Y(j), τ(j), ι(j), π(j))",
						By(each))

					product := a.Have(
						"The quotient product acts on representatives in any two ideals",
						"∀i j:num. ∀v w:(num → complex). v ∈ «I»(i) ∧ w ∈ «I»(j) ⇒ f(«prod»(v, w)) = β(f(v), f(w))",
						Simp(Fwd(BatchDigitIdealDef)),
						BySets(multiplicative))
					closed := a.Have(
						"Multiplication respects the filtration even at its last level",
						"∀i j x y:num. x ∈ «H»(i) ∧ y ∈ «H»(j) ⇒ β(x, y) ∈ «H»(i + j)",
						Derive(func(b *Argument) {
							i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
							x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
							pair := b.Assume()
							b.Show(
								"Multiply representatives before passing to the image",
								By(host, integral, order, product.At(i, j), pair, At(filtered, E, P, N, i, j, δ, f, β, x, y)))
						}))
					graded := a.Have(
						"Below the last level the leading coefficients multiply",
						"∀i j x y:num. i + j < m ∧ x ∈ «H»(i) ∧ y ∈ «H»(j) ⇒ π(i + j, β(x, y)) = F.mul(π(i, x), π(j, y))",
						Derive(func(b *Argument) {
							i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
							x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
							pair := b.Assume()
							three := b.Have(
								"Both factors and their product have a leading coefficient",
								"∀k:num. k = i ∨ k = j ∨ k = i + j ⇒ «leading»(k, π(k))",
								Derive(func(d *Argument) {
									k := d.FixAs[Nat]("k")
									index := d.Assume()
									below := d.Have(
										"The sum bounds all three indices",
										"k < m",
										ByArith(pair, index))
									d.Show(
										"Use the projection at this digit",
										By(below, layers.At(k)))
								}))
							b.Show(
								"Multiply the monomial representatives and reduce the coefficient",
								By(
									host,
									prime,
									width,
									integral,
									nonzero,
									order,
									reduction,
									product.At(i, j),
									three,
									pair,
									BatchDigitLeadingProduct.At(E, P, N, i, j, δ, F, ρ, f, β, π, x, y)))
						}))
					V, ψ, γ, codes := a.Unpack3As[Fun[Nat, GroupOps[Nat]], Fun3[Nat, Nat, Nat, Nat], Fun3[Nat, Nat, Nat, Nat]](
						GroupPremises(fieldF, finiteF, At(convolutions, F)), "V", "ψ", "γ")
					a.Take(F)
					a.Take(ρ)
					a.Take(a.TermAs[Fun[Nat, GroupOps[Nat]]]("«G»"))
					a.Take(Y)
					a.Take(π)
					a.Take(τ)
					a.Take(ι)
					a.Take(V)
					a.Take(ψ)
					a.Take(γ)
					a.Show(
						"Use the restricted groups with the chosen projections and residue convolutions",
						Simp(Fwd(DigitGradesDef), Fwd(DigitTruncationsDef), Fwd(ResidueCodesDef)),
						By(residue, subgroups, closed, graded, layers, codes))
				})
		}),
})}
