package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotFieldProjection codes the leading coefficients of the lift slots.
// Each lift fibre consists exactly of lift pairs whose degrees sum to the
// output degree, so their projected products determine the convolution code.
var RawSlotFieldProjection = rawSlotFieldProjectionThm{family.Add(registry.ProofEntry{
	Name: "RawSlotFieldProjection",
	Key:  "prop_ec50d83582ecddff",
	Build: family.Theorem(Statement{
		Binders: "∀L:num. " +
			"∀A:(num → group_ops(num)). " +
			"∀Q Z Y:group_ops(num). " +
			"∀F:field_ops(num). " +
			"∀π ψ:(num → num → num). " +
			"∀r:(prod(num, num) → num → num). " +
			"∀d:(num → prod(prod(num, num), prod(num, num)) → num).",
		Hypotheses: []string{
			"group_on(Z)",
			"vector_coding(F, 2 * L, Y, ψ)",
			"∀m:num. " +
				"    m < 2 * L ⇒ " +
				"    abelian_group_on(A(m)) ∧ " +
				"    A(m).mul = Q.mul ∧ " +
				"    A(m).one = Q.one ∧ " +
				"    group_homomorphism(A(m), «additive», π(m)) ∧ " +
				"    group_homomorphism(Z, A(m), r((m, 0)))",
			"∀z m:num. z ∈ Z.carrier ∧ m < 2 * L ⇒ r((m, 0), z) = module_sum(Q.mul, Q.one, «fibre»(m), d(z))",
		},
		Conclusion: "∃φ:(num → num). " +
			"    group_homomorphism(Z, Y, φ) ∧ " +
			"    (∀z m:num. z ∈ Z.carrier ∧ m < 2 * L ⇒ ψ(φ(z), m) = «coordinate»(m, z)) ∧ " +
			"    (∀z c:num. ∀a b:(num → num). " +
			"        z ∈ Z.carrier ∧ " +
			"        c ∈ Y.carrier ∧ " +
			"        ψ(c) = field_convolution(F, L, a, b) ∧ " +
			"        (∀i j:num. " +
			"            i < L ∧ j < L ⇒ " +
			"            d(z, ((i, 0), (j, 0))) ∈ A(i + j).carrier ∧ " +
			"            π(i + j, d(z, ((i, 0), (j, 0)))) = F.mul(a(i), b(j))) ⇒ " +
			"        φ(z) = c)",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "set_cross(slot_positions(L), slot_positions(L))"},
			{Name: "interval", Text: "λm:num. {i:num | i < L ∧ i ≤ m ∧ m - i < L}"},
			{Name: "split", Text: "λm i:num. ((i, 0), (m - i, 0))"},
			{Name: "fibre", Text: "λm:num. " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs» ∧ «route»(p) = (m, 0)}"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
			{Name: "coordinate", Text: "λm z:num. π(m, r((m, 0), z))"},
		},
	},
		func(
			arg *Argument,
			L *Expr[Nat],
			A *Arrow[Nat, GroupOps[Nat]],
			Q, Z, Y *Expr[GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			π, ψ *Arrow2[Nat, Nat, Nat],
			r *Arrow2[Prod[Nat, Nat], Nat, Nat],
			d *Arrow2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat],
			source, coding, layers, sums Fact,
		) {
			type slot = Prod[Nat, Nat]
			type slotPair = Prod[slot, slot]

			width := arg.TermAs[Nat]("2 * L")
			maps := arg.Have(
				"Reading each lift slot and taking its leading coefficient gives a homomorphism",
				"∀m:num. m < 2 * L ⇒ group_homomorphism(Z, «additive», «coordinate»(m))",
				Derive(func(p *Argument) {
					m := p.FixAs[Nat]()
					active := p.Assume()
					lift := p.TermAs[Fun[Nat, Nat]]("r((m, 0))")
					leading := p.TermAs[Fun[Nat, Nat]]("π(m)")
					p.Show(
						"Compose the two homomorphisms through the degree-m group",
						By(
							active,
							layers.At(m),
							group_homomorphism.ComposeHom.At(
								Z, A.Apply(m), lift, p.TermAs[GroupOps[Nat]]("«additive»"), leading),
							functions.ComposeApply.At(leading, lift)))
				}))
			φ, projection := arg.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(
					coding, source, maps, VectorCodingMap.At(F, width, Z, Y, ψ, arg.TermAs[Op[Nat]]("«coordinate»"))),
				"φ")
			arg.Take(φ)
			arg.Show(
				"The resulting homomorphism recovers a convolution code from the lift pairs",
				SplitConj(
					Case(
						"The coded map has the prescribed coordinates",
						By(projection)),
					Case(
						"Lift products determine the output",
						Derive(func(p *Argument) {
							z := p.FixAs[Nat]()
							c := p.FixAs[Nat]("c")
							a, b := p.FixAs[Fun[Nat, Nat]](), p.FixAs[Fun[Nat, Nat]]()
							input := p.Conjuncts(
								p.Assume(),
								"The input lies in Z",
								"The proposed code lies in Y",
								"The proposed code decodes to the convolution",
								"Each lift pair projects to the product of its coefficients")
							output := p.Conjuncts(
								projection,
								"The coded map is a homomorphism",
								"Each coordinate reads the corresponding lift slot")
							routing := p.Conjuncts(
								RawSlotRouting.At(L),
								"The input slots form a finite set",
								"All pairs land in the output slots",
								"The first degree parametrizes each lift fibre")
							agree := p.Have(
								"The two codes agree in every active coordinate",
								"∀m:num. m < 2 * L ⇒ ψ(φ(z), m) = ψ(c, m)",
								Derive(func(q *Argument) {
									m := q.FixAs[Nat]()
									active := q.Assume()
									layer := q.Conjuncts(
										GroupPremises(active, layers.At(m)),
										"The degree-m group is abelian",
										"It uses the product of Q",
										"It uses the identity of Q",
										"The leading coefficient is additive",
										"The lift projection takes values in the degree-m group")
									fibre := q.Conjuncts(
										routing[2].At(m),
										"Distinct first degrees give distinct lift pairs",
										"Their image exhausts the lift fibre")
									products := q.Have(
										"Each summand belongs to the degree-m group and projects to a coefficient product",
										Statement{
											Binders:    "∀i:num.",
											Hypotheses: []string{"i < L", "i ≤ m", "m - i < L"},
											Conclusion: "d(z, «split»(m, i)) ∈ A(m).carrier ∧ " +
												"π(m, d(z, «split»(m, i))) = F.mul(a(i), b(m - i))",
										},
										Derive(func(t *Argument) {
											i := t.FixAs[Nat]()
											bounds := t.Assume()
											degree := t.Have(
												"The two input degrees add to m",
												"i + (m - i) = m",
												ByArith(bounds))
											t.Show(
												"Read the lift pair with second degree m minus i",
												By(bounds, degree, input[3].At(i, t.TermAs[Nat]("m - i"))))
										}))
									q.Show(
										"Compute the leading coefficient of the lift sum",
										CalcEq(
											Leg(
												q.TermAs[Nat]("π(m, module_sum(A(m).mul, A(m).one, image(«split»(m), «interval»(m)), d(z)))"),
												"Write the lift as the sum of all pairs in its fibre using the common operations",
												By(active, input[0], output[1].At(z, m), sums.At(z, m), fibre[1], layer[1], layer[2])),
											FinalLeg(
												"Project the sum term by term to obtain the convolution coefficient",
												input[2].Rw(),
												By(
													abelian_group.MonoidOn.Read(layer[0]),
													group_homomorphism.MapOne.Read(layer[3]),
													group_homomorphism.MapMul.Read(layer[3]),
													fibre[0],
													products,
													RawSlotLeadingSum.At(
														F, L, m,
														q.TermAs[Set[Nat]]("A(m).carrier"),
														q.TermAs[Op[Nat]]("A(m).mul"),
														q.TermAs[Nat]("A(m).one"),
														q.TermAs[Fun[Nat, Nat]]("π(m)"), a, b,
														q.TermAs[Fun[slotPair, Nat]]("d(z)"),
														q.TermAs[Fun[Nat, slotPair]]("«split»(m)"))))))
								}))
							code := readVectorCoding(p, coding)
							image := p.TermAs[Nat]("φ(z)")
							inY := p.Have(
								"The homomorphism sends the input to a code in Y",
								"φ(z) ∈ Y.carrier",
								By(group_homomorphism.MapIn.Read(output[0]).At(p.MemberOf[on.Any](z, input[0]))))
							equal := p.Have(
								"The decoded vectors agree everywhere",
								"ψ(φ(z)) = ψ(c)",
								Funext(),
								Derive(func(q *Argument) {
									j := q.FixAs[Nat]()
									q.Show(
										"The active entries agree and both tails vanish from degree 2L onward",
										By(
											inY,
											input[1],
											agree.At(j),
											code.values.At(image),
											code.values.At(c),
											nat_order.NotLessThan.At(j, width)))
								}))
							p.Show(
								"The decoded vector determines its code",
								By(inY, input[1], equal, code.unique.At(image, c)))
						}))))
		}),
})}
