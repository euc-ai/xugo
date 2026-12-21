// completion_span.go — the completion at W over the completion at P: the
// lifted residue basis times the powers of a uniformizer of W.

package local_field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicResidueLeastOrder — for u₀, …, u_{f−1} of 𝒪_W whose combinations with
// coefficients of 𝒪_P lie in 𝔪_W only when the coefficients lie in 𝔪_P, a
// combination Σ c(i)·uᵢ with lifted coefficients, one of them nonzero, is
// nonzero, of order e·ord(c(j)) for a nonzero coefficient c(j) of least
// order. Divide by c(j): the quotients lie in 𝒪_P and one of them is 1, so
// their combination lies in 𝒪_W but not in 𝔪_W, and has order 0; the
// combination of the c(i) is the lift of c(j) times it.
var AdicResidueLeastOrder = adicResidueLeastOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicResidueLeastOrder",
	Key:  "prop_b6b166cb6cfc9eba",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u c:(num → complex). ∀k:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"∀d:(num → complex). " +
				"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
				"    «sum»(d) ∈ adic_ideal(E, W, 1) ⇒ " +
				"    ∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 1)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i) ∈ adic_field(F, P).carrier",
			"k < nf_rel_f(F, E, P, W)",
			"c(k) ≠ adic_field(F, P).zero",
		},
		Conclusion: "∃m:num. " +
			"    m < nf_rel_f(F, E, P, W) ∧ " +
			"    c(m) ≠ adic_field(F, P).zero ∧ " +
			"    (∀i:num. " +
			"        i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero ⇒ " +
			"        adic_order(F, P, c(m)) ≤ adic_order(F, P, c(i))) ∧ " +
			"    «sum»(c) ≠ adic_field(E, W).zero ∧ " +
			"    adic_order(E, W, «sum»(c)) = &«e» * adic_order(F, P, c(m))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral, independent Fact,
		c *Arrow[Nat, Complex],
		cIn Fact,
		k *Expr[Nat],
		kBelow, kNonzero Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		lift := chosenLift(a, extension, prime, above)
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		ringW := field.RingOn.Read(modelW[0])
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		integralCombination := a.Have(
			"a combination whose lifted coefficients lie in 𝒪_W lies in 𝒪_W",
			Statement{
				Binders: "∀d:(num → complex).",
				Hypotheses: []string{
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ «lift»(d(i)) ∈ adic_ideal(E, W, 0)",
				},
				Conclusion: "«sum»(d) ∈ adic_ideal(E, W, 0)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("d")
				small := b.Assume()
				terms := b.Have(
					"each term lies in 𝒪_W, a product of two points of it",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
						Conclusion: "adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))) ∈ adic_ideal(E, W, 0)",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						below := g.Have(
							"i < f(W/P)",
							"i < nf_rel_f(F, E, P, W)",
							BySets(g.Assume()))
						x := g.TermAs[Complex]("«lift»(d(i))")
						y := g.TermAs[Complex]("adic_map(E, W, u(i))")
						xParts := ballParts(g, g.Unfolded(g.Have(
							"its lifted coefficient lies in 𝒪_W",
							"«lift»(d(i)) ∈ adic_ideal(E, W, 0)",
							By(below, small.At(i))), local_fields.AdicIdealDef))
						yParts := ballParts(g, g.Unfolded(g.Have(
							"uᵢ lies in 𝒪_W",
							"adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
							By(below, integral.At(i))), local_fields.AdicIdealDef))
						xm := g.MemberOf[on.Any](x, xParts[0])
						ym := g.MemberOf[on.Any](y, yParts[0])
						g.Show(
							"orders add under products",
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							ByArith(
								modelW[0],
								modelW[1],
								xParts[1],
								yParts[1],
								Read(valuation_order.OrderProductBound, modelW[0]).At(
									orderW, g.TermAs[Int]("&0"), g.TermAs[Int]("&0"), xm, ym),
								comm_ring.MulIn.Read(ringW).At(xm, ym)))
					}))
				monoid := b.Have(
					"𝒪_W is an additive monoid",
					"comm_monoid_on(adic_ideal(E, W, 0), adic_field(E, W).add, adic_field(E, W).zero)",
					By(
						modelW[1],
						Read(field_completion.AdicBallMonoid, modelW[0]).At(orderW, b.TermAs[Nat]("0")),
						local_fields.AdicIdealDef))
				b.Show(
					"so it holds the finite sum of the terms",
					By(
						terms,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIn.Read(monoid).At(
							indices,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i)))"))))
			}))
		j, least := a.ObtainAs[Nat](
			"c(k) ≠ 0, so among the finitely many indices below "+
				"f(W/P), a nonzero coefficient c(j) has least order",
			"∃j:num. "+
				"    j < nf_rel_f(F, E, P, W) ∧ "+
				"    c(j) ≠ adic_field(F, P).zero ∧ "+
				"    (∀i:num. "+
				"        i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero ⇒ "+
				"        adic_order(F, P, c(j)) ≤ adic_order(F, P, c(i)))",
			By(
				kBelow,
				kNonzero,
				num_segment.FiniteBelowStrict.At(f),
				int_ring.FiniteLeastValueWhere.At(
					a.TermAs[Fun[Nat, Int]]("λi:num. adic_order(F, P, c(i))"),
					indices,
					a.TermAs[Fun[Nat, Bool]]("λi:num. c(i) ≠ adic_field(F, P).zero"),
					k)))
		jParts := a.Conjuncts(
			least,
			"j < f(W/P)",
			"c(j) ≠ 0",
			"c(j) has least order")
		fieldP := modelP[0]
		fieldW := modelW[0]
		cj := a.TermAs[Complex]("c(j)")
		cjIn := a.Have(
			"c(j) lies in the completion at P",
			"c(j) ∈ adic_field(F, P).carrier",
			By(jParts[0], cIn.At(j)))
		cjm := a.MemberOf[on.Any](cj, cjIn)
		orderP := a.Unfolded(modelP[1], valuation_order.ValuationOrderDef)
		inverseOrder := a.Conjuncts(
			GroupPremises(
				modelP[1],
				Read(valuation_order.InverseOrder, fieldP).At(a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"))),
			"1 has order 0",
			"an inverse has the opposite order")
		inverse := a.Have(
			"c(j) has an inverse in the completion at P, of the opposite order",
			"adic_field(F, P).inv(c(j)) ∈ adic_field(F, P).carrier ∧ "+
				"adic_field(F, P).inv(c(j)) ≠ adic_field(F, P).zero ∧ "+
				"adic_order(F, P, adic_field(F, P).inv(c(j))) = -adic_order(F, P, c(j))",
			ByArith(
				fieldP,
				cjIn,
				jParts[1],
				inverseOrder[1].At(cj),
				field.InvIn.Read(fieldP).At(cjm),
				field.MulLeftInverseOn.Read(fieldP).At(cjm),
				field.OneNotZeroOn.Read(fieldP)))
		inverseParts := a.Conjuncts(
			inverse,
			"1/c(j) lies in the completion at P",
			"it is nonzero",
			"of order −ord(c(j))")
		invm := a.MemberOf[on.Any](a.TermAs[Complex]("adic_field(F, P).inv(c(j))"), inverseParts[0])
		quotients := a.Have(
			"the quotients c(i)/c(j) lie in 𝒪_P, c(j) having least order",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)"},
				Conclusion: "adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)) ∈ adic_ideal(F, P, 0)",
			},
			Derive(func(h *Argument) {
				i := h.FixAs[Nat]("i")
				below := h.Assume()
				ci := h.TermAs[Complex]("c(i)")
				ciIn := h.Have(
					"c(i) lies in the completion at P",
					"c(i) ∈ adic_field(F, P).carrier",
					By(below, cIn.At(i)))
				h.Show(
					"c(i)/c(j) is 0 with c(i), and otherwise of order ord(c(i)) − ord(c(j)) ≥ 0",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					ByArith(
						fieldP,
						below,
						ciIn,
						inverse,
						jParts[2].At(i),
						orderP.At(h.TermAs[Complex]("adic_field(F, P).inv(c(j))"), ci),
						comm_ring.MulIn.Read(field.RingOn.Read(fieldP)).At(invm, h.MemberOf[on.Any](ci, ciIn))))
			}))
		quotient := a.TermAs[Fun[Nat, Complex]](
			"λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))")
		one := a.Have(
			"the quotient at j is 1, which is not in 𝔪_P",
			"adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(j)) ∉ adic_ideal(F, P, 1)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			ByArith(
				fieldP,
				jParts[1],
				inverseOrder[0],
				field.OneNotZeroOn.Read(fieldP),
				field.MulLeftInverseOn.Read(fieldP).At(cjm)))
		notSmall := a.Have(
			"so the combination of the quotients is not in 𝔪_W",
			"«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∉ adic_ideal(E, W, 1)",
			By(jParts[0], quotients, one, independent.At(quotient)))
		liftsIntegral := a.Have(
			"the lifted quotients lie in 𝒪_W",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)"},
				Conclusion: "«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ adic_ideal(E, W, 0)",
			},
			Derive(func(h *Argument) {
				i := h.FixAs[Nat]("i")
				below := h.Assume()
				h.Show(
					"the lift carries 𝒪_P into 𝒪_W",
					By(
						GroupPremises(
							extension,
							prime,
							above,
							GroupPremises(below, quotients.At(i)),
							At(
								AdicLiftIntegers,
								F,
								E,
								P,
								W,
								h.TermAs[Complex]("adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))")))))
			}))
		whole := a.Have(
			"so the combination of the quotients lies in 𝒪_W",
			"«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ adic_ideal(E, W, 0)",
			By(liftsIntegral, integralCombination.At(quotient)))
		wholeParts := ballParts(a, a.Unfolded(whole, local_fields.AdicIdealDef))
		reading := a.Have(
			"it lies in 𝔪_W exactly when it is 0 or of order at least 1",
			"«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ adic_ideal(E, W, 1) ⇔ "+
				"«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) = adic_field(E, W).zero ∨ "+
				"&1 ≤ adic_order(E, W, «sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))))",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(wholeParts[0]))
		unit := a.Have(
			"so it is nonzero, of order 0",
			"«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ≠ adic_field(E, W).zero ∧ "+
				"adic_order(E, W, «sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))) = &0",
			ByArith(notSmall, reading, wholeParts[1]))
		liftJ := a.TermAs[Complex]("«lift»(c(j))")
		liftJParts := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				a.Have(
					"c(j) is a unit",
					"c(j) ∈ field_units(adic_field(F, P)).carrier",
					BySets(cjIn, jParts[1])),
				AdicLiftUnit.At(F, E, P, W, cj)),
			"its lift lies in the completion at W",
			"it is not 0",
			"it has order e·ord(c(j))")
		liftJm := a.MemberOf[on.Any](liftJ, liftJParts[0])
		terms := a.Have(
			"the quotient terms lie in the completion at W, and c(j) lifted times each is a term of the c(i)",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
				Conclusion: "adic_field(E, W).mul( " +
					"    «lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), adic_map(E, W, u(i))) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(«lift»(c(j)), " +
					"    adic_field(E, W).mul(«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), " +
					"        adic_map(E, W, u(i)))) = " +
					"adic_field(E, W).mul(«lift»(c(i)), adic_map(E, W, u(i)))",
			},
			Derive(func(h *Argument) {
				i := h.FixAs[Nat]("i")
				below := h.Have(
					"i < f(W/P)",
					"i < nf_rel_f(F, E, P, W)",
					BySets(h.Assume()))
				q := h.TermAs[Complex]("adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))")
				ci := h.TermAs[Complex]("c(i)")
				ciIn := h.Have(
					"c(i) lies in the completion at P",
					"c(i) ∈ adic_field(F, P).carrier",
					By(below, cIn.At(i)))
				qIn := ballParts(h, h.Unfolded(h.Have(
					"the quotient lies in 𝒪_P",
					"adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)) ∈ adic_ideal(F, P, 0)",
					By(below, quotients.At(i))), local_fields.AdicIdealDef))
				qm := h.MemberOf[on.Any](q, qIn[0])
				liftQ := ballParts(h, h.Unfolded(h.Have(
					"its lift lies in 𝒪_W",
					"«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ adic_ideal(E, W, 0)",
					By(below, liftsIntegral.At(i))), local_fields.AdicIdealDef))
				image := ballParts(h, h.Unfolded(h.Have(
					"uᵢ lies in 𝒪_W",
					"adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
					By(below, integral.At(i))), local_fields.AdicIdealDef))
				cim := h.MemberOf[on.Any](ci, ciIn)
				back := h.Have(
					"c(j)·(c(i)/c(j)) = c(i)",
					"adic_field(F, P).mul(c(j), adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) = c(i)",
					ByArith(
						fieldP,
						cjIn,
						ciIn,
						inverseParts[0],
						jParts[1],
						field.MulLeftInverseOn.Read(fieldP).At(cjm)))
				multiplicative := h.Have(
					"so the lift of c(j) times that of c(i)/c(j) is the lift of c(i)",
					"adic_field(E, W).mul(«lift»(c(j)), "+
						"    «lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))) = "+
						"«lift»(c(i))",
					By(back, ring_homomorphism.MapMul.Read(lift[0]).At(cjm, qm), field.FieldRingDef))
				liftQm := h.MemberOf[on.Any](
					h.TermAs[Complex]("«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))"),
					liftQ[0])
				imagem := h.MemberOf[on.Any](h.TermAs[Complex]("adic_map(E, W, u(i))"), image[0])
				h.Show(
					"products associate in the completion at W",
					ByArith(
						fieldW,
						Scaled(h.TermAs[Complex]("adic_map(E, W, u(i))"), multiplicative),
						liftQ[0],
						image[0],
						liftJParts[0],
						ring_homomorphism.MapIn.Read(lift[0]).At(cim),
						comm_ring.MulIn.Read(ringW).At(liftQm, imagem),
						field.FieldRingDef))
			}))
		quotientSummands := a.TermAs[Fun[Nat, Complex]](
			"λi:num. " +
				"    adic_field(E, W).mul(«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), " +
				"        adic_map(E, W, u(i)))")
		factor := a.Have(
			"the combination of the c(i) is the lift of c(j) times that of the quotients",
			"«sum»(c) = "+
				"adic_field(E, W).mul(«lift»(c(j)), "+
				"    «sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))))",
			By(
				terms,
				num_segment.FiniteBelowStrict.At(f),
				ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(ringW)).At(indices, liftJm, quotientSummands),
				At(
					finite_sum.ModuleSumCongruence,
					a.TermAs[Op[Complex]]("adic_field(E, W).add"),
					a.TermAs[Complex]("adic_field(E, W).zero"),
					indices,
					a.TermAs[Fun[Nat, Complex]]("λi:num. "+
						"    adic_field(E, W).mul(«lift»(c(j)), "+
						"        adic_field(E, W).mul(«lift»(adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), "+
						"            adic_map(E, W, u(i))))"),
					a.TermAs[Fun[Nat, Complex]](
						"λi:num. adic_field(E, W).mul(«lift»(c(i)), adic_map(E, W, u(i)))")),
				field.FieldRingDef))
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		sumOrder := a.Have(
			"so it is nonzero, of order e·ord(c(j)) + 0",
			"«sum»(c) ≠ adic_field(E, W).zero ∧ adic_order(E, W, «sum»(c)) = &«e» * adic_order(F, P, c(j))",
			ByArith(
				fieldW,
				factor,
				liftJParts[0],
				liftJParts[1],
				liftJParts[2],
				unit,
				wholeParts[0],
				orderLaw.At(
					liftJ, a.TermAs[Complex]("«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))"))))

		a.Take(j)
		a.Show(
			"c(j) is a nonzero coefficient of least order, and the combination has e times its order",
			By(least, sumOrder))
	}),
})}

// adicDigitSetting — the setting of the series over u₀, …, u_{f−1} and a unit π of the
// completion at W: π and its powers lie in the completion and are not 0, πʲ of j times the order
// of π; the uᵢ lie in the completion, and so does each digit Σᵢ λ(d(i))·uᵢ with coefficients in
// the completion at P; and the pairs (j, i) of a digit and a residue index are finitely many,
// each product uᵢ·πʲ lying in the completion. The completion at W is a field whose order is a
// valuation, the lift carries the completion at P into it, and it is closed under products and
// finite sums.
var adicDigitSetting = adicDigitSettingThm{family.Add(registry.ProofEntry{
	Name: "adicDigitSetting",
	Key:  "prop_e00caacfb879043b",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). ∀π:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			"π ∈ field_units(adic_field(E, W)).carrier",
		},
		Conclusion: "π ∈ adic_field(E, W).carrier ∧ " +
			"π ≠ adic_field(E, W).zero ∧ " +
			"(∀j:num. " +
			"    «power»(j) ∈ adic_field(E, W).carrier ∧ " +
			"    «power»(j) ≠ adic_field(E, W).zero ∧ " +
			"    adic_order(E, W, «power»(j)) = &j * adic_order(E, W, π)) ∧ " +
			"(∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier) ∧ " +
			"(∀d:(num → complex). " +
			"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier) ⇒ " +
			"    «sum»(d) ∈ adic_field(E, W).carrier) ∧ " +
			"finite(«digits») ∧ " +
			"(∀p:prod(num, num). p ∈ «digits» ⇒ «basis»(p) ∈ adic_field(E, W).carrier)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		images Fact,
		π *Expr[Complex],
		unit Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		lift := chosenLift(a, extension, prime, above)
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("«e»")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		πParts := a.Conjuncts(
			a.Have(
				"π lies in the completion at W and is not 0",
				"π ∈ adic_field(E, W).carrier ∧ π ≠ adic_field(E, W).zero",
				BySets(unit)),
			"π lies in the completion at W",
			"π is not 0")
		powers := a.Have(
			"the powers of π lie in the completion at W, πʲ nonzero of j times the order of π",
			"∀j:num. "+
				"    «power»(j) ∈ adic_field(E, W).carrier ∧ "+
				"    «power»(j) ≠ adic_field(E, W).zero ∧ "+
				"    adic_order(E, W, «power»(j)) = &j * adic_order(E, W, π)",
			a.ForEach(func(j *Expr[Nat]) Action {
				return ByArith(
					modelW[1],
					πParts[0],
					πParts[1],
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(
						a.TermAs[Fun[Complex, Int]]("adic_order(E, W)"), π, j),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j))
			}))
		terms := a.Have(
			"a lifted coefficient times uᵢ lies in the completion at W",
			Statement{
				Binders:    "∀d:(num → complex). ∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))) ∈ adic_field(E, W).carrier",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("d")
				i := b.FixAs[Nat]("i")
				hyp := b.Conjuncts(
					b.Assume(),
					"i < f",
					"d(i) lies in the completion at P")
				dm := b.MemberOf[on.Any](b.TermAs[Complex]("d(i)"), hyp[1])
				b.Show(
					"a lift times an element of the completion",
					By(
						hyp[0],
						images.At(i),
						ring_homomorphism.MapIn.Read(lift[0]).At(dm),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("«lift»(d(i))"), b.TermAs[Complex]("adic_map(E, W, u(i))")),
						field.FieldRingDef))
			}))
		digitIn := a.Have(
			"so a digit with coefficients in the completion at P, a finite sum of such products, lies in it",
			Statement{
				Binders:    "∀d:(num → complex).",
				Hypotheses: []string{"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "«sum»(d) ∈ adic_field(E, W).carrier",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Complex]]("d")
				dIn := b.Assume()
				b.Show(
					"a finite sum of elements of the completion",
					By(
						dIn,
						terms.At(d),
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ringW)).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
			}))
		finiteDigits := a.Have(
			"there are finitely many pairs of digit and residue index",
			"finite(«digits»)",
			By(
				num_segment.FiniteBelowStrict.At(e),
				num_segment.FiniteBelowStrict.At(f),
				finite_set.FiniteProduct.At(digitSet, residues)))
		basisIn := a.Have(
			"the products uᵢ·πʲ lie in the completion at W",
			"∀p:prod(num, num). p ∈ «digits» ⇒ «basis»(p) ∈ adic_field(E, W).carrier",
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[Nat, Nat]]("p")
				pIn := b.Assume()
				below := b.Have(
					"fst(p) < e and snd(p) < f",
					"fst(p) < «e» ∧ snd(p) < nf_rel_f(F, E, P, W)",
					BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
				b.Show(
					"uᵢ and πʲ lie in the completion",
					By(
						below,
						images,
						powers,
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("adic_map(E, W, u(snd(p)))"), b.TermAs[Complex]("«power»(fst(p))")),
						field.FieldRingDef))
			}))
		a.Show(
			"that is the setting",
			By(πParts[0], πParts[1], powers, images, digitIn, finiteDigits, basisIn))
	}),
})}

// digitSetting is the setting adicDigitSetting states, one fact to a part.
type digitSetting struct {
	πIn, πNonzero         Fact
	powers                Fact
	images                Fact
	digitIn               Fact
	finiteDigits, basisIn Fact
}

// readDigitSetting reads the setting adicDigitSetting states at F, E, P, W, u and π as its
// parts.
func readDigitSetting(
	a *Argument,
	F, E *Expr[FieldOps[Complex]],
	P, W *Expr[Set[Complex]],
	extension, prime, above Fact,
	u Typed[Fun[Nat, Complex]],
	images Fact,
	π Typed[Complex],
	unit Fact,
) digitSetting {
	parts := a.Conjuncts(
		GroupPremises(extension, prime, above, images, unit, adicDigitSetting.At(F, E, P, W, u, π)),
		"π lies in the completion at W",
		"π is not 0",
		"the powers of π lie in the completion at W, nonzero, of j times the order of π",
		"the uᵢ lie in the completion at W",
		"a digit with coefficients in the completion at P lies in the completion at W",
		"the pairs of a digit and a residue index are finitely many",
		"the products uᵢ·πʲ lie in the completion at W")
	return digitSetting{
		πIn:          parts[0],
		πNonzero:     parts[1],
		powers:       parts[2],
		images:       parts[3],
		digitIn:      parts[4],
		finiteDigits: parts[5],
		basisIn:      parts[6],
	}
}

// completionImages reads u₀, …, u_{f−1} of 𝒪_W as lying in the completion at W, as the setting
// takes them.
func completionImages(a *Argument, integral Fact) Fact {
	return a.Have(
		"the uᵢ lie in the completion at W",
		"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
		BySets(integral, local_fields.AdicIdealDef, field_completion.AdicBallDef))
}

// AdicDigitOrder — with u₀, …, u_{f−1} as in AdicResidueLeastOrder and π of
// order 1 at W, a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ lies in the n-th
// ideal at W exactly when e·ord(c(i, j)) + j ≥ n for every nonzero
// coefficient. A digit Σᵢ λ(c(i, j))·uᵢ is 0 or of order e·ord(c(m, j)) for a
// nonzero coefficient of least order, so the term of digit j is 0 or of an
// order ≡ j modulo e; the nonzero terms have distinct orders, and the series
// has the least of them.
var AdicDigitOrder = adicDigitOrderThm{family.Add(registry.ProofEntry{
	Name: "AdicDigitOrder",
	Key:  "prop_83404c2a1c46c090",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c:(num → num → complex). " +
			"∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"∀d:(num → complex). " +
				"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
				"    «sum»(d) ∈ adic_ideal(E, W, 1) ⇒ " +
				"    ∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 1)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«series»(c) ∈ adic_ideal(E, W, n) ⇔ " +
			"(∀i j:num. " +
			"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ∧ c(i, j) ≠ adic_field(F, P).zero ⇒ " +
			"    &n ≤ &«e» * adic_order(F, P, c(i, j)) + &j)",
		Abbrev: Abbrev{
			{Name: "term", Text: "λj:num. adic_field(E, W).mul(«sum»(λi:num. c(i, j)), «power»(j))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral, independent Fact,
		π *Expr[Complex],
		unit, order Fact,
		c *Arrow2[Nat, Nat, Complex],
		cIn Fact,
		n *Expr[Nat],
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		lift := chosenLift(a, extension, prime, above)
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		e := a.TermAs[Int]("&«e»")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digits := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		termMap := a.TermAs[Fun[Nat, Complex]]("«term»")
		eNonnegative := a.Have(
			"e ≥ 0",
			"int_of_num(0) ≤ int_of_num(«e»)",
			ByArith())
		setting := readDigitSetting(
			a, F, E, P, W, extension, prime, above, u, completionImages(a, integral), π, unit)
		termIn := a.Have(
			"each term lies in the completion at W",
			"∀k:num. k ∈ {j:num | j < «e»} ⇒ «term»(k) ∈ adic_field(E, W).carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.Have(
					"k < e",
					"k < «e»",
					BySets(b.Assume()))
				digit := b.Have(
					"its digit has coefficients in the completion at P, so lies in the completion at W",
					"«sum»(λi:num. c(i, k)) ∈ adic_field(E, W).carrier",
					By(below, cIn, setting.digitIn.At(b.TermAs[Fun[Nat, Complex]]("λi:num. c(i, k)"))))
				b.Show(
					"times a power of π",
					By(
						digit,
						setting.powers.At(k),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("«sum»(λi:num. c(i, k))"), b.TermAs[Complex]("«power»(k)")),
						field.FieldRingDef))
			}))
		zeroDigit := a.Have(
			"a digit whose coefficients all vanish has the term 0",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i, j) = adic_field(F, P).zero"},
				Conclusion: "«term»(j) = adic_field(E, W).zero",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				vanish := b.Assume()
				zeroTerms := b.Have(
					"each λ(0)·uᵢ is 0",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}",
						},
						Conclusion: "adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i))) = adic_field(E, W).zero",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						below := g.Have(
							"i < f",
							"i < nf_rel_f(F, E, P, W)",
							BySets(g.Assume()))
						g.Show(
							"the lift keeps 0, and 0 times an element is 0",
							ByArith(
								fieldW,
								below,
								vanish.At(i),
								setting.images.At(i),
								ring_homomorphism.MapZero.Read(lift[0]),
								field.FieldRingDef))
					}))
				digit := b.Have(
					"so the digit is 0",
					"«sum»(λi:num. c(i, j)) = adic_field(E, W).zero",
					By(
						zeroTerms,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ringW)).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
				b.Show(
					"and so is its term",
					ByArith(fieldW, digit, setting.powers.At(j)))
			}))
		liveDigit := a.Have(
			"a digit with a nonzero coefficient has a nonzero term, of order "+
				"e·ord(c(m, j)) + j for a nonzero coefficient c(m, j) of least order",
			Statement{
				Binders: "∀k j:num.",
				Hypotheses: []string{
					"k < nf_rel_f(F, E, P, W)",
					"j < «e»",
					"c(k, j) ≠ adic_field(F, P).zero",
				},
				Conclusion: "∃m:num. " +
					"    m < nf_rel_f(F, E, P, W) ∧ " +
					"    c(m, j) ≠ adic_field(F, P).zero ∧ " +
					"    (∀i:num. " +
					"        i < nf_rel_f(F, E, P, W) ∧ c(i, j) ≠ adic_field(F, P).zero ⇒ " +
					"        adic_order(F, P, c(m, j)) ≤ adic_order(F, P, c(i, j))) ∧ " +
					"    «term»(j) ≠ adic_field(E, W).zero ∧ " +
					"    adic_order(E, W, «term»(j)) = &«e» * adic_order(F, P, c(m, j)) + &j",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				j := b.FixAs[Nat]("j")
				hyp := b.Conjuncts(
					b.Assume(),
					"k < f",
					"j < e",
					"c(k, j) ≠ 0")
				column := b.TermAs[Fun[Nat, Complex]]("λi:num. c(i, j)")
				columnIn := b.Have(
					"the coefficients of the digit lie in the completion at P",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c(i, j) ∈ adic_field(F, P).carrier",
					By(hyp[1], cIn))
				m, least := b.ObtainAs[Nat](
					"a nonzero coefficient c(m, j) of least order, the digit having e times its order",
					"∃m:num. "+
						"    m < nf_rel_f(F, E, P, W) ∧ "+
						"    c(m, j) ≠ adic_field(F, P).zero ∧ "+
						"    (∀i:num. "+
						"        i < nf_rel_f(F, E, P, W) ∧ c(i, j) ≠ adic_field(F, P).zero ⇒ "+
						"        adic_order(F, P, c(m, j)) ≤ adic_order(F, P, c(i, j))) ∧ "+
						"    «sum»(λi:num. c(i, j)) ≠ adic_field(E, W).zero ∧ "+
						"    adic_order(E, W, «sum»(λi:num. c(i, j))) = &«e» * adic_order(F, P, c(m, j))",
					By(
						extension,
						prime,
						above,
						integral,
						independent,
						columnIn,
						hyp[0],
						hyp[2],
						AdicResidueLeastOrder.At(F, E, P, W, u, column, k)))
				parts := b.Conjuncts(
					least,
					"m < f",
					"c(m, j) ≠ 0",
					"c(m, j) has least order in its digit",
					"the digit is nonzero",
					"of order e·ord(c(m, j))")
				b.Take(m)
				b.Show(
					"πʲ is nonzero of order j, and orders add under products",
					ByArith(
						fieldW,
						parts[0],
						parts[1],
						parts[2],
						parts[3],
						parts[4],
						columnIn,
						setting.digitIn.At(column),
						setting.powers.At(j),
						order,
						orderLaw.At(b.TermAs[Complex]("«sum»(λi:num. c(i, j))"), b.TermAs[Complex]("«power»(j)"))))
			}))
		distinct := a.Have(
			"orders e·x + j and e·y + k with j and k below e agree only when j = k",
			"∀x y:int. ∀j k:num. j < «e» ∧ k < «e» ∧ &«e» * x + &j = &«e» * y + &k ⇒ j = k",
			Derive(func(b *Argument) {
				x := b.FixAs[Int]("x")
				y := b.FixAs[Int]("y")
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				same := b.Assume()
				b.Cases(b.TermAs[Bool]("x + &1 ≤ y"))
				b.When(
					"x < y: then e·x + j < e·x + e ≤ e·y ≤ e·y + k",
					func(g *Argument, smaller Fact) {
						g.Show(
							"so the two orders differ",
							ByArith(same, smaller, eNonnegative, int_ring.LessEqMulLeft.At(e, g.TermAs[Int]("x + &1"), y)))
					})
				b.Otherwise(
					"x ≥ y",
					func(g *Argument, notSmaller Fact) {
						g.Cases(g.TermAs[Bool]("y + &1 ≤ x"))
						g.When(
							"y < x: then e·y + k < e·y + e ≤ e·x ≤ e·x + j",
							func(h *Argument, larger Fact) {
								h.Show(
									"so the two orders differ",
									ByArith(same, larger, eNonnegative, int_ring.LessEqMulLeft.At(e, h.TermAs[Int]("y + &1"), x)))
							})
						g.Otherwise(
							"x = y, and cancelling e·x leaves j = k",
							func(h *Argument, notLarger Fact) {
								equal := h.Have(
									"x = y",
									"x = y",
									ByArith(notSmaller, notLarger))
								h.Show(
									"j = k",
									ByArith(same, equal))
							})
					})
			}))
		a.Iff()
		a.Backward(
			"a series whose coefficients all meet the bound has every term in the n-th ideal",
			func(b *Argument, bound Fact) {
				small := b.Have(
					"each term lies in the n-th ideal",
					"∀k:num. k ∈ {j:num | j < «e»} ⇒ «term»(k) ∈ adic_ideal(E, W, n)",
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						inDigits := g.Assume()
						below := g.Have(
							"k < e",
							"k < «e»",
							BySets(inDigits))
						g.Cases(g.TermAs[Bool]("∃i:num. i < nf_rel_f(F, E, P, W) ∧ c(i, k) ≠ adic_field(F, P).zero"))
						g.When(
							"some coefficient of the digit is nonzero, and the term has order e·ord(c(m, k)) + k ≥ n",
							func(h *Argument, some Fact) {
								i, iParts := h.UnpackAs[Nat](some, "i")
								ip := h.Conjuncts(
									iParts,
									"i < f",
									"c(i, k) ≠ 0")
								m, live := h.UnpackAs[Nat](GroupPremises(ip[0], below, ip[1], liveDigit.At(i, k)), "m")
								parts := h.Conjuncts(
									live,
									"m < f",
									"c(m, k) ≠ 0",
									"c(m, k) has least order in its digit",
									"the term is nonzero",
									"of order e·ord(c(m, k)) + k")
								h.Show(
									"n ≤ e·ord(c(m, k)) + k",
									Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
									ByArith(inDigits, termIn.At(k), parts[4], parts[0], below, parts[1], bound.At(m, k)))
							})
						g.Otherwise(
							"every coefficient of the digit vanishes, and so does the term",
							func(h *Argument, none Fact) {
								h.Show(
									"0 lies in every ideal",
									Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
									By(inDigits, termIn.At(k), none, zeroDigit.At(k)))
							})
					}))
				monoid := b.Have(
					"the n-th ideal is an additive monoid",
					"comm_monoid_on(adic_ideal(E, W, n), adic_field(E, W).add, adic_field(E, W).zero)",
					By(
						modelW[1],
						Read(field_completion.AdicBallMonoid, fieldW).At(orderW, n),
						local_fields.AdicIdealDef))
				b.Show(
					"so it holds the series",
					Simp(Fwd(AdicDigitSeriesDef)),
					By(
						small,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("«e»")),
						finite_sum.ModuleSumIn.Read(monoid).At(digits, termMap)))
			})
		a.Forward(
			"a series in the n-th ideal has its least term there, and every coefficient meets the bound",
			func(b *Argument, inIdeal Fact) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				hyp := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e",
					"c(i, j) ≠ 0")
				_, live := b.UnpackAs[Nat](GroupPremises(hyp[0], hyp[1], hyp[2], liveDigit.At(i, j)), "m")
				liveParts := b.Conjuncts(
					live,
					"m < f",
					"c(m, j) ≠ 0",
					"c(m, j) has least order in its digit",
					"the term of j is nonzero",
					"of order e·ord(c(m, j)) + j")
				l, least := b.ObtainAs[Nat](
					"the term of j is nonzero, so among the finitely many digits a nonzero term has least order",
					"∃l:num. "+
						"    l < «e» ∧ "+
						"    «term»(l) ≠ adic_field(E, W).zero ∧ "+
						"    (∀k:num. "+
						"        k < «e» ∧ «term»(k) ≠ adic_field(E, W).zero ⇒ "+
						"        adic_order(E, W, «term»(l)) ≤ adic_order(E, W, «term»(k)))",
					By(
						hyp[1],
						liveParts[3],
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("«e»")),
						int_ring.FiniteLeastValueWhere.At(
							b.TermAs[Fun[Nat, Int]]("λk:num. adic_order(E, W, «term»(k))"),
							digits,
							b.TermAs[Fun[Nat, Bool]]("λk:num. «term»(k) ≠ adic_field(E, W).zero"),
							j)))
				lParts := b.Conjuncts(
					least,
					"l < e",
					"the term of l is nonzero",
					"of least order")
				lOrder := b.Have(
					"its order is e·x + l for an integer x",
					"∃x:int. adic_order(E, W, «term»(l)) = &«e» * x + &l",
					Derive(func(g *Argument) {
						k, kParts := g.ObtainAs[Nat](
							"some coefficient of its digit is nonzero, the term being nonzero",
							"∃k:num. k < nf_rel_f(F, E, P, W) ∧ c(k, l) ≠ adic_field(F, P).zero",
							By(lParts[1], zeroDigit.At(l)))
						kp := g.Conjuncts(
							kParts,
							"k < f",
							"c(k, l) ≠ 0")
						_, liveL := g.UnpackAs[Nat](GroupPremises(kp[0], lParts[0], kp[1], liveDigit.At(k, l)), "p")
						g.Take(g.TermAs[Int]("adic_order(F, P, c(p, l))"))
						g.Show(
							"the term of l has order e·ord(c(p, l)) + l",
							By(liveL))
					}))
				x, lOrderIs := b.UnpackAs[Int](lOrder, "x")
				strict := b.Have(
					"every other nonzero term has larger order: no smaller, by the "+
						"choice of l, and not equal, the remainders below e differing",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k ∈ {j:num | j < «e»}",
							"k ≠ l",
							"«term»(k) ≠ adic_field(E, W).zero",
						},
						Conclusion: "adic_order(E, W, «term»(l)) < adic_order(E, W, «term»(k))",
					},
					Derive(func(g *Argument) {
						k := g.FixAs[Nat]("k")
						kHyp := g.Conjuncts(
							g.Assume(),
							"k < e",
							"k ≠ l",
							"the term of k is nonzero")
						below := g.Have(
							"k < e",
							"k < «e»",
							BySets(kHyp[0]))
						i, iParts := g.ObtainAs[Nat](
							"some coefficient of its digit is nonzero, the term being nonzero",
							"∃i:num. i < nf_rel_f(F, E, P, W) ∧ c(i, k) ≠ adic_field(F, P).zero",
							By(kHyp[2], zeroDigit.At(k)))
						ip := g.Conjuncts(
							iParts,
							"i < f",
							"c(i, k) ≠ 0")
						_, liveK := g.UnpackAs[Nat](GroupPremises(ip[0], below, ip[1], liveDigit.At(i, k)), "q")
						liveKParts := g.Conjuncts(
							liveK,
							"q < f",
							"c(q, k) ≠ 0",
							"c(q, k) has least order in its digit",
							"the term of k is nonzero",
							"of order e·ord(c(q, k)) + k")
						g.Show(
							"the order at l is at most that at k, and differs from it",
							ByArith(
								kHyp[1],
								lOrderIs,
								liveKParts[4],
								lParts[2].At(k),
								kHyp[2],
								distinct.At(x, g.TermAs[Int]("adic_order(F, P, c(q, k))"), l, k),
								lParts[0],
								below))
					}))
				extreme := b.Have(
					"so the series is nonzero, of the order of its term at l",
					"«series»(c) ≠ adic_field(E, W).zero ∧ adic_order(E, W, «series»(c)) = adic_order(E, W, «term»(l))",
					Simp(Fwd(AdicDigitSeriesDef)),
					By(
						modelW[1],
						termIn,
						lParts[1],
						strict,
						b.Have(
							"l is a digit",
							"l ∈ {j:num | j < «e»}",
							BySets(lParts[0])),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("«e»")),
						valuation_order.UniqueExtremeOrderNonzero.Read(ringW).At(orderW, digits, termMap, l),
						field.FieldRingDef))
				idealParts := ballParts(b, b.Unfolded(inIdeal, local_fields.AdicIdealDef))
				b.Show(
					"n ≤ ord(series) = ord(term of l) ≤ ord(term of j) = e·ord(c(m, j)) + j ≤ e·ord(c(i, j)) + j",
					ByArith(
						extreme,
						idealParts[1],
						liveParts[4],
						lParts[2].At(j),
						hyp[1],
						liveParts[3],
						liveParts[2].At(i),
						hyp[0],
						hyp[2],
						eNonnegative,
						int_ring.LessEqMulLeft.At(
							e, b.TermAs[Int]("adic_order(F, P, c(m, j))"), b.TermAs[Int]("adic_order(F, P, c(i, j))"))))
			})
	}),
})}

// AdicSeriesLinear — a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ is linear in
// its coefficients: the series of a sum of coefficient arrays is the sum of
// their series, the series of x·c is λ(x) times the series of c, and the
// series of coefficients δ placed at the single digit s is (Σᵢ λ(δᵢ)·uᵢ)·πˢ;
// series and digits with coefficients in the completion at P lie in the
// completion at W.
// The lift is additive and multiplicative, finite sums distribute, and a
// digit with zero coefficients is 0.
var AdicSeriesLinear = adicSeriesLinearThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesLinear",
	Key:  "prop_9a9e6dc217889f94",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c₁ c₂:(num → num → complex). " +
			"∀x:complex. " +
			"∀δ:(num → complex). " +
			"∀s:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
			"x ∈ adic_field(F, P).carrier",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ δ(i) ∈ adic_field(F, P).carrier",
			"s < «e»",
		},
		Conclusion: "adic_field(E, W).add(«series»(c₁), «series»(c₂)) = " +
			"«series»(λi:num. λj:num. adic_field(F, P).add(c₁(i, j), c₂(i, j))) ∧ " +
			"adic_field(E, W).mul(«lift»(x), «series»(c₁)) = " +
			"«series»(λi:num. λj:num. adic_field(F, P).mul(x, c₁(i, j))) ∧ " +
			"«series»(λi:num. λj:num. COND(j = s, δ(i), adic_field(F, P).zero)) = " +
			"adic_field(E, W).mul(«sum»(δ), «power»(s)) ∧ " +
			"«series»(c₁) ∈ adic_field(E, W).carrier ∧ " +
			"«sum»(δ) ∈ adic_field(E, W).carrier",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		images Fact,
		π *Expr[Complex],
		unit Fact,
		c1, c2 *Arrow2[Nat, Nat, Complex],
		cIn Fact,
		x *Expr[Complex],
		xIn Fact,
		δ *Arrow[Nat, Complex],
		δIn Fact,
		s *Expr[Nat],
		sBelow Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringP := field.RingOn.Read(modelP[0])
		ringW := field.RingOn.Read(fieldW)
		addMonoid := comm_ring.AddMonoidOn.Read(ringW)
		lift := chosenLift(a, extension, prime, above)
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("«e»")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digits := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		addW := a.TermAs[Op[Complex]]("adic_field(E, W).add")
		zeroW := a.TermAs[Complex]("adic_field(E, W).zero")
		xm := a.MemberOf[on.Any](x, xIn)
		liftX := a.MemberOf[on.Any](
			a.TermAs[Complex]("«lift»(x)"),
			a.Have(
				"λ(x) lies in the completion at W",
				"«lift»(x) ∈ adic_field(E, W).carrier",
				By(ring_homomorphism.MapIn.Read(lift[0]).At(xm), field.FieldRingDef)))
		setting := readDigitSetting(a, F, E, P, W, extension, prime, above, u, images, π, unit)
		terms := a.Have(
			"a lifted coefficient times uᵢ lies in the completion at W",
			Statement{
				Binders:    "∀d:(num → complex). ∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))) ∈ adic_field(E, W).carrier",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("d")
				i := b.FixAs[Nat]("i")
				hyp := b.Conjuncts(
					b.Assume(),
					"i < f",
					"d(i) lies in the completion at P")
				dm := b.MemberOf[on.Any](b.TermAs[Complex]("d(i)"), hyp[1])
				b.Show(
					"a lift times an element of the completion",
					By(
						hyp[0],
						images.At(i),
						ring_homomorphism.MapIn.Read(lift[0]).At(dm),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("«lift»(d(i))"), b.TermAs[Complex]("adic_map(E, W, u(i))")),
						field.FieldRingDef))
			}))
		digitAdd := a.Have(
			"digits add with their coefficients",
			Statement{
				Binders: "∀d g:(num → complex).",
				Hypotheses: []string{
					"∀i:num. " +
						"    i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier ∧ g(i) ∈ adic_field(F, P).carrier",
				},
				Conclusion: "adic_field(E, W).add(«sum»(d), «sum»(g)) = " +
					"«sum»(λi:num. adic_field(F, P).add(d(i), g(i)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Complex]]("d")
				b.FixAs[Fun[Nat, Complex]]("g")
				both := b.Assume()
				termwise := b.Have(
					"termwise, λ(d(i))·uᵢ + λ(g(i))·uᵢ = λ(d(i) + g(i))·uᵢ",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
						Conclusion: "adic_field(E, W).add(adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))), " +
							"    adic_field(E, W).mul(«lift»(g(i)), adic_map(E, W, u(i)))) = " +
							"adic_field(E, W).mul(«lift»(adic_field(F, P).add(d(i), g(i))), adic_map(E, W, u(i)))",
					},
					Derive(func(h *Argument) {
						i := h.FixAs[Nat]("i")
						below := h.Have(
							"i < f",
							"i < nf_rel_f(F, E, P, W)",
							BySets(h.Assume()))
						in := h.Conjuncts(
							GroupPremises(below, both.At(i)),
							"d(i) lies in the completion",
							"g(i) too")
						dm := h.MemberOf[on.Any](h.TermAs[Complex]("d(i)"), in[0])
						gm := h.MemberOf[on.Any](h.TermAs[Complex]("g(i)"), in[1])
						additive := h.Have(
							"the lift is additive",
							"«lift»(adic_field(F, P).add(d(i), g(i))) = adic_field(E, W).add(«lift»(d(i)), «lift»(g(i)))",
							By(ring_homomorphism.MapAdd.Read(lift[0]).At(dm, gm), field.FieldRingDef))
						h.Do(additive.Rw())
						h.Show(
							"products distribute",
							ByArith(
								fieldW,
								below,
								images.At(i),
								ring_homomorphism.MapIn.Read(lift[0]).At(dm),
								ring_homomorphism.MapIn.Read(lift[0]).At(gm),
								field.FieldRingDef))
					}))
				b.Show(
					"a sum of finite sums is the finite sum of the sums",
					By(
						termwise,
						both,
						terms,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumAdd.Read(addMonoid).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i)))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(g(i)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).add(adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))), "+
									"        adic_field(E, W).mul(«lift»(g(i)), adic_map(E, W, u(i))))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(adic_field(F, P).add(d(i), g(i))), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
			}))
		digitScale := a.Have(
			"λ(x) times a digit is the digit of x times its coefficients",
			Statement{
				Binders:    "∀d:(num → complex).",
				Hypotheses: []string{"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "adic_field(E, W).mul(«lift»(x), «sum»(d)) = " +
					"«sum»(λi:num. adic_field(F, P).mul(x, d(i)))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Complex]]("d")
				dIn := b.Assume()
				termwise := b.Have(
					"termwise, λ(x)·(λ(d(i))·uᵢ) = λ(x·d(i))·uᵢ",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
						Conclusion: "adic_field(E, W).mul(«lift»(x), " +
							"    adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i)))) = " +
							"adic_field(E, W).mul(«lift»(adic_field(F, P).mul(x, d(i))), adic_map(E, W, u(i)))",
					},
					Derive(func(h *Argument) {
						i := h.FixAs[Nat]("i")
						below := h.Have(
							"i < f",
							"i < nf_rel_f(F, E, P, W)",
							BySets(h.Assume()))
						in := h.Have(
							"d(i) lies in the completion at P",
							"d(i) ∈ adic_field(F, P).carrier",
							By(below, dIn.At(i)))
						dm := h.MemberOf[on.Any](h.TermAs[Complex]("d(i)"), in)
						multiplicative := h.Have(
							"the lift is multiplicative",
							"«lift»(adic_field(F, P).mul(x, d(i))) = adic_field(E, W).mul(«lift»(x), «lift»(d(i)))",
							By(ring_homomorphism.MapMul.Read(lift[0]).At(xm, dm), field.FieldRingDef))
						h.Do(multiplicative.Rw())
						h.Show(
							"products associate",
							ByArith(
								fieldW,
								liftX,
								images.At(i),
								below,
								ring_homomorphism.MapIn.Read(lift[0]).At(dm),
								field.FieldRingDef))
					}))
				b.Show(
					"products distribute over the finite sum",
					By(
						dIn,
						termwise,
						terms.At(d),
						num_segment.FiniteBelowStrict.At(f),
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(ringW)).At(
							residues,
							liftX,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(«lift»(x), adic_field(E, W).mul(«lift»(d(i)), adic_map(E, W, u(i))))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(adic_field(F, P).mul(x, d(i))), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
			}))
		outer := a.Have(
			"digit by digit, the terms of c₁ and c₂ add to the term "+
				"of c₁ + c₂, and λ(x) scales the term of c₁ to that of x·c₁",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < «e»}"},
				Conclusion: "adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j)) ∈ adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).add(adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)), " +
					"    adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j))) = " +
					"adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).add(c₁(i, j), c₂(i, j))), «power»(j)) ∧ " +
					"adic_field(E, W).mul(«lift»(x), adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j))) = " +
					"adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).mul(x, c₁(i, j))), «power»(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Have(
					"j < e",
					"j < «e»",
					BySets(b.Assume()))
				both := b.Have(
					"the coefficients of digit j lie in the completion at P",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
						},
						Conclusion: "c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
					},
					By(below, cIn))
				first := b.Have(
					"those of c₁",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c₁(i, j) ∈ adic_field(F, P).carrier",
					By(both))
				second := b.Have(
					"those of c₂",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ c₂(i, j) ∈ adic_field(F, P).carrier",
					By(both))
				d1 := b.TermAs[Fun[Nat, Complex]]("λi:num. c₁(i, j)")
				d2 := b.TermAs[Fun[Nat, Complex]]("λi:num. c₂(i, j)")
				in1 := b.Have(
					"the digit of c₁ lies in the completion at W",
					"«sum»(λi:num. c₁(i, j)) ∈ adic_field(E, W).carrier",
					By(first, setting.digitIn.At(d1)))
				in2 := b.Have(
					"the digit of c₂ lies in the completion at W",
					"«sum»(λi:num. c₂(i, j)) ∈ adic_field(E, W).carrier",
					By(second, setting.digitIn.At(d2)))
				sum := b.Have(
					"the digits add",
					"adic_field(E, W).add(«sum»(λi:num. c₁(i, j)), «sum»(λi:num. c₂(i, j))) = "+
						"«sum»(λi:num. adic_field(F, P).add(c₁(i, j), c₂(i, j)))",
					By(both, digitAdd.At(d1, d2)))
				scaled := b.Have(
					"and scale",
					"adic_field(E, W).mul(«lift»(x), «sum»(λi:num. c₁(i, j))) = "+
						"«sum»(λi:num. adic_field(F, P).mul(x, c₁(i, j)))",
					By(first, digitScale.At(d1)))
				power := b.TermAs[Complex]("«power»(j)")
				b.Show(
					"products distribute and associate",
					SplitConjAll(
						Case(
							"the term of c₁ lies in the completion",
							By(
								in1,
								setting.powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									b.TermAs[Complex]("«sum»(λi:num. c₁(i, j))"), power),
								field.FieldRingDef)),
						Case(
							"the term of c₂ lies in the completion",
							By(
								in2,
								setting.powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									b.TermAs[Complex]("«sum»(λi:num. c₂(i, j))"), power),
								field.FieldRingDef)),
						Case(
							"the terms add",
							sum.RwRev(),
							ByArith(fieldW, in1, in2, setting.powers.At(j))),
						Case(
							"the term scales",
							scaled.RwRev(),
							ByArith(fieldW, in1, liftX, setting.powers.At(j)))))
			}))
		zeroCarrier := a.Have(
			"0 lies in the completion at P",
			"adic_field(F, P).zero ∈ adic_field(F, P).carrier",
			By(comm_ring.ZeroIn.Read(ringP)))
		zeroDigit := a.Have(
			"the digit with zero coefficients is 0",
			"«sum»(λi:num. adic_field(F, P).zero) = adic_field(E, W).zero",
			By(
				a.Have(
					"each of its terms λ(0)·uᵢ is 0",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}",
						},
						Conclusion: "adic_field(E, W).mul(«lift»(adic_field(F, P).zero), adic_map(E, W, u(i))) = " +
							"adic_field(E, W).zero",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Have(
							"i < f",
							"i < nf_rel_f(F, E, P, W)",
							BySets(b.Assume()))
						liftZero := b.Have(
							"the lift keeps 0",
							"«lift»(adic_field(F, P).zero) = adic_field(E, W).zero",
							By(ring_homomorphism.MapZero.Read(lift[0])))
						b.Do(liftZero.Rw())
						b.Show(
							"0 times an element is 0",
							ByArith(fieldW, below, images.At(i)))
					})),
				num_segment.FiniteBelowStrict.At(f),
				finite_sum.ModuleSumIdentity.Read(addMonoid).At(
					residues,
					a.TermAs[Fun[Nat, Complex]](
						"λi:num. adic_field(E, W).mul(«lift»(adic_field(F, P).zero), adic_map(E, W, u(i)))")),
				field.FieldRingDef))
		placed := a.Have(
			"the terms of δ placed at s lie in the completion at W and vanish off s",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < «e»}"},
				Conclusion: "adic_field(E, W).mul(«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero)), " +
					"    «power»(j)) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"(j ≠ s ⇒ " +
					"    adic_field(E, W).mul(«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero)), «power»(j)) = " +
					"    adic_field(E, W).zero)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				b.Assume()
				column := b.TermAs[Fun[Nat, Complex]]("λi:num. COND(j = s, δ(i), adic_field(F, P).zero)")
				columnIn := b.Have(
					"its coefficients lie in the completion at P",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
						},
						Conclusion: "COND(j = s, δ(i), adic_field(F, P).zero) ∈ adic_field(F, P).carrier",
					},
					By(δIn, zeroCarrier))
				digit := b.Have(
					"so its digit lies in the completion at W",
					"«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero)) ∈ adic_field(E, W).carrier",
					By(columnIn, setting.digitIn.At(column)))
				b.Show(
					"times a power of π; off s the digit has zero coefficients",
					SplitConjAll(
						Case(
							"the term lies in the completion at W",
							By(
								digit,
								setting.powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									b.TermAs[Complex]("«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero))"),
									b.TermAs[Complex]("«power»(j)")),
								field.FieldRingDef)),
						Case(
							"off s the digit is 0",
							Derive(func(g *Argument) {
								other := g.Assume()
								vanishes := g.Have(
									"the digit has zero coefficients",
									"«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero)) = adic_field(E, W).zero",
									By(other, zeroDigit))
								g.Do(vanishes.Rw())
								g.Show(
									"0 times a power of π is 0",
									ByArith(fieldW, setting.powers.At(j)))
							}))))
			}))
		term1 := a.TermAs[Fun[Nat, Complex]](
			"λj:num. adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j))")
		a.Show(
			"each series is a finite sum over the digits, which add and scale termwise",
			Simp(Fwd(AdicDigitSeriesDef)),
			SplitConjAll(
				Case(
					"the series add",
					By(
						outer,
						num_segment.FiniteBelowStrict.At(e),
						finite_sum.ModuleSumAdd.Read(addMonoid).At(
							digits,
							term1,
							a.TermAs[Fun[Nat, Complex]]("λj:num. adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j))")),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							digits,
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. "+
									"    adic_field(E, W).add(adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)), "+
									"        adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j)))"),
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. "+
									"    adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).add(c₁(i, j), c₂(i, j))), «power»(j))")),
						field.FieldRingDef)),
				Case(
					"λ(x) distributes over the series",
					By(
						outer,
						num_segment.FiniteBelowStrict.At(e),
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(ringW)).At(digits, liftX, term1),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							digits,
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. "+
									"    adic_field(E, W).mul(«lift»(x), adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)))"),
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).mul(x, c₁(i, j))), «power»(j))")),
						field.FieldRingDef)),
				Case(
					"the series of a single digit is its term",
					By(
						placed,
						a.Have(
							"s is a digit",
							"s ∈ {j:num | j < «e»}",
							BySets(sBelow)),
						num_segment.FiniteBelowStrict.At(e),
						finite_sum.ModuleSumAtOneIndex.Read(addMonoid).At(
							digits,
							s,
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. "+
									"    adic_field(E, W).mul(«sum»(λi:num. COND(j = s, δ(i), adic_field(F, P).zero)), «power»(j))")),
						field.FieldRingDef)),
				Case(
					"the series of c₁ is a finite sum of elements of the completion",
					By(
						outer,
						num_segment.FiniteBelowStrict.At(e),
						finite_sum.ModuleSumIn.Read(addMonoid).At(digits, term1),
						field.FieldRingDef)),
				Case(
					"so is the digit of δ",
					By(δIn, setting.digitIn.At(δ)))))
	}),
})}

// AdicSeriesScale — the series of x·c is λ(x) times the series of c, for x in
// the completion at P and coefficients c in it: the scaling law among
// AdicSeriesLinear's, read with c in both places, the coefficients δ zero and
// the digit 0.
var AdicSeriesScale = adicSeriesScaleThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesScale",
	Key:  "prop_88461b6defd0291c",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c:(num → num → complex). " +
			"∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier",
			"x ∈ adic_field(F, P).carrier",
		},
		Conclusion: "adic_field(E, W).mul(«lift»(x), «series»(c)) = " +
			"«series»(λi:num. λj:num. adic_field(F, P).mul(x, c(i, j)))",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		images Fact,
		π *Expr[Complex],
		unit Fact,
		c *Arrow2[Nat, Nat, Complex],
		cIn Fact,
		x *Expr[Complex],
		xIn Fact,
	) {
		ringP := field.RingOn.Read(
			ChosenModelParts(a, ExtensionHosts(a, extension, above)[0], prime, F, P)[0])
		a.Show(
			"the scaling law, read at c twice, zero coefficients and the digit 0",
			By(GroupPremises(
				extension,
				prime,
				above,
				images,
				unit,
				a.Have(
					"the coefficients of c, twice",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "c(i, j) ∈ adic_field(F, P).carrier ∧ c(i, j) ∈ adic_field(F, P).carrier",
					},
					By(cIn)),
				xIn,
				a.Have(
					"0 lies in the completion at P",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
					By(comm_ring.ZeroIn.Read(ringP))),
				a.Have(
					"0 is a digit",
					"0 < «e»",
					By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W))),
				AdicSeriesLinear.At(
					F,
					E,
					P,
					W,
					u,
					π,
					c,
					c,
					x,
					a.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero"),
					a.TermAs[Nat]("0")))))
	}),
})}

// AdicFiniteApproximation — with u₀, …, u_{f−1} representing a basis of the
// residue field at W over that at P, and π of order 1 at W, every element y
// of 𝒪_W is, to any precision N, a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ
// with coefficients in 𝒪_P. By induction on N: write N = q·e + s with s < e
// and g = λ(ϖ^q)·πˢ, of order N for a uniformizer ϖ at P. The remainder r of
// precision N is g·z with z in 𝒪_W; a residue combination d matches z modulo
// 𝔪_W, so adding ϖ^q·d to the digit s leaves the remainder g·(z − Σᵢ λ(dᵢ)·uᵢ),
// of order at least N + 1.
var AdicFiniteApproximation = adicFiniteApproximationThm{family.Add(registry.ProofEntry{
	Name: "AdicFiniteApproximation",
	Key:  "prop_2f94f7d7c3017513",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). ∀π y:complex. ∀N:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"adic_residue_basis(F, E, P, W, u)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
			"y ∈ adic_ideal(E, W, 0)",
		},
		Conclusion: "∃c:(num → num → complex). " +
			"    (∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ " +
			"    adic_field(E, W).sub(y, «series»(c)) ∈ adic_ideal(E, W, N)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		residueBasis Fact,
		π *Expr[Complex],
		unit, order Fact,
		y *Expr[Complex],
		yIn Fact,
		N *Expr[Nat],
	) {
		residue := residueBasisParts(a, residueBasis)
		integral := residue[0]
		spanning := residue[1]
		independent := residue[2]
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		e := a.TermAs[Nat]("«e»")
		eNonzero := a.Have(
			"e is not 0",
			"«e» ≠ 0",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		setting := readDigitSetting(
			a, F, E, P, W, extension, prime, above, u, completionImages(a, integral), π, unit)
		yCarrier := a.Have(
			"y lies in the completion at W",
			"y ∈ adic_field(E, W).carrier",
			BySets(yIn, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		zeroIn := a.Have(
			"0 lies in 𝒪_P",
			"adic_field(F, P).zero ∈ adic_ideal(F, P, 0)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(comm_ring.ZeroIn.Read(ringP)))
		subringP := a.Conjuncts(
			GroupPremises(hosts[0], prime, At(AdicResidueField, F, P)),
			"𝒪_P is a subring",
			"𝒪_P is a commutative ring",
			"𝔪_P is maximal in it",
			"its residue field is a field",
			"finite",
			"with N(P) elements")[0]
		a.Induct(N)
		a.Base(
			"to precision 0 the zero coefficients serve, their series lying in 𝒪_W",
			func(b *Argument) {
				zero := b.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λj:num. adic_field(F, P).zero")
				series := b.Have(
					"the series with zero coefficients lies in 𝒪_W",
					"«series»(λi:num. λj:num. adic_field(F, P).zero) ∈ adic_ideal(E, W, 0)",
					By(
						extension,
						prime,
						above,
						integral,
						independent,
						unit,
						order,
						b.Have(
							"0 lies in the completion at P",
							"adic_field(F, P).zero ∈ adic_field(F, P).carrier",
							By(comm_ring.ZeroIn.Read(ringP))),
						AdicDigitOrder.At(F, E, P, W, u, π, zero, b.TermAs[Nat]("0"))))
				b.Take(zero)
				b.Show(
					"0 lies in 𝒪_P, and 𝒪_W is closed under differences",
					By(
						zeroIn,
						yIn,
						series,
						modelW[1],
						local_fields.AdicIdealDef,
						Read(field_completion.AdicBallClosed, fieldW).At(
							orderW,
							b.TermAs[Nat]("0"),
							y,
							b.TermAs[Complex]("«series»(λi:num. λj:num. adic_field(F, P).zero)"))))
			})
		a.Step(
			"to precision N + 1: correct the digit s of N = q·e + s by ϖ^q times a residue combination",
			func(b *Argument, ih Fact) {
				c, cParts := b.UnpackAs[Fun2[Nat, Nat, Complex]](ih, "c")
				cp := b.Conjuncts(
					cParts,
					"the coefficients lie in 𝒪_P",
					"y minus the series lies in the N-th ideal")
				q, s, division := b.Obtain2As[Nat, Nat](
					"divide N by e",
					"∃q s:num. N = q * «e» + s ∧ s < «e»",
					By(eNonzero, nat_div_mod.DivModExist.At(N, e)))
				div := b.Conjuncts(
					division,
					"N = q·e + s",
					"s < e")
				ϖ, ϖParts := b.UnpackAs[Complex](
					b.Conjuncts(
						GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
						"the completion at P is a model",
						"it has an element of order 1")[1],
					"ϖ")
				ϖp := b.Conjuncts(
					ϖParts,
					"ϖ is a unit",
					"of order 1")
				ϖIn := b.Conjuncts(
					b.Have(
						"ϖ lies in the completion at P and is not 0",
						"ϖ ∈ adic_field(F, P).carrier ∧ ϖ ≠ adic_field(F, P).zero",
						BySets(ϖp[0])),
					"ϖ lies in the completion at P",
					"ϖ is not 0")
				ϖq := b.TermAs[Complex]("monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q)")
				ϖqParts := b.Conjuncts(
					b.Have(
						"ϖ^q lies in the completion at P, nonzero of order q",
						"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q) ∈ adic_field(F, P).carrier ∧ "+
							"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q) ≠ adic_field(F, P).zero ∧ "+
							"adic_order(F, P, monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q)) = &q",
						ByArith(
							modelP[1],
							ϖp[1],
							ϖIn[0],
							ϖIn[1],
							valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, ϖ, q),
							ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(ϖ, q))),
					"ϖ^q lies in the completion at P",
					"ϖ^q is not 0",
					"ϖ^q has order q")
				ϖqIntegral := b.Have(
					"ϖ^q lies in 𝒪_P",
					"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q) ∈ adic_ideal(F, P, 0)",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					ByArith(ϖqParts[0], ϖqParts[2]))
				l, lDef := b.LetAs[Complex](
					"l", "«lift»(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q))")
				lParts := b.Conjuncts(
					b.Have(
						"its lift l lies in the completion at W, nonzero of order e·q",
						"l ∈ adic_field(E, W).carrier ∧ l ≠ adic_field(E, W).zero ∧ adic_order(E, W, l) = &«e» * &q",
						By(
							lDef,
							ϖqParts[2],
							extension,
							prime,
							above,
							b.Have(
								"ϖ^q is a unit",
								"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q) ∈ "+
									"field_units(adic_field(F, P)).carrier",
								BySets(ϖqParts[0], ϖqParts[1])),
							AdicLiftUnit.At(F, E, P, W, ϖq))),
					"l lies in the completion at W",
					"l is not 0",
					"l has order e·q")
				g, gDef := b.LetAs[Complex]("g", "adic_field(E, W).mul(l, «power»(s))")
				gParts := b.Conjuncts(
					b.Have(
						"g = l·πˢ lies in the completion at W, nonzero of order e·q + s = N",
						"g ∈ adic_field(E, W).carrier ∧ g ≠ adic_field(E, W).zero ∧ adic_order(E, W, g) = &N",
						ByArith(
							fieldW,
							gDef,
							lParts[0],
							lParts[1],
							lParts[2],
							setting.powers.At(s),
							order,
							div[0],
							orderLaw.At(l, b.TermAs[Complex]("«power»(s)")),
							comm_ring.MulIn.Read(ringW).AsFact().At(l, b.TermAs[Complex]("«power»(s)")))),
					"g lies in the completion at W",
					"g is not 0",
					"g has order N")
				gm := b.MemberOf[on.Any](g, gParts[0])
				inverseOrder := b.Conjuncts(
					GroupPremises(modelW[1], Read(valuation_order.InverseOrder, fieldW).At(orderW)),
					"1 has order 0",
					"an inverse has the opposite order")
				gInv := b.Conjuncts(
					b.Have(
						"1/g lies in the completion at W, nonzero of order −N",
						"adic_field(E, W).inv(g) ∈ adic_field(E, W).carrier ∧ "+
							"adic_field(E, W).inv(g) ≠ adic_field(E, W).zero ∧ "+
							"adic_order(E, W, adic_field(E, W).inv(g)) = -&N",
						ByArith(
							fieldW,
							gParts[0],
							gParts[1],
							gParts[2],
							inverseOrder[1].At(g),
							field.InvIn.Read(fieldW).At(gm),
							field.MulLeftInverseOn.Read(fieldW).At(gm),
							field.OneNotZeroOn.Read(fieldW))),
					"1/g lies in the completion at W",
					"1/g is not 0",
					"1/g has order −N")
				remainder := ballParts(b, b.Unfolded(cp[1], local_fields.AdicIdealDef))
				r := b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(c))")
				z, zDef := b.LetAs[Complex](
					"z", "adic_field(E, W).mul(adic_field(E, W).inv(g), adic_field(E, W).sub(y, «series»(c)))")
				zCarrier := b.Have(
					"z lies in the completion at W",
					"z ∈ adic_field(E, W).carrier",
					By(
						zDef,
						gInv[0],
						remainder[0],
						comm_ring.MulIn.Read(ringW).AsFact().At(b.TermAs[Complex]("adic_field(E, W).inv(g)"), r),
						field.FieldRingDef))
				zOrder := b.Have(
					"z is 0 or of order at least 0",
					"z = adic_field(E, W).zero ∨ &0 ≤ adic_order(E, W, z)",
					Derive(func(h *Argument) {
						h.Cases(h.TermAs[Bool]("adic_field(E, W).sub(y, «series»(c)) = adic_field(E, W).zero"))
						h.When(
							"the remainder is 0, and so is z",
							func(k *Argument, zero Fact) {
								k.Do(Left())
								k.Show(
									"1/g times 0 is 0",
									ByArith(fieldW, zDef, zero, gInv[0]))
							})
						h.Otherwise(
							"the remainder has order at least N, so z has order at least −N + N",
							func(k *Argument, nonzero Fact) {
								bound := k.Have(
									"the remainder has order at least N",
									"&N ≤ adic_order(E, W, adic_field(E, W).sub(y, «series»(c)))",
									By(nonzero, remainder[1]))
								k.Do(Right())
								k.Show(
									"orders add under products",
									ByArith(
										fieldW,
										zDef,
										nonzero,
										bound,
										remainder[0],
										gInv[0],
										gInv[1],
										gInv[2],
										orderLaw.At(b.TermAs[Complex]("adic_field(E, W).inv(g)"), r)))
							})
					}))
				zIn := b.Have(
					"z lies in 𝒪_W",
					"z ∈ adic_ideal(E, W, 0)",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					By(zCarrier, zOrder))
				d, dParts := b.ObtainAs[Fun[Nat, Complex]](
					"a residue combination matching z modulo 𝔪_W",
					"∃d:(num → complex). "+
						"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ "+
						"    adic_field(E, W).sub(z, «sum»(d)) ∈ adic_ideal(E, W, 1)",
					By(zIn, spanning.At(z)))
				dp := b.Conjuncts(
					dParts,
					"the dᵢ lie in 𝒪_P",
					"z minus the combination lies in 𝔪_W")
				placed := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. COND(j = s, d(i), adic_field(F, P).zero)")
				correction := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. " +
						"    adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), " +
						"        COND(j = s, d(i), adic_field(F, P).zero))")
				placedIntegral := b.Have(
					"d placed at the digit s has coefficients in 𝒪_P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "COND(j = s, d(i), adic_field(F, P).zero) ∈ adic_ideal(F, P, 0)",
					},
					By(dp[0], zeroIn))
				correctionIntegral := b.Have(
					"so does ϖ^q times it",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), " +
							"    COND(j = s, d(i), adic_field(F, P).zero)) ∈ " +
							"adic_ideal(F, P, 0)",
					},
					Derive(func(h *Argument) {
						i := h.FixAs[Nat]("i")
						j := h.FixAs[Nat]("j")
						below := h.Assume()
						h.Show(
							"𝒪_P is closed under products",
							By(
								below,
								subringP,
								ϖqIntegral,
								placedIntegral.At(i, j),
								comm_ring.SubringMul.At(
									h.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))"),
									h.TermAs[Set[Complex]]("adic_ideal(F, P, 0)"),
									ϖq,
									h.TermAs[Complex]("COND(j = s, d(i), adic_field(F, P).zero)")),
								field.FieldRingDef))
					}))
				integralCarrier := b.Have(
					"𝒪_P lies in the completion at P",
					"∀x:complex. x ∈ adic_ideal(F, P, 0) ⇒ x ∈ adic_field(F, P).carrier",
					BySets(local_fields.AdicIdealDef, field_completion.AdicBallDef))
				dCarrier := b.Have(
					"the dᵢ lie in the completion at P",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier",
					By(dp[0], integralCarrier))
				linear := b.Conjuncts(
					GroupPremises(
						extension,
						prime,
						above,
						setting.images,
						unit,
						b.Have(
							"the coefficients of c and of the correction lie in the completion at P",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < nf_rel_f(F, E, P, W)",
									"j < «e»",
								},
								Conclusion: "c(i, j) ∈ adic_field(F, P).carrier ∧ " +
									"adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), " +
									"    COND(j = s, d(i), adic_field(F, P).zero)) ∈ " +
									"adic_field(F, P).carrier",
							},
							By(cp[0], correctionIntegral, integralCarrier)),
						ϖqParts[0],
						dCarrier,
						div[1],
						AdicSeriesLinear.At(F, E, P, W, u, π, c, correction, ϖq, d, s)),
					"the series of c plus that of the correction is the series of the sum",
					"λ(ϖ^q) times the series of c is that of ϖ^q·c",
					"the series of d placed at s is Σᵢ λ(dᵢ)·uᵢ times πˢ",
					"the series of c lies in the completion at W",
					"so does Σᵢ λ(dᵢ)·uᵢ")
				scaledByL := b.Have(
					"l times the series of d placed at s is the series of the correction",
					"adic_field(E, W).mul(l, «series»(λi:num. λj:num. COND(j = s, d(i), adic_field(F, P).zero))) = "+
						"«series»(λi:num. λj:num. "+
						"        adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), "+
						"            COND(j = s, d(i), adic_field(F, P).zero)))",
					By(
						lDef,
						GroupPremises(
							extension,
							prime,
							above,
							setting.images,
							unit,
							b.Have(
								"the coefficients of d placed at s lie in the completion at P",
								Statement{
									Binders: "∀i j:num.",
									Hypotheses: []string{
										"i < nf_rel_f(F, E, P, W)",
										"j < «e»",
									},
									Conclusion: "COND(j = s, d(i), adic_field(F, P).zero) ∈ adic_field(F, P).carrier",
								},
								By(placedIntegral, integralCarrier)),
							ϖqParts[0],
							AdicSeriesScale.At(F, E, P, W, u, π, placed, ϖq))))
				identity := b.Have(
					"so the new remainder is g·(z − Σᵢ λ(dᵢ)·uᵢ)",
					"adic_field(E, W).sub(y, "+
						"    «series»(λi:num. λj:num. "+
						"            adic_field(F, P).add(c(i, j), "+
						"                adic_field(F, P).mul( "+
						"                    monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), "+
						"                    COND(j = s, d(i), adic_field(F, P).zero))))) = "+
						"adic_field(E, W).mul(g, adic_field(E, W).sub(z, «sum»(d)))",
					linear[0].RwRev(),
					scaledByL.RwRev(),
					linear[2].Rw(),
					ByArith(
						fieldW,
						gDef,
						zDef,
						yCarrier,
						linear[3],
						linear[4],
						lParts[0],
						setting.powers.At(s),
						gParts[0],
						gParts[1],
						lParts[1],
						gInv[0],
						field.MulLeftInverseOn.Read(fieldW).At(gm)))
				w := b.TermAs[Complex]("adic_field(E, W).sub(z, «sum»(d))")
				wParts := ballParts(b, b.Unfolded(dp[1], local_fields.AdicIdealDef))
				gBound := b.Have(
					"g is 0 or of order at least N",
					"g = adic_field(E, W).zero ∨ &N ≤ adic_order(E, W, g)",
					Right(),
					ByArith(gParts[2]))
				product := b.Have(
					"so g·(z − Σᵢ λ(dᵢ)·uᵢ) is 0 or of order at least N + 1",
					"adic_field(E, W).mul(g, adic_field(E, W).sub(z, «sum»(d))) = adic_field(E, W).zero ∨ "+
						"&N + &1 ≤ adic_order(E, W, adic_field(E, W).mul(g, adic_field(E, W).sub(z, «sum»(d))))",
					By(
						modelW[1],
						gParts[0],
						wParts[0],
						gBound,
						wParts[1],
						Read(valuation_order.OrderProductBound, fieldW).At(
							orderW, b.TermAs[Int]("&N"), b.TermAs[Int]("&1"), g, w)))
				b.Take(b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. " +
						"    adic_field(F, P).add(c(i, j), " +
						"        adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), " +
						"            COND(j = s, d(i), adic_field(F, P).zero)))"))
				b.Show(
					"the corrected coefficients lie in 𝒪_P, and the new remainder has order at least N + 1",
					SplitConjAll(
						Case(
							"𝒪_P is closed under sums",
							Derive(func(h *Argument) {
								h.FixAs[Nat]("i")
								h.FixAs[Nat]("j")
								below := h.Assume()
								h.Show(
									"c(i, j) and the correction lie in 𝒪_P",
									By(
										below,
										subringP,
										cp[0],
										correctionIntegral,
										comm_ring.SubringAdd.At(
											h.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))"),
											h.TermAs[Set[Complex]]("adic_ideal(F, P, 0)"),
											h.TermAs[Complex]("c(i, j)"),
											h.TermAs[Complex](
												"adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, q), "+
													"    COND(j = s, d(i), adic_field(F, P).zero))")),
										field.FieldRingDef))
							})),
						Case(
							"the new remainder lies in the (N + 1)-th ideal",
							identity.Rw(),
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							By(
								product,
								comm_ring.MulIn.Read(ringW).AsFact().At(g, w),
								gParts[0],
								wParts[0],
								b.Have(
									"&N + &1 = &suc(N)",
									"int_of_num(N) + int_of_num(1) = int_of_num(suc(N))",
									ByArith()),
								field.FieldRingDef))))
			})
	}),
})}

// AdicSeriesDifference — the series of c₁ − c₂ is the difference of the series
// of c₁ and c₂, both of which lie in the completion at W. A series reads its
// coefficients only at the digits below (f, e), where (c₁ − c₂) + c₂ is c₁, so
// the series of c₁ − c₂ plus that of c₂ is the series of c₁ (AdicSeriesLinear).
var AdicSeriesDifference = adicSeriesDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesDifference",
	Key:  "prop_40c98f7bed7a5df8",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c₁ c₂:(num → num → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«series»(λi:num. λj:num. adic_field(F, P).sub(c₁(i, j), c₂(i, j))) = " +
			"adic_field(E, W).sub(«series»(c₁), «series»(c₂)) ∧ " +
			"«series»(c₁) ∈ adic_field(E, W).carrier ∧ " +
			"«series»(c₂) ∈ adic_field(E, W).carrier",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		images Fact,
		π *Expr[Complex],
		unit Fact,
		c1, c2 *Arrow2[Nat, Nat, Complex],
		both Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		addW := a.TermAs[Op[Complex]]("adic_field(E, W).add")
		zeroW := a.TermAs[Complex]("adic_field(E, W).zero")
		congruence := a.Have(
			"a series reads its coefficients only at the digits below (f, e)",
			Statement{
				Binders: "∀c d:(num → num → complex).",
				Hypotheses: []string{
					"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) = d(i, j)",
				},
				Conclusion: "«series»(c) = «series»(d)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun2[Nat, Nat, Complex]]("c")
				b.FixAs[Fun2[Nat, Nat, Complex]]("d")
				agree := b.Assume()
				digits := b.Have(
					"at each digit j, the combinations Σᵢ λ(c(i, j))·uᵢ and Σᵢ λ(d(i, j))·uᵢ agree termwise",
					"∀j:num. j < «e» ⇒ «sum»(λi:num. c(i, j)) = «sum»(λi:num. d(i, j))",
					Derive(func(g *Argument) {
						g.FixAs[Nat]("j")
						below := g.Assume()
						g.Show(
							"the coefficients agree below f",
							By(
								agree,
								below,
								finite_sum.ModuleSumCongruence.At(
									addW,
									zeroW,
									g.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}"),
									g.TermAs[Fun[Nat, Complex]](
										"λi:num. adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i)))"),
									g.TermAs[Fun[Nat, Complex]](
										"λi:num. adic_field(E, W).mul(«lift»(d(i, j)), adic_map(E, W, u(i)))"))))
					}))
				b.Show(
					"and so do the series, their sums over the digits",
					Simp(Fwd(AdicDigitSeriesDef)),
					BySets(
						digits,
						finite_sum.ModuleSumCongruence.At(
							addW,
							zeroW,
							b.TermAs[Set[Nat]]("{j:num | j < «e»}"),
							b.TermAs[Fun[Nat, Complex]]("λj:num. adic_field(E, W).mul(«sum»(λi:num. c(i, j)), «power»(j))"),
							b.TermAs[Fun[Nat, Complex]]("λj:num. adic_field(E, W).mul(«sum»(λi:num. d(i, j)), «power»(j))"))))
			}))
		one := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).one"),
			a.Have(
				"1 lies in the completion at P",
				"adic_field(F, P).one ∈ adic_field(F, P).carrier",
				By(comm_ring.OneIn.Read(ringP))))
		zeroDigit := a.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero")
		zeroCarrier := a.Have(
			"0 lies in the completion at P",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
			By(comm_ring.ZeroIn.Read(ringP)))
		ePositive := a.Have(
			"0 is a digit",
			"0 < «e»",
			By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		zero := a.TermAs[Nat]("0")
		entries := a.Have(
			"the entries of c₁ − c₂ lie in the completion at P",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < «e»",
				},
				Conclusion: "adic_field(F, P).sub(c₁(i, j), c₂(i, j)) ∈ adic_field(F, P).carrier ∧ " +
					"c₂(i, j) ∈ adic_field(F, P).carrier",
			},
			By(both, comm_ring.SubIn.Read(ringP), field.FieldRingDef))
		agree := a.Have(
			"(c₁ − c₂) + c₂ is c₁ at every digit",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < «e»",
				},
				Conclusion: "adic_field(F, P).add(adic_field(F, P).sub(c₁(i, j), c₂(i, j)), c₂(i, j)) = c₁(i, j)",
			},
			Derive(func(g *Argument) {
				i := g.FixAs[Nat]("i")
				j := g.FixAs[Nat]("j")
				below := g.Assume()
				g.Show(
					"in the completion at P",
					ByArith(fieldP, below, both.At(i, j)))
			}))
		difference := a.TermAs[Fun2[Nat, Nat, Complex]](
			"λi:num. λj:num. adic_field(F, P).sub(c₁(i, j), c₂(i, j))")
		added := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				images,
				unit,
				entries,
				one,
				zeroCarrier,
				ePositive,
				AdicSeriesLinear.At(F, E, P, W, u, π, difference, c2, one, zeroDigit, zero)),
			"the series of c₁ − c₂ plus that of c₂ is the series of (c₁ − c₂) + c₂",
			"a scaling",
			"a single digit",
			"the series of c₁ − c₂ lies in the completion at W",
			"a digit lies in it")
		members := a.Have(
			"the series of c₁ and of c₂ lie in the completion at W",
			"«series»(c₁) ∈ adic_field(E, W).carrier ∧ «series»(c₂) ∈ adic_field(E, W).carrier",
			By(
				extension,
				prime,
				above,
				images,
				unit,
				both,
				one,
				zeroCarrier,
				ePositive,
				AdicSeriesLinear.At(F, E, P, W, u, π, c1, c2, one, zeroDigit, zero),
				AdicSeriesLinear.At(F, E, P, W, u, π, c2, c1, one, zeroDigit, zero)))
		a.Show(
			"so the series of c₁ − c₂ is that of c₁ less that of c₂",
			SplitConjAll(
				Case(
					"the difference",
					ByArith(
						fieldW,
						added[0],
						added[3],
						members,
						agree,
						congruence.At(
							a.TermAs[Fun2[Nat, Nat, Complex]](
								"λi:num. λj:num. adic_field(F, P).add(adic_field(F, P).sub(c₁(i, j), c₂(i, j)), c₂(i, j))"),
							c1))),
				Case(
					"the series of c₁ lies in the completion",
					By(members)),
				Case(
					"so does that of c₂",
					By(members))))
	}),
})}

// AdicIntegralSpan — with u₀, …, u_{f−1} representing a basis of the residue
// field at W over that at P, and π of order 1 at W, every y of 𝒪_W is a series
// Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ with coefficients in 𝒪_P. The
// approximations of precision N have coefficients agreeing to precision k from
// N = e·k on, by AdicDigitOrder applied to their difference; so each
// coefficient converges in the complete completion at P, and the series of the
// limits differs from y by an element of every ideal, which is 0.
var AdicIntegralSpan = adicIntegralSpanThm{family.Add(registry.ProofEntry{
	Name: "AdicIntegralSpan",
	Key:  "prop_983f42867f0ba297",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). ∀π y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"adic_residue_basis(F, E, P, W, u)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
			"y ∈ adic_ideal(E, W, 0)",
		},
		Conclusion: "∃c:(num → num → complex). " +
			"    (∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ " +
			"    y = «series»(c)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		residueBasis Fact,
		π *Expr[Complex],
		unit, order Fact,
		y *Expr[Complex],
		yIn Fact,
	) {
		residue := residueBasisParts(a, residueBasis)
		integral := residue[0]
		independent := residue[2]
		images := completionImages(a, integral)
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		e := a.TermAs[Int]("&«e»")
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(«e») ∧ int_of_num(1) ≤ int_of_num(«e»)",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		yCarrier := a.Have(
			"y lies in the completion at W",
			"y ∈ adic_field(E, W).carrier",
			BySets(yIn, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		integralCarrier := a.Have(
			"𝒪_P lies in the completion at P",
			"∀x:complex. x ∈ adic_ideal(F, P, 0) ⇒ x ∈ adic_field(F, P).carrier",
			BySets(local_fields.AdicIdealDef, field_completion.AdicBallDef))
		ePositive := a.Have(
			"0 is a digit",
			"0 < «e»",
			By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		fieldWTerm := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		approximants := a.Have(
			"y has a series approximation with coefficients in 𝒪_P to every precision",
			"∀N:num. ∃c:(num → num → complex). "+
				"    (∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ "+
				"    adic_field(E, W).sub(y, «series»(c)) ∈ adic_ideal(E, W, N)",
			a.ForEach(func(N *Expr[Nat]) Action {
				return By(
					extension,
					prime,
					above,
					residueBasis,
					unit,
					order,
					yIn,
					AdicFiniteApproximation.At(F, E, P, W, u, π, y, N))
			}))
		_, chosen := a.ObtainAs[Fun3[Nat, Nat, Nat, Complex]](
			"choose one, C(N), for each precision N",
			"∃C:(num → num → num → complex). ∀N:num. "+
				"    (∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ C(N, i, j) ∈ adic_ideal(F, P, 0)) ∧ "+
				"    adic_field(E, W).sub(y, «series»(C(N))) ∈ adic_ideal(E, W, N)",
			By(approximants))
		entries := a.Have(
			"the coefficients of the approximations lie in the completion at P",
			Statement{
				Binders: "∀N i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < «e»",
				},
				Conclusion: "C(N, i, j) ∈ adic_ideal(F, P, 0) ∧ C(N, i, j) ∈ adic_field(F, P).carrier",
			},
			By(chosen, integralCarrier))
		precision := a.Have(
			"a coefficient d with e·ord(d) + j ≥ e·k, j below e, lies in the k-th ideal at P",
			Statement{
				Binders: "∀d:complex. ∀j k:num.",
				Hypotheses: []string{
					"d ∈ adic_field(F, P).carrier",
					"j < «e»",
					"d ≠ adic_field(F, P).zero ⇒ &(«e» * k) ≤ &«e» * adic_order(F, P, d) + &j",
				},
				Conclusion: "d ∈ adic_ideal(F, P, k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("d")
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				hyp := b.Conjuncts(
					b.Assume(),
					"d lies in the completion",
					"j < e",
					"the bound")
				b.Do(Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)))
				b.Cases(b.TermAs[Bool]("d = adic_field(F, P).zero"))
				b.When(
					"d is 0",
					func(g *Argument, zero Fact) {
						g.Show(
							"0 lies in every ideal",
							By(hyp[0], zero))
					})
				b.Otherwise(
					"d is not 0: were its order below k, e·ord(d) + j would fall below e·k",
					func(g *Argument, nonzero Fact) {
						bound := g.Have(
							"e·ord(d) + j ≥ e·k",
							"&(«e» * k) ≤ &«e» * adic_order(F, P, d) + &j",
							By(nonzero, hyp[2]))
						g.Cases(g.TermAs[Bool]("&k ≤ adic_order(F, P, d)"))
						g.When(
							"ord(d) ≥ k",
							func(h *Argument, large Fact) {
								h.Show(
									"d lies in the k-th ideal",
									By(hyp[0], large))
							})
						g.Otherwise(
							"ord(d) + 1 ≤ k would give e·ord(d) + j < e·ord(d) + e ≤ e·k",
							func(h *Argument, small Fact) {
								below := h.Have(
									"ord(d) + 1 ≤ k",
									"adic_order(F, P, d) + &1 ≤ &k",
									ByArith(small))
								h.Show(
									"a contradiction",
									ByArith(
										bound,
										below,
										hyp[1],
										eBounds,
										int_ring.LessEqMulLeft.At(e, h.TermAs[Int]("adic_order(F, P, d) + &1"), h.TermAs[Int]("&k"))))
							})
					})
			}))
		cauchy := a.Have(
			"from precision e·k on, the approximations agree coefficientwise to precision k",
			Statement{
				Binders:    "∀k M N:num.",
				Hypotheses: []string{"«e» * k ≤ M", "«e» * k ≤ N"},
				Conclusion: "∀i j:num. " +
					"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ " +
					"    adic_field(F, P).sub(C(M, i, j), C(N, i, j)) ∈ adic_ideal(F, P, k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				M := b.FixAs[Nat]("M")
				N := b.FixAs[Nat]("N")
				bounds := b.Conjuncts(
					b.Assume(),
					"e·k ≤ M",
					"e·k ≤ N")
				ek := b.TermAs[Nat]("«e» * k")
				cM := b.TermAs[Fun2[Nat, Nat, Complex]]("C(M)")
				cN := b.TermAs[Fun2[Nat, Nat, Complex]]("C(N)")
				both := b.Have(
					"the coefficients of C(M) and C(N) lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "C(M, i, j) ∈ adic_field(F, P).carrier ∧ C(N, i, j) ∈ adic_field(F, P).carrier",
					},
					By(entries))
				diff := b.Conjuncts(
					GroupPremises(
						extension, prime, above, images, unit, both, AdicSeriesDifference.At(F, E, P, W, u, π, cM, cN)),
					"the series of the difference is the difference of the series",
					"the series of C(M) lies in the completion",
					"so does that of C(N)")
				nearM := b.Have(
					"y is within precision e·k of the series of C(M)",
					"adic_field(E, W).sub(y, «series»(C(M))) ∈ adic_ideal(E, W, «e» * k)",
					By(
						bounds[0],
						chosen.At(M),
						local_fields.AdicIdealDef,
						field_completion.AdicBallMono.At(
							fieldWTerm, orderW, ek, M, b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(M)))"))))
				nearN := b.Have(
					"and of the series of C(N)",
					"adic_field(E, W).sub(y, «series»(C(N))) ∈ adic_ideal(E, W, «e» * k)",
					By(
						bounds[1],
						chosen.At(N),
						local_fields.AdicIdealDef,
						field_completion.AdicBallMono.At(
							fieldWTerm, orderW, ek, N, b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(N)))"))))
				gap := b.Have(
					"so the two series are within precision e·k of each other",
					"adic_field(E, W).sub(adic_field(E, W).sub(y, «series»(C(N))), "+
						"    adic_field(E, W).sub(y, «series»(C(M)))) ∈ "+
						"adic_ideal(E, W, «e» * k)",
					By(
						modelW[1],
						nearM,
						nearN,
						local_fields.AdicIdealDef,
						Read(field_completion.AdicBallClosed, fieldW).At(
							orderW,
							ek,
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(N)))"),
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(M)))"))))
				regroup := b.Have(
					"(y − S(C(N))) − (y − S(C(M))) = S(C(M)) − S(C(N))",
					"adic_field(E, W).sub(«series»(C(M)), «series»(C(N))) = "+
						"adic_field(E, W).sub(adic_field(E, W).sub(y, «series»(C(N))), "+
						"    adic_field(E, W).sub(y, «series»(C(M))))",
					ByArith(fieldW, yCarrier, diff[1], diff[2]))
				seriesGap := b.Have(
					"the series of the difference lies in the ideal of precision e·k",
					"«series»(λi:num. λj:num. adic_field(F, P).sub(C(M, i, j), C(N, i, j))) ∈ "+
						"adic_ideal(E, W, «e» * k)",
					diff[0].Rw(),
					regroup.Rw(),
					By(gap))
				differenceIn := b.Have(
					"the entries of the difference lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "adic_field(F, P).sub(C(M, i, j), C(N, i, j)) ∈ adic_field(F, P).carrier",
					},
					By(both, comm_ring.SubIn.Read(ringP), field.FieldRingDef))
				bound := b.Have(
					"every nonzero entry d of the difference has e·ord(d) + j ≥ e·k",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
							"adic_field(F, P).sub(C(M, i, j), C(N, i, j)) ≠ adic_field(F, P).zero",
						},
						Conclusion: "&(«e» * k) ≤ " +
							"&«e» * adic_order(F, P, adic_field(F, P).sub(C(M, i, j), C(N, i, j))) + &j",
					},
					By(
						extension,
						prime,
						above,
						integral,
						independent,
						unit,
						order,
						differenceIn,
						seriesGap,
						AdicDigitOrder.At(
							F,
							E,
							P,
							W,
							u,
							π,
							b.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λj:num. adic_field(F, P).sub(C(M, i, j), C(N, i, j))"),
							ek)))
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				b.Show(
					"so C(M, i, j) − C(N, i, j) lies in the k-th ideal",
					By(
						below[0],
						below[1],
						differenceIn.At(i, j),
						bound.At(i, j),
						precision.At(
							b.TermAs[Complex]("adic_field(F, P).sub(C(M, i, j), C(N, i, j))"), j, b.TermAs[Nat]("k"))))
			}))
		limits := a.Have(
			"each coefficient sequence converges in the completion at P, which is complete",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "j < «e»"},
				Conclusion: "∃x:complex. " +
					"    x ∈ adic_field(F, P).carrier ∧ " +
					"    (∀n:num. ∃m:num. ∀N:num. " +
					"        m ≤ N ⇒ " +
					"        adic_field(F, P).sub(C(N, i, j), x) ∈ adic_ball(adic_field(F, P), adic_order(F, P), n))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				sequence := b.TermAs[Fun[Nat, Complex]]("λN:num. C(N, i, j)")
				inField := b.Have(
					"its terms lie in the completion at P",
					"∀N:num. C(N, i, j) ∈ adic_field(F, P).carrier",
					By(below[0], below[1], entries))
				isCauchy := b.Have(
					"it is Cauchy: from e·n on, its terms agree to precision n",
					"∀n:num. ∃m:num. ∀M N:num. "+
						"    m ≤ M ∧ m ≤ N ⇒ "+
						"    adic_field(F, P).sub(C(M, i, j), C(N, i, j)) ∈ "+
						"    adic_ball(adic_field(F, P), adic_order(F, P), n)",
					Derive(func(g *Argument) {
						n := g.FixAs[Nat]("n")
						g.Take(g.TermAs[Nat]("«e» * n"))
						M := g.FixAs[Nat]("M")
						N := g.FixAs[Nat]("N")
						bounds := g.Assume()
						g.Show(
							"by the agreement of the approximations",
							Simp(Rev(local_fields.AdicIdealDef)),
							By(bounds, below[0], below[1], cauchy.At(n, M, N)))
					}))
				x, converges := b.ObtainAs[Complex](
					"so it converges, the completion at P being complete",
					"∃x:complex. adic_converges(adic_field(F, P), adic_order(F, P), λN:num. C(N, i, j), x)",
					By(inField, isCauchy, modelP[5].At(sequence)))
				limitParts := b.Conjuncts(
					b.Unfolded(converges, field_completion.AdicConvergesDef),
					"its limit x lies in the completion at P",
					"x less the terms tends to 0")
				b.Take(x)
				b.Show(
					"and the terms less x tend to 0 as well, the balls being closed under negation",
					SplitConjAll(
						Case(
							"x lies in the completion at P",
							By(limitParts[0])),
						Case(
							"C(N, i, j) − x is −(x − C(N, i, j))",
							Derive(func(g *Argument) {
								n := g.FixAs[Nat]("n")
								_, near := g.UnpackAs[Nat](limitParts[1].At(n), "m")
								g.Take(g.TermAs[Nat]("m"))
								N := g.FixAs[Nat]("N")
								late := g.Assume()
								difference := g.TermAs[Complex]("adic_field(F, P).sub(x, C(N, i, j))")
								flip := g.Have(
									"C(N, i, j) − x = −(x − C(N, i, j))",
									"adic_field(F, P).sub(C(N, i, j), x) = adic_field(F, P).neg(adic_field(F, P).sub(x, C(N, i, j)))",
									ByArith(fieldP, inField.At(N), limitParts[0]))
								g.Do(flip.Rw())
								g.Show(
									"the ball is closed under negation",
									By(
										modelP[1],
										near.At(N),
										late,
										Read(field_completion.AdicBallClosed, fieldP).At(orderP, n, difference, difference)))
							}))))
			}))
		L, limit := a.ObtainAs[Fun2[Nat, Nat, Complex]](
			"choose the limits L(i, j)",
			"∃L:(num → num → complex). ∀i j:num. "+
				"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ "+
				"    L(i, j) ∈ adic_field(F, P).carrier ∧ "+
				"    (∀n:num. ∃m:num. ∀N:num. "+
				"        m ≤ N ⇒ "+
				"        adic_field(F, P).sub(C(N, i, j), L(i, j)) ∈ "+
				"        adic_ball(adic_field(F, P), adic_order(F, P), n))",
			By(limits))
		rate := a.Have(
			"from precision e·k on, the approximations are within precision k of the limits",
			Statement{
				Binders:    "∀k N:num.",
				Hypotheses: []string{"«e» * k ≤ N"},
				Conclusion: "∀i j:num. " +
					"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ " +
					"    adic_field(F, P).sub(C(N, i, j), L(i, j)) ∈ adic_ideal(F, P, k)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				N := b.FixAs[Nat]("N")
				bound := b.Assume()
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				limitParts := b.Conjuncts(
					GroupPremises(below[0], below[1], limit.At(i, j)),
					"L(i, j) lies in the completion at P",
					"C(N, i, j) converges to it")
				_, far := b.UnpackAs[Nat](limitParts[1].At(k), "m")
				M := b.TermAs[Nat]("«e» * k + m")
				nearLimit := b.Have(
					"C(e·k + m, i, j) is within precision k of L(i, j)",
					"adic_field(F, P).sub(C(«e» * k + m, i, j), L(i, j)) ∈ adic_ideal(F, P, k)",
					By(
						far.At(M),
						local_fields.AdicIdealDef,
						b.Have(
							"m ≤ e·k + m",
							"m ≤ «e» * k + m",
							ByArith())))
				nearOther := b.Have(
					"C(N, i, j) and C(e·k + m, i, j) agree to precision k",
					"adic_field(F, P).sub(C(N, i, j), C(«e» * k + m, i, j)) ∈ adic_ideal(F, P, k)",
					By(
						bound,
						below[0],
						below[1],
						cauchy.At(k, N, M),
						b.Have(
							"e·k ≤ e·k + m",
							"«e» * k ≤ «e» * k + m",
							ByArith())))
				split := b.Have(
					"C(N, i, j) − L(i, j) is the sum of the two differences",
					"adic_field(F, P).sub(C(N, i, j), L(i, j)) = "+
						"adic_field(F, P).add(adic_field(F, P).sub(C(N, i, j), C(«e» * k + m, i, j)), "+
						"    adic_field(F, P).sub(C(«e» * k + m, i, j), L(i, j)))",
					ByArith(fieldP, entries.At(N, i, j), entries.At(M, i, j), below[0], below[1], limitParts[0]))
				b.Do(split.Rw())
				b.Show(
					"the k-th ideal is closed under sums",
					By(
						modelP[1],
						nearOther,
						nearLimit,
						local_fields.AdicIdealDef,
						Read(field_completion.AdicBallClosed, fieldP).At(
							orderP,
							k,
							b.TermAs[Complex]("adic_field(F, P).sub(C(N, i, j), C(«e» * k + m, i, j))"),
							b.TermAs[Complex]("adic_field(F, P).sub(C(«e» * k + m, i, j), L(i, j))"))))
			}))
		limitIntegral := a.Have(
			"the limits lie in 𝒪_P",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ L(i, j) ∈ adic_ideal(F, P, 0)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				zero := b.TermAs[Nat]("0")
				close := b.Have(
					"C(0, i, j) − L(i, j) lies in 𝒪_P",
					"adic_field(F, P).sub(C(0, i, j), L(i, j)) ∈ adic_ideal(F, P, 0)",
					By(
						below[0],
						below[1],
						rate.At(zero, zero),
						b.Have(
							"e·0 ≤ 0",
							"«e» * 0 ≤ 0",
							ByArith())))
				limitParts := b.Conjuncts(
					GroupPremises(below[0], below[1], limit.At(i, j)),
					"L(i, j) lies in the completion at P",
					"C(N, i, j) converges to it")
				back := b.Have(
					"L(i, j) = C(0, i, j) − (C(0, i, j) − L(i, j))",
					"L(i, j) = adic_field(F, P).sub(C(0, i, j), adic_field(F, P).sub(C(0, i, j), L(i, j)))",
					ByArith(fieldP, entries.At(zero, i, j), below[0], below[1], limitParts[0]))
				b.Show(
					"𝒪_P is closed under differences",
					By(
						back,
						close,
						entries.At(zero, i, j),
						below[0],
						below[1],
						modelP[1],
						local_fields.AdicIdealDef,
						Read(field_completion.AdicBallClosed, fieldP).At(
							orderP,
							zero,
							b.TermAs[Complex]("C(0, i, j)"),
							b.TermAs[Complex]("adic_field(F, P).sub(C(0, i, j), L(i, j))"))))
			}))
		limitsIn := a.Have(
			"the limits lie in the completion at P",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < «e»",
				},
				Conclusion: "L(i, j) ∈ adic_field(F, P).carrier ∧ L(i, j) ∈ adic_field(F, P).carrier",
			},
			By(limit))
		seriesL := a.Conjuncts(
			GroupPremises(
				extension, prime, above, images, unit, limitsIn, AdicSeriesDifference.At(F, E, P, W, u, π, L, L)),
			"the series of L minus itself",
			"the series of L lies in the completion at W",
			"so does it")[1]
		everyIdeal := a.Have(
			"y minus the series of the limits lies in every ideal",
			"∀n:num. adic_field(E, W).sub(y, «series»(L)) ∈ adic_ideal(E, W, n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				N := b.TermAs[Nat]("«e» * n")
				cN := b.TermAs[Fun2[Nat, Nat, Complex]]("C(«e» * n)")
				both := b.Have(
					"the coefficients of C(e·n) and of L lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "C(«e» * n, i, j) ∈ adic_field(F, P).carrier ∧ L(i, j) ∈ adic_field(F, P).carrier",
					},
					By(entries, limit))
				diff := b.Conjuncts(
					GroupPremises(
						extension, prime, above, images, unit, both, AdicSeriesDifference.At(F, E, P, W, u, π, cN, L)),
					"the series of the difference is the difference of the series",
					"the series of C(e·n) lies in the completion",
					"so does that of L")
				approx := b.Have(
					"y is within precision n of the series of C(e·n)",
					"adic_field(E, W).sub(y, «series»(C(«e» * n))) ∈ adic_ideal(E, W, n)",
					By(
						chosen.At(N),
						local_fields.AdicIdealDef,
						b.Have(
							"n ≤ e·n",
							"n ≤ «e» * n",
							ByArith(ePositive)),
						field_completion.AdicBallMono.At(
							fieldWTerm,
							orderW,
							n,
							N,
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(«e» * n)))"))))
				tailIn := b.Have(
					"the entries of C(e·n) − L lie in the completion at P, and are 0 or of order at least n",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)) ∈ adic_field(F, P).carrier ∧ " +
							"(adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)) ≠ adic_field(F, P).zero ⇒ " +
							"    &n ≤ &«e» * adic_order(F, P, adic_field(F, P).sub(C(«e» * n, i, j), L(i, j))) + &j)",
					},
					Derive(func(g *Argument) {
						g.FixAs[Nat]("i")
						g.FixAs[Nat]("j")
						below := g.Assume()
						close := ballParts(g, g.Unfolded(g.Have(
							"the entry lies in the n-th ideal at P",
							"adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)) ∈ adic_ideal(F, P, n)",
							By(
								below,
								rate.At(n, N),
								g.Have(
									"e·n ≤ e·n",
									"«e» * n ≤ «e» * n",
									ByArith()))),
							local_fields.AdicIdealDef))
						g.Show(
							"so it is 0 or of order at least n, and n ≤ ord ≤ e·ord + j",
							SplitConjAll(
								Case(
									"it lies in the completion",
									By(close[0])),
								Case(
									"a nonzero entry meets the bound",
									Derive(func(h *Argument) {
										nonzero := h.Assume()
										large := h.Have(
											"its order is at least n",
											"&n ≤ adic_order(F, P, adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)))",
											By(nonzero, close[1]))
										order := h.TermAs[Int](
											"adic_order(F, P, adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)))")
										h.Show(
											"e ≥ 1 and the order is nonnegative",
											ByArith(
												large,
												eBounds,
												h.Have(
													"the order is nonnegative",
													"&0 ≤ adic_order(F, P, adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)))",
													ByArith(large)),
												int_ring.LessEqMulLeft.At(order, h.TermAs[Int]("&1"), e)))
									}))))
					}))
				tail := b.Have(
					"so the series of C(e·n) − L lies in the n-th ideal at W",
					"«series»(λi:num. λj:num. adic_field(F, P).sub(C(«e» * n, i, j), L(i, j))) ∈ adic_ideal(E, W, n)",
					By(
						extension,
						prime,
						above,
						integral,
						independent,
						unit,
						order,
						tailIn,
						AdicDigitOrder.At(
							F,
							E,
							P,
							W,
							u,
							π,
							b.TermAs[Fun2[Nat, Nat, Complex]](
								"λi:num. λj:num. adic_field(F, P).sub(C(«e» * n, i, j), L(i, j))"),
							n)))
				split := b.Have(
					"y − S(L) = (y − S(C(e·n))) + S(C(e·n) − L)",
					"adic_field(E, W).sub(y, «series»(L)) = "+
						"adic_field(E, W).add(adic_field(E, W).sub(y, «series»(C(«e» * n))), "+
						"    «series»(λi:num. λj:num. adic_field(F, P).sub(C(«e» * n, i, j), L(i, j))))",
					diff[0].Rw(),
					ByArith(fieldW, yCarrier, diff[1], diff[2]))
				b.Do(split.Rw())
				b.Show(
					"the n-th ideal is closed under sums",
					By(
						modelW[1],
						approx,
						tail,
						local_fields.AdicIdealDef,
						Read(field_completion.AdicBallClosed, fieldW).At(
							orderW,
							n,
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(«e» * n)))"),
							b.TermAs[Complex](
								"«series»(λi:num. λj:num. adic_field(F, P).sub(C(«e» * n, i, j), L(i, j)))"))))
			}))
		vanishes := a.Have(
			"an element of every ideal is 0",
			"adic_field(E, W).sub(y, «series»(L)) = adic_field(E, W).zero",
			Derive(func(b *Argument) {
				nonzero := b.SupposeNot()
				first := ballParts(b, b.Unfolded(everyIdeal.At(b.TermAs[Nat]("0")), local_fields.AdicIdealDef))
				order := b.TermAs[Int]("adic_order(E, W, adic_field(E, W).sub(y, «series»(L)))")
				nonnegative := b.Have(
					"it has order at least 0",
					"&0 ≤ adic_order(E, W, adic_field(E, W).sub(y, «series»(L)))",
					By(nonzero, first[1]))
				beyond := ballParts(b, b.Unfolded(
					everyIdeal.At(
						b.TermAs[Nat]("num_of_int(adic_order(E, W, adic_field(E, W).sub(y, «series»(L)))) + 1")),
					local_fields.AdicIdealDef))
				b.Show(
					"but not at least its order plus 1",
					ByArith(
						b.Have(
							"its order is at least its own order plus 1",
							"&(num_of_int(adic_order(E, W, adic_field(E, W).sub(y, «series»(L)))) + 1) ≤ "+
								"adic_order(E, W, adic_field(E, W).sub(y, «series»(L)))",
							By(nonzero, beyond[1])),
						nonnegative,
						int_embed.NumOfIntSection.At(order)))
			}))
		a.Take(L)
		a.Show(
			"the limits lie in 𝒪_P, and their series is y",
			SplitConjAll(
				Case(
					"the limits lie in 𝒪_P",
					By(limitIntegral)),
				Case(
					"y − S(L) = 0",
					ByArith(fieldW, vanishes, yCarrier, seriesL))))
	}),
})}

// AdicSeriesUnique — with u₀, …, u_{f−1} as in AdicResidueLeastOrder and π of
// order 1 at W, two series with coefficients in the completion at P agree only
// when their coefficients do. The series of the difference of the
// coefficients is 0, which lies in every ideal; by AdicDigitOrder a nonzero
// coefficient d at digit j would then have e·ord(d) + j above every number.
var AdicSeriesUnique = adicSeriesUniqueThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesUnique",
	Key:  "prop_1e21fad130279426",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c₁ c₂:(num → num → complex). " +
			"∀k l:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"∀d:(num → complex). " +
				"    (∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 0)) ∧ " +
				"    «sum»(d) ∈ adic_ideal(E, W, 1) ⇒ " +
				"    ∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_ideal(F, P, 1)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
			"«series»(c₁) = «series»(c₂)",
			"k < nf_rel_f(F, E, P, W)",
			"l < «e»",
		},
		Conclusion: "c₁(k, l) = c₂(k, l)",
		Abbrev: Abbrev{
			{Name: "difference", Text: "λi:num. λj:num. adic_field(F, P).sub(c₁(i, j), c₂(i, j))"},
			{Name: "bound", Text: "&«e» * adic_order(F, P, «difference»(k, l)) + &l"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral, independent Fact,
		π *Expr[Complex],
		unit, order Fact,
		c1, c2 *Arrow2[Nat, Nat, Complex],
		both, same Fact,
		k, l *Expr[Nat],
		kBelow, lBelow Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		ringP := field.RingOn.Read(fieldP)
		diff := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				completionImages(a, integral),
				unit,
				both,
				AdicSeriesDifference.At(F, E, P, W, u, π, c1, c2)),
			"the series of the difference is the difference of the series",
			"the series of c₁ lies in the completion at W",
			"so does that of c₂")
		vanishes := a.Have(
			"so the series of the difference is 0",
			"«series»(«difference») = adic_field(E, W).zero",
			diff[0].Rw(),
			ByArith(modelW[0], same, diff[1], diff[2]))
		entries := a.Have(
			"the entries of the difference lie in the completion at P",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ «difference»(i, j) ∈ adic_field(F, P).carrier",
			By(both, comm_ring.SubIn.Read(ringP), field.FieldRingDef))
		parts := a.Conjuncts(
			GroupPremises(kBelow, lBelow, both.At(k, l)),
			"c₁(k, l) lies in the completion",
			"so does c₂(k, l)")
		zero := a.Have(
			"the entry of the difference at (k, l) is 0",
			"«difference»(k, l) = adic_field(F, P).zero",
			Derive(func(b *Argument) {
				nonzero := b.SupposeNot()
				bound := b.TermAs[Int]("«bound»")
				n := b.TermAs[Nat]("num_of_int(«bound») + 1")
				exceeds := b.Have(
					"the bound for precision n fails at (k, l)",
					"«bound» < &(num_of_int(«bound») + 1)",
					Derive(func(g *Argument) {
						g.Cases(g.TermAs[Bool]("&0 ≤ «bound»"))
						g.When(
							"a nonnegative bound is num_of_int of itself",
							func(h *Argument, nonnegative Fact) {
								h.Show(
									"x < x + 1",
									ByArith(nonnegative, int_embed.NumOfIntSection.At(bound)))
							})
						g.Otherwise(
							"a negative bound is below every number",
							func(h *Argument, negative Fact) {
								h.Show(
									"x < 0 ≤ n",
									ByArith(negative))
							})
					}))
				large := b.Have(
					"yet the series of the difference, 0, lies in the n-th ideal, so the bound holds there",
					"&(num_of_int(«bound») + 1) ≤ «bound»",
					By(
						nonzero,
						kBelow,
						lBelow,
						extension,
						prime,
						above,
						integral,
						independent,
						unit,
						order,
						entries,
						b.Have(
							"0 lies in the n-th ideal",
							"«series»(«difference») ∈ adic_ideal(E, W, num_of_int(«bound») + 1)",
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							By(vanishes, diff[1], comm_ring.ZeroIn.Read(field.RingOn.Read(modelW[0])), field.FieldRingDef)),
						AdicDigitOrder.At(F, E, P, W, u, π, a.TermAs[Fun2[Nat, Nat, Complex]]("«difference»"), n)))
				b.Show(
					"a contradiction",
					ByArith(large, exceeds))
			}))
		a.Show(
			"c₁(k, l) − c₂(k, l) = 0",
			ByArith(fieldP, zero, parts[0], parts[1]))
	}),
})}

// AdicSeriesSpan — with u₀, …, u_{f−1} representing a basis of the residue
// field at W over that at P, and π of order 1 at W, every element y of the
// completion at W is a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ with
// coefficients in the completion at P. For a uniformizer ϖ at P, λ(ϖ^q)·y
// lies in 𝒪_W once e·q ≥ −ord(y), and is a series with coefficients in 𝒪_P
// by AdicIntegralSpan; dividing by λ(ϖ^q) divides the coefficients by ϖ^q.
var AdicSeriesSpan = adicSeriesSpanThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesSpan",
	Key:  "prop_3c1bc211b4b41f08",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). ∀π y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"adic_residue_basis(F, E, P, W, u)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
			"y ∈ adic_field(E, W).carrier",
		},
		Conclusion: "∃c:(num → num → complex). " +
			"    (∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier) ∧ " +
			"    y = «series»(c)",
		Abbrev: Abbrev{
			{Name: "scale", Text: "monoid_pow(adic_field(F, P).mul, " +
				"    adic_field(F, P).one, " +
				"    ϖ, " +
				"    num_of_int(-adic_order(E, W, y)))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		residueBasis Fact,
		π *Expr[Complex],
		unit, order Fact,
		y *Expr[Complex],
		yIn Fact,
	) {
		residue := residueBasisParts(a, residueBasis)
		images := completionImages(a, residue[0])
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := chosenLift(a, extension, prime, above)
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(«e») ∧ int_of_num(1) ≤ int_of_num(«e»)",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		ϖ, ϖParts := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"ϖ")
		ϖp := a.Conjuncts(
			ϖParts,
			"ϖ is a unit",
			"of order 1")
		ϖIn := a.Conjuncts(
			a.Have(
				"ϖ lies in the completion at P and is not 0",
				"ϖ ∈ adic_field(F, P).carrier ∧ ϖ ≠ adic_field(F, P).zero",
				BySets(ϖp[0])),
			"ϖ lies in the completion at P",
			"ϖ is not 0")
		q := a.TermAs[Nat]("num_of_int(-adic_order(E, W, y))")
		ϖq := a.TermAs[Complex]("«scale»")
		ϖqParts := a.Conjuncts(
			a.Have(
				"ϖ^q lies in the completion at P, nonzero of order q, for q = num_of_int(−ord(y))",
				"«scale» ∈ adic_field(F, P).carrier ∧ "+
					"«scale» ≠ adic_field(F, P).zero ∧ "+
					"adic_order(F, P, «scale») = &num_of_int(-adic_order(E, W, y))",
				ByArith(
					modelP[1],
					ϖp[1],
					ϖIn[0],
					ϖIn[1],
					valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, ϖ, q),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(ϖ, q))),
			"ϖ^q lies in the completion at P",
			"ϖ^q is not 0",
			"ϖ^q has order q")
		ϖqm := a.MemberOf[on.Any](ϖq, ϖqParts[0])
		l, lDef := a.LetAs[Complex]("l", "«lift»(«scale»)")
		lParts := a.Conjuncts(
			a.Have(
				"its lift l lies in the completion at W, nonzero of order e·q",
				"l ∈ adic_field(E, W).carrier ∧ "+
					"l ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, l) = &«e» * &num_of_int(-adic_order(E, W, y))",
				By(
					lDef,
					ϖqParts[2],
					extension,
					prime,
					above,
					a.Have(
						"ϖ^q is a unit",
						"«scale» ∈ field_units(adic_field(F, P)).carrier",
						BySets(ϖqParts[0], ϖqParts[1])),
					AdicLiftUnit.At(F, E, P, W, ϖq))),
			"l lies in the completion at W",
			"l is not 0",
			"l has order e·q")
		z, zDef := a.LetAs[Complex]("z", "adic_field(E, W).mul(l, y)")
		zCarrier := a.Have(
			"z = l·y lies in the completion at W",
			"z ∈ adic_field(E, W).carrier",
			By(zDef, lParts[0], yIn, comm_ring.MulIn.Read(ringW).AsFact().At(l, y), field.FieldRingDef))
		zOrder := a.Have(
			"z is 0 or of order e·q + ord(y) ≥ 0",
			"z = adic_field(E, W).zero ∨ &0 ≤ adic_order(E, W, z)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("y = adic_field(E, W).zero"))
				b.When(
					"y is 0, and so is z",
					func(g *Argument, zero Fact) {
						g.Do(Left())
						g.Show(
							"l·0 = 0",
							ByArith(fieldW, zDef, zero, lParts[0]))
					})
				b.Otherwise(
					"y is not 0, and z has order e·q + ord(y)",
					func(g *Argument, nonzero Fact) {
						g.Do(Right())
						product := g.Have(
							"z has order e·q + ord(y)",
							"adic_order(E, W, z) = &«e» * &num_of_int(-adic_order(E, W, y)) + adic_order(E, W, y)",
							ByArith(fieldW, zDef, lParts[0], lParts[1], lParts[2], yIn, nonzero, orderLaw.At(l, y)))
						qTerm := g.TermAs[Int]("&num_of_int(-adic_order(E, W, y))")
						g.Cases(g.TermAs[Bool]("&0 ≤ adic_order(E, W, y)"))
						g.When(
							"ord(y) ≥ 0, and e·q ≥ 0",
							func(h *Argument, nonnegative Fact) {
								h.Show(
									"a sum of two nonnegative integers",
									ByArith(product, nonnegative, eBounds, int_ring.LessEqMul.At(h.TermAs[Int]("&«e»"), qTerm)))
							})
						g.Otherwise(
							"ord(y) < 0, so q = −ord(y) and e·q ≥ q",
							func(h *Argument, negative Fact) {
								h.Show(
									"e·q + ord(y) ≥ q + ord(y) = 0",
									ByArith(
										product,
										negative,
										eBounds,
										int_embed.NumOfIntSection.At(h.TermAs[Int]("-adic_order(E, W, y)")),
										int_ring.LessEqMulLeft.At(qTerm, h.TermAs[Int]("&1"), h.TermAs[Int]("&«e»"))))
							})
					})
			}))
		zIn := a.Have(
			"so z lies in 𝒪_W",
			"z ∈ adic_ideal(E, W, 0)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(zCarrier, zOrder))
		c, cParts := a.UnpackAs[Fun2[Nat, Nat, Complex]](
			GroupPremises(
				extension,
				prime,
				above,
				residueBasis,
				unit,
				order,
				zIn,
				AdicIntegralSpan.At(F, E, P, W, u, π, z)),
			"c")
		cp := a.Conjuncts(
			cParts,
			"the coefficients lie in 𝒪_P",
			"z is their series")
		inverse := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).inv(«scale»)"),
			a.Have(
				"1/ϖ^q lies in the completion at P",
				"adic_field(F, P).inv(«scale») ∈ adic_field(F, P).carrier",
				By(field.InvIn.Read(fieldP).At(ϖqm))))
		coefficients := a.Have(
			"the coefficients lie in the completion at P",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier",
			BySets(cp[0], local_fields.AdicIdealDef, field_completion.AdicBallDef))
		scaled := a.Simplified(GroupPremises(
			extension,
			prime,
			above,
			images,
			unit,
			coefficients,
			inverse,
			AdicSeriesScale.At(F, E, P, W, u, π, c, inverse)))
		_, mDef := a.LetAs[Complex]("m", "«lift»(adic_field(F, P).inv(«scale»))")
		mIn := a.Have(
			"m = λ(1/ϖ^q) lies in the completion at W",
			"m ∈ adic_field(E, W).carrier",
			By(mDef, ring_homomorphism.MapIn.Read(lift[0]).At(inverse), field.FieldRingDef))
		cancel := a.Have(
			"m·l = λ(1/ϖ^q · ϖ^q) = λ(1) = 1",
			"adic_field(E, W).mul(m, l) = adic_field(E, W).one",
			By(
				mDef,
				lDef,
				ϖqParts[1],
				ring_homomorphism.MapMul.Read(lift[0]).At(inverse, ϖqm),
				field.MulLeftInverseOn.Read(fieldP).At(ϖqm),
				ring_homomorphism.MapOne.Read(lift[0]),
				field.FieldRingDef))
		a.Take(a.TermAs[Fun2[Nat, Nat, Complex]](
			"λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).inv(«scale»), c(i, j))"))
		a.Show(
			"the coefficients c/ϖ^q lie in the completion at P, and their series is λ(1/ϖ^q)·z = y",
			SplitConjAll(
				Case(
					"a field is closed under products",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						b.Show(
							"1/ϖ^q and c(i, j) lie in the completion",
							By(
								below,
								coefficients.At(i, j),
								inverse,
								comm_ring.MulIn.Read(ringP).AsFact().At(
									b.TermAs[Complex]("adic_field(F, P).inv(«scale»)"), b.TermAs[Complex]("c(i, j)")),
								field.FieldRingDef))
					})),
				Case(
					"y = λ(1/ϖ^q)·(l·y)",
					scaled.RwRev(),
					cp[1].RwRev(),
					zDef.Rw(),
					ByArith(fieldW, Scaled(y, cancel), mIn, lParts[0], yIn))))
	}),
})}

// AdicSeriesPairs — a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ is the sum,
// over the pairs (j, i) of a digit and a residue index, of λ(c(i, j)) times
// uᵢ·πʲ: πʲ distributes over each digit, and a double sum over two finite
// index sets is the sum over their product.
var AdicSeriesPairs = adicSeriesPairsThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesPairs",
	Key:  "prop_73d870bc2a1daacc",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P W:set(complex). " +
			"∀u:(num → complex). " +
			"∀π:complex. " +
			"∀c:(num → num → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "module_sum(adic_field(E, W).add, " +
			"    adic_field(E, W).zero, " +
			"    «digits», " +
			"    λp:prod(num, num). adic_field(E, W).mul(«lift»(c(snd(p), fst(p))), «basis»(p))) = " +
			"«series»(c)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral Fact,
		π *Expr[Complex],
		unit Fact,
		c *Arrow2[Nat, Nat, Complex],
		cIn Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		addMonoid := comm_ring.AddMonoidOn.Read(ringW)
		lift := chosenLift(a, extension, prime, above)
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("«e»")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		setting := readDigitSetting(
			a, F, E, P, W, extension, prime, above, u, completionImages(a, integral), π, unit)
		terms := a.Have(
			"each product λ(c(i, j))·(uᵢ·πʲ) lies in the completion at W, and is (λ(c(i, j))·uᵢ)·πʲ",
			Statement{
				Binders: "∀j i:num.",
				Hypotheses: []string{
					"j ∈ {j:num | j < «e»}",
					"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}",
				},
				Conclusion: "adic_field(E, W).mul(«lift»(c(i, j)), " +
					"    adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i))) ∈ adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i))), «power»(j)) = " +
					"adic_field(E, W).mul(«lift»(c(i, j)), adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j)))",
			},
			Derive(func(g *Argument) {
				j := g.FixAs[Nat]("j")
				i := g.FixAs[Nat]("i")
				below := g.Have(
					"i < f and j < e",
					"i < nf_rel_f(F, E, P, W) ∧ j < «e»",
					BySets(g.Assume()))
				cm := g.MemberOf[on.Any](g.TermAs[Complex]("c(i, j)"), g.Have(
					"c(i, j) lies in the completion at P",
					"c(i, j) ∈ adic_field(F, P).carrier",
					By(below, cIn.At(i, j))))
				liftIn := g.Have(
					"its lift lies in the completion at W",
					"«lift»(c(i, j)) ∈ adic_field(E, W).carrier",
					By(ring_homomorphism.MapIn.Read(lift[0]).At(cm), field.FieldRingDef))
				g.Show(
					"products associate in the completion at W",
					SplitConjAll(
						Case(
							"the product lies in the completion",
							By(
								liftIn,
								below,
								setting.images.At(i),
								setting.powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_map(E, W, u(i))"), g.TermAs[Complex]("«power»(j)")),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("«lift»(c(i, j))"),
									g.TermAs[Complex]("adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))")),
								field.FieldRingDef)),
						Case(
							"so does λ(c(i, j))·uᵢ",
							By(
								liftIn,
								below,
								setting.images.At(i),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("«lift»(c(i, j))"), g.TermAs[Complex]("adic_map(E, W, u(i))")),
								field.FieldRingDef)),
						Case(
							"products associate",
							ByArith(fieldW, liftIn, below, setting.images.At(i), setting.powers.At(j)))))
			}))
		inner := a.Have(
			"each term of the series is the sum over i of the products λ(c(i, j))·(uᵢ·πʲ)",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < «e»}"},
				Conclusion: "adic_field(E, W).mul(«sum»(λi:num. c(i, j)), «power»(j)) = " +
					"module_sum(adic_field(E, W).add, " +
					"    adic_field(E, W).zero, " +
					"    {i:num | i < nf_rel_f(F, E, P, W)}, " +
					"    λi:num. " +
					"        adic_field(E, W).mul(«lift»(c(i, j)), " +
					"            adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))))",
			},
			Derive(func(g *Argument) {
				j := g.FixAs[Nat]("j")
				jIn := g.Assume()
				g.Show(
					"πʲ distributes over the digit, and products associate",
					By(
						jIn,
						terms,
						setting.powers.At(j),
						num_segment.FiniteBelowStrict.At(f),
						ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(
							residues,
							g.TermAs[Complex]("«power»(j)"),
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							g.TermAs[Op[Complex]]("adic_field(E, W).add"),
							g.TermAs[Complex]("adic_field(E, W).zero"),
							residues,
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(adic_field(E, W).mul(«lift»(c(i, j)), adic_map(E, W, u(i))), "+
									"        «power»(j))"),
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(«lift»(c(i, j)), "+
									"        adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j)))")),
						field.FieldRingDef))
			}))
		a.Show(
			"the double sum over the digits and the residues is the sum over their pairs",
			Simp(Fwd(AdicDigitSeriesDef)),
			By(
				inner,
				terms,
				num_segment.FiniteBelowStrict.At(e),
				num_segment.FiniteBelowStrict.At(f),
				At(
					finite_sum.ModuleSumCongruence,
					a.TermAs[Op[Complex]]("adic_field(E, W).add"),
					a.TermAs[Complex]("adic_field(E, W).zero"),
					digitSet,
					a.TermAs[Fun[Nat, Complex]]("λj:num. adic_field(E, W).mul(«sum»(λi:num. c(i, j)), «power»(j))"),
					a.TermAs[Fun[Nat, Complex]](
						"λj:num. "+
							"    module_sum(adic_field(E, W).add, "+
							"        adic_field(E, W).zero, "+
							"        {i:num | i < nf_rel_f(F, E, P, W)}, "+
							"        λi:num. "+
							"            adic_field(E, W).mul(«lift»(c(i, j)), "+
							"                adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))))")),
				finite_sum.ModuleSumCross.Read(addMonoid).At(
					digitSet,
					residues,
					a.TermAs[Fun2[Nat, Nat, Complex]](
						"λj:num. λi:num. "+
							"    adic_field(E, W).mul(«lift»(c(i, j)), "+
							"        adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j)))")),
				field.FieldRingDef))
	}),
})}

// AdicSeriesBasis — with u₀, …, u_{f−1} representing a basis of the residue
// field at W over that at P, and π of order 1 at W, the products uᵢ·πʲ for
// j < e and i < f are distinct and form a basis of the completion at W over
// the lift of the completion at P. A combination of them with lifted
// coefficients is the series of those coefficients, so every element is one
// by AdicSeriesSpan, and one that vanishes has zero coefficients by
// AdicSeriesUnique, which makes the products distinct and independent
// (linear_independence.FiniteFamilyIndependence).
var AdicSeriesBasis = adicSeriesBasisThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesBasis",
	Key:  "prop_e97466315db0cc3f",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀u:(num → complex). ∀π:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"adic_residue_basis(F, E, P, W, u)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"adic_order(E, W, π) = &1",
		},
		Conclusion: "injective_on(«digits», «basis») ∧ " +
			"module_basis(«scalars», «space», image(«basis», «digits»))",
		Abbrev: Abbrev{
			{Name: "space", Text: "restrict_module(regular_module(field_ring(adic_field(E, W))), " +
				"    adic_field(E, W).carrier)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		residueBasis Fact,
		π *Expr[Complex],
		unit, order Fact,
	) {
		residue := residueBasisParts(a, residueBasis)
		integral := residue[0]
		independent := residue[2]
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := chosenLift(a, extension, prime, above)
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		basis := a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«basis»")
		setting := readDigitSetting(
			a, F, E, P, W, extension, prime, above, u, completionImages(a, integral), π, unit)
		base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
		carrierW := a.TermAs[Set[Complex]]("adic_field(E, W).carrier")
		scalars := a.TermAs[module_record.RingOps[Complex]]("«scalars»")
		space := a.TermAs[module_record.ModuleOps[Complex, Complex]]("«space»")
		subfieldBase := a.Have(
			"the lift of the completion at P is a subfield of the completion at W",
			"subfield(adic_field(E, W), adic_base(F, E, P, W))",
			By(
				fieldP,
				fieldW,
				lift[0],
				AdicBaseDef,
				ring_homomorphism.ImageSubfield.At(
					a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[Fun[Complex, Complex]]("«lift»"))))
		whole := field.CarrierSubfield.Read(fieldW)
		inside := a.Have(
			"it lies in the completion at W",
			"adic_base(F, E, P, W) ⊆ adic_field(E, W).carrier",
			By(subfieldBase, field.SubfieldSubset.At(a.TermAs[FieldOps[Complex]]("adic_field(E, W)"), base)))
		vectors := a.Have(
			"the completion at W is a vector space over it",
			"module_on(«scalars», «space»)",
			By(subfieldBase, whole, inside, field_extension.ExtensionModuleOn.Read(fieldW).At(base, carrierW)))
		imageInside := a.Have(
			"so the products form a subset of the completion at W",
			"image(«basis», «digits») ⊆ adic_field(E, W).carrier",
			BySets(setting.basisIn))
		spanInside := a.Have(
			"their span lies in the completion at W",
			"module_span(«scalars», «space», image(«basis», «digits»)) ⊆ adic_field(E, W).carrier",
			By(
				vectors,
				imageInside,
				submodule.SpanLeast.At(
					scalars, space, a.TermAs[Set[Complex]]("image(«basis», «digits»)"), carrierW),
				submodule.CarrierSubmodule.At(scalars, space),
				module_record.RestrictModuleDef))
		spans := a.Have(
			"every element of the completion at W is a combination of the products",
			"module_span(«scalars», «space», image(«basis», «digits»)) = adic_field(E, W).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				b.Iff()
				b.Forward(
					"the span lies in the completion at W",
					func(g *Argument, inSpan Fact) {
						g.Show(
							"by inclusion",
							BySets(inSpan, spanInside))
					})
				b.Backward(
					"an element x of the completion at W is a series, which is a combination of the products",
					func(g *Argument, xIn Fact) {
						c, cParts := g.UnpackAs[Fun2[Nat, Nat, Complex]](
							GroupPremises(
								extension,
								prime,
								above,
								residueBasis,
								unit,
								order,
								xIn,
								AdicSeriesSpan.At(F, E, P, W, u, π, x)),
							"c")
						cp := g.Conjuncts(
							cParts,
							"its coefficients lie in the completion at P",
							"x is their series")
						g.Do(GroupPremises(
							setting.finiteDigits,
							setting.basisIn,
							Read(module_dimension.FiniteFamilySpan, vectors).At(pairsSet, basis, x)).Rw())
						g.Take(g.TermAs[Fun[Prod[Nat, Nat], Complex]](
							"λp:prod(num, num). «lift»(c(snd(p), fst(p)))"))
						g.Show(
							"the lifted coefficients lie in the lift of the completion at P, and give x",
							SplitConjAll(
								Case(
									"a lifted coefficient lies in the image of the lift",
									Derive(func(h *Argument) {
										g := h.FixAs[Prod[Nat, Nat]]("g")
										gIn := h.Assume()
										below := h.Have(
											"fst(g) < e and snd(g) < f",
											"fst(g) < «e» ∧ snd(g) < nf_rel_f(F, E, P, W)",
											BySets(gIn, set_product.InCrossProjections.At(digitSet, residues, g)))
										h.Show(
											"c(snd(g), fst(g)) lies in the completion at P",
											By(
												below,
												cp[0],
												AdicBaseDef,
												module_record.RestrictRingDef,
												set_image.FunInImage.At(
													h.TermAs[Fun[Complex, Complex]]("«lift»"),
													h.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
													h.TermAs[Complex]("c(snd(g), fst(g))"))))
									})),
								Case(
									"x is the series of c, which is that combination",
									By(
										cp[1],
										extension,
										prime,
										above,
										integral,
										unit,
										cp[0],
										AdicSeriesPairs.At(F, E, P, W, u, π, c),
										module_record.RestrictModuleDef))))
					})
			}))
		zeroP := a.Have(
			"0 lies in the completion at P",
			"adic_field(F, P).zero ∈ adic_field(F, P).carrier",
			By(comm_ring.ZeroIn.Read(ringP)))
		zeroPm := a.MemberOf[on.Any](a.TermAs[Complex]("adic_field(F, P).zero"), zeroP)
		liftZero := a.Have(
			"the lift keeps 0",
			"«lift»(adic_field(F, P).zero) = adic_field(E, W).zero",
			By(ring_homomorphism.MapZero.Read(lift[0])))
		vanishing := a.Have(
			"a vanishing combination of all the products with coefficients in the lift has zero coefficients",
			Statement{
				Binders: "∀κ:(prod(num, num) → complex).",
				Hypotheses: []string{
					"∀p:prod(num, num). p ∈ «digits» ⇒ κ(p) ∈ adic_base(F, E, P, W)",
					"module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    «digits», " +
						"    λp:prod(num, num). adic_field(E, W).mul(κ(p), «basis»(p))) = " +
						"adic_field(E, W).zero",
				},
				Conclusion: "∀p:prod(num, num). p ∈ «digits» ⇒ κ(p) = adic_field(E, W).zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Prod[Nat, Nat], Complex]]("κ")
				hyp := b.Conjuncts(
					b.Assume(),
					"the coefficients lie in the lift of the completion at P",
					"the combination vanishes")
				_, lifted := b.ObtainAs[Fun[Prod[Nat, Nat], Complex]](
					"each κ(p) is the lift of some d(p) of the completion at P",
					"∃d:(prod(num, num) → complex). ∀p:prod(num, num). "+
						"    p ∈ «digits» ⇒ d(p) ∈ adic_field(F, P).carrier ∧ κ(p) = «lift»(d(p))",
					BySets(hyp[0], AdicBaseDef))
				c := b.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λj:num. d((j, i))")
				cIn := b.Have(
					"reindexed, the coefficients lie in the completion at P",
					"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ d((j, i)) ∈ adic_field(F, P).carrier",
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						j := g.FixAs[Nat]("j")
						below := g.Assume()
						g.Show(
							"(j, i) is a pair of a digit and a residue index",
							By(below, lifted, set_product.InCross.At(digitSet, residues, j, i)))
					}))
				series := b.Simplified(
					GroupPremises(
						extension, prime, above, integral, unit, cIn, AdicSeriesPairs.At(F, E, P, W, u, π, c)),
					Fwd(pairs.PairEta))
				vanishes := b.Have(
					"so the series of d is 0, its combination being the one of κ",
					"«series»(λi:num. λj:num. d((j, i))) = adic_field(E, W).zero",
					By(
						hyp[1],
						series,
						lifted,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[Complex]]("adic_field(E, W).add"),
							b.TermAs[Complex]("adic_field(E, W).zero"),
							pairsSet,
							b.TermAs[Fun[Prod[Nat, Nat], Complex]]("λp:prod(num, num). adic_field(E, W).mul(κ(p), «basis»(p))"),
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λp:prod(num, num). adic_field(E, W).mul(«lift»(d(p)), «basis»(p))"))))
				zeroCoefficients := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).zero, d((j, i)))")
				both := b.Have(
					"the reindexed coefficients and 0 times them lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "d((j, i)) ∈ adic_field(F, P).carrier ∧ " +
							"adic_field(F, P).mul(adic_field(F, P).zero, d((j, i))) ∈ adic_field(F, P).carrier",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						j := g.FixAs[Nat]("j")
						below := g.Assume()
						g.Show(
							"a field is closed under products",
							By(
								below,
								cIn.At(i, j),
								zeroP,
								comm_ring.MulIn.Read(ringP).AsFact().At(
									g.TermAs[Complex]("adic_field(F, P).zero"), g.TermAs[Complex]("d((j, i))")),
								field.FieldRingDef))
					}))
				scaled := b.Simplified(GroupPremises(
					extension,
					prime,
					above,
					setting.images,
					unit,
					cIn,
					zeroPm,
					AdicSeriesScale.At(F, E, P, W, u, π, c, zeroPm)))
				same := b.Have(
					"the series of 0 times the coefficients is 0 as well",
					"«series»(λi:num. λj:num. d((j, i))) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).zero, d((j, i))))",
					scaled.RwRev(),
					liftZero.Rw(),
					vanishes.Rw(),
					ByArith(fieldW, comm_ring.ZeroIn.Read(ringW)))
				p := b.FixAs[Prod[Nat, Nat]]("p")
				pIn := b.Assume()
				below := b.Have(
					"fst(p) < e and snd(p) < f",
					"fst(p) < «e» ∧ snd(p) < nf_rel_f(F, E, P, W)",
					BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
				equal := b.Simplified(
					GroupPremises(
						extension,
						prime,
						above,
						integral,
						independent,
						unit,
						order,
						both,
						same,
						below,
						AdicSeriesUnique.At(
							F, E, P, W, u, π, c, zeroCoefficients, b.TermAs[Nat]("snd(p)"), b.TermAs[Nat]("fst(p)"))),
					Fwd(pairs.PairEta))
				zero := b.Have(
					"d(p) = 0·d(p) = 0",
					"d(p) = adic_field(F, P).zero",
					ByArith(fieldP, equal, lifted.At(p), pIn))
				b.Show(
					"so κ(p) is the lift of 0, which is 0",
					By(pIn, lifted.At(p), zero, liftZero))
			}))
		a.Show(
			"by the test on all of them the products are distinct and independent, and they span",
			Simp(Fwd(linear_independence.ModuleBasisDef)),
			By(
				spans,
				vectors,
				setting.finiteDigits,
				setting.basisIn,
				vanishing,
				field.OneNotZeroOn.Read(fieldW),
				linear_independence.FiniteFamilyIndependence.At(scalars, space, basis, pairsSet),
				module_record.RestrictModuleDef))
	}),
})}

// AdicExtensionDegree — the completion at W is a finite extension of the
// lift of the completion at P, of degree e·f. Lift a basis of the residue
// field at W over that at P to integers u₀, …, u_{f−1} of E and take π of
// order 1 at W: the e·f products uᵢ·πʲ, j < e, i < f, are distinct and form
// a basis by AdicSeriesBasis.
var AdicExtensionDegree = adicExtensionDegreeThm{family.Add(registry.ProofEntry{
	Name: "AdicExtensionDegree",
	Key:  "prop_47066f6ac8d6c9ff",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "finite_extension(adic_field(E, W), " +
			"    adic_base(F, E, P, W), " +
			"    adic_field(E, W).carrier) ∧ " +
			"extension_degree(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) = «ef»",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		lift := chosenLift(a, extension, prime, above)
		u, residueBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(extension, prime, above, AdicResidueBasis.At(F, E, P, W)),
			"u")
		residue := a.Conjuncts(
			residueBasis,
			"the uᵢ are integers of E",
			"they lift a basis of the residue field at W over the one at P")
		π, uniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"π")
		πp := a.Conjuncts(
			uniformizer,
			"π is a unit",
			"of order 1")
		basisFacts := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				residue[1],
				πp[0],
				πp[1],
				AdicSeriesBasis.At(F, E, P, W, u, π)),
			"the products uᵢ·πʲ are distinct",
			"they form a basis")
		base := a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")
		carrierW := a.TermAs[Set[Complex]]("adic_field(E, W).carrier")
		subfieldBase := a.Have(
			"the lift of the completion at P is a subfield of the completion at W",
			"subfield(adic_field(E, W), adic_base(F, E, P, W))",
			By(
				modelP[0],
				fieldW,
				lift[0],
				AdicBaseDef,
				ring_homomorphism.ImageSubfield.At(
					a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[Fun[Complex, Complex]]("«lift»"))))
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		basis := a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«basis»")
		sizes := a.Have(
			"e digits and f residue indices",
			"finite({j:num | j < «e»}) ∧ "+
				"card({j:num | j < «e»}) = «e» ∧ "+
				"finite({i:num | i < nf_rel_f(F, E, P, W)}) ∧ "+
				"card({i:num | i < nf_rel_f(F, E, P, W)}) = nf_rel_f(F, E, P, W)",
			By(
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("«e»")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("«e»")),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_rel_f(F, E, P, W)")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("nf_rel_f(F, E, P, W)"))))
		pairs := a.Have(
			"so e·f pairs, and as many distinct products",
			"finite(«digits») ∧ card(image(«basis», «digits»)) = «ef» ∧ finite(image(«basis», «digits»))",
			By(
				sizes,
				basisFacts[0],
				finite_set.FiniteProduct.At(digitSet, residues),
				cardinality.CardProduct.At(digitSet, residues),
				cardinality.CardImageInj.At(basis, pairsSet),
				finite_set.FiniteImage.At(basis, pairsSet)))
		a.Show(
			"a basis of e·f elements gives the degree",
			By(
				subfieldBase,
				pairs,
				basisFacts[1],
				field.CarrierSubfield.Read(fieldW),
				field.SubfieldSubset.At(a.TermAs[FieldOps[Complex]]("adic_field(E, W)"), base),
				field_extension.BasisDegree.Read(fieldW).At(
					base, carrierW, a.TermAs[Set[Complex]]("image(«basis», «digits»)"))))
	}),
})}

// AdicValuationNonnegative — a valuation v of the completion at W that agrees
// with e·ord on the lift of the completion at P is nonnegative on 𝒪_W. Write
// the elements of 𝒪_W as series over the basis uᵢ·πʲ with coefficients in 𝒪_P;
// once ϖ^m, ϖ a uniformizer at P, raises v of every nonzero basis element to
// at least 0, λ(ϖ^m) times any element of 𝒪_W has v at least 0. Were v(y) ≤
// −1 for y in 𝒪_W, the power y^k, k = e·m + 1, would give e·m + k·v(y) ≥ 0, a
// contradiction.
var AdicValuationNonnegative = adicValuationNonnegativeThm{family.Add(registry.ProofEntry{
	Name: "AdicValuationNonnegative",
	Key:  "prop_2fbfe748c94f19d3",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀v:(complex → int). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"valuation_order(field_ring(adic_field(E, W)), v)",
			"∀x:complex. x ∈ field_units(adic_field(F, P)).carrier ⇒ v(«lift»(x)) = &«e» * adic_order(F, P, x)",
			"y ∈ adic_ideal(E, W, 0)",
			"y ≠ adic_field(E, W).zero",
		},
		Conclusion: "&0 ≤ v(y)",
		Abbrev: Abbrev{
			{Name: "scale", Text: "monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, ϖ, m)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		v *Arrow[Complex, Int],
		valuation, extends Fact,
		y *Expr[Complex],
		yIn, yNonzero Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelP := ChosenModelParts(a, hosts[0], prime, F, P)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := chosenLift(a, extension, prime, above)
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		vLaw := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(«e») ∧ int_of_num(1) ≤ int_of_num(«e»)",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		u, residueBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(extension, prime, above, AdicResidueBasis.At(F, E, P, W)),
			"u")
		residue := a.Conjuncts(
			residueBasis,
			"the uᵢ are integers of E",
			"they lift a basis of the residue field at W over the one at P")
		integral := residueBasisParts(a, residue[1])[0]
		π, uniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"π")
		πp := a.Conjuncts(
			uniformizer,
			"π is a unit",
			"of order 1")
		setting := readDigitSetting(
			a, F, E, P, W, extension, prime, above, u, completionImages(a, integral), π, πp[0])
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < «e»}")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		m, bounded := a.ObtainAs[Nat](
			"a number m with e·m + v(b) ≥ 0 for every nonzero product b = uᵢ·πʲ",
			"∃m:num. ∀p:prod(num, num). "+
				"    p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero ⇒ &0 ≤ &«e» * &m + v(«basis»(p))",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("∃p:prod(num, num). p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero"))
				b.Otherwise(
					"every product vanishes, and any m serves",
					func(g *Argument, none Fact) {
						g.Take(g.TermAs[Nat]("0"))
						g.Show(
							"there is no nonzero product",
							By(none))
					})
				b.When(
					"some product is nonzero: take m against the least v of a nonzero product",
					func(g *Argument, some Fact) {
						r, rParts := g.UnpackAs[Prod[Nat, Nat]](some, "r")
						_, least := g.ObtainAs[Prod[Nat, Nat]](
							"the pairs being finitely many, a nonzero product has least v",
							"∃q:prod(num, num). "+
								"    q ∈ «digits» ∧ "+
								"    «basis»(q) ≠ adic_field(E, W).zero ∧ "+
								"    (∀p:prod(num, num). "+
								"        p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero ⇒ v(«basis»(q)) ≤ v(«basis»(p)))",
							By(
								rParts,
								setting.finiteDigits,
								int_ring.FiniteLeastValueWhere.At(
									g.TermAs[Fun[Prod[Nat, Nat], Int]]("λp:prod(num, num). v(«basis»(p))"),
									pairsSet,
									g.TermAs[Fun[Prod[Nat, Nat], Bool]]("λp:prod(num, num). «basis»(p) ≠ adic_field(E, W).zero"),
									r)))
						leastParts := g.Conjuncts(
							least,
							"q is a pair",
							"its product is nonzero",
							"of least v")
						g.Take(g.TermAs[Nat]("num_of_int(-v(«basis»(q)))"))
						size := g.Have(
							"m = num_of_int(−v(b_q)) is at least 0 and at least −v(b_q)",
							"int_of_num(0) ≤ int_of_num(num_of_int(-v(«basis»(q)))) ∧ "+
								"-v(«basis»(q)) ≤ &num_of_int(-v(«basis»(q)))",
							Derive(func(h *Argument) {
								h.Cases(h.TermAs[Bool]("&0 ≤ -v(«basis»(q))"))
								h.When(
									"−v(b_q) ≥ 0 is num_of_int of itself",
									func(k *Argument, nonnegative Fact) {
										k.Show(
											"m = −v(b_q)",
											ByArith(nonnegative, int_embed.NumOfIntSection.At(k.TermAs[Int]("-v(«basis»(q))"))))
									})
								h.Otherwise(
									"−v(b_q) < 0 ≤ m",
									func(k *Argument, negative Fact) {
										k.Show(
											"a number is at least 0",
											ByArith(negative))
									})
							}))
						mTerm := g.TermAs[Int]("&num_of_int(-v(«basis»(q)))")
						p := g.FixAs[Prod[Nat, Nat]]("p")
						pParts := g.Assume()
						g.Show(
							"e·m + v(b_p) ≥ m + v(b_q) ≥ 0",
							ByArith(
								size,
								eBounds,
								g.Have(
									"v(b_q) ≤ v(b_p)",
									"v(«basis»(q)) ≤ v(«basis»(p))",
									By(pParts, leastParts[2].At(p))),
								int_ring.LessEqMulLeft.At(mTerm, g.TermAs[Int]("&1"), g.TermAs[Int]("&«e»"))))
					})
			}))
		ϖ, ϖUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"ϖ")
		ϖp := a.Conjuncts(
			ϖUniformizer,
			"ϖ is a unit",
			"of order 1")
		ϖIn := a.Conjuncts(
			a.Have(
				"ϖ lies in the completion at P and is not 0",
				"ϖ ∈ adic_field(F, P).carrier ∧ ϖ ≠ adic_field(F, P).zero",
				BySets(ϖp[0])),
			"ϖ lies in the completion at P",
			"ϖ is not 0")
		power := a.TermAs[Complex]("«scale»")
		powerParts := a.Conjuncts(
			a.Have(
				"ϖ^m lies in the completion at P, nonzero of order m",
				"«scale» ∈ adic_field(F, P).carrier ∧ "+
					"«scale» ≠ adic_field(F, P).zero ∧ "+
					"adic_order(F, P, «scale») = &m",
				ByArith(
					modelP[1],
					ϖp[1],
					ϖIn[0],
					ϖIn[1],
					valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, ϖ, m),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(ϖ, m))),
			"ϖ^m lies in the completion at P",
			"ϖ^m is not 0",
			"ϖ^m has order m")
		powerMember := a.MemberOf[on.Any](power, powerParts[0])
		l, lDef := a.LetAs[Complex]("l", "«lift»(«scale»)")
		lParts := a.Conjuncts(
			a.Have(
				"its lift l lies in the completion at W, nonzero with v(l) = e·m",
				"l ∈ adic_field(E, W).carrier ∧ l ≠ adic_field(E, W).zero ∧ v(l) = &«e» * &m",
				By(
					lDef,
					powerParts[2],
					extension,
					prime,
					above,
					a.Have(
						"ϖ^m is a unit",
						"«scale» ∈ field_units(adic_field(F, P)).carrier",
						BySets(powerParts[0], powerParts[1])),
					extends.At(power),
					AdicLiftUnit.At(F, E, P, W, power))),
			"l lies in the completion at W",
			"l is not 0",
			"v(l) = e·m")
		orderLawP := a.Unfolded(modelP[1], valuation_order.ValuationOrderDef)
		zeroLift := a.Have(
			"the lift keeps 0",
			"«lift»(adic_field(F, P).zero) = adic_field(E, W).zero",
			By(ring_homomorphism.MapZero.Read(lift[0])))
		scaled := a.Have(
			"l times an element of 𝒪_W has v at least 0",
			Statement{
				Binders:    "∀z:complex.",
				Hypotheses: []string{"z ∈ adic_ideal(E, W, 0)"},
				Conclusion: "adic_field(E, W).mul(l, z) ∈ adic_ball(adic_field(E, W), v, 0)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Complex]("z")
				zIn := b.Assume()
				c, cParts := b.UnpackAs[Fun2[Nat, Nat, Complex]](
					GroupPremises(
						extension,
						prime,
						above,
						residue[1],
						πp[0],
						πp[1],
						zIn,
						AdicIntegralSpan.At(F, E, P, W, u, π, z)),
					"c")
				cp := b.Conjuncts(
					cParts,
					"the coefficients lie in 𝒪_P",
					"z is their series")
				coefficients := b.Have(
					"the coefficients lie in the completion at P",
					"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < «e» ⇒ c(i, j) ∈ adic_field(F, P).carrier",
					BySets(cp[0], local_fields.AdicIdealDef, field_completion.AdicBallDef))
				scaledC := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j))")
				times := b.Have(
					"l times the series of c is the series of ϖ^m·c",
					"adic_field(E, W).mul(l, «series»(c)) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j)))",
					By(
						lDef,
						GroupPremises(
							extension,
							prime,
							above,
							setting.images,
							πp[0],
							coefficients,
							powerMember,
							AdicSeriesScale.At(F, E, P, W, u, π, c, power))))
				scaledIn := b.Have(
					"the coefficients ϖ^m·c lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < «e»",
						},
						Conclusion: "adic_field(F, P).mul(«scale», c(i, j)) ∈ adic_field(F, P).carrier",
					},
					Derive(func(g *Argument) {
						g.FixAs[Nat]("i")
						g.FixAs[Nat]("j")
						below := g.Assume()
						g.Show(
							"a field is closed under products",
							By(
								below,
								coefficients,
								powerParts[0],
								comm_ring.MulIn.Read(ringP).AsFact().At(power, g.TermAs[Complex]("c(i, j)")),
								field.FieldRingDef))
					}))
				pairsSum := b.Have(
					"the series of ϖ^m·c is the sum over the pairs of λ(ϖ^m·c(i, j)) times uᵢ·πʲ",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    «digits», "+
						"    λp:prod(num, num). "+
						"        adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), "+
						"            «basis»(p))) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j)))",
					By(
						extension,
						prime,
						above,
						integral,
						πp[0],
						scaledIn,
						AdicSeriesPairs.At(F, E, P, W, u, π, scaledC)))
				terms := b.Have(
					"each term has v at least 0, or is 0",
					Statement{
						Binders:    "∀p:prod(num, num).",
						Hypotheses: []string{"p ∈ «digits»"},
						Conclusion: "adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), " +
							"    «basis»(p)) ∈ " +
							"adic_ball(adic_field(E, W), v, 0)",
					},
					Derive(func(g *Argument) {
						p := g.FixAs[Prod[Nat, Nat]]("p")
						pIn := g.Assume()
						below := g.Have(
							"fst(p) < e and snd(p) < f",
							"fst(p) < «e» ∧ snd(p) < nf_rel_f(F, E, P, W)",
							BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
						cBall := ballParts(g, g.Unfolded(g.Have(
							"c(snd(p), fst(p)) lies in 𝒪_P",
							"c(snd(p), fst(p)) ∈ adic_ideal(F, P, 0)",
							By(below, cp[0])), local_fields.AdicIdealDef))
						cm := g.MemberOf[on.Any](g.TermAs[Complex]("c(snd(p), fst(p))"), cBall[0])
						coefficient := g.TermAs[Complex]("adic_field(F, P).mul(«scale», c(snd(p), fst(p)))")
						coefficientIn := g.Have(
							"ϖ^m·c(snd(p), fst(p)) lies in the completion at P",
							"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) ∈ adic_field(F, P).carrier",
							By(comm_ring.MulIn.Read(ringP).At(powerMember, cm), field.FieldRingDef))
						coefficientMember := g.MemberOf[on.Any](coefficient, coefficientIn)
						liftIn := g.Have(
							"its lift lies in the completion at W",
							"«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) ∈ adic_field(E, W).carrier",
							By(ring_homomorphism.MapIn.Read(lift[0]).At(coefficientMember), field.FieldRingDef))
						member := g.Have(
							"the term lies in the completion at W",
							"adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p)) ∈ "+
								"adic_field(E, W).carrier",
							By(
								liftIn,
								pIn,
								setting.basisIn.At(p),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p))))"),
									g.TermAs[Complex]("«basis»(p)")),
								field.FieldRingDef))
						orderFact := g.Have(
							"the term is 0, or has v at least e·m + v(uᵢ·πʲ) ≥ 0",
							"adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p)) = "+
								"adic_field(E, W).zero ∨ "+
								"&0 ≤ "+
								"v(adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p)))",
							Derive(func(h *Argument) {
								h.Cases(h.TermAs[Bool]("c(snd(p), fst(p)) = adic_field(F, P).zero"))
								h.When(
									"the coefficient is 0, and so is the term",
									func(k *Argument, zero Fact) {
										vanishes := k.Have(
											"ϖ^m·0 = 0, whose lift is 0",
											"«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) = adic_field(E, W).zero",
											By(
												zeroLift,
												k.Have(
													"ϖ^m·0 = 0",
													"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) = adic_field(F, P).zero",
													ByArith(fieldP, zero, powerParts[0]))))
										k.Do(Left(), vanishes.Rw())
										k.Show(
											"0 times an element is 0",
											ByArith(
												fieldW,
												below,
												setting.images.At(k.TermAs[Nat]("snd(p)")),
												setting.powers.At(k.TermAs[Nat]("fst(p)"))))
									})
								h.Otherwise(
									"the coefficient is nonzero",
									func(k *Argument, nonzero Fact) {
										k.Cases(k.TermAs[Bool]("«basis»(p) = adic_field(E, W).zero"))
										k.When(
											"uᵢ·πʲ is 0, and so is the term",
											func(l2 *Argument, zero Fact) {
												l2.Do(Left(), zero.Rw())
												l2.Show(
													"an element times 0 is 0",
													ByArith(fieldW, liftIn))
											})
										k.Otherwise(
											"both factors are nonzero, and v adds",
											func(l2 *Argument, basisNonzero Fact) {
												l2.Do(Right())
												coefficientOrder := l2.Have(
													"ϖ^m·c is nonzero, of order m + ord(c) at P",
													"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) ≠ adic_field(F, P).zero ∧ "+
														"adic_order(F, P, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) = "+
														"&m + adic_order(F, P, c(snd(p), fst(p)))",
													ByArith(
														fieldP,
														powerParts[0],
														powerParts[1],
														powerParts[2],
														cBall[0],
														nonzero,
														orderLawP.At(power, l2.TermAs[Complex]("c(snd(p), fst(p))"))))
												liftOrder := l2.Have(
													"so its lift is nonzero, with v = e·(m + ord(c))",
													"«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) ≠ adic_field(E, W).zero ∧ "+
														"v(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p))))) = "+
														"&«e» * (&m + adic_order(F, P, c(snd(p), fst(p))))",
													By(
														coefficientOrder,
														extension,
														prime,
														above,
														l2.Have(
															"ϖ^m·c is a unit",
															"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) ∈ field_units(adic_field(F, P)).carrier",
															BySets(coefficientIn, coefficientOrder)),
														extends.At(coefficient),
														AdicLiftUnit.At(F, E, P, W, coefficient)))
												ordC := l2.TermAs[Int]("adic_order(F, P, c(snd(p), fst(p)))")
												l2.Show(
													"e·(m + ord(c)) + v(uᵢ·πʲ) ≥ e·m + v(uᵢ·πʲ) ≥ 0",
													ByArith(
														liftOrder,
														liftIn,
														setting.basisIn.At(p),
														basisNonzero,
														vLaw.At(
															l2.TermAs[Complex]("«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p))))"),
															l2.TermAs[Complex]("«basis»(p)")),
														l2.Have(
															"ord(c) ≥ 0",
															"&0 ≤ adic_order(F, P, c(snd(p), fst(p)))",
															By(nonzero, cBall[1])),
														eBounds,
														int_ring.LessEqMul.At(l2.TermAs[Int]("&«e»"), ordC),
														bounded.At(p),
														pIn))
											})
									})
							}))
						g.Show(
							"the term lies in the completion at W, and is 0 or has v at least 0",
							Simp(Fwd(field_completion.AdicBallDef)),
							By(member, orderFact))
					}))
				monoid := b.Have(
					"the ball of v-radius 0 is an additive monoid",
					"comm_monoid_on(adic_ball(adic_field(E, W), v, 0), adic_field(E, W).add, adic_field(E, W).zero)",
					By(valuation, Read(field_completion.AdicBallMonoid, fieldW).At(v, b.TermAs[Nat]("0"))))
				b.Do(cp[1].Rw(), times.Rw(), pairsSum.RwRev())
				b.Show(
					"so it holds the sum of the terms",
					By(
						terms,
						setting.finiteDigits,
						finite_sum.ModuleSumIn.Read(monoid).At(
							pairsSet,
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λp:prod(num, num). "+
									"    adic_field(E, W).mul(«lift»(adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p))"))))
			}))
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		yBall := ballParts(a, a.Unfolded(yIn, local_fields.AdicIdealDef))
		yOrder := a.Have(
			"y has order at least 0 at W",
			"&0 ≤ adic_order(E, W, y)",
			By(yNonzero, yBall[1]))
		negative := a.SupposeNot()
		k := a.TermAs[Nat]("«e» * m + 1")
		kInt := a.TermAs[Int]("&(«e» * m + 1)")
		yk := a.TermAs[Complex](
			"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1)")
		powerFacts := a.Conjuncts(
			a.Have(
				"y^k, k = e·m + 1, is nonzero, of order k·ord(y) at W, with v(y^k) = k·v(y)",
				"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1) ∈ "+
					"adic_field(E, W).carrier ∧ "+
					"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1) ≠ "+
					"adic_field(E, W).zero ∧ "+
					"adic_order(E, W, monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1)) = "+
					"&(«e» * m + 1) * adic_order(E, W, y) ∧ "+
					"v(monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1)) = &(«e» * m + 1) * v(y)",
				ByArith(
					modelW[1],
					valuation,
					yBall[0],
					yNonzero,
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, y, k),
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(v, y, k),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(y, k))),
			"y^k lies in the completion at W",
			"y^k is not 0",
			"y^k has order k·ord(y)",
			"v(y^k) = k·v(y)")
		powerIntegral := a.Have(
			"so y^k lies in 𝒪_W",
			"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1) ∈ adic_ideal(E, W, 0)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(
				powerFacts[0],
				a.Have(
					"its order k·ord(y) is at least 0",
					"&0 ≤ adic_order(E, W, monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1))",
					ByArith(powerFacts[2], yOrder, int_ring.LessEqMul.At(kInt, a.TermAs[Int]("adic_order(E, W, y)"))))))
		product := a.Have(
			"l·y^k is nonzero, with v(l·y^k) = e·m + k·v(y)",
			"adic_field(E, W).mul(l, "+
				"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1)) ≠ "+
				"adic_field(E, W).zero ∧ "+
				"v(adic_field(E, W).mul(l, "+
				"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1))) = "+
				"&«e» * &m + &(«e» * m + 1) * v(y)",
			ByArith(
				fieldW,
				lParts[0],
				lParts[1],
				lParts[2],
				powerFacts[0],
				powerFacts[1],
				powerFacts[3],
				vLaw.At(l, yk)))
		a.Show(
			"yet v(y) ≤ −1 gives e·m + k·v(y) ≤ e·m − k = −1",
			ByArith(
				product,
				a.Have(
					"so v(l·y^k) ≥ 0",
					"&0 ≤ "+
						"v(adic_field(E, W).mul(l, "+
						"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, «e» * m + 1)))",
					BySets(product, powerIntegral, scaled.At(yk), field_completion.AdicBallDef)),
				negative,
				int_ring.LessEqMulLeft.At(kInt, a.TermAs[Int]("v(y)"), a.TermAs[Int]("-&1"))))
	}),
})}

// AdicValuationUnique — a valuation v of the completion at W that agrees with
// e·ord on the lift of the completion at P is the order at W. It is nonnegative
// on 𝒪_W by AdicValuationNonnegative; for π of order 1 at W and ϖ of order 1
// at P, w = λ(ϖ)/πᵉ has order 0, so w and 1/w lie in 𝒪_W and v(w) = 0, and
// e = v(λ(ϖ)) = v(w) + e·v(π) gives v(π) = 1. A valuation nonnegative where
// the order is, and 1 at an element of order 1, is the order.
var AdicValuationUnique = adicValuationUniqueThm{family.Add(registry.ProofEntry{
	Name: "AdicValuationUnique",
	Key:  "prop_461c06fbe06f049a",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀v:(complex → int). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"valuation_order(field_ring(adic_field(E, W)), v)",
			"∀x:complex. x ∈ field_units(adic_field(F, P)).carrier ⇒ v(«lift»(x)) = &«e» * adic_order(F, P, x)",
			"y ∈ field_units(adic_field(E, W)).carrier",
		},
		Conclusion: "v(y) = adic_order(E, W, y)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		v *Arrow[Complex, Int],
		valuation, extends Fact,
		y *Expr[Complex],
		yUnit Fact,
	) {
		hosts := ExtensionHosts(a, extension, above)
		modelW := ChosenModelParts(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		vLaw := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(«e») ∧ int_of_num(1) ≤ int_of_num(«e»)",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		nonnegative := a.Have(
			"v is at least 0 wherever the order at W is",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ adic_field(E, W).carrier",
					"x ≠ adic_field(E, W).zero",
					"&0 ≤ adic_order(E, W, x)",
				},
				Conclusion: "&0 ≤ v(x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				hyp := b.Conjuncts(
					b.Assume(),
					"x lies in the completion at W",
					"x is not 0",
					"of order at least 0")
				b.Show(
					"x lies in 𝒪_W",
					By(
						hyp[1],
						extension,
						prime,
						above,
						valuation,
						extends,
						b.Have(
							"x lies in 𝒪_W",
							"x ∈ adic_ideal(E, W, 0)",
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							By(hyp[0], hyp[2])),
						AdicValuationNonnegative.At(F, E, P, W, v, x)))
			}))
		π, πUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"π")
		πp := a.Conjuncts(
			πUniformizer,
			"π is a unit",
			"of order 1")
		πIn := a.Conjuncts(
			a.Have(
				"π lies in the completion at W and is not 0",
				"π ∈ adic_field(E, W).carrier ∧ π ≠ adic_field(E, W).zero",
				BySets(πp[0])),
			"π lies in the completion at W",
			"π is not 0")
		ϖ, ϖUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"ϖ")
		ϖp := a.Conjuncts(
			ϖUniformizer,
			"ϖ is a unit",
			"of order 1")
		l, lDef := a.LetAs[Complex]("l", "«lift»(ϖ)")
		lParts := a.Conjuncts(
			a.Have(
				"l = λ(ϖ) lies in the completion at W, nonzero, of order e and with v(l) = e",
				"l ∈ adic_field(E, W).carrier ∧ "+
					"l ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, l) = &«e» ∧ "+
					"v(l) = &«e»",
				ByArith(
					lDef,
					ϖp[1],
					extension,
					prime,
					above,
					ϖp[0],
					extends.At(ϖ),
					AdicLiftUnit.At(F, E, P, W, ϖ))),
			"l lies in the completion at W",
			"l is not 0",
			"l has order e",
			"v(l) = e")
		e := a.TermAs[Nat]("«e»")
		powerParts := a.Conjuncts(
			a.Have(
				"πᵉ lies in the completion at W, nonzero, of order e, with v(πᵉ) = e·v(π)",
				"«power»(«e») ∈ adic_field(E, W).carrier ∧ "+
					"«power»(«e») ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, «power»(«e»)) = &«e» ∧ "+
					"v(«power»(«e»)) = &«e» * v(π)",
				ByArith(
					modelW[1],
					valuation,
					πp[1],
					πIn[0],
					πIn[1],
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, π, e),
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(v, π, e),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, e))),
			"πᵉ lies in the completion at W",
			"πᵉ is not 0",
			"πᵉ has order e",
			"v(πᵉ) = e·v(π)")
		power := a.TermAs[Complex]("«power»(«e»)")
		powerMember := a.MemberOf[on.Any](power, powerParts[0])
		inverseOrder := a.Conjuncts(
			GroupPremises(modelW[1], Read(valuation_order.InverseOrder, fieldW).At(orderW)),
			"1 has order 0",
			"an inverse has the opposite order")
		inverseV := a.Conjuncts(
			GroupPremises(valuation, Read(valuation_order.InverseOrder, fieldW).At(v)),
			"v(1) = 0",
			"v of an inverse is minus v")
		w, wDef := a.LetAs[Complex]("w", "adic_field(E, W).mul(l, adic_field(E, W).inv(«power»(«e»)))")
		inversePower := a.Conjuncts(
			a.Have(
				"1/πᵉ lies in the completion at W, nonzero, of order −e, with v = −e·v(π)",
				"adic_field(E, W).inv(«power»(«e»)) ∈ adic_field(E, W).carrier ∧ "+
					"adic_field(E, W).inv(«power»(«e»)) ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, adic_field(E, W).inv(«power»(«e»))) = -&«e» ∧ "+
					"v(adic_field(E, W).inv(«power»(«e»))) = -(&«e» * v(π))",
				ByArith(
					fieldW,
					powerParts[0],
					powerParts[1],
					powerParts[2],
					powerParts[3],
					inverseOrder[1].At(power),
					inverseV[1].At(power),
					field.InvIn.Read(fieldW).At(powerMember),
					field.MulLeftInverseOn.Read(fieldW).At(powerMember),
					field.OneNotZeroOn.Read(fieldW))),
			"1/πᵉ lies in the completion at W",
			"1/πᵉ is not 0",
			"1/πᵉ has order −e",
			"v(1/πᵉ) = −e·v(π)")
		inversePowerTerm := a.TermAs[Complex]("adic_field(E, W).inv(«power»(«e»))")
		wCarrier := a.Have(
			"w = l/πᵉ lies in the completion at W",
			"w ∈ adic_field(E, W).carrier",
			By(
				wDef,
				lParts[0],
				inversePower[0],
				comm_ring.MulIn.Read(ringW).AsFact().At(l, inversePowerTerm),
				field.FieldRingDef))
		wFacts := a.Have(
			"w is nonzero of order e − e = 0, with v(w) = e − e·v(π)",
			"w ≠ adic_field(E, W).zero ∧ adic_order(E, W, w) = &0 ∧ v(w) = &«e» - &«e» * v(π)",
			ByArith(
				fieldW,
				wDef,
				lParts[0],
				lParts[1],
				lParts[2],
				lParts[3],
				inversePower[0],
				inversePower[1],
				inversePower[2],
				inversePower[3],
				orderLaw.At(l, inversePowerTerm),
				vLaw.At(l, inversePowerTerm)))
		wParts := []Fact{wCarrier}
		wParts = append(wParts, a.Conjuncts(
			wFacts,
			"w is not 0",
			"w has order 0",
			"v(w) = e − e·v(π)")...)
		wm := a.MemberOf[on.Any](w, wParts[0])
		wInverse := a.Conjuncts(
			a.Have(
				"1/w lies in the completion at W, nonzero of order 0, with v(1/w) = −v(w)",
				"adic_field(E, W).inv(w) ∈ adic_field(E, W).carrier ∧ "+
					"adic_field(E, W).inv(w) ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, adic_field(E, W).inv(w)) = &0 ∧ "+
					"v(adic_field(E, W).inv(w)) = -v(w)",
				ByArith(
					fieldW,
					wParts[0],
					wParts[1],
					wParts[2],
					inverseOrder[1].At(w),
					inverseV[1].At(w),
					field.InvIn.Read(fieldW).At(wm),
					field.MulLeftInverseOn.Read(fieldW).At(wm),
					field.OneNotZeroOn.Read(fieldW))),
			"1/w lies in the completion at W",
			"1/w is not 0",
			"1/w has order 0",
			"v(1/w) = −v(w)")
		wNonnegative := a.Have(
			"v(w) ≥ 0, w having order 0",
			"&0 ≤ v(w)",
			By(
				wParts[0],
				wParts[1],
				a.Have(
					"w has order at least 0",
					"&0 ≤ adic_order(E, W, w)",
					ByArith(wParts[2])),
				nonnegative.At(w)))
		wInverseNonnegative := a.Have(
			"v(1/w) ≥ 0, 1/w having order 0",
			"&0 ≤ v(adic_field(E, W).inv(w))",
			By(
				wInverse[0],
				wInverse[1],
				a.Have(
					"1/w has order at least 0",
					"&0 ≤ adic_order(E, W, adic_field(E, W).inv(w))",
					ByArith(wInverse[2])),
				nonnegative.At(a.TermAs[Complex]("adic_field(E, W).inv(w)"))))
		vt := a.Have(
			"so v(w) = 0, and e·v(π) = e, whence v(π) = 1",
			"v(π) = &1",
			ByArith(wParts[3], wInverse[3], eBounds, wNonnegative, wInverseNonnegative))
		yIn := a.Conjuncts(
			a.Have(
				"y lies in the completion at W and is not 0",
				"y ∈ adic_field(E, W).carrier ∧ y ≠ adic_field(E, W).zero",
				BySets(yUnit)),
			"y lies in the completion at W",
			"y is not 0")
		a.Show(
			"a valuation nonnegative where the order is, and 1 at π, is the order",
			By(
				fieldW,
				modelW[1],
				valuation,
				nonnegative,
				πIn[0],
				πIn[1],
				πp[1],
				vt,
				yIn[0],
				yIn[1],
				ring_homomorphism.RingHomIdentity.Read(ringW),
				valuation_order.UniformizerKeepsOrder.At(
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[Fun[Complex, Complex]]("λx:complex. x"),
					orderW,
					v,
					π,
					y)))
	}),
})}
