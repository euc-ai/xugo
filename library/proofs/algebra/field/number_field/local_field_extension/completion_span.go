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
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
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
			"    adic_order(E, W, «sum»(c)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, c(m))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
		},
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
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		ringW := field.RingOn.Read(modelW[0])
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		integralCombination := a.Have(
			"a combination whose lifted coefficients lie in 𝒪_W lies in 𝒪_W",
			Statement{
				Binders: "∀d:(num → complex).",
				Hypotheses: []string{
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_lift(F, E, P, W, d(i)) ∈ adic_ideal(E, W, 0)",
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
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))) ∈ " +
							"adic_ideal(E, W, 0)",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						below := g.Have(
							"i < f(W/P)",
							"i < nf_rel_f(F, E, P, W)",
							BySets(g.Assume()))
						x := g.TermAs[Complex]("adic_lift(F, E, P, W, d(i))")
						y := g.TermAs[Complex]("adic_map(E, W, u(i))")
						xParts := ballParts(g, g.Unfolded(g.Have(
							"its lifted coefficient lies in 𝒪_W",
							"adic_lift(F, E, P, W, d(i)) ∈ adic_ideal(E, W, 0)",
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
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))"))))
			}))
		support := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero}")
		within := a.Have(
			"the nonzero coefficients have indices below f(W/P)",
			"{i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero} ⊆ "+
				"{i:num | i < nf_rel_f(F, E, P, W)}",
			BySets())
		finitely := a.Have(
			"finitely many",
			"finite({i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero})",
			By(within, num_segment.FiniteBelowStrict.At(f), finite_set.FiniteSubset.At(support, indices)))
		kIn := a.Have(
			"and k is one of them",
			"k ∈ {i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero}",
			BySets(kBelow, kNonzero))
		j, least := a.ObtainAs[Nat](
			"a nonzero coefficient c(j) of least order",
			"∃j:num. "+
				"    j ∈ {i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero} ∧ "+
				"    (∀i:num. "+
				"        i ∈ {i:num | i < nf_rel_f(F, E, P, W) ∧ c(i) ≠ adic_field(F, P).zero} ⇒ "+
				"        adic_order(F, P, c(j)) ≤ adic_order(F, P, c(i)))",
			By(
				finitely,
				kIn,
				At(
					int_ring.FiniteLeastValue, a.TermAs[Fun[Nat, Int]]("λi:num. adic_order(F, P, c(i))"), support, k)))
		leastParts := a.Conjuncts(
			least,
			"j indexes a nonzero coefficient",
			"c(j) has least order")
		jParts := a.Conjuncts(
			a.Have(
				"j < f(W/P) and c(j) ≠ 0",
				"j < nf_rel_f(F, E, P, W) ∧ c(j) ≠ adic_field(F, P).zero",
				BySets(leastParts[0])),
			"j < f(W/P)",
			"c(j) ≠ 0")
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
						leastParts[1].At(i),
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
				Conclusion: "adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ " +
					"adic_ideal(E, W, 0)",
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
		liftJ := a.TermAs[Complex]("adic_lift(F, E, P, W, c(j))")
		unitJ := a.Have(
			"c(j) is a unit",
			"c(j) ∈ field_units(adic_field(F, P)).carrier",
			BySets(cjIn, jParts[1]))
		liftJIn := a.Have(
			"its lift lies in the completion at W",
			"adic_lift(F, E, P, W, c(j)) ∈ adic_field(E, W).carrier",
			By(ring_homomorphism.MapIn.Read(lift[0]).At(cjm), field.FieldRingDef))
		liftJm := a.MemberOf[on.Any](liftJ, liftJIn)
		liftJOrder := a.Have(
			"and is nonzero, of order e·ord(c(j))",
			"adic_lift(F, E, P, W, c(j)) ≠ adic_field(E, W).zero ∧ "+
				"adic_order(E, W, adic_lift(F, E, P, W, c(j))) = &nf_rel_e(F, E, P, W) * adic_order(F, P, c(j))",
			By(
				unitJ,
				jParts[1],
				cjm,
				fieldP,
				fieldW,
				lift[2].At(cj),
				ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(cjm),
				ring_homomorphism.FieldHomomorphismInjective.Inst(
					TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
					a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
				field.FieldRingDef))
		terms := a.Have(
			"the quotient terms lie in the completion at W, and c(j) lifted times each is a term of the c(i)",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}"},
				Conclusion: "adic_field(E, W).mul( " +
					"    adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), " +
					"    adic_map(E, W, u(i))) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(adic_lift(F, E, P, W, c(j)), " +
					"    adic_field(E, W).mul( " +
					"        adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), " +
					"        adic_map(E, W, u(i)))) = " +
					"adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))",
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
					"adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))) ∈ "+
						"adic_ideal(E, W, 0)",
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
					"adic_field(E, W).mul(adic_lift(F, E, P, W, c(j)), "+
						"    adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))) = "+
						"adic_lift(F, E, P, W, c(i))",
					By(back, ring_homomorphism.MapMul.Read(lift[0]).At(cjm, qm), field.FieldRingDef))
				liftQm := h.MemberOf[on.Any](
					h.TermAs[Complex]("adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))"),
					liftQ[0])
				imagem := h.MemberOf[on.Any](h.TermAs[Complex]("adic_map(E, W, u(i))"), image[0])
				h.Show(
					"products associate in the completion at W",
					ByArith(
						fieldW,
						Scaled(h.TermAs[Complex]("adic_map(E, W, u(i))"), multiplicative),
						liftQ[0],
						image[0],
						liftJIn,
						ring_homomorphism.MapIn.Read(lift[0]).At(cim),
						comm_ring.MulIn.Read(ringW).At(liftQm, imagem),
						field.FieldRingDef))
			}))
		quotientSummands := a.TermAs[Fun[Nat, Complex]](
			"λi:num. " +
				"    adic_field(E, W).mul( " +
				"        adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), " +
				"        adic_map(E, W, u(i)))")
		factor := a.Have(
			"the combination of the c(i) is the lift of c(j) times that of the quotients",
			"«sum»(c) = "+
				"adic_field(E, W).mul(adic_lift(F, E, P, W, c(j)), "+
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
						"    adic_field(E, W).mul(adic_lift(F, E, P, W, c(j)), "+
						"        adic_field(E, W).mul( "+
						"            adic_lift(F, E, P, W, adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i))), "+
						"            adic_map(E, W, u(i))))"),
					a.TermAs[Fun[Nat, Complex]](
						"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, u(i)))")),
				field.FieldRingDef))
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		sumOrder := a.Have(
			"so it is nonzero, of order e·ord(c(j)) + 0",
			"«sum»(c) ≠ adic_field(E, W).zero ∧ "+
				"adic_order(E, W, «sum»(c)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, c(j))",
			ByArith(
				fieldW,
				factor,
				liftJIn,
				liftJOrder,
				unit,
				wholeParts[0],
				orderLaw.At(
					liftJ, a.TermAs[Complex]("«sum»(λi:num. adic_field(F, P).mul(adic_field(F, P).inv(c(j)), c(i)))"))))

		a.Take(j)
		a.Show(
			"c(j) is a nonzero coefficient of least order, and the combination has e times its order",
			BySets(jParts[0], jParts[1], leastParts[1], sumOrder))
	}),
})}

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
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«series»(c) ∈ adic_ideal(E, W, n) ⇔ " +
			"(∀i j:num. " +
			"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ∧ c(i, j) ≠ adic_field(F, P).zero ⇒ " +
			"    &n ≤ &nf_rel_e(F, E, P, W) * adic_order(F, P, c(i, j)) + &j)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "term", Text: "λj:num. " +
				"    adic_field(E, W).mul(«sum»(λi:num. c(i, j)), " +
				"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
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
		hosts := extensionHosts(a, extension, above)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		e := a.TermAs[Int]("&nf_rel_e(F, E, P, W)")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digits := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		termMap := a.TermAs[Fun[Nat, Complex]]("«term»")
		eNonnegative := a.Have(
			"e ≥ 0",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W))",
			ByArith())
		πParts := a.Conjuncts(
			a.Have(
				"π lies in the completion at W and is not 0",
				"π ∈ adic_field(E, W).carrier ∧ π ≠ adic_field(E, W).zero",
				BySets(unit)),
			"π lies in the completion at W",
			"π is not 0")
		powers := a.Have(
			"the powers of π lie in the completion at W, πʲ nonzero of order j",
			"∀j:num. "+
				"    «power»(j) ∈ adic_field(E, W).carrier ∧ "+
				"    «power»(j) ≠ adic_field(E, W).zero ∧ "+
				"    adic_order(E, W, «power»(j)) = &j",
			a.ForEach(func(j *Expr[Nat]) Action {
				return ByArith(
					modelW[1],
					order,
					πParts[0],
					πParts[1],
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, π, j),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j))
			}))
		images := a.Have(
			"the uᵢ lie in the completion at W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			BySets(integral, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		products := a.Have(
			"each product λ(c(i, j))·uᵢ lies in the completion at W",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "j < nf_rel_e(F, E, P, W)"},
				Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i))) ∈ " +
					"adic_field(E, W).carrier",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				coefficient := b.MemberOf[on.Any](c.Apply(i, j), b.Have(
					"c(i, j) lies in the completion at P",
					"c(i, j) ∈ adic_field(F, P).carrier",
					By(below[0], below[1], cIn.At(i, j))))
				b.Show(
					"a lift times an element of the completion",
					By(
						below[0],
						images.At(i),
						ring_homomorphism.MapIn.Read(lift[0]).At(coefficient),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("adic_lift(F, E, P, W, c(i, j))"),
							b.TermAs[Complex]("adic_map(E, W, u(i))")),
						field.FieldRingDef))
			}))
		termIn := a.Have(
			"each term lies in the completion at W",
			"∀k:num. k ∈ {j:num | j < nf_rel_e(F, E, P, W)} ⇒ «term»(k) ∈ adic_field(E, W).carrier",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("k")
				below := b.Have(
					"k < e",
					"k < nf_rel_e(F, E, P, W)",
					BySets(b.Assume()))
				digit := b.Have(
					"its digit is a finite sum of elements of the completion",
					"«sum»(λi:num. c(i, k)) ∈ adic_field(E, W).carrier",
					By(
						below,
						products,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ringW)).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, k)), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
				b.Show(
					"times a power of π",
					By(
						digit,
						powers.At(j),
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
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i))) = " +
							"adic_field(E, W).zero",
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
								images.At(i),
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
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
				b.Show(
					"and so is its term",
					ByArith(fieldW, digit, powers.At(j)))
			}))
		liveDigit := a.Have(
			"a digit with a nonzero coefficient has a nonzero term, of order "+
				"e·ord(c(m, j)) + j for a nonzero coefficient c(m, j) of least order",
			Statement{
				Binders: "∀k j:num.",
				Hypotheses: []string{
					"k < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
					"c(k, j) ≠ adic_field(F, P).zero",
				},
				Conclusion: "∃m:num. " +
					"    m < nf_rel_f(F, E, P, W) ∧ " +
					"    c(m, j) ≠ adic_field(F, P).zero ∧ " +
					"    (∀i:num. " +
					"        i < nf_rel_f(F, E, P, W) ∧ c(i, j) ≠ adic_field(F, P).zero ⇒ " +
					"        adic_order(F, P, c(m, j)) ≤ adic_order(F, P, c(i, j))) ∧ " +
					"    «term»(j) ≠ adic_field(E, W).zero ∧ " +
					"    adic_order(E, W, «term»(j)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, c(m, j)) + &j",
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
						"    adic_order(E, W, «sum»(λi:num. c(i, j))) = &nf_rel_e(F, E, P, W) * adic_order(F, P, c(m, j))",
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
				digitIn := b.Have(
					"the digit lies in the completion at W",
					"«sum»(λi:num. c(i, j)) ∈ adic_field(E, W).carrier",
					By(
						hyp[1],
						products,
						num_segment.FiniteBelowStrict.At(f),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ringW)).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i)))")),
						field.FieldRingDef))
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
						digitIn,
						powers.At(j),
						orderLaw.At(b.TermAs[Complex]("«sum»(λi:num. c(i, j))"), b.TermAs[Complex]("«power»(j)"))))
			}))
		distinct := a.Have(
			"orders e·x + j and e·y + k with j and k below e agree only when j = k",
			Statement{
				Binders: "∀x y:int. ∀j k:num.",
				Hypotheses: []string{
					"j < nf_rel_e(F, E, P, W)",
					"k < nf_rel_e(F, E, P, W)",
					"&nf_rel_e(F, E, P, W) * x + &j = &nf_rel_e(F, E, P, W) * y + &k",
				},
				Conclusion: "j = k",
			},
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
					"∀k:num. k ∈ {j:num | j < nf_rel_e(F, E, P, W)} ⇒ «term»(k) ∈ adic_ideal(E, W, n)",
					Derive(func(g *Argument) {
						j := g.FixAs[Nat]("k")
						inDigits := g.Assume()
						below := g.Have(
							"k < e",
							"k < nf_rel_e(F, E, P, W)",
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
								m, live := h.UnpackAs[Nat](GroupPremises(ip[0], below, ip[1], liveDigit.At(i, j)), "m")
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
									ByArith(inDigits, termIn.At(j), parts[4], parts[0], below, parts[1], bound.At(m, j)))
							})
						g.Otherwise(
							"every coefficient of the digit vanishes, and so does the term",
							func(h *Argument, none Fact) {
								h.Show(
									"0 lies in every ideal",
									Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
									By(inDigits, termIn.At(j), none, zeroDigit.At(j)))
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
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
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
				support := b.TermAs[Set[Nat]](
					"{k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero}")
				finitely := b.Have(
					"finitely many terms are nonzero",
					"finite({k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero})",
					By(
						b.Have(
							"they have indices below e",
							"{k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero} ⊆ "+
								"{j:num | j < nf_rel_e(F, E, P, W)}",
							BySets()),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
						finite_set.FiniteSubset.At(support, digits)))
				jIn := b.Have(
					"the term of j is one of them",
					"j ∈ {k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero}",
					BySets(hyp[1], liveParts[3]))
				l, least := b.ObtainAs[Nat](
					"a nonzero term of least order",
					"∃l:num. "+
						"    l ∈ {k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero} ∧ "+
						"    (∀k:num. "+
						"        k ∈ {k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero} ⇒ "+
						"        adic_order(E, W, «term»(l)) ≤ adic_order(E, W, «term»(k)))",
					By(
						finitely,
						jIn,
						At(
							int_ring.FiniteLeastValue,
							b.TermAs[Fun[Nat, Int]]("λk:num. adic_order(E, W, «term»(k))"),
							support,
							j)))
				leastParts := b.Conjuncts(
					least,
					"l indexes a nonzero term",
					"of least order")
				lParts := b.Conjuncts(
					b.Have(
						"l < e and the term of l is nonzero",
						"l < nf_rel_e(F, E, P, W) ∧ «term»(l) ≠ adic_field(E, W).zero",
						BySets(leastParts[0])),
					"l < e",
					"the term of l is nonzero")
				lOrder := b.Have(
					"its order is e·x + l for an integer x",
					"∃x:int. adic_order(E, W, «term»(l)) = &nf_rel_e(F, E, P, W) * x + &l",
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
							"k ∈ {j:num | j < nf_rel_e(F, E, P, W)}",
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
							"k < nf_rel_e(F, E, P, W)",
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
								leastParts[1].At(k),
								g.Have(
									"k is the index of a nonzero term",
									"k ∈ {k:num | k < nf_rel_e(F, E, P, W) ∧ «term»(k) ≠ adic_field(E, W).zero}",
									BySets(below, kHyp[2])),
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
							"l ∈ {j:num | j < nf_rel_e(F, E, P, W)}",
							BySets(lParts[0])),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
						valuation_order.UniqueExtremeOrderNonzero.Read(ringW).At(orderW, digits, termMap, l),
						field.FieldRingDef))
				idealParts := ballParts(b, b.Unfolded(inIdeal, local_fields.AdicIdealDef))
				b.Show(
					"n ≤ ord(series) = ord(term of l) ≤ ord(term of j) = e·ord(c(m, j)) + j ≤ e·ord(c(i, j)) + j",
					ByArith(
						extreme,
						idealParts[1],
						liveParts[4],
						leastParts[1].At(j),
						jIn,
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
	Key:  "prop_3599a3f80da53636",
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
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
			"x ∈ adic_field(F, P).carrier",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ δ(i) ∈ adic_field(F, P).carrier",
			"s < nf_rel_e(F, E, P, W)",
		},
		Conclusion: "adic_field(E, W).add(«series»(c₁), «series»(c₂)) = " +
			"«series»(λi:num. λj:num. adic_field(F, P).add(c₁(i, j), c₂(i, j))) ∧ " +
			"adic_field(E, W).mul(adic_lift(F, E, P, W, x), «series»(c₁)) = " +
			"«series»(λi:num. λj:num. adic_field(F, P).mul(x, c₁(i, j))) ∧ " +
			"«series»(λi:num. λj:num. COND(j = s, δ(i), adic_field(F, P).zero)) = " +
			"adic_field(E, W).mul(«sum»(δ), «power»(s)) ∧ " +
			"«series»(c₁) ∈ adic_field(E, W).carrier ∧ " +
			"«sum»(δ) ∈ adic_field(E, W).carrier",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral Fact,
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
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringP := field.RingOn.Read(modelP[0])
		ringW := field.RingOn.Read(fieldW)
		addMonoid := comm_ring.AddMonoidOn.Read(ringW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digits := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		addW := a.TermAs[Op[Complex]]("adic_field(E, W).add")
		zeroW := a.TermAs[Complex]("adic_field(E, W).zero")
		xm := a.MemberOf[on.Any](x, xIn)
		liftX := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_lift(F, E, P, W, x)"),
			a.Have(
				"λ(x) lies in the completion at W",
				"adic_lift(F, E, P, W, x) ∈ adic_field(E, W).carrier",
				By(ring_homomorphism.MapIn.Read(lift[0]).At(xm), field.FieldRingDef)))
		πIn := a.Have(
			"π lies in the completion at W",
			"π ∈ adic_field(E, W).carrier",
			BySets(unit))
		images := a.Have(
			"the uᵢ lie in the completion at W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			BySets(integral, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		powers := a.Have(
			"the powers of π lie in the completion at W",
			"∀j:num. «power»(j) ∈ adic_field(E, W).carrier",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(πIn, ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j), field.FieldRingDef)
			}))
		terms := a.Have(
			"a lifted coefficient times uᵢ lies in the completion at W",
			Statement{
				Binders:    "∀d:(num → complex). ∀i:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))) ∈ " +
					"adic_field(E, W).carrier",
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
							b.TermAs[Complex]("adic_lift(F, E, P, W, d(i))"), b.TermAs[Complex]("adic_map(E, W, u(i))")),
						field.FieldRingDef))
			}))
		digitIn := a.Have(
			"a digit with coefficients in the completion at P lies in the completion at W",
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
						finite_sum.ModuleSumIn.Read(addMonoid).At(
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))")),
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
						Conclusion: "adic_field(E, W).add( " +
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))), " +
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, g(i)), adic_map(E, W, u(i)))) = " +
							"adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).add(d(i), g(i))), " +
							"    adic_map(E, W, u(i)))",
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
							"adic_lift(F, E, P, W, adic_field(F, P).add(d(i), g(i))) = "+
								"adic_field(E, W).add(adic_lift(F, E, P, W, d(i)), adic_lift(F, E, P, W, g(i)))",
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
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, g(i)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).add( "+
									"        adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))), "+
									"        adic_field(E, W).mul(adic_lift(F, E, P, W, g(i)), adic_map(E, W, u(i))))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).add(d(i), g(i))), "+
									"        adic_map(E, W, u(i)))")),
						field.FieldRingDef))
			}))
		digitScale := a.Have(
			"λ(x) times a digit is the digit of x times its coefficients",
			Statement{
				Binders:    "∀d:(num → complex).",
				Hypotheses: []string{"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ d(i) ∈ adic_field(F, P).carrier"},
				Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, x), «sum»(d)) = " +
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
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, x), " +
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))) = " +
							"adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).mul(x, d(i))), adic_map(E, W, u(i)))",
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
							"adic_lift(F, E, P, W, adic_field(F, P).mul(x, d(i))) = "+
								"adic_field(E, W).mul(adic_lift(F, E, P, W, x), adic_lift(F, E, P, W, d(i)))",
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
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							addW,
							zeroW,
							residues,
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, x), "+
									"        adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"),
							b.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).mul(x, d(i))), "+
									"        adic_map(E, W, u(i)))")),
						field.FieldRingDef))
			}))
		outer := a.Have(
			"digit by digit, the terms of c₁ and c₂ add to the term "+
				"of c₁ + c₂, and λ(x) scales the term of c₁ to that of x·c₁",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < nf_rel_e(F, E, P, W)}"},
				Conclusion: "adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j)) ∈ adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).add(adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)), " +
					"    adic_field(E, W).mul(«sum»(λi:num. c₂(i, j)), «power»(j))) = " +
					"adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).add(c₁(i, j), c₂(i, j))), «power»(j)) ∧ " +
					"adic_field(E, W).mul(adic_lift(F, E, P, W, x), " +
					"    adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j))) = " +
					"adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).mul(x, c₁(i, j))), «power»(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Have(
					"j < e",
					"j < nf_rel_e(F, E, P, W)",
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
					By(first, digitIn.At(d1)))
				in2 := b.Have(
					"the digit of c₂ lies in the completion at W",
					"«sum»(λi:num. c₂(i, j)) ∈ adic_field(E, W).carrier",
					By(second, digitIn.At(d2)))
				sum := b.Have(
					"the digits add",
					"adic_field(E, W).add(«sum»(λi:num. c₁(i, j)), «sum»(λi:num. c₂(i, j))) = "+
						"«sum»(λi:num. adic_field(F, P).add(c₁(i, j), c₂(i, j)))",
					By(both, digitAdd.At(d1, d2)))
				scaled := b.Have(
					"and scale",
					"adic_field(E, W).mul(adic_lift(F, E, P, W, x), «sum»(λi:num. c₁(i, j))) = "+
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
								powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									b.TermAs[Complex]("«sum»(λi:num. c₁(i, j))"), power),
								field.FieldRingDef)),
						Case(
							"the term of c₂ lies in the completion",
							By(
								in2,
								powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									b.TermAs[Complex]("«sum»(λi:num. c₂(i, j))"), power),
								field.FieldRingDef)),
						Case(
							"the terms add",
							sum.RwRev(),
							ByArith(fieldW, in1, in2, powers.At(j))),
						Case(
							"the term scales",
							scaled.RwRev(),
							ByArith(fieldW, in1, liftX, powers.At(j)))))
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
						Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).zero), " +
							"    adic_map(E, W, u(i))) = " +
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
							"adic_lift(F, E, P, W, adic_field(F, P).zero) = adic_field(E, W).zero",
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
						"λi:num. "+
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).zero), adic_map(E, W, u(i)))")),
				field.FieldRingDef))
		placed := a.Have(
			"the terms of δ placed at s lie in the completion at W and vanish off s",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < nf_rel_e(F, E, P, W)}"},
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
					By(columnIn, digitIn.At(column)))
				b.Show(
					"times a power of π; off s the digit has zero coefficients",
					SplitConjAll(
						Case(
							"the term lies in the completion at W",
							By(
								digit,
								powers.At(j),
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
									ByArith(fieldW, powers.At(j)))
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
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, x), "+
									"        adic_field(E, W).mul(«sum»(λi:num. c₁(i, j)), «power»(j)))"),
							a.TermAs[Fun[Nat, Complex]](
								"λj:num. adic_field(E, W).mul(«sum»(λi:num. adic_field(F, P).mul(x, c₁(i, j))), «power»(j))")),
						field.FieldRingDef)),
				Case(
					"the series of a single digit is its term",
					By(
						placed,
						a.Have(
							"s is a digit",
							"s ∈ {j:num | j < nf_rel_e(F, E, P, W)}",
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
					By(δIn, digitIn.At(δ)))))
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
			"    (∀i j:num. " +
			"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ " +
			"    adic_field(E, W).sub(y, «series»(c)) ∈ adic_ideal(E, W, N)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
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
		N *Expr[Nat],
	) {
		residue := a.Conjuncts(
			a.Unfolded(residueBasis, AdicResidueBasisDef),
			"the uᵢ lie in 𝒪_W",
			"every element of 𝒪_W is a combination of them modulo 𝔪_W",
			"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")
		integral := residue[0]
		spanning := residue[1]
		independent := residue[2]
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
		eNonzero := a.Have(
			"e is not 0",
			"nf_rel_e(F, E, P, W) ≠ 0",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		πParts := a.Conjuncts(
			a.Have(
				"π lies in the completion at W and is not 0",
				"π ∈ adic_field(E, W).carrier ∧ π ≠ adic_field(E, W).zero",
				BySets(unit)),
			"π lies in the completion at W",
			"π is not 0")
		powers := a.Have(
			"the powers of π lie in the completion at W, πʲ nonzero of order j",
			"∀j:num. "+
				"    «power»(j) ∈ adic_field(E, W).carrier ∧ "+
				"    «power»(j) ≠ adic_field(E, W).zero ∧ "+
				"    adic_order(E, W, «power»(j)) = &j",
			a.ForEach(func(j *Expr[Nat]) Action {
				return ByArith(
					modelW[1],
					order,
					πParts[0],
					πParts[1],
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, π, j),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j))
			}))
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
					"∃q s:num. N = q * nf_rel_e(F, E, P, W) + s ∧ s < nf_rel_e(F, E, P, W)",
					By(eNonzero, nat_div_mod.DivModExist.At(N, e)))
				div := b.Conjuncts(
					division,
					"N = q·e + s",
					"s < e")
				t, tParts := b.UnpackAs[Complex](
					b.Conjuncts(
						GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
						"the completion at P is a model",
						"it has an element of order 1")[1],
					"t")
				tp := b.Conjuncts(
					tParts,
					"t is a unit",
					"of order 1")
				tIn := b.Conjuncts(
					b.Have(
						"t lies in the completion at P and is not 0",
						"t ∈ adic_field(F, P).carrier ∧ t ≠ adic_field(F, P).zero",
						BySets(tp[0])),
					"t lies in the completion at P",
					"t is not 0")
				tq := b.TermAs[Complex]("monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q)")
				tqParts := b.Conjuncts(
					b.Have(
						"t^q lies in the completion at P, nonzero of order q",
						"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q) ∈ adic_field(F, P).carrier ∧ "+
							"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q) ≠ adic_field(F, P).zero ∧ "+
							"adic_order(F, P, monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q)) = &q",
						ByArith(
							modelP[1],
							tp[1],
							tIn[0],
							tIn[1],
							valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, t, q),
							ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(t, q))),
					"t^q lies in the completion at P",
					"t^q is not 0",
					"t^q has order q")
				tqm := b.MemberOf[on.Any](tq, tqParts[0])
				tqIntegral := b.Have(
					"t^q lies in 𝒪_P",
					"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q) ∈ adic_ideal(F, P, 0)",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					ByArith(tqParts[0], tqParts[2]))
				lt, ltDef := b.LetAs[Complex](
					"l", "adic_lift(F, E, P, W, monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q))")
				ltParts := b.Conjuncts(
					b.Have(
						"its lift l lies in the completion at W, nonzero of order e·q",
						"l ∈ adic_field(E, W).carrier ∧ "+
							"l ≠ adic_field(E, W).zero ∧ "+
							"adic_order(E, W, l) = &nf_rel_e(F, E, P, W) * &q",
						By(
							ltDef,
							tqParts[1],
							tqParts[2],
							tqm,
							fieldP,
							fieldW,
							b.Have(
								"t^q is a unit",
								"monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q) ∈ "+
									"field_units(adic_field(F, P)).carrier",
								BySets(tqParts[0], tqParts[1])),
							lift[2].At(tq),
							ring_homomorphism.MapIn.Read(lift[0]).At(tqm),
							ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(tqm),
							ring_homomorphism.FieldHomomorphismInjective.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
								b.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
								b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
								b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
							field.FieldRingDef)),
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
							ltParts[0],
							ltParts[1],
							ltParts[2],
							powers.At(s),
							div[0],
							orderLaw.At(lt, b.TermAs[Complex]("«power»(s)")),
							comm_ring.MulIn.Read(ringW).AsFact().At(lt, b.TermAs[Complex]("«power»(s)")))),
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
						"    adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), " +
						"        COND(j = s, d(i), adic_field(F, P).zero))")
				placedIntegral := b.Have(
					"d placed at the digit s has coefficients in 𝒪_P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "COND(j = s, d(i), adic_field(F, P).zero) ∈ adic_ideal(F, P, 0)",
					},
					By(dp[0], zeroIn))
				correctionIntegral := b.Have(
					"so does t^q times it",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), " +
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
								tqIntegral,
								placedIntegral.At(i, j),
								comm_ring.SubringMul.At(
									h.TermAs[RingOps[Complex]]("field_ring(adic_field(F, P))"),
									h.TermAs[Set[Complex]]("adic_ideal(F, P, 0)"),
									tq,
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
						integral,
						unit,
						b.Have(
							"the coefficients of c and of the correction lie in the completion at P",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < nf_rel_f(F, E, P, W)",
									"j < nf_rel_e(F, E, P, W)",
								},
								Conclusion: "c(i, j) ∈ adic_field(F, P).carrier ∧ " +
									"adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), " +
									"    COND(j = s, d(i), adic_field(F, P).zero)) ∈ " +
									"adic_field(F, P).carrier",
							},
							By(cp[0], correctionIntegral, integralCarrier)),
						tqParts[0],
						dCarrier,
						div[1],
						AdicSeriesLinear.At(F, E, P, W, u, π, c, correction, tq, d, s)),
					"the series of c plus that of the correction is the series of the sum",
					"λ(t^q) times the series of c is that of t^q·c",
					"the series of d placed at s is Σᵢ λ(dᵢ)·uᵢ times πˢ",
					"the series of c lies in the completion at W",
					"so does Σᵢ λ(dᵢ)·uᵢ")
				scaled := b.Conjuncts(
					GroupPremises(
						extension,
						prime,
						above,
						integral,
						unit,
						b.Have(
							"the coefficients of d placed at s lie in the completion at P",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < nf_rel_f(F, E, P, W)",
									"j < nf_rel_e(F, E, P, W)",
								},
								Conclusion: "COND(j = s, d(i), adic_field(F, P).zero) ∈ adic_field(F, P).carrier ∧ " +
									"COND(j = s, d(i), adic_field(F, P).zero) ∈ adic_field(F, P).carrier",
							},
							By(placedIntegral, integralCarrier)),
						tqParts[0],
						dCarrier,
						div[1],
						AdicSeriesLinear.At(F, E, P, W, u, π, placed, placed, tq, d, s)),
					"the series of d placed at s, twice",
					"λ(t^q) times the series of d placed at s is the series of the correction",
					"the series of d placed at s is Σᵢ λ(dᵢ)·uᵢ times πˢ",
					"the series of d placed at s lies in the completion at W",
					"so does Σᵢ λ(dᵢ)·uᵢ")
				scaledByL := b.Have(
					"l times the series of d placed at s is the series of the correction",
					"adic_field(E, W).mul(l, «series»(λi:num. λj:num. COND(j = s, d(i), adic_field(F, P).zero))) = "+
						"«series»(λi:num. λj:num. "+
						"        adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), "+
						"            COND(j = s, d(i), adic_field(F, P).zero)))",
					By(ltDef, scaled[1]))
				identity := b.Have(
					"so the new remainder is g·(z − Σᵢ λ(dᵢ)·uᵢ)",
					"adic_field(E, W).sub(y, "+
						"    «series»(λi:num. λj:num. "+
						"            adic_field(F, P).add(c(i, j), "+
						"                adic_field(F, P).mul( "+
						"                    monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), "+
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
						ltParts[0],
						powers.At(s),
						gParts[0],
						gParts[1],
						ltParts[1],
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
						"        adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), " +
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
												"adic_field(F, P).mul(monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, t, q), "+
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

// AdicSeriesDifference — the series of c₁ − c₂, spelled c₁ + (−1)·c₂, is the
// difference of the series of c₁ and c₂, both of which lie in the completion
// at W: the series of c₁ plus that of (−1)·c₂, and the latter is λ(−1) = −1
// times the series of c₂.
var AdicSeriesDifference = adicSeriesDifferenceThm{family.Add(registry.ProofEntry{
	Name: "AdicSeriesDifference",
	Key:  "prop_70fd3cb1b57b2204",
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
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_ideal(E, W, 0)",
			"π ∈ field_units(adic_field(E, W)).carrier",
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "«series»( " +
			"    λi:num. λj:num. adic_field(F, P).add(c₁(i, j), adic_field(F, P).mul(«minus», c₂(i, j)))) = " +
			"adic_field(E, W).sub(«series»(c₁), «series»(c₂)) ∧ " +
			"«series»(c₁) ∈ adic_field(E, W).carrier ∧ " +
			"«series»(c₂) ∈ adic_field(E, W).carrier",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "minus", Text: "adic_field(F, P).neg(adic_field(F, P).one)"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
		u *Arrow[Nat, Complex],
		integral Fact,
		π *Expr[Complex],
		unit Fact,
		c1, c2 *Arrow2[Nat, Nat, Complex],
		both Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringP := field.RingOn.Read(modelP[0])
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		one := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).one"),
			a.Have(
				"1 lies in the completion at P",
				"adic_field(F, P).one ∈ adic_field(F, P).carrier",
				By(comm_ring.OneIn.Read(ringP))))
		minusOne := a.MemberOf[on.Any](
			a.TermAs[Complex]("«minus»"),
			a.Have(
				"−1 lies in the completion at P",
				"«minus» ∈ adic_field(F, P).carrier",
				By(comm_ring.NegIn.Read(ringP).At(one), field.FieldRingDef)))
		liftMinus := a.Have(
			"the lift takes −1 to −1",
			"adic_lift(F, E, P, W, «minus») = adic_field(E, W).neg(adic_field(E, W).one)",
			By(
				ring_homomorphism.MapNeg.Read(lift[0]).At(one),
				ring_homomorphism.MapOne.Read(lift[0]),
				field.FieldRingDef))
		zeroDigit := a.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero")
		zeroCarrier := a.Have(
			"0 lies in the completion at P",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
			By(comm_ring.ZeroIn.Read(ringP)))
		ePositive := a.Have(
			"0 is a digit",
			"0 < nf_rel_e(F, E, P, W)",
			By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		second := a.Have(
			"the entries of c₂ lie in the completion at P",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
				},
				Conclusion: "c₂(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
			},
			By(both))
		negated := a.TermAs[Fun2[Nat, Nat, Complex]](
			"λi:num. λj:num. adic_field(F, P).mul(«minus», c₂(i, j))")
		scaled := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				integral,
				unit,
				second,
				minusOne,
				zeroCarrier,
				ePositive,
				AdicSeriesLinear.At(F, E, P, W, u, π, c2, c2, minusOne, zeroDigit, a.TermAs[Nat]("0"))),
			"the series of c₂ twice",
			"λ(−1) times the series of c₂ is the series of −c₂",
			"a single digit",
			"the series of c₂ lies in the completion at W",
			"a digit lies in it")
		negIn := a.Have(
			"the entries of −c₂ lie in the completion at P",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
				},
				Conclusion: "c₁(i, j) ∈ adic_field(F, P).carrier ∧ " +
					"adic_field(F, P).mul(«minus», c₂(i, j)) ∈ adic_field(F, P).carrier",
			},
			Derive(func(g *Argument) {
				g.FixAs[Nat]("i")
				g.FixAs[Nat]("j")
				below := g.Assume()
				g.Show(
					"products stay in the completion",
					By(
						below,
						both,
						comm_ring.MulIn.Read(ringP).AsFact().At(
							g.TermAs[Complex]("«minus»"), g.TermAs[Complex]("c₂(i, j)")),
						minusOne,
						field.FieldRingDef))
			}))
		added := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				integral,
				unit,
				negIn,
				minusOne,
				zeroCarrier,
				ePositive,
				AdicSeriesLinear.At(F, E, P, W, u, π, c1, negated, minusOne, zeroDigit, a.TermAs[Nat]("0"))),
			"the series of c₁ plus that of −c₂ is the series of the sum",
			"a scaling",
			"a single digit",
			"the series of c₁ lies in the completion at W",
			"a digit lies in it")
		a.Show(
			"λ(−1) is −1",
			SplitConjAll(
				Case(
					"the difference",
					added[0].RwRev(),
					scaled[1].RwRev(),
					liftMinus.Rw(),
					ByArith(fieldW, scaled[3], added[3])),
				Case(
					"the series of c₁ lies in the completion",
					By(added[3])),
				Case(
					"so does that of c₂",
					By(scaled[3]))))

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
			"    (∀i j:num. " +
			"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ " +
			"    y = «series»(c)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "minus", Text: "adic_field(F, P).neg(adic_field(F, P).one)"},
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
		residue := a.Conjuncts(
			a.Unfolded(residueBasis, AdicResidueBasisDef),
			"the uᵢ lie in 𝒪_W",
			"every element of 𝒪_W is a combination of them modulo 𝔪_W",
			"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")
		integral := residue[0]
		independent := residue[2]
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		e := a.TermAs[Int]("&nf_rel_e(F, E, P, W)")
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W)) ∧ "+
				"int_of_num(1) ≤ int_of_num(nf_rel_e(F, E, P, W))",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		yCarrier := a.Have(
			"y lies in the completion at W",
			"y ∈ adic_field(E, W).carrier",
			BySets(yIn, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		integralCarrier := a.Have(
			"𝒪_P lies in the completion at P",
			"∀x:complex. x ∈ adic_ideal(F, P, 0) ⇒ x ∈ adic_field(F, P).carrier",
			BySets(local_fields.AdicIdealDef, field_completion.AdicBallDef))
		one := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).one"),
			a.Have(
				"1 lies in the completion at P",
				"adic_field(F, P).one ∈ adic_field(F, P).carrier",
				By(comm_ring.OneIn.Read(ringP))))
		minusOne := a.MemberOf[on.Any](
			a.TermAs[Complex]("«minus»"),
			a.Have(
				"−1 lies in the completion at P",
				"«minus» ∈ adic_field(F, P).carrier",
				By(comm_ring.NegIn.Read(ringP).At(one), field.FieldRingDef)))
		ePositive := a.Have(
			"0 is a digit",
			"0 < nf_rel_e(F, E, P, W)",
			By(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		fieldWTerm := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		approximants := a.Have(
			"y has a series approximation with coefficients in 𝒪_P to every precision",
			"∀N:num. ∃c:(num → num → complex). "+
				"    (∀i j:num. "+
				"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_ideal(F, P, 0)) ∧ "+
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
				"    (∀i j:num. "+
				"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ "+
				"        C(N, i, j) ∈ adic_ideal(F, P, 0)) ∧ "+
				"    adic_field(E, W).sub(y, «series»(C(N))) ∈ adic_ideal(E, W, N)",
			By(approximants))
		entries := a.Have(
			"the coefficients of the approximations lie in the completion at P",
			Statement{
				Binders: "∀N i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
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
					"j < nf_rel_e(F, E, P, W)",
					"d ≠ adic_field(F, P).zero ⇒ " +
						"&(nf_rel_e(F, E, P, W) * k) ≤ &nf_rel_e(F, E, P, W) * adic_order(F, P, d) + &j",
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
							"&(nf_rel_e(F, E, P, W) * k) ≤ &nf_rel_e(F, E, P, W) * adic_order(F, P, d) + &j",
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
				Hypotheses: []string{"nf_rel_e(F, E, P, W) * k ≤ M", "nf_rel_e(F, E, P, W) * k ≤ N"},
				Conclusion: "∀i j:num. " +
					"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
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
				ek := b.TermAs[Nat]("nf_rel_e(F, E, P, W) * k")
				cM := b.TermAs[Fun2[Nat, Nat, Complex]]("C(M)")
				cN := b.TermAs[Fun2[Nat, Nat, Complex]]("C(N)")
				both := b.Have(
					"the coefficients of C(M) and C(N) lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "C(M, i, j) ∈ adic_field(F, P).carrier ∧ C(N, i, j) ∈ adic_field(F, P).carrier",
					},
					By(entries))
				diff := b.Conjuncts(
					GroupPremises(
						extension, prime, above, integral, unit, both, AdicSeriesDifference.At(F, E, P, W, u, π, cM, cN)),
					"the series of the difference is the difference of the series",
					"the series of C(M) lies in the completion",
					"so does that of C(N)")
				nearM := b.Have(
					"y is within precision e·k of the series of C(M)",
					"adic_field(E, W).sub(y, «series»(C(M))) ∈ adic_ideal(E, W, nf_rel_e(F, E, P, W) * k)",
					By(
						bounds[0],
						chosen.At(M),
						local_fields.AdicIdealDef,
						field_completion.AdicBallMono.At(
							fieldWTerm, orderW, ek, M, b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(M)))"))))
				nearN := b.Have(
					"and of the series of C(N)",
					"adic_field(E, W).sub(y, «series»(C(N))) ∈ adic_ideal(E, W, nf_rel_e(F, E, P, W) * k)",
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
						"adic_ideal(E, W, nf_rel_e(F, E, P, W) * k)",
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
					"«series»(λi:num. λj:num. "+
						"        adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j)))) ∈ "+
						"adic_ideal(E, W, nf_rel_e(F, E, P, W) * k)",
					diff[0].Rw(),
					regroup.Rw(),
					By(gap))
				differenceIn := b.Have(
					"the entries of the difference lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j))) ∈ " +
							"adic_field(F, P).carrier ∧ " +
							"adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j))) = " +
							"adic_field(F, P).sub(C(M, i, j), C(N, i, j))",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						j := g.FixAs[Nat]("j")
						below := g.Assume()
						entries := g.Conjuncts(
							GroupPremises(below, both.At(i, j)),
							"C(M, i, j) lies in the completion",
							"so does C(N, i, j)")
						negated := g.TermAs[Complex]("adic_field(F, P).mul(«minus», C(N, i, j))")
						g.Show(
							"a field is closed under its operations, and a + (−1)·b = a − b",
							SplitConjAll(
								Case(
									"the entry lies in the completion",
									By(
										entries[0],
										entries[1],
										minusOne,
										comm_ring.MulIn.Read(ringP).AsFact().At(
											g.TermAs[Complex]("«minus»"), g.TermAs[Complex]("C(N, i, j)")),
										comm_ring.AddIn.Read(ringP).AsFact().At(g.TermAs[Complex]("C(M, i, j)"), negated),
										field.FieldRingDef)),
								Case(
									"a + (−1)·b = a − b",
									ByArith(fieldP, minusOne, entries[0], entries[1]))))
					}))
				bound := b.Have(
					"every nonzero entry d of the difference has e·ord(d) + j ≥ e·k",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
							"adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j))) ≠ " +
								"adic_field(F, P).zero",
						},
						Conclusion: "&(nf_rel_e(F, E, P, W) * k) ≤ " +
							"&nf_rel_e(F, E, P, W) * " +
							"adic_order(F, P, adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j)))) + " +
							"&j",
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
							b.TermAs[Fun2[Nat, Nat, Complex]](
								"λi:num. λj:num. adic_field(F, P).add(C(M, i, j), adic_field(F, P).mul(«minus», C(N, i, j)))"),
							ek)))
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				below := b.Conjuncts(
					b.Assume(),
					"i < f",
					"j < e")
				entry := b.Conjuncts(
					GroupPremises(below[0], below[1], differenceIn.At(i, j)),
					"the entry lies in the completion at P",
					"it is C(M, i, j) − C(N, i, j)")
				b.Show(
					"so C(M, i, j) − C(N, i, j) lies in the k-th ideal",
					By(
						below[1],
						entry[0],
						entry[1],
						bound.At(i, j),
						below[0],
						precision.At(
							b.TermAs[Complex]("adic_field(F, P).sub(C(M, i, j), C(N, i, j))"), j, b.TermAs[Nat]("k"))))
			}))
		limits := a.Have(
			"each coefficient sequence converges in the completion at P, which is complete",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < nf_rel_f(F, E, P, W)", "j < nf_rel_e(F, E, P, W)"},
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
						g.Take(g.TermAs[Nat]("nf_rel_e(F, E, P, W) * n"))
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
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ "+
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
				Hypotheses: []string{"nf_rel_e(F, E, P, W) * k ≤ N"},
				Conclusion: "∀i j:num. " +
					"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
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
				M := b.TermAs[Nat]("nf_rel_e(F, E, P, W) * k + m")
				nearLimit := b.Have(
					"C(e·k + m, i, j) is within precision k of L(i, j)",
					"adic_field(F, P).sub(C(nf_rel_e(F, E, P, W) * k + m, i, j), L(i, j)) ∈ adic_ideal(F, P, k)",
					By(
						far.At(M),
						local_fields.AdicIdealDef,
						b.Have(
							"m ≤ e·k + m",
							"m ≤ nf_rel_e(F, E, P, W) * k + m",
							ByArith())))
				nearOther := b.Have(
					"C(N, i, j) and C(e·k + m, i, j) agree to precision k",
					"adic_field(F, P).sub(C(N, i, j), C(nf_rel_e(F, E, P, W) * k + m, i, j)) ∈ adic_ideal(F, P, k)",
					By(
						bound,
						below[0],
						below[1],
						cauchy.At(k, N, M),
						b.Have(
							"e·k ≤ e·k + m",
							"nf_rel_e(F, E, P, W) * k ≤ nf_rel_e(F, E, P, W) * k + m",
							ByArith())))
				split := b.Have(
					"C(N, i, j) − L(i, j) is the sum of the two differences",
					"adic_field(F, P).sub(C(N, i, j), L(i, j)) = "+
						"adic_field(F, P).add(adic_field(F, P).sub(C(N, i, j), C(nf_rel_e(F, E, P, W) * k + m, i, j)), "+
						"    adic_field(F, P).sub(C(nf_rel_e(F, E, P, W) * k + m, i, j), L(i, j)))",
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
							b.TermAs[Complex]("adic_field(F, P).sub(C(N, i, j), C(nf_rel_e(F, E, P, W) * k + m, i, j))"),
							b.TermAs[Complex]("adic_field(F, P).sub(C(nf_rel_e(F, E, P, W) * k + m, i, j), L(i, j))"))))
			}))
		limitIntegral := a.Have(
			"the limits lie in 𝒪_P",
			"∀i j:num. i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ L(i, j) ∈ adic_ideal(F, P, 0)",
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
							"nf_rel_e(F, E, P, W) * 0 ≤ 0",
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
					"j < nf_rel_e(F, E, P, W)",
				},
				Conclusion: "L(i, j) ∈ adic_field(F, P).carrier ∧ L(i, j) ∈ adic_field(F, P).carrier",
			},
			By(limit))
		seriesL := a.Conjuncts(
			GroupPremises(
				extension, prime, above, integral, unit, limitsIn, AdicSeriesDifference.At(F, E, P, W, u, π, L, L)),
			"the series of L minus itself",
			"the series of L lies in the completion at W",
			"so does it")[1]
		everyIdeal := a.Have(
			"y minus the series of the limits lies in every ideal",
			"∀n:num. adic_field(E, W).sub(y, «series»(L)) ∈ adic_ideal(E, W, n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				N := b.TermAs[Nat]("nf_rel_e(F, E, P, W) * n")
				cN := b.TermAs[Fun2[Nat, Nat, Complex]]("C(nf_rel_e(F, E, P, W) * n)")
				both := b.Have(
					"the coefficients of C(e·n) and of L lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "C(nf_rel_e(F, E, P, W) * n, i, j) ∈ adic_field(F, P).carrier ∧ " +
							"L(i, j) ∈ adic_field(F, P).carrier",
					},
					By(entries, limit))
				diff := b.Conjuncts(
					GroupPremises(
						extension, prime, above, integral, unit, both, AdicSeriesDifference.At(F, E, P, W, u, π, cN, L)),
					"the series of the difference is the difference of the series",
					"the series of C(e·n) lies in the completion",
					"so does that of L")
				approx := b.Have(
					"y is within precision n of the series of C(e·n)",
					"adic_field(E, W).sub(y, «series»(C(nf_rel_e(F, E, P, W) * n))) ∈ adic_ideal(E, W, n)",
					By(
						chosen.At(N),
						local_fields.AdicIdealDef,
						b.Have(
							"n ≤ e·n",
							"n ≤ nf_rel_e(F, E, P, W) * n",
							ByArith(ePositive)),
						field_completion.AdicBallMono.At(
							fieldWTerm,
							orderW,
							n,
							N,
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(nf_rel_e(F, E, P, W) * n)))"))))
				tailIn := b.Have(
					"the entries of C(e·n) − L lie in the completion at P, and are 0 or of order at least n",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), " +
							"    adic_field(F, P).mul(«minus», L(i, j))) ∈ " +
							"adic_field(F, P).carrier ∧ " +
							"(adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), " +
							"        adic_field(F, P).mul(«minus», L(i, j))) ≠ " +
							"    adic_field(F, P).zero ⇒ " +
							"    &n ≤ " +
							"    &nf_rel_e(F, E, P, W) * " +
							"    adic_order(F, " +
							"        P, " +
							"        adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), " +
							"            adic_field(F, P).mul(«minus», L(i, j)))) + " +
							"    &j)",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						j := g.FixAs[Nat]("j")
						below := g.Assume()
						parts := g.Conjuncts(
							GroupPremises(below, both.At(i, j)),
							"C(e·n, i, j) lies in the completion",
							"so does L(i, j)")
						same := g.Have(
							"the entry is C(e·n, i, j) − L(i, j)",
							"adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
								"    adic_field(F, P).mul(«minus», L(i, j))) = "+
								"adic_field(F, P).sub(C(nf_rel_e(F, E, P, W) * n, i, j), L(i, j))",
							ByArith(fieldP, minusOne, parts[0], parts[1]))
						close := ballParts(g, g.Unfolded(g.Have(
							"which lies in the n-th ideal at P",
							"adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
								"    adic_field(F, P).mul(«minus», L(i, j))) ∈ "+
								"adic_ideal(F, P, n)",
							By(
								same,
								below,
								rate.At(n, N),
								g.Have(
									"e·n ≤ e·n",
									"nf_rel_e(F, E, P, W) * n ≤ nf_rel_e(F, E, P, W) * n",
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
											"&n ≤ "+
												"adic_order(F, "+
												"    P, "+
												"    adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
												"        adic_field(F, P).mul(«minus», L(i, j))))",
											By(nonzero, close[1]))
										order := h.TermAs[Int]("adic_order(F, " +
											"    P, " +
											"    adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), " +
											"        adic_field(F, P).mul(«minus», L(i, j))))")
										h.Show(
											"e ≥ 1 and the order is nonnegative",
											ByArith(
												large,
												eBounds,
												h.Have(
													"the order is nonnegative",
													"&0 ≤ "+
														"adic_order(F, "+
														"    P, "+
														"    adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
														"        adic_field(F, P).mul(«minus», L(i, j))))",
													ByArith(large)),
												int_ring.LessEqMulLeft.At(order, h.TermAs[Int]("&1"), e)))
									}))))
					}))
				tail := b.Have(
					"so the series of C(e·n) − L lies in the n-th ideal at W",
					"«series»(λi:num. λj:num. "+
						"        adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
						"            adic_field(F, P).mul(«minus», L(i, j)))) ∈ "+
						"adic_ideal(E, W, n)",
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
								"λi:num. λj:num. "+
									"    adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
									"        adic_field(F, P).mul(«minus», L(i, j)))"),
							n)))
				split := b.Have(
					"y − S(L) = (y − S(C(e·n))) + S(C(e·n) − L)",
					"adic_field(E, W).sub(y, «series»(L)) = "+
						"adic_field(E, W).add(adic_field(E, W).sub(y, «series»(C(nf_rel_e(F, E, P, W) * n))), "+
						"    «series»(λi:num. λj:num. "+
						"            adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
						"                adic_field(F, P).mul(«minus», L(i, j)))))",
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
							b.TermAs[Complex]("adic_field(E, W).sub(y, «series»(C(nf_rel_e(F, E, P, W) * n)))"),
							b.TermAs[Complex](
								"«series»(λi:num. λj:num. "+
									"        adic_field(F, P).add(C(nf_rel_e(F, E, P, W) * n, i, j), "+
									"            adic_field(F, P).mul(«minus», L(i, j))))"))))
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
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
				"    c₁(i, j) ∈ adic_field(F, P).carrier ∧ c₂(i, j) ∈ adic_field(F, P).carrier",
			"«series»(c₁) = «series»(c₂)",
			"k < nf_rel_f(F, E, P, W)",
			"l < nf_rel_e(F, E, P, W)",
		},
		Conclusion: "c₁(k, l) = c₂(k, l)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "minus", Text: "adic_field(F, P).neg(adic_field(F, P).one)"},
			{Name: "difference", Text: "λi:num. λj:num. " +
				"    adic_field(F, P).add(c₁(i, j), adic_field(F, P).mul(«minus», c₂(i, j)))"},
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
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		ringP := field.RingOn.Read(fieldP)
		one := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).one"),
			a.Have(
				"1 lies in the completion at P",
				"adic_field(F, P).one ∈ adic_field(F, P).carrier",
				By(comm_ring.OneIn.Read(ringP))))
		minusOne := a.MemberOf[on.Any](
			a.TermAs[Complex]("«minus»"),
			a.Have(
				"−1 lies in the completion at P",
				"«minus» ∈ adic_field(F, P).carrier",
				By(comm_ring.NegIn.Read(ringP).At(one), field.FieldRingDef)))
		diff := a.Conjuncts(
			GroupPremises(
				extension, prime, above, integral, unit, both, AdicSeriesDifference.At(F, E, P, W, u, π, c1, c2)),
			"the series of the difference is the difference of the series",
			"the series of c₁ lies in the completion at W",
			"so does that of c₂")
		vanishes := a.Have(
			"so the series of the difference is 0",
			"«series»(«difference») = adic_field(E, W).zero",
			diff[0].Rw(),
			ByArith(modelW[0], same, diff[1], diff[2]))
		entries := a.Have(
			"the entries of the difference lie in the completion at P, and are c₁ − c₂",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
				},
				Conclusion: "«difference»(i, j) ∈ adic_field(F, P).carrier ∧ " +
					"«difference»(i, j) = adic_field(F, P).sub(c₁(i, j), c₂(i, j))",
			},
			Derive(func(g *Argument) {
				g.FixAs[Nat]("i")
				g.FixAs[Nat]("j")
				below := g.Assume()
				parts := g.Conjuncts(
					GroupPremises(below, both.At(g.TermAs[Nat]("i"), g.TermAs[Nat]("j"))),
					"c₁(i, j) lies in the completion",
					"so does c₂(i, j)")
				g.Show(
					"a field is closed under its operations, and a + (−1)·b = a − b",
					SplitConjAll(
						Case(
							"the entry lies in the completion",
							By(
								parts[0],
								parts[1],
								minusOne,
								comm_ring.MulIn.Read(ringP).AsFact().At(
									g.TermAs[Complex]("«minus»"), g.TermAs[Complex]("c₂(i, j)")),
								comm_ring.AddIn.Read(ringP).AsFact().At(
									g.TermAs[Complex]("c₁(i, j)"), g.TermAs[Complex]("adic_field(F, P).mul(«minus», c₂(i, j))")),
								field.FieldRingDef)),
						Case(
							"a + (−1)·b = a − b",
							ByArith(fieldP, minusOne, parts[0], parts[1]))))
			}))
		entry := a.Conjuncts(
			GroupPremises(kBelow, lBelow, entries.At(k, l)),
			"the entry lies in the completion",
			"it is c₁(k, l) − c₂(k, l)")
		parts := a.Conjuncts(
			GroupPremises(kBelow, lBelow, both.At(k, l)),
			"c₁(i, j) lies in the completion",
			"so does c₂(i, j)")
		zero := a.Have(
			"the entry of the difference at (k, l) is 0",
			"«difference»(k, l) = adic_field(F, P).zero",
			Derive(func(b *Argument) {
				nonzero := b.SupposeNot()
				bound := b.TermAs[Int]("&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l")
				n := b.TermAs[Nat](
					"num_of_int(&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l) + 1")
				exceeds := b.Have(
					"the bound for precision n fails at (k, l)",
					"&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l < "+
						"&(num_of_int(&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l) + 1)",
					Derive(func(g *Argument) {
						g.Cases(g.TermAs[Bool]("&0 ≤ &nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l"))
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
					"&(num_of_int(&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l) + 1) ≤ "+
						"&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l",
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
						b.Have(
							"the entries of the difference lie in the completion at P",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < nf_rel_f(F, E, P, W)",
									"j < nf_rel_e(F, E, P, W)",
								},
								Conclusion: "«difference»(i, j) ∈ adic_field(F, P).carrier",
							},
							By(entries)),
						b.Have(
							"0 lies in the n-th ideal",
							"«series»(«difference») ∈ "+
								"adic_ideal(E, "+
								"    W, "+
								"    num_of_int(&nf_rel_e(F, E, P, W) * adic_order(F, P, «difference»(k, l)) + &l) + 1)",
							Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
							By(vanishes, diff[1], comm_ring.ZeroIn.Read(field.RingOn.Read(modelW[0])), field.FieldRingDef)),
						AdicDigitOrder.At(F, E, P, W, u, π, a.TermAs[Fun2[Nat, Nat, Complex]]("«difference»"), n)))
				b.Show(
					"a contradiction",
					ByArith(large, exceeds))
			}))
		a.Show(
			"c₁(k, l) − c₂(k, l) = 0",
			ByArith(fieldP, entry[1], zero, parts[0], parts[1]))
	}),
})}

// AdicSeriesSpan — with u₀, …, u_{f−1} representing a basis of the residue
// field at W over that at P, and π of order 1 at W, every element y of the
// completion at W is a series Σ_{j<e} (Σ_{i<f} λ(c(i, j))·uᵢ)·πʲ with
// coefficients in the completion at P. For a uniformizer t at P, λ(t^q)·y
// lies in 𝒪_W once e·q ≥ −ord(y), and is a series with coefficients in 𝒪_P
// by AdicIntegralSpan; dividing by λ(t^q) divides the coefficients by t^q.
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
			"    (∀i j:num. " +
			"        i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ " +
			"        c(i, j) ∈ adic_field(F, P).carrier) ∧ " +
			"    y = «series»(c)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "scale", Text: "monoid_pow(adic_field(F, P).mul, " +
				"    adic_field(F, P).one, " +
				"    t, " +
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
		residue := a.Conjuncts(
			a.Unfolded(residueBasis, AdicResidueBasisDef),
			"the uᵢ lie in 𝒪_W",
			"every element of 𝒪_W is a combination of them modulo 𝔪_W",
			"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")
		integral := residue[0]
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W)) ∧ "+
				"int_of_num(1) ≤ int_of_num(nf_rel_e(F, E, P, W))",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		t, tParts := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"t")
		tp := a.Conjuncts(
			tParts,
			"t is a unit",
			"of order 1")
		tIn := a.Conjuncts(
			a.Have(
				"t lies in the completion at P and is not 0",
				"t ∈ adic_field(F, P).carrier ∧ t ≠ adic_field(F, P).zero",
				BySets(tp[0])),
			"t lies in the completion at P",
			"t is not 0")
		q := a.TermAs[Nat]("num_of_int(-adic_order(E, W, y))")
		tq := a.TermAs[Complex]("«scale»")
		tqParts := a.Conjuncts(
			a.Have(
				"t^q lies in the completion at P, nonzero of order q, for q = num_of_int(−ord(y))",
				"«scale» ∈ adic_field(F, P).carrier ∧ "+
					"«scale» ≠ adic_field(F, P).zero ∧ "+
					"adic_order(F, P, «scale») = &num_of_int(-adic_order(E, W, y))",
				ByArith(
					modelP[1],
					tp[1],
					tIn[0],
					tIn[1],
					valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, t, q),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(t, q))),
			"t^q lies in the completion at P",
			"t^q is not 0",
			"t^q has order q")
		tqm := a.MemberOf[on.Any](tq, tqParts[0])
		l, lDef := a.LetAs[Complex]("l", "adic_lift(F, E, P, W, «scale»)")
		lParts := a.Conjuncts(
			a.Have(
				"its lift l lies in the completion at W, nonzero of order e·q",
				"l ∈ adic_field(E, W).carrier ∧ "+
					"l ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, l) = &nf_rel_e(F, E, P, W) * &num_of_int(-adic_order(E, W, y))",
				By(
					lDef,
					tqParts[1],
					tqParts[2],
					tqm,
					fieldP,
					fieldW,
					a.Have(
						"t^q is a unit",
						"«scale» ∈ field_units(adic_field(F, P)).carrier",
						BySets(tqParts[0], tqParts[1])),
					lift[2].At(tq),
					ring_homomorphism.MapIn.Read(lift[0]).At(tqm),
					ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(tqm),
					ring_homomorphism.FieldHomomorphismInjective.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					field.FieldRingDef)),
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
							"adic_order(E, W, z) = "+
								"&nf_rel_e(F, E, P, W) * &num_of_int(-adic_order(E, W, y)) + adic_order(E, W, y)",
							ByArith(fieldW, zDef, lParts[0], lParts[1], lParts[2], yIn, nonzero, orderLaw.At(l, y)))
						qTerm := g.TermAs[Int]("&num_of_int(-adic_order(E, W, y))")
						g.Cases(g.TermAs[Bool]("&0 ≤ adic_order(E, W, y)"))
						g.When(
							"ord(y) ≥ 0, and e·q ≥ 0",
							func(h *Argument, nonnegative Fact) {
								h.Show(
									"a sum of two nonnegative integers",
									ByArith(
										product,
										nonnegative,
										eBounds,
										int_ring.LessEqMul.At(h.TermAs[Int]("&nf_rel_e(F, E, P, W)"), qTerm)))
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
										int_ring.LessEqMulLeft.At(qTerm, h.TermAs[Int]("&1"), h.TermAs[Int]("&nf_rel_e(F, E, P, W)"))))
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
				"1/t^q lies in the completion at P",
				"adic_field(F, P).inv(«scale») ∈ adic_field(F, P).carrier",
				By(field.InvIn.Read(fieldP).At(tqm))))
		coefficients := a.Have(
			"the coefficients lie in the completion at P",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_rel_f(F, E, P, W)",
					"j < nf_rel_e(F, E, P, W)",
				},
				Conclusion: "c(i, j) ∈ adic_field(F, P).carrier ∧ c(i, j) ∈ adic_field(F, P).carrier",
			},
			BySets(cp[0], local_fields.AdicIdealDef, field_completion.AdicBallDef))
		scaled := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				integral,
				unit,
				coefficients,
				inverse,
				a.Have(
					"0 lies in the completion at P",
					"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
					By(comm_ring.ZeroIn.Read(ringP))),
				a.Have(
					"0 is a digit",
					"0 < nf_rel_e(F, E, P, W)",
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
					inverse,
					a.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero"),
					a.TermAs[Nat]("0"))),
			"the series of c twice",
			"λ(1/t^q) times the series of c is the series of c/t^q",
			"a single digit",
			"the series of c lies in the completion at W",
			"a digit lies in it")
		_, mDef := a.LetAs[Complex]("m", "adic_lift(F, E, P, W, adic_field(F, P).inv(«scale»))")
		mIn := a.Have(
			"m = λ(1/t^q) lies in the completion at W",
			"m ∈ adic_field(E, W).carrier",
			By(mDef, ring_homomorphism.MapIn.Read(lift[0]).At(inverse), field.FieldRingDef))
		cancel := a.Have(
			"m·l = λ(1/t^q · t^q) = λ(1) = 1",
			"adic_field(E, W).mul(m, l) = adic_field(E, W).one",
			By(
				mDef,
				lDef,
				tqParts[1],
				ring_homomorphism.MapMul.Read(lift[0]).At(inverse, tqm),
				field.MulLeftInverseOn.Read(fieldP).At(tqm),
				ring_homomorphism.MapOne.Read(lift[0]),
				field.FieldRingDef))
		a.Take(a.TermAs[Fun2[Nat, Nat, Complex]](
			"λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).inv(«scale»), c(i, j))"))
		a.Show(
			"the coefficients c/t^q lie in the completion at P, and their series is λ(1/t^q)·z = y",
			SplitConjAll(
				Case(
					"a field is closed under products",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						b.Show(
							"1/t^q and c(i, j) lie in the completion",
							By(
								below,
								coefficients.At(i, j),
								inverse,
								comm_ring.MulIn.Read(ringP).AsFact().At(
									b.TermAs[Complex]("adic_field(F, P).inv(«scale»)"), b.TermAs[Complex]("c(i, j)")),
								field.FieldRingDef))
					})),
				Case(
					"y = λ(1/t^q)·(l·y)",
					scaled[1].RwRev(),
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
			"∀i j:num. " +
				"    i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W) ⇒ c(i, j) ∈ adic_field(F, P).carrier",
		},
		Conclusion: "module_sum(adic_field(E, W).add, " +
			"    adic_field(E, W).zero, " +
			"    «digits», " +
			"    λp:prod(num, num). " +
			"        adic_field(E, W).mul(adic_lift(F, E, P, W, c(snd(p), fst(p))), «basis»(p))) = " +
			"«series»(c)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "digits", Text: "set_cross({j:num | j < nf_rel_e(F, E, P, W)}, " +
				"    {i:num | i < nf_rel_f(F, E, P, W)})"},
			{Name: "basis", Text: "λp:prod(num, num). " +
				"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), «power»(fst(p)))"},
		},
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
		hosts := extensionHosts(a, extension, above)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		addMonoid := comm_ring.AddMonoidOn.Read(ringW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		πIn := a.Have(
			"π lies in the completion at W",
			"π ∈ adic_field(E, W).carrier",
			BySets(unit))
		images := a.Have(
			"the uᵢ lie in the completion at W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			BySets(integral, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		powers := a.Have(
			"the powers of π lie in the completion at W",
			"∀j:num. «power»(j) ∈ adic_field(E, W).carrier",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(πIn, ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j), field.FieldRingDef)
			}))
		terms := a.Have(
			"each product λ(c(i, j))·(uᵢ·πʲ) lies in the completion at W, and is (λ(c(i, j))·uᵢ)·πʲ",
			Statement{
				Binders: "∀j i:num.",
				Hypotheses: []string{
					"j ∈ {j:num | j < nf_rel_e(F, E, P, W)}",
					"i ∈ {i:num | i < nf_rel_f(F, E, P, W)}",
				},
				Conclusion: "adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), " +
					"    adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i))) ∈ " +
					"adic_field(E, W).carrier ∧ " +
					"adic_field(E, W).mul( " +
					"    adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i))), «power»(j)) = " +
					"adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), " +
					"    adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j)))",
			},
			Derive(func(g *Argument) {
				j := g.FixAs[Nat]("j")
				i := g.FixAs[Nat]("i")
				below := g.Have(
					"i < f and j < e",
					"i < nf_rel_f(F, E, P, W) ∧ j < nf_rel_e(F, E, P, W)",
					BySets(g.Assume()))
				cm := g.MemberOf[on.Any](g.TermAs[Complex]("c(i, j)"), g.Have(
					"c(i, j) lies in the completion at P",
					"c(i, j) ∈ adic_field(F, P).carrier",
					By(below, cIn.At(i, j))))
				liftIn := g.Have(
					"its lift lies in the completion at W",
					"adic_lift(F, E, P, W, c(i, j)) ∈ adic_field(E, W).carrier",
					By(ring_homomorphism.MapIn.Read(lift[0]).At(cm), field.FieldRingDef))
				g.Show(
					"products associate in the completion at W",
					SplitConjAll(
						Case(
							"the product lies in the completion",
							By(
								liftIn,
								below,
								images.At(i),
								powers.At(j),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_map(E, W, u(i))"), g.TermAs[Complex]("«power»(j)")),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_lift(F, E, P, W, c(i, j))"),
									g.TermAs[Complex]("adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))")),
								field.FieldRingDef)),
						Case(
							"so does λ(c(i, j))·uᵢ",
							By(
								liftIn,
								below,
								images.At(i),
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_lift(F, E, P, W, c(i, j))"), g.TermAs[Complex]("adic_map(E, W, u(i))")),
								field.FieldRingDef)),
						Case(
							"products associate",
							ByArith(fieldW, liftIn, below, images.At(i), powers.At(j)))))
			}))
		inner := a.Have(
			"each term of the series is the sum over i of the products λ(c(i, j))·(uᵢ·πʲ)",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j ∈ {j:num | j < nf_rel_e(F, E, P, W)}"},
				Conclusion: "adic_field(E, W).mul(«sum»(λi:num. c(i, j)), «power»(j)) = " +
					"module_sum(adic_field(E, W).add, " +
					"    adic_field(E, W).zero, " +
					"    {i:num | i < nf_rel_f(F, E, P, W)}, " +
					"    λi:num. " +
					"        adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), " +
					"            adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))))",
			},
			Derive(func(g *Argument) {
				j := g.FixAs[Nat]("j")
				jIn := g.Assume()
				pj := g.MemberOf[on.Any](g.TermAs[Complex]("«power»(j)"), powers.At(j))
				g.Show(
					"πʲ distributes over the digit, and products associate",
					By(
						jIn,
						terms,
						num_segment.FiniteBelowStrict.At(f),
						ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(ringW)).At(
							residues,
							pj,
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i)))")),
						At(
							finite_sum.ModuleSumCongruence,
							g.TermAs[Op[Complex]]("adic_field(E, W).add"),
							g.TermAs[Complex]("adic_field(E, W).zero"),
							residues,
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul( "+
									"        adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), adic_map(E, W, u(i))), «power»(j))"),
							g.TermAs[Fun[Nat, Complex]](
								"λi:num. "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), "+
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
							"            adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), "+
							"                adic_field(E, W).mul(adic_map(E, W, u(i)), «power»(j))))")),
				finite_sum.ModuleSumCross.Read(addMonoid).At(
					digitSet,
					residues,
					a.TermAs[Fun2[Nat, Nat, Complex]](
						"λj:num. λi:num. "+
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, c(i, j)), "+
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
// AdicSeriesUnique; two of the products that agree would give a vanishing
// combination with coefficients 1 and −1.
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
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, π, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, π)"},
			{Name: "digits", Text: "set_cross({j:num | j < nf_rel_e(F, E, P, W)}, " +
				"    {i:num | i < nf_rel_f(F, E, P, W)})"},
			{Name: "basis", Text: "λp:prod(num, num). " +
				"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), «power»(fst(p)))"},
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
		residue := a.Conjuncts(
			a.Unfolded(residueBasis, AdicResidueBasisDef),
			"the uᵢ lie in 𝒪_W",
			"every element of 𝒪_W is a combination of them modulo 𝔪_W",
			"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")
		integral := residue[0]
		independent := residue[2]
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		addMonoid := comm_ring.AddMonoidOn.Read(ringW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		f := a.TermAs[Nat]("nf_rel_f(F, E, P, W)")
		e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		basis := a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«basis»")
		πIn := a.Have(
			"π lies in the completion at W",
			"π ∈ adic_field(E, W).carrier",
			BySets(unit))
		images := a.Have(
			"the uᵢ lie in the completion at W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			BySets(integral, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		powers := a.Have(
			"the powers of π lie in the completion at W",
			"∀j:num. «power»(j) ∈ adic_field(E, W).carrier",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(πIn, ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(π, j), field.FieldRingDef)
			}))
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
					a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"))))
		whole := field.CarrierSubfield.Read(fieldW)
		inside := a.Have(
			"it lies in the completion at W",
			"adic_base(F, E, P, W) ⊆ adic_field(E, W).carrier",
			By(subfieldBase, field.SubfieldSubset.At(a.TermAs[FieldOps[Complex]]("adic_field(E, W)"), base)))
		vectors := a.Have(
			"the completion at W is a vector space over it",
			"module_on(«scalars», «space»)",
			By(subfieldBase, whole, inside, field_extension.ExtensionModuleOn.Read(fieldW).At(base, carrierW)))
		basisIn := a.Have(
			"the products uᵢ·πʲ lie in the completion at W",
			"∀p:prod(num, num). p ∈ «digits» ⇒ «basis»(p) ∈ adic_field(E, W).carrier",
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[Nat, Nat]]("p")
				pIn := b.Assume()
				below := b.Have(
					"fst(p) < e and snd(p) < f",
					"fst(p) < nf_rel_e(F, E, P, W) ∧ snd(p) < nf_rel_f(F, E, P, W)",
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
		finiteDigits := a.Have(
			"there are finitely many pairs of digit and residue index",
			"finite(«digits»)",
			By(
				num_segment.FiniteBelowStrict.At(e),
				num_segment.FiniteBelowStrict.At(f),
				finite_set.FiniteProduct.At(digitSet, residues)))
		imageInside := a.Have(
			"so the products form a subset of the completion at W",
			"image(«basis», «digits») ⊆ adic_field(E, W).carrier",
			BySets(basisIn))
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
				y := b.FixAs[Complex]("x")
				b.Iff()
				b.Forward(
					"the span lies in the completion at W",
					func(g *Argument, inSpan Fact) {
						g.Show(
							"by inclusion",
							BySets(inSpan, spanInside))
					})
				b.Backward(
					"an element y of the completion at W is a series, which is a combination of the products",
					func(g *Argument, yIn Fact) {
						c, cParts := g.UnpackAs[Fun2[Nat, Nat, Complex]](
							GroupPremises(
								extension,
								prime,
								above,
								residueBasis,
								unit,
								order,
								yIn,
								AdicSeriesSpan.At(F, E, P, W, u, π, y)),
							"c")
						cp := g.Conjuncts(
							cParts,
							"its coefficients lie in the completion at P",
							"y is their series")
						g.Do(GroupPremises(
							finiteDigits,
							basisIn,
							Read(module_dimension.FiniteFamilySpan, vectors).At(pairsSet, basis, y)).Rw())
						g.Take(g.TermAs[Fun[Prod[Nat, Nat], Complex]](
							"λp:prod(num, num). adic_lift(F, E, P, W, c(snd(p), fst(p)))"))
						g.Show(
							"the lifted coefficients lie in the lift of the completion at P, and give y",
							SplitConjAll(
								Case(
									"a lifted coefficient lies in the image of the lift",
									Derive(func(h *Argument) {
										p := h.FixAs[Prod[Nat, Nat]]("g")
										pIn := h.Assume()
										below := h.Have(
											"fst(g) < e and snd(g) < f",
											"fst(g) < nf_rel_e(F, E, P, W) ∧ snd(g) < nf_rel_f(F, E, P, W)",
											BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
										h.Show(
											"c(snd(g), fst(g)) lies in the completion at P",
											By(
												below,
												cp[0],
												AdicBaseDef,
												module_record.RestrictRingDef,
												set_image.FunInImage.At(
													h.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
													h.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
													h.TermAs[Complex]("c(snd(g), fst(g))"))))
									})),
								Case(
									"y is the series of c, which is that combination",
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
			"adic_lift(F, E, P, W, adic_field(F, P).zero) = adic_field(E, W).zero",
			By(ring_homomorphism.MapZero.Read(lift[0])))
		vanishing := a.Have(
			"a vanishing combination of all the products with lifted coefficients has zero coefficients",
			Statement{
				Binders: "∀d:(prod(num, num) → complex).",
				Hypotheses: []string{
					"∀p:prod(num, num). p ∈ «digits» ⇒ d(p) ∈ adic_field(F, P).carrier",
					"module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    «digits», " +
						"    λp:prod(num, num). adic_field(E, W).mul(adic_lift(F, E, P, W, d(p)), «basis»(p))) = " +
						"adic_field(E, W).zero",
				},
				Conclusion: "∀p:prod(num, num). p ∈ «digits» ⇒ d(p) = adic_field(F, P).zero",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Prod[Nat, Nat], Complex]]("d")
				hyp := b.Conjuncts(
					b.Assume(),
					"the coefficients lie in the completion at P",
					"the combination vanishes")
				c := b.TermAs[Fun2[Nat, Nat, Complex]]("λi:num. λj:num. d((j, i))")
				cIn := b.Have(
					"reindexed, the coefficients lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "d((j, i)) ∈ adic_field(F, P).carrier",
					},
					Derive(func(g *Argument) {
						i := g.FixAs[Nat]("i")
						j := g.FixAs[Nat]("j")
						below := g.Assume()
						g.Show(
							"(j, i) is a pair of a digit and a residue index",
							By(below, hyp[0], set_product.InCross.At(digitSet, residues, j, i)))
					}))
				series := b.Simplified(
					GroupPremises(
						extension, prime, above, integral, unit, cIn, AdicSeriesPairs.At(F, E, P, W, u, π, c)),
					Fwd(pairs.PairEta))
				vanishes := b.Have(
					"so their series is 0",
					"«series»(λi:num. λj:num. d((j, i))) = adic_field(E, W).zero",
					By(hyp[1], series))
				zeroCoefficients := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).zero, d((j, i)))")
				both := b.Have(
					"the reindexed coefficients and 0 times them lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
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
				scaled := b.Conjuncts(
					GroupPremises(
						extension,
						prime,
						above,
						integral,
						unit,
						b.Have(
							"the reindexed coefficients, twice",
							Statement{
								Binders: "∀i j:num.",
								Hypotheses: []string{
									"i < nf_rel_f(F, E, P, W)",
									"j < nf_rel_e(F, E, P, W)",
								},
								Conclusion: "d((j, i)) ∈ adic_field(F, P).carrier ∧ d((j, i)) ∈ adic_field(F, P).carrier",
							},
							By(cIn)),
						zeroPm,
						b.Have(
							"0 lies in the completion at P",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
							By(zeroP)),
						b.Have(
							"0 is a digit",
							"0 < nf_rel_e(F, E, P, W)",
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
							zeroPm,
							b.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero"),
							b.TermAs[Nat]("0"))),
					"the series of the coefficients twice",
					"λ(0) times their series is the series of 0 times them",
					"a single digit",
					"their series lies in the completion at W",
					"a digit lies in it")
				same := b.Have(
					"the series of 0 times the coefficients is 0 as well",
					"«series»(λi:num. λj:num. d((j, i))) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(adic_field(F, P).zero, d((j, i))))",
					scaled[1].RwRev(),
					liftZero.Rw(),
					vanishes.Rw(),
					ByArith(fieldW, comm_ring.ZeroIn.Read(ringW)))
				p := b.FixAs[Prod[Nat, Nat]]("p")
				pIn := b.Assume()
				below := b.Have(
					"fst(p) < e and snd(p) < f",
					"fst(p) < nf_rel_e(F, E, P, W) ∧ snd(p) < nf_rel_f(F, E, P, W)",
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
				b.Show(
					"d(p) = 0·d(p) = 0",
					ByArith(fieldP, equal, hyp[0].At(p), pIn))
			}))
		independentT := a.Have(
			"a vanishing combination of some of the products "+
				"with coefficients in the lift has zero coefficients",
			Statement{
				Binders: "∀T:set(prod(num, num)). ∀κ:(prod(num, num) → complex).",
				Hypotheses: []string{
					"finite(T)",
					"T ⊆ «digits»",
					"∀x:prod(num, num). x ∈ T ⇒ κ(x) ∈ adic_base(F, E, P, W)",
					"module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    T, " +
						"    λx:prod(num, num). adic_field(E, W).mul(κ(x), «basis»(x))) = " +
						"adic_field(E, W).zero",
				},
				Conclusion: "∀x:prod(num, num). x ∈ T ⇒ κ(x) = adic_field(E, W).zero",
			},
			Derive(func(b *Argument) {
				T := b.FixAs[Set[Prod[Nat, Nat]]]("T")
				b.FixAs[Fun[Prod[Nat, Nat], Complex]]("κ")
				hyp := b.Conjuncts(
					b.Assume(),
					"T is finite",
					"T lies among the pairs",
					"κ takes values in the lift",
					"the combination vanishes")
				_, dParts := b.ObtainAs[Fun[Prod[Nat, Nat], Complex]](
					"each κ(x) is the lift of some d(x) of the completion at P",
					"∃d:(prod(num, num) → complex). ∀x:prod(num, num). "+
						"    x ∈ T ⇒ d(x) ∈ adic_field(F, P).carrier ∧ κ(x) = adic_lift(F, E, P, W, d(x))",
					BySets(hyp[2], AdicBaseDef))
				extended := b.TermAs[Fun[Prod[Nat, Nat], Complex]](
					"λp:prod(num, num). COND(p ∈ T, d(p), adic_field(F, P).zero)")
				extendedIn := b.Have(
					"d extended by 0 off T has coefficients in the completion at P",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"p ∈ «digits»",
						},
						Conclusion: "COND(p ∈ T, d(p), adic_field(F, P).zero) ∈ adic_field(F, P).carrier",
					},
					By(dParts, zeroP))
				terms := b.Have(
					"its terms lie in the completion at W, and vanish off T",
					Statement{
						Binders:    "∀p:prod(num, num).",
						Hypotheses: []string{"p ∈ «digits»"},
						Conclusion: "adic_field(E, W).mul( " +
							"    adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)), «basis»(p)) ∈ " +
							"adic_field(E, W).carrier ∧ " +
							"(p ∉ T ⇒ " +
							"    adic_field(E, W).mul(adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)), " +
							"        «basis»(p)) = " +
							"    adic_field(E, W).zero)",
					},
					Derive(func(g *Argument) {
						p := g.FixAs[Prod[Nat, Nat]]("p")
						pIn := g.Assume()
						coefficient := g.MemberOf[on.Any](
							g.TermAs[Complex]("COND(p ∈ T, d(p), adic_field(F, P).zero)"),
							g.Have(
								"its coefficient lies in the completion at P",
								"COND(p ∈ T, d(p), adic_field(F, P).zero) ∈ adic_field(F, P).carrier",
								By(pIn, extendedIn)))
						liftIn := g.Have(
							"its lift lies in the completion at W",
							"adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)) ∈ adic_field(E, W).carrier",
							By(ring_homomorphism.MapIn.Read(lift[0]).At(coefficient), field.FieldRingDef))
						g.Show(
							"a product of elements of the completion, and λ(0) = 0 off T",
							SplitConjAll(
								Case(
									"the term lies in the completion",
									By(
										liftIn,
										pIn,
										basisIn,
										comm_ring.MulIn.Read(ringW).AsFact().At(
											g.TermAs[Complex]("adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero))"),
											g.TermAs[Complex]("«basis»(p)")),
										field.FieldRingDef)),
								Case(
									"off T it is λ(0) times a product, which is 0",
									Derive(func(h *Argument) {
										outside := h.Assume()
										zeroLift := h.Have(
											"the coefficient is 0, and so is its lift",
											"adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)) = adic_field(E, W).zero",
											By(outside, liftZero))
										h.Do(zeroLift.Rw())
										below := h.Have(
											"fst(p) < e and snd(p) < f",
											"fst(p) < nf_rel_e(F, E, P, W) ∧ snd(p) < nf_rel_f(F, E, P, W)",
											BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
										h.Show(
											"0 times an element is 0",
											ByArith(fieldW, below, images.At(h.TermAs[Nat]("snd(p)")), powers.At(h.TermAs[Nat]("fst(p)"))))
									}))))
					}))
				support := b.Have(
					"the combination over all pairs with d extended by 0 is the one over T",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    «digits», "+
						"    λp:prod(num, num). "+
						"        adic_field(E, W).mul(adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)), "+
						"            «basis»(p))) = "+
						"adic_field(E, W).zero",
					By(
						hyp[3],
						hyp[1],
						dParts,
						finiteDigits,
						terms,
						finite_sum.ModuleSumSupport.Read(addMonoid).At(
							pairsSet,
							T,
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λp:prod(num, num). "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)), "+
									"        «basis»(p))")),
						At(
							finite_sum.ModuleSumCongruence,
							b.TermAs[Op[Complex]]("adic_field(E, W).add"),
							b.TermAs[Complex]("adic_field(E, W).zero"),
							T,
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λp:prod(num, num). "+
									"    adic_field(E, W).mul(adic_lift(F, E, P, W, COND(p ∈ T, d(p), adic_field(F, P).zero)), "+
									"        «basis»(p))"),
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λx:prod(num, num). adic_field(E, W).mul(κ(x), «basis»(x))")),
						field.FieldRingDef))
				zero := b.Have(
					"so the extended coefficients vanish",
					Statement{
						Binders: "∀p:prod(num, num).",
						Hypotheses: []string{
							"p ∈ «digits»",
						},
						Conclusion: "COND(p ∈ T, d(p), adic_field(F, P).zero) = adic_field(F, P).zero",
					},
					By(extendedIn, support, vanishing.At(extended)))
				x := b.FixAs[Prod[Nat, Nat]]("x")
				xIn := b.Assume()
				b.Show(
					"κ(x) is the lift of d(x) = 0",
					BySets(xIn, hyp[1], zero.At(x), dParts.At(x), liftZero))
			}))
		oneP := a.MemberOf[on.Any](
			a.TermAs[Complex]("adic_field(F, P).one"),
			a.Have(
				"1 lies in the completion at P",
				"adic_field(F, P).one ∈ adic_field(F, P).carrier",
				By(comm_ring.OneIn.Read(ringP))))
		units := a.Have(
			"1 and −1 lie in the lift of the completion at P",
			"adic_field(E, W).one ∈ adic_base(F, E, P, W) ∧ "+
				"adic_field(E, W).neg(adic_field(E, W).one) ∈ adic_base(F, E, P, W)",
			By(
				AdicBaseDef,
				oneP,
				comm_ring.NegIn.Read(ringP).At(oneP),
				ring_homomorphism.MapOne.Read(lift[0]),
				ring_homomorphism.MapNeg.Read(lift[0]).At(oneP),
				set_image.FunInImage.At(
					a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
					a.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
					a.TermAs[Complex]("adic_field(F, P).one")),
				set_image.FunInImage.At(
					a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
					a.TermAs[Set[Complex]]("adic_field(F, P).carrier"),
					a.TermAs[Complex]("adic_field(F, P).neg(adic_field(F, P).one)")),
				field.FieldRingDef))
		injective := a.Have(
			"distinct pairs give distinct products",
			"injective_on(«digits», «basis»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[Prod[Nat, Nat]]("x")
				y := b.FixAs[Prod[Nat, Nat]]("y")
				hyp := b.Conjuncts(
					b.Assume(),
					"x is a pair",
					"y is a pair",
					"their products agree")
				distinct := b.SupposeNot()
				signs := b.TermAs[Fun[Prod[Nat, Nat], Complex]](
					"λz:prod(num, num). COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one))")
				oneW := b.Have(
					"1 lies in the completion at W",
					"adic_field(E, W).one ∈ adic_field(E, W).carrier",
					By(comm_ring.OneIn.Read(ringW)))
				terms := b.Have(
					"the terms ±b(z) lie in the completion at W",
					"adic_field(E, W).mul(adic_field(E, W).one, «basis»(x)) ∈ adic_field(E, W).carrier ∧ "+
						"adic_field(E, W).mul(adic_field(E, W).neg(adic_field(E, W).one), «basis»(y)) ∈ "+
						"adic_field(E, W).carrier",
					By(
						hyp[0],
						hyp[1],
						basisIn,
						oneW,
						comm_ring.NegIn.Read(ringW).AsFact().At(b.TermAs[Complex]("adic_field(E, W).one")),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("adic_field(E, W).one"), b.TermAs[Complex]("«basis»(x)")),
						comm_ring.MulIn.Read(ringW).AsFact().At(
							b.TermAs[Complex]("adic_field(E, W).neg(adic_field(E, W).one)"), b.TermAs[Complex]("«basis»(y)")),
						field.FieldRingDef))
				combination := b.TermAs[Fun[Prod[Nat, Nat], Complex]](
					"λz:prod(num, num). " +
						"    adic_field(E, W).mul( " +
						"        COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), " +
						"        «basis»(z))")
				inY := b.Have(
					"the term at y lies in the completion at W",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ {y}",
						},
						Conclusion: "adic_field(E, W).mul( " +
							"    COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), " +
							"    «basis»(z)) ∈ " +
							"adic_field(E, W).carrier",
					},
					BySets(distinct, terms))
				first := b.Have(
					"the sum over {x, y} is the term at x plus the sum over {y}",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    {x, y}, "+
						"    λz:prod(num, num). "+
						"        adic_field(E, W).mul( "+
						"            COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), "+
						"            «basis»(z))) = "+
						"adic_field(E, W).add(adic_field(E, W).mul(adic_field(E, W).one, «basis»(x)), "+
						"    module_sum(adic_field(E, W).add, "+
						"        adic_field(E, W).zero, "+
						"        {y}, "+
						"        λz:prod(num, num). "+
						"            adic_field(E, W).mul( "+
						"                COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), "+
						"                «basis»(z))))",
					By(
						b.Have(
							"x is not in {y}",
							"x ∉ {y}",
							BySets(distinct)),
						inY,
						terms,
						finite_set.FiniteSing.At(y),
						finite_sum.ModuleSumInsert.Read(addMonoid).At(b.TermAs[Set[Prod[Nat, Nat]]]("{y}"), x, combination),
						field.FieldRingDef))
				second := b.Have(
					"the sum over {y} is the term at y",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    {y}, "+
						"    λz:prod(num, num). "+
						"        adic_field(E, W).mul( "+
						"            COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), "+
						"            «basis»(z))) = "+
						"adic_field(E, W).mul(adic_field(E, W).neg(adic_field(E, W).one), «basis»(y))",
					By(
						distinct,
						b.Have(
							"{y} ⊆ {y}",
							"{y} ⊆ {y}",
							BySets()),
						b.Have(
							"y is in {y}",
							"y ∈ {y}",
							BySets()),
						terms,
						finite_sum.ModuleSumSingle.Read(addMonoid).At(b.TermAs[Set[Prod[Nat, Nat]]]("{y}"), y, combination),
						field.FieldRingDef))
				pair := b.Have(
					"so the combination over {x, y} is b(x) − b(y)",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    {x, y}, "+
						"    λz:prod(num, num). "+
						"        adic_field(E, W).mul( "+
						"            COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), "+
						"            «basis»(z))) = "+
						"adic_field(E, W).add(adic_field(E, W).mul(adic_field(E, W).one, «basis»(x)), "+
						"    adic_field(E, W).mul(adic_field(E, W).neg(adic_field(E, W).one), «basis»(y)))",
					first.Rw(),
					second.Rw(),
					Basic())
				vanishes := b.Have(
					"which is 0, the two products agreeing",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    {x, y}, "+
						"    λz:prod(num, num). "+
						"        adic_field(E, W).mul( "+
						"            COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)), "+
						"            «basis»(z))) = "+
						"adic_field(E, W).zero",
					pair.Rw(),
					ByArith(
						fieldW,
						hyp[2],
						b.Have(
							"the indices of x and y are in range",
							"fst(x) < nf_rel_e(F, E, P, W) ∧ "+
								"snd(x) < nf_rel_f(F, E, P, W) ∧ "+
								"fst(y) < nf_rel_e(F, E, P, W) ∧ "+
								"snd(y) < nf_rel_f(F, E, P, W)",
							BySets(
								hyp[0],
								hyp[1],
								set_product.InCrossProjections.At(digitSet, residues, x),
								set_product.InCrossProjections.At(digitSet, residues, y))),
						images.At(b.TermAs[Nat]("snd(x)")),
						images.At(b.TermAs[Nat]("snd(y)")),
						powers.At(b.TermAs[Nat]("fst(x)")),
						powers.At(b.TermAs[Nat]("fst(y)"))))
				zeros := b.Have(
					"so its coefficients vanish",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ {x, y}",
						},
						Conclusion: "COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)) = " +
							"adic_field(E, W).zero",
					},
					By(
						b.Have(
							"{x, y} is finite",
							"finite({x, y})",
							By(
								finite_set.FiniteSing.At(y),
								finite_set.FiniteInsert.At(x, b.TermAs[Set[Prod[Nat, Nat]]]("{y}")))),
						b.Have(
							"{x, y} lies among the pairs",
							"{x, y} ⊆ «digits»",
							BySets(hyp[0], hyp[1])),
						b.Have(
							"its coefficients ±1 lie in the lift",
							Statement{
								Binders: "∀z:prod(num, num).",
								Hypotheses: []string{
									"z ∈ {x, y}",
								},
								Conclusion: "COND(z = x, adic_field(E, W).one, adic_field(E, W).neg(adic_field(E, W).one)) ∈ " +
									"adic_base(F, E, P, W)",
							},
							By(units)),
						vanishes,
						independentT.At(b.TermAs[Set[Prod[Nat, Nat]]]("{x, y}"), signs)))
				zero := b.Have(
					"in particular the coefficient 1 at x",
					"adic_field(E, W).one = adic_field(E, W).zero",
					By(
						zeros.At(x),
						b.Have(
							"x is in {x, y}",
							"x ∈ {x, y}",
							BySets())))
				b.Show(
					"but 1 ≠ 0 in a field",
					By(zero, field.OneNotZeroOn.Read(fieldW)))
			}))
		a.Show(
			"the products are distinct, and span the completion at W independently over the lift",
			SplitConjAll(
				Case(
					"they are distinct",
					By(injective)),
				Case(
					"they form a basis",
					Simp(Fwd(linear_independence.ModuleBasisDef)),
					SplitConjAll(
						Case(
							"they are independent",
							By(
								vectors,
								basisIn,
								injective,
								independentT,
								linear_independence.IndependentImageCriterion.At(scalars, space, basis, pairsSet),
								module_record.RestrictModuleDef)),
						Case(
							"they span",
							By(spans))))))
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
			"extension_degree(adic_field(E, W), adic_base(F, E, P, W), adic_field(E, W).carrier) = " +
			"nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W)",
		Abbrev: Abbrev{
			{Name: "digits", Text: "set_cross({j:num | j < nf_rel_e(F, E, P, W)}, " +
				"    {i:num | i < nf_rel_f(F, E, P, W)})"},
			{Name: "basis", Text: "λp:prod(num, num). " +
				"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), " +
				"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, t, fst(p)))"},
		},
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldW := modelW[0]
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		u, residueBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(extension, prime, above, AdicResidueBasis.At(F, E, P, W)),
			"u")
		residue := a.Conjuncts(
			residueBasis,
			"the uᵢ are integers of E",
			"they lift a basis of the residue field at W over the one at P")
		t, uniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"t")
		tp := a.Conjuncts(
			uniformizer,
			"t is a unit",
			"of order 1")
		basisFacts := a.Conjuncts(
			GroupPremises(
				extension,
				prime,
				above,
				residue[1],
				tp[0],
				tp[1],
				AdicSeriesBasis.At(F, E, P, W, u, t)),
			"the products uᵢ·tʲ are distinct",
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
					a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"))))
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		basis := a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«basis»")
		sizes := a.Have(
			"e digits and f residue indices",
			"finite({j:num | j < nf_rel_e(F, E, P, W)}) ∧ "+
				"card({j:num | j < nf_rel_e(F, E, P, W)}) = nf_rel_e(F, E, P, W) ∧ "+
				"finite({i:num | i < nf_rel_f(F, E, P, W)}) ∧ "+
				"card({i:num | i < nf_rel_f(F, E, P, W)}) = nf_rel_f(F, E, P, W)",
			By(
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_rel_f(F, E, P, W)")),
				num_segment.CardBelowStrict.At(a.TermAs[Nat]("nf_rel_f(F, E, P, W)"))))
		pairs := a.Have(
			"so e·f pairs, and as many distinct products",
			"finite(«digits») ∧ "+
				"card(image(«basis», «digits»)) = nf_rel_e(F, E, P, W) * nf_rel_f(F, E, P, W) ∧ "+
				"finite(image(«basis», «digits»))",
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
// the elements of 𝒪_W as series over the basis uᵢ·tʲ with coefficients in 𝒪_P;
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
			"∀x:complex. " +
				"    x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
				"    v(adic_lift(F, E, P, W, x)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, x)",
			"y ∈ adic_ideal(E, W, 0)",
			"y ≠ adic_field(E, W).zero",
		},
		Conclusion: "&0 ≤ v(y)",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λd:(num → complex). " +
				"    module_sum(adic_field(E, W).add, " +
				"        adic_field(E, W).zero, " +
				"        {i:num | i < nf_rel_f(F, E, P, W)}, " +
				"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, d(i)), adic_map(E, W, u(i))))"},
			{Name: "power", Text: "λj:num. monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, t, j)"},
			{Name: "series", Text: "adic_digit_series(F, E, P, W, u, t)"},
			{Name: "digits", Text: "set_cross({j:num | j < nf_rel_e(F, E, P, W)}, " +
				"    {i:num | i < nf_rel_f(F, E, P, W)})"},
			{Name: "basis", Text: "λp:prod(num, num). " +
				"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), «power»(fst(p)))"},
			{Name: "scale", Text: "monoid_pow(adic_field(F, P).mul, adic_field(F, P).one, s, m)"},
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
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringP := field.RingOn.Read(fieldP)
		ringW := field.RingOn.Read(fieldW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderP := a.TermAs[Fun[Complex, Int]]("adic_order(F, P)")
		vMap := v
		vLaw := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W)) ∧ "+
				"int_of_num(1) ≤ int_of_num(nf_rel_e(F, E, P, W))",
			ByArith(extension, prime, above, RelativeRamificationPositive.At(F, E, P, W)))
		u, residueBasis := a.UnpackAs[Fun[Nat, Complex]](
			GroupPremises(extension, prime, above, AdicResidueBasis.At(F, E, P, W)),
			"u")
		residue := a.Conjuncts(
			residueBasis,
			"the uᵢ are integers of E",
			"they lift a basis of the residue field at W over the one at P")
		images := a.Conjuncts(
			a.Unfolded(residue[1], AdicResidueBasisDef),
			"the uᵢ lie in 𝒪_W",
			"every element of 𝒪_W is a combination of them modulo 𝔪_W",
			"such a combination lies in 𝔪_W only with coefficients in 𝔪_P")[0]
		t, uniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"t")
		tp := a.Conjuncts(
			uniformizer,
			"t is a unit",
			"of order 1")
		digitSet := a.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}")
		residues := a.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}")
		pairsSet := a.TermAs[Set[Prod[Nat, Nat]]]("«digits»")
		finiteDigits := a.Have(
			"there are finitely many pairs of digit and residue index",
			"finite(«digits»)",
			By(
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_rel_e(F, E, P, W)")),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_rel_f(F, E, P, W)")),
				finite_set.FiniteProduct.At(digitSet, residues)))
		m, bounded := a.ObtainAs[Nat](
			"a number m with e·m + v(b) ≥ 0 for every nonzero product b = uᵢ·tʲ",
			"∃m:num. ∀p:prod(num, num). "+
				"    p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero ⇒ "+
				"    &0 ≤ &nf_rel_e(F, E, P, W) * &m + v(«basis»(p))",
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
						p0, p0Parts := g.UnpackAs[Prod[Nat, Nat]](some, "r")
						support := g.TermAs[Set[Prod[Nat, Nat]]](
							"{p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero}")
						_, least := g.ObtainAs[Prod[Nat, Nat]](
							"a nonzero product of least v",
							"∃q:prod(num, num). "+
								"    q ∈ {p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero} ∧ "+
								"    (∀p:prod(num, num). "+
								"        p ∈ {p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero} ⇒ "+
								"        v(«basis»(q)) ≤ v(«basis»(p)))",
							By(
								g.Have(
									"finitely many products are nonzero",
									"finite({p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero})",
									By(
										finiteDigits,
										g.Have(
											"they lie among the pairs",
											"{p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero} ⊆ «digits»",
											BySets()),
										finite_set.FiniteSubset.At(support, pairsSet))),
								g.Have(
									"r is one of them",
									"r ∈ {p:prod(num, num) | p ∈ «digits» ∧ «basis»(p) ≠ adic_field(E, W).zero}",
									BySets(p0Parts)),
								At(
									int_ring.FiniteLeastValue,
									g.TermAs[Fun[Prod[Nat, Nat], Int]]("λp:prod(num, num). v(«basis»(p))"),
									support,
									p0)))
						leastParts := g.Conjuncts(
							least,
							"q indexes a nonzero product",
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
									By(pParts, leastParts[1].At(p))),
								int_ring.LessEqMulLeft.At(mTerm, g.TermAs[Int]("&1"), g.TermAs[Int]("&nf_rel_e(F, E, P, W)"))))
					})
			}))
		s, sUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"s")
		sp := a.Conjuncts(
			sUniformizer,
			"s is a unit",
			"of order 1")
		sIn := a.Conjuncts(
			a.Have(
				"s lies in the completion at P and is not 0",
				"s ∈ adic_field(F, P).carrier ∧ s ≠ adic_field(F, P).zero",
				BySets(sp[0])),
			"s lies in the completion at P",
			"s is not 0")
		power := a.TermAs[Complex]("«scale»")
		powerParts := a.Conjuncts(
			a.Have(
				"s^m lies in the completion at P, nonzero of order m",
				"«scale» ∈ adic_field(F, P).carrier ∧ "+
					"«scale» ≠ adic_field(F, P).zero ∧ "+
					"adic_order(F, P, «scale») = &m",
				ByArith(
					modelP[1],
					sp[1],
					sIn[0],
					sIn[1],
					valuation_order.PowerOrder.Read(fieldP).AsFact().At(orderP, s, m),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringP)).AsFact().At(s, m))),
			"s^m lies in the completion at P",
			"s^m is not 0",
			"s^m has order m")
		powerMember := a.MemberOf[on.Any](power, powerParts[0])
		l, lDef := a.LetAs[Complex]("l", "adic_lift(F, E, P, W, «scale»)")
		lParts := a.Conjuncts(
			a.Have(
				"its lift l lies in the completion at W, nonzero with v(l) = e·m",
				"l ∈ adic_field(E, W).carrier ∧ l ≠ adic_field(E, W).zero ∧ v(l) = &nf_rel_e(F, E, P, W) * &m",
				By(
					lDef,
					powerParts[1],
					powerParts[2],
					powerMember,
					fieldP,
					fieldW,
					extends.At(power),
					a.Have(
						"s^m is a unit",
						"«scale» ∈ field_units(adic_field(F, P)).carrier",
						BySets(powerParts[0], powerParts[1])),
					ring_homomorphism.MapIn.Read(lift[0]).At(powerMember),
					ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(powerMember),
					ring_homomorphism.FieldHomomorphismInjective.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					field.FieldRingDef)),
			"l lies in the completion at W",
			"l is not 0",
			"v(l) = e·m")
		tIn := a.Have(
			"t lies in the completion at W",
			"t ∈ adic_field(E, W).carrier",
			BySets(tp[0]))
		tPowers := a.Have(
			"the powers of t lie in the completion at W",
			"∀j:num. «power»(j) ∈ adic_field(E, W).carrier",
			a.ForEach(func(j *Expr[Nat]) Action {
				return By(tIn, ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(t, j), field.FieldRingDef)
			}))
		imagesIn := a.Have(
			"the uᵢ lie in the completion at W",
			"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_map(E, W, u(i)) ∈ adic_field(E, W).carrier",
			BySets(images, local_fields.AdicIdealDef, field_completion.AdicBallDef))
		orderLawP := a.Unfolded(modelP[1], valuation_order.ValuationOrderDef)
		zeroLift := a.Have(
			"the lift keeps 0",
			"adic_lift(F, E, P, W, adic_field(F, P).zero) = adic_field(E, W).zero",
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
						tp[0],
						tp[1],
						zIn,
						AdicIntegralSpan.At(F, E, P, W, u, t, z)),
					"c")
				cp := b.Conjuncts(
					cParts,
					"the coefficients lie in 𝒪_P",
					"z is their series")
				coefficients := b.Have(
					"the coefficients lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
						},
						Conclusion: "c(i, j) ∈ adic_field(F, P).carrier ∧ c(i, j) ∈ adic_field(F, P).carrier",
					},
					BySets(cp[0], local_fields.AdicIdealDef, field_completion.AdicBallDef))
				scaledC := b.TermAs[Fun2[Nat, Nat, Complex]](
					"λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j))")
				linear := b.Conjuncts(
					GroupPremises(
						extension,
						prime,
						above,
						images,
						tp[0],
						coefficients,
						powerMember,
						b.Have(
							"0 lies in the completion at P",
							"∀i:num. i < nf_rel_f(F, E, P, W) ⇒ adic_field(F, P).zero ∈ adic_field(F, P).carrier",
							By(comm_ring.ZeroIn.Read(ringP))),
						b.Have(
							"0 is a digit",
							"0 < nf_rel_e(F, E, P, W)",
							ByArith(eBounds)),
						AdicSeriesLinear.At(
							F,
							E,
							P,
							W,
							u,
							t,
							c,
							c,
							power,
							b.TermAs[Fun[Nat, Complex]]("λi:num. adic_field(F, P).zero"),
							b.TermAs[Nat]("0"))),
					"the series of c twice",
					"λ(s^m) times the series of c is the series of s^m·c",
					"a single digit",
					"the series of c lies in the completion at W",
					"a digit lies in it")
				times := b.Have(
					"l times the series of c is the series of s^m·c",
					"adic_field(E, W).mul(l, «series»(c)) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j)))",
					By(lDef, linear[1]))
				scaledIn := b.Have(
					"the coefficients s^m·c lie in the completion at P",
					Statement{
						Binders: "∀i j:num.",
						Hypotheses: []string{
							"i < nf_rel_f(F, E, P, W)",
							"j < nf_rel_e(F, E, P, W)",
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
					"the series of s^m·c is the sum over the pairs of λ(s^m·c(i, j)) times uᵢ·tʲ",
					"module_sum(adic_field(E, W).add, "+
						"    adic_field(E, W).zero, "+
						"    «digits», "+
						"    λp:prod(num, num). "+
						"        adic_field(E, W).mul( "+
						"            adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), "+
						"            «basis»(p))) = "+
						"«series»(λi:num. λj:num. adic_field(F, P).mul(«scale», c(i, j)))",
					By(extension, prime, above, images, tp[0], scaledIn, AdicSeriesPairs.At(F, E, P, W, u, t, scaledC)))
				terms := b.Have(
					"each term has v at least 0, or is 0",
					Statement{
						Binders:    "∀p:prod(num, num).",
						Hypotheses: []string{"p ∈ «digits»"},
						Conclusion: "adic_field(E, W).mul( " +
							"    adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p)) ∈ " +
							"adic_ball(adic_field(E, W), v, 0)",
					},
					Derive(func(g *Argument) {
						p := g.FixAs[Prod[Nat, Nat]]("p")
						pIn := g.Assume()
						below := g.Have(
							"fst(p) < e and snd(p) < f",
							"fst(p) < nf_rel_e(F, E, P, W) ∧ snd(p) < nf_rel_f(F, E, P, W)",
							BySets(pIn, set_product.InCrossProjections.At(digitSet, residues, p)))
						cBall := ballParts(g, g.Unfolded(g.Have(
							"c(snd(p), fst(p)) lies in 𝒪_P",
							"c(snd(p), fst(p)) ∈ adic_ideal(F, P, 0)",
							By(below, cp[0])), local_fields.AdicIdealDef))
						cm := g.MemberOf[on.Any](g.TermAs[Complex]("c(snd(p), fst(p))"), cBall[0])
						coefficient := g.TermAs[Complex]("adic_field(F, P).mul(«scale», c(snd(p), fst(p)))")
						coefficientIn := g.Have(
							"s^m·c(snd(p), fst(p)) lies in the completion at P",
							"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) ∈ adic_field(F, P).carrier",
							By(comm_ring.MulIn.Read(ringP).At(powerMember, cm), field.FieldRingDef))
						coefficientMember := g.MemberOf[on.Any](coefficient, coefficientIn)
						liftIn := g.Have(
							"its lift lies in the completion at W",
							"adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) ∈ "+
								"adic_field(E, W).carrier",
							By(ring_homomorphism.MapIn.Read(lift[0]).At(coefficientMember), field.FieldRingDef))
						basisIn := g.Have(
							"uᵢ·tʲ lies in the completion at W",
							"«basis»(p) ∈ adic_field(E, W).carrier",
							By(
								below,
								imagesIn,
								tPowers,
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_map(E, W, u(snd(p)))"), g.TermAs[Complex]("«power»(fst(p))")),
								field.FieldRingDef))
						member := g.Have(
							"the term lies in the completion at W",
							"adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), "+
								"    «basis»(p)) ∈ "+
								"adic_field(E, W).carrier",
							By(
								liftIn,
								basisIn,
								comm_ring.MulIn.Read(ringW).AsFact().At(
									g.TermAs[Complex]("adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p))))"),
									g.TermAs[Complex]("«basis»(p)")),
								field.FieldRingDef))
						orderFact := g.Have(
							"the term is 0, or has v at least e·m + v(uᵢ·tʲ) ≥ 0",
							"adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), "+
								"    «basis»(p)) = "+
								"adic_field(E, W).zero ∨ "+
								"&0 ≤ "+
								"v(adic_field(E, W).mul(adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), "+
								"        «basis»(p)))",
							Derive(func(h *Argument) {
								h.Cases(h.TermAs[Bool]("c(snd(p), fst(p)) = adic_field(F, P).zero"))
								h.When(
									"the coefficient is 0, and so is the term",
									func(k *Argument, zero Fact) {
										vanishes := k.Have(
											"s^m·0 = 0, whose lift is 0",
											"adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) = adic_field(E, W).zero",
											By(
												zeroLift,
												k.Have(
													"s^m·0 = 0",
													"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) = adic_field(F, P).zero",
													ByArith(fieldP, zero, powerParts[0]))))
										k.Do(Left(), vanishes.Rw())
										k.Show(
											"0 times an element is 0",
											ByArith(fieldW, below, imagesIn.At(k.TermAs[Nat]("snd(p)")), tPowers.At(k.TermAs[Nat]("fst(p)"))))
									})
								h.Otherwise(
									"the coefficient is nonzero",
									func(k *Argument, nonzero Fact) {
										k.Cases(k.TermAs[Bool]("«basis»(p) = adic_field(E, W).zero"))
										k.When(
											"uᵢ·tʲ is 0, and so is the term",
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
													"s^m·c is nonzero, of order m + ord(c) at P",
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
													"adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))) ≠ "+
														"adic_field(E, W).zero ∧ "+
														"v(adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p))))) = "+
														"&nf_rel_e(F, E, P, W) * (&m + adic_order(F, P, c(snd(p), fst(p))))",
													By(
														coefficientOrder,
														coefficientMember,
														fieldP,
														fieldW,
														extends.At(coefficient),
														l2.Have(
															"s^m·c is a unit",
															"adic_field(F, P).mul(«scale», c(snd(p), fst(p))) ∈ field_units(adic_field(F, P)).carrier",
															BySets(coefficientIn, coefficientOrder)),
														ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(coefficientMember),
														ring_homomorphism.FieldHomomorphismInjective.Inst(
															TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
															l2.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
															l2.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
															l2.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
														field.FieldRingDef))
												ordC := l2.TermAs[Int]("adic_order(F, P, c(snd(p), fst(p)))")
												l2.Show(
													"e·(m + ord(c)) + v(uᵢ·tʲ) ≥ e·m + v(uᵢ·tʲ) ≥ 0",
													ByArith(
														liftOrder,
														liftIn,
														basisIn,
														basisNonzero,
														vLaw.At(
															l2.TermAs[Complex]("adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p))))"),
															l2.TermAs[Complex]("«basis»(p)")),
														l2.Have(
															"ord(c) ≥ 0",
															"&0 ≤ adic_order(F, P, c(snd(p), fst(p)))",
															By(nonzero, cBall[1])),
														eBounds,
														int_ring.LessEqMul.At(l2.TermAs[Int]("&nf_rel_e(F, E, P, W)"), ordC),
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
					By(valuation, Read(field_completion.AdicBallMonoid, fieldW).At(vMap, b.TermAs[Nat]("0"))))
				b.Do(cp[1].Rw(), times.Rw(), pairsSum.RwRev())
				b.Show(
					"so it holds the sum of the terms",
					By(
						terms,
						finiteDigits,
						finite_sum.ModuleSumIn.Read(monoid).At(
							pairsSet,
							b.TermAs[Fun[Prod[Nat, Nat], Complex]](
								"λp:prod(num, num). "+
									"    adic_field(E, W).mul( "+
									"        adic_lift(F, E, P, W, adic_field(F, P).mul(«scale», c(snd(p), fst(p)))), «basis»(p))"))))
			}))
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		yBall := ballParts(a, a.Unfolded(yIn, local_fields.AdicIdealDef))
		yOrder := a.Have(
			"y has order at least 0 at W",
			"&0 ≤ adic_order(E, W, y)",
			By(yNonzero, yBall[1]))
		negative := a.SupposeNot()
		k := a.TermAs[Nat]("nf_rel_e(F, E, P, W) * m + 1")
		kInt := a.TermAs[Int]("&(nf_rel_e(F, E, P, W) * m + 1)")
		yk := a.TermAs[Complex](
			"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1)")
		powerFacts := a.Conjuncts(
			a.Have(
				"y^k, k = e·m + 1, is nonzero, of order k·ord(y) at W, with v(y^k) = k·v(y)",
				"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1) ∈ "+
					"adic_field(E, W).carrier ∧ "+
					"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1) ≠ "+
					"adic_field(E, W).zero ∧ "+
					"adic_order(E, "+
					"    W, "+
					"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1)) = "+
					"&(nf_rel_e(F, E, P, W) * m + 1) * adic_order(E, W, y) ∧ "+
					"v(monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1)) = "+
					"&(nf_rel_e(F, E, P, W) * m + 1) * v(y)",
				ByArith(
					modelW[1],
					valuation,
					yBall[0],
					yNonzero,
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, y, k),
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(vMap, y, k),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(y, k))),
			"y^k lies in the completion at W",
			"y^k is not 0",
			"y^k has order k·ord(y)",
			"v(y^k) = k·v(y)")
		powerIntegral := a.Have(
			"so y^k lies in 𝒪_W",
			"monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1) ∈ "+
				"adic_ideal(E, W, 0)",
			Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			By(
				powerFacts[0],
				a.Have(
					"its order k·ord(y) is at least 0",
					"&0 ≤ "+
						"adic_order(E, "+
						"    W, "+
						"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1))",
					ByArith(powerFacts[2], yOrder, int_ring.LessEqMul.At(kInt, a.TermAs[Int]("adic_order(E, W, y)"))))))
		product := a.Have(
			"l·y^k is nonzero, with v(l·y^k) = e·m + k·v(y)",
			"adic_field(E, W).mul(l, "+
				"    monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1)) ≠ "+
				"adic_field(E, W).zero ∧ "+
				"v(adic_field(E, W).mul(l, "+
				"        monoid_pow(adic_field(E, W).mul, "+
				"            adic_field(E, W).one, "+
				"            y, "+
				"            nf_rel_e(F, E, P, W) * m + 1))) = "+
				"&nf_rel_e(F, E, P, W) * &m + &(nf_rel_e(F, E, P, W) * m + 1) * v(y)",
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
						"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, y, nf_rel_e(F, E, P, W) * m + 1)))",
					BySets(product, powerIntegral, scaled.At(yk), field_completion.AdicBallDef)),
				negative,
				int_ring.LessEqMulLeft.At(kInt, a.TermAs[Int]("v(y)"), a.TermAs[Int]("-&1"))))
	}),
})}

// AdicValuationUnique — a valuation v of the completion at W that agrees with
// e·ord on the lift of the completion at P is the order at W. It is nonnegative
// on 𝒪_W by AdicValuationNonnegative; for t of order 1 at W and ϖ of order 1
// at P, w = λ(ϖ)/tᵉ has order 0, so w and 1/w lie in 𝒪_W and v(w) = 0, and
// e = v(λ(ϖ)) = v(w) + e·v(t) gives v(t) = 1. A valuation nonnegative where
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
			"∀x:complex. " +
				"    x ∈ field_units(adic_field(F, P)).carrier ⇒ " +
				"    v(adic_lift(F, E, P, W, x)) = &nf_rel_e(F, E, P, W) * adic_order(F, P, x)",
			"y ∈ field_units(adic_field(E, W)).carrier",
		},
		Conclusion: "v(y) = adic_order(E, W, y)",
		Abbrev: Abbrev{
			{Name: "power", Text: "monoid_pow(adic_field(E, W).mul, " +
				"    adic_field(E, W).one, " +
				"    t, " +
				"    nf_rel_e(F, E, P, W))"},
		},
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
		hosts := extensionHosts(a, extension, above)
		modelP := chosenModel(a, hosts[0], prime, F, P)
		modelW := chosenModel(a, hosts[1], hosts[3], E, W)
		fieldP := modelP[0]
		fieldW := modelW[0]
		ringW := field.RingOn.Read(fieldW)
		lift := a.Conjuncts(
			GroupPremises(extension, prime, above, AdicLiftChosen.At(F, E, P, W)),
			"the lift is a ring homomorphism",
			"it extends F → E",
			"it multiplies orders by e")
		orderW := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		vMap := v
		vLaw := a.Unfolded(valuation, valuation_order.ValuationOrderDef)
		orderLaw := a.Unfolded(modelW[1], valuation_order.ValuationOrderDef)
		eBounds := a.Have(
			"e ≥ 1",
			"int_of_num(0) ≤ int_of_num(nf_rel_e(F, E, P, W)) ∧ "+
				"int_of_num(1) ≤ int_of_num(nf_rel_e(F, E, P, W))",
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
						AdicValuationNonnegative.At(F, E, P, W, vMap, x)))
			}))
		t, tUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[1], hosts[3], local_fields.AdicCompletion.At(E, W)),
				"the completion at W is a model",
				"it has an element of order 1")[1],
			"t")
		tp := a.Conjuncts(
			tUniformizer,
			"t is a unit",
			"of order 1")
		tIn := a.Conjuncts(
			a.Have(
				"t lies in the completion at W and is not 0",
				"t ∈ adic_field(E, W).carrier ∧ t ≠ adic_field(E, W).zero",
				BySets(tp[0])),
			"t lies in the completion at W",
			"t is not 0")
		s, sUniformizer := a.UnpackAs[Complex](
			a.Conjuncts(
				GroupPremises(hosts[0], prime, local_fields.AdicCompletion.At(F, P)),
				"the completion at P is a model",
				"it has an element of order 1")[1],
			"s")
		sp := a.Conjuncts(
			sUniformizer,
			"s is a unit",
			"of order 1")
		sIn := a.Conjuncts(
			a.Have(
				"s lies in the completion at P and is not 0",
				"s ∈ adic_field(F, P).carrier ∧ s ≠ adic_field(F, P).zero",
				BySets(sp[0])),
			"s lies in the completion at P",
			"s is not 0")
		sm := a.MemberOf[on.Any](s, sIn[0])
		ls, lsDef := a.LetAs[Complex]("l", "adic_lift(F, E, P, W, s)")
		lsParts := a.Conjuncts(
			a.Have(
				"l = λ(s) lies in the completion at W, nonzero, of order e and with v(l) = e",
				"l ∈ adic_field(E, W).carrier ∧ "+
					"l ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, l) = &nf_rel_e(F, E, P, W) ∧ "+
					"v(l) = &nf_rel_e(F, E, P, W)",
				ByArith(
					lsDef,
					sp[0],
					sp[1],
					sIn[1],
					lift[2].At(s),
					extends.At(s),
					a.Have(
						"and is nonzero, the lift being one to one",
						"adic_lift(F, E, P, W, s) ∈ adic_field(E, W).carrier ∧ "+
							"adic_lift(F, E, P, W, s) ≠ adic_field(E, W).zero",
						By(
							sIn[1],
							sm,
							fieldP,
							fieldW,
							ring_homomorphism.MapIn.Read(lift[0]).At(sm),
							ring_homomorphism.ZeroIffImageZero.Read(lift[0]).At(sm),
							ring_homomorphism.FieldHomomorphismInjective.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()).At(
								a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
								a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
								a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
							field.FieldRingDef)))),
			"l lies in the completion at W",
			"l is not 0",
			"l has order e",
			"v(l) = e")
		e := a.TermAs[Nat]("nf_rel_e(F, E, P, W)")
		powerParts := a.Conjuncts(
			a.Have(
				"tᵉ lies in the completion at W, nonzero, of order e, with v(tᵉ) = e·v(t)",
				"«power» ∈ adic_field(E, W).carrier ∧ "+
					"«power» ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, «power») = &nf_rel_e(F, E, P, W) ∧ "+
					"v(«power») = &nf_rel_e(F, E, P, W) * v(t)",
				ByArith(
					modelW[1],
					valuation,
					tp[1],
					tIn[0],
					tIn[1],
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(orderW, t, e),
					valuation_order.PowerOrder.Read(fieldW).AsFact().At(vMap, t, e),
					ring.PowIn.Read(comm_ring.RingOn.Read(ringW)).AsFact().At(t, e))),
			"tᵉ lies in the completion at W",
			"tᵉ is not 0",
			"tᵉ has order e",
			"v(tᵉ) = e·v(t)")
		power := a.TermAs[Complex]("«power»")
		powerMember := a.MemberOf[on.Any](power, powerParts[0])
		inverseOrder := a.Conjuncts(
			GroupPremises(modelW[1], Read(valuation_order.InverseOrder, fieldW).At(orderW)),
			"1 has order 0",
			"an inverse has the opposite order")
		inverseV := a.Conjuncts(
			GroupPremises(valuation, Read(valuation_order.InverseOrder, fieldW).At(vMap)),
			"v(1) = 0",
			"v of an inverse is minus v")
		w, wDef := a.LetAs[Complex]("w", "adic_field(E, W).mul(l, adic_field(E, W).inv(«power»))")
		inversePower := a.Conjuncts(
			a.Have(
				"1/tᵉ lies in the completion at W, nonzero, of order −e, with v = −e·v(t)",
				"adic_field(E, W).inv(«power») ∈ adic_field(E, W).carrier ∧ "+
					"adic_field(E, W).inv(«power») ≠ adic_field(E, W).zero ∧ "+
					"adic_order(E, W, adic_field(E, W).inv(«power»)) = -&nf_rel_e(F, E, P, W) ∧ "+
					"v(adic_field(E, W).inv(«power»)) = -(&nf_rel_e(F, E, P, W) * v(t))",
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
			"1/tᵉ lies in the completion at W",
			"1/tᵉ is not 0",
			"1/tᵉ has order −e",
			"v(1/tᵉ) = −e·v(t)")
		inversePowerTerm := a.TermAs[Complex]("adic_field(E, W).inv(«power»)")
		wCarrier := a.Have(
			"w = l/tᵉ lies in the completion at W",
			"w ∈ adic_field(E, W).carrier",
			By(
				wDef,
				lsParts[0],
				inversePower[0],
				comm_ring.MulIn.Read(ringW).AsFact().At(ls, inversePowerTerm),
				field.FieldRingDef))
		wFacts := a.Have(
			"w is nonzero of order e − e = 0, with v(w) = e − e·v(t)",
			"w ≠ adic_field(E, W).zero ∧ "+
				"adic_order(E, W, w) = &0 ∧ "+
				"v(w) = &nf_rel_e(F, E, P, W) - &nf_rel_e(F, E, P, W) * v(t)",
			ByArith(
				fieldW,
				wDef,
				lsParts[0],
				lsParts[1],
				lsParts[2],
				lsParts[3],
				inversePower[0],
				inversePower[1],
				inversePower[2],
				inversePower[3],
				orderLaw.At(ls, inversePowerTerm),
				vLaw.At(ls, inversePowerTerm)))
		wParts := []Fact{wCarrier}
		wParts = append(wParts, a.Conjuncts(
			wFacts,
			"w is not 0",
			"w has order 0",
			"v(w) = e − e·v(t)")...)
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
			"so v(w) = 0, and e·v(t) = e, whence v(t) = 1",
			"v(t) = &1",
			ByArith(wParts[3], wInverse[3], eBounds, wNonnegative, wInverseNonnegative))
		yIn := a.Conjuncts(
			a.Have(
				"y lies in the completion at W and is not 0",
				"y ∈ adic_field(E, W).carrier ∧ y ≠ adic_field(E, W).zero",
				BySets(yUnit)),
			"y lies in the completion at W",
			"y is not 0")
		a.Show(
			"a valuation nonnegative where the order is, and 1 at t, is the order",
			By(
				fieldW,
				modelW[1],
				valuation,
				nonnegative,
				tIn[0],
				tIn[1],
				tp[1],
				vt,
				yIn[0],
				yIn[1],
				ring_homomorphism.RingHomIdentity.Read(ringW),
				valuation_order.UniformizerKeepsOrder.At(
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
					a.TermAs[Fun[Complex, Complex]]("λx:complex. x"),
					orderW,
					vMap,
					t,
					y)))
	}),
})}
