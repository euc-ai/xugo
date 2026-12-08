// colength.go — finite colength over a subfield passes from a subring to the
// ring with one element inverted.

package ring_away

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RingAwayColength — finite colength over k passes from P to P[1/b]: for an
// ideal J of P[1/b], if P/(P ∩ J) is finite-dimensional over k, so is
// P[1/b]/J. The images of P/(P ∩ J) under the powers of b stop shrinking at
// some bᴺ. A member x of P[1/b] has bⁿx = y in P for some n, and bᴺ times the
// class of y is then bᴺ⁺ⁿ times the class of some r in P, so bᴺ⁺ⁿ(x − r) lies
// in J and, bᴺ⁺ⁿ being a unit of P[1/b], so does x − r. Finitely many members
// of P spanning P modulo P ∩ J therefore span P[1/b] modulo J.
var RingAwayColength = ringAwayColengthThm{family.Add(registry.ProofEntry{
	Name: "RingAwayColength",
	Key:  "prop_65dbc92ee56d321e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀k P J:set(A). ∀b:A.",
		Hypotheses: []string{
			"subfield(L, k)",
			"subring(field_ring(L), P)",
			"k ⊆ P",
			"b ∈ P",
			"b ≠ L.zero",
			"ring_ideal(restrict_ring(field_ring(L), «away»), J)",
			"finite_dimensional(restrict_ring(field_ring(L), k), «quotient»(P, P ∩ J))",
		},
		Conclusion: "finite_dimensional(restrict_ring(field_ring(L), k), «quotient»(«away», J))",
		Abbrev: Abbrev{
			{Name: "away", Text: "ring_away(field_ring(L), P, b)"},
			{Name: "quotient", Text: "λU:set(A). λW:set(A). " +
				"    quotient_module(restrict_module(regular_module(field_ring(L)), U), W)"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], k, P, J *Expr[Set[A]], b *Expr[A], h Fact) {
		g := a.Conjuncts(
			h,
			"k is a subfield",
			"P is a subring",
			"k lies in P",
			"b lies in P",
			"b is nonzero",
			"J is an ideal of P[1/b]",
			"P/(P ∩ J) is finite-dimensional over k")
		subfieldK, subringP, kInP, bInP, bNonzero, idealJ, finiteP :=
			g[0], g[1], g[2], g[3], g[4], g[5], g[6]
		fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
		B := a.TermAs[Set[A]]("«away»")
		PJ := a.TermAs[Set[A]]("P ∩ J")
		ringB := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), «away»)")
		ringP := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), P)")
		scalars := a.TermAs[RingOps[A]]("restrict_ring(field_ring(L), k)")
		vectors := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		vectorsP := a.TermAs[module_record.ModuleOps[A, A]](
			"restrict_module(regular_module(field_ring(L)), P)")
		residues := a.TermAs[module_record.ModuleOps[A, Set[A]]]("«quotient»(P, P ∩ J)")
		inv := a.TermAs[Fun[A, A]]("L.inv")
		addition := a.TermAs[Op[A]]("L.add")

		// P[1/b] is a subring holding P and b⁻¹, so b is a unit of it, and
		// P ∩ J is an ideal of P.
		inverse := a.Have(
			"b is invertible in L",
			"b ∈ L.carrier ∧ L.inv(b) ∈ L.carrier ∧ b * L.inv(b) = L.one",
			BySets(
				bNonzero,
				bInP,
				subringP,
				comm_ring.SubringSubset.At(fieldRing, P),
				field.MulRightInverseOn.Read(L),
				field.InvIn.Read(L)))
		rings := a.Have(
			"P[1/b] is a subring holding P and b⁻¹",
			"P ⊆ «away» ∧ subring(field_ring(L), «away») ∧ L.inv(b) ∈ «away» ∧ b ∈ «away»",
			BySets(bInP, subringP, inverse, RingAwaySubring.At(fieldRing, P, b), field.RingOn.Read(L)))
		comm := a.Conjuncts(
			a.Have(
				"P[1/b] and P are commutative rings",
				"comm_ring_on(restrict_ring(field_ring(L), «away»)) ∧ "+
					"comm_ring_on(restrict_ring(field_ring(L), P))",
				By(subringP, rings, comm_ring.SubringRingOn.Read(field.RingOn.Read(L)))),
			"P[1/b] is a commutative ring",
			"P is a commutative ring")
		commB, commP := comm[0], comm[1]
		unit := a.Conjuncts(
			a.Have(
				"b is a unit of P[1/b], and P ∩ J is an ideal of P",
				"ring_unit(restrict_ring(field_ring(L), «away»), b) ∧ "+
					"ring_ideal(restrict_ring(field_ring(L), P), P ∩ J)",
				By(
					subringP,
					rings,
					inverse,
					idealJ,
					ring_ideal.RingUnitDef.At(ringB, b),
					ring_ideal.IdealContraction.At(fieldRing, P, B, J))),
			"b is a unit of P[1/b]",
			"P ∩ J is an ideal of P")
		unitB, contraction := unit[0], unit[1]

		// L is a vector space over k with P, P[1/b], J and P ∩ J subspaces.
		overK := a.Have(
			"L is a vector space over k, and P, P[1/b], J and P ∩ J are subspaces",
			"module_on(restrict_ring(field_ring(L), k), regular_module(field_ring(L))) ∧ "+
				"ring_subfield(restrict_ring(field_ring(L), k), L.inv, k) ∧ "+
				"submodule(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), P) ∧ "+
				"submodule(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), «away») ∧ "+
				"submodule(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), J) ∧ "+
				"submodule(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), P ∩ J)",
			BySets(
				subfieldK,
				subringP,
				kInP,
				rings,
				idealJ,
				contraction,
				field.SubfieldSubring.Read(L).At(k),
				module.RegularModuleOverSubring.Read(field.RingOn.Read(L)).At(k),
				field.SubfieldRingSubfield.Read(L).At(k, k),
				fractional_ideal.SubringSubmodule.Read(L).At(k, P),
				fractional_ideal.SubringSubmodule.Read(L).At(k, B),
				fractional_ideal.IntegralIdealFractional.Read(L).At(B, J),
				fractional_ideal.IntegralIdealFractional.Read(L).At(P, PJ),
				submodule.SubmoduleRestrictScalars.At(ringB, vectors, J, scalars),
				submodule.SubmoduleRestrictScalars.At(ringP, vectors, PJ, scalars)))
		spaces := a.Conjuncts(
			overK,
			"L is a vector space over k",
			"k is a field",
			"P is a subspace",
			"P[1/b] is a subspace",
			"J is a subspace",
			"P ∩ J is a subspace")
		moduleK := spaces[0]

		// Finitely many members T of P span P modulo P ∩ J.
		T, lift := a.UnpackAs[Set[A]](
			GroupPremises(
				spaces[1],
				spaces[2],
				spaces[5],
				finiteP,
				a.Have(
					"P ∩ J lies in P",
					"P ∩ J ⊆ P",
					BySets()),
				module_dimension.QuotientComplementLift.Read(moduleK).At(inv, P, PJ)),
			"T")
		complement := a.Conjuncts(
			lift,
			"T is finite",
			"T lies in P",
			"T is independent",
			"P lies in the span of T plus P ∩ J",
			"the span of T meets P ∩ J only in zero",
			"T has as many members as P/(P ∩ J) has dimensions")

		// The images of P/(P ∩ J) under the powers of b stop shrinking.
		quotientOn := a.Have(
			"P/(P ∩ J) is a module over P",
			"module_on(restrict_ring(field_ring(L), P), restrict_module(regular_module(field_ring(L)), P)) ∧ "+
				"submodule(restrict_ring(field_ring(L), P), "+
				"    restrict_module(regular_module(field_ring(L)), P), "+
				"    P ∩ J) ∧ "+
				"module_on(restrict_ring(field_ring(L), P), «quotient»(P, P ∩ J))",
			By(
				commP,
				contraction,
				module_record.RegularModuleRestrict.At(fieldRing, P),
				module.RegularModuleOn.Read(commP),
				submodule.IdealIffRegularSubmodule.At(ringP, PJ),
				submodule.QuotientModuleOn.At(ringP, vectorsP, PJ)))
		constants := a.Have(
			"k is a subfield of L's ring",
			"ring_subfield(field_ring(L), L.inv, k)",
			By(
				subfieldK,
				field.SubfieldRingSubfield.Read(L).At(k, P),
				field.RingSubfieldRestrict.At(fieldRing, P, inv, k)))
		N, stable := a.ObtainAs[Nat](
			"the images of P/(P ∩ J) under the powers of b stop shrinking at some N",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ "+
				"    image(λu:set(A). quotient_smul(L.add, L.mul, P ∩ J, monoid_pow(L.mul, L.one, b, n), u), "+
				"        left_cosets(L.add, P, P ∩ J)) = "+
				"    image(λu:set(A). quotient_smul(L.add, L.mul, P ∩ J, monoid_pow(L.mul, L.one, b, N), u), "+
				"        left_cosets(L.add, P, P ∩ J))",
			By(
				finiteP,
				kInP,
				bInP,
				quotientOn,
				constants,
				module_dimension.ScalarPowerImagesStabilize.At(fieldRing, P, k, inv, residues, b)))
		additive := abelian_group.GroupOn.Read(comm_ring.AddGroupOn.Read(commP))
		powersP := comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(commP))

		// Each member of P[1/b] is congruent modulo J to a member of P.
		congruent := a.Have(
			"every member of P[1/b] is congruent modulo J to a member of P",
			"∀x:A. x ∈ «away» ⇒ ∃r:A. r ∈ P ∧ x + -r ∈ J",
			Derive(func(d *Argument) {
				x := d.FixAs[A]("x")
				xIn := d.Assume()
				member := d.Conjuncts(
					d.Have(
						"x lies in L, and bⁿx lies in P for some n",
						"x ∈ L.carrier ∧ (∃n:num. monoid_pow(L.mul, L.one, b, n) * x ∈ P)",
						By(xIn, RingAwayMember.At(fieldRing, P, b, x))),
					"x lies in L",
					"bⁿx lies in P for some n")
				n, yIn := d.UnpackAs[Nat](member[1], "n")
				y := d.TermAs[A]("monoid_pow(L.mul, L.one, b, n) * x")
				yClass := d.TermAs[Set[A]]("left_coset(L.add, monoid_pow(L.mul, L.one, b, n) * x, P ∩ J)")
				classes := d.TermAs[Set[Set[A]]]("left_cosets(L.add, P, P ∩ J)")
				σ, σDef := d.LetAs[Fun[Set[A], Set[A]]](
					"σ", "λu:set(A). quotient_smul(L.add, L.mul, P ∩ J, monoid_pow(L.mul, L.one, b, N), u)")
				τ, τDef := d.LetAs[Fun[Set[A], Set[A]]](
					"τ", "λu:set(A). quotient_smul(L.add, L.mul, P ∩ J, monoid_pow(L.mul, L.one, b, N + n), u)")
				classIn := d.Have(
					"the class of bⁿx is a class of P/(P ∩ J)",
					"left_coset(L.add, monoid_pow(L.mul, L.one, b, n) * x, P ∩ J) ∈ left_cosets(L.add, P, P ∩ J)",
					By(
						yIn,
						contraction,
						ring_ideal.IdealSubset.At(ringP, PJ),
						quotient_group.LeftCosetInLeftCosets.Read(additive).AsFact().At(PJ, y)))
				reached := d.Have(
					"bᴺ times that class lies in the image of bᴺ⁺ⁿ, the images having stopped at N",
					"σ(left_coset(L.add, monoid_pow(L.mul, L.one, b, n) * x, P ∩ J)) ∈ "+
						"image(τ, left_cosets(L.add, P, P ∩ J))",
					By(
						stable.At(d.TermAs[Nat]("N + n")),
						classIn,
						τDef,
						nat_order.LessEqAdd.At(N, n),
						set_image.FunInImage.At(σ, classes, yClass)))
				Y, preimage := d.ObtainAs[Set[A]](
					"so it is bᴺ⁺ⁿ times some class Y of P/(P ∩ J)",
					"∃Y:set(A). "+
						"    Y ∈ left_cosets(L.add, P, P ∩ J) ∧ "+
						"    quotient_smul(L.add, "+
						"        L.mul, "+
						"        P ∩ J, "+
						"        monoid_pow(L.mul, L.one, b, N), "+
						"        left_coset(L.add, monoid_pow(L.mul, L.one, b, n) * x, P ∩ J)) = "+
						"    quotient_smul(L.add, L.mul, P ∩ J, monoid_pow(L.mul, L.one, b, N + n), Y)",
					By(
						reached,
						σDef,
						τDef,
						set_basic.InImage.At(
							τ, classes, d.TermAs[Set[A]]("σ(left_coset(L.add, monoid_pow(L.mul, L.one, b, n) * x, P ∩ J))"))))
				image := d.Conjuncts(
					preimage,
					"Y is a class of P/(P ∩ J)",
					"bᴺ times the class of bⁿx is bᴺ⁺ⁿ times Y")
				r, representative := d.ObtainAs[A](
					"Y is the class of some r in P",
					"∃r:A. r ∈ P ∧ Y = left_coset(L.add, r, P ∩ J)",
					By(
						image[0],
						contraction,
						ring_ideal.IdealSubset.At(ringP, PJ),
						quotient_group.InLeftCosets.Read(additive).At(PJ, Y)))
				chosen := d.Conjuncts(
					representative,
					"r lies in P",
					"Y is the class of r")
				powerIn := d.Have(
					"bᴺ and bᴺ⁺ⁿ lie in P",
					"monoid_pow(L.mul, L.one, b, N) ∈ P ∧ monoid_pow(L.mul, L.one, b, N + n) ∈ P",
					By(bInP, At(powersP, b, N), At(powersP, b, d.TermAs[Nat]("N + n"))))
				bN := d.TermAs[A]("monoid_pow(L.mul, L.one, b, N)")
				bNn := d.TermAs[A]("monoid_pow(L.mul, L.one, b, N + n)")
				sameClass := d.Have(
					"so bᴺ⁺ⁿr and bᴺbⁿx lie in one class of P ∩ J",
					"left_coset(L.add, monoid_pow(L.mul, L.one, b, N + n) * r, P ∩ J) = "+
						"left_coset(L.add, monoid_pow(L.mul, L.one, b, N) * (monoid_pow(L.mul, L.one, b, n) * x), P ∩ J)",
					By(
						chosen[1],
						chosen[0],
						image[1],
						yIn,
						powerIn,
						quotientOn,
						submodule.QuotientSmulCoset.At(ringP, vectorsP, PJ, bN, y),
						submodule.QuotientSmulCoset.At(ringP, vectorsP, PJ, bNn, r)))
				difference := d.Have(
					"so their difference lies in P ∩ J",
					"-(monoid_pow(L.mul, L.one, b, N + n) * r) + "+
						"monoid_pow(L.mul, L.one, b, N) * (monoid_pow(L.mul, L.one, b, n) * x) ∈ "+
						"P ∩ J",
					By(
						sameClass,
						contraction,
						chosen[0],
						yIn,
						powerIn,
						ring_ideal.IdealSubset.At(ringP, PJ),
						At(comm_ring.MulIn.Read(commP), bNn, r),
						At(comm_ring.MulIn.Read(commP), bN, y),
						quotient_ring.IdealNormal.Read(commP).At(PJ),
						group.NormalSubgroupSubgroup.At(
							d.TermAs[group.GroupOps[A]]("additive_group(restrict_ring(field_ring(L), P))"), PJ),
						group.LeftCosetEqOn.Read(additive).AsFact().At(
							d.TermAs[A]("monoid_pow(L.mul, L.one, b, N + n) * r"),
							d.TermAs[A]("monoid_pow(L.mul, L.one, b, N) * (monoid_pow(L.mul, L.one, b, n) * x)"),
							PJ)))
				members := d.Have(
					"the factors lie in L",
					"x ∈ L.carrier ∧ "+
						"r ∈ L.carrier ∧ "+
						"monoid_pow(L.mul, L.one, b, N) ∈ L.carrier ∧ "+
						"monoid_pow(L.mul, L.one, b, n) ∈ L.carrier",
					BySets(
						member[0],
						chosen[0],
						powerIn,
						subringP,
						bInP,
						comm_ring.SubringSubset.At(fieldRing, P),
						At(powersP, b, n)))
				split := d.Have(
					"bᴺ⁺ⁿ is bᴺbⁿ",
					"monoid_pow(L.mul, L.one, b, N + n) = "+
						"monoid_pow(L.mul, L.one, b, N) * monoid_pow(L.mul, L.one, b, n)",
					By(bInP, At(comm_monoid.PowAddOn.Read(comm_ring.MulMonoidOn.Read(commP)), b, N, n)))
				regrouped := d.Have(
					"so that difference is (x − r)bᴺ⁺ⁿ",
					"-(monoid_pow(L.mul, L.one, b, N + n) * r) + "+
						"monoid_pow(L.mul, L.one, b, N) * (monoid_pow(L.mul, L.one, b, n) * x) = "+
						"(x + -r) * monoid_pow(L.mul, L.one, b, N + n)",
					split.Rw(),
					ByArith(L, members))
				rInB := d.Have(
					"r lies in P[1/b]",
					"r ∈ «away»",
					BySets(chosen[0], rings))
				minusR := d.TermAs[A]("-r")
				inB := d.Have(
					"so x − r lies in P[1/b]",
					"x + -r ∈ «away»",
					By(
						xIn,
						rInB,
						rings,
						comm_ring.SubringNeg.At(fieldRing, B, r),
						comm_ring.SubringAdd.At(fieldRing, B, x, minusR)))
				inJ := d.Have(
					"so (x − r)bᴺ⁺ⁿ lies in J",
					"(x + -r) * monoid_pow(L.mul, L.one, b, N + n) ∈ J",
					BySets(difference, regrouped))
				d.Take(r)
				d.Show(
					"bᴺ⁺ⁿ is a unit of P[1/b], so x − r lies in J",
					By(
						chosen[0],
						inJ,
						idealJ,
						At(ring_ideal.RingUnitPow.Read(commB), b, d.TermAs[Nat]("N + n")),
						unitB,
						ring_ideal.IdealCancelUnit.Read(commB).At(J, d.MemberOf[on.Any](d.TermAs[A]("x + -r"), inB), bNn)))
			}))

		// So P[1/b] lies in the span of T plus J.
		spanT := a.TermAs[Set[A]](
			"module_span(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), T)")
		spanned := a.Have(
			"so P[1/b] lies in the span of T plus J",
			"«away» ⊆ "+
				"set_mul(L.add, module_span(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), T), J)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(d *Argument) {
				x := d.FixAs[A]("x")
				xIn := d.Assume()
				r, rFacts := d.UnpackAs[A](GroupPremises(xIn, congruent.At(x)), "r")
				rParts := d.Conjuncts(
					rFacts,
					"r lies in P",
					"x − r lies in J")
				rInSum := d.Have(
					"r lies in the span of T plus P ∩ J",
					"r ∈ "+
						"set_mul(L.add, "+
						"    module_span(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), T), "+
						"    P ∩ J)",
					BySets(rParts[0], complement[3]))
				_, _, split := d.Unpack2As[A, A](d.Have(
					"so r is a member t of the span of T plus a member j of P ∩ J",
					"∃t j:A. "+
						"    t ∈ module_span(restrict_ring(field_ring(L), k), regular_module(field_ring(L)), T) ∧ "+
						"    j ∈ P ∩ J ∧ "+
						"    r = t + j",
					By(rInSum, quotient_group.InSetMul.At(addition, spanT, PJ, r))), "t", "j")
				parts := d.Conjuncts(
					split,
					"t lies in the span of T",
					"j lies in P ∩ J",
					"r is their sum")
				members := d.Have(
					"x, t and j lie in L",
					"x ∈ L.carrier ∧ t ∈ L.carrier ∧ j ∈ L.carrier",
					BySets(
						xIn,
						parts[0],
						parts[1],
						rings,
						spaces[2],
						complement[1],
						comm_ring.SubringSubset.At(fieldRing, B),
						submodule.SpanLeast.At(scalars, vectors, T, P)))
				sum := d.Have(
					"so x is t plus j + (x − r)",
					"x = t + (j + (x + -r))",
					ByArith(L, parts[2], members))
				inJ := d.Have(
					"and j + (x − r) lies in J",
					"j + (x + -r) ∈ J",
					BySets(
						parts[1],
						rParts[1],
						idealJ,
						ring_ideal.IdealAdd.At(ringB, J, d.TermAs[A]("j"), d.TermAs[A]("x + -r"))))
				d.Show(
					"so x lies in the span of T plus J",
					By(parts[0], inJ, sum, quotient_group.InSetMul.At(addition, spanT, J, x)))
			}))
		a.Show(
			"so the finitely many members of T span P[1/b] modulo J",
			By(
				spaces[1],
				spaces[3],
				spaces[4],
				complement[0],
				spanned,
				a.Have(
					"J and T lie in P[1/b]",
					"J ⊆ «away» ∧ T ⊆ «away»",
					BySets(idealJ, rings, complement[1], ring_ideal.IdealSubset.At(ringB, J))),
				module_dimension.QuotientSpannedFinite.Read(moduleK).At(inv, B, J, T)))
	}),
})}
