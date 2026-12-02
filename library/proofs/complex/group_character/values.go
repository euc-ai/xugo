// values.go — the values and kernels of a homomorphism from a finite group to
// the nonzero complex numbers, a character among them: its values are the
// powers of one of them, and algebraic numbers, and one trivial wherever
// another is trivial is a positive power of it.

package group_character

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CharacterValuePowers — on a finite group, every value of a homomorphism
// into the nonzero complex numbers is a power of one of its values: the values
// form a finite subgroup of the nonzero complex numbers, which is cyclic, and
// its generator is the value at some g; the group it generates is its powers
// below its order.
var CharacterValuePowers = characterValuePowersThm{family.Add(registry.ProofEntry{
	Name: "CharacterValuePowers",
	Key:  "prop_c617466631de780e",
	Reading: "Finiteness is needed for the values to be the powers of one of them at " +
		"all: q ↦ exp(2πiq), a homomorphism from the rationals under addition, takes every " +
		"root of unity as a value, and the powers of any one value are finitely many. It " +
		"also makes natural exponents enough: n ↦ 2ⁿ, a character of the integers under " +
		"addition, takes the values 2 and 1/2, and no complex number has both among its " +
		"powers with natural exponents. The values off the carrier are not read, so it " +
		"holds for any homomorphism into the nonzero complex numbers, a character among them.",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀χ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
		},
		Conclusion: "∃g:A. g ∈ G.carrier ∧ (∀t:A. t ∈ G.carrier ⇒ ∃a:num. χ(t) = χ(g) ^ a)",
		Abbrev: Abbrev{
			{Name: "values", Text: "restrict_group(field_units(complex_field_ops), image(χ, G.carrier))"},
		},
	},
		func(a *Argument, G *Expr[GroupOps[A]], χ *Arrow[A, Complex], finite, hom Fact) {
			units := a.TermAs[GroupOps[Complex]]("field_units(complex_field_ops)")
			carrier := a.TermAs[Set[A]]("G.carrier")
			finiteValues := a.Have(
				"a finite group has finitely many values",
				"finite(image(χ, G.carrier))",
				By(finite, finite_set.FiniteImage.At(χ, carrier)))
			cyclic := a.Have(
				"the values form a finite subgroup of the nonzero complex numbers, so a cyclic group",
				"cyclic_group(«values»)",
				By(
					hom,
					finiteValues,
					group_homomorphism.ImageSubgroup.At(G, units, χ),
					roots_of_unity.FiniteSubgroupCyclic.Read(complex_field.FieldOn)))
			cyclicParts := a.Conjuncts(
				a.Unfolded(cyclic, cyclic_group.CyclicGroupDef),
				"the values form a group",
				"one of them generates it")
			grp := cyclicParts[0]
			y, generator := a.UnpackAs[Complex](cyclicParts[1], "y")
			generatorParts := a.Conjuncts(
				generator,
				"y is a value",
				"the values are the subgroup y generates")
			yIn := generatorParts[0]
			powers := a.Have(
				"y has positive order in the finite group of values, which are its powers below that order",
				"image(χ, G.carrier) = image(λk:num. y ^ k, {k:num | k < group_element_order(«values», y)})",
				By(
					finiteValues,
					yIn,
					generatorParts[1],
					cyclic_group.FiniteOrderPositive.Read(grp),
					cyclic_group.CyclicSubgroupPowersBelowOrder.Read(grp).AsFact().At(y)))
			g, preimage := a.ObtainAs[A](
				"the generator is the value of χ at some g",
				"∃g:A. y = χ(g) ∧ g ∈ G.carrier",
				By(yIn, set_basic.InImage.At(χ, carrier, y)))
			a.Take(g)
			a.Show(
				"each value χ(t) is among the powers of y = χ(g)",
				By(preimage, powers, set_image.FunInImage, set_basic.InImage))
		}),
})}

// CharacterKernelPower — on a finite group, a homomorphism ψ into the
// nonzero complex numbers trivial wherever another one χ is trivial is a
// positive power of χ: with χ(g) generating the values of χ and m its order,
// ψ follows χ along the powers of g, since (gᵃ)⁻¹t lies in the kernel of χ
// whenever χ(t) = χ(g)ᵃ; ψ(g) is an m-th root of unity, so a power χ(g)ʲ, and
// then ψ(t) = χ(t)ʲ, with m + j for j to make the exponent positive.
var CharacterKernelPower = characterKernelPowerThm{family.Add(registry.ProofEntry{
	Name: "CharacterKernelPower",
	Key:  "prop_a6514dcb139349bb",
	Reading: "The exponent is asked to be positive because a consumer subtracts from it in ℕ: " +
		"with ψ = χʲ and χ = ψⁱ, it reads χ(g) = χ(g)^(j·i) as χ(g)^(j·i − 1) = 1, which needs " +
		"j·i > 0. Adding the order of χ(g) to an exponent makes it positive and changes no value.",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀χ ψ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"group_homomorphism(G, field_units(complex_field_ops), ψ)",
			"∀t:A. t ∈ G.carrier ∧ χ(t) = &1 ⇒ ψ(t) = &1",
		},
		Conclusion: "∃j:num. 0 < j ∧ (∀t:A. t ∈ G.carrier ⇒ ψ(t) = χ(t) ^ j)",
	},
		func(
			arg *Argument,
			G *Expr[GroupOps[A]],
			χ, ψ *Arrow[A, Complex],
			finite, homχ, homψ, kernel Fact,
		) {
			units := arg.TermAs[GroupOps[Complex]]("field_units(complex_field_ops)")
			carrier := arg.TermAs[Set[A]]("G.carrier")
			multiplication := complex_field.MulMonoid
			g, generator := arg.ObtainAs[A](
				"the values of χ are the powers of its value at some g",
				"∃g:A. g ∈ G.carrier ∧ (∀t:A. t ∈ G.carrier ⇒ ∃a:num. χ(t) = χ(g) ^ a)",
				By(finite, homχ, CharacterValuePowers.At(G, χ)))
			generatorParts := arg.Conjuncts(
				generator,
				"g lies in G",
				"every value of χ is a power of χ(g)")
			gIn := generatorParts[0]
			ω := χ.Apply(g)
			isGroup := group_homomorphism.Source.Read(homχ)
			m, orderDef := arg.LetAs[Nat]("m", "group_element_order(field_units(complex_field_ops), χ(g))")
			transport := arg.Have(
				"ψ follows χ along the powers of g",
				"∀t:A. ∀a:num. t ∈ G.carrier ∧ χ(t) = χ(g) ^ a ⇒ ψ(t) = ψ(g) ^ a",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					a := b.FixAs[Nat]("a")
					parts := b.Conjuncts(
						b.Assume(),
						"t lies in G",
						"χ(t) is the a-th power of χ(g)")
					tIn := parts[0]
					power := b.TermAs[A]("monoid_pow(G.mul, G.one, g, a)")
					quotient := b.TermAs[A]("G.inv(monoid_pow(G.mul, G.one, g, a)) * t")
					one := b.TermAs[Complex]("&1")
					powerIn := b.Have(
						"gᵃ lies in G",
						"monoid_pow(G.mul, G.one, g, a) ∈ G.carrier",
						By(gIn, group.PowIn.Read(isGroup).AsFact().At(g, a)))
					inKernelχ := b.Have(
						"χ(gᵃ) = χ(g)ᵃ = χ(t), so (gᵃ)⁻¹t lies in the kernel of χ",
						"G.inv(monoid_pow(G.mul, G.one, g, a)) * t ∈ group_kernel(&1, G.carrier, χ)",
						By(
							parts[1],
							gIn,
							tIn,
							powerIn,
							homχ,
							group_homomorphism.MapPow.At(G, units, χ, g, a),
							group_homomorphism.EqIffInKernel.At(G, units, χ, power, t)))
					inKernelψ := b.Have(
						"the kernel of χ lies in the kernel of ψ",
						"G.inv(monoid_pow(G.mul, G.one, g, a)) * t ∈ group_kernel(&1, G.carrier, ψ)",
						By(
							inKernelχ,
							kernel.At(quotient),
							group_homomorphism.InKernel.At(one, carrier, χ, quotient),
							group_homomorphism.InKernel.At(one, carrier, ψ, quotient)))
					b.Show(
						"so ψ(t) = ψ(gᵃ) = ψ(g)ᵃ",
						By(
							inKernelψ,
							gIn,
							tIn,
							powerIn,
							homψ,
							group_homomorphism.EqIffInKernel.At(G, units, ψ, power, t),
							group_homomorphism.MapPow.At(G, units, ψ, g, a)))
				}))
			positive := arg.Have(
				"χ(g) has positive order: a finite group has |G| > 0, and χ(g) to the power |G| is 1",
				"0 < m",
				ByArith(
					finite,
					orderDef,
					gIn,
					homχ,
					CharacterUnitModulus.At(G, χ, g),
					finite_group.CarrierCardPositive.Read(isGroup),
					cyclic_group.OrderLeast.At(units, ω, arg.TermAs[Nat]("card(G.carrier)"))))
			root := arg.Have(
				"ψ(g) is an m-th root of unity, as χ(1) = 1 = χ(g)ᵐ gives ψ(g)ᵐ = ψ(1) = 1",
				"ψ(g) ^ m = &1",
				By(
					group.OneIn.Read(isGroup),
					transport.At(arg.TermAs[A]("G.one"), m),
					orderDef,
					homψ,
					group_homomorphism.MapOne.At(G, units, χ),
					group_homomorphism.MapOne.At(G, units, ψ),
					cyclic_group.PowOrderIsOne.At(units, ω)))
			j, exponent := arg.ObtainAs[Nat](
				"every m-th root of unity in ℂ is a power of χ(g), which has order m",
				"∃j:num. ψ(g) = χ(g) ^ j",
				By(
					positive,
					root,
					orderDef,
					gIn,
					homχ,
					set_basic.InUniv.At(ψ.Apply(g)),
					group_homomorphism.MapIn.At(G, units, χ, g),
					roots_of_unity.RootOfUnityIsPower.Read(complex_field.FieldOn).AsFact().At(ω, ψ.Apply(g), m)))
			shifted := arg.Have(
				"as χ(g)ᵐ = 1, also ψ(g) = χ(g) to the power m + j",
				"ψ(g) = χ(g) ^ (m + j)",
				By(
					exponent,
					orderDef,
					cyclic_group.PowOrderIsOne.At(units, ω),
					comm_monoid.PowAdd.Read(multiplication).At(ω, m, j),
					comm_monoid.LeftIdentity.Read(multiplication).At(arg.TermAs[Complex]("χ(g) ^ j"))))
			total := arg.TermAs[Nat]("m + j")
			arg.Take(total)
			arg.Do(SplitConj(
				Case(
					"the exponent m + j is positive",
					ByArith(positive)),
				Case(
					"each ψ(t) is χ(t) to the power m + j",
					Derive(func(b *Argument) {
						t := b.FixAs[A]("t")
						tIn := b.Assume()
						a, value := b.ObtainAs[Nat](
							"χ(t) is a power of χ(g)",
							"∃a:num. χ(t) = χ(g) ^ a",
							By(tIn, generatorParts[1].At(t)))
						b.Show(
							"ψ(t) = ψ(g)ᵃ = χ(g) to the power (m + j)a, which is χ(t) to the power m + j",
							By(
								transport.At(t, a),
								value,
								shifted,
								tIn,
								comm_monoid.PowPow.Read(multiplication).At(ω, total, a),
								comm_monoid.PowPow.Read(multiplication).At(ω, a, total),
								nat_arith.MulSym.At(total, a)))
					}))))
		}),
})}

// CharacterValueAlgebraic — the values of a homomorphism from a finite group
// into the nonzero complex numbers, a character among them, are algebraic
// numbers: χ(g) is a root of unity, its power to the order of G being 1, and
// a root of unity in ℂ is algebraic over ℚ.
var CharacterValueAlgebraic = characterValueAlgebraicThm{family.Add(registry.ProofEntry{
	Name: "CharacterValueAlgebraic",
	Key:  "prop_7f4b7881a5f79f3c",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀χ:(A → complex). ∀g:A.",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"g ∈ G.carrier",
		},
		Conclusion: "algebraic_over(complex_field_ops, rational_image(complex_field_ops), χ(g))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		χ *Arrow[A, Complex],
		g *Expr[A],
		finite, homomorphism, gIn Fact,
	) {
		carrier := a.TermAs[Set[A]]("G.carrier")
		order := a.TermAs[Nat]("card(G.carrier)")
		positive := a.Have(
			"G has the point g, so its order is positive",
			"0 < card(G.carrier)",
			By(
				Normalized,
				finite,
				gIn,
				set_basic.MemberNotEmpty.At(carrier),
				cardinality.CardEqZero.At(carrier),
				nat_order.PosIffNonzero.At(order)))
		root := a.Have(
			"χ(g) is a root of unity: its power to the order of G is 1",
			"χ(g) ^ card(G.carrier) = &1",
			By(finite, homomorphism, gIn, CharacterUnitModulus.At(G, χ, g)))
		a.Show(
			"and a root of unity in ℂ is algebraic over ℚ",
			By(
				complex_field.ComplexFieldCharacteristicZero,
				positive,
				root,
				set_basic.InUniv.At(χ.Apply(g)),
				roots_of_unity.RootOfUnityMinimalPolynomial.Read(complex_field.FieldOn).AsFact().At(
					χ.Apply(g), order)))
	}),
})}
