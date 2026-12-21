// associates.go — the algebraic integers whose principal ideals have bounded
// norm fall into finitely many classes of associates.

package unit_theorem

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// BoundedNormAssociates — the nonzero algebraic integers x whose principal
// ideal x𝒪 has norm at most B are, up to a unit factor, finitely many: there
// is a finite set G of integers with every such x a unit times a member of G.
// The ideals of norm at most B are finitely many; choose a generator of each
// principal one. Two generators y, x of one ideal divide each other, x = e·y and
// y = x·e', so e·e' = 1 and e is a unit.
var BoundedNormAssociates = boundedNormAssociatesThm{family.Add(registry.ProofEntry{
	Name: "BoundedNormAssociates",
	Key:  "prop_a0f32da9df9e57f5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀B:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃G:set(complex). " +
			"    finite(G) ∧ " +
			"    G ⊆ «O» ∧ " +
			"    (∀x:complex. " +
			"        x ∈ «O» ∧ x ≠ &0 ∧ number_ideal_norm(field_ring(K), image(K.mul(x), «O»)) ≤ B ⇒ " +
			"        ∃y e:complex. y ∈ G ∧ e ∈ nf_units(K) ∧ x = e * y)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
			{Name: "R", Text: "restrict_ring(field_ring(K), «O»)"},
			{Name: "bounded", Text: "{I:set(complex) | " +
				"    ring_ideal(«R», I) ∧ I ≠ {K.zero} ∧ number_ideal_norm(field_ring(K), I) ≤ B}"},
			{Name: "principal", Text: "{I:set(complex) | " +
				"    I ∈ «bounded» ∧ (∃y:complex. y ∈ «O» ∧ image(K.mul(y), «O») = I)}"},
			{Name: "generator", Text: "λI:set(complex). εy:complex. y ∈ «O» ∧ image(K.mul(y), «O») = I"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], B *Expr[Nat], host Fact) {
		integers := a.TermAs[Set[Complex]]("«O»")
		principal := a.TermAs[Set[Set[Complex]]]("«principal»")
		generator := a.TermAs[Fun[Set[Complex], Complex]]("«generator»")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integersInField := a.Have(
			"𝒪 lies in K",
			"«O» ⊆ K.carrier",
			By(subring, comm_ring.SubringSubset, field.FieldRingDef))
		operations := a.Have(
			"K computes with ℂ's operations",
			"K.mul = complex_mul ∧ K.zero = &0 ∧ K.one = &1",
			By(host, number_field_places.HostOperations.At(K)))

		one := a.Have(
			"1 is an algebraic integer",
			"complex_of_real(&1) ∈ «O»",
			By(
				subring,
				operations,
				comm_ring.SubringOne.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(K)"), integers),
				field.FieldRingDef))
		finiteIdeals := a.Have(
			"the ideals of norm at most B are finitely many",
			"finite(«bounded»)",
			By(numberField, ideal_norm.BoundedNormIdealsFinite.Read(fieldK).At(B)))
		among := a.Have(
			"the principal ones are among them",
			"«principal» ⊆ «bounded»",
			BySets())
		finitePrincipal := a.Have(
			"so they are finitely many",
			"finite(«principal»)",
			By(
				finiteIdeals,
				among,
				finite_set.FiniteSubset.At(principal, a.TermAs[Set[Set[Complex]]]("«bounded»"))))
		generates := a.Have(
			"the chosen generator of a principal ideal generates it",
			"∀I:set(complex). I ∈ «principal» ⇒ «generator»(I) ∈ «O» ∧ image(K.mul(«generator»(I)), «O») = I",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("I")
				isPrincipal := b.Assume()
				witness := b.Have(
					"I has a generator",
					"∃y:complex. y ∈ «O» ∧ image(K.mul(y), «O») = I",
					BySets(isPrincipal))
				b.Show(
					"so the chosen element is one",
					By(witness))
			}))
		a.Take(a.TermAs[Set[Complex]]("image(«generator», «principal»)"))
		a.Show(
			"the generators of the principal ideals of norm at most B",
			Derive(func(b *Argument) {
				finiteGenerators := b.Have(
					"finitely many generators",
					"finite(image(«generator», «principal»))",
					By(finitePrincipal, finite_set.FiniteImage.At(generator, principal)))
				integral := b.Have(
					"each an algebraic integer",
					"image(«generator», «principal») ⊆ «O»",
					By(generates, set_image.ImageSubsetIff.At(generator, principal, integers)))
				associates := b.Have(
					"every x of bounded norm is a unit times the generator of x𝒪",
					Statement{
						Binders: "∀x:complex.",
						Hypotheses: []string{
							"x ∈ «O»",
							"x ≠ &0",
							"number_ideal_norm(field_ring(K), image(K.mul(x), «O»)) ≤ B",
						},
						Conclusion: "∃y e:complex. y ∈ image(«generator», «principal») ∧ e ∈ nf_units(K) ∧ x = e * y",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Complex]("x")
						parts := c.Conjuncts(
							c.Assume(),
							"x is an integer",
							"x is not zero",
							"x𝒪 has norm at most B")
						xInField := c.Have(
							"x lies in K",
							"x ∈ K.carrier",
							BySets(integersInField, parts[0]))
						xm := c.MemberOf[on.Any](x, xInField)
						inside := c.Have(
							"x𝒪 lies in 𝒪",
							"image(K.mul(x), «O») ⊆ «O»",
							BySets(subring, parts[0], comm_ring.SubringMul, field.FieldRingDef))
						submodule := c.Have(
							"x𝒪 is an 𝒪-submodule of K",
							"submodule(«R», regular_module(field_ring(K)), image(K.mul(x), «O»))",
							By(
								subring,
								fractional_ideal.SubringSubmodule.Read(fieldK).At(integers, integers),
								fractional_ideal.ScaleSubmodule.Read(fieldK).At(integers, integers, xm),
								set_order.SubsetRefl))
						ideal := c.Have(
							"so an ideal of 𝒪",
							"ring_ideal(«R», image(K.mul(x), «O»))",
							By(
								subring,
								submodule,
								inside,
								fractional_ideal.IntegralIdealFractional.Read(fieldK).At(
									integers,
									c.TermAs[Set[Complex]]("image(K.mul(x), «O»)"))))
						timesOne := c.Have(
							"x = x·1",
							"x = x * complex_of_real(&1)",
							ByArith())
						holdsX := c.Have(
							"x = x·1 lies in x𝒪",
							"x ∈ image(K.mul(x), «O»)",
							BySets(one, timesOne, operations))
						nonzeroIdeal := c.Have(
							"x𝒪 is not zero, as it holds x",
							"image(K.mul(x), «O») ≠ {K.zero}",
							BySets(holdsX, parts[1], operations))
						member := c.Have(
							"x𝒪 is a principal ideal of norm at most B",
							"image(K.mul(x), «O») ∈ «principal»",
							By(ideal, nonzeroIdeal, parts[0], parts[2]))
						y, yDef := c.LetAs[Complex]("y", "«generator»(image(K.mul(x), «O»))")
						generatorFacts := c.Have(
							"the chosen generator y of x𝒪 is an integer with y𝒪 = x𝒪",
							"y ∈ «O» ∧ image(K.mul(y), «O») = image(K.mul(x), «O»)",
							By(yDef, member, generates.At(c.TermAs[Set[Complex]]("image(K.mul(x), «O»)"))))
						chosen := c.Conjuncts(
							generatorFacts,
							"y is an integer",
							"y𝒪 = x𝒪")
						e, xMultiple := c.ObtainAs[Complex](
							"x ∈ y𝒪: x = y·e for an integer e",
							"∃e:complex. e ∈ «O» ∧ x = y * e",
							BySets(holdsX, chosen[1], operations))
						yTimesOne := c.Have(
							"y = y·1",
							"y = y * complex_of_real(&1)",
							ByArith())
						holdsY := c.Have(
							"y = y·1 lies in y𝒪",
							"y ∈ image(K.mul(y), «O»)",
							BySets(one, yTimesOne, operations))
						yInXO := c.Have(
							"so y lies in x𝒪",
							"y ∈ image(K.mul(x), «O»)",
							By(Normalized, holdsY, chosen[1]))
						_, yMultiple := c.ObtainAs[Complex](
							"y ∈ x𝒪: y = x·f for an integer f",
							"∃f:complex. f ∈ «O» ∧ y = x * f",
							BySets(yInXO, operations))
						xParts := c.Conjuncts(
							xMultiple,
							"e is an integer",
							"x = y·e")
						yParts := c.Conjuncts(
							yMultiple,
							"f is an integer",
							"y = x·f")
						inverse := c.Have(
							"x = x·f·e, and x ≠ 0, so e·f = 1",
							"e * f = complex_of_real(&1)",
							ByArith(parts[1], xParts[1], yParts[1]))
						ringUnit := c.Have(
							"e has the inverse f in 𝒪",
							"ring_unit(«R», e)",
							By(
								host,
								xParts[0],
								yParts[0],
								inverse,
								ring_ideal.RingUnitDef,
								module_record.RestrictRingDef,
								number_field_places.HostOperations,
								field.FieldRingDef))
						unit := c.Have(
							"so e is a unit of 𝒪",
							"e ∈ nf_units(K)",
							BySets(ringUnit, NfUnitsDef, number_field_places.NfIntegersDef))
						c.Take(y)
						c.Take(e)
						chosenOne := c.Have(
							"y is one of the chosen generators",
							"y ∈ image(«generator», «principal»)",
							By(
								yDef,
								member,
								set_image.FunInImage.At(
									generator,
									principal,
									c.TermAs[Set[Complex]]("image(K.mul(x), «O»)"))))
						commuted := c.Have(
							"x = e·y",
							"x = e * y",
							ByArith(xParts[1]))
						c.Show(
							"x is the unit e times the chosen generator y",
							By(chosenOne, unit, commuted))
					}))
				b.Show(
					"the three properties",
					By(finiteGenerators, integral, associates))
			}))
	}),
})}
