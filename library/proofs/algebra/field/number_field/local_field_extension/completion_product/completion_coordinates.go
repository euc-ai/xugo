// completion_coordinates.go — a basis of E over F read in the completions above P: the
// coordinates of a global element serve in every completion at once, the images of the
// basis span each completion over the lift of the completion at P, and every element of a
// completion has coordinates in the completion at P.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_trace_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/indexed_product_map"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// GlobalUniformizer — at a prime W of a number field E some element of E maps to a unit of
// order one of the completion: a global element of order one at W, whose order the
// completion map keeps.
var GlobalUniformizer = globalUniformizerThm{family.Add(registry.ProofEntry{
	Name: "GlobalUniformizer",
	Key:  "prop_2f7dca24d2499e0d",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀W:set(complex).",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, W)",
		},
		Conclusion: "∃t:complex. " +
			"    t ∈ E.carrier ∧ " +
			"    adic_map(E, W, t) ∈ field_units(adic_field(E, W)).carrier ∧ " +
			"    adic_order(E, W, adic_map(E, W, t)) = &1",
	}, func(a *Argument, E *Expr[FieldOps[Complex]], W *Expr[Set[Complex]], host, prime Fact) {
		t, uniformizer := a.ObtainAs[Complex](
			"choose a global element of order one at W",
			"∃t:complex. t ∈ E.carrier ∧ t ≠ E.zero ∧ nf_order(E, W, t) = &1",
			By(host, prime, local_fields.NumberFieldUniformizer.At(E, W)))
		L := a.TermAs[FieldOps[Complex]]("adic_field(E, W)")
		u := a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")
		order := a.TermAs[Fun[Complex, Int]]("adic_order(E, W)")
		model := a.Have(
			"the completion embedding is a ring map and preserves the uniformizer order",
			"field_on(E) ∧ "+
				"field_on(adic_field(E, W)) ∧ "+
				"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W)) ∧ "+
				"adic_order(E, W, adic_map(E, W, t)) = &1",
			By(
				GroupPremises(host, prime, uniformizer,
					local_fields.AdicNumberFieldValuation.At(E, W), local_fields.AdicModelChosen.At(E, W)),
				At(local_fields.AdicModelDef, E, W, L, order, u)))
		mapsUnits := a.Have(
			"the embedding carries global units to local units",
			"t ∈ field_units(E).carrier ∧ "+
				"group_homomorphism(field_units(E), field_units(adic_field(E, W)), adic_map(E, W))",
			BySets(model, uniformizer, At(ring_homomorphism.FieldHomomorphismUnits, E, L, u)))
		a.Take(t)
		a.Show(
			"the chosen global element maps to a local unit of order one",
			By(uniformizer, model, mapsUnits, group_homomorphism.MapIn))
	}),
})}

// CompletionMapCombination — the completion map of E at a prime W above P carries a combination
// Σ c(i)·b(i) with coefficients in F to the combination of the images of the b(i) with the lifted
// images of the c(i): it is a ring homomorphism, and on F it is the lift of the completion map of
// F.
var CompletionMapCombination = completionMapCombinationThm{family.Add(registry.ProofEntry{
	Name: "CompletionMapCombination",
	Key:  "prop_39594c356e17b085",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀b c:(num → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ F.carrier ∧ b(i) ∈ E.carrier",
		},
		Conclusion: "adic_map(E, " +
			"    W, " +
			"    module_sum(E.add, " +
			"        E.zero, " +
			"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"        λi:num. E.mul(c(i), b(i)))) = " +
			"module_sum(adic_field(E, W).add, " +
			"    adic_field(E, W).zero, " +
			"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"    λi:num. " +
			"        adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, c(i))), adic_map(E, W, b(i))))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			b, c *Arrow[Nat, Complex],
			extension, prime, above, terms Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}")
			ringE := a.Term("field_ring(E)")
			ringW := a.Term("field_ring(adic_field(E, W))")
			upperMap := a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")
			hosts := a.Have(
				"E is a number field containing F",
				"nf_host(E) ∧ F.carrier ⊆ E.carrier",
				By(extension, At(number_field_places.NfExtensionDef, F, E)),
			)
			upperPrime := a.Have(
				"W is a prime of E",
				"nf_prime(E, W)",
				BySets(above, At(number_field_places.NfFibreDef, F, E, P)),
			)
			embedding := a.Have(
				"the completion map of E at W is a ring homomorphism",
				"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
				By(
					upperPrime,
					hosts,
					At(local_fields.AdicModelChosen, E, W),
					At(
						local_fields.AdicModelDef,
						E,
						W,
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
						upperMap)),
			)
			liftOnF := a.Have(
				"on F the lift of the completion map of F is the completion map of E",
				"∀x:complex. x ∈ F.carrier ⇒ adic_lift(F, E, P, W, adic_map(F, P, x)) = adic_map(E, W, x)",
				By(extension, prime, above, At(local_field_extension.AdicLiftChosen, F, E, P, W)),
			)
			ringOperations := a.Have(
				"the field rings of E and of its completion carry the fields' operations",
				"field_ring(E).carrier = E.carrier ∧ "+
					"field_ring(E).mul = E.mul ∧ "+
					"field_ring(E).add = E.add ∧ "+
					"field_ring(E).zero = E.zero ∧ "+
					"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
					"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul ∧ "+
					"field_ring(adic_field(E, W)).add = adic_field(E, W).add ∧ "+
					"field_ring(adic_field(E, W)).zero = adic_field(E, W).zero",
				By(
					At(field.FieldRingDef.Inst[Complex](), E),
					At(field.FieldRingDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
					module_record.RingCarrierDef,
					module_record.RingMulDef,
					module_record.RingAddDef,
					module_record.RingZeroDef),
			)
			commutative := a.Have(
				"the ring of E is commutative",
				"comm_ring_on(field_ring(E))",
				By(
					embedding,
					At(
						ring_homomorphism.RingHomomorphism.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						ringE,
						ringW,
						upperMap)),
			)
			termwise := a.Have(
				"each term maps to the lifted coefficient times the image of b(i)",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)}",
					},
					Conclusion: "E.mul(c(i), b(i)) ∈ field_ring(E).carrier ∧ " +
						"adic_map(E, W, E.mul(c(i), b(i))) = " +
						"adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, c(i))), adic_map(E, W, b(i)))",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					index := d.Assume()
					factors := d.Have(
						"c(i) lies in F and in E, and b(i) in E",
						"c(i) ∈ F.carrier ∧ c(i) ∈ field_ring(E).carrier ∧ b(i) ∈ field_ring(E).carrier",
						BySets(index, hosts, terms),
					)
					product := d.Have(
						"the completion map is multiplicative",
						"adic_map(E, W, E.mul(c(i), b(i))) = "+
							"field_ring(adic_field(E, W)).mul(adic_map(E, W, c(i)), adic_map(E, W, b(i)))",
						By(
							factors,
							ringOperations,
							embedding,
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								ringE,
								ringW,
								upperMap,
								c.Apply(i),
								b.Apply(i))),
					)
					d.Show(
						"and on F the completion map of E is the lift of that of F",
						By(
							commutative,
							liftOnF,
							product,
							factors,
							ringOperations,
							At(comm_ring.MulIn.Inst[Complex](), ringE, c.Apply(i), b.Apply(i))),
					)
				}),
			)
			mappedSum := a.Have(
				"the completion map carries the sum to the sum of the images",
				"adic_map(E, "+
					"    W, "+
					"    module_sum(field_ring(E).add, "+
					"        field_ring(E).zero, "+
					"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"        λi:num. E.mul(c(i), b(i)))) = "+
					"module_sum(field_ring(adic_field(E, W)).add, "+
					"    field_ring(adic_field(E, W)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. adic_map(E, W, E.mul(c(i), b(i))))",
				By(
					termwise,
					embedding,
					At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")),
					At(
						ring_homomorphism.MapSum.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
						ringE,
						ringW,
						upperMap,
						indices,
						a.TermAs[Fun[Nat, Complex]]("λi:num. E.mul(c(i), b(i))"))),
			)
			sameTerms := a.Have(
				"the two sums agree term by term",
				"module_sum(field_ring(adic_field(E, W)).add, "+
					"    field_ring(adic_field(E, W)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. adic_map(E, W, E.mul(c(i), b(i)))) = "+
					"module_sum(field_ring(adic_field(E, W)).add, "+
					"    field_ring(adic_field(E, W)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. "+
					"        adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, c(i))), adic_map(E, W, b(i))))",
				By(
					termwise,
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
						a.TermAs[Op[Complex]]("field_ring(adic_field(E, W)).add"),
						a.TermAs[Complex]("field_ring(adic_field(E, W)).zero"),
						indices,
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, E.mul(c(i), b(i)))"),
						a.TermAs[Fun[Nat, Complex]](
							"λi:num. "+
								"    adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, c(i))), adic_map(E, W, b(i)))"))),
			)
			a.Show(
				"so the image of the combination is the lifted combination",
				By(mappedSum, sameTerms, ringOperations),
			)
		}),
})}

// GlobalElementCoordinates — the coordinates of a global element x in a basis b of E over F,
// mapped into the completion at P, are its coordinates in every completion above P: the
// completion map of E is a ring map, and on F it is the lift of the completion map of F.
var GlobalElementCoordinates = globalElementCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "GlobalElementCoordinates",
	Key:  "prop_aba0eb0d9db48936",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀b:(num → complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    b)",
			"x ∈ E.carrier",
		},
		Conclusion: "∃c:(num → complex). " +
			"    (∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ " +
			"    (∀W:set(complex). " +
			"        W ∈ nf_fibre(F, E, P) ⇒ " +
			"        adic_map(E, W, x) = " +
			"        module_sum(adic_field(E, W).add, " +
			"            adic_field(E, W).zero, " +
			"            {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"            λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, b(i)))))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			b *Arrow[Nat, Complex],
			x *Expr[Complex],
			extension, prime, basis, xIn Fact,
		) {
			hosts := a.Have(
				"F and E are number-field hosts with F inside E",
				"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
				By(extension, At(number_field_places.NfExtensionDef, F, E)),
			)
			scalars := a.Have(
				"E is a field and F a subfield of it",
				"field_on(E) ∧ subfield(E, F.carrier)",
				BySets(
					hosts,
					At(number_field_places.NfHostDef, F),
					At(number_field.NumberFieldFiniteOverRationals, F),
					At(number_field_places.NfHostDef, E),
					At(number_field.NumberFieldFiniteOverRationals, E),
					complex_field.FieldOn,
					At(
						field.SubfieldRestrict.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("E.carrier"),
						a.TermAs[Set[Complex]]("F.carrier")),
					At(
						field.SubfieldFieldOn.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						a.TermAs[Set[Complex]]("F.carrier"))),
			)
			d, dDef := a.LetAs[Fun[Nat, Complex]](
				"d",
				"λi:num. "+
					"    module_basis_coordinates(restrict_ring(field_ring(E), F.carrier), "+
					"        regular_module(field_ring(E)), "+
					"        {b(k):complex | k:num | k < extension_degree(E, F.carrier, E.carrier)}, "+
					"        x, "+
					"        b(i))")
			expansion := a.Have(
				"in the basis b, x has its coordinates d(i) in F",
				"(∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ d(i) ∈ F.carrier ∧ b(i) ∈ E.carrier) ∧ "+
					"module_sum(E.add, "+
					"    E.zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. E.mul(d(i), b(i))) = "+
					"x",
				By(
					dDef,
					scalars,
					basis,
					xIn,
					At(
						field_extension.SubfieldBasisExpansion.Inst[Complex](),
						E,
						a.TermAs[Set[Complex]]("F.carrier"),
						a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
						b,
						x)),
			)
			baseEmbedding := a.Have(
				"the completion map of F at P is a ring homomorphism",
				"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
				By(
					hosts,
					prime,
					At(local_fields.AdicModelChosen, F, P),
					At(
						local_fields.AdicModelDef,
						F,
						P,
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
			)
			coefficients := a.Have(
				"the coordinates map into the completion at P",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < extension_degree(E, F.carrier, E.carrier)",
					},
					Conclusion: "adic_map(F, P, d(i)) ∈ adic_field(F, P).carrier",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					index := c.Assume()
					c.Show(
						"a ring homomorphism maps F into its completion",
						By(
							index,
							expansion,
							baseEmbedding,
							At(
								ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(F)"),
								c.Term("field_ring(adic_field(F, P))"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"),
								c.Term("d(i)")),
							At(field.FieldRingDef.Inst[Complex](), F),
							At(field.FieldRingDef.Inst[Complex](), c.TermAs[FieldOps[Complex]]("adic_field(F, P)")),
							module_record.RingCarrierDef),
					)
				}),
			)
			everyCompletion := a.Have(
				"in each completion above P the image of x expands in the lifted coordinates",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "adic_map(E, W, x) = " +
						"module_sum(adic_field(E, W).add, " +
						"    adic_field(E, W).zero, " +
						"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
						"    λi:num. " +
						"        adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, d(i))), adic_map(E, W, b(i))))",
				},
				Derive(func(c *Argument) {
					W := c.FixAs[Set[Complex]]("W")
					above := c.Assume()
					c.Show(
						"the completion map carries the expansion of x to the expansion in the lifted coordinates",
						By(above, extension, prime, expansion, At(CompletionMapCombination, F, E, P, W, b, d)),
					)
				}),
			)
			a.Take(a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, d(i))"))
			a.Show(
				"the images of the coordinates of x serve in every completion",
				By(coefficients, everyCompletion),
			)
		}),
})}

// GlobalBasisSpansCompletion — the images of a basis of E over F span each completion above
// P over the lift of the completion at P: every global element maps into their span, and the
// completion has a basis of images of global elements, the residue representatives times the
// powers of a global uniformizer.
var GlobalBasisSpansCompletion = globalBasisSpansCompletionThm{family.Add(registry.ProofEntry{
	Name: "GlobalBasisSpansCompletion",
	Key:  "prop_8cb24ab39780b824",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    b)",
		},
		Conclusion: "«span» = adic_field(E, W).carrier",
		Abbrev: Abbrev{
			{Name: "span", Text: "module_span(«scalars», " +
				"    «regular», " +
				"    {adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)})"},
			{Name: "digitVector", Text: "λp:prod(num, num). " +
				"    adic_field(E, W).mul(adic_map(E, W, u(snd(p))), " +
				"        monoid_pow(adic_field(E, W).mul, adic_field(E, W).one, adic_map(E, W, t), fst(p)))"},
			{Name: "digitPairs", Text: "set_cross({j:num | j < nf_rel_e(F, E, P, W)}, " +
				"    {i:num | i < nf_rel_f(F, E, P, W)})"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			b *Arrow[Nat, Complex],
			extension, prime, above, basis Fact,
		) {
			hosts := a.Have(
				"F and E are number-field hosts with F inside E, and W is a prime of E",
				"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_prime(E, W)",
				BySets(
					extension,
					above,
					At(number_field_places.NfExtensionDef, F, E),
					At(number_field_places.NfFibreDef, F, E, P)),
			)
			embedding := a.Have(
				"the completion map of E at W is a ring homomorphism of fields",
				"field_on(E) ∧ "+
					"field_on(adic_field(E, W)) ∧ "+
					"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
				By(
					hosts,
					At(local_fields.AdicNumberFieldValuation, E, W),
					At(local_fields.AdicModelChosen, E, W),
					At(
						local_fields.AdicModelDef,
						E,
						W,
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"))),
			)
			completionDegree := a.Have(
				"the lift makes the completion at W a finite extension of the completion at P",
				"trace_base_map(adic_field(F, P), adic_field(E, W), adic_lift(F, E, P, W))",
				By(extension, prime, above, At(local_field_extension.CompletionDegree, F, E, P, W)),
			)
			baseSubfield := a.Have(
				"the lift of the completion at P is a subfield of the completion at W",
				"subfield(adic_field(E, W), adic_base(F, E, P, W))",
				By(
					completionDegree,
					At(
						separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					At(
						ring_homomorphism.ImageSubfield.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					At(local_field_extension.AdicBaseDef, F, E, P, W)),
			)
			regularOperations := a.Have(
				"the completion at W is a module over the lifted base, with the field's operations",
				"module_on(«scalars», «regular») ∧ "+
					"«scalars».carrier = adic_base(F, E, P, W) ∧ "+
					"«regular».carrier = adic_field(E, W).carrier ∧ "+
					"«regular».add = adic_field(E, W).add ∧ "+
					"«regular».zero = adic_field(E, W).zero ∧ "+
					"«regular».smul = adic_field(E, W).mul",
				By(
					baseSubfield,
					embedding,
					At(
						field_extension.SubfieldScalars.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")),
					At(
						module_record.RestrictRingDef.Inst[Complex](),
						a.Term("field_ring(adic_field(E, W))"),
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")),
					At(module_record.RegularModuleDef.Inst[Complex](), a.Term("field_ring(adic_field(E, W))")),
					At(field.FieldRingDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
					module_record.RingCarrierDef,
					module_record.RingAddDef,
					module_record.RingZeroDef,
					module_record.RingMulDef,
					module_record.ModCarrierDef,
					module_record.ModAddDef,
					module_record.ModZeroDef,
					module_record.ModSmulDef),
			)
			basisImages := a.Have(
				"the images of the basis vectors lie in the completion",
				"∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ adic_map(E, W, b(i)) ∈ «regular».carrier",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					index := c.Assume()
					c.Show(
						"a basis vector lies in E, which the completion map sends into the completion",
						By(
							index,
							embedding,
							basis,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("restrict_ring(field_ring(E), F.carrier)"),
								c.Term("regular_module(field_ring(E))"),
								c.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
								b,
								c.Term("i")),
							At(
								ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(E)"),
								c.Term("field_ring(adic_field(E, W))"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								c.Term("b(i)")),
							At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(E)")),
							At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(adic_field(E, W))")),
							At(field.FieldRingDef.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), c.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
							module_record.RingCarrierDef,
							module_record.ModCarrierDef),
					)
				}),
			)
			indexedImages := a.Have(
				"the images of the basis vectors are the image of the degree segment",
				"image(λi:num. adic_map(E, W, b(i)), {i:num | i < extension_degree(E, F.carrier, E.carrier)}) = "+
					"{adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}",
				BySets(),
			)
			globalImages := a.Have(
				"the image of a global element lies in the span of the images of b",
				"∀y:complex. y ∈ E.carrier ⇒ adic_map(E, W, y) ∈ «span»",
				Derive(func(c *Argument) {
					y := c.FixAs[Complex]("y")
					yIn := c.Assume()
					_, coordinates := c.UnpackAs[Fun[Nat, Complex]](
						GroupPremises(extension, prime, basis, yIn, At(GlobalElementCoordinates, F, E, P, b, y)),
						"d")
					lifted := c.Have(
						"the lifted coordinates of y lie in the lifted base",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)}",
							},
							Conclusion: "adic_lift(F, E, P, W, d(i)) ∈ adic_base(F, E, P, W)",
						},
						BySets(coordinates, At(local_field_extension.AdicBaseDef, F, E, P, W)),
					)
					combination := c.Have(
						"so the image of y is a combination of the images of b with coefficients in the lifted base",
						"∃e:(num → complex). "+
							"    (∀i:num. "+
							"        i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)} ⇒ "+
							"        e(i) ∈ «scalars».carrier) ∧ "+
							"    adic_map(E, W, y) = "+
							"    module_sum(«regular».add, "+
							"        «regular».zero, "+
							"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
							"        λi:num. «regular».smul(e(i), adic_map(E, W, b(i))))",
						Derive(func(e *Argument) {
							e.Take(e.TermAs[Fun[Nat, Complex]]("λi:num. adic_lift(F, E, P, W, d(i))"))
							e.Show(
								"take the lifted coordinates, which give the image of y at W",
								By(lifted, coordinates, above, regularOperations),
							)
						}),
					)
					inSpanOfImage := c.Have(
						"a combination of finitely many vectors lies in their span",
						"adic_map(E, W, y) ∈ "+
							"module_span(«scalars», "+
							"    «regular», "+
							"    image(λi:num. adic_map(E, W, b(i)), {i:num | i < extension_degree(E, F.carrier, E.carrier)}))",
						By(
							basisImages,
							combination,
							regularOperations,
							At(num_segment.FiniteBelowStrict, c.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")),
							At(
								module_dimension.FiniteFamilySpan.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Nat]()),
								c.Term("«scalars»"),
								c.Term("«regular»"),
								c.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}"),
								c.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, b(i))"),
								c.TermAs[Complex]("adic_map(E, W, y)"))),
					)
					c.Show(
						"the image of the degree segment is the set of the images of b",
						By(indexedImages, inSpanOfImage),
					)
				}),
			)
			_, uniformizer := a.UnpackAs[Complex](GroupPremises(hosts, At(GlobalUniformizer, E, W)), "t")
			_, residueBasis := a.UnpackAs[Fun[Nat, Complex]](
				GroupPremises(extension, prime, above, local_field_extension.AdicResidueBasis.At(F, E, P, W)),
				"u")
			regularCarrier := a.Have(
				"the regular module of the completion has its carrier, and restricting to it changes nothing",
				"«regular».carrier = adic_field(E, W).carrier ∧ "+
					"restrict_module(«regular», adic_field(E, W).carrier) = «regular»",
				By(
					At(module_record.RegularModuleDef.Inst[Complex](), a.Term("field_ring(adic_field(E, W))")),
					At(field.FieldRingDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
					module_record.RingCarrierDef,
					module_record.ModCarrierDef,
					At(
						module_record.RestrictModuleCarrier.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("«regular»"))),
			)
			digitBasis := a.Have(
				"the residue representatives times the powers of the uniformizer form a basis of the completion",
				"module_basis(«scalars», «regular», image(«digitVector», «digitPairs»))",
				By(
					residueBasis,
					regularCarrier,
					uniformizer,
					extension,
					prime,
					above,
					At(
						local_field_extension.AdicSeriesBasis,
						F,
						E,
						P,
						W,
						a.Term("u"),
						a.TermAs[Complex]("adic_map(E, W, t)")),
					At(field.FieldUnitsDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
					group.GroupCarrierDef),
			)
			digitsGlobal := a.Have(
				"each digit basis vector is the image of a global element",
				Statement{
					Binders: "∀p:prod(num, num).",
					Hypotheses: []string{
						"p ∈ «digitPairs»",
					},
					Conclusion: "E.mul(u(snd(p)), monoid_pow(E.mul, E.one, t, fst(p))) ∈ E.carrier ∧ " +
						"(«digitVector»)(p) = adic_map(E, W, E.mul(u(snd(p)), monoid_pow(E.mul, E.one, t, fst(p))))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Prod[Nat, Nat]]("p")
					pair := c.Assume()
					factors := c.Have(
						"the residue representative and the power of the uniformizer lie in E",
						"u(snd(p)) ∈ E.carrier ∧ monoid_pow(E.mul, E.one, t, fst(p)) ∈ E.carrier",
						BySets(
							pair,
							residueBasis,
							embedding,
							uniformizer,
							At(
								set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								c.TermAs[Set[Nat]]("{j:num | j < nf_rel_e(F, E, P, W)}"),
								c.TermAs[Set[Nat]]("{i:num | i < nf_rel_f(F, E, P, W)}"),
								c.Term("p")),
							At(integral_closure.RingOfIntegersDef.Inst[Complex](), c.Term("field_ring(E)")),
							At(ring.PowIn.Inst[Complex](), c.Term("field_ring(E)"), c.Term("t"), c.Term("fst(p)")),
							At(field.RingOn.Inst[Complex](), E),
							At(comm_ring.RingOn.Inst[Complex](), c.Term("field_ring(E)")),
							At(field.FieldRingDef.Inst[Complex](), E),
							module_record.RingCarrierDef,
							module_record.RingMulDef,
							module_record.RingOneDef),
					)
					c.Show(
						"the completion map is multiplicative and keeps powers",
						By(
							factors,
							embedding,
							uniformizer,
							At(
								ring_homomorphism.RingMapPower.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(E)"),
								c.Term("field_ring(adic_field(E, W))"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								c.Term("fst(p)"),
								c.Term("t")),
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(E)"),
								c.Term("field_ring(adic_field(E, W))"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								c.Term("u(snd(p))"),
								c.Term("monoid_pow(E.mul, E.one, t, fst(p))")),
							At(
								comm_ring.MulIn.Inst[Complex](),
								c.Term("field_ring(E)"),
								c.Term("u(snd(p))"),
								c.Term("monoid_pow(E.mul, E.one, t, fst(p))")),
							At(field.RingOn.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), c.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
							module_record.RingCarrierDef),
					)
				}),
			)
			digitsInSpan := a.Have(
				"so each digit basis vector lies in the span of the images of b",
				"∀p:prod(num, num). p ∈ «digitPairs» ⇒ «digitVector»(p) ∈ «span»",
				Derive(func(c *Argument) {
					p := c.FixAs[Prod[Nat, Nat]]("p")
					pair := c.Assume()
					c.Show(
						"it is the image of a global element",
						By(
							globalImages.At(c.TermAs[Complex]("E.mul(u(snd(p)), monoid_pow(E.mul, E.one, t, fst(p)))")),
							digitsGlobal.At(p),
							pair),
					)
				}),
			)
			digitImage := a.Have(
				"the digit basis lies in the span of the images of b",
				"image(«digitVector», «digitPairs») ⊆ «span»",
				By(
					digitsInSpan,
					At(
						set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Complex]()),
						a.TermAs[Fun[Prod[Nat, Nat], Complex]]("«digitVector»"),
						a.TermAs[Set[Prod[Nat, Nat]]]("«digitPairs»"),
						a.TermAs[Set[Complex]]("«span»"))),
			)
			spanSubmodule := a.Have(
				"the span of the images of b is a submodule of the completion",
				"submodule(«scalars», «regular», «span»)",
				BySets(
					basisImages,
					regularOperations,
					At(
						submodule.SpanSubmodule.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("«scalars»"),
						a.Term("«regular»"),
						a.TermAs[Set[Complex]](
							"{adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}"))),
			)
			digitSpanInSpan := a.Have(
				"the span of the digit basis lies in the span of the images of b",
				"module_span(«scalars», «regular», image(«digitVector», «digitPairs»)) ⊆ «span»",
				By(
					digitImage,
					spanSubmodule,
					At(
						submodule.SpanLeast.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("«scalars»"),
						a.Term("«regular»"),
						a.TermAs[Set[Complex]]("image(«digitVector», «digitPairs»)"),
						a.TermAs[Set[Complex]]("«span»"))),
			)
			completionInSpan := a.Have(
				"the digit basis spans the completion, so the completion lies in the span of the images of b",
				"adic_field(E, W).carrier ⊆ «span»",
				By(
					digitSpanInSpan,
					regularCarrier,
					digitBasis,
					At(
						linear_independence.ModuleBasisDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("«scalars»"),
						a.Term("«regular»"),
						a.TermAs[Set[Complex]]("image(«digitVector», «digitPairs»)"))),
			)
			a.Show(
				"a submodule of the completion that contains it is the completion",
				By(
					completionInSpan,
					regularCarrier,
					spanSubmodule,
					At(
						submodule.SubmoduleSubset.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("«scalars»"),
						a.Term("«regular»"),
						a.TermAs[Set[Complex]]("«span»")),
					At(
						set_order.SubsetAntisym.Inst[Complex](),
						a.TermAs[Set[Complex]]("«span»"),
						a.TermAs[Set[Complex]]("adic_field(E, W).carrier"))),
			)
		}),
})}

// CompletionCoordinates — every element of the completion at W has coordinates in the
// completion at P with respect to a basis b of E over F: the images of b span the completion
// over the lifted base, and each coefficient is the lift of one element of the completion
// at P.
var CompletionCoordinates = completionCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "CompletionCoordinates",
	Key:  "prop_fe2b966972a5f440",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀b:(num → complex). ∀y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    b)",
			"y ∈ adic_field(E, W).carrier",
		},
		Conclusion: "∃c:(num → complex). " +
			"    (∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ " +
			"    y = " +
			"    module_sum(adic_field(E, W).add, " +
			"        adic_field(E, W).zero, " +
			"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"        λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, b(i))))",
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P, W *Expr[Set[Complex]],
			b *Arrow[Nat, Complex],
			y *Expr[Complex],
			given Fact,
		) {
			adicFieldData := a.Have(
				"the upper completion is a field over the image of the lower completion",
				"field_on(adic_field(F, P)) ∧ "+
					"field_on(adic_field(E, W)) ∧ "+
					"subfield(adic_field(E, W), adic_base(F, E, P, W)) ∧ "+
					"ring_homomorphism(field_ring(adic_field(F, P)), "+
					"    field_ring(adic_field(E, W)), "+
					"    adic_lift(F, E, P, W))",
				By(
					given,
					At(local_field_extension.CompletionDegree, F, E, P, W),
					At(
						separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					At(
						ring_homomorphism.ImageSubfield.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")),
					At(local_field_extension.AdicBaseDef, F, E, P, W)),
			)
			spanningImages := a.Have(
				"the images of the global basis span the upper completion over the lift",
				"module_span(restrict_ring(field_ring(adic_field(E, W)), adic_base(F, E, P, W)), "+
					"    regular_module(field_ring(adic_field(E, W))), "+
					"    {adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}) = "+
					"adic_field(E, W).carrier",
				By(given, At(GlobalBasisSpansCompletion, F, E, P, W, b)),
			)
			indexedImage := a.Have(
				"the images of the basis vectors are indexed by the degree segment",
				"image(λi:num. adic_map(E, W, b(i)), {i:num | i < extension_degree(E, F.carrier, E.carrier)}) = "+
					"{adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}",
				BySets(),
			)
			regularModuleData := a.Have(
				"the upper completion has its regular module operations over the lift",
				"module_on(restrict_ring(field_ring(adic_field(E, W)), adic_base(F, E, P, W)), "+
					"    regular_module(field_ring(adic_field(E, W)))) ∧ "+
					"restrict_ring(field_ring(adic_field(E, W)), adic_base(F, E, P, W)).carrier = "+
					"adic_base(F, E, P, W) ∧ "+
					"regular_module(field_ring(adic_field(E, W))).carrier = adic_field(E, W).carrier ∧ "+
					"regular_module(field_ring(adic_field(E, W))).add = adic_field(E, W).add ∧ "+
					"regular_module(field_ring(adic_field(E, W))).zero = adic_field(E, W).zero ∧ "+
					"regular_module(field_ring(adic_field(E, W))).smul = adic_field(E, W).mul",
				By(
					adicFieldData,
					At(
						field_extension.SubfieldScalars.Inst[Complex](),
						a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")),
					At(
						module_record.RestrictRingDef.Inst[Complex](),
						a.Term("field_ring(adic_field(E, W))"),
						a.TermAs[Set[Complex]]("adic_base(F, E, P, W)")),
					At(module_record.RegularModuleDef.Inst[Complex](), a.Term("field_ring(adic_field(E, W))")),
					At(field.FieldRingDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
					module_record.RingCarrierDef,
					module_record.RingAddDef,
					module_record.RingZeroDef,
					module_record.RingMulDef,
					module_record.ModCarrierDef,
					module_record.ModAddDef,
					module_record.ModZeroDef,
					module_record.ModSmulDef),
			)
			indexedImageContained := a.Have(
				"every image of a basis vector belongs to the upper completion",
				"image(λi:num. adic_map(E, W, b(i)), {i:num | i < extension_degree(E, F.carrier, E.carrier)}) ⊆ "+
					"regular_module(field_ring(adic_field(E, W))).carrier",
				By(
					indexedImage,
					spanningImages,
					regularModuleData,
					At(
						submodule.SubsetSpan.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(adic_field(E, W)), adic_base(F, E, P, W))"),
						a.Term("regular_module(field_ring(adic_field(E, W)))"),
						a.TermAs[Set[Complex]](
							"{adic_map(E, W, b(i)):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}"))),
			)
			indexedImageElements := a.Have(
				"each basis image is in the upper module carrier",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)}",
					},
					Conclusion: "adic_map(E, W, b(i)) ∈ regular_module(field_ring(adic_field(E, W))).carrier",
				},
				By(
					indexedImageContained,
					At(
						set_image.ImageSubsetIff.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Complex]()),
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, b(i))"),
						a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}"),
						a.TermAs[Set[Complex]]("regular_module(field_ring(adic_field(E, W))).carrier"))),
			)
			_, coefficients := a.ObtainAs[Fun[Nat, Complex]](
				"expand y in the images of the basis with coefficients in the lifted base",
				"∃d:(num → complex). "+
					"    (∀i:num. "+
					"        i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)} ⇒ "+
					"        d(i) ∈ adic_base(F, E, P, W)) ∧ "+
					"    y = "+
					"    module_sum(adic_field(E, W).add, "+
					"        adic_field(E, W).zero, "+
					"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"        λi:num. adic_field(E, W).mul(d(i), adic_map(E, W, b(i))))",
				By(
					indexedImageElements,
					indexedImage,
					spanningImages,
					indexedImageContained,
					given,
					regularModuleData,
					At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")),
					At(
						module_dimension.FiniteFamilySpan.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Nat]()),
						a.Term("restrict_ring(field_ring(adic_field(E, W)), adic_base(F, E, P, W))"),
						a.Term("regular_module(field_ring(adic_field(E, W)))"),
						a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}"),
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(E, W, b(i))"),
						y)),
				Named("d"),
			)
			liftedCoefficients := a.Have(
				"the chosen inverse lifts each coefficient to the lower completion",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {j:num | j < extension_degree(E, F.carrier, E.carrier)}",
					},
					Conclusion: "inverse_on(adic_field(F, P).carrier, adic_lift(F, E, P, W), d(i)) ∈ " +
						"adic_field(F, P).carrier ∧ " +
						"adic_lift(F, E, P, W, inverse_on(adic_field(F, P).carrier, adic_lift(F, E, P, W), d(i))) = d(i)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					index := c.Assume()
					base := c.TermAs[Set[Complex]]("adic_field(F, P).carrier")
					lift := c.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)")
					d := c.TermAs[Complex]("d(i)")
					c.Show(
						"the inverse on the lower carrier maps back to the chosen image coefficient",
						By(
							index,
							coefficients,
							local_field_extension.AdicBaseDef.At(F, E, P, W),
							At(functions.InverseOnIn, base, lift, d),
							At(functions.InverseOnRight, base, lift, d)))
				}))
			add := a.TermAs[Fun2[Complex, Complex, Complex]]("adic_field(E, W).add")
			zero := a.TermAs[Complex]("adic_field(E, W).zero")
			segment := a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}")
			coefficientTerms := a.TermAs[Fun[Nat, Complex]](
				"λi:num. adic_field(E, W).mul(d(i), adic_map(E, W, b(i)))")
			liftTerms := a.TermAs[Fun[Nat, Complex]](
				"λi:num. " +
					"    adic_field(E, W).mul(adic_lift(F, " +
					"            E, " +
					"            P, " +
					"            W, " +
					"            inverse_on(adic_field(F, P).carrier, adic_lift(F, E, P, W), d(i))), " +
					"        adic_map(E, W, b(i)))")
			equalSums := a.Have(
				"each summand is unchanged when its coefficient is lifted back up",
				"module_sum(adic_field(E, W).add, "+
					"    adic_field(E, W).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. adic_field(E, W).mul(d(i), adic_map(E, W, b(i)))) = "+
					"module_sum(adic_field(E, W).add, "+
					"    adic_field(E, W).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. "+
					"        adic_field(E, W).mul(adic_lift(F, "+
					"                E, "+
					"                P, "+
					"                W, "+
					"                inverse_on(adic_field(F, P).carrier, adic_lift(F, E, P, W), d(i))), "+
					"            adic_map(E, W, b(i))))",
				By(
					liftedCoefficients,
					At(finite_sum.ModuleSumCongruence, add, zero, segment, coefficientTerms, liftTerms)))
			a.Take(a.TermAs[Fun[Nat, Complex]](
				"λi:num. inverse_on(adic_field(F, P).carrier, adic_lift(F, E, P, W), d(i))"))
			a.Show(
				"the chosen preimages form the requested expansion",
				BySets(liftedCoefficients, equalSums, coefficients))
		}),
})}

// SimultaneousCompletionCoordinates — for a basis b of E over F, every tuple of elements of the
// completions above P has one family of coordinates in the completion at P that gives each
// entry of the tuple: the span of the padded images of b in the product of the completions
// is closed under the coordinatewise operations, projects onto every completion and separates
// any two primes, so it holds every tuple, and the span of finitely many vectors consists of
// their combinations.
var SimultaneousCompletionCoordinates = simultaneousCompletionCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "SimultaneousCompletionCoordinates",
	Key:  "prop_1be59104e68be5fd",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀b:(num → complex). " +
			"∀y:(set(complex) → complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    b)",
			"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ y(W) ∈ adic_field(E, W).carrier",
		},
		Conclusion: "∃c:(num → complex). " +
			"    (∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ c(i) ∈ adic_field(F, P).carrier) ∧ " +
			"    (∀W:set(complex). " +
			"        W ∈ nf_fibre(F, E, P) ⇒ " +
			"        y(W) = " +
			"        module_sum(adic_field(E, W).add, " +
			"            adic_field(E, W).zero, " +
			"            {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
			"            λi:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(i)), adic_map(E, W, b(i)))))",
		Abbrev: Abbrev{
			{Name: "upperFactors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «upperFactors»)"},
			{Name: "paddedVectors", Text: "λk:num. " +
				"    override_on(nf_fibre(F, E, P), " +
				"        λW:set(complex). adic_map(E, W, b(k)), " +
				"        λW:set(complex). («upperFactors»)(W).zero)"},
			{Name: "basisSpan", Text: "module_span(field_ring(adic_field(F, P)), " +
				"    «product», " +
				"    image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)}))"},
			{Name: "multiplication", Text: "λu:(set(complex) → complex). " +
				"    indexed_module_map(nf_fibre(F, E, P), " +
				"        «upperFactors», " +
				"        λW:set(complex). (λW:set(complex). field_ring(adic_field(E, W)))(W).mul(u(W)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A relation between the completions at two distinct primes above P that contains the
			// pairs of lifts and of global images and is closed under the field operations relates
			// zero to something nonzero: otherwise it is the graph of an isomorphism compatible with
			// both embeddings, and the two primes would be equal.
			pairSeparator := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P V W:set(complex). ∀S:set(prod(complex, complex)).",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"V ∈ nf_fibre(F, E, P)",
					"W ∈ nf_fibre(F, E, P)",
					"V ≠ W",
					"image(λp:prod(complex, complex). fst(p), S) = adic_field(E, V).carrier",
					"image(λp:prod(complex, complex). snd(p), S) = adic_field(E, W).carrier",
					"(adic_field(E, V).one, adic_field(E, W).one) ∈ S",
					"∀p q:prod(complex, complex). " +
						"    p ∈ S ∧ q ∈ S ⇒ " +
						"    (adic_field(E, V).add(fst(p), fst(q)), adic_field(E, W).add(snd(p), snd(q))) ∈ S ∧ " +
						"    (adic_field(E, V).sub(fst(p), fst(q)), adic_field(E, W).sub(snd(p), snd(q))) ∈ S ∧ " +
						"    (adic_field(E, V).mul(fst(p), fst(q)), adic_field(E, W).mul(snd(p), snd(q))) ∈ S",
					"∀a:complex. " +
						"    a ∈ adic_field(F, P).carrier ⇒ (adic_lift(F, E, P, V, a), adic_lift(F, E, P, W, a)) ∈ S",
					"∀x:complex. x ∈ E.carrier ⇒ (adic_map(E, V, x), adic_map(E, W, x)) ∈ S",
				},
				Conclusion: "∃p:prod(complex, complex). " +
					"    p ∈ S ∧ fst(p) = adic_field(E, V).zero ∧ snd(p) ≠ adic_field(E, W).zero",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, V, W *Expr[Set[Complex]],
					S *Expr[Set[Prod[Complex, Complex]]],
					extension, prime, vAbove, wAbove, distinct, ontoV, ontoW, unitPair, closed, liftPairs, globalPairs Fact,
				) {
					fields := a.Have(
						"the completions at V and at W are fields",
						"field_on(adic_field(E, V)) ∧ field_on(adic_field(E, W))",
						By(
							extension,
							prime,
							vAbove,
							wAbove,
							At(local_field_extension.CompletionDegree, F, E, P, V),
							At(
								separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
								a.TermAs[FieldOps[Complex]]("adic_field(E, V)"),
								a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, V)")),
							At(local_field_extension.CompletionDegree, F, E, P, W),
							At(
								separable_trace_norm.TraceBaseMapDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
								a.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
								a.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"))),
					)
					onlyZeroToZero := a.Have(
						"if S relates zero only to zero, then V = W",
						Statement{
							Hypotheses: []string{
								"∀p:prod(complex, complex). " +
									"    p ∈ S ∧ fst(p) = adic_field(E, V).zero ⇒ snd(p) = adic_field(E, W).zero",
							},
							Conclusion: "V = W",
						},
						Derive(func(b *Argument) {
							zeroPairs := b.Assume()
							h, isomorphism := b.ObtainAs[Fun[Complex, Complex]](
								"then S is the graph of an isomorphism h of the two completions",
								"∃h:(complex → complex). "+
									"    ring_isomorphism(field_ring(adic_field(E, V)), field_ring(adic_field(E, W)), h) ∧ "+
									"    (∀p:prod(complex, complex). p ∈ S ⇒ h(fst(p)) = snd(p))",
								By(
									zeroPairs,
									fields,
									ontoV,
									ontoW,
									unitPair,
									closed,
									At(
										separable_trace_norm.RelationGraphIsomorphism,
										b.TermAs[FieldOps[Complex]]("adic_field(E, V)"),
										b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
										S)),
								Named("h"),
							)
							graph := b.Conjuncts(
								isomorphism,
								"h is an isomorphism",
								"S is the graph of h")[1]
							onLifts := b.Have(
								"h carries the lift at V to the lift at W",
								"∀a:complex. a ∈ adic_field(F, P).carrier ⇒ h(adic_lift(F, E, P, V, a)) = adic_lift(F, E, P, W, a)",
								Derive(func(c *Argument) {
									c.FixAs[Complex]("a")
									inBase := c.Assume()
									related := c.Have(
										"the two lifts of a are related",
										"(adic_lift(F, E, P, V, a), adic_lift(F, E, P, W, a)) ∈ S",
										By(inBase, liftPairs),
									)
									c.Show(
										"h reads the pair off its graph",
										By(
											graph.At(c.TermAs[Prod[Complex, Complex]]("(adic_lift(F, E, P, V, a), adic_lift(F, E, P, W, a))")),
											related,
											At(
												pairs.Fst.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
												c.TermAs[Complex]("adic_lift(F, E, P, V, a)"),
												c.TermAs[Complex]("adic_lift(F, E, P, W, a)")),
											At(
												pairs.Snd.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
												c.TermAs[Complex]("adic_lift(F, E, P, V, a)"),
												c.TermAs[Complex]("adic_lift(F, E, P, W, a)"))),
									)
								}),
							)
							onGlobal := b.Have(
								"h carries the image of a global element at V to its image at W",
								"∀x:complex. x ∈ E.carrier ⇒ h(adic_map(E, V, x)) = adic_map(E, W, x)",
								Derive(func(c *Argument) {
									c.FixAs[Complex]("x")
									inE := c.Assume()
									related := c.Have(
										"the two images of x are related",
										"(adic_map(E, V, x), adic_map(E, W, x)) ∈ S",
										By(inE, globalPairs),
									)
									c.Show(
										"h reads the pair off its graph",
										By(
											graph.At(c.TermAs[Prod[Complex, Complex]]("(adic_map(E, V, x), adic_map(E, W, x))")),
											related,
											At(
												pairs.Fst.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
												c.TermAs[Complex]("adic_map(E, V, x)"),
												c.TermAs[Complex]("adic_map(E, W, x)")),
											At(
												pairs.Snd.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
												c.TermAs[Complex]("adic_map(E, V, x)"),
												c.TermAs[Complex]("adic_map(E, W, x)"))),
									)
								}),
							)
							b.Show(
								"completions identified compatibly with both embeddings belong to one prime",
								By(
									onGlobal,
									onLifts,
									extension,
									prime,
									vAbove,
									wAbove,
									isomorphism,
									At(CompatibleCompletionsSamePrime, F, E, P, V, W, h)),
							)
						}),
					)
					a.Show(
						"V ≠ W, so some pair of S has first coordinate zero and second coordinate nonzero",
						By(onlyZeroToZero, distinct),
					)
				})

			// A set of tuples over the primes above P with the same closure properties has a tuple
			// that vanishes at V and not at W: the pairs (y(V), y(W)) form such a relation.
			tupleSeparator := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P V W:set(complex). ∀S:set(set(complex) → complex).",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"V ∈ nf_fibre(F, E, P)",
					"W ∈ nf_fibre(F, E, P)",
					"V ≠ W",
					"∀y:(set(complex) → complex). ∀i:set(complex). " +
						"    y ∈ S ∧ i ∈ nf_fibre(F, E, P) ⇒ y(i) ∈ adic_field(E, i).carrier",
					"∀i:set(complex). ∀a:complex. " +
						"    i ∈ nf_fibre(F, E, P) ∧ a ∈ adic_field(E, i).carrier ⇒ " +
						"    ∃y:(set(complex) → complex). y ∈ S ∧ y(i) = a",
					"∃y:(set(complex) → complex). " +
						"    y ∈ S ∧ (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_field(E, i).one)",
					"∀y z:(set(complex) → complex). " +
						"    y ∈ S ∧ z ∈ S ⇒ " +
						"    ∃v:(set(complex) → complex). " +
						"        v ∈ S ∧ " +
						"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).add(y(i), z(i)))",
					"∀y z:(set(complex) → complex). " +
						"    y ∈ S ∧ z ∈ S ⇒ " +
						"    ∃v:(set(complex) → complex). " +
						"        v ∈ S ∧ " +
						"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).sub(y(i), z(i)))",
					"∀y z:(set(complex) → complex). " +
						"    y ∈ S ∧ z ∈ S ⇒ " +
						"    ∃v:(set(complex) → complex). " +
						"        v ∈ S ∧ " +
						"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).mul(y(i), z(i)))",
					"∀a:complex. " +
						"    a ∈ adic_field(F, P).carrier ⇒ " +
						"    ∃y:(set(complex) → complex). " +
						"        y ∈ S ∧ (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_lift(F, E, P, i, a))",
					"∀a:complex. " +
						"    a ∈ E.carrier ⇒ " +
						"    ∃y:(set(complex) → complex). " +
						"        y ∈ S ∧ (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_map(E, i, a))",
				},
				Conclusion: "∃y:(set(complex) → complex). " +
					"    y ∈ S ∧ y(V) = adic_field(E, V).zero ∧ y(W) ≠ adic_field(E, W).zero",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P, V, W *Expr[Set[Complex]],
					S *Expr[Set[Fun[Set[Complex], Complex]]],
					extension, prime, vAbove, wAbove, distinct, values, onto, unit, sums, differences, products, lifts,
					globals Fact,
				) {
					D, dDef := a.LetAs[Set[Prod[Complex, Complex]]](
						"D", "image(λy:(set(complex) → complex). (y(V), y(W)), S)")
					projections := a.Have(
						"the pairs (y(V), y(W)) project onto both completions",
						"image(λp:prod(complex, complex). fst(p), D) = adic_field(E, V).carrier ∧ "+
							"image(λp:prod(complex, complex). snd(p), D) = adic_field(E, W).carrier",
						BySets(onto, values, dDef, vAbove, wAbove, pairs.Fst, pairs.Snd),
					)
					closedPairs := a.Have(
						"the pairs are closed under sums, differences and products",
						Statement{
							Binders: "∀p q:prod(complex, complex).",
							Hypotheses: []string{
								"p ∈ D",
								"q ∈ D",
							},
							Conclusion: "(adic_field(E, V).add(fst(p), fst(q)), adic_field(E, W).add(snd(p), snd(q))) ∈ D ∧ " +
								"(adic_field(E, V).sub(fst(p), fst(q)), adic_field(E, W).sub(snd(p), snd(q))) ∈ D ∧ " +
								"(adic_field(E, V).mul(fst(p), fst(q)), adic_field(E, W).mul(snd(p), snd(q))) ∈ D",
						},
						Derive(func(b *Argument) {
							b.FixAs[Prod[Complex, Complex]]("p")
							b.FixAs[Prod[Complex, Complex]]("q")
							both := b.Assume()
							y, fromY := b.ObtainAs[Fun[Set[Complex], Complex]](
								"p is the pair of a tuple y of S",
								"∃y:(set(complex) → complex). y ∈ S ∧ p = (y(V), y(W))",
								BySets(dDef, both),
								Named("y"),
							)
							z, fromZ := b.ObtainAs[Fun[Set[Complex], Complex]](
								"q is the pair of a tuple z of S",
								"∃z:(set(complex) → complex). z ∈ S ∧ q = (z(V), z(W))",
								BySets(dDef, both),
								Named("z"),
							)
							sum := b.Have(
								"the sum of p and q is the pair of a sum in S",
								"(adic_field(E, V).add(fst(p), fst(q)), adic_field(E, W).add(snd(p), snd(q))) ∈ D",
								BySets(sums.At(y, z), dDef, vAbove, wAbove, fromY, fromZ, pairs.Fst, pairs.Snd),
							)
							difference := b.Have(
								"their difference is the pair of a difference in S",
								"(adic_field(E, V).sub(fst(p), fst(q)), adic_field(E, W).sub(snd(p), snd(q))) ∈ D",
								BySets(differences.At(y, z), dDef, vAbove, wAbove, fromY, fromZ, pairs.Fst, pairs.Snd),
							)
							product := b.Have(
								"their product is the pair of a product in S",
								"(adic_field(E, V).mul(fst(p), fst(q)), adic_field(E, W).mul(snd(p), snd(q))) ∈ D",
								BySets(products.At(y, z), dDef, vAbove, wAbove, fromY, fromZ, pairs.Fst, pairs.Snd),
							)
							b.Show(
								"all three are pairs of tuples of S",
								By(sum, product, difference))
						}),
					)
					unitPair := a.Have(
						"(1, 1) is the pair of the unit tuple",
						"(adic_field(E, V).one, adic_field(E, W).one) ∈ D",
						BySets(unit, dDef, vAbove, wAbove),
					)
					liftPairs := a.Have(
						"the two lifts of an element of the completion at P form a pair",
						Statement{
							Binders: "∀a:complex.",
							Hypotheses: []string{
								"a ∈ adic_field(F, P).carrier",
							},
							Conclusion: "(adic_lift(F, E, P, V, a), adic_lift(F, E, P, W, a)) ∈ D",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("a")
							inBase := b.Assume()
							b.Show(
								"it is the pair of the tuple of lifts",
								BySets(lifts.At(x), dDef, inBase, vAbove, wAbove))
						}),
					)
					globalPairs := a.Have(
						"the two images of a global element form a pair",
						"∀a:complex. a ∈ E.carrier ⇒ (adic_map(E, V, a), adic_map(E, W, a)) ∈ D",
						Derive(func(b *Argument) {
							x := b.FixAs[Complex]("a")
							inE := b.Assume()
							b.Show(
								"it is the pair of the tuple of images",
								BySets(globals.At(x), dDef, inE, vAbove, wAbove))
						}),
					)
					separating := a.Have(
						"so some pair is zero at V and nonzero at W",
						"∃p:prod(complex, complex). "+
							"    p ∈ D ∧ fst(p) = adic_field(E, V).zero ∧ snd(p) ≠ adic_field(E, W).zero",
						By(
							distinct,
							globalPairs,
							liftPairs,
							closedPairs,
							extension,
							prime,
							vAbove,
							wAbove,
							unitPair,
							projections,
							At(pairSeparator, F, E, P, V, W, D)),
					)
					a.Show(
						"that pair comes from a tuple of S",
						BySets(separating, dDef, pairs.Fst, pairs.Snd),
					)
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				F, E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				b *Arrow[Nat, Complex],
				y *Arrow[Set[Complex], Complex],
				extension, prime, basis, tupleIn Fact,
			) {
				hosts := a.Have(
					"F and E are number-field hosts with F inside E",
					"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
					By(extension, At(number_field_places.NfExtensionDef, F, E)),
				)
				lowerField := a.Have(
					"the completion at P is a field, the scalars of the product",
					"field_on(adic_field(F, P)) ∧ comm_ring_on(field_ring(adic_field(F, P)))",
					By(
						prime,
						hosts,
						At(local_fields.AdicModelChosen, F, P),
						At(
							local_fields.AdicModelDef,
							F,
							P,
							a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
							a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
							a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")),
						At(field.RingOn.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(F, P)"))),
				)
				completionMaps := a.Have(
					"at each prime above P the completion is a field reached by the lift and the completion map",
					Statement{
						Binders: "∀W:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "field_on(adic_field(E, W)) ∧ " +
							"ring_homomorphism(field_ring(adic_field(F, P)), " +
							"    (λW:set(complex). field_ring(adic_field(E, W)))(W), " +
							"    (λW:set(complex). adic_lift(F, E, P, W))(W)) ∧ " +
							"ring_homomorphism(field_ring(E), " +
							"    (λW:set(complex). field_ring(adic_field(E, W)))(W), " +
							"    adic_map(E, W))",
					},
					Derive(func(c *Argument) {
						W := c.FixAs[Set[Complex]]("W")
						above := c.Assume()
						upperPrime := c.Have(
							"W is a prime of E",
							"nf_prime(E, W)",
							BySets(above, At(number_field_places.NfFibreDef, F, E, P)),
						)
						c.Show(
							"the chosen completion at W and the chosen lift",
							By(
								extension,
								upperPrime,
								prime,
								above,
								hosts,
								At(local_fields.AdicModelChosen, E, W),
								At(
									local_fields.AdicModelDef,
									E,
									W,
									c.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
									c.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
									c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")),
								At(local_field_extension.AdicLiftChosen, F, E, P, W)),
						)
					}),
				)
				scalarLifts := a.Have(
					"the lift is a ring map from the completion at P into each factor",
					Statement{
						Binders: "∀W:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "ring_homomorphism(field_ring(adic_field(F, P)), " +
							"    (λW:set(complex). field_ring(adic_field(E, W)))(W), " +
							"    (λW:set(complex). adic_lift(F, E, P, W))(W))",
					},
					By(completionMaps),
				)
				productCarrier := a.Have(
					"the product consists of the tuples on the fibre with entries in the factors",
					"«product».carrier = "+
						"indexed_functions(nf_fibre(F, E, P), "+
						"    λW:set(complex). («upperFactors»)(W).zero, "+
						"    λW:set(complex). («upperFactors»)(W).carrier)",
					By(
						At(
							function_module.IndexedProductModuleDef.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindI[Set[Complex]]()),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
							a.Term("«upperFactors»")),
						module_record.ModCarrierDef),
				)
				factorOperations := a.Have(
					"each factor is its completion with the scalars acting through the lift",
					"∀W:set(complex). "+
						"    («upperFactors»)(W).carrier = adic_field(E, W).carrier ∧ "+
						"    («upperFactors»)(W).zero = adic_field(E, W).zero ∧ "+
						"    («upperFactors»)(W).add = adic_field(E, W).add ∧ "+
						"    («upperFactors»)(W).neg = adic_field(E, W).neg ∧ "+
						"    (∀a z:complex. "+
						"        («upperFactors»)(W).smul(a, z) = adic_field(E, W).mul(adic_lift(F, E, P, W, a), z))",
					Derive(func(c *Argument) {
						c.FixAs[Set[Complex]]("W")
						c.Show(
							"restricting the scalars of the regular module along the lift",
							By(
								At(
									module_record.ScalarRestrictionDef.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
									c.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
									c.Term("regular_module(field_ring(adic_field(E, W)))")),
								At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(adic_field(E, W))")),
								At(field.FieldRingDef.Inst[Complex](), c.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
								module_record.ModCarrierDef,
								module_record.ModZeroDef,
								module_record.ModAddDef,
								module_record.ModNegDef,
								module_record.ModSmulDef,
								module_record.RingCarrierDef,
								module_record.RingZeroDef,
								module_record.RingAddDef,
								module_record.RingNegDef,
								module_record.RingMulDef),
						)
					}),
				)
				productModule := a.Have(
					"the product is a module over the completion at P with linear commutative multiplication",
					"module_on(field_ring(adic_field(F, P)), «product») ∧ "+
						"(∀x:(set(complex) → complex). "+
						"    x ∈ «product».carrier ⇒ "+
						"    module_homomorphism(field_ring(adic_field(F, P)), "+
						"        «product», "+
						"        «product», "+
						"        «multiplication»(x))) ∧ "+
						"(∀x y:(set(complex) → complex). "+
						"    x ∈ «product».carrier ∧ y ∈ «product».carrier ⇒ "+
						"    «multiplication»(x, y) = «multiplication»(y, x))",
					By(
						scalarLifts,
						lowerField,
						At(
							ctx.AtTypeVars(
								ctx.Dep(indexed_product_map.ProductMultiplicationLinear),
								TypeBinder.BindA[Complex](),
								TypeBinder.BindB[Complex](),
								TypeBinder.BindI[Set[Complex]]()),
							a.Term("field_ring(adic_field(F, P))"),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
							a.Term("λW:set(complex). field_ring(adic_field(E, W))"),
							a.TermAs[Fun2[Set[Complex], Complex, Complex]]("λW:set(complex). adic_lift(F, E, P, W)"))),
				)
				basisInE := a.Have(
					"the basis vectors lie in E",
					"∀k:num. k < extension_degree(E, F.carrier, E.carrier) ⇒ b(k) ∈ E.carrier",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						index := c.Assume()
						c.Show(
							"a basis vector lies in the module it is a basis of",
							By(
								index,
								basis,
								At(
									linear_independence.IndexedBasisInCarrier.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
									c.Term("restrict_ring(field_ring(E), F.carrier)"),
									c.Term("regular_module(field_ring(E))"),
									c.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
									b,
									k),
								At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(E)")),
								At(field.FieldRingDef.Inst[Complex](), E),
								module_record.ModCarrierDef),
						)
					}),
				)
				paddedInProduct := a.Have(
					"the padded images of the basis vectors are tuples of the product",
					"∀k:num. k < extension_degree(E, F.carrier, E.carrier) ⇒ «paddedVectors»(k) ∈ «product».carrier",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						index := c.Assume()
						entries := c.Have(
							"each image of b(k) lies in its factor",
							"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ adic_map(E, W, b(k)) ∈ «upperFactors»(W).carrier",
							Derive(func(d *Argument) {
								d.FixAs[Set[Complex]]("W")
								above := d.Assume()
								d.Show(
									"the completion map sends E into the completion",
									By(
										completionMaps,
										factorOperations,
										basisInE,
										index,
										above,
										At(
											ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
											d.Term("field_ring(E)"),
											d.Term("field_ring(adic_field(E, W))"),
											d.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
											d.Term("b(k)")),
										At(field.FieldRingDef.Inst[Complex](), E),
										At(field.FieldRingDef.Inst[Complex](), d.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										module_record.RingCarrierDef),
								)
							}),
						)
						c.Show(
							"padding with zeros off the fibre gives a tuple of the product",
							By(
								entries,
								productCarrier,
								At(
									indexed_functions.OverrideIndexedFunctions.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindI[Set[Complex]]()),
									c.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
									c.Term("λW:set(complex). adic_map(E, W, b(k))"),
									c.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). («upperFactors»)(W).zero"),
									c.TermAs[Fun2[Set[Complex], Complex, Bool]]("λW:set(complex). («upperFactors»)(W).carrier"))),
						)
					}),
				)
				paddedCoordinates := a.Have(
					"on the fibre the padded vectors are the images of the basis vectors",
					"∀k:num. ∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «paddedVectors»(k, W) = adic_map(E, W, b(k))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						c.FixAs[Set[Complex]]("W")
						c.Show(
							"an override agrees with its first function on the set",
							By(At(
								functions.OverrideOnDef.Inst(TypeBinder.BindA[Set[Complex]](), TypeBinder.BindB[Complex]()),
								c.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
								c.Term("λW:set(complex). adic_map(E, W, b(k))"),
								c.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). («upperFactors»)(W).zero"))),
						)
					}),
				)
				paddedImage := a.Have(
					"the padded vectors lie in the product",
					"image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)}) ⊆ "+
						"«product».carrier",
					BySets(
						paddedInProduct,
						At(
							set_image.ImageSubsetIff.Inst(
								TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
							a.TermAs[Fun2[Nat, Set[Complex], Complex]]("«paddedVectors»"),
							a.TermAs[Set[Nat]]("{k:num | k < extension_degree(E, F.carrier, E.carrier)}"),
							a.TermAs[Set[Fun[Set[Complex], Complex]]]("«product».carrier"))),
				)
				spanSubmodule := a.Have(
					"the padded vectors span a submodule of the product",
					"submodule(field_ring(adic_field(F, P)), «product», «basisSpan») ∧ «basisSpan» ⊆ «product».carrier",
					By(
						paddedImage,
						productModule,
						At(
							submodule.SpanSubmodule.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
							a.Term("field_ring(adic_field(F, P))"),
							a.Term("«product»"),
							a.TermAs[Set[Fun[Set[Complex], Complex]]](
								"image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)})")),
						At(
							submodule.SubmoduleSubset.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
							a.Term("field_ring(adic_field(F, P))"),
							a.Term("«product»"),
							a.TermAs[Set[Fun[Set[Complex], Complex]]]("«basisSpan»"))),
				)
				scalarCarrier := a.Have(
					"the completion at P and its field ring have one carrier",
					"field_ring(adic_field(F, P)).carrier = adic_field(F, P).carrier",
					By(
						At(field.FieldRingDef.Inst[Complex](), a.TermAs[FieldOps[Complex]]("adic_field(F, P)")),
						module_record.RingCarrierDef),
				)
				localSums := a.Have(
					"in each completion a combination of the padded vectors is the combination of the images of b",
					Statement{
						Binders: "∀c:(num → complex). ∀W:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "module_sum((λW:set(complex). field_ring(adic_field(E, W)))(W).add, " +
							"    (λW:set(complex). field_ring(adic_field(E, W)))(W).zero, " +
							"    {k:num | k < extension_degree(E, F.carrier, E.carrier)}, " +
							"    λk:num. " +
							"        (λW:set(complex). field_ring(adic_field(E, W)))(W).mul( " +
							"            (λW:set(complex). adic_lift(F, E, P, W))(W, c(k)), («paddedVectors»)(k, W))) = " +
							"module_sum(adic_field(E, W).add, " +
							"    adic_field(E, W).zero, " +
							"    {k:num | k < extension_degree(E, F.carrier, E.carrier)}, " +
							"    λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), adic_map(E, W, b(k))))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[Nat, Complex]]("c")
						d.FixAs[Set[Complex]]("W")
						above := d.Assume()
						termwise := d.Have(
							"the sums agree term by term",
							"module_sum(adic_field(E, W).add, "+
								"    adic_field(E, W).zero, "+
								"    {k:num | k < extension_degree(E, F.carrier, E.carrier)}, "+
								"    λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), («paddedVectors»)(k, W))) = "+
								"module_sum(adic_field(E, W).add, "+
								"    adic_field(E, W).zero, "+
								"    {k:num | k < extension_degree(E, F.carrier, E.carrier)}, "+
								"    λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), adic_map(E, W, b(k))))",
							By(
								paddedCoordinates,
								above,
								At(
									finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
									d.TermAs[Op[Complex]]("adic_field(E, W).add"),
									d.TermAs[Complex]("adic_field(E, W).zero"),
									d.TermAs[Set[Nat]]("{k:num | k < extension_degree(E, F.carrier, E.carrier)}"),
									d.TermAs[Fun[Nat, Complex]](
										"λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), («paddedVectors»)(k, W))"),
									d.TermAs[Fun[Nat, Complex]](
										"λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), adic_map(E, W, b(k)))"))),
						)
						d.Show(
							"the field ring of the completion has the completion's operations",
							By(
								termwise,
								At(field.FieldRingDef.Inst[Complex](), d.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
								module_record.RingAddDef,
								module_record.RingZeroDef,
								module_record.RingMulDef),
						)
					}),
				)
				realizeCoefficients := a.Have(
					"coefficients in the completion at P give a tuple of the span with those coordinates",
					Statement{
						Binders: "∀c:(num → complex).",
						Hypotheses: []string{
							"∀k:num. k < extension_degree(E, F.carrier, E.carrier) ⇒ c(k) ∈ adic_field(F, P).carrier",
						},
						Conclusion: "∃v:(set(complex) → complex). " +
							"    v ∈ «basisSpan» ∧ " +
							"    (∀W:set(complex). " +
							"        W ∈ nf_fibre(F, E, P) ⇒ " +
							"        v(W) = " +
							"        module_sum(adic_field(E, W).add, " +
							"            adic_field(E, W).zero, " +
							"            {k:num | k < extension_degree(E, F.carrier, E.carrier)}, " +
							"            λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), adic_map(E, W, b(k)))))",
					},
					Derive(func(d *Argument) {
						c := d.FixAs[Fun[Nat, Complex]]("c")
						scalars := d.Assume()
						ringScalars := d.Have(
							"the coefficients lie in the field ring of the completion at P",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < extension_degree(E, F.carrier, E.carrier)",
								},
								Conclusion: "c(k) ∈ field_ring(adic_field(F, P)).carrier",
							},
							By(scalars, scalarCarrier),
						)
						v, realized := d.ObtainAs[Fun[Set[Complex], Complex]](
							"some tuple of the span has the combinations of the padded vectors as coordinates",
							"∃v:(set(complex) → complex). "+
								"    v ∈ «basisSpan» ∧ "+
								"    (∀W:set(complex). "+
								"        W ∈ nf_fibre(F, E, P) ⇒ "+
								"        v(W) = "+
								"        module_sum((λW:set(complex). field_ring(adic_field(E, W)))(W).add, "+
								"            (λW:set(complex). field_ring(adic_field(E, W)))(W).zero, "+
								"            {k:num | k < extension_degree(E, F.carrier, E.carrier)}, "+
								"            λk:num. "+
								"                (λW:set(complex). field_ring(adic_field(E, W)))(W).mul( "+
								"                    (λW:set(complex). adic_lift(F, E, P, W))(W, c(k)), («paddedVectors»)(k, W))))",
							By(
								scalarLifts,
								ringScalars,
								paddedInProduct,
								lowerField,
								At(
									ctx.AtTypeVars(
										ctx.Dep(indexed_product_map.RealizeProductCoordinates),
										TypeBinder.BindA[Complex](),
										TypeBinder.BindB[Complex](),
										TypeBinder.BindI[Set[Complex]]()),
									d.Term("field_ring(adic_field(F, P))"),
									d.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
									d.Term("λW:set(complex). field_ring(adic_field(E, W))"),
									d.TermAs[Fun2[Set[Complex], Complex, Complex]]("λW:set(complex). adic_lift(F, E, P, W)"),
									d.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
									d.TermAs[Fun2[Nat, Set[Complex], Complex]]("«paddedVectors»"),
									c)),
							Named("v"),
						)
						d.Take(v)
						d.Show(
							"its coordinates are the combinations of the images of b",
							By(localSums.At(c), realized),
						)
					}),
				)
				globalImages := a.Have(
					"the tuple of images of a global element lies in the span",
					Statement{
						Binders: "∀x:complex.",
						Hypotheses: []string{
							"x ∈ E.carrier",
						},
						Conclusion: "∃v:(set(complex) → complex). " +
							"    v ∈ «basisSpan» ∧ (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ v(W) = adic_map(E, W, x))",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[Complex]("x")
						inE := d.Assume()
						c, coordinates := d.UnpackAs[Fun[Nat, Complex]](
							GroupPremises(extension, prime, basis, inE, At(GlobalElementCoordinates, F, E, P, b, x)),
							"c")
						v, realized := d.UnpackAs[Fun[Set[Complex], Complex]](
							GroupPremises(coordinates, realizeCoefficients.At(c)),
							"v")
						d.Take(v)
						d.Show(
							"the coordinates of x give its image in every completion",
							By(coordinates, realized),
						)
					}),
				)
				spanValues := a.Have(
					"an entry of a tuple of the span lies in its completion",
					Statement{
						Binders: "∀v:(set(complex) → complex). ∀W:set(complex).",
						Hypotheses: []string{
							"v ∈ «basisSpan»",
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "v(W) ∈ adic_field(E, W).carrier",
					},
					Derive(func(d *Argument) {
						v := d.FixAs[Fun[Set[Complex], Complex]]("v")
						W := d.FixAs[Set[Complex]]("W")
						both := d.Assume()
						tuple := d.Have(
							"v is a tuple of the product",
							"v ∈ "+
								"indexed_functions(nf_fibre(F, E, P), "+
								"    λW:set(complex). («upperFactors»)(W).zero, "+
								"    λW:set(complex). («upperFactors»)(W).carrier)",
							BySets(both, spanSubmodule),
						)
						d.Show(
							"so its entry at W lies in the factor at W",
							By(
								factorOperations.At(W),
								tuple,
								both,
								At(
									indexed_functions.IndexedFunctionsCoordinate.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindI[Set[Complex]]()),
									d.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
									d.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). («upperFactors»)(W).zero"),
									d.TermAs[Fun2[Set[Complex], Complex, Bool]]("λW:set(complex). («upperFactors»)(W).carrier"),
									W,
									v)),
						)
					}),
				)
				projectionOnto := a.Have(
					"the span projects onto each completion",
					Statement{
						Binders: "∀W:set(complex). ∀a:complex.",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
							"a ∈ adic_field(E, W).carrier",
						},
						Conclusion: "∃v:(set(complex) → complex). v ∈ «basisSpan» ∧ v(W) = a",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[Set[Complex]]("W")
						x := d.FixAs[Complex]("a")
						both := d.Assume()
						c, coordinates := d.UnpackAs[Fun[Nat, Complex]](
							GroupPremises(extension, prime, both, basis, At(CompletionCoordinates, F, E, P, W, b, x)),
							"c")
						v, realized := d.UnpackAs[Fun[Set[Complex], Complex]](
							GroupPremises(coordinates, realizeCoefficients.At(c)),
							"v")
						d.Take(v)
						d.Show(
							"the coordinates of a in the completion at W give a tuple of the span with entry a",
							By(coordinates, both, realized),
						)
					}),
				)
				upperField := a.Have(
					"E is a field whose field ring has its operations and its one",
					"field_on(E) ∧ "+
						"comm_ring_on(field_ring(E)) ∧ "+
						"field_ring(E).carrier = E.carrier ∧ "+
						"field_ring(E).one = E.one ∧ "+
						"field_ring(E).mul = E.mul ∧ "+
						"E.one ∈ E.carrier",
					By(
						hosts,
						At(number_field_places.NfHostDef, E),
						At(number_field.NumberFieldFiniteOverRationals, E),
						At(field.RingOn.Inst[Complex](), E),
						At(field.FieldRingDef.Inst[Complex](), E),
						At(field.CarrierSubfield.Inst[Complex](), E),
						At(field.SubfieldOne.Inst[Complex](), E, a.TermAs[Set[Complex]]("E.carrier")),
						module_record.RingCarrierDef,
						module_record.RingOneDef,
						module_record.RingMulDef),
				)
				unitImages := a.Have(
					"the one of E maps to the one of each completion",
					"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ adic_map(E, W, E.one) = adic_field(E, W).one",
					Derive(func(d *Argument) {
						W := d.FixAs[Set[Complex]]("W")
						above := d.Assume()
						d.Show(
							"a ring homomorphism keeps the one",
							By(
								completionMaps.At(W),
								above,
								upperField,
								At(
									ring_homomorphism.MapOne.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
									d.Term("field_ring(E)"),
									d.Term("field_ring(adic_field(E, W))"),
									d.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")),
								At(field.FieldRingDef.Inst[Complex](), d.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
								module_record.RingOneDef),
						)
					}),
				)
				unitTuple := a.Have(
					"the span holds the tuple that is one at every prime above P",
					"∃u:(set(complex) → complex). "+
						"    u ∈ «basisSpan» ∧ (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ u(W) = adic_field(E, W).one)",
					By(globalImages.At(a.TermAs[Complex]("E.one")), unitImages, upperField),
				)
				productOperations := a.Have(
					"sums, negatives, scalar multiples and products in the product are taken entry by entry",
					Statement{
						Binders: "∀W:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "∀a:complex. ∀u v:(set(complex) → complex). " +
							"    «product».add(u, v, W) = adic_field(E, W).add(u(W), v(W)) ∧ " +
							"    «product».neg(v, W) = adic_field(E, W).neg(v(W)) ∧ " +
							"    «product».smul(a, v, W) = adic_field(E, W).mul(adic_lift(F, E, P, W, a), v(W)) ∧ " +
							"    «multiplication»(u, v, W) = adic_field(E, W).mul(u(W), v(W))",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[Set[Complex]]("W")
						above := d.Assume()
						d.FixAs[Complex]("a")
						d.FixAs[Fun[Set[Complex], Complex]]("u")
						v := d.FixAs[Fun[Set[Complex], Complex]]("v")
						d.Show(
							"the operations of the indexed product and of the multiplication map",
							By(
								factorOperations.At(W),
								above,
								At(
									function_module.IndexedProductModuleDef.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindI[Set[Complex]]()),
									d.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
									d.Term("«upperFactors»")),
								At(
									function_module.IndexedModuleMapDef.Inst(
										TypeBinder.BindA[Complex](),
										TypeBinder.BindB[Complex](),
										TypeBinder.BindC[Complex](),
										TypeBinder.BindI[Set[Complex]]()),
									d.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
									d.Term("«upperFactors»"),
									d.Term("λW:set(complex). (λW:set(complex). field_ring(adic_field(E, W)))(W).mul(u(W))"),
									v),
								module_record.ModAddDef,
								module_record.ModNegDef,
								module_record.ModSmulDef,
								At(field.FieldRingDef.Inst[Complex](), d.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
								module_record.RingMulDef),
						)
					}),
				)
				baseTuples := a.Have(
					"scaling the unit tuple gives the tuple of lifts of an element of the completion at P",
					Statement{
						Binders: "∀a:complex.",
						Hypotheses: []string{
							"a ∈ adic_field(F, P).carrier",
						},
						Conclusion: "∃z:(set(complex) → complex). " +
							"    z ∈ «basisSpan» ∧ (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ z(W) = adic_lift(F, E, P, W, a))",
					},
					Derive(func(d *Argument) {
						u, ones := d.UnpackAs[Fun[Set[Complex], Complex]](unitTuple, "u")
						x := d.FixAs[Complex]("a")
						inBase := d.Assume()
						d.Take(d.Term("«product».smul(a, u)"))
						scaled := d.Have(
							"a times the unit tuple lies in the span",
							"«product».smul(a, u) ∈ «basisSpan»",
							By(
								scalarCarrier,
								inBase,
								ones,
								spanSubmodule,
								At(
									submodule.SubmoduleSmul.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
									d.Term("field_ring(adic_field(F, P))"),
									d.Term("«product»"),
									d.TermAs[Set[Fun[Set[Complex], Complex]]]("«basisSpan»"),
									x,
									u)),
						)
						entries := d.Have(
							"its entry at each prime is the lift of a",
							"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ «product».smul(a, u, W) = adic_lift(F, E, P, W, a)",
							Derive(func(e *Argument) {
								W := e.FixAs[Set[Complex]]("W")
								above := e.Assume()
								lifted := e.Have(
									"the lift of a lies in the completion at W",
									"adic_lift(F, E, P, W, a) ∈ adic_field(E, W).carrier",
									By(
										scalarLifts.At(W),
										scalarCarrier,
										inBase,
										above,
										At(
											ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
											e.Term("field_ring(adic_field(F, P))"),
											e.Term("field_ring(adic_field(E, W))"),
											e.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
											x),
										At(field.FieldRingDef.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										module_record.RingCarrierDef),
								)
								e.Show(
									"the lift of a times one is the lift of a",
									By(
										productOperations.At(W, x, u, u),
										completionMaps.At(W),
										lifted,
										above,
										ones,
										At(field.RingOn.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										At(field.FieldRingDef.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										module_record.RingCarrierDef,
										module_record.RingOneDef,
										module_record.RingMulDef,
										At(comm_ring.MulMonoidOn.Inst[Complex](), e.Term("field_ring(adic_field(E, W))")),
										At(
											comm_monoid.RightIdentityOn.Inst[Complex](),
											e.TermAs[Set[Complex]]("adic_field(E, W).carrier"),
											e.TermAs[Op[Complex]]("adic_field(E, W).mul"),
											e.TermAs[Complex]("adic_field(E, W).one"),
											e.TermAs[Complex]("adic_lift(F, E, P, W, a)"))),
								)
							}),
						)
						d.Show(
							"so the scaled unit tuple is the tuple of lifts",
							By(entries, scaled))
					}),
				)
				sums := a.Have(
					"the span holds the entrywise sum of two of its tuples",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «basisSpan»",
							"v ∈ «basisSpan»",
						},
						Conclusion: "∃z:(set(complex) → complex). " +
							"    z ∈ «basisSpan» ∧ " +
							"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ z(W) = adic_field(E, W).add(u(W), v(W)))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[Fun[Set[Complex], Complex]]("u")
						v := d.FixAs[Fun[Set[Complex], Complex]]("v")
						both := d.Assume()
						d.Take(d.Term("«product».add(u, v)"))
						sumIn := d.Have(
							"a submodule holds the sum of two of its elements",
							"«product».add(u, v) ∈ «basisSpan»",
							By(
								both,
								spanSubmodule,
								At(
									submodule.SubmoduleAdd.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
									d.Term("field_ring(adic_field(F, P))"),
									d.Term("«product»"),
									d.TermAs[Set[Fun[Set[Complex], Complex]]]("«basisSpan»"),
									u,
									v)),
						)
						entries := d.Have(
							"the sum is taken entry by entry",
							Statement{
								Binders: "∀W:set(complex).",
								Hypotheses: []string{
									"W ∈ nf_fibre(F, E, P)",
								},
								Conclusion: "«product».add(u, v, W) = adic_field(E, W).add(u(W), v(W))",
							},
							Derive(func(e *Argument) {
								W := e.FixAs[Set[Complex]]("W")
								above := e.Assume()
								e.Show(
									"addition in the product",
									By(productOperations.At(W, e.TermAs[Complex]("adic_field(F, P).zero"), u, v), above),
								)
							}),
						)
						d.Show(
							"so the sum of u and v is the required tuple",
							By(entries, sumIn))
					}),
				)
				differences := a.Have(
					"the span holds the entrywise difference of two of its tuples",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «basisSpan»",
							"v ∈ «basisSpan»",
						},
						Conclusion: "∃z:(set(complex) → complex). " +
							"    z ∈ «basisSpan» ∧ " +
							"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ z(W) = adic_field(E, W).sub(u(W), v(W)))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[Fun[Set[Complex], Complex]]("u")
						v := d.FixAs[Fun[Set[Complex], Complex]]("v")
						both := d.Assume()
						d.Take(d.Term("«product».add(u, «product».neg(v))"))
						differenceIn := d.Have(
							"a submodule holds the difference of two of its elements",
							"«product».add(u, «product».neg(v)) ∈ «basisSpan»",
							By(
								both,
								spanSubmodule,
								At(
									submodule.SubmoduleSub.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
									d.Term("field_ring(adic_field(F, P))"),
									d.Term("«product»"),
									d.TermAs[Set[Fun[Set[Complex], Complex]]]("«basisSpan»"),
									u,
									v)),
						)
						entries := d.Have(
							"the difference is taken entry by entry",
							Statement{
								Binders: "∀W:set(complex).",
								Hypotheses: []string{
									"W ∈ nf_fibre(F, E, P)",
								},
								Conclusion: "«product».add(u, «product».neg(v), W) = adic_field(E, W).sub(u(W), v(W))",
							},
							Derive(func(e *Argument) {
								W := e.FixAs[Set[Complex]]("W")
								above := e.Assume()
								zero := e.TermAs[Complex]("adic_field(F, P).zero")
								e.Show(
									"adding the negative is subtracting in the completion",
									By(
										productOperations.At(W, zero, u, e.TermAs[Fun[Set[Complex], Complex]]("«product».neg(v)")),
										above,
										productOperations.At(W, zero, u, v),
										spanValues.At(u, W),
										spanValues.At(v, W),
										completionMaps.At(W),
										both,
										At(field.RingOn.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										At(
											comm_ring.SubAddNegOn.Inst[Complex](),
											e.Term("field_ring(adic_field(E, W))"),
											e.TermAs[Complex]("u(W)"),
											e.TermAs[Complex]("v(W)")),
										At(field.FieldRingDef.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										module_record.RingAddDef,
										module_record.RingNegDef,
										module_record.RingSubDef,
										module_record.RingCarrierDef),
								)
							}),
						)
						d.Show(
							"so the difference of u and v is the required tuple",
							By(entries, differenceIn))
					}),
				)
				tupleEquality := a.Have(
					"two tuples of the product that agree on the fibre are equal",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «product».carrier",
							"v ∈ «product».carrier",
							"∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ u(W) = v(W)",
						},
						Conclusion: "u = v",
					},
					By(
						productCarrier,
						At(
							indexed_functions.IndexedFunctionsExtensional.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindI[Set[Complex]]()),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
							a.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). («upperFactors»)(W).zero"),
							a.TermAs[Fun2[Set[Complex], Complex, Bool]]("λW:set(complex). («upperFactors»)(W).carrier"))),
				)
				productsInProduct := a.Have(
					"the entrywise product of two tuples of the product lies in the product",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «product».carrier",
							"v ∈ «product».carrier",
						},
						Conclusion: "«multiplication»(u, v) ∈ «product».carrier",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[Set[Complex], Complex]]("u")
						d.FixAs[Fun[Set[Complex], Complex]]("v")
						both := d.Assume()
						linear := d.Have(
							"multiplication by u is a linear map of the product",
							"module_homomorphism(field_ring(adic_field(F, P)), «product», «product», «multiplication»(u))",
							By(both, productModule),
						)
						d.Show(
							"a linear map of the product sends v into the product",
							By(
								both,
								linear,
								At(
									module_homomorphism.ModuleHomomorphismDef.Inst(
										TypeBinder.BindA[Complex](),
										TypeBinder.BindB[Fun[Set[Complex], Complex]](),
										TypeBinder.BindC[Fun[Set[Complex], Complex]]()),
									d.Term("field_ring(adic_field(F, P))"),
									d.Term("«product»"),
									d.Term("«product»"),
									d.Term("«multiplication»(u)"))),
						)
					}),
				)
				basisProducts := a.Have(
					"the product of two padded vectors is the tuple of "+
						"images of a product of basis vectors, so in the span",
					Statement{
						Binders: "∀k l:num.",
						Hypotheses: []string{
							"k < extension_degree(E, F.carrier, E.carrier)",
							"l < extension_degree(E, F.carrier, E.carrier)",
						},
						Conclusion: "«multiplication»(«paddedVectors»(k), «paddedVectors»(l)) ∈ «basisSpan»",
					},
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						l := d.FixAs[Nat]("l")
						indices := d.Assume()
						productInE := d.Have(
							"b(k)·b(l) lies in E",
							"E.mul(b(k), b(l)) ∈ E.carrier",
							By(
								basisInE.At(k),
								basisInE.At(l),
								indices,
								upperField,
								At(
									comm_ring.MulIn.Inst[Complex](),
									d.Term("field_ring(E)"),
									d.TermAs[Complex]("b(k)"),
									d.TermAs[Complex]("b(l)"))),
						)
						v, images := d.UnpackAs[Fun[Set[Complex], Complex]](
							GroupPremises(productInE, globalImages.At(d.TermAs[Complex]("E.mul(b(k), b(l))"))),
							"v")
						tuples := d.Have(
							"the product of the padded vectors and the tuple v both lie in the product",
							"«multiplication»(«paddedVectors»(k), «paddedVectors»(l)) ∈ «product».carrier ∧ "+
								"v ∈ «product».carrier",
							BySets(
								paddedInProduct.At(k),
								paddedInProduct.At(l),
								productsInProduct.At(
									d.TermAs[Fun[Set[Complex], Complex]]("«paddedVectors»(k)"),
									d.TermAs[Fun[Set[Complex], Complex]]("«paddedVectors»(l)")),
								indices,
								images,
								spanSubmodule),
						)
						entries := d.Have(
							"the two agree at every prime above P",
							Statement{
								Binders: "∀W:set(complex).",
								Hypotheses: []string{
									"W ∈ nf_fibre(F, E, P)",
								},
								Conclusion: "«multiplication»(«paddedVectors»(k), «paddedVectors»(l), W) = v(W)",
							},
							Derive(func(e *Argument) {
								W := e.FixAs[Set[Complex]]("W")
								above := e.Assume()
								multiplicative := e.Have(
									"the completion map at W is multiplicative",
									"adic_map(E, W, E.mul(b(k), b(l))) = "+
										"adic_field(E, W).mul(adic_map(E, W, b(k)), adic_map(E, W, b(l)))",
									By(
										basisInE.At(k),
										basisInE.At(l),
										completionMaps.At(W),
										above,
										indices,
										upperField,
										At(
											ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
											e.Term("field_ring(E)"),
											e.Term("field_ring(adic_field(E, W))"),
											e.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
											e.TermAs[Complex]("b(k)"),
											e.TermAs[Complex]("b(l)")),
										At(field.FieldRingDef.Inst[Complex](), e.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
										module_record.RingMulDef),
								)
								e.Show(
									"on the fibre the padded vectors are the images of b",
									By(
										paddedCoordinates.At(k, W),
										paddedCoordinates.At(l, W),
										productOperations.At(
											W,
											e.TermAs[Complex]("adic_field(F, P).zero"),
											e.TermAs[Fun[Set[Complex], Complex]]("«paddedVectors»(k)"),
											e.TermAs[Fun[Set[Complex], Complex]]("«paddedVectors»(l)")),
										multiplicative,
										above,
										images),
								)
							}),
						)
						equal := d.Have(
							"so the product of the padded vectors is v",
							"«multiplication»(«paddedVectors»(k), «paddedVectors»(l)) = v",
							By(
								tupleEquality.At(
									d.TermAs[Fun[Set[Complex], Complex]]("«multiplication»(«paddedVectors»(k), «paddedVectors»(l))"),
									v),
								entries,
								tuples),
						)
						d.Show(
							"v lies in the span",
							By(equal, images))
					}),
				)
				generatorProducts := a.Have(
					"the product of two generators of the span lies in the span",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)})",
							"v ∈ image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)})",
						},
						Conclusion: "«multiplication»(u, v) ∈ «basisSpan»",
					},
					Derive(func(d *Argument) {
						d.FixAs[Fun[Set[Complex], Complex]]("u")
						d.FixAs[Fun[Set[Complex], Complex]]("v")
						generators := d.Assume()
						k, l, indices := d.Obtain2(
							"u and v are padded vectors",
							"∃k l:num. "+
								"    k < extension_degree(E, F.carrier, E.carrier) ∧ "+
								"    l < extension_degree(E, F.carrier, E.carrier) ∧ "+
								"    u = «paddedVectors»(k) ∧ "+
								"    v = «paddedVectors»(l)",
							BySets(generators),
							Named("k", "l"),
						)
						d.Show(
							"the product of two padded vectors lies in the span",
							By(basisProducts.At(k, l), indices))
					}),
				)
				spanProducts := a.Have(
					"multiplication is linear and symmetric, so the span is closed under it",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «basisSpan»",
							"v ∈ «basisSpan»",
						},
						Conclusion: "«multiplication»(u, v) ∈ «basisSpan»",
					},
					By(
						generatorProducts,
						paddedImage,
						productModule,
						At(
							ctx.AtTypeVars(
								ctx.Dep(indexed_product_map.BilinearSpanClosure),
								TypeBinder.BindA[Complex](),
								TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
							a.Term("field_ring(adic_field(F, P))"),
							a.Term("«product»"),
							a.TermAs[Set[Fun[Set[Complex], Complex]]](
								"image(«paddedVectors», {k:num | k < extension_degree(E, F.carrier, E.carrier)})"),
							a.TermAs[Fun3[Fun[Set[Complex], Complex], Fun[Set[Complex], Complex], Set[Complex], Complex]](
								"«multiplication»"))),
				)
				products := a.Have(
					"the span holds the entrywise product of two of its tuples",
					Statement{
						Binders: "∀u v:(set(complex) → complex).",
						Hypotheses: []string{
							"u ∈ «basisSpan»",
							"v ∈ «basisSpan»",
						},
						Conclusion: "∃z:(set(complex) → complex). " +
							"    z ∈ «basisSpan» ∧ " +
							"    (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ z(W) = adic_field(E, W).mul(u(W), v(W)))",
					},
					Derive(func(d *Argument) {
						u := d.FixAs[Fun[Set[Complex], Complex]]("u")
						v := d.FixAs[Fun[Set[Complex], Complex]]("v")
						both := d.Assume()
						d.Take(d.Term("«multiplication»(u, v)"))
						entries := d.Have(
							"the product is taken entry by entry",
							Statement{
								Binders: "∀W:set(complex).",
								Hypotheses: []string{
									"W ∈ nf_fibre(F, E, P)",
								},
								Conclusion: "«multiplication»(u, v, W) = adic_field(E, W).mul(u(W), v(W))",
							},
							Derive(func(e *Argument) {
								W := e.FixAs[Set[Complex]]("W")
								above := e.Assume()
								e.Show(
									"multiplication in the product",
									By(productOperations.At(W, e.TermAs[Complex]("adic_field(F, P).zero"), u, v), above),
								)
							}),
						)
						d.Show(
							"so the product of u and v is the required tuple",
							By(spanProducts.At(u, v), entries, both))
					}),
				)
				separators := a.Have(
					"for two distinct primes above P the span holds a tuple nonzero at the one and zero at the other",
					Statement{
						Binders: "∀W V:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
							"V ∈ nf_fibre(F, E, P)",
							"W ≠ V",
						},
						Conclusion: "∃z:(set(complex) → complex). " +
							"    z ∈ «basisSpan» ∧ z(W) ≠ adic_field(E, W).zero ∧ z(V) = adic_field(E, V).zero",
					},
					Derive(func(d *Argument) {
						W := d.FixAs[Set[Complex]]("W")
						V := d.FixAs[Set[Complex]]("V")
						pair := d.Assume()
						separatorHypotheses := d.Have(
							"the span meets the hypotheses of the tuple separator at V and W",
							"nf_extension(F, E) ∧ "+
								"nf_prime(F, P) ∧ "+
								"V ∈ nf_fibre(F, E, P) ∧ "+
								"W ∈ nf_fibre(F, E, P) ∧ "+
								"V ≠ W ∧ "+
								"(∀y:(set(complex) → complex). ∀i:set(complex). "+
								"    y ∈ «basisSpan» ∧ i ∈ nf_fibre(F, E, P) ⇒ y(i) ∈ adic_field(E, i).carrier) ∧ "+
								"(∀i:set(complex). ∀a:complex. "+
								"    i ∈ nf_fibre(F, E, P) ∧ a ∈ adic_field(E, i).carrier ⇒ "+
								"    ∃y:(set(complex) → complex). y ∈ «basisSpan» ∧ y(i) = a) ∧ "+
								"(∃y:(set(complex) → complex). "+
								"    y ∈ «basisSpan» ∧ (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_field(E, i).one)) ∧ "+
								"(∀y z:(set(complex) → complex). "+
								"    y ∈ «basisSpan» ∧ z ∈ «basisSpan» ⇒ "+
								"    ∃v:(set(complex) → complex). "+
								"        v ∈ «basisSpan» ∧ "+
								"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).add(y(i), z(i)))) ∧ "+
								"(∀y z:(set(complex) → complex). "+
								"    y ∈ «basisSpan» ∧ z ∈ «basisSpan» ⇒ "+
								"    ∃v:(set(complex) → complex). "+
								"        v ∈ «basisSpan» ∧ "+
								"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).sub(y(i), z(i)))) ∧ "+
								"(∀y z:(set(complex) → complex). "+
								"    y ∈ «basisSpan» ∧ z ∈ «basisSpan» ⇒ "+
								"    ∃v:(set(complex) → complex). "+
								"        v ∈ «basisSpan» ∧ "+
								"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ v(i) = adic_field(E, i).mul(y(i), z(i)))) ∧ "+
								"(∀a:complex. "+
								"    a ∈ adic_field(F, P).carrier ⇒ "+
								"    ∃y:(set(complex) → complex). "+
								"        y ∈ «basisSpan» ∧ "+
								"        (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_lift(F, E, P, i, a))) ∧ "+
								"(∀a:complex. "+
								"    a ∈ E.carrier ⇒ "+
								"    ∃y:(set(complex) → complex). "+
								"        y ∈ «basisSpan» ∧ (∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) = adic_map(E, i, a)))",
							SplitConjAll(
								Case(
									"E is an extension of F",
									By(extension)),
								Case(
									"P is a prime of F",
									By(prime)),
								Case(
									"V lies above P",
									By(pair)),
								Case(
									"W lies above P",
									By(pair)),
								Case(
									"the two primes are distinct",
									By(pair)),
								Case(
									"the entries of a tuple of the span lie in their completions",
									By(spanValues)),
								Case(
									"the span projects onto each completion",
									By(projectionOnto)),
								Case(
									"the span holds the unit tuple",
									By(unitTuple)),
								Case(
									"the span is closed under entrywise sums",
									By(sums)),
								Case(
									"the span is closed under entrywise differences",
									By(differences)),
								Case(
									"the span is closed under entrywise products",
									By(products)),
								Case(
									"the span holds the tuples of lifts",
									By(baseTuples)),
								Case(
									"the span holds the tuples of global images",
									By(globalImages)),
							),
						)
						d.Show(
							"the tuple separator gives the tuple",
							By(separatorHypotheses, At(tupleSeparator, F, E, P, V, W, d.Term("«basisSpan»"))),
						)
					}),
				)
				assemblyHypotheses := a.Have(
					"the span meets the hypotheses of the assembly of tuples over the fibre",
					"finite(nf_fibre(F, E, P)) ∧ "+
						"(∃x:(set(complex) → complex). x ∈ «basisSpan») ∧ "+
						"(∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ field_on((λW:set(complex). adic_field(E, W))(i))) ∧ "+
						"(∀x:(set(complex) → complex). ∀i:set(complex). "+
						"    x ∈ «basisSpan» ∧ i ∈ nf_fibre(F, E, P) ⇒ "+
						"    x(i) ∈ (λW:set(complex). adic_field(E, W))(i).carrier) ∧ "+
						"(∀x z:(set(complex) → complex). "+
						"    x ∈ «basisSpan» ∧ z ∈ «basisSpan» ⇒ "+
						"    ∃v:(set(complex) → complex). "+
						"        v ∈ «basisSpan» ∧ "+
						"        (∀i:set(complex). "+
						"            i ∈ nf_fibre(F, E, P) ⇒ "+
						"            v(i) = (λW:set(complex). adic_field(E, W))(i).add(x(i), z(i)))) ∧ "+
						"(∀x z:(set(complex) → complex). "+
						"    x ∈ «basisSpan» ∧ z ∈ «basisSpan» ⇒ "+
						"    ∃v:(set(complex) → complex). "+
						"        v ∈ «basisSpan» ∧ "+
						"        (∀i:set(complex). "+
						"            i ∈ nf_fibre(F, E, P) ⇒ "+
						"            v(i) = (λW:set(complex). adic_field(E, W))(i).mul(x(i), z(i)))) ∧ "+
						"(∀i:set(complex). ∀a:complex. "+
						"    i ∈ nf_fibre(F, E, P) ∧ a ∈ (λW:set(complex). adic_field(E, W))(i).carrier ⇒ "+
						"    ∃x:(set(complex) → complex). x ∈ «basisSpan» ∧ x(i) = a) ∧ "+
						"(∀i j:set(complex). "+
						"    i ∈ nf_fibre(F, E, P) ∧ j ∈ nf_fibre(F, E, P) ∧ i ≠ j ⇒ "+
						"    ∃x:(set(complex) → complex). "+
						"        x ∈ «basisSpan» ∧ "+
						"        x(i) ≠ (λW:set(complex). adic_field(E, W))(i).zero ∧ "+
						"        x(j) = (λW:set(complex). adic_field(E, W))(j).zero) ∧ "+
						"(∀i:set(complex). i ∈ nf_fibre(F, E, P) ⇒ y(i) ∈ (λW:set(complex). adic_field(E, W))(i).carrier)",
					SplitConjAll(
						Case(
							"finitely many primes lie above P",
							By(extension, prime, relative_primes.RelativeDegreeSum.At(F, E, P))),
						Case(
							"the span is not empty",
							By(unitTuple)),
						Case(
							"each completion above P is a field",
							By(completionMaps)),
						Case(
							"the entries of a tuple of the span lie in their completions",
							By(spanValues)),
						Case(
							"the span is closed under entrywise sums",
							By(sums)),
						Case(
							"the span is closed under entrywise products",
							By(products)),
						Case(
							"the span projects onto each completion",
							By(projectionOnto)),
						Case(
							"the span separates any two primes above P",
							By(separators)),
						Case(
							"the entries of y lie in their completions",
							By(tupleIn)),
					),
				)
				z, matches := a.ObtainAs[Fun[Set[Complex], Complex]](
					"so some tuple of the span agrees with y on the fibre",
					"∃z:(set(complex) → complex). "+
						"    z ∈ «basisSpan» ∧ (∀W:set(complex). W ∈ nf_fibre(F, E, P) ⇒ z(W) = y(W))",
					By(
						assemblyHypotheses,
						At(
							ctx.AtTypeVars(
								ctx.Dep(indexed_product_map.SeparatingTuplesRealizeAll),
								TypeBinder.BindA[Complex](),
								TypeBinder.BindD[Set[Complex]]()),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
							a.TermAs[Fun[Set[Complex], FieldOps[Complex]]]("λW:set(complex). adic_field(E, W)"),
							a.Term("«basisSpan»"),
							y)),
					Named("z"),
				)
				zIn := a.Have(
					"z lies in the span and in the product",
					"z ∈ «basisSpan» ∧ z ∈ «product».carrier",
					BySets(matches, spanSubmodule),
				)
				c, coefficients := a.ObtainAs[Fun[Nat, Complex]](
					"an element of the span is a combination of the padded "+
						"vectors with coefficients in the completion at P",
					"∃c:(num → complex). "+
						"    (∀k:num. "+
						"        k < extension_degree(E, F.carrier, E.carrier) ⇒ "+
						"        c(k) ∈ field_ring(adic_field(F, P)).carrier) ∧ "+
						"    (∀W:set(complex). "+
						"        W ∈ nf_fibre(F, E, P) ⇒ "+
						"        z(W) = "+
						"        module_sum((λW:set(complex). field_ring(adic_field(E, W)))(W).add, "+
						"            (λW:set(complex). field_ring(adic_field(E, W)))(W).zero, "+
						"            {k:num | k < extension_degree(E, F.carrier, E.carrier)}, "+
						"            λk:num. "+
						"                (λW:set(complex). field_ring(adic_field(E, W)))(W).mul( "+
						"                    (λW:set(complex). adic_lift(F, E, P, W))(W, c(k)), («paddedVectors»)(k, W))))",
					By(
						scalarLifts,
						paddedInProduct,
						lowerField,
						zIn,
						At(
							ctx.AtTypeVars(
								ctx.Dep(indexed_product_map.IndexedProductSpanCoordinates),
								TypeBinder.BindA[Complex](),
								TypeBinder.BindB[Complex](),
								TypeBinder.BindI[Set[Complex]]()),
							a.Term("field_ring(adic_field(F, P))"),
							a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
							a.Term("λW:set(complex). field_ring(adic_field(E, W))"),
							a.TermAs[Fun2[Set[Complex], Complex, Complex]]("λW:set(complex). adic_lift(F, E, P, W)"),
							a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)"),
							a.TermAs[Fun2[Nat, Set[Complex], Complex]]("«paddedVectors»"),
							z)),
					Named("c"),
				)
				expansion := a.Have(
					"in each completion the entry of y is the combination of the images of b",
					Statement{
						Binders: "∀W:set(complex).",
						Hypotheses: []string{
							"W ∈ nf_fibre(F, E, P)",
						},
						Conclusion: "y(W) = " +
							"module_sum(adic_field(E, W).add, " +
							"    adic_field(E, W).zero, " +
							"    {k:num | k < extension_degree(E, F.carrier, E.carrier)}, " +
							"    λk:num. adic_field(E, W).mul(adic_lift(F, E, P, W, c(k)), adic_map(E, W, b(k))))",
					},
					By(localSums.At(c), coefficients, matches),
				)
				a.Take(c)
				a.Show(
					"the coefficients of z are the simultaneous coordinates of y",
					By(expansion, scalarCarrier, coefficients),
				)
			})
		}),
})}
