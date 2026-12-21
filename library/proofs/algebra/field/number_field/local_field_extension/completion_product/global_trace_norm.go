// global_trace_norm.go — a global element x of E acting on the product of the completions
// above P. Multiplication by its images is a linear endomorphism of the product, factor by
// factor. On the padded image of a global basis b it is the padded image of multiplication by
// x, and coordinates in the padded basis are the images of global coordinates; so the matrix
// of multiplication by x on the product is the image of its matrix on E, and the image of the
// global trace and norm of x are the trace and determinant of multiplication by x on the
// product.

package completion_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/indexed_product_map"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedMultiplication — multiplying the padded image of y in the completions above P by the
// images of x gives the padded image of x·y: at a prime above P the completion map of E is
// multiplicative, and off those primes both sides are zero.
var PaddedMultiplication = paddedMultiplicationThm{family.Add(registry.ProofEntry{
	Name: "PaddedMultiplication",
	Key:  "prop_40c9230814911c69",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x y:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"x ∈ E.carrier",
			"y ∈ E.carrier",
		},
		Conclusion: "indexed_module_map(nf_fibre(F, E, P), " +
			"    «factors», " +
			"    λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x)), " +
			"    «pad»(y)) = " +
			"«pad»(E.mul(x, y))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "pad", Text: "λv:complex. λW:set(complex). " +
				"    COND(W ∈ nf_fibre(F, E, P), adic_map(E, W, v), adic_field(E, W).zero)"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x, y *Expr[Complex],
			extension, xIn, yIn Fact,
		) {
			a.Do(Funext())
			W := a.FixAs[Set[Complex]]("W")
			a.Cases(a.TermAs[Bool]("W ∈ nf_fibre(F, E, P)"))
			a.When(
				"at a prime W above P the completion map of E is multiplicative",
				func(b *Argument, above Fact) {
					upperPrime := b.Have(
						"W is a prime of the number field E",
						"nf_host(E) ∧ nf_prime(E, W)",
						BySets(
							above,
							extension,
							number_field_places.NfExtensionDef.At(F, E),
							number_field_places.NfFibreDef.At(F, E, P)),
					)
					embedding := b.Have(
						"the completion map at W is a ring homomorphism",
						"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
						By(
							upperPrime,
							local_fields.AdicModelChosen.At(E, W),
							local_fields.AdicModelDef.At(
								E,
								W,
								b.TermAs[FieldOps[Complex]]("adic_field(E, W)"),
								b.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
								b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"))),
					)
					ringParts := b.Have(
						"the rings of E and of the completion at W have the fields' carrier and multiplication",
						"field_ring(E).carrier = E.carrier ∧ "+
							"field_ring(E).mul = E.mul ∧ "+
							"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
						By(
							At(field.FieldRingDef.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), b.TermAs[FieldOps[Complex]]("adic_field(E, W)")),
							module_record.RingCarrierDef,
							module_record.RingMulDef),
					)
					b.Show(
						"there the product map multiplies adic_map(E, W, y) "+
							"by adic_map(E, W, x), which is adic_map(E, W, x·y)",
						Simp(
							Fwd(above),
							Fwd(function_module.IndexedModuleMapDef),
							Fwd(module_record.ScalarRestrictionDef),
							Fwd(module_record.RegularModuleDef),
							Fwd(field.FieldRingDef)),
						By(
							ringParts,
							xIn,
							yIn,
							embedding,
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								b.Term("field_ring(E)"),
								b.Term("field_ring(adic_field(E, W))"),
								b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								x,
								y)),
					)
				})
			a.Otherwise(
				"off the primes above P both sides are zero",
				func(b *Argument, off Fact) {
					b.Show(
						"the product map keeps the padding zero",
						Simp(
							Fwd(off),
							Fwd(function_module.IndexedModuleMapDef),
							Fwd(module_record.ScalarRestrictionDef),
							Fwd(module_record.RegularModuleDef),
							Fwd(field.FieldRingDef)),
						Basic(),
					)
				})
		}),
})}

// PaddedCoordinates — for a basis b of E over F, the coordinates of the padded image of x in
// the padded basis of the product of the completions above P are the images at P of the
// coordinates of x in b: at each prime W above P, the completion map takes x = Σᵢ cᵢ·b(i) to
// Σᵢ lift(cᵢ)·b(i), so the padded image of x has the expansion with coefficients the images of
// the cᵢ, which are then its coordinates.
var PaddedCoordinates = paddedCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "PaddedCoordinates",
	Key:  "prop_cff641e5ad00ab31",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀b:(num → complex). ∀x:complex. ∀i:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
				"    regular_module(field_ring(E)), " +
				"    extension_degree(E, F.carrier, E.carrier), " +
				"    b)",
			"x ∈ E.carrier",
			"i < extension_degree(E, F.carrier, E.carrier)",
		},
		Conclusion: "module_basis_coordinates(field_ring(adic_field(F, P)), " +
			"    «product», " +
			"    «paddedSet», " +
			"    «pad»(x), " +
			"    «pad»(b(i))) = " +
			"adic_map(F, P, «coordinates»(i))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "pad", Text: "λv:complex. λW:set(complex). " +
				"    COND(W ∈ nf_fibre(F, E, P), adic_map(E, W, v), adic_field(E, W).zero)"},
			{Name: "basisSet", Text: "{b(j):complex | j:num | j < extension_degree(E, F.carrier, E.carrier)}"},
			{Name: "paddedSet", Text: "{«pad»(b(j)):set(complex) → complex | " +
				"    j:num | " +
				"    j < extension_degree(E, F.carrier, E.carrier)}"},
			{Name: "coordinates", Text: "λj:num. " +
				"    module_basis_coordinates(restrict_ring(field_ring(E), F.carrier), " +
				"        regular_module(field_ring(E)), " +
				"        «basisSet», " +
				"        x, " +
				"        b(j))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			b *Arrow[Nat, Complex],
			x *Expr[Complex],
			extension, prime, basis, xIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			fibre := a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			base := a.Term("restrict_ring(field_ring(E), F.carrier)")
			regular := a.Term("regular_module(field_ring(E))")
			fields := a.Have(
				"F and E are number fields, and E is a field "+
					"extension of F whose ring restricted to F is that of F",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"field_on(F) ∧ "+
					"field_on(E) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"restrict_ring(field_ring(E), F.carrier) = field_ring(F)",
				By(extension, GlobalExtensionBasis.At(F, E)),
			)
			paddedBasis := a.Have(
				"the padded images of b form a basis of the product over the completion at P",
				"indexed_module_basis(field_ring(adic_field(F, P)), "+
					"    «product», "+
					"    extension_degree(E, F.carrier, E.carrier), "+
					"    λi:num. «pad»(b(i)))",
				By(extension, prime, basis, CompletionProductBasis.At(F, E, P, b)),
			)
			lowerEmbedding := a.Have(
				"the completion at P is a commutative ring into which F embeds",
				"comm_ring_on(field_ring(adic_field(F, P))) ∧ "+
					"ring_homomorphism(field_ring(F), field_ring(adic_field(F, P)), adic_map(F, P))",
				By(
					prime,
					fields,
					local_fields.AdicModelChosen.At(F, P),
					local_fields.AdicModelDef.At(
						F,
						P,
						lower,
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)")),
					At(field.RingOn.Inst[Complex](), lower)),
			)
			globalModule := a.Have(
				"E is a module over F",
				"module_on(restrict_ring(field_ring(E), F.carrier), regular_module(field_ring(E)))",
				By(
					fields,
					At(field_extension.SubfieldScalars.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier"))),
			)
			records := a.Have(
				"the restricted ring and the regular module of E carry the elements and operations of F and E",
				"restrict_ring(field_ring(E), F.carrier).carrier = F.carrier ∧ "+
					"regular_module(field_ring(E)).carrier = E.carrier ∧ "+
					"regular_module(field_ring(E)).add = E.add ∧ "+
					"regular_module(field_ring(E)).zero = E.zero ∧ "+
					"regular_module(field_ring(E)).smul = E.mul ∧ "+
					"field_ring(F).carrier = F.carrier",
				By(
					At(field.FieldRingDef.Inst[Complex](), E),
					At(field.FieldRingDef.Inst[Complex](), F),
					At(
						module_record.RestrictRingDef.Inst[Complex](),
						a.Term("field_ring(E)"),
						a.TermAs[Set[Complex]]("F.carrier")),
					At(module_record.RegularModuleDef.Inst[Complex](), a.Term("field_ring(E)")),
					module_record.ModAddDef,
					module_record.ModZeroDef,
					module_record.ModCarrierDef,
					module_record.ModSmulDef,
					module_record.RingAddDef,
					module_record.RingZeroDef,
					module_record.RingCarrierDef,
					module_record.RingMulDef),
			)
			finiteBasis := a.Have(
				"the basis vectors form a finite basis of E over F",
				"finite(«basisSet») ∧ "+
					"module_basis(restrict_ring(field_ring(E), F.carrier), regular_module(field_ring(E)), «basisSet»)",
				By(
					basis,
					At(
						linear_independence.IndexedBasisImage.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						base,
						regular,
						degree,
						b)),
			)
			basisImage := a.Have(
				"the basis vectors are the image of b below [E:F]",
				"«basisSet» = image(b, {i:num | i < extension_degree(E, F.carrier, E.carrier)})",
				BySets(),
			)
			xExpansion := a.Have(
				"x is the combination of the basis vectors with its coordinates",
				"module_sum(E.add, "+
					"    E.zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. E.mul(«coordinates»(i), b(i))) = "+
					"x",
				By(
					basisImage,
					globalModule,
					basis,
					xIn,
					records,
					At(
						module_dimension.IndexedBasisExpansion.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						base,
						regular,
						degree,
						b,
						x)),
			)
			inBasisSet := a.Have(
				"each b(i) with i < [E:F] is one of the basis vectors",
				"∀i:num. i < extension_degree(E, F.carrier, E.carrier) ⇒ b(i) ∈ «basisSet»",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"b(i) is a member of its own image",
						BySets(below))
				}),
			)
			coordinatesIn := a.Have(
				"the coordinates of x lie in F, and the basis vectors in E",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < extension_degree(E, F.carrier, E.carrier)",
					},
					Conclusion: "«coordinates»(i) ∈ F.carrier ∧ b(i) ∈ E.carrier",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"coordinates in a finite basis are scalars, and a basis vector lies in E",
						By(
							inBasisSet,
							below,
							globalModule,
							finiteBasis,
							basis,
							xIn,
							records,
							At(
								module_dimension.BasisCoordinatesSpec.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								base,
								regular,
								c.TermAs[Set[Complex]]("«basisSet»"),
								x),
							At(
								linear_independence.IndexedBasisInCarrier.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								base,
								regular,
								degree,
								b,
								i)),
					)
				}),
			)
			imagesIn := a.Have(
				"their images lie in the completion at P",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < extension_degree(E, F.carrier, E.carrier)",
					},
					Conclusion: "adic_map(F, P, «coordinates»(i)) ∈ field_ring(adic_field(F, P)).carrier",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"the completion map of F takes F into the completion at P",
						By(
							inBasisSet,
							coordinatesIn,
							below,
							lowerEmbedding,
							records,
							At(
								ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(F)"),
								lowerRing,
								c.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"),
								c.TermAs[Complex]("«coordinates»(i)"))),
					)
				}),
			)
			upper := a.Have(
				"at each prime W above P the lift is a ring homomorphism, the image "+
					"of x lies in the completion at W, whose ring has its operations",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "ring_homomorphism(field_ring(adic_field(F, P)), " +
						"    field_ring(adic_field(E, W)), " +
						"    adic_lift(F, E, P, W)) ∧ " +
						"adic_map(E, W, x) ∈ adic_field(E, W).carrier ∧ " +
						"field_ring(adic_field(E, W)).add = adic_field(E, W).add ∧ " +
						"field_ring(adic_field(E, W)).zero = adic_field(E, W).zero ∧ " +
						"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
				},
				Derive(func(c *Argument) {
					W := c.FixAs[Set[Complex]]("W")
					above := c.Assume()
					upperField := c.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					upperPrime := c.Have(
						"W is a prime of E",
						"nf_prime(E, W)",
						BySets(above, number_field_places.NfFibreDef.At(F, E, P)),
					)
					embedding := c.Have(
						"the completion map at W is a ring homomorphism",
						"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W))",
						By(
							upperPrime,
							fields,
							local_fields.AdicModelChosen.At(E, W),
							local_fields.AdicModelDef.At(
								E,
								W,
								upperField,
								c.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"))),
					)
					ringParts := c.Have(
						"the rings of E and of the completion at W carry the fields' elements and operations",
						"field_ring(E).carrier = E.carrier ∧ "+
							"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
							"field_ring(adic_field(E, W)).add = adic_field(E, W).add ∧ "+
							"field_ring(adic_field(E, W)).zero = adic_field(E, W).zero ∧ "+
							"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
						By(
							At(field.FieldRingDef.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), upperField),
							module_record.RingCarrierDef,
							module_record.RingAddDef,
							module_record.RingZeroDef,
							module_record.RingMulDef),
					)
					c.Show(
						"the lift is the chosen ring homomorphism, and the completion map takes x into the completion",
						By(
							above,
							extension,
							prime,
							ringParts,
							embedding,
							xIn,
							At(
								ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								c.Term("field_ring(E)"),
								c.Term("field_ring(adic_field(E, W))"),
								c.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								x),
							local_field_extension.AdicLiftChosen.At(F, E, P, W)),
					)
				}),
			)
			productCarrier := a.Have(
				"the product consists of the tuples in the completions above P that vanish off them",
				"«product».carrier = "+
					"indexed_functions(nf_fibre(F, E, P), "+
					"    λW:set(complex). adic_field(E, W).zero, "+
					"    λW:set(complex). adic_field(E, W).carrier)",
				Simp(
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(module_record.ScalarRestrictionDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(field.FieldRingDef),
					Fwd(module_record.ModCarrierDef)),
				Basic(),
			)
			images := a.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). adic_map(E, W, x)")
			zeros := a.TermAs[Fun[Set[Complex], Complex]]("λW:set(complex). adic_field(E, W).zero")
			paddedIn := a.Have(
				"so the padded image of x lies in the product",
				"«pad»(x) ∈ «product».carrier",
				By(
					upper,
					productCarrier,
					indexed_functions.OverrideIndexedFunctions.At(
						fibre,
						images,
						zeros,
						a.TermAs[Fun2[Set[Complex], Complex, Bool]]("λW:set(complex). adic_field(E, W).carrier")),
					functions.OverrideOnDef.At(fibre, images, zeros)),
			)
			expansion := a.Have(
				"at each prime W above P the padded image of x expands in "+
					"the padded basis with the images of the coordinates of x",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "«pad»(x, W) = " +
						"module_sum(field_ring(adic_field(E, W)).add, " +
						"    field_ring(adic_field(E, W)).zero, " +
						"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
						"    λi:num. " +
						"        field_ring(adic_field(E, W)).mul( " +
						"            adic_lift(F, E, P, W, adic_map(F, P, «coordinates»(i))), «pad»(b(i), W)))",
				},
				Derive(func(c *Argument) {
					W := c.FixAs[Set[Complex]]("W")
					above := c.Assume()
					combination := c.Have(
						"the completion map at W takes x, the combination of the basis, "+
							"to the combination of the images with lifted coefficients",
						"adic_map(E, W, x) = "+
							"module_sum(adic_field(E, W).add, "+
							"    adic_field(E, W).zero, "+
							"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
							"    λi:num. "+
							"        adic_field(E, W).mul(adic_lift(F, E, P, W, adic_map(F, P, «coordinates»(i))), "+
							"            adic_map(E, W, b(i))))",
						By(
							coordinatesIn,
							xExpansion,
							above,
							extension,
							prime,
							CompletionMapCombination.At(F, E, P, W, b, c.TermAs[Fun[Nat, Complex]]("«coordinates»"))),
					)
					unfolded := c.Simplified(combination, Fwd(field.FieldRingDef))
					c.Show(
						"at W the padded images are the images, and the ring of the completion has its operations",
						Simp(
							Fwd(above),
							Fwd(field.FieldRingDef),
							Fwd(module_record.RingAddDef),
							Fwd(module_record.RingZeroDef),
							Fwd(module_record.RingMulDef)),
						By(unfolded),
					)
				}),
			)
			a.Show(
				"so the coordinates of the padded image of x are the images of the coordinates of x",
				By(
					expansion,
					upper,
					imagesIn,
					paddedIn,
					lowerEmbedding,
					paddedBasis,
					At(
						a.Ctx().AtTypeVars(
							indexed_product_map.ProductExpansionCoordinates,
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindI[Set[Complex]]()),
						lowerRing,
						fibre,
						a.Term("λW:set(complex). field_ring(adic_field(E, W))"),
						a.TermAs[Fun2[Set[Complex], Complex, Complex]]("λW:set(complex). adic_lift(F, E, P, W)"),
						degree,
						a.TermAs[Fun2[Nat, Set[Complex], Complex]]("λi:num. «pad»(b(i))"),
						a.TermAs[Fun[Set[Complex], Complex]]("«pad»(x)"),
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, «coordinates»(i))"))),
			)
		}),
})}

// CompletionProductMultiplication — multiplication by the images of a global element x is a
// linear endomorphism of the product of the completions above P over the completion at P,
// acting at each W as multiplication by the image of x in the completion at W: the lift makes
// each completion at W an algebra over the completion at P.
var CompletionProductMultiplication = completionProductMultiplicationThm{family.Add(registry.ProofEntry{
	Name: "CompletionProductMultiplication",
	Key:  "prop_8bebd0f9f9ef96de",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ E.carrier",
		},
		Conclusion: "module_homomorphism(field_ring(adic_field(F, P)), " +
			"    «product», " +
			"    «product», " +
			"    «multiplication») ∧ " +
			"(∀W:set(complex). " +
			"    W ∈ nf_fibre(F, E, P) ⇒ " +
			"    adic_map(E, W, x) ∈ adic_field(E, W).carrier ∧ " +
			"    module_homomorphism(field_ring(adic_field(F, P)), " +
			"        «factors»(W), " +
			"        «factors»(W), " +
			"        adic_field(E, W).mul(adic_map(E, W, x))))",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "multiplication", Text: "indexed_module_map(nf_fibre(F, E, P), " +
				"    «factors», " +
				"    λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x)))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, xIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			hosts := a.Have(
				"F and E are number fields",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, number_field_places.NfExtensionDef.At(F, E)),
			)
			lowerField := a.Have(
				"the completion at P is a field",
				"field_on(adic_field(F, P))",
				By(
					hosts,
					prime,
					local_fields.AdicModelChosen.At(F, P),
					local_fields.AdicModelDef.At(
						F,
						P,
						lower,
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
			)
			factorwise := a.Have(
				"at each prime W above P the image of x lies in the completion "+
					"at W, and multiplying by it is linear over the completion at P",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "adic_map(E, W, x) ∈ adic_field(E, W).carrier ∧ " +
						"module_homomorphism(field_ring(adic_field(F, P)), " +
						"    «factors»(W), " +
						"    «factors»(W), " +
						"    adic_field(E, W).mul(adic_map(E, W, x)))",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					upperField := b.TermAs[FieldOps[Complex]]("adic_field(E, W)")
					upperRing := b.Term("field_ring(adic_field(E, W))")
					upperPrime := b.Have(
						"W is a prime of E",
						"nf_prime(E, W)",
						BySets(above, number_field_places.NfFibreDef.At(F, E, P)),
					)
					embeddings := b.Have(
						"the completion map of E and the lift are ring homomorphisms into the completion at W",
						"ring_homomorphism(field_ring(E), field_ring(adic_field(E, W)), adic_map(E, W)) ∧ "+
							"ring_homomorphism(field_ring(adic_field(F, P)), "+
							"    field_ring(adic_field(E, W)), "+
							"    adic_lift(F, E, P, W))",
						By(
							upperPrime,
							above,
							hosts,
							extension,
							prime,
							local_fields.AdicModelChosen.At(E, W),
							local_fields.AdicModelDef.At(
								E,
								W,
								upperField,
								b.TermAs[Fun[Complex, Int]]("adic_order(E, W)"),
								b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)")),
							local_field_extension.AdicLiftChosen.At(F, E, P, W)),
					)
					ringParts := b.Have(
						"the rings of E and of the completion at W carry the fields' elements and multiplication",
						"field_ring(E).carrier = E.carrier ∧ "+
							"field_ring(adic_field(E, W)).carrier = adic_field(E, W).carrier ∧ "+
							"field_ring(adic_field(E, W)).mul = adic_field(E, W).mul",
						By(
							At(field.FieldRingDef.Inst[Complex](), E),
							At(field.FieldRingDef.Inst[Complex](), upperField),
							module_record.RingCarrierDef,
							module_record.RingMulDef),
					)
					imageIn := b.Have(
						"the image of x lies in the completion at W",
						"adic_map(E, W, x) ∈ field_ring(adic_field(E, W)).carrier",
						By(
							ringParts,
							xIn,
							embeddings,
							At(
								ring_homomorphism.MapIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								b.Term("field_ring(E)"),
								upperRing,
								b.TermAs[Fun[Complex, Complex]]("adic_map(E, W)"),
								x)),
					)
					b.Show(
						"multiplication by an element of the completion at W "+
							"is linear over the completion at P through the lift",
						By(
							imageIn,
							ringParts,
							embeddings,
							At(
								hom_module.ScalarRestrictedProductLinear.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								lowerRing,
								upperRing,
								b.TermAs[Fun[Complex, Complex]]("adic_lift(F, E, P, W)"),
								b.TermAs[Complex]("adic_map(E, W, x)"))),
					)
				}),
			)
			a.Show(
				"so multiplication by the images of x is linear on the product, factor by factor",
				By(
					lowerField,
					factorwise,
					hosts,
					extension,
					prime,
					xIn,
					At(field.RingOn.Inst[Complex](), lower),
					At(
						function_module.IndexedMapHom.Inst(
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindC[Complex](),
							TypeBinder.BindI[Set[Complex]]()),
						lowerRing,
						a.TermAs[Set[Set[Complex]]]("nf_fibre(F, E, P)"),
						a.Term("«factors»"),
						a.Term("«factors»"),
						a.TermAs[Fun2[Set[Complex], Complex, Complex]](
							"λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x))"))),
			)
		}),
})}

// GlobalTraceInProduct — the image at P of the trace of x from E to F is the trace of
// multiplication by x on the product of the completions above P: in a basis b of E over F and
// in its padded image, a basis of the product, both traces are sums of diagonal coordinates,
// and the diagonal coordinates of the product are the images of the global ones.
var GlobalTraceInProduct = globalTraceInProductThm{family.Add(registry.ProofEntry{
	Name: "GlobalTraceInProduct",
	Key:  "prop_e1d85eafc30bd5f4",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ E.carrier",
		},
		Conclusion: "adic_map(F, P, field_trace(E, F.carrier, x)) = " +
			"module_trace(field_ring(adic_field(F, P)), «product», «multiplication»)",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "multiplication", Text: "indexed_module_map(nf_fibre(F, E, P), " +
				"    «factors», " +
				"    λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x)))"},
			{Name: "pad", Text: "λv:complex. λW:set(complex). " +
				"    COND(W ∈ nf_fibre(F, E, P), adic_map(E, W, v), adic_field(E, W).zero)"},
			{Name: "globalDiagonal", Text: "λb:(num → complex). λi:num. " +
				"    module_basis_coordinates(restrict_ring(field_ring(E), F.carrier), " +
				"        regular_module(field_ring(E)), " +
				"        {b(i):complex | i:num | i < extension_degree(E, F.carrier, E.carrier)}, " +
				"        E.mul(x, b(i)), " +
				"        b(i))"},
			{Name: "productDiagonal", Text: "λb:(num → complex). λi:num. " +
				"    module_basis_coordinates(field_ring(adic_field(F, P)), " +
				"        «product», " +
				"        {«pad»(b(i)):set(complex) → complex | " +
				"            i:num | " +
				"            i < extension_degree(E, F.carrier, E.carrier)}, " +
				"        «multiplication»(«pad»(b(i))), " +
				"        «pad»(b(i)))"},
		},
	},
		func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			extension, prime, xIn Fact,
		) {
			lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
			lowerRing := a.Term("field_ring(adic_field(F, P))")
			degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
			segment := a.TermAs[Set[Nat]]("{i:num | i < extension_degree(E, F.carrier, E.carrier)}")
			base := a.Term("restrict_ring(field_ring(E), F.carrier)")
			regular := a.Term("regular_module(field_ring(E))")
			fields := a.Have(
				"F and E are number fields, and E is a field "+
					"extension of F whose ring restricted to F is that of F",
				"nf_host(F) ∧ "+
					"nf_host(E) ∧ "+
					"field_on(F) ∧ "+
					"field_on(E) ∧ "+
					"subfield(E, F.carrier) ∧ "+
					"restrict_ring(field_ring(E), F.carrier) = field_ring(F)",
				By(extension, GlobalExtensionBasis.At(F, E)),
			)
			b, basis := a.ObtainAs[Fun[Nat, Complex]](
				"choose a basis b of E over F",
				"∃b:(num → complex). "+
					"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), "+
					"        regular_module(field_ring(E)), "+
					"        extension_degree(E, F.carrier, E.carrier), "+
					"        b)",
				By(extension, GlobalExtensionBasis.At(F, E)),
				Named("b"),
			)
			globalLinear := a.Have(
				"E is a module over F, and multiplication by x is F-linear",
				"module_on(restrict_ring(field_ring(E), F.carrier), regular_module(field_ring(E))) ∧ "+
					"module_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
					"    regular_module(field_ring(E)), "+
					"    regular_module(field_ring(E)), "+
					"    E.mul(x))",
				By(
					fields,
					xIn,
					At(field_extension.SubfieldScalars.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier")),
					At(
						field_extension.MultiplicationLinear.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier"), x)),
			)
			productLinear := a.Have(
				"the product is a module over the completion at P, and multiplication by x is linear on it",
				"module_on(field_ring(adic_field(F, P)), «product») ∧ "+
					"module_homomorphism(field_ring(adic_field(F, P)), «product», «product», «multiplication»)",
				By(
					extension,
					prime,
					xIn,
					CompletionProductDim.At(F, E, P),
					At(CompletionProductMultiplication, F, E, P, x)),
			)
			paddedBasis := a.Have(
				"the padded images of b form a basis of the product",
				"indexed_module_basis(field_ring(adic_field(F, P)), "+
					"    «product», "+
					"    extension_degree(E, F.carrier, E.carrier), "+
					"    λi:num. «pad»(b(i)))",
				By(extension, prime, basis, CompletionProductBasis.At(F, E, P, b)),
			)
			globalDiagonalTrace := a.Have(
				"the trace of x is the sum of the diagonal coordinates of multiplication by x in b, which lie in F",
				"field_trace(E, F.carrier, x) = "+
					"module_sum(restrict_ring(field_ring(E), F.carrier).add, "+
					"    restrict_ring(field_ring(E), F.carrier).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    «globalDiagonal»(b)) ∧ "+
					"(∀i:num. "+
					"    i < extension_degree(E, F.carrier, E.carrier) ⇒ "+
					"    «globalDiagonal»(b, i) ∈ restrict_ring(field_ring(E), F.carrier).carrier)",
				By(
					globalLinear,
					basis,
					At(
						a.Ctx().AtTypeVars(
							indexed_product_map.IndexedBasisTrace, TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						base,
						regular,
						degree,
						b,
						a.TermAs[Fun[Complex, Complex]]("E.mul(x)")),
					At(field_trace.FieldTraceDef.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier"), x)),
			)
			productDiagonalTrace := a.Have(
				"the trace on the product is the sum of the diagonal coordinates in the padded basis",
				"module_trace(field_ring(adic_field(F, P)), «product», «multiplication») = "+
					"module_sum(field_ring(adic_field(F, P)).add, "+
					"    field_ring(adic_field(F, P)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    «productDiagonal»(b))",
				By(
					productLinear,
					paddedBasis,
					At(
						a.Ctx().AtTypeVars(
							indexed_product_map.IndexedBasisTrace,
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
						lowerRing,
						a.Term("«product»"),
						degree,
						a.TermAs[Fun2[Nat, Set[Complex], Complex]]("λi:num. «pad»(b(i))"),
						a.TermAs[Fun2[Fun[Set[Complex], Complex], Set[Complex], Complex]]("«multiplication»"))),
			)
			diagonalsTransported := a.Have(
				"each diagonal coordinate in the padded basis is the image of the global one",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i < extension_degree(E, F.carrier, E.carrier)",
					},
					Conclusion: "«productDiagonal»(b, i) = adic_map(F, P, «globalDiagonal»(b, i))",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					regularCarrier := c.Have(
						"the regular module of E has the elements of E",
						"regular_module(field_ring(E)).carrier = E.carrier",
						By(
							At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(E)")),
							At(field.FieldRingDef.Inst[Complex](), E),
							module_record.ModCarrierDef,
							module_record.RingCarrierDef),
					)
					productsIn := c.Have(
						"b(i) and x·b(i) lie in E",
						"b(i) ∈ E.carrier ∧ E.mul(x, b(i)) ∈ E.carrier",
						By(
							below,
							regularCarrier,
							globalLinear,
							basis,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								base,
								regular,
								degree,
								b,
								i),
							At(
								module_homomorphism.ModuleHomomorphismDef.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
								base,
								regular,
								regular,
								c.TermAs[Fun[Complex, Complex]]("E.mul(x)"))),
					)
					multiplied := c.Have(
						"multiplying the padded image of b(i) by x gives the padded image of x·b(i)",
						"«multiplication»(«pad»(b(i))) = «pad»(E.mul(x, b(i)))",
						By(productsIn, extension, xIn, At(PaddedMultiplication, F, E, P, x, c.TermAs[Complex]("b(i)"))),
					)
					c.Show(
						"whose coordinates in the padded basis are the images of those of x·b(i)",
						By(
							below,
							multiplied,
							productsIn,
							extension,
							prime,
							basis,
							paddedBasis,
							At(PaddedCoordinates, F, E, P, b, c.TermAs[Complex]("E.mul(x, b(i))"))),
					)
				}),
			)
			inSegment := a.Have(
				"so they agree at each index of the segment",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)}",
					},
					Conclusion: "adic_map(F, P, «globalDiagonal»(b, i)) = «productDiagonal»(b, i)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					inSeg := c.Assume()
					c.Show(
						"an index of the segment is below [E:F]",
						BySets(diagonalsTransported, inSeg))
				}),
			)
			restrictedEmbedding := a.Have(
				"the completion map at P is a ring homomorphism on F, the ring of E restricted to F",
				"ring_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
					"    field_ring(adic_field(F, P)), "+
					"    adic_map(F, P))",
				By(
					fields,
					prime,
					local_fields.AdicModelChosen.At(F, P),
					local_fields.AdicModelDef.At(
						F,
						P,
						lower,
						a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
			)
			diagonalInBase := a.Have(
				"the global diagonal coordinates lie in F",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < extension_degree(E, F.carrier, E.carrier)}",
					},
					Conclusion: "«globalDiagonal»(b, i) ∈ restrict_ring(field_ring(E), F.carrier).carrier",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					inSeg := c.Assume()
					c.Show(
						"the diagonal coordinates below [E:F] lie in F",
						BySets(inSeg, globalDiagonalTrace))
				}),
			)
			imageOfSum := a.Have(
				"the completion map takes the sum of the global diagonal coordinates to the sum of their images",
				"adic_map(F, "+
					"    P, "+
					"    module_sum(restrict_ring(field_ring(E), F.carrier).add, "+
					"        restrict_ring(field_ring(E), F.carrier).zero, "+
					"        {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"        «globalDiagonal»(b))) = "+
					"module_sum(field_ring(adic_field(F, P)).add, "+
					"    field_ring(adic_field(F, P)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. adic_map(F, P, «globalDiagonal»(b, i)))",
				By(
					num_segment.FiniteBelowStrict.At(degree),
					diagonalInBase,
					restrictedEmbedding,
					At(
						ring_homomorphism.MapSum.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindD[Nat]()),
						base,
						lowerRing,
						a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"),
						segment,
						a.TermAs[Fun[Nat, Complex]]("«globalDiagonal»(b)"))),
			)
			sumsAgree := a.Have(
				"which is the sum of the diagonal coordinates in the padded basis",
				"module_sum(field_ring(adic_field(F, P)).add, "+
					"    field_ring(adic_field(F, P)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    λi:num. adic_map(F, P, «globalDiagonal»(b, i))) = "+
					"module_sum(field_ring(adic_field(F, P)).add, "+
					"    field_ring(adic_field(F, P)).zero, "+
					"    {i:num | i < extension_degree(E, F.carrier, E.carrier)}, "+
					"    «productDiagonal»(b))",
				By(
					diagonalsTransported,
					inSegment,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[Complex]]("field_ring(adic_field(F, P)).add"),
						a.TermAs[Complex]("field_ring(adic_field(F, P)).zero"),
						segment,
						a.TermAs[Fun[Nat, Complex]]("λi:num. adic_map(F, P, «globalDiagonal»(b, i))"),
						a.TermAs[Fun[Nat, Complex]]("«productDiagonal»(b)"))),
			)
			a.Show(
				"so the image of the trace of x is the trace on the product",
				By(imageOfSum, productDiagonalTrace, sumsAgree, globalDiagonalTrace),
			)
		}),
})}

// GlobalNormInProduct — the image at P of the norm of x from E to F is the determinant of
// multiplication by x on the product of the completions above P: in a basis b of E over F the
// norm is the determinant of the matrix of multiplication by x; in the padded basis of the
// product the matrix of multiplication by x is its image at P, and the completion map carries
// the determinant of a matrix to the determinant of its image.
var GlobalNormInProduct = globalNormInProductThm{family.Add(registry.ProofEntry{
	Name: "GlobalNormInProduct",
	Key:  "prop_d36632a0a77b4bda",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ E.carrier",
		},
		Conclusion: "adic_map(F, P, field_norm(field_ring(E), F.carrier, x)) = " +
			"module_determinant(field_ring(adic_field(F, P)), «product», «multiplication»)",
		Abbrev: Abbrev{
			{Name: "factors", Text: "λW:set(complex). " +
				"    scalar_restriction(adic_lift(F, E, P, W), regular_module(field_ring(adic_field(E, W))))"},
			{Name: "product", Text: "indexed_product_module(nf_fibre(F, E, P), «factors»)"},
			{Name: "multiplication", Text: "indexed_module_map(nf_fibre(F, E, P), " +
				"    «factors», " +
				"    λW:set(complex). adic_field(E, W).mul(adic_map(E, W, x)))"},
			{Name: "pad", Text: "λv:complex. λW:set(complex). " +
				"    COND(W ∈ nf_fibre(F, E, P), adic_map(E, W, v), adic_field(E, W).zero)"},
			{Name: "globalMatrix", Text: "λb:(num → complex). " +
				"    module_basis_matrix(restrict_ring(field_ring(E), F.carrier), " +
				"        regular_module(field_ring(E)), " +
				"        extension_degree(E, F.carrier, E.carrier), " +
				"        b, " +
				"        E.mul(x))"},
			{Name: "productMatrix", Text: "λb:(num → complex). " +
				"    module_basis_matrix(field_ring(adic_field(F, P)), " +
				"        «product», " +
				"        extension_degree(E, F.carrier, E.carrier), " +
				"        λi:num. «pad»(b(i)), " +
				"        «multiplication»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// In the padded basis the matrix of multiplication by x on the product is the image at P
			// of its matrix in b: its (i, j) entry is the coordinate of the padded image of x·b(j),
			// the image of the coordinate of x·b(j), and outside the block both are zero.
			matrixTransport := ctx.Lemma(Statement{
				Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀x:complex. ∀b:(num → complex).",
				Hypotheses: []string{
					"nf_extension(F, E)",
					"nf_prime(F, P)",
					"x ∈ E.carrier",
					"indexed_module_basis(restrict_ring(field_ring(E), F.carrier), " +
						"    regular_module(field_ring(E)), " +
						"    extension_degree(E, F.carrier, E.carrier), " +
						"    b)",
				},
				Conclusion: "«productMatrix»(b) = λi:num. λj:num. adic_map(F, P, «globalMatrix»(b, i, j))",
			},
				func(
					a *Argument,
					F, E *Expr[FieldOps[Complex]],
					P *Expr[Set[Complex]],
					x *Expr[Complex],
					b *Arrow[Nat, Complex],
					extension, prime, xIn, basis Fact,
				) {
					base := a.Term("restrict_ring(field_ring(E), F.carrier)")
					regular := a.Term("regular_module(field_ring(E))")
					degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
					fields := a.Have(
						"F is a number field and E a field extension of it whose ring restricted to F is that of F",
						"nf_host(F) ∧ "+
							"field_on(E) ∧ "+
							"subfield(E, F.carrier) ∧ "+
							"restrict_ring(field_ring(E), F.carrier) = field_ring(F)",
						By(extension, GlobalExtensionBasis.At(F, E)),
					)
					multiplicationLinear := a.Have(
						"multiplication by x is F-linear on E",
						"module_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
							"    regular_module(field_ring(E)), "+
							"    regular_module(field_ring(E)), "+
							"    E.mul(x))",
						By(
							fields,
							xIn,
							At(
								field_extension.MultiplicationLinear.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier"), x)),
					)
					restrictedEmbedding := a.Have(
						"the completion map at P is a ring homomorphism on F, the ring of E restricted to F",
						"ring_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
							"    field_ring(adic_field(F, P)), "+
							"    adic_map(F, P))",
						By(
							fields,
							prime,
							local_fields.AdicModelChosen.At(F, P),
							local_fields.AdicModelDef.At(
								F,
								P,
								a.TermAs[FieldOps[Complex]]("adic_field(F, P)"),
								a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
					)
					zeroKept := a.Have(
						"so it takes the zero of F to zero",
						"adic_map(F, P, restrict_ring(field_ring(E), F.carrier).zero) = field_ring(adic_field(F, P)).zero",
						By(
							restrictedEmbedding,
							At(
								ring_homomorphism.MapZero.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								base,
								a.Term("field_ring(adic_field(F, P))"),
								a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
					)
					a.Do(Funext())
					i := a.FixAs[Nat]("i")
					j := a.FixAs[Nat]("j")
					a.Cases(a.TermAs[Bool](
						"i < extension_degree(E, F.carrier, E.carrier) ∧ j < extension_degree(E, F.carrier, E.carrier)"))
					a.When(
						"inside the block the (i, j) entry is the padded-basis coordinate of the padded image of x·b(j)",
						func(c *Argument, inside Fact) {
							regularCarrier := c.Have(
								"the regular module of E has the elements of E",
								"regular_module(field_ring(E)).carrier = E.carrier",
								By(
									At(module_record.RegularModuleDef.Inst[Complex](), c.Term("field_ring(E)")),
									At(field.FieldRingDef.Inst[Complex](), E),
									module_record.ModCarrierDef,
									module_record.RingCarrierDef),
							)
							productsIn := c.Have(
								"b(j) and x·b(j) lie in E",
								"b(j) ∈ E.carrier ∧ E.mul(x, b(j)) ∈ E.carrier",
								By(
									regularCarrier,
									inside,
									basis,
									multiplicationLinear,
									At(
										linear_independence.IndexedBasisInCarrier.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
										base,
										regular,
										degree,
										b,
										j),
									At(
										module_homomorphism.ModuleHomomorphismDef.Inst(
											TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
										base,
										regular,
										regular,
										c.TermAs[Fun[Complex, Complex]]("E.mul(x)"))),
							)
							multiplied := c.Have(
								"multiplying the padded image of b(j) by x gives the padded image of x·b(j)",
								"«multiplication»(«pad»(b(j))) = «pad»(E.mul(x, b(j)))",
								By(productsIn, extension, xIn, At(PaddedMultiplication, F, E, P, x, b.Apply(j))),
							)
							c.Show(
								"whose coordinates are the images of those of x·b(j)",
								Simp(Fwd(inside), Fwd(linear_determinant.ModuleBasisMatrixDef)),
								By(
									multiplied,
									inside,
									productsIn,
									extension,
									prime,
									basis,
									At(PaddedCoordinates, F, E, P, b, c.TermAs[Complex]("E.mul(x, b(j))"), i)),
							)
						})
					a.Otherwise(
						"outside the block both entries are zero, which the completion map keeps",
						func(c *Argument, outside Fact) {
							c.Show(
								"the completion map takes zero to zero",
								Simp(Fwd(outside), Fwd(linear_determinant.ModuleBasisMatrixDef)),
								By(zeroKept),
							)
						})
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				F, E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				x *Expr[Complex],
				extension, prime, xIn Fact,
			) {
				lower := a.TermAs[FieldOps[Complex]]("adic_field(F, P)")
				lowerRing := a.Term("field_ring(adic_field(F, P))")
				base := a.Term("restrict_ring(field_ring(E), F.carrier)")
				regular := a.Term("regular_module(field_ring(E))")
				degree := a.TermAs[Nat]("extension_degree(E, F.carrier, E.carrier)")
				fields := a.Have(
					"F is a number field and E a field extension of it whose ring restricted to F is that of F",
					"nf_host(F) ∧ "+
						"field_on(E) ∧ "+
						"subfield(E, F.carrier) ∧ "+
						"restrict_ring(field_ring(E), F.carrier) = field_ring(F)",
					By(extension, GlobalExtensionBasis.At(F, E)),
				)
				b, basis := a.ObtainAs[Fun[Nat, Complex]](
					"choose a basis b of E over F",
					"∃b:(num → complex). "+
						"    indexed_module_basis(restrict_ring(field_ring(E), F.carrier), "+
						"        regular_module(field_ring(E)), "+
						"        extension_degree(E, F.carrier, E.carrier), "+
						"        b)",
					By(extension, GlobalExtensionBasis.At(F, E)),
					Named("b"),
				)
				globalLinear := a.Have(
					"E is a module over F, and multiplication by x is F-linear",
					"module_on(restrict_ring(field_ring(E), F.carrier), regular_module(field_ring(E))) ∧ "+
						"module_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
						"    regular_module(field_ring(E)), "+
						"    regular_module(field_ring(E)), "+
						"    E.mul(x))",
					By(
						fields,
						xIn,
						At(field_extension.SubfieldScalars.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier")),
						At(
							field_extension.MultiplicationLinear.Inst[Complex](), E, a.TermAs[Set[Complex]]("F.carrier"), x)),
				)
				lowerEmbedding := a.Have(
					"the completion at P is a field, and the completion map is a ring homomorphism on F",
					"field_on(adic_field(F, P)) ∧ "+
						"ring_homomorphism(restrict_ring(field_ring(E), F.carrier), "+
						"    field_ring(adic_field(F, P)), "+
						"    adic_map(F, P))",
					By(
						fields,
						prime,
						local_fields.AdicModelChosen.At(F, P),
						local_fields.AdicModelDef.At(
							F,
							P,
							lower,
							a.TermAs[Fun[Complex, Int]]("adic_order(F, P)"),
							a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"))),
				)
				productLinear := a.Have(
					"the product is a module over the completion at P, and multiplication by x is linear on it",
					"module_on(field_ring(adic_field(F, P)), «product») ∧ "+
						"module_homomorphism(field_ring(adic_field(F, P)), «product», «product», «multiplication»)",
					By(
						extension,
						prime,
						xIn,
						CompletionProductDim.At(F, E, P),
						At(CompletionProductMultiplication, F, E, P, x)),
				)
				paddedBasis := a.Have(
					"the padded images of b form a basis of the product",
					"indexed_module_basis(field_ring(adic_field(F, P)), "+
						"    «product», "+
						"    extension_degree(E, F.carrier, E.carrier), "+
						"    λi:num. «pad»(b(i)))",
					By(extension, prime, basis, CompletionProductBasis.At(F, E, P, b)),
				)
				globalNorm := a.Have(
					"the norm of x is the determinant of the matrix of multiplication by x in b",
					"field_norm(field_ring(E), F.carrier, x) = "+
						"determinant(restrict_ring(field_ring(E), F.carrier), "+
						"    extension_degree(E, F.carrier, E.carrier), "+
						"    «globalMatrix»(b))",
					By(
						fields,
						xIn,
						basis,
						At(
							field_norm.FieldNormFromBasis.Inst[Complex](),
							E,
							a.TermAs[Set[Complex]]("F.carrier"),
							x,
							degree,
							b)),
				)
				productDeterminant := a.Have(
					"the determinant on the product is that of the matrix in the padded basis",
					"module_determinant(field_ring(adic_field(F, P)), «product», «multiplication») = "+
						"determinant(field_ring(adic_field(F, P)), "+
						"    extension_degree(E, F.carrier, E.carrier), "+
						"    «productMatrix»(b))",
					By(
						lowerEmbedding,
						productLinear,
						paddedBasis,
						At(
							linear_determinant.LinearDeterminantFromBasis.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Set[Complex], Complex]]()),
							lower,
							a.Term("«product»"),
							a.TermAs[Fun2[Fun[Set[Complex], Complex], Set[Complex], Complex]]("«multiplication»"),
							degree,
							a.TermAs[Fun2[Nat, Set[Complex], Complex]]("λi:num. «pad»(b(i))"))),
				)
				globalMatrixOver := a.Have(
					"the matrix of multiplication by x in b has its entries in F",
					"matrix_over(restrict_ring(field_ring(E), F.carrier), "+
						"    extension_degree(E, F.carrier, E.carrier), "+
						"    «globalMatrix»(b))",
					By(
						globalLinear,
						basis,
						At(
							linear_determinant.ModuleBasisMatrixOver.Inst(
								TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
							base,
							regular,
							degree,
							b,
							a.TermAs[Fun[Complex, Complex]]("E.mul(x)"))),
				)
				matricesAgree := a.Have(
					"the matrix in the padded basis is the image of the matrix in b",
					"«productMatrix»(b) = λi:num. λj:num. adic_map(F, P, «globalMatrix»(b, i, j))",
					By(extension, prime, xIn, basis, At(matrixTransport, F, E, P, x, b)),
				)
				determinantMapped := a.Have(
					"the completion map carries the determinant of the global matrix to that of its image",
					"adic_map(F, "+
						"    P, "+
						"    determinant(restrict_ring(field_ring(E), F.carrier), "+
						"        extension_degree(E, F.carrier, E.carrier), "+
						"        «globalMatrix»(b))) = "+
						"determinant(field_ring(adic_field(F, P)), "+
						"    extension_degree(E, F.carrier, E.carrier), "+
						"    «productMatrix»(b))",
					By(
						matricesAgree,
						globalMatrixOver,
						lowerEmbedding,
						At(
							determinant.DeterminantRingMap.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
							base,
							lowerRing,
							a.TermAs[Fun[Complex, Complex]]("adic_map(F, P)"),
							degree,
							a.TermAs[Fun2[Nat, Nat, Complex]]("«globalMatrix»(b)"))),
				)
				a.Show(
					"so the image of the norm of x is the determinant on the product",
					By(determinantMapped, globalNorm, productDeterminant),
				)
			})
		}),
})}
