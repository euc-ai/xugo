// basis_coordinates.go — an element of L, or of an extension E of K inside
// L, read in a basis over the subfield: its coordinates lie in the subfield,
// and it is their combination with the basis vectors in the operations of L.

package field_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/registry"
)

// SubfieldBasisExpansion — an element y of L is the combination of a basis
// e of L over a subfield T with its coordinates, which lie in T, the basis
// vectors lying in L: the expansion of y in the basis of the vector space L
// over T, read in the operations of the field.
var SubfieldBasisExpansion = subfieldBasisExpansionThm{family.Add(registry.ProofEntry{
	Name: "SubfieldBasisExpansion",
	Key:  "prop_2357f5f15b626316",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀T:set(A). ∀n:num. ∀e:(num → A). ∀y:A.",
		Hypotheses: []string{
			"subfield(L, T)",
			"indexed_module_basis(«scalarsOn»(T), regular_module(field_ring(L)), n, e)",
			"y ∈ L.carrier",
		},
		Conclusion: "(∀i:num. i < n ⇒ «coordinates»(i) ∈ T ∧ e(i) ∈ L.carrier) ∧ " +
			"module_sum(L.add, L.zero, {i:num | i < n}, λi:num. «coordinates»(i) * e(i)) = y",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "λi:num. " +
				"    module_basis_coordinates(«scalarsOn»(T), " +
				"        regular_module(field_ring(L)), " +
				"        {e(i):A | i:num | i < n}, " +
				"        y, " +
				"        e(i))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		T *Expr[Set[A]],
		n *Expr[Nat],
		e *Arrow[Nat, A],
		y *Expr[A],
		h Fact,
	) {
		scalars := a.TermAs[module_record.RingOps[A]]("«scalarsOn»(T)")
		space := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
		basisVectors := a.TermAs[Set[A]]("{e(i):A | i:num | i < n}")
		vectorSpace := a.Have(
			"L is a vector space over T",
			"module_on(«scalarsOn»(T), regular_module(field_ring(L)))",
			By(L, h, SubfieldScalars.At(a.TermAs[FieldOps[A]]("L"), T)),
		)
		operations := a.Have(
			"the regular module has the field's carrier, sum and product, and the scalars are T",
			"regular_module(field_ring(L)).carrier = L.carrier ∧ "+
				"regular_module(field_ring(L)).add = L.add ∧ "+
				"regular_module(field_ring(L)).zero = L.zero ∧ "+
				"regular_module(field_ring(L)).smul = L.mul ∧ "+
				"«scalarsOn»(T).carrier = T",
			By(
				module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)")),
				field.FieldRingDef.At(a.TermAs[FieldOps[A]]("L")),
				module_record.RestrictRingDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"), T)),
		)
		vectorIn := a.Have(
			"y is a vector of the regular module",
			"y ∈ regular_module(field_ring(L)).carrier",
			By(h, operations),
		)
		basisSet := a.Have(
			"the basis vectors form a finite basis",
			"finite({e(i):A | i:num | i < n}) ∧ "+
				"module_basis(«scalarsOn»(T), regular_module(field_ring(L)), {e(i):A | i:num | i < n})",
			By(h, linear_independence.IndexedBasisImage.At(scalars, space, n, e)),
		)
		coordinateData := a.Have(
			"each coordinate lies in T and each basis vector in L",
			"∀i:num. i < n ⇒ «coordinates»(i) ∈ T ∧ e(i) ∈ L.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				basisVector := b.Have(
					"e(i) is one of the basis vectors",
					"e(i) ∈ {e(k):A | k:num | k < n}",
					BySets(below),
				)
				scalarIn := b.Have(
					"the coordinate of y at e(i) is a scalar",
					"«coordinates»(i) ∈ «scalarsOn»(T).carrier",
					By(
						basisVector,
						basisSet,
						vectorIn,
						At(module_dimension.BasisCoordinatesSpec.Read(vectorSpace), basisVectors, y)),
				)
				b.Show(
					"the scalars are T, and the vectors are the elements of L",
					By(
						below,
						h,
						operations,
						scalarIn,
						linear_independence.IndexedBasisInCarrier.At(
							scalars,
							space,
							n,
							e,
							i)))
			}),
		)
		basisImage := a.Have(
			"the image of the indexing map is the basis",
			"image(e, {i:num | i < n}) = {e(i):A | i:num | i < n}",
			BySets(),
		)
		expansion := a.Have(
			"the coordinates expand y in the basis",
			"module_sum(regular_module(field_ring(L)).add, "+
				"    regular_module(field_ring(L)).zero, "+
				"    {i:num | i < n}, "+
				"    λi:num. regular_module(field_ring(L)).smul(«coordinates»(i), e(i))) = "+
				"y",
			By(
				h,
				vectorSpace,
				vectorIn,
				basisImage,
				module_dimension.IndexedBasisExpansion.At(
					scalars,
					space,
					n,
					e,
					y)),
		)
		a.Show(
			"read the expansion in the field operations",
			By(operations, expansion, coordinateData),
		)
	}),
})}

// ExtensionBasisExpansion — the coordinates of an element y of an extension E of K in an indexed
// basis of E over K are scalars of K, and y is the sum of the basis vectors scaled by them: E is a
// vector space over K, the coordinates of a vector in a finite basis lie in the scalars and vanish off
// the basis, and a basis spans.
var ExtensionBasisExpansion = extensionBasisExpansionThm{family.Add(registry.ProofEntry{
	Name: "ExtensionBasisExpansion",
	Key:  "prop_db641621ac89c2f",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀K E:set(A). ∀n:num. ∀e:(num → A). ∀y:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"K ⊆ E",
			"indexed_module_basis(«scalarsOn»(K), «vectorsOn»(E), n, e)",
			"y ∈ E",
		},
		Conclusion: "(∀i:num. «coordinates»(i) ∈ K) ∧ " +
			"module_sum(field_ring(L).add, " +
			"    field_ring(L).zero, " +
			"    {i:num | i < n}, " +
			"    λi:num. field_ring(L).mul(«coordinates»(i), e(i))) = " +
			"y",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "λi:num. " +
				"    module_basis_coordinates(«scalarsOn»(K), «vectorsOn»(E), image(e, {j:num | j < n}), y, e(i))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K, E *Expr[Set[A]],
		n *Expr[Nat],
		e *Arrow[Nat, A],
		y *Expr[A],
		baseSubfield, extensionSubfield, baseInExtension, basis, inE Fact,
	) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		ambient := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		scalars := a.TermAs[module_record.RingOps[A]]("«scalarsOn»(K)")
		space := a.TermAs[module_record.ModuleOps[A, A]]("«vectorsOn»(E)")
		vectors := a.TermAs[Set[A]]("image(e, {j:num | j < n})")
		vectorSpace := a.Have(
			"E is a vector space over K",
			"module_on(«scalarsOn»(K), «vectorsOn»(E))",
			By(L, baseSubfield, extensionSubfield, baseInExtension, ExtensionModuleOn.At(fieldL, K, E)))
		scalarFields := a.Have(
			"the scalars are K, with the zero of L",
			"«scalarsOn»(K).carrier = K ∧ «scalarsOn»(K).zero = field_ring(L).zero",
			By(
				module_record.RestrictRingDef.At(ambient, K),
				module_record.RingCarrierDef,
				module_record.RingZeroDef))
		zeroInK := a.Have(
			"the zero of L lies in K",
			"field_ring(L).zero ∈ K",
			By(
				baseSubfield,
				field.SubfieldZero.At(fieldL, K),
				field.FieldRingDef.At(fieldL),
				module_record.RingZeroDef))
		regular := a.Have(
			"the regular module of L has the operations of L",
			"regular_module(field_ring(L)).add = field_ring(L).add ∧ "+
				"regular_module(field_ring(L)).zero = field_ring(L).zero ∧ "+
				"regular_module(field_ring(L)).smul = field_ring(L).mul",
			By(
				module_record.RegularModuleDef.At(ambient),
				module_record.ModAddDef,
				module_record.ModZeroDef,
				module_record.ModSmulDef))
		spaceFields := a.Have(
			"so E, as a vector space, has carrier E and the operations of L",
			"«vectorsOn»(E).carrier = E ∧ "+
				"«vectorsOn»(E).add = field_ring(L).add ∧ "+
				"«vectorsOn»(E).zero = field_ring(L).zero ∧ "+
				"«vectorsOn»(E).smul = field_ring(L).mul",
			By(
				regular,
				module_record.RestrictModuleFields.At(
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"), E)))
		inSpace := a.Have(
			"y is a vector of E",
			"y ∈ «vectorsOn»(E).carrier",
			By(inE, spaceFields))
		enumerated := a.Have(
			"the basis vectors are the image of the numbers below n",
			"image(e, {j:num | j < n}) = {e(j):A | j:num | j < n}",
			SetTacMembership())
		finiteBasis := a.Have(
			"so they form a finite basis of E",
			"finite(image(e, {j:num | j < n})) ∧ "+
				"module_basis(«scalarsOn»(K), «vectorsOn»(E), image(e, {j:num | j < n}))",
			By(enumerated, basis, linear_independence.IndexedBasisImage.At(scalars, space, n, e)))
		a.Show(
			"read the coordinates and the expansion of y in the basis",
			SplitConj(
				Case(
					"a coordinate at a basis vector is a scalar of K, and a coordinate off the basis is zero",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Show(
							"either way it lies in K",
							By(
								vectorSpace,
								finiteBasis,
								inSpace,
								scalarFields,
								zeroInK,
								module_dimension.BasisCoordinatesSpec.At(scalars, space, vectors, y)))
					})),
				Case(
					"y is the sum of the basis vectors scaled by its coordinates",
					By(
						vectorSpace,
						basis,
						inSpace,
						spaceFields,
						module_dimension.IndexedBasisExpansion.At(scalars, space, n, e, y)))))
	}),
})}
