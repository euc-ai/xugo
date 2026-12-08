// norm_form.go — the norm of a finite extension as a form, and its two
// consequences. In a basis of L over K of length m the norm is a form of
// degree m in the coordinates, the determinant of the matrix of
// multiplication, whose entries are linear forms; substituting the
// coordinates of a form G of degree d over L, the norm of G's value at a
// point of K is a form of degree d·m over K. Over a quasi-algebraically
// closed K, the form N(x) − a·yᵐ in m + 1 variables has a zero with y ≠ 0,
// so the norm is onto K; and the norm of a form P over L, its variables
// written in the basis, is a form over K with more variables than its
// degree, whose nontrivial zero gives one of P.

package quasi_closed_field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldNormForm — for a finite extension L of K and a form G of degree d
// over L in the variables up to n, the norm of G's value at a point of K
// is the value of a form of degree d·[L:K] over K: in a basis of length
// [L:K] the norm is a form in the coordinates, and the coordinates of G's
// coefficients are forms of degree d over K, substituted into it.
var FieldNormForm = fieldNormFormThm{family.Add(registry.ProofEntry{
	Name: "FieldNormForm",
	Key:  "prop_4d29e0e69a15bf76",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀n d:num. ∀G:((num → num) → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"homogeneous_polynomial(field_ring(L), n, d, G)",
		},
		Conclusion: "∃Q:((num → num) → A). " +
			"    homogeneous_polynomial(«normScalars», n, d * extension_degree(L, K, L.carrier), Q) ∧ " +
			"    (∀x:(num → A). " +
			"        (∀i:num. i ≤ n ⇒ x(i) ∈ K) ⇒ " +
			"        polynomial_value(«normScalars», Q, x) = " +
			"        field_norm(field_ring(L), K, polynomial_value(field_ring(L), G, x)))",
		Abbrev: Abbrev{
			// The structure constants of L in the basis: the coordinate at
			// e(i) of the product e(j)·e(k).
			{Name: "normEntry", Text: "λi:num. λj:num. λk:num. " +
				"    module_basis_coordinates(«normScalars», «normSpace», «normBasis», L.mul(e(j), e(k)), e(i))"},
			{Name: "normLinearValue", Text: "λi:num. λj:num. λx:(num → A). " +
				"    module_sum(«normScalars».add, " +
				"        «normScalars».zero, " +
				"        «normRows», " +
				"        λk:num. «normScalars».mul(x(k), «normEntry»(i,j,k)))"},
			{Name: "normMatrix", Text: "λv:A. module_basis_matrix(«normScalars», «normSpace», m, e, L.mul(v))"},
			{Name: "coordinatePolynomials", Text: "polynomial_algebra_ring(«normScalars», {i:num | i ≤ n})"},
			{Name: "projectedForm", Text: "λk:num. λw:(num → num). «basisCoordinate»(k, G(w))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		basisForm := normBasisForm(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			K *Expr[Set[A]],
			n, d *Expr[Nat],
			G *Arrow[Fun[Nat, Nat], A],
			given Fact,
		) {
			type poly = Fun[Fun[Nat, Nat], A]
			h := a.Conjuncts(
				given,
				"K is a subfield of L",
				"L is a finite extension of K",
				"G is a form of degree d over L")
			subfield, extension, form := h[0], h[1], h[2]
			l := a.TermAs[FieldOps[A]]("L")
			carrier := a.TermAs[Set[A]]("L.carrier")
			lRing := a.TermAs[RingOps[A]]("field_ring(L)")
			scalars := a.TermAs[RingOps[A]]("«normScalars»")
			space := a.TermAs[module_record.ModuleOps[A, A]]("«normSpace»")
			variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
			m, mDef := a.LetAs[Nat]("m", "extension_degree(L, K, L.carrier)")
			records := a.Have(
				"the scalars are K and the vectors L, with the field's operations",
				"«normScalars».carrier = K ∧ "+
					"«normSpace».carrier = L.carrier ∧ "+
					"«normSpace».smul = field_ring(L).mul ∧ "+
					"«normSpace».add = field_ring(L).add ∧ "+
					"«normSpace».zero = field_ring(L).zero ∧ "+
					"«normScalars».zero = field_ring(L).zero ∧ "+
					"field_ring(L).carrier = L.carrier",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingZeroDef),
					Fwd(field.FieldRingDef)),
				Basic())
			e, indexed := a.ObtainAs[Fun[Nat, A]](
				"index a basis of L over K by the numbers below the degree",
				"∃e:(num → A). indexed_module_basis(«normScalars», «normSpace», m, e)",
				By(
					Normalized,
					subfield,
					extension,
					mDef,
					records,
					field.CarrierSubfield.Read(L),
					field.SubfieldSubset.At(l, K),
					module_record.RestrictModuleCarrier.At(space),
					field_extension.DegreeIndexedBasis.Read(L).At(K, carrier)),
				Named("e"))
			Nf, normData := a.ObtainAs[poly](
				"in the basis the norm is a form of degree m in the coordinates",
				"∃Nf:((num → num) → A). "+
					"    homogeneous_polynomial(«normScalars», m, m, Nf) ∧ "+
					"    (∀w:(num → A). "+
					"        (∀k:num. k ≤ m ⇒ w(k) ∈ K) ⇒ "+
					"        polynomial_value(«normScalars», Nf, w) = field_norm(field_ring(L), K, «normSum»(w)))",
				By(L, subfield, indexed, At(basisForm, l, K, m, e)),
				Named("Nf"))
			normParts := a.Conjuncts(
				normData,
				"the norm is a form of degree m",
				"it takes the norm of the vector with the given coordinates")
			scalarRing := a.Have(
				"K supplies the scalar ring",
				"comm_ring_on(«normScalars»)",
				By(subfield, field.SubfieldCommRing.Read(L).At(K)))
			moduleOn := a.Have(
				"L is a vector space over K",
				"module_on(«normScalars», «normSpace»)",
				By(subfield, field_extension.SubfieldScalars.Read(L).At(K)))
			basisSet := a.TermAs[Set[A]]("«normBasis»")
			basisImage := a.Have(
				"the basis is the image of its enumeration",
				"«normBasis» = image(e, «normRows»)",
				BySets())
			spans := a.Have(
				"the indexed vectors form a finite basis",
				"finite(«normBasis») ∧ module_basis(«normScalars», «normSpace», «normBasis»)",
				By(indexed, basisImage, linear_independence.IndexedBasisImage.At(scalars, space, m, e)))
			inBasis := a.Have(
				"each indexed vector is in the basis and in L",
				"∀k:num. k < m ⇒ e(k) ∈ «normBasis» ∧ e(k) ∈ L.carrier",
				a.ForEach(func(k *Expr[Nat]) Action {
					return BySets(
						Normalized,
						indexed,
						linear_independence.IndexedBasisInCarrier.At(scalars, space, m, e, k))
				}))
			coordinates := a.Have(
				"the basis coordinates are linear over K",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < m"},
					Conclusion: "module_homomorphism(«normScalars», " +
						"    «normSpace», " +
						"    regular_module(«normScalars»), " +
						"    λv:A. «basisCoordinate»(k, v))",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					index := b.Assume()
					b.Show(
						"the coordinate at a basis vector",
						By(
							index,
							spans,
							inBasis.At(k),
							module_dimension.BasisCoordinateLinear.Read(moduleOn).At(basisSet, b.TermAs[A]("e(k)"))))
				}))
			coordinateMap := a.Have(
				"a coordinate keeps zero and sends L into K",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < m"},
					Conclusion: "«basisCoordinate»(k, field_ring(L).zero) = «normScalars».zero ∧ " +
						"(∀v:A. v ∈ field_ring(L).carrier ⇒ «basisCoordinate»(k, v) ∈ «normScalars».carrier)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					index := b.Assume()
					target := b.TermAs[module_record.ModuleOps[A, A]]("regular_module(«normScalars»)")
					coordinate := b.TermAs[Fun[A, A]]("λv:A. «basisCoordinate»(k, v)")
					b.Show(
						"a linear map keeps zero and takes its values among the scalars",
						By(
							index,
							coordinates.At(k),
							records,
							module_record.RegularModuleDef.At(scalars),
							module_homomorphism.HomZero.At(scalars, space, target, coordinate),
							At(module_homomorphism.HomIn, scalars, space, target, coordinate)))
				}))
			H, hDef := a.LetAs[Fun[Nat, poly]](
				"H", "λk:num. COND(k < m, «projectedForm»(k), «coordinatePolynomials».zero)")
			zeroForm := a.Have(
				"the zero polynomial is a form of degree d",
				"homogeneous_polynomial(«normScalars», n, d, «coordinatePolynomials».zero)",
				Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingZeroDef)),
				By(homogeneous_polynomial.FormsAdditive.Read(scalarRing).At(n, d), comm_monoid.IdentityIn))
			hForms := a.Have(
				"each coordinate of G's coefficients is a form of degree d over K",
				"∀k:num. homogeneous_polynomial(«normScalars», n, d, H(k))",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					b.Show(
						"a coordinate keeps zero, and past the basis H is zero",
						hDef.Rw(),
						CondRewrite(),
						By(
							form,
							coordinateMap.At(k),
							zeroForm,
							homogeneous_polynomial.FormPolynomial.At(lRing, n, d, G),
							polynomial_algebra.PolynomialAlgebraMember.At(lRing, variables, G),
							homogeneous_polynomial.FormCoefficientMap.At(
								lRing, scalars, b.TermAs[Fun[A, A]]("λv:A. «basisCoordinate»(k, v)"), n, d, G)))
				}))
			hIn := a.Have(
				"each coordinate form is a polynomial",
				"∀k:num. H(k) ∈ «coordinatePolynomials».carrier",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					b.Show(
						"a form is a polynomial",
						By(hForms.At(k), homogeneous_polynomial.FormPolynomial.At(scalars, n, d, b.TermAs[poly]("H(k)"))))
				}))
			Q, qDef := a.LetAs[poly](
				"Q",
				"polynomial_algebra_eval(«normScalars», "+
					"    «coordinatePolynomials», "+
					"    polynomial_algebra_const(«normScalars»), "+
					"    H, "+
					"    Nf)")
			degree := a.Have(
				"the norm form of degree m, its variables replaced by forms of degree d, has degree d times m",
				"homogeneous_polynomial(«normScalars», n, d * m, Q)",
				By(
					scalarRing,
					hForms,
					normParts[0],
					qDef,
					homogeneous_polynomial.FormComposition.At(scalars, m, n, m, d, Nf, H)))
			normPoly := a.Have(
				"the norm form is a polynomial",
				"Nf ∈ polynomial_algebra(«normScalars», {k:num | k ≤ m})",
				By(normParts[0], homogeneous_polynomial.FormPolynomial.At(scalars, m, m, Nf)))
			gIn := a.Have(
				"G is a polynomial over L",
				"G ∈ polynomial_algebra(field_ring(L), {i:num | i ≤ n})",
				By(form, homogeneous_polynomial.FormPolynomial.At(lRing, n, d, G)))
			wholeRing := a.Have(
				"L's ring restricted to L is itself",
				"restrict_ring(field_ring(L), L.carrier) = field_ring(L)",
				By(records, module_record.RestrictRingCarrier.At(lRing)))
			wholeSpace := a.Have(
				"L's regular module restricted to L is itself",
				"restrict_module(«normSpace», L.carrier) = «normSpace»",
				By(records, module_record.RestrictModuleCarrier.At(space)))
			subrings := a.Have(
				"K and L are subrings of L's ring, K inside L",
				"subring(field_ring(L), K) ∧ subring(field_ring(L), L.carrier) ∧ K ⊆ L.carrier",
				By(
					subfield,
					field.CarrierSubfield.Read(L),
					field.SubfieldSubset.At(l, K),
					field_extension.SubfieldScalars.Read(L).At(K),
					field_extension.SubfieldScalars.Read(L).At(carrier)))
			chart := a.Have(
				"L is a vector space over K with the basis, and G a polynomial, read on L's own carrier",
				"module_on(«normScalars», restrict_module(«normSpace», L.carrier)) ∧ "+
					"module_basis(«normScalars», restrict_module(«normSpace», L.carrier), «normBasis») ∧ "+
					"G ∈ polynomial_algebra(restrict_ring(field_ring(L), L.carrier), {i:num | i ≤ n})",
				By(wholeRing, wholeSpace, moduleOn, spans, gIn))
			projected := a.Have(
				"a coordinate of G's value at a point of K is the value of the coordinate form",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k < m"},
					Conclusion: "∀x:(num → A). " +
						"    (∀i:num. i ≤ n ⇒ x(i) ∈ K) ⇒ " +
						"    «basisCoordinate»(k, polynomial_value(field_ring(L), G, x)) = " +
						"    polynomial_value(«normScalars», «projectedForm»(k), x)",
				},
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					index := b.Assume()
					member := b.Have(
						"e(k) is a basis vector",
						"e(k) ∈ «normBasis»",
						By(index, inBasis.At(k)))
					parts := b.Conjuncts(
						b.Simplified(
							GroupPremises(
								field.RingOn.Read(L),
								subrings,
								set_order.SubsetRefl.At(K),
								chart,
								spans,
								member,
								polynomial_encoding.BasisCoordinateOfParametricPolynomial.At(
									lRing, K, K, carrier, basisSet, b.TermAs[A]("e(k)"), variables, G)),
							Fwd(wholeRing),
							Fwd(wholeSpace)),
						"the coordinate form is a polynomial over K",
						"the coordinate commutes with evaluation at a point of K")
					b.Show(
						"the coordinate of G's coefficients",
						By(parts[1]))
				}))
			values := a.Have(
				"at a point of K the form takes the norm of G's value",
				Statement{
					Binders:    "∀x:(num → A).",
					Hypotheses: []string{"∀i:num. i ≤ n ⇒ x(i) ∈ K"},
					Conclusion: "polynomial_value(«normScalars», Q, x) = " +
						"field_norm(field_ring(L), K, polynomial_value(field_ring(L), G, x))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, A]]("x")
					point := b.Assume()
					inL := b.Have(
						"the point lies in L",
						"∀i:num. i ≤ n ⇒ x(i) ∈ L.carrier",
						By(point, subrings, set_basic.SubsetDef))
					v := b.TermAs[A]("polynomial_value(field_ring(L), G, x)")
					vIn := b.Have(
						"G's value lies in L",
						"polynomial_value(field_ring(L), G, x) ∈ L.carrier",
						BySets(
							Normalized,
							inL,
							gIn,
							field.RingOn.Read(L),
							ring_homomorphism.RingHomIdentity.At(lRing),
							polynomial_encoding.PolynomialValueDef.At(lRing, G, x),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
								lRing, lRing, b.TermAs[Fun[A, A]]("λa:A. a"), x, variables, G)))
					w, wDef := b.LetAs[Fun[Nat, A]]("w", "λk:num. polynomial_value(«normScalars», H(k), x)")
					wIn := b.Have(
						"the coordinate forms take values in K",
						"∀k:num. w(k) ∈ K",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							hk := c.TermAs[poly]("H(k)")
							c.Show(
								"a polynomial over K takes its values in K",
								By(
									scalarRing,
									point,
									hIn.At(k),
									records,
									wDef,
									ring_homomorphism.RingHomIdentity.At(scalars),
									polynomial_encoding.PolynomialValueDef.At(scalars, hk, x),
									polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
										scalars, scalars, c.TermAs[Fun[A, A]]("λa:A. a"), x, variables, hk)))
						}))
					wCoordinates := b.Have(
						"they are the coordinates of G's value",
						"∀k:num. k < m ⇒ w(k) = «basisCoordinate»(k, polynomial_value(field_ring(L), G, x))",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]()
							index := c.Assume()
							c.Show(
								"below m, H(k) is the coordinate form",
								wDef.Rw(),
								hDef.Rw(),
								CondRewrite(),
								By(index, point, projected.At(k)))
						}))
					reconstruct := b.Have(
						"the vector with these coordinates is G's value",
						"«normSum»(w) = polynomial_value(field_ring(L), G, x)",
						By(
							wCoordinates,
							vIn,
							basisImage,
							moduleOn,
							indexed,
							records,
							module_dimension.IndexedBasisExpansion.At(scalars, space, m, e, v),
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Op[A]]("«normSpace».add"),
								b.TermAs[A]("«normSpace».zero"),
								b.TermAs[Set[Nat]]("«normRows»"),
								b.TermAs[Fun[Nat, A]]("λk:num. «normSpace».smul(w(k), e(k))"),
								b.TermAs[Fun[Nat, A]](
									"λk:num. «normSpace».smul(«basisCoordinate»(k, polynomial_value(field_ring(L), G, x)), e(k))"))))
					b.Show(
						"evaluate the substituted coordinates, then the norm form",
						By(
							scalarRing,
							hIn,
							wDef,
							point,
							records,
							qDef,
							wIn,
							reconstruct,
							normPoly,
							normParts[1].At(w),
							polynomial_encoding.PolynomialValueDef,
							polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution.At(
								scalars, b.TermAs[Set[Nat]]("{k:num | k ≤ m}"), variables, Nf, H, x)))
				}))
			a.Show(
				"take the norm form of the coordinate forms",
				Witness(Q),
				By(degree, values))
		})
	}),
})}

// normBasisForm is FieldNormForm at the coordinates in a basis of length
// m: the norm of Σ x(i)·e(i) is the determinant of the matrix of
// multiplication, whose entries are linear forms in x, so it is a form of
// degree m. The form lives in the variables 0, …, m and reads none past
// m − 1: the last is the spare variable QuasiClosedNormSurjective raises
// to the m-th power.
func normBasisForm(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀m:num. ∀e:(num → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"indexed_module_basis(«normScalars», «normSpace», m, e)",
		},
		Conclusion: "∃P:((num → num) → A). " +
			"    homogeneous_polynomial(«normScalars», m, m, P) ∧ " +
			"    (∀x:(num → A). " +
			"        (∀i:num. i ≤ m ⇒ x(i) ∈ K) ⇒ " +
			"        polynomial_value(«normScalars», P, x) = field_norm(field_ring(L), K, «normSum»(x)))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K *Expr[Set[A]],
		m *Expr[Nat],
		e *Arrow[Nat, A],
		given Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		R := a.TermAs[RingOps[A]]("«normScalars»")
		V := a.TermAs[module_record.ModuleOps[A, A]]("«normSpace»")
		E := a.TermAs[Set[A]]("«normBasis»")
		rows := a.TermAs[Set[Nat]]("«normRows»")
		S := a.TermAs[RingOps[poly]]("«normPolyRing»")
		vars := a.TermAs[Set[Nat]]("{i:num | i ≤ m}")
		one := a.TermAs[Nat]("1")
		ring := a.Have(
			"K supplies the scalar ring",
			"comm_ring_on(«normScalars»)",
			By(given, field.SubfieldCommRing.Read(L).At(K)))
		space := a.Have(
			"L is a vector space over K",
			"module_on(«normScalars», «normSpace»)",
			By(given, field_extension.SubfieldScalars.Read(L).At(K)))
		basis := a.Have(
			"the indexed vectors form a finite basis",
			"finite(«normBasis») ∧ module_basis(«normScalars», «normSpace», «normBasis»)",
			By(given, At(linear_independence.IndexedBasisImage, R, V, m, e)))
		carriers := a.Have(
			"the scalar and vector carriers are K and L",
			"«normScalars».carrier = K ∧ «normSpace».carrier = L.carrier",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(field.FieldRingDef)),
			Basic())
		basisVectors := a.Have(
			"each indexed vector lies in the basis and in L",
			"∀i:num. i < m ⇒ e(i) ∈ «normBasis» ∧ e(i) ∈ L.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Show(
					"the index identifies a basis vector",
					BySets(b.Assume(), given, At(linear_independence.IndexedBasisInCarrier, R, V, m, e, i)))
			}))
		coefficients := a.Have(
			"the coordinates of the products of basis vectors lie in K",
			"∀i j k:num. i < m ∧ j < m ∧ k < m ⇒ «normEntry»(i, j, k) ∈ «normScalars».carrier",
			Derive(func(b *Argument) {
				i, j, k := b.FixAs[Nat]("i"), b.FixAs[Nat]("j"), b.FixAs[Nat]("k")
				b.Show(
					"the product is a vector and its coordinates are scalars",
					By(
						b.Assume(),
						basisVectors.At(i),
						basisVectors.At(j),
						basisVectors.At(k),
						basis,
						carriers,
						At(comm_ring.MulIn.Read(field.RingOn.Read(L)), e.Apply(j), e.Apply(k)),
						At(module_dimension.BasisCoordinatesSpec.Read(space), E, b.TermAs[A]("L.mul(e(j), e(k))"))))
			}))
		entries := a.Have(
			"the multiplication entries are values of linear forms",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < m",
					"j < m",
				},
				Conclusion: "∃P:((num → num) → A). " +
					"    homogeneous_polynomial(«normScalars», m, 1, P) ∧ " +
					"    (∀x:(num → A). " +
					"        (∀h:num. h ≤ m ⇒ x(h) ∈ K) ⇒ " +
					"        polynomial_value(«normScalars», P, x) = «normLinearValue»(i, j, x))",
			},
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Show(
					"the entries are sums of each coordinate times its coefficient",
					BySets(
						ring,
						b.Assume(),
						coefficients.At(i, j),
						num_segment.FiniteBelowStrict.At(m),
						nat_order.LessEqOfLessThan,
						homogeneous_polynomial.LinearForm.At(
							R, m, rows, b.TermAs[Fun[Nat, Nat]]("λk:num. k"), b.TermAs[Fun[Nat, A]]("«normEntry»(i,j)"))))
			}))
		_, chosen := a.ObtainAs[Fun2[Nat, Nat, poly]](
			"choose one linear form for each matrix entry",
			"∃H:(num → num → (num → num) → A). ∀i j:num. "+
				"    i < m ∧ j < m ⇒ "+
				"    homogeneous_polynomial(«normScalars», m, 1, H(i,j)) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀h:num. h ≤ m ⇒ x(h) ∈ K) ⇒ "+
				"        polynomial_value(«normScalars», H(i,j), x) = «normLinearValue»(i,j,x))",
			By(entries),
			Named("H"))
		Q, padded := a.LetAs[Fun2[Nat, Nat, poly]](
			"Q", "λi:num. λj:num. COND(i < m ∧ j < m, H(i,j), «normPolyRing».zero)")
		polyRing := a.Have(
			"the polynomials form a commutative ring",
			"comm_ring_on(«normPolyRing»)",
			By(ring, polynomial_algebra.PolynomialAlgebraCommRingOn.At(R, vars)))
		zeroForm := a.Have(
			"the zero polynomial is a form of degree one",
			"homogeneous_polynomial(«normScalars», m, 1, «normPolyRing».zero)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingZeroDef)),
			By(homogeneous_polynomial.FormsAdditive.Read(ring).At(m, one), comm_monoid.IdentityIn))
		forms := a.Have(
			"all matrix entries are forms of degree one",
			"∀i j:num. homogeneous_polynomial(«normScalars», m, 1, Q(i,j))",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Show(
					"the entries are the chosen forms or zero",
					padded.Rw(),
					By(chosen.At(i, j), zeroForm))
			}))
		outside := a.Have(
			"the matrix vanishes outside its square",
			"∀i j:num. m ≤ i ∨ m ≤ j ⇒ Q(i,j) = «normPolyRing».zero",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"outside the index segment the entry is zero",
					padded.Rw(),
					By(b.Assume(), nat_order.NotLessThan))
			}))
		matrixOver := a.Have(
			"the padded square is a matrix over the polynomial ring",
			"matrix_over(«normPolyRing», m, Q)",
			By(
				polyRing,
				forms,
				outside,
				At(homogeneous_polynomial.FormPolynomial, R, m, one),
				At(matrix.MatrixOverEntries.Read(polyRing), m, Q)))
		a.Take(a.TermAs[poly]("determinant(«normPolyRing», m, Q)"))
		degree := a.Have(
			"the determinant of the linear matrix is a form of degree m",
			"homogeneous_polynomial(«normScalars», m, m, determinant(«normPolyRing», m, Q))",
			By(ring, forms, homogeneous_polynomial.FormDeterminant.At(R, m, one, m, Q), nat_arith.OneMul))
		values := a.Have(
			"at each tuple the determinant represents the field norm",
			Statement{
				Binders: "∀x:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ≤ m ⇒ x(i) ∈ K",
				},
				Conclusion: "polynomial_value(«normScalars», determinant(«normPolyRing», m, Q), x) = " +
					"field_norm(field_ring(L), K, «normSum»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, A]]("x")
				coords := b.Assume()
				evaluation := b.TermAs[Fun[poly, A]]("«normEval»(x)")
				identity := b.TermAs[Fun[A, A]]("λa:A. a")
				hom := b.Have(
					"evaluation at the tuple is a ring homomorphism",
					"ring_homomorphism(«normPolyRing», «normScalars», «normEval»(x))",
					BySets(
						ring,
						coords,
						ring_homomorphism.RingHomIdentity.At(R),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.At(R, R, identity, x, vars)))
				v, vDef := b.LetAs[A]("v", "«normSum»(x)")
				image := b.Have(
					"the indexed comprehension is the image of the basis enumeration",
					"image(e, «normRows») = «normBasis»",
					BySets())
				vectors := b.Have(
					"the vector represented by x lies in L and has coordinates x",
					"v ∈ L.carrier ∧ "+
						"(∀i:num. "+
						"    i < m ⇒ module_basis_coordinates(«normScalars», «normSpace», «normBasis», v, e(i)) = x(i))",
					By(
						Normalized,
						coords,
						vDef,
						image,
						space,
						carriers,
						given,
						nat_order.LessEqOfLessThan,
						At(module_dimension.IndexedBasisSumCoordinates, R, V, m, e, x)))
				agreement := b.Have(
					"evaluating the polynomial matrix gives the multiplication matrix",
					"∀i j:num. «normEval»(x,Q(i,j)) = «normMatrix»(v,i,j)",
					Derive(func(c *Argument) {
						i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("i < m ∧ j < m"))
						c.When(
							"inside the square",
							func(d *Argument, indices Fact) {
								expansion := d.Have(
									"expand the coordinates of the product in the indexed basis",
									"module_basis_coordinates(«normScalars», «normSpace», «normBasis», L.mul(v,e(j)), e(i)) = "+
										"module_sum(«normScalars».add, "+
										"    «normScalars».zero, "+
										"    «normRows», "+
										"    λk:num. "+
										"        «normScalars».mul(«normEntry»(i,j,k), "+
										"            module_basis_coordinates(«normScalars», «normSpace», «normBasis», v, e(k))))",
									By(
										indices,
										basisVectors.At(i),
										basisVectors.At(j),
										space,
										basis,
										carriers,
										vectors,
										given,
										At(field_extension.MultiplicationLinear.Read(L), K, e.Apply(j)),
										At(comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(L))), v, e.Apply(j)),
										module_dimension.IndexedImageCoordinates.At(
											R, V, E, m, e, d.TermAs[Fun[A, A]]("L.mul(e(j))"), v, e.Apply(i))))
								summands := d.Have(
									"read the coordinates of v and commute the scalar factors",
									Statement{
										Binders: "∀k:num.",
										Hypotheses: []string{
											"k ∈ «normRows»",
										},
										Conclusion: "«normScalars».mul(«normEntry»(i, j, k), " +
											"    module_basis_coordinates(«normScalars», «normSpace», «normBasis», v, e(k))) = " +
											"«normScalars».mul(x(k), «normEntry»(i, j, k))",
									},
									Derive(func(f *Argument) {
										k := f.FixAs[Nat]("k")
										f.Show(
											"the terms agree by scalar commutativity",
											BySets(
												Normalized,
												f.Assume(),
												indices,
												coefficients.At(i, j, k),
												coords.At(k),
												carriers,
												vectors,
												nat_order.LessEqOfLessThan.At(k, m),
												At(
													comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring)),
													f.TermAs[A]("«normEntry»(i,j,k)"),
													f.TermAs[A]("x(k)"))))
									}))
								d.Show(
									"equal summands give the matrix coordinate",
									padded.Rw(),
									Simp(Fwd(linear_determinant.ModuleBasisMatrixDef)),
									By(
										coords,
										chosen.At(i, j),
										summands,
										expansion,
										indices,
										finite_sum.ModuleSumCongruence.At(
											d.TermAs[Op[A]]("«normScalars».add"),
											d.TermAs[A]("«normScalars».zero"),
											rows,
											d.TermAs[Fun[Nat, A]](
												"λk:num. "+
													"    «normScalars».mul(«normEntry»(i,j,k), "+
													"        module_basis_coordinates(«normScalars», «normSpace», «normBasis», v, e(k)))"),
											d.TermAs[Fun[Nat, A]]("λk:num. «normScalars».mul(x(k), «normEntry»(i,j,k))")),
										polynomial_encoding.PolynomialValueDef))
							})
						c.Otherwise(
							"outside the square",
							func(d *Argument, _ Fact) {
								d.Show(
									"evaluation carries the zero entry to zero",
									padded.Rw(),
									Simp(Fwd(linear_determinant.ModuleBasisMatrixDef)),
									By(ring_homomorphism.MapZero.Read(hom)))
							})
					}))
				b.Show(
					"evaluation commutes with the determinant of multiplication",
					By(
						L,
						agreement,
						vectors,
						given,
						matrixOver,
						hom,
						At(field_norm.FieldNormFromBasis.Read(L), K, v, m, e),
						determinant.DeterminantRingMap.At(S, R, evaluation, m, Q),
						polynomial_encoding.PolynomialValueDef,
						vDef))
			}))
		a.Show(
			"the determinant has the required degree and values",
			By(degree, values))
	})
}

// QuasiClosedNormSurjective — the norm of a finite extension of a
// quasi-algebraically closed field takes every value of the base.
var QuasiClosedNormSurjective = quasiClosedNormSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "QuasiClosedNormSurjective",
	Key:  "prop_b53d15855e584c35",
	Reading: "Only the base field is asked to be quasi-algebraically closed. " +
		"The norm is the determinant, so inseparable extensions are covered.",
	Build: family.Sections(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"finite_extension(M, K, L)",
			"quasi_closed_field(restrict_field(M, K))",
			"a ∈ K",
		},
		Conclusion: "∃b:A. b ∈ L ∧ field_norm(restrict_ring(field_ring(M), L), K, b) = a",
	}, func(ctx *Script, headline string) *GoalStackNode {
		full := normSurjectiveOnCarrier(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			M field.FieldFact[on.M],
			K, L *Expr[Set[A]],
			a *Expr[A],
			given Fact,
		) {
			ambient := arg.TermAs[FieldOps[A]]("M")
			restricted := arg.TermAs[FieldOps[A]]("restrict_field(M, L)")
			carrier := arg.Have(
				"the restricted field has the carrier L",
				"restrict_field(M, L).carrier = L",
				Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef)),
				Basic())
			arg.Show(
				"apply norm surjectivity in the field with carrier L",
				By(
					Normalized,
					M,
					carrier,
					given,
					field.SubfieldFieldOn.At(ambient, L),
					field.SubfieldRestrict.At(ambient, L, K),
					field.RestrictFieldTwice.At(ambient, L, K),
					field.RestrictFieldRing.At(ambient, L),
					field_extension.RestrictedFieldExtension.At(ambient, L, K, L),
					At(full, restricted, K, a)))
		})
	}),
})}

// normSurjectiveOnCarrier is QuasiClosedNormSurjective with L the whole
// field. With m the degree, N(x) − a·yᵐ, y the spare variable of the norm
// form, is a form of degree m in m + 1 variables, so it has a zero other
// than the origin. There y ≠ 0, since a norm vanishes only at zero, and the
// zero divided by y has norm a.
func normSurjectiveOnCarrier(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀a:A.",
		Hypotheses: []string{
			"subfield(L, K)",
			"finite_extension(L, K, L.carrier)",
			"quasi_closed_field(restrict_field(L, K))",
			"a ∈ K",
		},
		Conclusion: "∃b:A. b ∈ L.carrier ∧ field_norm(field_ring(L), K, b) = a",
		Abbrev: Abbrev{
			{Name: "normPower", Text: "monoid_pow(«normPolyRing».mul, " +
				"    «normPolyRing».one, " +
				"    polynomial_algebra_var(«normScalars», m), " +
				"    m)"},
			{Name: "normMono", Text: "«normPolyRing».mul(polynomial_algebra_const(«normScalars», a), " +
				"    «normPower»)"},
			{Name: "normEquation", Text: "«normPolyRing».add(P, «normPolyRing».neg(«normMono»))"},
			{Name: "normRhs", Text: "λx:(num → A). " +
				"    «normScalars».mul(a, monoid_pow(«normScalars».mul, «normScalars».one, x(m), m))"},
		},
	}, func(arg *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], a *Expr[A], given Fact) {
		type poly = Fun[Fun[Nat, Nat], A]
		parts := arg.Conjuncts(
			given,
			"K is a subfield of L",
			"L is a finite extension of K",
			"K is quasi-algebraically closed",
			"a lies in K")
		subfield, extension, quasiClosed, aInK := parts[0], parts[1], parts[2], parts[3]
		l := arg.TermAs[FieldOps[A]]("L")
		carrier := arg.TermAs[Set[A]]("L.carrier")
		lRing := arg.TermAs[RingOps[A]]("field_ring(L)")
		R := arg.TermAs[RingOps[A]]("«normScalars»")
		V := arg.TermAs[module_record.ModuleOps[A, A]]("«normSpace»")
		ring := arg.Have(
			"K supplies the scalar ring",
			"comm_ring_on(«normScalars»)",
			By(subfield, field.SubfieldCommRing.Read(L).At(K)))
		m, mDef := arg.LetAs[Nat]("m", "extension_degree(L, K, L.carrier)")
		carriers := arg.Have(
			"the regular module and scalar ring retain their carriers and zero",
			"«normSpace».carrier = L.carrier ∧ "+
				"«normSpace».zero = L.zero ∧ "+
				"«normSpace».add = field_ring(L).add ∧ "+
				"«normSpace».smul = field_ring(L).mul ∧ "+
				"«normScalars».carrier = K ∧ "+
				"«normScalars».zero = L.zero ∧ "+
				"field_ring(L).carrier = L.carrier ∧ "+
				"restrict_field(L,K).carrier = K",
			Simp(
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingZeroDef),
				Fwd(field.FieldRingDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef)),
			Basic())
		positive := arg.Have(
			"the finite extension has positive degree",
			"0 < m",
			By(
				Normalized,
				subfield,
				extension,
				mDef,
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(l, K),
				field_extension.DegreeIndexedBasis.Read(L).At(K, carrier)))
		e, indexed := arg.ObtainAs[Fun[Nat, A]](
			"index a basis of L over K by the numbers below m",
			"∃e:(num → A). indexed_module_basis(«normScalars», «normSpace», m, e)",
			By(
				Normalized,
				subfield,
				extension,
				mDef,
				carriers,
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(l, K),
				module_record.RestrictModuleCarrier.At(V),
				field_extension.DegreeIndexedBasis.Read(L).At(K, carrier)),
			Named("e"))
		inL := arg.Have(
			"each basis vector lies in L",
			"∀k:num. k < m ⇒ e(k) ∈ L.carrier",
			By(indexed, carriers, At(linear_independence.IndexedBasisInCarrier, R, V, m, e)))
		rows := arg.TermAs[Set[Nat]]("«normRows»")
		G, linear := arg.ObtainAs[poly](
			"the sum of the coordinates times the basis vectors is a linear form over L",
			"∃G:((num → num) → A). "+
				"    homogeneous_polynomial(field_ring(L), m, 1, G) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀i:num. i ≤ m ⇒ x(i) ∈ L.carrier) ⇒ "+
				"        polynomial_value(field_ring(L), G, x) = "+
				"        module_sum(field_ring(L).add, field_ring(L).zero, «normRows», λk:num. x(k) * e(k)))",
			By(
				field.RingOn.Read(L),
				inL,
				carriers,
				num_segment.FiniteBelowStrict.At(m),
				nat_order.LessEqOfLessThan,
				homogeneous_polynomial.LinearForm.At(lRing, m, rows, arg.TermAs[Fun[Nat, Nat]]("λk:num. k"), e)),
			Named("G"))
		linearParts := arg.Conjuncts(
			linear,
			"G is a linear form over L",
			"G takes the vector of the coordinates")
		P, norm := arg.ObtainAs[poly](
			"write the norm as a form of degree m",
			"∃P:((num → num) → A). "+
				"    homogeneous_polynomial(«normScalars», m, m, P) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀i:num. i ≤ m ⇒ x(i) ∈ K) ⇒ "+
				"        polynomial_value(«normScalars», P, x) = field_norm(field_ring(L),K,«normSum»(x)))",
			Derive(func(d *Argument) {
				Q, normOfG := d.ObtainAs[poly](
					"the norm of G's value is a form of degree m over K",
					"∃Q:((num → num) → A). "+
						"    homogeneous_polynomial(«normScalars», m, 1 * m, Q) ∧ "+
						"    (∀x:(num → A). "+
						"        (∀i:num. i ≤ m ⇒ x(i) ∈ K) ⇒ "+
						"        polynomial_value(«normScalars», Q, x) = "+
						"        field_norm(field_ring(L), K, polynomial_value(field_ring(L), G, x)))",
					By(
						subfield,
						extension,
						mDef,
						linearParts[0],
						FieldNormForm.Read(L).At(K, m, d.TermAs[Nat]("1"), G)),
					Named("Q"))
				vectors := d.Have(
					"at a point of K, G's value is the vector of the coordinates",
					"∀x:(num → A). (∀i:num. i ≤ m ⇒ x(i) ∈ K) ⇒ polynomial_value(field_ring(L), G, x) = «normSum»(x)",
					Derive(func(f *Argument) {
						f.FixAs[Fun[Nat, A]]("x")
						point := f.Assume()
						f.Show(
							"the regular module adds and scales by the field's operations",
							By(point, carriers, subfield, field.SubfieldSubset.At(l, K), set_basic.SubsetDef, linearParts[1]))
					}))
				d.Take(Q)
				d.Show(
					"G's value at a point of K is the vector with those coordinates",
					By(normOfG, vectors, nat_arith.OneMul.At(m)))
			}),
			Named("P"))
		varM := arg.TermAs[poly]("polynomial_algebra_var(«normScalars», m)")
		power := arg.TermAs[poly]("«normPower»")
		constA := arg.TermAs[poly]("polynomial_algebra_const(«normScalars», a)")
		mono := arg.TermAs[poly]("«normMono»")
		equation := arg.TermAs[poly]("«normEquation»")
		one := arg.TermAs[Nat]("1")
		zero := arg.TermAs[Nat]("0")
		variable := arg.Have(
			"the last variable is a linear form",
			"homogeneous_polynomial(«normScalars», m, 1, polynomial_algebra_var(«normScalars», m))",
			By(ring, nat_order.LessEqRefl.At(m), homogeneous_polynomial.FormVariable.At(R, m, m)))
		powerForm := arg.Have(
			"the last variable to the m-th power has degree m",
			"homogeneous_polynomial(«normScalars», m, m, «normPower»)",
			Simp(
				Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
				Fwd(module_record.RingMulDef),
				Fwd(module_record.RingOneDef)),
			By(ring, variable, homogeneous_polynomial.FormPower.At(R, m, one, varM, m), nat_arith.OneMul))
		monomial := arg.Have(
			"multiplying the power by a keeps degree m",
			"homogeneous_polynomial(«normScalars», m, m, «normMono»)",
			By(
				ring,
				aInK,
				carriers,
				powerForm,
				homogeneous_polynomial.FormConstant.At(R, m, a),
				homogeneous_polynomial.FormProduct.At(R, m, zero, m, constA, power),
				nat_arith.AddLeftZeroClause))
		form := arg.Have(
			"subtracting the monomial from the norm gives a form of degree m",
			"homogeneous_polynomial(«normScalars», m, m, «normEquation»)",
			By(
				ring,
				norm,
				monomial,
				homogeneous_polynomial.FormNeg.At(R, m, m, mono),
				homogeneous_polynomial.FormSum.At(R, m, m, P, arg.TermAs[poly]("«normPolyRing».neg(«normMono»)"))))
		allForms := arg.Unfolded(quasiClosed, QuasiClosedFieldDef)
		x, point := arg.ObtainAs[Fun[Nat, A]](
			"the form in m + 1 variables has a nontrivial zero",
			"∃x:(num → A). "+
				"    (∀i:num. i ≤ m ⇒ x(i) ∈ K) ∧ "+
				"    (∃i:num. i ≤ m ∧ x(i) ≠ L.zero) ∧ "+
				"    polynomial_value(«normScalars», «normEquation», x) = L.zero",
			By(
				allForms.At(m, m, equation),
				positive,
				carriers,
				form,
				nat_order.LessEqRefl.At(m),
				field.RestrictFieldRing.At(l, K)),
			Named("x"))
		identity := arg.TermAs[Fun[A, A]]("λa:A. a")
		id := arg.Have(
			"the identity preserves the scalar ring",
			"ring_homomorphism(«normScalars», «normScalars», λa:A. a)",
			By(ring, ring_homomorphism.RingHomIdentity.At(R)))
		values := arg.Have(
			"evaluate the equation at an arbitrary scalar tuple",
			Statement{
				Binders: "∀z:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ≤ m ⇒ z(i) ∈ K",
				},
				Conclusion: "polynomial_value(«normScalars», «normEquation», z) = " +
					"«normScalars».add(field_norm(field_ring(L), K, «normSum»(z)), «normScalars».neg(«normRhs»(z)))",
			},
			Derive(func(d *Argument) {
				z := d.FixAs[Fun[Nat, A]]("z")
				coords := d.Assume()
				hom := d.Have(
					"evaluation at z preserves the ring operations",
					"ring_homomorphism(«normPolyRing», «normScalars», «normEval»(z))",
					BySets(
						coords,
						id,
						polynomial_algebra_evaluation.PolynomialAlgebraEvalHom.At(
							R, R, identity, z, d.TermAs[Set[Nat]]("{i:num | i ≤ m}"))))
				powerAt := d.Have(
					"evaluation sends the variable power to the coordinate power",
					"«normEval»(z, «normPower») = monoid_pow(«normScalars».mul, «normScalars».one, z(m), m)",
					By(
						coords.At(m),
						carriers,
						id,
						variable,
						nat_order.LessEqRefl.At(m),
						homogeneous_polynomial.FormPolynomial.At(R, m, one, varM),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(R, R, identity, z, m),
						At(ring_homomorphism.RingMapPower.Read(hom), m, varM)))
				termAt := d.Have(
					"multiply the coordinate power by the coefficient a",
					"«normEval»(z, «normMono») = «normRhs»(z)",
					By(
						ring,
						powerAt,
						aInK,
						carriers,
						id,
						powerForm,
						homogeneous_polynomial.FormConstant.At(R, m, a),
						At(homogeneous_polynomial.FormPolynomial, R, m),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalConst.At(R, R, identity, z, a),
						At(ring_homomorphism.MapMul.Read(hom), constA, power)))
				d.Show(
					"evaluate the difference of the norm and the monomial",
					By(
						coords,
						termAt,
						norm,
						monomial,
						At(homogeneous_polynomial.FormPolynomial, R, m, m),
						At(comm_ring.NegIn.Read(ring_homomorphism.Source.Read(hom)), mono),
						At(ring_homomorphism.MapNeg.Read(hom), mono),
						At(ring_homomorphism.MapAdd.Read(hom), P, d.TermAs[poly]("«normPolyRing».neg(«normMono»)")),
						polynomial_encoding.PolynomialValueDef))
			}))
		space := arg.Have(
			"L is a vector space over K",
			"module_on(«normScalars», «normSpace»)",
			By(subfield, field_extension.SubfieldScalars.Read(L).At(K)))
		image := arg.Have(
			"the indexed comprehension is the image of the basis enumeration",
			"image(e, «normRows») = «normBasis»",
			BySets())
		vectors := arg.Have(
			"the vector of each scalar tuple lies in L and has those coordinates",
			Statement{
				Binders: "∀z:(num → A).",
				Hypotheses: []string{
					"∀i:num. i ≤ m ⇒ z(i) ∈ K",
				},
				Conclusion: "«normSum»(z) ∈ L.carrier ∧ " +
					"(∀i:num. " +
					"    i < m ⇒ " +
					"    module_basis_coordinates(«normScalars», «normSpace», «normBasis», «normSum»(z), e(i)) = z(i))",
			},
			Derive(func(d *Argument) {
				z := d.FixAs[Fun[Nat, A]]("z")
				d.Show(
					"read the coordinates of the indexed combination",
					By(
						d.Assume(),
						image,
						space,
						carriers,
						indexed,
						nat_order.LessEqOfLessThan,
						module_dimension.IndexedBasisSumCoordinates.At(R, V, m, e, z)))
			}))
		lastNonzero := arg.Have(
			"the last coordinate of the nontrivial zero is nonzero",
			"x(m) ≠ L.zero",
			Derive(func(d *Argument) {
				lastZero := d.SupposeNot()
				v, vDef := d.LetAs[A]("v", "«normSum»(x)")
				member := d.Have(
					"the vector lies in L and its norm lies in K",
					"v ∈ L.carrier ∧ field_norm(field_ring(L),K,v) ∈ K",
					By(
						point,
						vectors.At(x),
						vDef,
						subfield,
						indexed,
						At(field_norm.FieldNormFromBasis.Read(L), K, v, m, e)))
				n := d.TermAs[A]("field_norm(field_ring(L),K,v)")
				fieldZero := d.TermAs[A]("L.zero")
				normZero := d.Have(
					"the defining equation gives zero norm when the last coordinate is zero",
					"field_norm(field_ring(L),K,v) = L.zero",
					By(
						lastZero,
						values.At(x),
						positive,
						vDef,
						member,
						point,
						aInK,
						carriers,
						comm_ring.ZeroPowOn.Read(ring).At(m),
						At(comm_ring.MulRightZeroOn.Read(ring), a),
						comm_ring.ZeroIn.Read(ring),
						At(comm_ring.SubAddNegOn.Read(ring), n, fieldZero),
						At(comm_ring.SubEqZeroIffOn.Read(ring), n, fieldZero)))
				vZero := d.Have(
					"zero norm forces the vector to vanish",
					"v = L.zero",
					By(member, subfield, extension, normZero, At(field_norm.FieldNormZeroIffZero.Read(L), K, v)))
				vanish := d.Have(
					"every earlier coordinate of the zero vector vanishes",
					"∀i:num. i < m ⇒ x(i) = L.zero",
					Derive(func(inner *Argument) {
						inner.FixAs[Nat]("i")
						inRange := inner.Assume()
						inBasis := inner.Have(
							"the indexed vector lies in the basis",
							"e(i) ∈ «normBasis»",
							BySets(inRange))
						set := inner.TermAs[Set[A]]("«normBasis»")
						inner.Show(
							"the coordinate functional takes zero to zero",
							By(
								Normalized,
								point,
								vectors.At(x),
								inRange,
								vZero,
								vDef,
								space,
								inBasis,
								carriers,
								indexed,
								linear_independence.IndexedBasisImage.At(R, V, m, e),
								At(module_dimension.BasisCoordinateLinear.Read(space), set, inner.TermAs[A]("e(i)")),
								module_homomorphism.HomZero.At(
									R,
									V,
									inner.TermAs[module_record.ModuleOps[A, A]]("regular_module(«normScalars»)"),
									inner.TermAs[Fun[A, A]](
										"λb:A. module_basis_coordinates(«normScalars», «normSpace», «normBasis», b, e(i))"))))
					}))
				d.Show(
					"this contradicts the existence of a nonzero coordinate",
					By(lastZero, vanish, point, nat_order.LessEqSplit))
			}))
		c, cDef := arg.LetAs[A]("c", "L.inv(x(m))")
		scalar := arg.Have(
			"the inverse of the last coordinate lies in K",
			"c ∈ K",
			By(
				Normalized,
				cDef,
				point,
				subfield,
				nat_order.LessEqRefl.At(m),
				field.SubfieldInv.At(l, K, arg.TermAs[A]("x(m)"))))
		z, zDef := arg.LetAs[Fun[Nat, A]]("z", "λi:num. «normScalars».mul(x(i),c)")
		coords := arg.Have(
			"multiplying by the inverse keeps the coordinates in K",
			"∀i:num. i ≤ m ⇒ z(i) ∈ K",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				bound := d.Assume()
				d.Show(
					"both factors are scalars",
					zDef.Rw(),
					By(bound, scalar, point, carriers, At(comm_ring.MulIn.Read(ring), d.TermAs[A]("x(i)"), c)))
			}))
		last := arg.Have(
			"the scaled last coordinate is one",
			"z(m) = «normScalars».one",
			zDef.Rw(),
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingMulDef),
				Fwd(module_record.RingOneDef)),
			BySets(
				Normalized,
				L,
				lastNonzero,
				cDef,
				point,
				subfield,
				nat_order.LessEqRefl.At(m),
				field.SubfieldSubset.At(l, K),
				At(field.MulRightInverseOn.Read(L), arg.TermAs[A]("x(m)"))))
		stillZero := arg.Have(
			"the normalized tuple still vanishes on the form",
			"polynomial_value(«normScalars», «normEquation», z) = L.zero",
			zDef.Rw(),
			By(
				scalar,
				point,
				carriers,
				form,
				id,
				polynomial_encoding.PolynomialValueDef,
				homogeneous_polynomial.FormZeroScaling.At(R, R, identity, m, m, x, c, equation)))
		b, bDef := arg.LetAs[A]("b", "«normSum»(z)")
		member := arg.Have(
			"the normalized tuple represents an element of L with norm in K",
			"b ∈ L.carrier ∧ field_norm(field_ring(L),K,b) ∈ K",
			By(
				coords,
				vectors.At(z),
				bDef,
				subfield,
				indexed,
				At(field_norm.FieldNormFromBasis.Read(L), K, b, m, e)))
		arg.Take(b)
		monoid := comm_ring.MulMonoidOn.Read(ring)
		n := arg.TermAs[A]("field_norm(field_ring(L),K,b)")
		arg.Show(
			"at last coordinate one the equation says the norm is a",
			By(
				values.At(z),
				coords,
				bDef,
				last,
				stillZero,
				member,
				aInK,
				carriers,
				comm_monoid.IdentityPowOn.Read(monoid).At(m),
				At(comm_monoid.RightIdentityOn.Read(monoid), a),
				At(comm_ring.SubAddNegOn.Read(ring), n, a),
				At(comm_ring.SubEqZeroIffOn.Read(ring), n, a)))
	})
}

// QuasiClosedFiniteExtension — a finite extension of a quasi-algebraically
// closed field is quasi-algebraically closed: the norm of a form,
// its variables written in a basis, is a form over the base field with
// as many more variables as degree.
var QuasiClosedFiniteExtension = quasiClosedFiniteExtensionThm{family.Add(registry.ProofEntry{
	Name:    "QuasiClosedFiniteExtension",
	Key:     "prop_6b8f555d53e5070c",
	Reading: "The extension may be inseparable. The field norm is the determinant of multiplication.",
	Build: family.Sections(Statement{
		Binders: "∀M:field_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"subfield(M,K)", "subfield(M,L)", "K ⊆ L", "finite_extension(M,K,L)",
			"quasi_closed_field(restrict_field(M,K))",
		},
		Conclusion: "quasi_closed_field(restrict_field(M,L))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		zero := extensionFormZero(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			M field.FieldFact[on.M],
			K, L *Expr[Set[A]],
			given Fact,
		) {
			m := a.TermAs[FieldOps[A]]("M")
			restricted := a.TermAs[FieldOps[A]]("restrict_field(M,L)")
			carrier := a.Have(
				"the restricted field has the carrier L",
				"restrict_field(M, L).carrier = L",
				Simp(Fwd(field.RestrictFieldDef), Fwd(field.FieldCarrierDef)),
				Basic())
			a.Show(
				"solve every form over the restricted field",
				Simp(Fwd(QuasiClosedFieldDef)),
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]()
					d := b.FixAs[Nat]()
					P := b.FixAs[Fun[Fun[Nat, Nat], A]]()
					form := b.Assume()
					b.Show(
						"find the zero in the field with carrier L",
						By(
							M,
							given,
							form,
							carrier,
							field.SubfieldFieldOn.At(m, L),
							field.SubfieldRestrict.At(m, L, K),
							field.RestrictFieldTwice.At(m, L, K),
							field_extension.RestrictedFieldExtension.At(m, L, K, L),
							At(zero, restricted, K, n, d, P)))
				}))
		})
	}),
})}

// extensionFormZero is QuasiClosedFiniteExtension with L the whole field.
// With e a basis of L over K of length m, the variables of P written as
// Σ_k X_{i·m+k}·e(k) give a form G of degree d over L in (n + 1)·m
// variables; the norm of G is a form of degree d·m over K, fewer than
// its variables, so it has a nontrivial zero x. There the norm of G
// vanishes, so G does, and P vanishes at the basis expansions of x, which
// are not all zero.
func extensionFormZero(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). ∀K:set(A). ∀n d:num. ∀P:((num → num) → A).",
		Hypotheses: []string{
			"subfield(L,K)", "finite_extension(L,K,L.carrier)", "quasi_closed_field(restrict_field(L,K))",
			"0 < d", "d ≤ n", "homogeneous_polynomial(field_ring(L),n,d,P)",
		},
		Conclusion: "∃y:(num → A). " +
			"    (∀i:num. i ≤ n ⇒ y(i) ∈ L.carrier) ∧ " +
			"    (∃i:num. i ≤ n ∧ y(i) ≠ L.zero) ∧ " +
			"    polynomial_value(field_ring(L),P,y) = L.zero",
		Abbrev: Abbrev{
			{Name: "extensionPoint", Text: "λx:(num → A). λi:num. «normSum»(λk:num. x(i * m + k))"},
			{Name: "extensionPolynomials", Text: "polynomial_algebra_ring(field_ring(L), {h:num | h ≤ N})"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K *Expr[Set[A]],
		n, d *Expr[Nat],
		P *Arrow[Fun[Nat, Nat], A],
		given Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		hyp := a.Conjuncts(
			given,
			"K is a subfield of L",
			"L is a finite extension of K",
			"K is quasi-algebraically closed",
			"the degree is positive",
			"the variables outnumber the degree",
			"P is a form of degree d over L")
		subfield, extension, quasiClosed, dPositive, dBound, pForm :=
			hyp[0], hyp[1], hyp[2], hyp[3], hyp[4], hyp[5]
		l := a.TermAs[FieldOps[A]]("L")
		carrier := a.TermAs[Set[A]]("L.carrier")
		lRing := a.TermAs[RingOps[A]]("field_ring(L)")
		scalars := a.TermAs[RingOps[A]]("«normScalars»")
		space := a.TermAs[module_record.ModuleOps[A, A]]("«normSpace»")
		rows := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
		m, mDef := a.LetAs[Nat]("m", "extension_degree(L, K, L.carrier)")
		records := a.Have(
			"the scalars are K and the vectors L, with the field's operations",
			"«normScalars».carrier = K ∧ "+
				"«normSpace».carrier = L.carrier ∧ "+
				"«normSpace».smul = field_ring(L).mul ∧ "+
				"«normSpace».add = field_ring(L).add ∧ "+
				"«normSpace».zero = field_ring(L).zero ∧ "+
				"«normScalars».zero = L.zero ∧ "+
				"field_ring(L).carrier = L.carrier ∧ "+
				"restrict_field(L,K).carrier = K ∧ "+
				"restrict_field(L,K).zero = L.zero",
			Simp(
				Fwd(module_record.RestrictRingDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingZeroDef),
				Fwd(field.FieldRingDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldZeroDef)),
			Basic())
		positive := a.Have(
			"the extension has positive degree",
			"0 < m",
			By(
				Normalized,
				subfield,
				extension,
				mDef,
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(l, K),
				field_extension.DegreeIndexedBasis.Read(L).At(K, carrier)))
		e, indexed := a.ObtainAs[Fun[Nat, A]](
			"index a basis of L over K by the numbers below m",
			"∃e:(num → A). indexed_module_basis(«normScalars», «normSpace», m, e)",
			By(
				Normalized,
				subfield,
				extension,
				mDef,
				records,
				field.CarrierSubfield.Read(L),
				field.SubfieldSubset.At(l, K),
				module_record.RestrictModuleCarrier.At(space),
				field_extension.DegreeIndexedBasis.Read(L).At(K, carrier)),
			Named("e"))
		N, NDef := a.LetAs[Nat]("N", "n * m + m - 1")
		slots := a.TermAs[Set[Nat]]("{h:num | h ≤ N}")
		inRange := a.Have(
			"the address i·m + k of a row i up to n and a basis index k below m is at most N",
			"∀i k:num. i ≤ n ∧ k < m ⇒ i * m + k ≤ N",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("k")
				bounds := b.Assume()
				rowBound := b.Have(
					"i·m is at most n·m",
					"i * m ≤ n * m",
					By(bounds, nat_order.LessEqMulRightCancel.At(i, n, m)))
				b.Show(
					"and k is below m",
					ByArith(bounds, rowBound, NDef))
			}))
		covered := a.Have(
			"every number up to N is the address of a row up to n and a basis index below m",
			"∀h:num. h ≤ N ⇒ ∃i k:num. i ≤ n ∧ k < m ∧ i * m + k = h",
			Derive(func(b *Argument) {
				h := b.FixAs[Nat]("h")
				bound := b.Assume()
				nonzero := b.Have(
					"the degree is not zero",
					"m ≠ 0",
					ByArith(positive))
				q, r, split := b.Obtain2As[Nat, Nat](
					"divide h by m",
					"∃q r:num. h = q * m + r ∧ r < m",
					By(nonzero, nat_div_mod.DivModExist.At(h, m)),
					Named("q", "r"))
				below := b.Have(
					"q·m is below (n + 1)·m",
					"m * q < m * (n + 1)",
					ByArith(split, bound, NDef, positive))
				row := b.Have(
					"so q is at most n",
					"q < n + 1",
					By(below, nat_order.LessThanMulCancel.At(m, q, b.TermAs[Nat]("n + 1"))))
				b.Show(
					"the quotient and the remainder address h",
					Witness(q),
					Witness(r),
					ByArith(row, split))
			}))
		degreeBound := a.Have(
			"the norm degree is positive and below the number of scalar variables",
			"0 < d * m ∧ d * m ≤ N",
			ByArith(
				dPositive,
				positive,
				NDef,
				a.Have(
					"d·m is at most n·m",
					"d * m ≤ n * m",
					By(dBound, nat_order.LessEqMulRightCancel.At(d, n, m)))))
		inBasis := a.Have(
			"each basis vector lies in L",
			"∀k:num. k < m ⇒ e(k) ∈ L.carrier",
			By(indexed, records, At(linear_independence.IndexedBasisInCarrier, scalars, space, m, e)))
		rowForms := a.Have(
			"each basis expansion is a linear form over L",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "∃U:((num → num) → A). " +
					"    homogeneous_polynomial(field_ring(L), N, 1, U) ∧ " +
					"    (∀x:(num → A). " +
					"        (∀h:num. h ≤ N ⇒ x(h) ∈ L.carrier) ⇒ " +
					"        polynomial_value(field_ring(L), U, x) = «extensionPoint»(x, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				row := b.Assume()
				b.Show(
					"the coordinates at the addresses i·m + k",
					BySets(
						Normalized,
						row,
						field.RingOn.Read(L),
						inBasis,
						inRange,
						num_segment.FiniteBelowStrict.At(m),
						homogeneous_polynomial.LinearForm.At(
							lRing, N, b.TermAs[Set[Nat]]("«normRows»"), b.TermAs[Fun[Nat, Nat]]("λk:num. i * m + k"), e)))
			}))
		U, uData := a.ObtainAs[Fun2[Nat, Fun[Nat, Nat], A]](
			"choose a linear form for every variable of P",
			"∃U:(num → (num → num) → A). ∀i:num. "+
				"    i ≤ n ⇒ "+
				"    homogeneous_polynomial(field_ring(L), N, 1, U(i)) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀h:num. h ≤ N ⇒ x(h) ∈ L.carrier) ⇒ "+
				"        polynomial_value(field_ring(L), U(i), x) = «extensionPoint»(x, i))",
			By(rowForms),
			Named("U"))
		G, gDef := a.LetAs[poly](
			"G",
			"polynomial_algebra_eval(field_ring(L), "+
				"    «extensionPolynomials», "+
				"    polynomial_algebra_const(field_ring(L)), "+
				"    U, "+
				"    P)")
		one := a.TermAs[Nat]("1")
		gForm := a.Have(
			"substituting linear forms keeps the degree d",
			"homogeneous_polynomial(field_ring(L), N, d, G)",
			By(
				field.RingOn.Read(L),
				uData,
				gDef,
				pForm,
				homogeneous_polynomial.FormComposition.At(lRing, n, N, d, one, P, U),
				nat_arith.OneMul.At(d)))
		pIn := a.Have(
			"P is a polynomial in its variables",
			"P ∈ polynomial_algebra(field_ring(L), {i:num | i ≤ n})",
			By(pForm, homogeneous_polynomial.FormPolynomial.At(lRing, n, d, P)))
		uPoly := a.Have(
			"the substituted forms are polynomials in the scalar variables",
			"∀i:num. i ≤ n ⇒ U(i) ∈ «extensionPolynomials».carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				row := b.Assume()
				b.Show(
					"a form is a polynomial",
					By(
						row,
						uData.At(i),
						homogeneous_polynomial.FormPolynomial.At(lRing, N, one, b.TermAs[poly]("U(i)"))))
			}))
		gValue := a.Have(
			"at a point of K, G takes P's value at the basis expansions, a member of L",
			Statement{
				Binders:    "∀x:(num → A).",
				Hypotheses: []string{"∀h:num. h ≤ N ⇒ x(h) ∈ K"},
				Conclusion: "polynomial_value(field_ring(L), G, x) = " +
					"polynomial_value(field_ring(L), P, «extensionPoint»(x)) ∧ " +
					"polynomial_value(field_ring(L), G, x) ∈ L.carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, A]]()
				point := b.Assume()
				inL := b.Have(
					"the point lies in L",
					"∀h:num. h ≤ N ⇒ x(h) ∈ L.carrier",
					By(point, subfield, field.SubfieldSubset.At(l, K), set_basic.SubsetDef))
				substituted := b.Have(
					"evaluate the substituted forms first",
					"polynomial_value(field_ring(L), G, x) = "+
						"polynomial_value(field_ring(L), P, λi:num. polynomial_value(field_ring(L), U(i), x))",
					Simp(Fwd(polynomial_encoding.PolynomialValueDef)),
					BySets(
						field.RingOn.Read(L),
						uPoly,
						inL,
						gDef,
						pIn,
						records,
						polynomial_algebra_evaluation.PolynomialAlgebraEvalSubstitution.At(lRing, rows, slots, P, U, x)))
				rowAgreement := b.Have(
					"the substituted forms take the basis expansions",
					"∀i:num. i ≤ n ⇒ polynomial_value(field_ring(L), U(i), x) = «extensionPoint»(x, i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						row := c.Assume()
						c.Show(
							"the linear form of row i",
							By(row, inL, uData.At(i)))
					}))
				valueInField := b.Have(
					"G's value lies in L",
					"polynomial_value(field_ring(L), G, x) ∈ L.carrier",
					BySets(
						Normalized,
						inL,
						gForm,
						field.RingOn.Read(L),
						ring_homomorphism.RingHomIdentity.At(lRing),
						polynomial_encoding.PolynomialValueDef.At(lRing, G, x),
						homogeneous_polynomial.FormPolynomial.At(lRing, N, d, G),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalIn.At(
							lRing, lRing, b.TermAs[Fun[A, A]]("λa:A. a"), x, slots, G)))
				b.Show(
					"P reads its variables up to n alone",
					By(
						rowAgreement,
						substituted,
						pIn,
						valueInField,
						polynomial_encoding.ParameterEvaluationOnSlots.At(
							lRing,
							rows,
							P,
							b.TermAs[Fun[Nat, A]]("λi:num. polynomial_value(field_ring(L), U(i), x)"),
							b.TermAs[Fun[Nat, A]]("«extensionPoint»(x)"))))
			}))
		Q, qData := a.ObtainAs[poly](
			"the norm of G's value at a point of K is a form of degree d·m over K",
			"∃Q:((num → num) → A). "+
				"    homogeneous_polynomial(«normScalars», N, d * m, Q) ∧ "+
				"    (∀x:(num → A). "+
				"        (∀h:num. h ≤ N ⇒ x(h) ∈ K) ⇒ "+
				"        polynomial_value(«normScalars», Q, x) = "+
				"        field_norm(field_ring(L), K, polynomial_value(field_ring(L), G, x)))",
			By(subfield, extension, mDef, gForm, FieldNormForm.Read(L).At(K, N, d, G)),
			Named("Q"))
		normParts := a.Conjuncts(
			qData,
			"Q is a form of degree d·m",
			"Q takes the norm of G's value")
		x, xData := a.ObtainAs[Fun[Nat, A]](
			"K being quasi-algebraically closed, the form has a nontrivial zero",
			"∃x:(num → A). "+
				"    (∀h:num. h ≤ N ⇒ x(h) ∈ K) ∧ "+
				"    (∃h:num. h ≤ N ∧ x(h) ≠ L.zero) ∧ "+
				"    polynomial_value(«normScalars», Q, x) = L.zero",
			By(
				a.Unfolded(quasiClosed, QuasiClosedFieldDef).At(N, a.TermAs[Nat]("d * m"), Q),
				degreeBound,
				normParts[0],
				records,
				field.RestrictFieldRing.At(l, K)),
			Named("x"))
		valid := a.Conjuncts(
			xData,
			"the coordinates lie in K",
			"some coordinate is nonzero",
			"the norm form vanishes")
		gAt := a.Have(
			"G takes P's value at the basis expansions, a member of L",
			"polynomial_value(field_ring(L), G, x) = "+
				"polynomial_value(field_ring(L), P, «extensionPoint»(x)) ∧ "+
				"polynomial_value(field_ring(L), G, x) ∈ L.carrier",
			By(valid[0], gValue.At(x)))
		v := a.TermAs[A]("polynomial_value(field_ring(L), G, x)")
		vanishes := a.Have(
			"a member of L with zero norm is zero",
			"polynomial_value(field_ring(L), P, «extensionPoint»(x)) = L.zero",
			By(
				L,
				subfield,
				extension,
				gAt,
				valid[0],
				valid[2],
				normParts[1].At(x),
				field_norm.FieldNormZeroIffZero.At(l, K, v)))
		moduleOn := a.Have(
			"L is a vector space over K",
			"module_on(«normScalars», «normSpace»)",
			By(subfield, field_extension.SubfieldScalars.Read(L).At(K)))
		basisImage := a.Have(
			"the basis is the image of its enumeration",
			"«normBasis» = image(e, «normRows»)",
			BySets())
		expansions := a.Have(
			"each basis expansion lies in L, with the coordinates at its addresses",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ≤ n"},
				Conclusion: "«extensionPoint»(x, i) ∈ L.carrier ∧ " +
					"(∀k:num. k < m ⇒ «basisCoordinate»(k, «extensionPoint»(x, i)) = x(i * m + k))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				row := b.Assume()
				inK := b.Have(
					"the addressed coordinates lie in K",
					"∀k:num. k < m ⇒ x(i * m + k) ∈ «normScalars».carrier",
					By(row, inRange, valid[0], records))
				b.Show(
					"an indexed basis expansion keeps its coefficients",
					By(
						inK,
						basisImage,
						moduleOn,
						indexed,
						records,
						module_dimension.IndexedBasisSumCoordinates.At(
							scalars, space, m, e, b.TermAs[Fun[Nat, A]]("λk:num. x(i * m + k)"))))
			}))
		h, nonzero := a.UnpackAs[Nat](valid[1], "h")
		i, _, address := a.Obtain2As[Nat, Nat](
			"locate the nonzero coordinate in a basis expansion",
			"∃i k:num. i ≤ n ∧ k < m ∧ i * m + k = h",
			By(nonzero, covered.At(h)),
			Named("i", "k"))
		basisSet := a.TermAs[Set[A]]("«normBasis»")
		inBasisSet := a.Have(
			"e(k) is a basis vector",
			"e(k) ∈ «normBasis»",
			BySets(address))
		spans := a.Have(
			"the indexed vectors form a finite basis",
			"finite(«normBasis») ∧ module_basis(«normScalars», «normSpace», «normBasis»)",
			By(indexed, basisImage, linear_independence.IndexedBasisImage.At(scalars, space, m, e)))
		nonzeroPoint := a.Have(
			"the basis expansion with a nonzero coordinate is nonzero",
			"«extensionPoint»(x, i) ≠ L.zero",
			By(
				address,
				expansions.At(i),
				nonzero,
				records,
				spans,
				inBasisSet,
				module_dimension.BasisCoordinateLinear.Read(moduleOn).At(basisSet, a.TermAs[A]("e(k)")),
				module_homomorphism.HomZero.At(
					scalars,
					space,
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(«normScalars»)"),
					a.TermAs[Fun[A, A]]("λv:A. «basisCoordinate»(k, v)")),
				module_record.RegularModuleDef.At(scalars),
				field.FieldRingDef.At(l)))
		a.Show(
			"take the basis expansions of the zero",
			Witness(a.TermAs[Fun[Nat, A]]("«extensionPoint»(x)")),
			By(expansions, address, nonzeroPoint, vanishes))
	})
}
