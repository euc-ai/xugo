package different

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/functional_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/lattice_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_colength"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// CodifferentIndexDiscriminant — the codifferent modulo the ring of integers
// has order equal to the absolute field discriminant.
var CodifferentIndexDiscriminant = codifferentIndexDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "CodifferentIndexDiscriminant",
	Key:  "prop_e5a4d6dd6f2c4a4c",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A).",
		Hypotheses: []string{"number_field(L)"},
		Conclusion: "finite(«Quotient») ∧ " +
			"card(«Quotient») = num_of_int(int_abs(integer_field_discriminant(L)))",
		Abbrev: Abbrev{
			{Name: "Z", Text: "integer_image(field_ring(L))"},
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "Zr", Text: "restrict_ring(field_ring(L), «Z»)"},
			{Name: "Qr", Text: "restrict_ring(field_ring(L), rational_image(L))"},
			{Name: "M", Text: "regular_module(field_ring(L))"},
			{Name: "OZ", Text: "restrict_module(«M», «O»)"},
			{Name: "C", Text: "trace_dual(L, rational_image(L), «O», «Z»)"},
			{Name: "CZ", Text: "restrict_module(«M», «C»)"},
			{Name: "Quotient", Text: "left_cosets(L.add, «C», «O»)"},
			{Name: "I", Text: "{k:num | k < n}"},
			{Name: "E", Text: "{e(k):A | k:num | k < n}"},
			{Name: "SpanE", Text: "module_span(«Zr», «M», «E»)"},
			{Name: "F", Text: "image(d, «E»)"},
			{Name: "DualVectors", Text: "λk:num. d(e(k))"},
			{Name: "P", Text: "restrict_module(«M», rational_image(L))"},
			{Name: "Pairing", Text: "λv x:A. field_trace(L, rational_image(L), v * x)"},
			{Name: "U", Text: "basis_change_matrix(«Zr», «CZ», n, «DualVectors», e)"},
			{Name: "G", Text: "λi j:num. " +
				"    COND(i < n ∧ j < n, field_trace(L, rational_image(L), L.mul(e(i), e(j))), L.zero)"},
			{Name: "QCoord", Text: "module_basis_coordinates(«Qr», «M», «F»)"},
			{Name: "ZCoord", Text: "module_basis_coordinates(«Zr», «CZ», «F»)"},
			{Name: "TraceSlice", Text: "λx z:A. field_trace(L, rational_image(L), z * x)"},
			{Name: "Summands", Text: "λv x z:A. L.mul(«QCoord»(v, z), «TraceSlice»(x, z))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], numberField Fact) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		Q := a.TermAs[Set[A]]("rational_image(L)")
		Z, O, C := a.TermAs[Set[A]]("«Z»"), a.TermAs[Set[A]]("«O»"), a.TermAs[Set[A]]("«C»")
		Zr, Qr := a.TermAs[module_record.RingOps[A]]("«Zr»"), a.TermAs[module_record.RingOps[A]]("«Qr»")
		M := a.TermAs[module_record.ModuleOps[A, A]]("«M»")
		OZ := a.TermAs[module_record.ModuleOps[A, A]]("«OZ»")
		CZ := a.TermAs[module_record.ModuleOps[A, A]]("«CZ»")
		P := a.TermAs[module_record.ModuleOps[A, A]]("«P»")
		numberData := a.Conjuncts(
			a.Unfolded(numberField, number_field.NumberFieldDef),
			"L is a field",
			"L has characteristic zero",
			"L has finite rational dimension")
		charZero, finiteDimension := numberData[1], numberData[2]
		scalarData := a.Conjuncts(
			GroupPremises(L, numberField, number_field.NumberFieldScalars.At(fieldL)),
			"L has characteristic zero",
			"the rational image is a subfield",
			"the integer image lies in the rational image",
			"the integer image is a commutative ring",
			"the integer image is a principal ideal domain",
			"L is a module over the integer image",
			"L is a module over the rational image")
		subQ, zInQ, moduleZ, moduleQ := scalarData[1], scalarData[2], scalarData[5], scalarData[6]
		components := a.Have(
			"the restrictions keep the carriers and operations used below",
			"«M».carrier = L.carrier ∧ "+
				"«OZ».carrier = «O» ∧ "+
				"«CZ».carrier = «C» ∧ "+
				"«Zr».zero = L.zero ∧ "+
				"«Qr».carrier = rational_image(L) ∧ "+
				"«Qr».add = L.add ∧ "+
				"«Qr».mul = L.mul ∧ "+
				"«Qr».zero = L.zero ∧ "+
				"«P».carrier = rational_image(L) ∧ "+
				"«P».add = L.add ∧ "+
				"«P».zero = L.zero ∧ "+
				"«P».smul = L.mul",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictRingDef),
				Fwd(field.FieldRingDef)),
			Basic())
		fullCarrier := a.Have(
			"restricting to the entire field leaves the regular module unchanged",
			"restrict_module(«M», L.carrier) = «M»",
			By(components, module_record.RestrictModuleCarrier.At(M)))
		finiteExtension := a.Have(
			"L is finite over the rational image",
			"finite_extension(L, rational_image(L), L.carrier)",
			By(
				Normalized,
				finiteDimension,
				fullCarrier,
				field_extension.FiniteExtensionDef.At(fieldL, Q, a.TermAs[Set[A]]("L.carrier"))))
		nondegenerate := a.Have(
			"the trace pairing over the rationals is nondegenerate",
			Statement{
				Binders:    "∀x:A.",
				Hypotheses: []string{"x ∈ L.carrier", "x ≠ L.zero"},
				Conclusion: "∃y:A. y ∈ L.carrier ∧ field_trace(L, rational_image(L), x * y) ≠ L.zero",
			},
			By(charZero, subQ, finiteExtension, field_trace.CharZeroTraceNondegenerate.Read(L).At(Q)))
		zSubring := a.Have(
			"the integer image is a subring of L",
			"subring(field_ring(L), «Z»)",
			By(charZero, int_lattice.IntegerRationalImagesStructure.Read(L)))
		n, e, integral := a.Unpack2As[Nat, Fun[Nat, A]](
			GroupPremises(L, numberField, ring_of_integers.IntegralBasisExists.At(fieldL)), "n", "e")
		I, E := a.TermAs[Set[Nat]]("«I»"), a.TermAs[Set[A]]("«E»")
		eZ := a.Have(
			"the integral basis is indexed over the integer image",
			"indexed_module_basis(«Zr», «OZ», n, e)",
			By(integral, ring_of_integers.IntegralBasisDef.At(R, n, e)))
		imageBasis := a.Conjuncts(
			GroupPremises(eZ, linear_independence.IndexedBasisImage.At(Zr, OZ, n, e)),
			"the integral basis set is finite",
			"the integral basis has n distinct vectors",
			"the integral basis set is a basis of the integer lattice",
			"the integral basis is indexed without repetition")
		finiteE, setBasisZ, eInjective := imageBasis[0], imageBasis[2], imageBasis[3]
		fullO := a.Have(
			"the ring of integers is a full integer lattice",
			"full_integer_lattice(L, «O»)",
			By(numberField, ring_of_integers.RingOfIntegersFreeRankN.Read(L)))
		setBasisQ := a.Have(
			"the same basis set is a rational basis for L",
			"module_basis(«Qr», «M», «E»)",
			By(charZero, fullO, finiteE, setBasisZ, int_lattice.FullLatticeBasisRational.Read(L).At(O, E)))
		eInO := a.Have(
			"the integral basis vectors lie in the ring of integers",
			"«E» ⊆ «O»",
			By(components, linear_independence.BasisInCarrier.Read(setBasisZ)))
		span := a.Have(
			"the integral basis spans the ring of integers in L",
			"«SpanE» = «O»",
			By(
				components,
				eInO,
				setBasisZ,
				numberField,
				ring_of_integers.RingOfIntegersIntegerModule.Read(L),
				linear_independence.ModuleBasisDef.At(Zr, OZ, E),
				linear_independence.SpanRestrict.Read(moduleZ).At(O, E)))
		contains := a.Have(
			"the codifferent contains the ring of integers",
			"«O» ⊆ «C»",
			By(numberField, eInO, span, ring_of_integers.RingOfIntegersInTraceDual.Read(L).At(E)))
		fullC := a.Have(
			"the codifferent is a full integer lattice",
			"full_integer_lattice(L, «C»)",
			By(numberField, fullO, ring_of_integers.TraceDualFull.Read(L).At(O)))
		d, dualData := a.UnpackAs[Fun[A, A]](
			GroupPremises(
				subQ, zInQ, zSubring, finiteE, setBasisQ, nondegenerate,
				trace_dual.TraceDualFreeLattice.Read(L).At(Q, Z, E)), "d")
		dualParts := a.Conjuncts(
			dualData,
			"the dual vectors lie in L",
			"the two bases pair to Kronecker deltas under the trace",
			"the dual vectors form a rational basis of L",
			"the trace dual is the integer span of the dual vectors",
			"the dual vectors form an integer basis of the trace dual",
			"the second trace dual returns the original lattice")
		delta, dualQ := dualParts[1], dualParts[2]
		F := a.TermAs[Set[A]]("«F»")
		f := a.TermAs[Fun[Nat, A]]("«DualVectors»")
		dualZ := a.Have(
			"the trace-dual vectors form an integer basis of the codifferent",
			"module_basis(«Zr», «CZ», «F»)",
			By(span, dualParts[4]))
		finiteF := a.Have(
			"the dual basis is finite",
			"finite(«F»)",
			By(finiteE, finite_set.FiniteImage.At(d, E)))
		dInjective := a.Have(
			"distinct integral basis vectors have distinct dual vectors",
			"injective_on(«E», d)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
				same := b.Assume()
				b.Show(
					"pairing the equal dual vectors with x forces their original vectors to agree",
					By(same, delta.At(x, x), delta.At(y, x), field.OneNotZeroOn.Read(L)))
			}))
		eIndices := a.Have(
			"each integral basis index denotes a member of the basis set",
			"∀k:num. k ∈ «I» ⇒ e(k) ∈ «E»",
			BySets())
		dualEnumeration := a.Have(
			"the indexed dual vectors enumerate the dual basis set",
			"{«DualVectors»(k):A | k:num | k < n} = «F»",
			BySets())
		fInjective := a.Have(
			"the dual enumeration is injective on the basis indices",
			"injective_on(«I», «DualVectors»)",
			Derive(func(b *Argument) {
				composite := b.Have(
					"the composition of the two enumerating maps is injective",
					"injective_on(«I», d ∘ e)",
					By(dInjective, eInjective, eIndices, functions.InjectiveOnCompose.At(d, e, I, E)))
				b.Show(
					"the composition is the dual enumeration",
					By(b.Simplified(composite, Fwd(functions.ComposeApply))))
			}))
		fZ := a.Have(
			"the codifferent has an indexed basis of the same length",
			"indexed_module_basis(«Zr», «CZ», n, «DualVectors»)",
			By(fInjective, dualZ, dualEnumeration, linear_independence.IndexedModuleBasisDef.At(Zr, CZ, n, f)))
		eInL := a.Have(
			"the original basis is contained in the field",
			"«E» ⊆ L.carrier",
			By(components, linear_independence.BasisInCarrier.Read(setBasisQ)))
		cInL := a.Have(
			"the codifferent is contained in the field",
			"«C» ⊆ L.carrier",
			Simp(Fwd(trace_dual.TraceDualDef)),
			BySets())
		qInL := a.Have(
			"the rational image is contained in the field",
			"rational_image(L) ⊆ L.carrier",
			By(field.SubfieldSubset.Read(subQ)))
		qRing := a.Have(
			"the rational image is a commutative ring",
			"comm_ring_on(«Qr»)",
			By(subQ, field.SubfieldCommRing.Read(L)))
		qAdd := a.Have(
			"the rational image uses the additive operations of the field",
			"comm_monoid_on(rational_image(L), L.add, L.zero)",
			By(components, comm_ring.AddMonoidOn.Read(qRing)))
		bilinear := a.Have(
			"multiplication followed by the trace is rationally bilinear",
			"bilinear_map(«Qr», «M», «M», «P», «Pairing»)",
			By(
				subQ,
				finiteExtension,
				field_trace.FieldTraceLinear.Read(L).At(Q),
				functional_dual.MultiplicationFunctionalBilinear.Read(L).At(
					Q, a.TermAs[Fun[A, A]]("λz:A. field_trace(L, rational_image(L), z)"))))
		deltaOnBasis := a.Have(
			"on the dual basis, pairing with an integral basis vector selects its dual",
			Statement{
				Binders:    "∀x z:A.",
				Hypotheses: []string{"x ∈ «E»", "z ∈ «F»"},
				Conclusion: "field_trace(L, rational_image(L), z * x) = COND(z = d(x), L.one, L.zero)",
			},
			Derive(func(b *Argument) {
				x, z := b.FixAs[A]("x"), b.FixAs[A]("z")
				inBasis := b.Conjuncts(
					b.Assume(),
					"x lies in the integral basis",
					"z lies in the dual basis")
				xInE, zInF := inBasis[0], inBasis[1]
				y, witness := b.ObtainAs[A](
					"write z as the dual vector corresponding to y",
					"∃y:A. z = d(y) ∧ y ∈ «E»",
					By(zInF, set_basic.InImage.At(d, E, z)))
				pieces := b.Conjuncts(
					witness,
					"z is d(y)",
					"y belongs to the integral basis")
				zEq, yInE := pieces[0], pieces[1]
				match := b.Have(
					"the dual vector matches d(x) exactly when y matches x",
					"z = d(x) ⇔ y = x",
					By(zEq, yInE, xInE, b.Unfolded(dInjective, functions.InjectiveOnDef).At(y, x)))
				b.Show(
					"the trace value is the indicated Kronecker delta",
					By(zEq, match, xInE, yInE, delta.At(y, x)))
			}))
		scalarCoordinates := a.Have(
			"rational and integer coordinates agree on the codifferent",
			"∀v:A. v ∈ «C» ⇒ «QCoord»(v) = «ZCoord»(v)",
			By(charZero, fullC, finiteF, dualZ, int_lattice.FullLatticeBasisRational.Read(L).At(C, F)))
		dualInL := a.Have(
			"the rational dual basis lies in the field module",
			"«F» ⊆ «M».carrier",
			By(linear_independence.BasisInCarrier.Read(dualQ)))
		traceCoordinates := a.Have(
			"the coefficient of a dual vector is the trace against the corresponding integral vector",
			"∀x v:A. x ∈ «E» ∧ v ∈ «C» ⇒ «ZCoord»(v, d(x)) = field_trace(L, rational_image(L), v * x)",
			Derive(func(b *Argument) {
				x, v := b.FixAs[A]("x"), b.FixAs[A]("v")
				points := b.Conjuncts(
					b.Assume(),
					"x lies in the integral basis",
					"v lies in the codifferent")
				xInE, vInC := points[0], points[1]
				xInM := b.Have(
					"x belongs to the field module",
					"x ∈ «M».carrier",
					BySets(xInE, eInL))
				vInM := b.Have(
					"v belongs to the field module",
					"v ∈ «M».carrier",
					BySets(vInC, cInL))
				dxInF := b.Have(
					"the dual vector d(x) lies in the dual basis",
					"d(x) ∈ «F»",
					BySets(xInE))
				h := b.TermAs[Fun[A, A]]("«TraceSlice»(x)")
				terms := b.TermAs[Fun[A, A]]("«Summands»(v, x)")
				slice := b.Have(
					"pairing with x is a linear functional on the field",
					"module_homomorphism(«Qr», «M», «P», «TraceSlice»(x))",
					By(
						xInM,
						bilinear,
						module_homomorphism.BilinearMapDef.At(Qr, M, M, P, b.TermAs[Fun2[A, A, A]]("«Pairing»"))))
				coefficients := b.Have(
					"the coefficients of v in the rational basis are rational",
					"∀z:A. z ∈ «F» ⇒ «QCoord»(v, z) ∈ «Qr».carrier",
					By(finiteF, dualQ, vInM, At(module_dimension.BasisCoordinatesSpec.Read(moduleQ), F, v)))
				expansion := b.Have(
					"apply the trace functional to the basis expansion of v",
					"field_trace(L, rational_image(L), v * x) = module_sum(L.add, L.zero, «F», «Summands»(v, x))",
					By(
						components,
						finiteF,
						dualQ,
						slice,
						vInM,
						module_dimension.HomBasisExpansion.At(Qr, M, P, F, h, v)))
				rationalTerms := b.Have(
					"each term of the trace expansion is rational",
					"∀z:A. z ∈ «F» ⇒ «Summands»(v, x, z) ∈ rational_image(L)",
					Derive(func(c *Argument) {
						z := c.FixAs[A]("z")
						zInF := c.Assume()
						zInM := c.Have(
							"the dual basis vector lies in the field module",
							"z ∈ «M».carrier",
							BySets(zInF, dualInL))
						value := c.Have(
							"the trace functional takes rational values",
							"field_trace(L, rational_image(L), z * x) ∈ «P».carrier",
							By(zInM, At(module_homomorphism.HomIn.Read(slice), z)))
						c.Show(
							"the summand is a product of rationals",
							By(
								components,
								zInF,
								coefficients.At(z),
								value,
								At(comm_ring.MulIn.Read(qRing),
									c.Term("«QCoord»(v, z)"), c.Term("field_trace(L, rational_image(L), z * x)"))))
					}))
				vanishing := b.Have(
					"every summand away from d(x) is zero",
					"∀z:A. z ∈ «F» ∧ z ≠ d(x) ⇒ «Summands»(v, x, z) = L.zero",
					Derive(func(c *Argument) {
						z := c.FixAs[A]("z")
						off := c.Assume()
						zero := c.Have(
							"the trace against a different dual vector is zero",
							"field_trace(L, rational_image(L), z * x) = L.zero",
							By(off, xInE, deltaOnBasis.At(x, z)))
						c.Show(
							"the zero trace annihilates the coefficient",
							By(
								components,
								off,
								coefficients.At(z),
								zero,
								At(comm_ring.MulRightZeroOn.Read(qRing), c.Term("«QCoord»(v, z)"))))
					}))
				collapse := b.Have(
					"only the summand at the dual of x contributes",
					"module_sum(L.add, L.zero, «F», «Summands»(v, x)) = «Summands»(v, x, d(x))",
					By(
						finiteF,
						dxInF,
						rationalTerms,
						vanishing,
						At(finite_sum.ModuleSumAtOneIndex.Read(qAdd), F, b.Term("d(x)"), terms)))
				unit := b.Have(
					"the trace pairing of d(x) against x is one",
					"field_trace(L, rational_image(L), d(x) * x) = L.one",
					By(xInE, dxInF, deltaOnBasis.At(x, b.Term("d(x)"))))
				coefficientInL := b.Have(
					"the rational coordinate at d(x) is an element of the field",
					"«QCoord»(v, d(x)) ∈ L.carrier",
					BySets(qInL, dxInF, coefficients.At(b.Term("d(x)"))))
				surviving := b.Have(
					"the surviving summand is the coordinate at d(x)",
					"«Summands»(v, x, d(x)) = «QCoord»(v, d(x))",
					ByArith(L, coefficientInL, unit))
				b.Show(
					"the trace is the rational coordinate and hence the integer coordinate",
					By(vInC, scalarCoordinates.At(v), expansion, collapse, surviving))
			}))
		entries := a.Have(
			"the change-of-basis entries are the trace Gram entries, with the same zero padding",
			"∀i j:num. «U»(i, j) = «G»(i, j)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				changeEntry := linear_determinant.BasisChangeMatrixDef.At(Zr, CZ, n, f, e, i, j)
				b.Cases(b.Term("i < n ∧ j < n"))
				b.When(
					"inside the Gram block use the trace coordinate of the jth integral vector",
					func(c *Argument, inside Fact) {
						ei, ej := c.TermAs[A]("e(i)"), c.TermAs[A]("e(j)")
						basisVectors := c.Have(
							"the two indices select integral basis vectors",
							"e(i) ∈ «E» ∧ e(j) ∈ «E»",
							BySets(inside))
						jInC := c.Have(
							"the jth integral basis vector lies in the codifferent",
							"e(j) ∈ «C»",
							BySets(basisVectors, eInO, contains))
						inL := c.Have(
							"both integral basis vectors lie in the field",
							"e(i) ∈ L.carrier ∧ e(j) ∈ L.carrier",
							BySets(basisVectors, eInL))
						commute := c.Have(
							"the two basis vectors commute under field multiplication",
							"e(j) * e(i) = e(i) * e(j)",
							ByArith(L, inL))
						c.Show(
							"the coordinate equals the trace of the Gram product",
							By(inside, basisVectors, jInC, commute, dualEnumeration, traceCoordinates.At(ei, ej), changeEntry))
					})
				b.Otherwise(
					"outside the Gram block both entries are zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"both matrices have zero padding",
							By(outside, components, changeEntry))
					})
			}))
		sameMatrix := a.Have(
			"the integer change-of-basis matrix is the trace Gram matrix",
			"«U» = «G»",
			Funext(),
			By(entries))
		index := a.Have(
			"the lattice-index formula gives the absolute determinant of the change of basis",
			"finite(«Quotient») ∧ "+
				"real_of_num(card(«Quotient»)) = |rational_value(L, determinant(«Zr», n, «U»))|",
			By(
				numberField,
				fullC,
				fullO,
				contains,
				fZ,
				eZ,
				lattice_determinant.LatticeIndexEqAbsDet.Read(L).At(C, O, n, f, e)))
		discriminantDet := a.Have(
			"the same field operations compute the Gram determinant in either scalar ring",
			"basis_discriminant(L, n, e) = determinant(«Zr», n, «G»)",
			Simp(
				Fwd(discriminant.DiscriminantDef),
				Fwd(determinant.DeterminantDef),
				Fwd(module_record.RestrictRingDef)),
			Refl())
		integerDisc := a.Have(
			"the determinant is the field image of the integer discriminant",
			"determinant(«Zr», n, «U») = integer_map(field_ring(L), integer_field_discriminant(L))",
			By(
				sameMatrix,
				discriminantDet,
				numberField,
				integral,
				discriminant.IntegralBasisDiscriminantIndependent.Read(L).At(n, e)))
		z := a.TermAs[Int]("integer_field_discriminant(L)")
		rationalEmbedding := a.Have(
			"the rational embedding extends the integer embedding and has the rational value as its inverse",
			"(∀z:int. rational_map(L, real_of_int(z)) = integer_map(field_ring(L), z)) ∧ "+
				"(∀r:real. rational(r) ⇒ rational_value(L, rational_map(L, r)) = r)",
			By(charZero, rational_image.RationalEmbedding.Read(L)))
		representative := a.Have(
			"the rational value of the integer discriminant image is its real representative",
			"rational_value(L, integer_map(field_ring(L), integer_field_discriminant(L))) = "+
				"real_of_int(integer_field_discriminant(L))",
			By(rationalEmbedding, rational.IntegerRational, real_int.RepresentativeIsInteger))
		absolute := a.TermAs[Int]("int_abs(integer_field_discriminant(L))")
		naturalAbs := a.TermAs[Nat]("num_of_int(int_abs(integer_field_discriminant(L)))")
		absoluteRepresentative := a.Have(
			"the absolute discriminant is represented by its nonnegative natural number",
			"real_of_num(num_of_int(int_abs(integer_field_discriminant(L)))) = "+
				"real_of_int(int_abs(integer_field_discriminant(L)))",
			By(
				Normalized,
				int_ring.AbsNonneg.At(z),
				int_embed.NumOfIntSection.At(absolute),
				real_int.OfNumBridge.At(naturalAbs)))
		indexValue := a.Have(
			"the quotient cardinality and the absolute discriminant have the same real value",
			"real_of_num(card(«Quotient»)) = real_of_num(num_of_int(int_abs(integer_field_discriminant(L))))",
			By(index, integerDisc, representative, absoluteRepresentative, real_int.AbsBridge.At(z)))
		a.Show(
			"injectivity of the natural number embedding gives the quotient cardinality",
			By(index, indexValue, real_construction.OfNumEq))
	}),
})}

var DifferentNormDiscriminant = differentNormDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "DifferentNormDiscriminant",
	Key:  "prop_f98c488b577cdd06",
	Reading: "This comparison uses quotient cardinality " +
		"directly and does not require fractional norm extension.",
	Deps: []registry.EntryLike{
		CodifferentStructure,
		CodifferentIndexDiscriminant,
		ideal_colength.InvertibleQuotientCardinality,
		ring_of_integers.NonzeroIdealFiniteIndex,
		ideal_norm.IdealNormDef,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_on(A).",
		Hypotheses: []string{
			"number_field(L)",
		},
		Conclusion: "number_ideal_norm(field_ring(L), number_different(L)) = " +
			"num_of_int(int_abs(integer_field_discriminant(L)))",
	},
		"Twist R/D by the invertible codifferent. Since the product of different and codifferent is R, "+
			"its cardinality is that of the codifferent modulo R, already computed by the discriminant index."),
})}
