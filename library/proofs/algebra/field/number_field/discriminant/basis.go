package discriminant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/lattice_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_pairing"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// DiscriminantBasisChange — a linear change of the tuple multiplies its
// trace discriminant by the square of the matrix determinant.
var DiscriminantBasisChange = discriminantBasisChangeThm{family.Add(registry.ProofEntry{
	Name: "DiscriminantBasisChange",
	Key:  "prop_788cb2e00568e6ff",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). ∀n:num. ∀e f:(num → A). ∀U:(num → num → A).",
		Hypotheses: []string{
			"number_field(L)",
			"matrix_over(restrict_ring(field_ring(L), rational_image(L)), n, U)",
			"∀i:num. " +
				"    i < n ⇒ " +
				"    e(i) ∈ L.carrier ∧ f(i) = module_sum(L.add, L.zero, {j:num | j < n}, λj:num. e(j) * U(j, i))",
		},
		Conclusion: "basis_discriminant(L, n, f) = " +
			"monoid_pow(L.mul, " +
			"    L.one, " +
			"    determinant(restrict_ring(field_ring(L), rational_image(L)), n, U), " +
			"    2) * " +
			"basis_discriminant(L, n, e)",
		Abbrev: Abbrev{
			{Name: "R", Text: "restrict_ring(field_ring(L), rational_image(L))"},
			{Name: "DU", Text: "determinant(«R», n, U)"},
			{Name: "J", Text: "matrix_product(«R», n, E, U)"},
			{Name: "F", Text: "matrix_product(«R», n, transpose(U), «J»)"},
			{Name: "M", Text: "regular_module(field_ring(L))"},
			{Name: "N", Text: "regular_module(«R»)"},
			{Name: "I", Text: "{k:num | k < n}"},
			{Name: "B", Text: "λx:A. λy:A. field_trace(L, rational_image(L), L.mul(x, y))"},
			{Name: "S", Text: "λc:(num → A). λv:(num → A). " +
				"    module_sum(L.add, L.zero, «I», λk:num. L.mul(v(k), c(k)))"},
			{Name: "G", Text: "λv:(num → A). λi:num. λj:num. COND(i < n ∧ j < n, «B»(v(i), v(j)), L.zero)"},
			{Name: "H", Text: "matrix_product(«R», n, «G»(e), U)"},
			{Name: "T", Text: "matrix_product(«R», n, transpose(U), «H»)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			detCongruence := ctx.Lemma(Statement{
				Binders: "∀L:field_on(A). ∀n:num. ∀E U:(num → num → A).",
				Hypotheses: []string{
					"comm_ring_on(«R»)",
					"matrix_over(«R», n, E)",
					"matrix_over(«R», n, U)",
				},
				Conclusion: "determinant(«R», " +
					"    n, " +
					"    matrix_product(«R», n, transpose(U), matrix_product(«R», n, E, U))) = " +
					"monoid_pow(L.mul, L.one, determinant(«R», n, U), 2) * determinant(«R», n, E)",
			},
				func(a *Argument, _ field.FieldFact[on.L], n *Expr[Nat], E, U *Mat[A, DimN, DimN], h2 Fact) {
					transposeIn := a.Have(
						"transpose preserves the support and permutes the entries",
						"matrix_over(«R», n, transpose(U))",
						By(
							h2,
							At(matrix.MatrixOverDef.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, U),
							At(
								matrix.MatrixOverDef.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)")),
							At(matrix.TransposeMatrix.Inst[A](), a.TermAs[A]("«R».zero"), n, n, U),
							At(matrix.TransposeDef.Inst[A](), U)),
					)
					productIn := a.Have(
						"the right matrix product has rational entries",
						"matrix_over(«R», n, «J»)",
						By(h2, At(matrix.MatrixProductOver.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, E, U)),
					)
					detProduct := a.Have(
						"multiplicativity and transposition give three determinant factors",
						"determinant(«R», n, «F») = «R».mul(«DU», «R».mul(determinant(«R», n, E), «DU»))",
						By(
							h2,
							transposeIn,
							productIn,
							At(
								determinant.DeterminantMultiplicative.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)"),
								a.TermAs[Fun2[Nat, Nat, A]]("«J»")),
							At(
								determinant.DeterminantMultiplicative.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								E,
								U),
							At(determinant.DeterminantTranspose.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, U)),
					)
					detScalars := a.Have(
						"the two determinants are rational scalars",
						"«DU» ∈ «R».carrier ∧ determinant(«R», n, E) ∈ «R».carrier",
						By(
							h2,
							At(determinant.DeterminantInCarrier.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, U),
							At(determinant.DeterminantInCarrier.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, E)),
					)
					mulAndOne := a.Have(
						"restriction preserves the multiplication and one",
						"«R».mul = L.mul ∧ «R».one = L.one",
						Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
						Basic(),
					)
					givenParts := a.Conjuncts(
						h2,
						"the rational scalars form a commutative ring",
						"E is a matrix over the scalars",
						"U is a matrix over the scalars")
					regroup := a.Have(
						"gather the two copies of the change-of-basis determinant",
						"«R».mul(«DU», «R».mul(determinant(«R», n, E), «DU»)) = "+
							"«R».mul(«R».mul(«DU», «DU»), determinant(«R», n, E))",
						ByArith(givenParts[0], detScalars))
					detSquare := a.Have(
						"the two factors of the change-of-basis determinant are its square",
						"determinant(«R», n, «F») = «R».mul(monoid_pow(«R».mul, «R».one, «DU», 2), determinant(«R», n, E))",
						By(
							detProduct,
							regroup,
							detScalars,
							At(comm_monoid.PowTwoOn.Read(comm_ring.MulMonoidOn.Read(givenParts[0])), a.TermAs[A]("«DU»"))))
					a.Show(
						"the scalar ring uses the field multiplication and one",
						By(detSquare, mulAndOne),
					)
				})
			linearCombination := ctx.Lemma(Statement{
				Binders: "∀L:field_on(A). ∀n:num. ∀h:(A → A). ∀e c:(num → A).",
				Hypotheses: []string{
					"module_homomorphism(«R», «M», «N», h)",
					"∀k:num. k < n ⇒ e(k) ∈ L.carrier ∧ c(k) ∈ «R».carrier",
				},
				Conclusion: "h(module_sum(L.add, L.zero, {k:num | k < n}, λk:num. c(k) * e(k))) = " +
					"module_sum(L.add, L.zero, {k:num | k < n}, λk:num. c(k) * h(e(k)))",
			},
				func(
					a *Argument,
					_ field.FieldFact[on.L],
					n *Expr[Nat],
					h *Arrow[A, A],
					e, c *Arrow[Nat, A],
					h2 Fact,
				) {
					a.Do(
						By(
							h2,
							At(num_segment.FiniteBelowStrict, n),
							At(
								module_homomorphism.HomCombination.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[A](), TypeBinder.BindC[A](), TypeBinder.BindD[Nat]()),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«M»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«N»"),
								h,
								a.TermAs[Set[Nat]]("«I»"),
								c,
								e)),
					)
				})
			commuteSummands := ctx.Lemma(Statement{
				Binders: "∀L:field_on(A). ∀n:num. ∀x y:(num → A).",
				Hypotheses: []string{
					"∀k:num. k < n ⇒ x(k) ∈ L.carrier ∧ y(k) ∈ L.carrier",
				},
				Conclusion: "module_sum(L.add, L.zero, {k:num | k < n}, λk:num. x(k) * y(k)) = " +
					"module_sum(L.add, L.zero, {k:num | k < n}, λk:num. y(k) * x(k))",
			},
				func(a *Argument, L field.FieldFact[on.L], n *Expr[Nat], x, y *Arrow[Nat, A], h2 Fact) {
					a.Do(
						By(
							comm_ring.MulCommOn.Read(field.RingOn.Read(L)),
							h2,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
								a.TermAs[Op[A]]("L.add"),
								a.TermAs[A]("L.zero"),
								a.TermAs[Set[Nat]]("«I»"),
								a.TermAs[Fun[Nat, A]]("λk:num. x(k) * y(k)"),
								a.TermAs[Fun[Nat, A]]("λk:num. y(k) * x(k)"))),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					L field.FieldFact[on.L],
					n *Expr[Nat],
					e, f *Vec[A, DimN],
					U *Mat[A, DimN, DimN],
					h2 Fact,
				) {
					givens := a.Conjuncts(
						h2,
						"L is a number field",
						"U is a matrix over the rationals",
						"f is formed by the column combinations of e")
					numberField, coefficientsOver, columns := givens[0], givens[1], givens[2]
					rationalSubfield := a.Have(
						"the rational image is a subfield",
						"subfield(L, rational_image(L))",
						By(L, numberField, At(number_field.NumberFieldScalars.Inst[A](), a.TermAs[FieldOps[A]]("L"))),
					)
					scalars := a.Have(
						"the rational image is a commutative ring",
						"comm_ring_on(«R»)",
						By(rationalSubfield, At(field.SubfieldCommRing.Read(L), a.TermAs[Set[A]]("rational_image(L)"))),
					)
					finiteExtension := a.Have(
						"L is finite over its rational image",
						"finite_extension(L, rational_image(L), L.carrier)",
						Simp(
							Fwd(field_extension.FiniteExtensionDef),
							Fwd(module_record.RegularModuleDef),
							Fwd(field.FieldRingDef),
							Fwd(module_record.RestrictModuleDef)),
						By(
							numberField,
							At(number_field.NumberFieldDef.Inst[A](), a.TermAs[FieldOps[A]]("L")),
							At(module_record.RegularModuleDef.Inst[A](), a.TermAs[module_record.RingOps[A]]("field_ring(L)")),
							At(field.FieldRingDef.Inst[A](), a.TermAs[FieldOps[A]]("L"))),
					)
					bilinear := a.Have(
						"the trace pairing is bilinear over the rational image",
						"bilinear_pairing(«R», «M», «B»)",
						By(
							L,
							rationalSubfield,
							finiteExtension,
							At(
								field_trace.TracePairingBilinear.Inst[A](),
								a.TermAs[FieldOps[A]]("L"),
								a.TermAs[Set[A]]("rational_image(L)"))),
					)
					ambientCarrier := a.Have(
						"the regular module has L's carrier",
						"«M».carrier = L.carrier",
						By(module_record.RegularModuleDef, field.FieldRingDef),
					)
					scalarCarrier := a.Have(
						"the scalar module has the rational carrier",
						"«N».carrier = «R».carrier",
						By(module_record.RegularModuleDef),
					)
					scalarOperations := a.Have(
						"restriction preserves addition, multiplication and zero",
						"«R».mul = L.mul ∧ «R».add = L.add ∧ «R».zero = L.zero",
						By(module_record.RestrictRingDef, field.FieldRingDef),
					)
					rationalInL := a.Have(
						"the rational scalars lie in L",
						"«R».carrier ⊆ L.carrier",
						By(
							rationalSubfield,
							At(
								field.SubfieldSubset.Inst[A](), a.TermAs[FieldOps[A]]("L"), a.TermAs[Set[A]]("rational_image(L)"))),
					)
					coefficients := a.Have(
						"every entry of U is a rational scalar",
						"∀i j:num. U(i, j) ∈ «R».carrier",
						By(
							scalars,
							coefficientsOver,
							At(matrix.MatrixOverEntries.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, U)),
					)
					coefficientsInL := a.Have(
						"the coefficients also lie in L",
						"∀i j:num. U(i, j) ∈ L.carrier",
						BySets(coefficients, rationalInL),
					)
					eIn := a.Have(
						"the entries of e lie in L",
						"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
						By(columns),
					)
					fixLeft := a.Have(
						"fixing the left argument gives a linear functional",
						"∀x:A. x ∈ L.carrier ⇒ module_homomorphism(«R», «M», «N», λy:A. «B»(x, y))",
						By(
							bilinear,
							ambientCarrier,
							At(
								linear_pairing.BilinearPairingDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«M»"),
								a.TermAs[Fun2[A, A, A]]("«B»"))),
					)
					fixRight := a.Have(
						"fixing the right argument gives a linear functional",
						"∀y:A. y ∈ L.carrier ⇒ module_homomorphism(«R», «M», «N», λx:A. «B»(x, y))",
						By(
							bilinear,
							ambientCarrier,
							At(
								linear_pairing.BilinearPairingDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«M»"),
								a.TermAs[Fun2[A, A, A]]("«B»"))),
					)
					fIn := a.Have(
						"the entries of f are finite sums in L",
						"∀i:num. i < n ⇒ f(i) ∈ L.carrier",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]()
							within := b.Assume()
							b.Show(
								"the sum of the column products lies in L",
								By(
									comm_ring.MulIn.Read(field.RingOn.Read(L)),
									columns.At(i),
									within,
									eIn,
									coefficientsInL,
									num_segment.FiniteBelowStrict.At(n),
									finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(field.RingOn.Read(L))).At(
										a.TermAs[Set[Nat]]("«I»"),
										b.TermAs[Fun[Nat, A]]("λk:num. e(k) * U(k, i)"))))
						}))
					rationalPair := a.Have(
						"the trace pairing takes rational values",
						"∀x y:A. x ∈ L.carrier ∧ y ∈ L.carrier ⇒ «B»(x, y) ∈ «R».carrier",
						By(
							fixLeft,
							ambientCarrier,
							scalarCarrier,
							At(
								module_homomorphism.HomIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A](), TypeBinder.BindC[A]()),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«M»"),
								a.TermAs[module_record.ModuleOps[A, A]]("«N»"))),
					)
					zeroIn := a.Have(
						"zero is rational",
						"L.zero ∈ «R».carrier",
						By(
							rationalSubfield,
							At(
								field.SubfieldZero.Inst[A](), a.TermAs[FieldOps[A]]("L"), a.TermAs[Set[A]]("rational_image(L)"))),
					)
					gramPadded := a.Have(
						"the Gram matrix of e vanishes outside the index range",
						"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «G»(e, i, j) = «R».zero",
						By(scalarOperations, nat_order.NotLessThan),
					)
					gramEntries := a.Have(
						"the Gram entries are rational",
						"∀i j:num. «G»(e, i, j) ∈ «R».carrier",
						By(rationalPair, eIn, zeroIn),
					)
					gramOver := a.Have(
						"the Gram matrix of e is over the rationals",
						"matrix_over(«R», n, λi:num. λj:num. «G»(e, i, j))",
						By(
							scalars,
							gramEntries,
							gramPadded,
							At(
								matrix.MatrixOverEntries.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «G»(e, i, j)"))),
					)
					mixedEntries := a.Have(
						"multiplication on the right pairs e with f",
						"∀i j:num. i < n ∧ j < n ⇒ «H»(i, j) = «B»(e(i), f(j))",
						Derive(func(b *Argument) {
							i, j := b.FixAs[Nat](), b.FixAs[Nat]()
							within := b.Assume()
							columnSum := b.Have(
								"put the scalar before each vector in column j",
								"f(j) = «S»(e, λk:num. U(k, j))",
								By(
									L,
									within,
									At(columns, j),
									eIn,
									coefficientsInL,
									At(
										ctx.AtTypeVars(commuteSummands, TypeBinder.BindA[A]()),
										b.TermAs[FieldOps[A]]("L"),
										n,
										e,
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, j)"))),
							)
							pairSum := b.Have(
								"linearity in the right argument expands the pairing",
								"«B»(e(i), f(j)) = «S»(λk:num. «B»(e(i), e(k)), λk:num. U(k, j))",
								By(
									L,
									within,
									columnSum,
									At(eIn, i),
									eIn,
									coefficients,
									At(fixLeft, b.TermAs[A]("e(i)")),
									At(
										ctx.AtTypeVars(linearCombination, TypeBinder.BindA[A]()),
										b.TermAs[FieldOps[A]]("L"),
										n,
										b.TermAs[Fun[A, A]]("λy:A. «B»(e(i), y)"),
										e,
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, j)"))),
							)
							productSum := b.Have(
								"expand the row-column product",
								"«H»(i, j) = «S»(λk:num. U(k, j), λk:num. «G»(e, i, k))",
								By(
									scalarOperations,
									At(
										matrix.MatrixProductDef.Inst[A](),
										b.TermAs[module_record.RingOps[A]]("«R»"),
										n,
										b.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «G»(e, i, j)"),
										U,
										i,
										j)),
							)
							agree := b.Have(
								"the summands agree after commuting their rational factors",
								"«S»(λk:num. U(k, j), λk:num. «G»(e, i, k)) = «S»(λk:num. «B»(e(i), e(k)), λk:num. U(k, j))",
								By(
									comm_ring.MulCommOn.Read(scalars),
									within,
									eIn,
									At(eIn, i),
									coefficients,
									rationalPair,
									scalarOperations,
									At(
										finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
										b.TermAs[Op[A]]("L.add"),
										b.TermAs[A]("L.zero"),
										b.TermAs[Set[Nat]]("«I»"),
										b.TermAs[Fun[Nat, A]]("λk:num. «G»(e, i, k) * U(k, j)"),
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, j) * «B»(e(i), e(k))"))),
							)
							b.Show(
								"the product entry is the mixed trace pairing",
								By(pairSum, productSum, agree),
							)
						}),
					)
					changedEntries := a.Have(
						"multiplication on the left pairs f with itself",
						"∀i j:num. i < n ∧ j < n ⇒ «T»(i, j) = «B»(f(i), f(j))",
						Derive(func(b *Argument) {
							i, j := b.FixAs[Nat](), b.FixAs[Nat]()
							within := b.Assume()
							columnSum := b.Have(
								"put the scalar before each vector in column i",
								"f(i) = «S»(e, λk:num. U(k, i))",
								By(
									L,
									within,
									At(columns, i),
									eIn,
									coefficientsInL,
									At(
										ctx.AtTypeVars(commuteSummands, TypeBinder.BindA[A]()),
										b.TermAs[FieldOps[A]]("L"),
										n,
										e,
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, i)"))),
							)
							pairSum := b.Have(
								"linearity in the left argument expands the pairing",
								"«B»(f(i), f(j)) = «S»(λk:num. «B»(e(k), f(j)), λk:num. U(k, i))",
								By(
									L,
									within,
									columnSum,
									At(fIn, j),
									eIn,
									coefficients,
									At(fixRight, b.TermAs[A]("f(j)")),
									At(
										ctx.AtTypeVars(linearCombination, TypeBinder.BindA[A]()),
										b.TermAs[FieldOps[A]]("L"),
										n,
										b.TermAs[Fun[A, A]]("λx:A. «B»(x, f(j))"),
										e,
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, i)"))),
							)
							productSum := b.Have(
								"the row of the transpose is column i",
								"«T»(i, j) = «S»(λk:num. «H»(k, j), λk:num. U(k, i))",
								By(
									scalarOperations,
									At(
										matrix.MatrixProductDef.Inst[A](),
										b.TermAs[module_record.RingOps[A]]("«R»"),
										n,
										b.TermAs[Fun2[Nat, Nat, A]]("transpose(U)"),
										b.TermAs[Fun2[Nat, Nat, A]]("«H»"),
										i,
										j),
									At(matrix.TransposeDef.Inst[A](), U, i)),
							)
							agree := b.Have(
								"the mixed entries agree with the trace pairings term by term",
								"«S»(λk:num. «H»(k, j), λk:num. U(k, i)) = «S»(λk:num. «B»(e(k), f(j)), λk:num. U(k, i))",
								By(
									within,
									mixedEntries,
									At(
										finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
										b.TermAs[Op[A]]("L.add"),
										b.TermAs[A]("L.zero"),
										b.TermAs[Set[Nat]]("«I»"),
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, i) * «H»(k, j)"),
										b.TermAs[Fun[Nat, A]]("λk:num. U(k, i) * «B»(e(k), f(j))"))),
							)
							b.Show(
								"the product entry is the new Gram entry",
								By(pairSum, productSum, agree),
							)
						}),
					)
					transposeIn := a.Have(
						"the transpose has rational entries and the same support",
						"matrix_over(«R», n, transpose(U))",
						By(
							coefficientsOver,
							At(matrix.MatrixOverDef.Inst[A](), a.TermAs[module_record.RingOps[A]]("«R»"), n, U),
							At(
								matrix.MatrixOverDef.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)")),
							At(matrix.TransposeMatrix.Inst[A](), a.TermAs[A]("«R».zero"), n, n, U),
							At(matrix.TransposeDef.Inst[A](), U)),
					)
					mixedIn := a.Have(
						"the right product is a matrix over the rationals",
						"matrix_over(«R», n, «H»)",
						By(
							scalars,
							gramOver,
							coefficientsOver,
							At(
								matrix.MatrixProductOver.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «G»(e, i, j)"),
								U)),
					)
					congruentIn := a.Have(
						"the full product is a matrix over the rationals",
						"matrix_over(«R», n, «T»)",
						By(
							scalars,
							transposeIn,
							mixedIn,
							At(
								matrix.MatrixProductOver.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("transpose(U)"),
								a.TermAs[Fun2[Nat, Nat, A]]("«H»"))),
					)
					productPadded := a.Have(
						"the full product vanishes outside the index range",
						"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «T»(i, j) = «R».zero",
						By(
							scalars,
							congruentIn,
							At(
								matrix.MatrixOverEntries.Inst[A](),
								a.TermAs[module_record.RingOps[A]]("«R»"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("«T»"))),
					)
					gramChange := a.Have(
						"the Gram matrix of f is the congruence by U",
						"(λi:num. λj:num. «G»(f, i, j)) = «T»",
						By(changedEntries, productPadded, scalarOperations, nat_order.NotLessThan),
					)
					a.Show(
						"take determinants of the Gram matrix identity",
						By(
							L,
							scalars,
							coefficientsOver,
							gramOver,
							gramChange,
							At(
								ctx.AtTypeVars(detCongruence, TypeBinder.BindA[A]()),
								a.TermAs[FieldOps[A]]("L"),
								n,
								a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «G»(e, i, j)"),
								U),
							At(DiscriminantDef.Inst[A](), a.TermAs[FieldOps[A]]("L"), n, e),
							At(DiscriminantDef.Inst[A](), a.TermAs[FieldOps[A]]("L"), n, f)),
					)
				})
		}),
})}

// DiscriminantNonzero — the trace-dual basis gives the trace Gram matrix
// of a rational basis a right inverse.
var DiscriminantNonzero = discriminantNonzeroThm{family.Add(registry.ProofEntry{
	Name: "DiscriminantNonzero",
	Key:  "prop_6891f15aecf3af05",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀n:num. ∀e:(num → A).",
		Hypotheses: []string{
			"number_field(L)",
			"indexed_module_basis(restrict_ring(field_ring(L), rational_image(L)), " +
				"    regular_module(field_ring(L)), " +
				"    n, " +
				"    e)",
		},
		Conclusion: "basis_discriminant(L, n, e) ≠ L.zero",
		Abbrev: Abbrev{
			{Name: "F", Text: "restrict_field(L, rational_image(L))"},
			{Name: "R", Text: "restrict_ring(field_ring(L), rational_image(L))"},
			{Name: "M", Text: "regular_module(field_ring(L))"},
			{Name: "N", Text: "regular_module(«R»)"},
			{Name: "I", Text: "{k:num | k < n}"},
			{Name: "E", Text: "{e(k):A | k:num | k < n}"},
			{Name: "B", Text: "λx:A. λy:A. field_trace(L, rational_image(L), L.mul(x, y))"},
			{Name: "G", Text: "λi:num. λj:num. COND(i < n ∧ j < n, «B»(e(i), e(j)), L.zero)"},
			{Name: "D", Text: "λj:num. d(e(j))"},
			{Name: "Q", Text: "basis_change_matrix(«R», «M», n, e, «D»)"},
			{Name: "P", Text: "matrix_product(«R», n, «G», «Q»)"},
			{Name: "C", Text: "λk j:num. module_basis_coordinates(«R», «M», «E», «D»(j), e(k))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		n *Expr[Nat],
		e *Vec[A, DimN],
		numberField, indexedBasis Fact,
	) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		rational := a.TermAs[Set[A]]("rational_image(L)")
		F := a.TermAs[FieldOps[A]]("«F»")
		R := a.TermAs[module_record.RingOps[A]]("«R»")
		M := a.TermAs[module_record.ModuleOps[A, A]]("«M»")
		N := a.TermAs[module_record.ModuleOps[A, A]]("«N»")
		I := a.TermAs[Set[Nat]]("«I»")
		E := a.TermAs[Set[A]]("«E»")
		B := a.TermAs[Fun2[A, A, A]]("«B»")
		G := a.TermAs[Fun2[Nat, Nat, A]]("«G»")
		identity := a.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(«R», n)")
		scalars := a.Conjuncts(
			GroupPremises(numberField, number_field.NumberFieldScalars.Read(L)),
			"L has characteristic zero",
			"the rational image is a subfield",
			"the integers lie in the rational image",
			"the integers form a commutative ring",
			"the integers form a principal ideal domain",
			"L is a module over the integers",
			"L is a vector space over the rational image",
		)
		characteristic, subfield, vectorSpace := scalars[0], scalars[1], scalars[6]
		rationalField := a.Have(
			"the restriction to the rational image is a field",
			"field_on(«F»)",
			By(subfield, field.SubfieldFieldOn.Read(L).At(rational)),
		)
		scalarRing := a.Have(
			"the ring of the rational field is the restricted ring",
			"field_ring(«F») = «R»",
			By(field.RestrictFieldRing.At(fieldL, rational)),
		)
		operations := a.Have(
			"the regular module has the field carrier and the scalar restriction preserves zero and one",
			"«M».carrier = L.carrier ∧ "+
				"«M».zero = L.zero ∧ "+
				"«R».zero = L.zero ∧ "+
				"«F».one = L.one ∧ "+
				"«F».zero = L.zero",
			By(
				module_record.RegularModuleDef,
				module_record.RestrictRingDef,
				field.RestrictFieldDef,
				field.FieldRingDef),
		)
		finiteExtension := a.Have(
			"the number field is finite over its rational image",
			"finite_extension(L, rational_image(L), L.carrier)",
			Simp(
				Fwd(field_extension.FiniteExtensionDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(field.FieldRingDef),
			),
			By(
				numberField,
				number_field.NumberFieldDef.At(fieldL),
				module_record.RegularModuleDef,
				field.FieldRingDef),
		)
		bilinear := a.Have(
			"the trace pairing is rational bilinear",
			"bilinear_pairing(«R», «M», «B»)",
			By(subfield, finiteExtension, field_trace.TracePairingBilinear.Read(L).At(rational)),
		)
		nondegenerate := a.Have(
			"the trace pairing is nondegenerate in characteristic zero",
			"pairing_nondegenerate(«R», «M», «B»)",
			By(
				characteristic,
				subfield,
				finiteExtension,
				operations,
				linear_pairing.PairingNondegenerateDef.At(R, M, B),
				field_trace.CharZeroTraceNondegenerate.Read(L).At(rational),
			),
		)
		basis := a.Have(
			"the basis vectors form a finite basis indexed one-to-one",
			"finite(«E») ∧ module_basis(«R», «M», «E») ∧ injective_on(«I», e)",
			By(indexedBasis, linear_independence.IndexedBasisImage.At(R, M, n, e)),
		)
		dualData := a.Have(
			"the rational field acts on the finite basis and its nondegenerate pairing",
			"module_on(field_ring(«F»), «M») ∧ "+
				"bilinear_pairing(field_ring(«F»), «M», «B») ∧ "+
				"pairing_nondegenerate(field_ring(«F»), «M», «B») ∧ "+
				"finite(«E») ∧ "+
				"module_basis(field_ring(«F»), «M», «E»)",
			By(scalarRing, vectorSpace, bilinear, nondegenerate, basis),
		)
		_, dual := a.UnpackAs[Fun[A, A]](
			GroupPremises(rationalField, dualData, linear_pairing.NondegeneratePairingDualBasis.At(F, M, B, E)),
			"d",
		)
		duality := a.Conjuncts(
			dual,
			"the dual vectors lie in the field",
			"the dual vectors pair with the basis by the Kronecker delta",
			"the dual vectors form a basis",
			"the dual vectors expand every element of the field",
			"the dual vectors are unique",
		)

		ring := a.Have(
			"the rational scalars form a commutative ring",
			"comm_ring_on(«R»)",
			By(subfield, field.SubfieldCommRing.Read(L).At(rational)),
		)
		indexInBasis := a.Have(
			"every index below n picks a member of the basis",
			"∀i:num. i < n ⇒ e(i) ∈ «E»",
			BySets(),
		)
		basisInField := a.Have(
			"the basis vectors lie in the field",
			"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
			By(
				operations,
				indexedBasis,
				At(
					linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
					R,
					M,
					n,
					e)),
		)
		dualInField := a.Have(
			"the indexed dual vectors also lie in the field",
			"∀j:num. j < n ⇒ «D»(j) ∈ «M».carrier",
			By(operations, duality[0], indexInBasis),
		)
		Q := a.TermAs[Fun2[Nat, Nat, A]]("«Q»")
		P := a.TermAs[Fun2[Nat, Nat, A]]("«P»")
		D := a.TermAs[Fun[Nat, A]]("«D»")
		dualOver := a.Have(
			"the dual coordinate matrix is over the rationals",
			"matrix_over(«R», n, «Q»)",
			By(
				vectorSpace,
				indexedBasis,
				dualInField,
				linear_determinant.BasisChangeMatrixOver.At(R, M, n, e, D)),
		)
		functional := a.Have(
			"fixing the first argument gives a rational linear functional",
			"∀x:A. x ∈ L.carrier ⇒ module_homomorphism(«R», «M», «N», «B»(x))",
			By(operations, bilinear, linear_pairing.BilinearPairingDef.At(R, M, B)),
		)
		pairInScalars := a.Have(
			"trace pairings of field elements are rational",
			"∀x y:A. x ∈ L.carrier ∧ y ∈ L.carrier ⇒ «B»(x, y) ∈ «R».carrier",
			By(
				operations,
				functional,
				module_record.RegularModuleDef.At(R),
				At(
					module_homomorphism.HomIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A](), TypeBinder.BindC[A]()),
					R,
					M,
					N),
			),
		)
		zeroInScalars := a.Have(
			"the padding value is rational",
			"L.zero ∈ «R».carrier",
			By(subfield, field.SubfieldZero.At(fieldL, rational)),
		)
		gramOver := a.Have(
			"the Gram matrix is over the rationals",
			"matrix_over(«R», n, «G»)",
			By(
				ring,
				operations,
				pairInScalars,
				zeroInScalars,
				basisInField,
				matrix.MatrixOverEntries.Read(ring).At(n, G),
				nat_order.NotLessThan,
			),
		)
		symmetric := a.Have(
			"commutativity makes the trace pairing symmetric",
			"∀x y:A. x ∈ L.carrier ∧ y ∈ L.carrier ⇒ «B»(x, y) = «B»(y, x)",
			By(Normalized, comm_ring.MulCommOn.Read(field.RingOn.Read(L))),
		)
		productEntries := a.Have(
			"inside the block the product is the Kronecker delta",
			"∀i j:num. i < n ∧ j < n ⇒ «P»(i, j) = matrix_identity(«R», n, i, j)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				within := b.Assume()
				ei := b.TermAs[A]("e(i)")
				dj := b.TermAs[A]("«D»(j)")
				members := b.Have(
					"the original and dual vectors belong to the field",
					"e(i) ∈ L.carrier ∧ «D»(j) ∈ L.carrier",
					By(within, basisInField, dualInField, operations),
				)
				delta := b.Have(
					"the duality relation identifies the two indices",
					"«B»(«D»(j), e(i)) = COND(i = j, L.one, L.zero)",
					By(
						within,
						indexInBasis,
						duality[1].At(b.TermAs[A]("e(j)"), ei),
						basis,
						functions.InjectiveOnDef.At(I, e),
					),
				)
				expansion := b.Have(
					"expand the dual vector in the original basis under the trace functional",
					"«B»(e(i), «D»(j)) = "+
						"module_sum(«R».add, «R».zero, «I», λk:num. «R».mul(«B»(e(i), e(k)), «C»(k, j)))",
					By(
						within,
						members,
						dualInField,
						vectorSpace,
						indexedBasis,
						functional.At(ei),
						module_dimension.IndexedFunctionalExpansion.At(R, M, n, e, dj, b.TermAs[Fun[A, A]]("«B»(e(i))")),
					),
				)
				summands := b.Have(
					"the row-column summands are the trace expansion summands",
					"∀k:num. k < n ⇒ «R».mul(«G»(i, k), «Q»(k, j)) = «R».mul(«B»(e(i), e(k)), «C»(k, j))",
					By(within, At(linear_determinant.BasisChangeMatrixDef, R, M, n, e, D)),
				)
				entry := b.Have(
					"the product entry is the pairing with the dual vector",
					"«P»(i, j) = «B»(e(i), «D»(j))",
					By(
						expansion,
						summands,
						matrix.MatrixProductDef.At(R, n, G, Q, i, j),
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("«R».add"), b.TermAs[A]("«R».zero"), I,
							b.TermAs[Fun[Nat, A]]("λk:num. «R».mul(«G»(i, k), «Q»(k, j))"),
							b.TermAs[Fun[Nat, A]]("λk:num. «R».mul(«B»(e(i), e(k)), «C»(k, j))"),
						),
					),
				)
				b.Show(
					"the trace pairing with the dual vector is the identity entry",
					By(
						within,
						members,
						entry,
						delta,
						operations,
						symmetric.At(ei, dj),
						matrix.MatrixIdentityDef.At(R, n, i, j),
						module_record.RestrictRingDef,
					),
				)
			}),
		)
		productOver := a.Have(
			"the matrix product is over the rationals",
			"matrix_over(«R», n, «P»)",
			By(gramOver, dualOver, matrix.MatrixProductOver.Read(ring).At(n, G, Q)),
		)
		padding := a.Have(
			"the product and the identity are both zero outside the block",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «P»(i, j) = matrix_identity(«R», n, i, j)",
			By(
				productOver,
				matrix.MatrixIdentityOver.Read(ring).At(n),
				matrix.MatrixOverEntries.Read(ring).At(n, identity),
				matrix.MatrixOverEntries.Read(ring).At(n, P),
			),
		)
		rightInverse := a.Have(
			"the dual coordinate matrix is a right inverse of the Gram matrix",
			"«P» = matrix_identity(«R», n)",
			By(productEntries, padding, nat_order.NotLessThan),
		)
		domain := a.Have(
			"the scalar ring is an integral domain",
			"integral_domain_on(«R»)",
			By(Normalized, scalarRing, field.FieldIntegralDomain.Read(rationalField)),
		)
		determinantNonzero := a.Have(
			"a matrix with a right inverse has nonzero determinant",
			"determinant(«R», n, «G») ≠ «R».zero",
			By(
				gramOver,
				dualOver,
				rightInverse,
				determinant.RightInverseDeterminantNonzero.Read(domain).At(n, G, Q)),
		)
		a.Show(
			"the basis discriminant is the Gram determinant",
			By(determinantNonzero, operations, DiscriminantDef.At(fieldL, n, e)),
		)
	}),
})}

// IntegralBasisDiscriminantIndependent — every integral basis has the same
// discriminant, the image of a nonzero integer.
var IntegralBasisDiscriminantIndependent = integralBasisDiscriminantIndependentThm{family.Add(registry.ProofEntry{
	Name: "IntegralBasisDiscriminantIndependent",
	Key:  "prop_c4338f54bf31422e",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀n:num. ∀e:(num → A).",
		Hypotheses: []string{
			"number_field(L)",
			"integral_basis(field_ring(L), n, e)",
		},
		Conclusion: "integer_field_discriminant(L) ≠ 0 ∧ " +
			"basis_discriminant(L, n, e) = integer_map(field_ring(L), integer_field_discriminant(L))",
		Abbrev: Abbrev{
			{Name: "Z", Text: "integer_image(field_ring(L))"},
			{Name: "O", Text: "ring_of_integers(field_ring(L))"},
			{Name: "Zr", Text: "restrict_ring(field_ring(L), «Z»)"},
			{Name: "Qr", Text: "restrict_ring(field_ring(L), rational_image(L))"},
			{Name: "M", Text: "regular_module(field_ring(L))"},
			{Name: "OZ", Text: "restrict_module(«M», «O»)"},
			{Name: "I", Text: "{j:num | j < n}"},
			{Name: "E", Text: "{e(j):A | j:num | j < n}"},
			{Name: "G", Text: "λi:num. λj:num. " +
				"    COND(i < n ∧ j < n, field_trace(L, rational_image(L), L.mul(e(i), e(j))), L.zero)"},
			{Name: "column", Text: "λv:A. λj:num. " +
				"    «OZ».smul(module_basis_coordinates(«Zr», «OZ», «E», v, e(j)), e(j))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], n *Expr[Nat], e *Arrow[Nat, A], given Fact) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		Zr := a.TermAs[module_record.RingOps[A]]("«Zr»")
		Qr := a.TermAs[module_record.RingOps[A]]("«Qr»")
		OZ := a.TermAs[module_record.ModuleOps[A, A]]("«OZ»")
		M := a.TermAs[module_record.ModuleOps[A, A]]("«M»")
		O := a.TermAs[Set[A]]("«O»")
		Q := a.TermAs[Set[A]]("rational_image(L)")
		Z := a.TermAs[Set[A]]("«Z»")
		I := a.TermAs[Set[Nat]]("«I»")
		G := a.MatAs[A, DimN, DimN]("«G»")
		disc := a.TermAs[A]("basis_discriminant(L, n, e)")
		fieldRing := field.RingOn.Read(L)
		fieldComponents := field.FieldRingDef.At(fieldL)
		input := a.Conjuncts(
			given,
			"L is a number field",
			"e is an integral basis")
		numberField, integralE := input[0], input[1]
		scalars := a.Conjuncts(
			GroupPremises(L, numberField, number_field.NumberFieldScalars.At(fieldL)),
			"L has characteristic zero",
			"the rational image is a subfield",
			"the integer image lies in the rational image",
			"the integer image is a commutative ring",
			"the integer image is a principal ideal domain",
			"L is a module over its integer image",
			"L is a module over its rational image",
		)
		charZero, rationalSubfield, integersInRationals, integerRing :=
			scalars[0], scalars[1], scalars[2], scalars[3]
		fullLattice := a.Have(
			"the ring of integers is a full lattice in L",
			"full_integer_lattice(L, «O»)",
			By(numberField, ring_of_integers.RingOfIntegersFreeRankN.Read(L)),
		)
		integerModule := a.Have(
			"the ring of integers is a module over the integer scalars",
			"module_on(«Zr», «OZ»)",
			By(L, numberField, ring_of_integers.RingOfIntegersIntegerModule.At(fieldL)),
		)
		moduleComponents := a.Have(
			"the integer lattice keeps the field operations on the ring of integers",
			"«OZ».carrier = «O» ∧ "+
				"«M».carrier = L.carrier ∧ "+
				"«OZ».add = L.add ∧ "+
				"«OZ».zero = L.zero ∧ "+
				"«OZ».smul = L.mul",
			Simp(
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(field.FieldRingDef)),
			Basic(),
		)
		scalarComponents := a.Have(
			"restricting scalars keeps zero and selects the indicated carrier",
			"«Zr».carrier = «Z» ∧ «Qr».carrier = rational_image(L) ∧ «Zr».zero = L.zero ∧ «Qr».zero = L.zero",
			Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
			Basic(),
		)
		integerBasis := a.Have(
			"an integral basis is an indexed basis over the integer image",
			Statement{
				Binders:    "∀k:num. ∀f:(num → A).",
				Hypotheses: []string{"integral_basis(field_ring(L), k, f)"},
				Conclusion: "indexed_module_basis(«Zr», «OZ», k, f)",
			},
			By(At(ring_of_integers.IntegralBasisDef, R)),
		)
		rationalBasis := a.Have(
			"an integral basis is also an indexed basis of L over the rational image",
			"∀k:num. ∀f:(num → A). integral_basis(field_ring(L), k, f) ⇒ indexed_module_basis(«Qr», «M», k, f)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				f := b.FixAs[Fun[Nat, A]]("f")
				integral := b.Assume()
				F, imageDef := b.LetAs[Set[A]]("F", "{f(j):A | j:num | j < k}")
				data := b.Have(
					"the enumeration has a finite integer basis as its image",
					"finite(F) ∧ module_basis(«Zr», «OZ», F) ∧ injective_on({j:num | j < k}, f)",
					By(
						integral,
						imageDef,
						integerBasis.At(k, f),
						At(linear_independence.IndexedBasisImage, Zr, OZ, k, f)),
				)
				rational := b.Have(
					"the basis set spans L and remains independent over the rationals",
					"module_basis(«Qr», «M», F)",
					By(charZero, fullLattice, data, int_lattice.FullLatticeBasisRational.Read(L).At(O, F)),
				)
				b.Show(
					"the same one-to-one enumeration is a rational basis",
					By(rational, data, imageDef, At(linear_independence.IndexedModuleBasisDef, Qr, M, k, f)),
				)
			}),
		)
		eZ := a.Have(
			"e is an indexed integer basis of the ring of integers",
			"indexed_module_basis(«Zr», «OZ», n, e)",
			By(integralE, integerBasis.At(n, e)),
		)
		eQ := a.Have(
			"e is an indexed rational basis of L",
			"indexed_module_basis(«Qr», «M», n, e)",
			By(integralE, rationalBasis.At(n, e)),
		)
		eInO := a.Have(
			"each vector of e is an algebraic integer",
			"∀i:num. i < n ⇒ e(i) ∈ «O»",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				b.Show(
					"the indexed integer basis lies in the lattice carrier",
					By(inRange, eZ, moduleComponents, At(linear_independence.IndexedBasisInCarrier, Zr, OZ, n, e, i)),
				)
			}),
		)
		zeroInZ := a.Have(
			"zero lies in the integer image",
			"L.zero ∈ «Z»",
			By(integerRing, scalarComponents, At(comm_ring.ZeroIn, Zr)),
		)
		gramEntries := a.Have(
			"each entry of the padded trace Gram matrix is an integer scalar",
			"∀i j:num. «G»(i, j) ∈ «Zr».carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				b.Cases(b.Term("i < n ∧ j < n"))
				b.When(
					"inside the block each product is an algebraic integer",
					func(c *Argument, inside Fact) {
						ei := c.TermAs[A]("e(i)")
						ej := c.TermAs[A]("e(j)")
						product := c.Have(
							"the two algebraic integers have an integral product",
							"e(i) * e(j) ∈ «O»",
							By(inside, numberField, eInO.At(i), eInO.At(j), At(integral_closure.IntegralMul.Read(L), ei, ej)),
						)
						c.Show(
							"the trace of the product lies in the integer image",
							By(
								inside,
								product,
								numberField,
								scalarComponents,
								At(ring_of_integers.IntegralTraceInInt.Read(L), c.Term("e(i) * e(j)"))),
						)
					},
				)
				b.Otherwise(
					"outside the block the entry is zero",
					func(c *Argument, outside Fact) {
						c.Show(
							"the padding lies in the integer image",
							By(outside, zeroInZ, scalarComponents))
					},
				)
			}),
		)
		padding := a.Have(
			"the Gram matrix is zero off the basis indices",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «G»(i, j) = «Zr».zero",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				outside := b.Assume()
				b.Show(
					"the out-of-range condition selects the zero entry",
					By(outside, scalarComponents, nat_order.NotLessThan.At(i, n), nat_order.NotLessThan.At(j, n)),
				)
			}),
		)
		gramZ := a.Have(
			"the trace Gram matrix is over the integer image",
			"matrix_over(«Zr», n, «G»)",
			By(gramEntries, padding, matrix.MatrixOverEntries.Read(integerRing).At(n, G)),
		)
		gramDet := a.Have(
			"the Gram determinant uses the operations shared by both scalar rings",
			"basis_discriminant(L, n, e) = determinant(«Zr», n, «G»)",
			Simp(Fwd(DiscriminantDef), Fwd(determinant.DeterminantDef), Fwd(module_record.RestrictRingDef)),
			Refl(),
		)
		integralDisc := a.Have(
			"the basis discriminant is in the integer image",
			"basis_discriminant(L, n, e) ∈ «Z»",
			By(charZero, gramZ, gramDet, lattice_determinant.DeterminantIntegralEntries.Read(L).At(n, G)),
		)
		lift := a.Have(
			"the basis discriminant lifts to an integer",
			"∃d:int. integer_map(field_ring(L), d) = basis_discriminant(L, n, e)",
			By(
				Normalized,
				integralDisc,
				At(characteristic_zero.IntegerImageDef, R),
				At(
					set_basic.InImage,
					a.TermAs[Fun[Int, A]]("integer_map(field_ring(L))"),
					a.TermAs[Set[Int]]("𝕌"),
					disc)),
		)
		exists := a.Have(
			"the discriminant choice predicate is inhabited by the discriminant from e",
			"∃d:int. ∃k:num. ∃f:(num → A). "+
				"    integral_basis(field_ring(L), k, f) ∧ "+
				"    integer_map(field_ring(L), d) = basis_discriminant(L, k, f)",
			By(integralE, lift),
		)
		k, f, chosen := a.Obtain2As[Nat, Fun[Nat, A]](
			"the chosen discriminant comes from an integral basis f",
			"∃k:num. ∃f:(num → A). "+
				"    integral_basis(field_ring(L), k, f) ∧ "+
				"    integer_map(field_ring(L), integer_field_discriminant(L)) = basis_discriminant(L, k, f)",
			Simp(Fwd(IntegerFieldDiscriminantDef)),
			By(exists),
		)
		qField := a.Have(
			"the rational scalar ring is a field on its carrier",
			"ring_subfield(«Qr», L.inv, «Qr».carrier)",
			By(rationalSubfield, scalarComponents, field.SubfieldRingSubfield.Read(L).At(Q, Q)),
		)
		fQ := a.Have(
			"f is a rational basis of the same space as e",
			"indexed_module_basis(«Qr», «M», k, f)",
			By(chosen, rationalBasis.At(k, f)),
		)
		sameRank := a.Have(
			"the two rational bases have the same length",
			"k = n",
			By(
				scalars[6],
				qField,
				eQ,
				fQ,
				At(module_dimension.IndexedBasisSizeUnique, Qr, M, a.Term("L.inv"), n, k, e, f)),
		)
		fZ := a.Have(
			"f is an integer basis of the same length as e",
			"indexed_module_basis(«Zr», «OZ», n, f)",
			By(Normalized, chosen, sameRank, integerBasis.At(k, f)),
		)
		U, matrixDef := a.LetAs[Fun2[Nat, Nat, A]]("U", "basis_change_matrix(«Zr», «OZ», n, e, f)")
		unimodular := a.Have(
			"the change matrix is integral and its determinant is a signed unit",
			"matrix_over(«Zr», n, U) ∧ (determinant(«Zr», n, U) = L.one ∨ determinant(«Zr», n, U) = -L.one)",
			By(
				Normalized,
				charZero,
				integerModule,
				eZ,
				fZ,
				matrixDef,
				At(lattice_determinant.IntegerBasisChangeDetUnit.Read(L), OZ, n, e, f)),
		)
		changeData := a.Conjuncts(
			unimodular,
			"the change matrix is over the integer scalars",
			"its integer determinant is a signed unit",
		)
		matrixZ, detSignZ := changeData[0], changeData[1]
		qRing := a.Have(
			"the rational image is a commutative ring under the field operations",
			"comm_ring_on(«Qr»)",
			By(rationalSubfield, field.SubfieldCommRing.Read(L).At(Q)),
		)
		rationalU := a.Have(
			"the rational scalars include the integer entries and keep the zero padding",
			"matrix_over(«Qr», n, U)",
			By(
				matrixZ,
				integerRing,
				qRing,
				integersInRationals,
				scalarComponents,
				At(matrix.MatrixOverEntries.Read(integerRing), n, U),
				At(matrix.MatrixOverEntries.Read(qRing), n, U),
				set_basic.SubsetDef.At(Z, Q),
			),
		)
		detAgrees := a.Have(
			"the determinant of U agrees over the two scalar rings",
			"determinant(«Qr», n, U) = determinant(«Zr», n, U)",
			Simp(Fwd(determinant.DeterminantDef), Fwd(module_record.RestrictRingDef)),
			Refl(),
		)
		signedDet := a.Have(
			"the rational determinant of U is a signed unit",
			"determinant(«Qr», n, U) = L.one ∨ determinant(«Qr», n, U) = -L.one",
			By(detSignZ, detAgrees),
		)
		rationalsInField := a.Have(
			"the rational subfield lies in L",
			"rational_image(L) ⊆ L.carrier",
			By(rationalSubfield, At(field.SubfieldSubset, fieldL, Q)),
		)
		expansion := a.Have(
			"the columns of U express f in the original basis e",
			"∀i:num. i < n ⇒ e(i) ∈ L.carrier ∧ f(i) = module_sum(L.add, L.zero, «I», λj:num. e(j) * U(j, i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				fi := b.TermAs[A]("f(i)")
				fIn := b.Have(
					"the column vector belongs to the integer lattice",
					"f(i) ∈ «OZ».carrier",
					By(inRange, fZ, At(linear_independence.IndexedBasisInCarrier, Zr, OZ, n, f, i)),
				)
				image := b.Have(
					"e enumerates the basis set",
					"image(e, «I») = «E»",
					BySets(),
				)
				coordinates := b.Have(
					"the integer coordinates express the column vector",
					"module_sum(L.add, L.zero, «I», «column»(f(i))) = f(i)",
					By(
						integerModule,
						eZ,
						fIn,
						image,
						moduleComponents,
						At(module_dimension.IndexedBasisExpansion, Zr, OZ, n, e, fi)),
				)
				summands := b.Have(
					"the field sum uses the same coefficients from U",
					"∀j:num. j ∈ «I» ⇒ «column»(f(i), j) = e(j) * U(j, i)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						inI := c.Assume()
						jRange := c.Have(
							"the row index is within the basis",
							"j < n",
							BySets(inI))
						ej := c.TermAs[A]("e(j)")
						uji := c.TermAs[A]("U(j, i)")
						eIn := c.Have(
							"the row basis vector lies in L",
							"e(j) ∈ L.carrier",
							By(jRange, eQ, moduleComponents, At(linear_independence.IndexedBasisInCarrier, Qr, M, n, e, j)),
						)
						entryQ := c.Have(
							"the matrix entry is a rational scalar",
							"U(j, i) ∈ rational_image(L)",
							By(rationalU, scalarComponents, At(matrix.MatrixOverEntries.Read(qRing), n, U)),
						)
						entryIn := c.Have(
							"the rational scalar lies in L",
							"U(j, i) ∈ L.carrier",
							BySets(entryQ, rationalsInField),
						)
						coefficient := c.Have(
							"the matrix entry is the corresponding integer coordinate",
							"U(j, i) = module_basis_coordinates(«Zr», «OZ», «E», f(i), e(j))",
							By(inRange, jRange, matrixDef, At(linear_determinant.BasisChangeMatrixDef, Zr, OZ, n, e, f, j, i)),
						)
						c.Show(
							"scalar multiplication is multiplication in L, with the factors commuting",
							By(
								eIn,
								entryIn,
								coefficient,
								moduleComponents,
								fieldComponents,
								At(comm_ring.MulCommOn.Read(fieldRing), uji, ej)),
						)
					}),
				)
				b.Show(
					"the coordinate expansion is the sum of the indicated field products",
					By(
						inRange,
						eQ,
						moduleComponents,
						coordinates,
						summands,
						At(linear_independence.IndexedBasisInCarrier, Qr, M, n, e, i),
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("L.add"), b.TermAs[A]("L.zero"), I,
							b.TermAs[Fun[Nat, A]]("«column»(f(i))"),
							b.TermAs[Fun[Nat, A]]("λj:num. e(j) * U(j, i)"),
						),
					),
				)
			}),
		)
		one := a.TermAs[A]("L.one")
		detU := a.TermAs[A]("determinant(«Qr», n, U)")
		signedUnits := a.Have(
			"both signed units belong to L",
			"L.one ∈ L.carrier ∧ -L.one ∈ L.carrier",
			By(fieldComponents, comm_ring.OneIn.Read(fieldRing), At(comm_ring.NegIn.Read(fieldRing), one)),
		)
		detIn := a.Have(
			"the determinant belongs to L",
			"determinant(«Qr», n, U) ∈ L.carrier",
			By(signedUnits, signedDet),
		)
		oneMul := ring.OneMulOn.Read(comm_ring.RingOn.Read(fieldRing))
		unitSquares := a.Have(
			"both signs have square one",
			"L.one * L.one = L.one ∧ (-L.one) * (-L.one) = L.one",
			By(
				signedUnits,
				fieldComponents,
				At(oneMul, one),
				At(comm_ring.MulNegNegOn.Read(fieldRing), one, one)),
		)
		powerTwo := a.Have(
			"the square of the change determinant is its product with itself",
			"monoid_pow(L.mul, L.one, determinant(«Qr», n, U), 2) = "+
				"determinant(«Qr», n, U) * determinant(«Qr», n, U)",
			By(
				detIn,
				fieldComponents,
				At(comm_monoid.PowTwoOn.Read(comm_ring.MulMonoidOn.Read(fieldRing)), detU)),
		)
		square := a.Have(
			"the discriminant scaling factor is one",
			"monoid_pow(L.mul, L.one, determinant(«Qr», n, U), 2) = L.one",
			By(signedDet, unitSquares, powerTwo),
		)
		discInField := a.Have(
			"the integral discriminant belongs to the field",
			"basis_discriminant(L, n, e) ∈ L.carrier",
			BySets(integralDisc, integersInRationals, rationalsInField),
		)
		sameDisc := a.Have(
			"the change of integral basis preserves the discriminant",
			"basis_discriminant(L, n, f) = basis_discriminant(L, n, e)",
			By(
				numberField,
				rationalU,
				expansion,
				square,
				discInField,
				fieldComponents,
				At(oneMul, disc),
				At(DiscriminantBasisChange.Read(L), n, e, f, U),
			),
		)
		discriminantValue := a.Have(
			"e has the image of the chosen field discriminant",
			"basis_discriminant(L, n, e) = integer_map(field_ring(L), integer_field_discriminant(L))",
			By(Normalized, chosen, sameRank, sameDisc),
		)
		zeroMap := a.Have(
			"the integer zero maps to the field zero",
			"integer_map(field_ring(L), 0) = L.zero",
			By(fieldComponents, characteristic_zero.IntegerMapHom.Read(fieldRing)),
		)
		a.Show(
			"the discriminant of the rational basis is nonzero, so its chosen integer is nonzero",
			By(Normalized, numberField, eQ, discriminantValue, zeroMap, DiscriminantNonzero.Read(L).At(n, e)),
		)
	}),
})}
