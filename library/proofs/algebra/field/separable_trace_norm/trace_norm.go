package separable_trace_norm

// The trace and the norm of x under a base embedding u, computed from the
// extended embeddings: the matrix of multiplication by x is similar to the
// diagonal of the images of x, by the nonsingular evaluation matrix.

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// TraceNormEmbeddings — under a base embedding u, the trace of x is carried
// to the sum and the norm to the product of the values at x of the embeddings
// extending u. With a basis e of L over T and an enumeration σ of the
// embeddings, the transported transpose u(M)ᵀ of the matrix of multiplication
// by x carries the trace and the norm; it satisfies u(M)ᵀ V = V D for the
// nonsingular evaluation matrix V, so it has the trace and the determinant of
// the diagonal D of the values σ(j, x).
var TraceNormEmbeddings = traceNormEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "TraceNormEmbeddings",
	Key:  "prop_d51d9801d9ebefef",
	Reading: "Under a fixed base embedding, the trace of x becomes the sum " +
		"and the norm the product of all extended images of x, including x = 0.",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀x:A.",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"algebraically_closed_field_on(O)",
			"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
			"x ∈ L.carrier",
		},
		Conclusion: "u(field_trace(L, T, x)) = " +
			"module_sum(O.add, O.zero, separable_embeddings(L, O, T, u), λf:(A → B). f(x)) ∧ " +
			"u(field_norm(field_ring(L), T, x)) = " +
			"module_sum(O.mul, O.one, separable_embeddings(L, O, T, u), λf:(A → B). f(x))",
		Abbrev: Abbrev{
			{Name: "evaluationMatrix", Text: "λi:num. λj:num. COND(i < n ∧ j < n, σ(j, e(i)), O.zero)"},
			{Name: "multiplicationMatrix", Text: "module_basis_matrix(restrict_ring(field_ring(L), T), " +
				"    regular_module(field_ring(L)), " +
				"    n, " +
				"    e, " +
				"    L.mul(x))"},
			{Name: "transportedTranspose", Text: "λi:num. λj:num. u(«multiplicationMatrix»(j,i))"},
			{Name: "imageDiagonal", Text: "λi:num. λj:num. COND(i < n ∧ i = j, σ(i,x), O.zero)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The base embedding carries the trace and the norm of x to the trace and the
			// determinant of u(M)ᵀ.
			transportInvariants := ctx.Lemma(Statement{
				Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀x:A. ∀n:num. ∀e:(num → A).",
				Hypotheses: []string{
					"field_on(L)",
					"field_on(O)",
					"subfield(L, T)",
					"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
					"x ∈ L.carrier",
					"indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
				},
				Conclusion: "matrix_over(field_ring(O), n, «transportedTranspose») ∧ " +
					"u(field_trace(L, T, x)) = matrix_trace(field_ring(O), n, «transportedTranspose») ∧ " +
					"u(field_norm(field_ring(L), T, x)) = determinant(field_ring(O), n, «transportedTranspose»)",
			},
				func(
					a *Argument,
					L field.FieldFact[on.L],
					O Fact,
					T *Expr[Set[A]],
					u *Arrow[A, B],
					x *Expr[A],
					n *Expr[Nat],
					e *Arrow[Nat, A],
					h Fact,
				) {
					source := a.TermAs[FieldOps[A]]("L")
					scalars := a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), T)")
					space := a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))")
					target := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
					indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
					basisVectors := a.TermAs[Set[A]]("{e(i):A | i:num | i < n}")
					multiplication := a.TermAs[Fun2[Nat, Nat, A]]("«multiplicationMatrix»")
					transposed := a.TermAs[Fun2[Nat, Nat, B]]("«transportedTranspose»")
					sourceOperations := field.FieldRingDef.At(source)
					sourceRing := a.Have(
						"L has a commutative underlying ring",
						"comm_ring_on(field_ring(L))",
						By(L, field.RingOn.At(source)),
					)
					baseRing := a.Have(
						"T is a commutative ring",
						"comm_ring_on(restrict_ring(field_ring(L), T))",
						By(L, h, field.SubfieldCommRing.At(source, T)),
					)
					targetRing := a.Have(
						"O has a commutative underlying ring",
						"comm_ring_on(field_ring(O))",
						By(O, field.RingOn.At(a.TermAs[FieldOps[B]]("O"))),
					)
					baseEmbedding := a.Have(
						"u is a ring homomorphism on T",
						"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
						By(h),
					)
					vectorSpace := a.Have(
						"L is a vector space over T",
						"module_on(restrict_ring(field_ring(L), T), regular_module(field_ring(L)))",
						By(L, h, field_extension.SubfieldScalars.At(source, T)),
					)
					carriers := a.Have(
						"the vectors are the elements of L and the scalars those of T",
						"regular_module(field_ring(L)).carrier = L.carrier ∧ restrict_ring(field_ring(L), T).carrier = T",
						By(
							module_record.RestrictRingDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"), T),
							sourceOperations,
							module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)"))),
					)
					basisIn := a.Have(
						"the basis vectors lie in L",
						"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
						By(
							h,
							carriers,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
								scalars,
								space,
								n,
								e)),
					)
					multipliedIn := a.Have(
						"x e(j) is a vector for every basis vector e(j)",
						"∀j:num. j < n ⇒ x * e(j) ∈ regular_module(field_ring(L)).carrier",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							below := b.Assume()
							b.Show(
								"L is closed under products",
								By(
									h,
									carriers,
									At(basisIn, j),
									below,
									sourceOperations,
									At(comm_ring.MulIn.Read(sourceRing), x, b.TermAs[A]("e(j)"))))
						}),
					)
					matrixOverBase := a.Have(
						"M is a matrix over T",
						"matrix_over(restrict_ring(field_ring(L), T), n, «multiplicationMatrix»)",
						By(
							h,
							vectorSpace,
							multipliedIn,
							linear_determinant.ModuleBasisMatrixAsChange.At(
								scalars,
								space,
								n,
								e,
								a.TermAs[Fun[A, A]]("L.mul(x)")),
							linear_determinant.BasisChangeMatrixOver.At(
								scalars,
								space,
								n,
								e,
								a.TermAs[Fun[Nat, A]]("λj:num. x * e(j)"))),
					)
					entriesAndPadding := a.Have(
						"the entries of M lie in T and vanish outside the square",
						"(∀i j:num. «multiplicationMatrix»(i, j) ∈ restrict_ring(field_ring(L), T).carrier) ∧ "+
							"(∀i j:num. n ≤ i ∨ n ≤ j ⇒ «multiplicationMatrix»(i, j) = restrict_ring(field_ring(L), T).zero)",
						By(baseRing, matrixOverBase, matrix.MatrixOverEntries.At(scalars, n, multiplication)),
					)
					mappedEntries := a.Have(
						"the entries of u(M)ᵀ lie in O",
						"∀i j:num. «transportedTranspose»(i, j) ∈ field_ring(O).carrier",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.FixAs[Nat]("j")
							b.Show(
								"u maps T into O",
								By(
									entriesAndPadding,
									At(ring_homomorphism.MapIn.Read(baseEmbedding), b.TermAs[A]("«multiplicationMatrix»(j, i)"))))
						}),
					)
					mappedPadding := a.Have(
						"u(M)ᵀ vanishes outside the square",
						"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «transportedTranspose»(i, j) = field_ring(O).zero",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.FixAs[Nat]("j")
							padded := b.Assume()
							b.Show(
								"u keeps zero",
								By(ring_homomorphism.MapZero.Read(baseEmbedding), entriesAndPadding, padded))
						}),
					)
					transportedOver := a.Have(
						"u(M)ᵀ is a matrix over O",
						"matrix_over(field_ring(O), n, «transportedTranspose»)",
						By(targetRing, mappedEntries, mappedPadding, matrix.MatrixOverEntries.At(target, n, transposed)),
					)
					normImage := a.Have(
						"u carries the norm, the determinant of M, to the determinant of u(M)",
						"u(field_norm(field_ring(L), T, x)) = "+
							"determinant(field_ring(O), n, λi:num. λj:num. «transportedTranspose»(j, i))",
						By(
							h,
							L,
							matrixOverBase,
							field_norm.FieldNormFromBasis.At(source, T, x, n, e),
							determinant.DeterminantRingMap.At(
								scalars,
								target,
								u,
								n,
								multiplication)),
					)
					transpose := a.Have(
						"u(M) is the transpose of u(M)ᵀ",
						"transpose(«transportedTranspose») = λi:num. λj:num. «transportedTranspose»(j, i)",
						Simp(Fwd(matrix.TransposeDef)),
						Basic(),
					)
					norm := a.Have(
						"transposing keeps the determinant",
						"u(field_norm(field_ring(L), T, x)) = determinant(field_ring(O), n, «transportedTranspose»)",
						By(
							targetRing,
							transportedOver,
							normImage,
							transpose,
							determinant.DeterminantTranspose.At(target, n, transposed)),
					)
					basisSet := a.Have(
						"the basis vectors form a finite basis, indexed one to one",
						"finite({e(i):A | i:num | i < n}) ∧ "+
							"module_basis(restrict_ring(field_ring(L), T), "+
							"    regular_module(field_ring(L)), "+
							"    {e(i):A | i:num | i < n}) ∧ "+
							"injective_on({i:num | i < n}, e)",
						By(h, linear_independence.IndexedBasisImage.At(scalars, space, n, e)),
					)
					basisImage := a.Have(
						"the image of the indexing map is the basis",
						"image(e, {i:num | i < n}) = {e(i):A | i:num | i < n}",
						BySets(),
					)
					basisTrace := a.Have(
						"the trace sums the coordinates of x b at b over the basis",
						"field_trace(L, T, x) = "+
							"module_sum(restrict_ring(field_ring(L), T).add, "+
							"    restrict_ring(field_ring(L), T).zero, "+
							"    {e(i):A | i:num | i < n}, "+
							"    λb:A. "+
							"        module_basis_coordinates(restrict_ring(field_ring(L), T), "+
							"            regular_module(field_ring(L)), "+
							"            {e(i):A | i:num | i < n}, "+
							"            x * b, "+
							"            b))",
						By(
							L,
							h,
							basisSet,
							field_trace.FieldTraceFromBasis.At(source, T, basisVectors, x),
							module_dimension.ModuleBasisTraceDef.At(
								scalars,
								space,
								basisVectors,
								a.TermAs[Fun[A, A]]("L.mul(x)"))),
					)
					diagonalCoordinates := a.Have(
						"the diagonal of M holds the coordinate of x e(i) at e(i)",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < n}"},
							Conclusion: "«multiplicationMatrix»(i, i) = " +
								"module_basis_coordinates(restrict_ring(field_ring(L), T), " +
								"    regular_module(field_ring(L)), " +
								"    {e(i):A | i:num | i < n}, " +
								"    x * e(i), " +
								"    e(i))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							b.Show(
								"unfold the matrix of multiplication by x at the diagonal entry",
								Simp(Fwd(linear_determinant.ModuleBasisMatrixDef)),
								BySets(below))
						}),
					)
					diagonalIn := a.Have(
						"these coordinates lie in T",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < n}"},
							Conclusion: "module_basis_coordinates(restrict_ring(field_ring(L), T), " +
								"    regular_module(field_ring(L)), " +
								"    {e(i):A | i:num | i < n}, " +
								"    x * e(i), " +
								"    e(i)) ∈ " +
								"restrict_ring(field_ring(L), T).carrier",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							below := b.Assume()
							b.Show(
								"they are entries of M",
								By(At(diagonalCoordinates, i), entriesAndPadding, below))
						}),
					)
					baseAddition := a.Have(
						"addition in T is a commutative monoid",
						"comm_monoid_on(restrict_ring(field_ring(L), T).carrier, "+
							"    restrict_ring(field_ring(L), T).add, "+
							"    restrict_ring(field_ring(L), T).zero)",
						By(comm_ring.AddMonoidOn.Read(baseRing)),
					)
					reindexedTrace := a.Have(
						"index the sum over the basis by the indices of the basis",
						"module_sum(restrict_ring(field_ring(L), T).add, "+
							"    restrict_ring(field_ring(L), T).zero, "+
							"    {e(i):A | i:num | i < n}, "+
							"    λb:A. "+
							"        module_basis_coordinates(restrict_ring(field_ring(L), T), "+
							"            regular_module(field_ring(L)), "+
							"            {e(i):A | i:num | i < n}, "+
							"            x * b, "+
							"            b)) = "+
							"module_sum(restrict_ring(field_ring(L), T).add, "+
							"    restrict_ring(field_ring(L), T).zero, "+
							"    {i:num | i < n}, "+
							"    λi:num. "+
							"        module_basis_coordinates(restrict_ring(field_ring(L), T), "+
							"            regular_module(field_ring(L)), "+
							"            {e(i):A | i:num | i < n}, "+
							"            x * e(i), "+
							"            e(i)))",
						By(
							basisSet,
							num_segment.FiniteBelowStrict.At(n),
							basisImage,
							diagonalIn,
							At(
								finite_sum.ModuleSumImage.Read(baseAddition),
								indices,
								e,
								a.TermAs[Fun[A, A]](
									"λb:A. "+
										"    module_basis_coordinates(restrict_ring(field_ring(L), T), "+
										"        regular_module(field_ring(L)), "+
										"        {e(i):A | i:num | i < n}, "+
										"        x * b, "+
										"        b)"))),
					)
					matrixTrace := a.Have(
						"the trace of x is the sum of the diagonal of M",
						"field_trace(L, T, x) = "+
							"module_sum(restrict_ring(field_ring(L), T).add, "+
							"    restrict_ring(field_ring(L), T).zero, "+
							"    {i:num | i < n}, "+
							"    λi:num. «multiplicationMatrix»(i, i))",
						By(
							basisTrace,
							reindexedTrace,
							diagonalCoordinates,
							finite_sum.ModuleSumCongruence.At(
								a.TermAs[Op[A]]("restrict_ring(field_ring(L), T).add"),
								a.TermAs[A]("restrict_ring(field_ring(L), T).zero"),
								indices,
								a.TermAs[Fun[Nat, A]]("λi:num. «multiplicationMatrix»(i, i)"),
								a.TermAs[Fun[Nat, A]](
									"λi:num. "+
										"    module_basis_coordinates(restrict_ring(field_ring(L), T), "+
										"        regular_module(field_ring(L)), "+
										"        {e(i):A | i:num | i < n}, "+
										"        x * e(i), "+
										"        e(i))"))),
					)
					diagonalInBase := a.Have(
						"the diagonal entries of M lie in T",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {i:num | i < n}"},
							Conclusion: "«multiplicationMatrix»(i, i) ∈ restrict_ring(field_ring(L), T).carrier",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"they are entries of M",
								By(entriesAndPadding))
						}),
					)
					mappedDiagonal := a.Have(
						"u commutes with the sum of the diagonal",
						"u(module_sum(restrict_ring(field_ring(L), T).add, "+
							"        restrict_ring(field_ring(L), T).zero, "+
							"        {i:num | i < n}, "+
							"        λi:num. «multiplicationMatrix»(i, i))) = "+
							"module_sum(field_ring(O).add, "+
							"    field_ring(O).zero, "+
							"    {i:num | i < n}, "+
							"    λi:num. «transportedTranspose»(i, i))",
						By(
							num_segment.FiniteBelowStrict.At(n),
							diagonalInBase,
							At(
								ring_homomorphism.MapSum.Read(baseEmbedding),
								indices,
								a.TermAs[Fun[Nat, A]]("λi:num. «multiplicationMatrix»(i, i)"))),
					)
					trace := a.Have(
						"u carries the trace to the trace of u(M)ᵀ, whose diagonal is that of u(M)",
						"u(field_trace(L, T, x)) = matrix_trace(field_ring(O), n, «transportedTranspose»)",
						By(matrixTrace, mappedDiagonal, matrix.MatrixTraceDef.At(target, n, transposed)),
					)
					a.Show(
						"u(M)ᵀ is a matrix over O carrying the trace and the norm",
						By(transportedOver, trace, norm),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					L *Expr[FieldOps[A]],
					O *Expr[FieldOps[B]],
					T *Expr[Set[A]],
					u *Arrow[A, B],
					x *Expr[A],
					h Fact,
				) {
					n, nDef := a.LetAs[Nat]("n", "extension_degree(L, T, L.carrier)")
					indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
					values := a.TermAs[Fun[Fun[A, B], B]]("λf:(A → B). f(x)")
					targetOperations := field.FieldRingDef.At(O)
					fields := a.Have(
						"T lies in L, which is a subfield of itself",
						"subfield(L, L.carrier) ∧ T ⊆ L.carrier",
						By(h, field.CarrierSubfield.At(L), field.SubfieldSubset.At(L, T)),
					)
					spaceCarrier := a.Have(
						"the regular module has the carrier of L",
						"regular_module(field_ring(L)).carrier = L.carrier",
						By(
							module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)")),
							field.FieldRingDef.At(L)),
					)
					wholeSpace := a.Have(
						"the regular module restricted to its carrier is itself",
						"restrict_module(regular_module(field_ring(L)), L.carrier) = regular_module(field_ring(L))",
						By(
							spaceCarrier,
							module_record.RestrictModuleCarrier.At(
								a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"))),
					)
					e, basis := a.ObtainAs[Fun[Nat, A]](
						"choose a basis of L over T indexed by the degree",
						"∃e:(num → A). "+
							"    indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
						By(
							Normalized,
							h,
							fields,
							nDef,
							wholeSpace,
							field_extension.DegreeIndexedBasis.At(L, T, a.TermAs[Set[A]]("L.carrier"))),
					)
					embeddingCount := a.Have(
						"there are as many embeddings extending u as the degree",
						"finite(separable_embeddings(L, O, T, u)) ∧ card(separable_embeddings(L, O, T, u)) = n",
						By(Normalized, h, nDef, EmbeddingFibres.At(L, O, T, u)),
					)
					σ, enumeration := a.ObtainAs[Fun2[Nat, A, B]](
						"enumerate the embeddings, each once, by the indices below n",
						"∃σ:(num → A → B). "+
							"    (∀i:num. i < n ⇒ σ(i) ∈ separable_embeddings(L, O, T, u)) ∧ "+
							"    (∀f:(A → B). f ∈ separable_embeddings(L, O, T, u) ⇒ ∃i:num. i < n ∧ σ(i) = f) ∧ "+
							"    injective_on({i:num | i < n}, σ)",
						By(
							Normalized,
							embeddingCount,
							num_segment.FiniteEnumeration.At(
								a.TermAs[Set[Fun[A, B]]]("separable_embeddings(L, O, T, u)"))),
					)
					targetField := a.Have(
						"the algebraically closed O is a field",
						"field_on(O)",
						By(h, algebraic_closure.AlgebraicallyClosedFieldOnIff.At(O)),
					)
					targetRing := a.Have(
						"O has a commutative underlying ring",
						"comm_ring_on(field_ring(O))",
						By(targetField, field.RingOn.At(O)),
					)
					enumerated := a.Have(
						"the enumeration runs through all the embeddings",
						"image(σ, {i:num | i < n}) = separable_embeddings(L, O, T, u)",
						BySets(enumeration),
					)
					imagesIn := a.Have(
						"each embedding sends x into O",
						"∀i:num. i < n ⇒ σ(i, x) ∈ O.carrier",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							below := b.Assume()
							embedding := b.Have(
								"σ(i) is a ring homomorphism",
								"ring_homomorphism(field_ring(L), field_ring(O), σ(i))",
								BySets(enumeration, below, SeparableEmbeddingsDef.At(L, O, T, u)),
							)
							b.Show(
								"apply σ(i) to x",
								By(
									h,
									field.FieldRingDef.At(L),
									targetOperations,
									ring_homomorphism.MapIn.Read(embedding).AsFact().At(x)),
							)
						}),
					)
					diagonal := a.Have(
						"D has the sum of the values σ(i, x) as trace and their product as determinant",
						"matrix_over(field_ring(O), n, «imageDiagonal») ∧ "+
							"matrix_trace(field_ring(O), n, «imageDiagonal») = "+
							"module_sum(field_ring(O).add, field_ring(O).zero, {i:num | i < n}, λi:num. σ(i, x)) ∧ "+
							"determinant(field_ring(O), n, «imageDiagonal») = "+
							"module_sum(field_ring(O).mul, field_ring(O).one, {i:num | i < n}, λi:num. σ(i, x))",
						By(
							targetRing,
							imagesIn,
							targetOperations,
							determinant.DiagonalTraceDeterminant.At(
								a.TermAs[module_record.RingOps[B]]("field_ring(O)"),
								n,
								a.TermAs[Fun[Nat, B]]("λi:num. σ(i, x)"))),
					)
					evaluation := a.Have(
						"the evaluation matrix V is nonsingular",
						"matrix_over(field_ring(O), n, «evaluationMatrix») ∧ "+
							"determinant(field_ring(O), n, «evaluationMatrix») ≠ O.zero",
						By(h, targetField, enumeration, basis, EmbeddingEvaluationNonsingular.At(L, O, T, u, n, e, σ)),
					)
					transported := a.Have(
						"u(M)ᵀ carries the trace and the norm of x",
						"matrix_over(field_ring(O), n, «transportedTranspose») ∧ "+
							"u(field_trace(L, T, x)) = matrix_trace(field_ring(O), n, «transportedTranspose») ∧ "+
							"u(field_norm(field_ring(L), T, x)) = determinant(field_ring(O), n, «transportedTranspose»)",
						By(
							h,
							targetField,
							basis,
							At(
								ctx.AtTypeVars(transportInvariants, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								L,
								O,
								T,
								u,
								x,
								n,
								e)),
					)
					intertwined := a.Have(
						"u(M)ᵀ V = V D",
						"matrix_product(field_ring(O), n, «transportedTranspose», «evaluationMatrix») = "+
							"matrix_product(field_ring(O), n, «evaluationMatrix», «imageDiagonal»)",
						By(
							h,
							targetField,
							basis,
							enumeration,
							transported,
							evaluation,
							diagonal,
							MultiplicationIntertwinesDiagonal.At(L, O, T, u, x, n, e, σ)),
					)
					invariants := a.Have(
						"u(M)ᵀ and D have one trace and one determinant",
						"matrix_trace(field_ring(O), n, «transportedTranspose») = "+
							"matrix_trace(field_ring(O), n, «imageDiagonal») ∧ "+
							"determinant(field_ring(O), n, «transportedTranspose») = "+
							"determinant(field_ring(O), n, «imageDiagonal»)",
						By(
							targetField,
							transported,
							evaluation,
							diagonal,
							intertwined,
							determinant.SimilarTraceDeterminant.At(
								O,
								n,
								a.TermAs[Fun2[Nat, Nat, B]]("«transportedTranspose»"),
								a.TermAs[Fun2[Nat, Nat, B]]("«evaluationMatrix»"),
								a.TermAs[Fun2[Nat, Nat, B]]("«imageDiagonal»"))),
					)
					addition := a.Have(
						"addition in O is a commutative monoid",
						"comm_monoid_on(field_ring(O).carrier, field_ring(O).add, field_ring(O).zero)",
						By(comm_ring.AddMonoidOn.Read(targetRing)),
					)
					multiplication := a.Have(
						"multiplication in O is a commutative monoid",
						"comm_monoid_on(field_ring(O).carrier, field_ring(O).mul, field_ring(O).one)",
						By(comm_ring.MulMonoidOn.Read(targetRing)),
					)
					indexedValues := a.Have(
						"the values σ(i, x) at the indices lie in O",
						"∀i:num. i ∈ {i:num | i < n} ⇒ σ(i, x) ∈ field_ring(O).carrier",
						BySets(imagesIn),
					)
					sumOverEmbeddings := a.Have(
						"the sum over the embeddings is the sum over their indices",
						"module_sum(O.add, O.zero, separable_embeddings(L, O, T, u), λf:(A → B). f(x)) = "+
							"module_sum(field_ring(O).add, field_ring(O).zero, {i:num | i < n}, λi:num. σ(i, x))",
						By(
							enumeration,
							num_segment.FiniteBelowStrict.At(n),
							indexedValues,
							enumerated,
							targetOperations,
							At(finite_sum.ModuleSumImage.Read(addition), indices, σ, values)),
					)
					productOverEmbeddings := a.Have(
						"the product over the embeddings is the product over their indices",
						"module_sum(O.mul, O.one, separable_embeddings(L, O, T, u), λf:(A → B). f(x)) = "+
							"module_sum(field_ring(O).mul, field_ring(O).one, {i:num | i < n}, λi:num. σ(i, x))",
						By(
							enumeration,
							num_segment.FiniteBelowStrict.At(n),
							indexedValues,
							enumerated,
							targetOperations,
							At(finite_sum.ModuleSumImage.Read(multiplication), indices, σ, values)),
					)
					a.Show(
						"the trace and the norm of x are those of u(M)ᵀ, hence of D",
						By(transported, invariants, diagonal, sumOverEmbeddings, productOverEmbeddings),
					)
				})
		}),
})}
