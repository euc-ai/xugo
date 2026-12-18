package separable_trace_norm

// The embeddings of L extending u, read on a basis of L over T: an embedding
// is determined by its values on the basis, two distinct embeddings differ at
// an element of L, the matrix of the values of n distinct embeddings at the n
// basis vectors is nonsingular, and that matrix intertwines multiplication by
// x with the diagonal of the images of x.

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// EmbeddingsSeparated — two distinct embeddings of L extending u differ at an
// element of L: both vanish off L, so agreeing on L they would be equal.
var EmbeddingsSeparated = embeddingsSeparatedThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingsSeparated",
	Key:  "prop_78e98f953368a672",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u f g:(A → B).",
		Hypotheses: []string{
			"f ∈ separable_embeddings(L, O, T, u)",
			"g ∈ separable_embeddings(L, O, T, u)",
			"f ≠ g",
		},
		Conclusion: "∃y:A. y ∈ L.carrier ∧ f(y) ≠ g(y)",
	}, func(
		a *Argument,
		L *Expr[FieldOps[A]],
		O *Expr[FieldOps[B]],
		T *Expr[Set[A]],
		u, f, g *Arrow[A, B],
		h Fact,
	) {
		outside := a.Have(
			"both embeddings vanish away from L",
			"(∀y:A. y ∉ L.carrier ⇒ f(y) = O.zero) ∧ (∀y:A. y ∉ L.carrier ⇒ g(y) = O.zero)",
			BySets(h, SeparableEmbeddingsDef.At(L, O, T, u)),
		)
		determined := a.Have(
			"agreeing on L, the two embeddings agree everywhere",
			"(∀y:A. y ∈ L.carrier ⇒ f(y) = g(y)) ⇒ f = g",
			Derive(func(b *Argument) {
				agreement := b.Assume()
				b.Do(Funext())
				b.FixAs[A]("y")
				b.Show(
					"the maps agree on L and off it",
					By(Normalized, agreement, outside))
			}),
		)
		a.Show(
			"distinct embeddings therefore differ at an element of L",
			By(Normalized, h, determined),
		)
	}),
})}

// EmbeddingBasisExpansion — an embedding f of L extending u is determined by
// its values on a basis e of L over T: the coordinates of y lie in T, and
// f(y) is the sum of u of the coordinates times the values of f on the basis.
var EmbeddingBasisExpansion = embeddingBasisExpansionThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingBasisExpansion",
	Key:  "prop_6d95b1bfd4132788",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). " +
			"∀O:field_ops(B). " +
			"∀T:set(A). " +
			"∀u f:(A → B). " +
			"∀n:num. " +
			"∀e:(num → A). " +
			"∀y:A.",
		Hypotheses: []string{
			"field_on(L)",
			"subfield(L, T)",
			"indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
			"f ∈ separable_embeddings(L, O, T, u)",
			"y ∈ L.carrier",
		},
		Conclusion: "(∀i:num. i < n ⇒ «coordinates»(i) ∈ T) ∧ " +
			"f(y) = module_sum(O.add, O.zero, {i:num | i < n}, λi:num. u(«coordinates»(i)) * f(e(i)))",
		Abbrev: Abbrev{
			{Name: "coordinates", Text: "λi:num. " +
				"    module_basis_coordinates(restrict_ring(field_ring(L), T), " +
				"        regular_module(field_ring(L)), " +
				"        {e(i):A | i:num | i < n}, " +
				"        y, " +
				"        e(i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		imageOfCombination := ctx.Lemma(Statement{
			Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u f:(A → B). ∀n:num. ∀c e:(num → A).",
			Hypotheses: []string{
				"field_on(L)",
				"T ⊆ L.carrier",
				"f ∈ separable_embeddings(L, O, T, u)",
				"∀i:num. i < n ⇒ c(i) ∈ T ∧ e(i) ∈ L.carrier",
			},
			Conclusion: "f(module_sum(L.add, L.zero, {i:num | i < n}, λi:num. c(i) * e(i))) = " +
				"module_sum(O.add, O.zero, {i:num | i < n}, λi:num. u(c(i)) * f(e(i)))",
		}, func(
			a *Argument,
			L *Expr[FieldOps[A]],
			O *Expr[FieldOps[B]],
			T *Expr[Set[A]],
			u, f *Arrow[A, B],
			n *Expr[Nat],
			c, e *Arrow[Nat, A],
			h Fact,
		) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			extensions := SeparableEmbeddingsDef.At(L, O, T, u)
			embedding := a.Have(
				"f is a ring homomorphism of L",
				"ring_homomorphism(field_ring(L), field_ring(O), f)",
				BySets(h, extensions),
			)
			agrees := a.Have(
				"f agrees with u on T",
				"∀t:A. t ∈ T ⇒ f(t) = u(t)",
				BySets(h, extensions),
			)
			sourceRing := a.Have(
				"L has a commutative underlying ring",
				"comm_ring_on(field_ring(L))",
				By(h, field.RingOn.At(L)),
			)
			factorsIn := a.Have(
				"the coefficients and the vectors lie in L",
				"∀i:num. i ∈ {i:num | i < n} ⇒ c(i) ∈ field_ring(L).carrier ∧ e(i) ∈ field_ring(L).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"T lies in L",
						BySets(h, below))
				}),
			)
			summandsIn := a.Have(
				"each term of the combination lies in L",
				"∀i:num. i ∈ {i:num | i < n} ⇒ c(i) * e(i) ∈ field_ring(L).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"a product of elements of L",
						By(
							At(factorsIn, i),
							below,
							field.FieldRingDef.At(L),
							At(comm_ring.MulIn.Read(sourceRing), b.TermAs[A]("c(i)"), b.TermAs[A]("e(i)"))))
				}),
			)
			mappedSum := a.Have(
				"f commutes with the finite sum",
				"f(module_sum(L.add, L.zero, {i:num | i < n}, λi:num. L.mul(c(i), e(i)))) = "+
					"module_sum(O.add, O.zero, {i:num | i < n}, λi:num. f(L.mul(c(i), e(i))))",
				By(
					num_segment.FiniteBelowStrict.At(n),
					summandsIn,
					field.FieldRingDef.At(L),
					field.FieldRingDef.At(O),
					At(
						ring_homomorphism.MapSum.Read(embedding),
						indices,
						a.TermAs[Fun[Nat, A]]("λi:num. c(i) * e(i)"))),
			)
			mappedTerms := a.Have(
				"f is multiplicative and is u on the coefficients",
				"∀i:num. i ∈ {i:num | i < n} ⇒ f(L.mul(c(i), e(i))) = O.mul(u(c(i)), f(e(i)))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					coefficient := b.TermAs[A]("c(i)")
					b.Show(
						"f(c(i) e(i)) = f(c(i)) f(e(i)) = u(c(i)) f(e(i))",
						BySets(
							h,
							At(factorsIn, i),
							below,
							At(agrees, coefficient),
							field.FieldRingDef.At(L),
							field.FieldRingDef.At(O),
							At(ring_homomorphism.MapMul.Read(embedding), coefficient, b.TermAs[A]("e(i)"))))
				}),
			)
			a.Show(
				"sum the transported terms",
				By(
					mappedSum,
					mappedTerms,
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[B]]("O.add"),
						a.TermAs[B]("O.zero"),
						indices,
						a.TermAs[Fun[Nat, B]]("λi:num. f(c(i) * e(i))"),
						a.TermAs[Fun[Nat, B]]("λi:num. u(c(i)) * f(e(i))"))),
			)
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L *Expr[FieldOps[A]],
			O *Expr[FieldOps[B]],
			T *Expr[Set[A]],
			u, f *Arrow[A, B],
			n *Expr[Nat],
			e *Arrow[Nat, A],
			y *Expr[A],
			h Fact,
		) {
			expansion := a.Have(
				"y is the combination of the basis with its coordinates, which lie in T",
				"(∀i:num. i < n ⇒ «coordinates»(i) ∈ T ∧ e(i) ∈ L.carrier) ∧ "+
					"module_sum(L.add, L.zero, {i:num | i < n}, λi:num. L.mul(«coordinates»(i), e(i))) = y",
				By(h, field_extension.SubfieldBasisExpansion.At(L, T, n, e, y)),
			)
			baseInside := a.Have(
				"T lies in L",
				"T ⊆ L.carrier",
				By(h, field.SubfieldSubset.At(L, T)),
			)
			a.Show(
				"apply f to the expansion of y",
				By(
					h,
					expansion,
					baseInside,
					At(
						ctx.AtTypeVars(imageOfCombination, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						L,
						O,
						T,
						u,
						f,
						n,
						a.TermAs[Fun[Nat, A]]("«coordinates»"),
						e)),
			)
		})
	}),
})}

// EmbeddingEvaluationNonsingular — the values of n distinct embeddings of L
// extending u at a basis of L over T, basis vectors by rows and embeddings by
// columns, form a nonsingular matrix: a vector the matrix kills weights a
// combination of the embeddings vanishing on the basis, hence on all of L,
// and the independence of distinct characters clears the weights.
var EmbeddingEvaluationNonsingular = embeddingEvaluationNonsingularThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingEvaluationNonsingular",
	Key:  "prop_a76a3fc579d2c8e2",
	Build: family.Sections(Statement{
		Binders: "∀L:field_ops(A). " +
			"∀O:field_ops(B). " +
			"∀T:set(A). " +
			"∀u:(A → B). " +
			"∀n:num. " +
			"∀e:(num → A). " +
			"∀σ:(num → A → B).",
		Hypotheses: []string{
			"field_on(L)",
			"field_on(O)",
			"subfield(L, T)",
			"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
			"indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
			"∀j:num. j < n ⇒ σ(j) ∈ separable_embeddings(L, O, T, u)",
			"injective_on({i:num | i < n}, σ)",
		},
		Conclusion: "matrix_over(field_ring(O), n, «evaluation») ∧ " +
			"determinant(field_ring(O), n, «evaluation») ≠ O.zero",
		Abbrev: Abbrev{
			{Name: "evaluation", Text: "λi:num. λj:num. COND(i < n ∧ j < n, σ(j, e(i)), O.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A vector killed by the evaluation matrix weights the embeddings to a map vanishing on L.
		kernelVanishesOnField := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). " +
				"∀O:field_ops(B). " +
				"∀T:set(A). " +
				"∀u:(A → B). " +
				"∀n:num. " +
				"∀e:(num → A). " +
				"∀σ:(num → A → B). " +
				"∀v:(num → B). " +
				"∀y:A.",
			Hypotheses: []string{
				"field_on(O)",
				"subfield(L, T)",
				"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
				"indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
				"∀j:num. j < n ⇒ σ(j) ∈ separable_embeddings(L, O, T, u)",
				"matrix_over(field_ring(O), n, «evaluation»)",
				"∀j:num. v(j) ∈ field_ring(O).carrier",
				"∀i:num. " +
					"    i ∈ {j:num | j < n} ⇒ " +
					"    module_sum(field_ring(O).add, " +
					"        field_ring(O).zero, " +
					"        {j:num | j < n}, " +
					"        λj:num. O.mul(«evaluation»(i, j), v(j))) = " +
					"    field_ring(O).zero",
				"y ∈ L.carrier",
			},
			Conclusion: "module_sum(field_ring(O).add, " +
				"    field_ring(O).zero, " +
				"    {j:num | j < n}, " +
				"    λj:num. O.mul(v(j), σ(j, y))) = " +
				"field_ring(O).zero",
			Abbrev: Abbrev{
				{Name: "coordinates", Text: "λi:num. " +
					"    module_basis_coordinates(restrict_ring(field_ring(L), T), " +
					"        regular_module(field_ring(L)), " +
					"        {e(i):A | i:num | i < n}, " +
					"        y, " +
					"        e(i))"},
			},
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			O *Expr[FieldOps[B]],
			T *Expr[Set[A]],
			u *Arrow[A, B],
			n *Expr[Nat],
			e *Arrow[Nat, A],
			σ *Arrow2[Nat, A, B],
			v *Arrow[Nat, B],
			y *Expr[A],
			h Fact,
		) {
			source := a.TermAs[FieldOps[A]]("L")
			over := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
			indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
			evaluation := a.TermAs[Fun2[Nat, Nat, B]]("«evaluation»")
			zero := a.TermAs[B]("field_ring(O).zero")
			add := a.TermAs[Op[B]]("field_ring(O).add")
			targetOperations := field.FieldRingDef.At(O)
			targetRing := a.Have(
				"O has a commutative underlying ring",
				"comm_ring_on(field_ring(O))",
				By(h, field.RingOn.At(O)),
			)
			baseEmbedding := a.Have(
				"u is a ring homomorphism on T",
				"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
				By(h),
			)
			expansions := a.Have(
				"each σ(j) is determined by its values on the basis",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < n}"},
					Conclusion: "(∀i:num. i < n ⇒ «coordinates»(i) ∈ T) ∧ " +
						"σ(j, y) = module_sum(O.add, O.zero, {i:num | i < n}, λi:num. u(«coordinates»(i)) * σ(j, e(i)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"expand y in the basis and apply σ(j)",
						BySets(
							L,
							h,
							below,
							EmbeddingBasisExpansion.At(source, O, T, u, b.TermAs[Fun[A, B]]("σ(j)"), n, e, y)))
				}),
			)
			entriesIn := a.Have(
				"the entries of the evaluation matrix lie in O",
				"∀i j:num. «evaluation»(i, j) ∈ field_ring(O).carrier",
				By(h, targetRing, matrix.MatrixOverEntries.At(over, n, evaluation)),
			)
			weightsIn := a.Have(
				"the transported coordinates and the weights lie in O",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i ∈ {j:num | j < n}"},
					Conclusion: "u(«coordinates»(i)) ∈ field_ring(O).carrier ∧ v(i) ∈ field_ring(O).carrier",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inRange := b.Assume()
					coefficient := b.TermAs[A]("«coordinates»(i)")
					coefficientIn := b.Have(
						"the coordinate lies in T",
						"«coordinates»(i) ∈ restrict_ring(field_ring(L), T).carrier",
						BySets(inRange, At(expansions, i)),
					)
					b.Show(
						"u maps T into O",
						By(h, coefficientIn, At(ring_homomorphism.MapIn.Read(baseEmbedding), coefficient)),
					)
				}),
			)
			embeddedValues := a.Have(
				"each σ(j, y) is the transported coordinates combined with column j",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {i:num | i < n}"},
					Conclusion: "σ(j, y) = " +
						"module_sum(field_ring(O).add, " +
						"    field_ring(O).zero, " +
						"    {i:num | i < n}, " +
						"    λi:num. O.mul(u(«coordinates»(i)), «evaluation»(i, j)))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inRange := b.Assume()
					column := b.Have(
						"column j holds the values of σ(j) on the basis",
						"∀i:num. i ∈ {j:num | j < n} ⇒ «evaluation»(i, j) = σ(j, e(i))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							inside := c.Assume()
							c.Show(
								"read the entry inside the square",
								BySets(inRange, inside))
						}),
					)
					b.Show(
						"write the values on the basis as the column",
						By(
							At(expansions, j),
							inRange,
							column,
							targetOperations,
							finite_sum.ModuleSumCongruence.At(
								add,
								zero,
								indices,
								b.TermAs[Fun[Nat, B]]("λi:num. O.mul(u(«coordinates»(i)), «evaluation»(i, j))"),
								b.TermAs[Fun[Nat, B]]("λi:num. O.mul(u(«coordinates»(i)), σ(j, e(i)))"))),
					)
				}),
			)
			weightedZero := a.Have(
				"the rows killing v, so does the combination of rows that gives σ(·, y)",
				"module_sum(field_ring(O).add, "+
					"    field_ring(O).zero, "+
					"    {j:num | j < n}, "+
					"    λj:num. O.mul(σ(j, y), v(j))) = "+
					"field_ring(O).zero",
				By(
					h,
					comm_ring.RingOn.Read(targetRing),
					num_segment.FiniteBelowStrict.At(n),
					weightsIn,
					entriesIn,
					embeddedValues,
					matrix.RowCombinationKills.At(
						over,
						indices,
						evaluation,
						a.TermAs[Fun[Nat, B]]("λi:num. u(«coordinates»(i))"),
						v,
						a.TermAs[Fun[Nat, B]]("λj:num. σ(j, y)"))),
			)
			commutingWeights := a.Have(
				"each value commutes with its weight",
				"∀j:num. j ∈ {i:num | i < n} ⇒ O.mul(v(j), σ(j, y)) = O.mul(σ(j, y), v(j))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					inRange := b.Assume()
					embedding := b.Have(
						"σ(j) is a ring homomorphism",
						"ring_homomorphism(field_ring(L), field_ring(O), σ(j))",
						BySets(h, inRange, SeparableEmbeddingsDef.At(source, O, T, u)),
					)
					valueIn := b.Have(
						"σ(j, y) lies in O",
						"σ(j, y) ∈ field_ring(O).carrier",
						By(h, field.FieldRingDef.At(source), ring_homomorphism.MapIn.Read(embedding).AsFact().At(y)),
					)
					b.Show(
						"O is commutative",
						By(
							h,
							valueIn,
							targetOperations,
							At(comm_ring.MulCommOn.Read(targetRing), b.TermAs[B]("v(j)"), b.TermAs[B]("σ(j, y)"))),
					)
				}),
			)
			a.Show(
				"write each weight on the left",
				By(
					weightedZero,
					commutingWeights,
					finite_sum.ModuleSumCongruence.At(
						add,
						zero,
						indices,
						a.TermAs[Fun[Nat, B]]("λj:num. O.mul(v(j), σ(j, y))"),
						a.TermAs[Fun[Nat, B]]("λj:num. O.mul(σ(j, y), v(j))"))),
			)
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			O Fact,
			T *Expr[Set[A]],
			u *Arrow[A, B],
			n *Expr[Nat],
			e *Arrow[Nat, A],
			σ *Arrow2[Nat, A, B],
			h Fact,
		) {
			source := a.TermAs[FieldOps[A]]("L")
			target := a.TermAs[FieldOps[B]]("O")
			over := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
			indices := a.TermAs[Set[Nat]]("{j:num | j < n}")
			sourceOperations := field.FieldRingDef.At(source)
			targetOperations := field.FieldRingDef.At(target)
			sourceRing := a.Have(
				"L has a commutative underlying ring",
				"comm_ring_on(field_ring(L))",
				By(L, field.RingOn.At(source)),
			)
			targetRing := a.Have(
				"O has a commutative underlying ring",
				"comm_ring_on(field_ring(O))",
				By(O, field.RingOn.At(target)),
			)
			targetDomain := a.Have(
				"O is an integral domain",
				"integral_domain_on(field_ring(O))",
				By(O, field.FieldIntegralDomain.At(target)),
			)
			basisIn := a.Have(
				"the basis vectors lie in L",
				"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
				By(
					h,
					module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)")),
					sourceOperations,
					At(
						linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), T)"),
						a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"),
						n,
						e)),
			)
			characters := a.Have(
				"each σ(j) keeps one and products and maps L into O",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {j:num | j < n}"},
					Conclusion: "σ(j, L.one) = O.one ∧ " +
						"(∀y:A. y ∈ L.carrier ⇒ σ(j, y) ∈ O.carrier) ∧ " +
						"(∀y z:A. y ∈ L.carrier ∧ z ∈ L.carrier ⇒ σ(j, L.mul(y, z)) = O.mul(σ(j, y), σ(j, z)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					inRange := b.Assume()
					embedding := b.Have(
						"σ(j) is a ring homomorphism",
						"ring_homomorphism(field_ring(L), field_ring(O), σ(j))",
						BySets(h, inRange, SeparableEmbeddingsDef.At(source, target, T, u)),
					)
					b.Show(
						"a ring homomorphism keeps one and products",
						By(
							ring_homomorphism.MapOne.Read(embedding),
							ring_homomorphism.MapIn.Read(embedding),
							ring_homomorphism.MapMul.Read(embedding),
							sourceOperations,
							targetOperations))
				}),
			)
			basisImages := a.Have(
				"the values of the embeddings on the basis lie in O",
				"∀i j:num. i < n ∧ j < n ⇒ σ(j, e(i)) ∈ O.carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					inRange := b.Assume()
					b.Show(
						"σ(j) maps the basis vector e(i) into O",
						BySets(At(characters, j), At(basisIn, i), inRange))
				}),
			)
			entriesIn := a.Have(
				"the entries of the evaluation matrix lie in O",
				"∀i j:num. «evaluation»(i, j) ∈ field_ring(O).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Show(
						"an entry is zero or a value on the basis",
						By(comm_ring.ZeroIn.Read(targetRing), At(basisImages, i, j), targetOperations))
				}),
			)
			padding := a.Have(
				"outside the n × n square the entries are zero",
				"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «evaluation»(i, j) = field_ring(O).zero",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					padded := b.Assume()
					outside := b.Have(
						"the position is outside the square",
						"¬(i < n ∧ j < n)",
						ByArith(padded))
					b.Show(
						"read the padded entry",
						By(outside, targetOperations))
				}),
			)
			evaluationOver := a.Have(
				"the evaluation matrix is a matrix over O",
				"matrix_over(field_ring(O), n, «evaluation»)",
				By(
					targetRing,
					entriesIn,
					padding,
					matrix.MatrixOverEntries.At(over, n, a.TermAs[Fun2[Nat, Nat, B]]("«evaluation»"))),
			)
			separated := a.Have(
				"distinct indices give embeddings that differ at an element of L",
				Statement{
					Binders:    "∀p q:num.",
					Hypotheses: []string{"p ∈ {j:num | j < n} ∧ q ∈ {j:num | j < n} ∧ p ≠ q"},
					Conclusion: "∃y:A. y ∈ L.carrier ∧ σ(p, y) ≠ σ(q, y)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("p")
					b.FixAs[Nat]("q")
					distinctIndices := b.Assume()
					distinctMaps := b.Have(
						"σ is one to one, so σ(p) and σ(q) are distinct",
						"σ(p) ≠ σ(q)",
						By(h, distinctIndices, functions.InjectiveOnDef.At(indices, σ)),
					)
					b.Show(
						"distinct embeddings differ at an element of L",
						BySets(
							h,
							distinctIndices,
							distinctMaps,
							EmbeddingsSeparated.At(
								source,
								target,
								T,
								u,
								b.TermAs[Fun[A, B]]("σ(p)"),
								b.TermAs[Fun[A, B]]("σ(q)"))))
				}),
			)
			sourceMultiplication := a.Have(
				"L contains one and is closed under products",
				"L.one ∈ L.carrier ∧ (∀y z:A. y ∈ L.carrier ∧ z ∈ L.carrier ⇒ y * z ∈ L.carrier)",
				By(comm_ring.OneIn.Read(sourceRing), comm_ring.MulIn.Read(sourceRing), sourceOperations),
			)
			trivialKernel := a.Have(
				"a coordinate vector the evaluation matrix kills is zero",
				Statement{
					Binders: "∀v:(num → B).",
					Hypotheses: []string{
						"v ∈ free_module_record(field_ring(O), {j:num | j < n}).carrier ∧ " +
							"(λi:num. " +
							"    module_sum(field_ring(O).add, " +
							"        field_ring(O).zero, " +
							"        {j:num | j < n}, " +
							"        λj:num. O.mul(«evaluation»(i, j), v(j)))) = " +
							"free_module_record(field_ring(O), {j:num | j < n}).zero",
					},
					Conclusion: "v = free_module_record(field_ring(O), {j:num | j < n}).zero",
				},
				Derive(func(d *Argument) {
					v := d.FixAs[Fun[Nat, B]]("v")
					kernelVector := d.Assume()
					kernelParts := d.Conjuncts(
						kernelVector,
						"v is a coordinate vector",
						"the evaluation matrix sends v to zero")
					vectorIn, kernelEquation := kernelParts[0], kernelParts[1]
					freeModule := free_module.FreeModuleRecordDef.At(
						over,
						indices,
					)
					coordinatesIn := d.Have(
						"the coordinates of v lie in O and vanish from n on",
						"∀i:num. v(i) ∈ field_ring(O).carrier ∧ (n ≤ i ⇒ v(i) = field_ring(O).zero)",
						By(vectorIn, matrix.CoordinateVectorMember.At(over, n, v)),
					)
					weightsIn := d.Have(
						"every weight lies in O",
						"∀i:num. v(i) ∈ field_ring(O).carrier",
						By(coordinatesIn),
					)
					zeroRows := d.Have(
						"every row of the evaluation matrix kills v",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i ∈ {j:num | j < n}"},
							Conclusion: "module_sum(field_ring(O).add, " +
								"    field_ring(O).zero, " +
								"    {j:num | j < n}, " +
								"    λj:num. O.mul(«evaluation»(i, j), v(j))) = " +
								"field_ring(O).zero",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"read the kernel equation at row i",
								By(kernelEquation, freeModule, module_record.ModZeroDef, function_module.FunZeroDef))
						}),
					)
					zeroOnField := d.Have(
						"the weighted sum of the embeddings vanishes on all of L",
						Statement{
							Binders:    "∀y:A.",
							Hypotheses: []string{"y ∈ L.carrier"},
							Conclusion: "module_sum(field_ring(O).add, " +
								"    field_ring(O).zero, " +
								"    {j:num | j < n}, " +
								"    λj:num. O.mul(v(j), σ(j, y))) = " +
								"field_ring(O).zero",
						},
						Derive(func(b *Argument) {
							y := b.FixAs[A]("y")
							inL := b.Assume()
							b.Show(
								"vanishing on the basis, the weighted sum vanishes at y",
								By(
									L,
									O,
									h,
									evaluationOver,
									weightsIn,
									zeroRows,
									inL,
									At(
										ctx.AtTypeVars(kernelVanishesOnField, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										source,
										target,
										T,
										u,
										n,
										e,
										σ,
										v,
										y)))
						}),
					)
					zeroWeights := d.Have(
						"distinct characters are independent, so every weight below n is zero",
						"∀p:num. p ∈ {j:num | j < n} ⇒ v(p) = field_ring(O).zero",
						Derive(func(b *Argument) {
							p := b.FixAs[Nat]("p")
							inRange := b.Assume()
							b.Show(
								"Dedekind's independence of characters",
								By(
									targetDomain,
									num_segment.FiniteBelowStrict.At(n),
									sourceMultiplication,
									characters,
									separated,
									coordinatesIn,
									zeroOnField,
									inRange,
									targetOperations,
									At(
										linear_independence.CharactersIndependent.Inst(
											TypeBinder.BindA[B](), TypeBinder.BindB[A](), TypeBinder.BindC[Nat]()),
										over,
										b.TermAs[Op[A]]("L.mul"),
										b.TermAs[A]("L.one"),
										b.TermAs[Set[A]]("L.carrier"),
										indices,
										σ,
										v,
										p)))
						}),
					)
					d.Show(
						"every coordinate of v is zero, below n and in the padding",
						Funext(),
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							b.Show(
								"independence below n, padding from n on",
								BySets(
									At(coordinatesIn, i),
									At(zeroWeights, i),
									freeModule,
									module_record.ModZeroDef,
									function_module.FunZeroDef,
									nat_order.NotLessThan))
						}),
					)
				}),
			)
			a.Show(
				"trivial kernel makes the evaluation matrix nonsingular",
				By(
					O,
					evaluationOver,
					trivialKernel,
					determinant.ColumnMapKernelNonsingular.At(
						target,
						n,
						a.TermAs[Fun2[Nat, Nat, B]]("«evaluation»"))),
			)
		})
	}),
})}

// MultiplicationIntertwinesDiagonal — the evaluation matrix V of embeddings
// σ(j) at a basis e intertwines multiplication by x with the diagonal D of the
// images σ(j, x): with M the matrix of multiplication by x in the basis,
// u(M)ᵀ V = V D. Entry (i, j) of both sides is σ(j, x e(i)): on the left
// σ(j) applied to the expansion of x e(i) in the basis, on the right the
// product σ(j, e(i)) σ(j, x).
var MultiplicationIntertwinesDiagonal = multiplicationIntertwinesDiagonalThm{family.Add(registry.ProofEntry{
	Name: "MultiplicationIntertwinesDiagonal",
	Key:  "prop_ae005536d57cde46",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_ops(A). " +
			"∀O:field_ops(B). " +
			"∀T:set(A). " +
			"∀u:(A → B). " +
			"∀x:A. " +
			"∀n:num. " +
			"∀e:(num → A). " +
			"∀σ:(num → A → B).",
		Hypotheses: []string{
			"field_on(L)",
			"field_on(O)",
			"subfield(L, T)",
			"x ∈ L.carrier",
			"indexed_module_basis(restrict_ring(field_ring(L), T), regular_module(field_ring(L)), n, e)",
			"∀j:num. j < n ⇒ σ(j) ∈ separable_embeddings(L, O, T, u)",
			"matrix_over(field_ring(O), n, «transportedTranspose»)",
			"matrix_over(field_ring(O), n, «evaluation»)",
			"matrix_over(field_ring(O), n, «imageDiagonal»)",
		},
		Conclusion: "matrix_product(field_ring(O), n, «transportedTranspose», «evaluation») = " +
			"matrix_product(field_ring(O), n, «evaluation», «imageDiagonal»)",
		Abbrev: Abbrev{
			{Name: "multiplicationMatrix", Text: "module_basis_matrix(restrict_ring(field_ring(L), T), " +
				"    regular_module(field_ring(L)), " +
				"    n, " +
				"    e, " +
				"    L.mul(x))"},
			{Name: "transportedTranspose", Text: "λi:num. λj:num. u(«multiplicationMatrix»(j,i))"},
			{Name: "evaluation", Text: "λi:num. λj:num. COND(i < n ∧ j < n, σ(j, e(i)), O.zero)"},
			{Name: "imageDiagonal", Text: "λi:num. λj:num. COND(i < n ∧ i = j, σ(i,x), O.zero)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		O Fact,
		T *Expr[Set[A]],
		u *Arrow[A, B],
		x *Expr[A],
		n *Expr[Nat],
		e *Arrow[Nat, A],
		σ *Arrow2[Nat, A, B],
		h Fact,
	) {
		source := a.TermAs[FieldOps[A]]("L")
		target := a.TermAs[FieldOps[B]]("O")
		over := a.TermAs[module_record.RingOps[B]]("field_ring(O)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		add := a.TermAs[Op[B]]("field_ring(O).add")
		zero := a.TermAs[B]("field_ring(O).zero")
		transposed := a.TermAs[Fun2[Nat, Nat, B]]("«transportedTranspose»")
		evaluation := a.TermAs[Fun2[Nat, Nat, B]]("«evaluation»")
		diagonal := a.TermAs[Fun2[Nat, Nat, B]]("«imageDiagonal»")
		sourceOperations := field.FieldRingDef.At(source)
		targetOperations := field.FieldRingDef.At(target)
		sourceRing := a.Have(
			"L has a commutative underlying ring",
			"comm_ring_on(field_ring(L))",
			By(L, field.RingOn.At(source)),
		)
		targetRing := a.Have(
			"O has a commutative underlying ring",
			"comm_ring_on(field_ring(O))",
			By(O, field.RingOn.At(target)),
		)
		targetAddition := a.Have(
			"addition in O is a commutative monoid",
			"comm_monoid_on(field_ring(O).carrier, field_ring(O).add, field_ring(O).zero)",
			By(comm_ring.AddMonoidOn.Read(targetRing)),
		)
		spaceCarrier := a.Have(
			"the regular module has the carrier of L",
			"regular_module(field_ring(L)).carrier = L.carrier",
			By(
				module_record.RegularModuleDef.At(a.TermAs[module_record.RingOps[A]]("field_ring(L)")),
				sourceOperations),
		)
		basisIn := a.Have(
			"the basis vectors lie in L",
			"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
			By(
				h,
				spaceCarrier,
				At(
					linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
					a.TermAs[module_record.RingOps[A]]("restrict_ring(field_ring(L), T)"),
					a.TermAs[module_record.ModuleOps[A, A]]("regular_module(field_ring(L))"),
					n,
					e)),
		)
		entriesIn := a.Have(
			"the entries of V and D lie in O",
			"(∀i j:num. «evaluation»(i, j) ∈ field_ring(O).carrier) ∧ "+
				"(∀i j:num. «imageDiagonal»(i, j) ∈ field_ring(O).carrier)",
			By(
				h,
				targetRing,
				matrix.MatrixOverEntries.At(over, n, evaluation),
				matrix.MatrixOverEntries.At(over, n, diagonal)),
		)
		productsOver := a.Have(
			"both products are matrices over O",
			"matrix_over(field_ring(O), "+
				"    n, "+
				"    matrix_product(field_ring(O), n, «transportedTranspose», «evaluation»)) ∧ "+
				"matrix_over(field_ring(O), n, matrix_product(field_ring(O), n, «evaluation», «imageDiagonal»))",
			By(
				h,
				targetRing,
				matrix.MatrixProductOver.At(over, n, transposed, evaluation),
				matrix.MatrixProductOver.At(over, n, evaluation, diagonal)),
		)
		padding := a.Have(
			"both products vanish outside the n × n square",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"n ≤ i ∨ n ≤ j"},
				Conclusion: "matrix_product(field_ring(O), n, «transportedTranspose», «evaluation», i, j) = " +
					"field_ring(O).zero ∧ " +
					"matrix_product(field_ring(O), n, «evaluation», «imageDiagonal», i, j) = field_ring(O).zero",
			},
			By(
				productsOver,
				targetRing,
				matrix.MatrixOverEntries.At(
					over,
					n,
					a.TermAs[Fun2[Nat, Nat, B]](
						"matrix_product(field_ring(O), n, «transportedTranspose», «evaluation»)")),
				matrix.MatrixOverEntries.At(
					over,
					n,
					a.TermAs[Fun2[Nat, Nat, B]]("matrix_product(field_ring(O), n, «evaluation», «imageDiagonal»)"))),
		)
		activeEntry := a.Have(
			"inside the square both entries are σ(column, x e(row))",
			Statement{
				Binders:    "∀row column:num.",
				Hypotheses: []string{"row < n ∧ column < n"},
				Conclusion: "matrix_product(field_ring(O), " +
					"    n, " +
					"    «transportedTranspose», " +
					"    «evaluation», " +
					"    row, " +
					"    column) = " +
					"matrix_product(field_ring(O), n, «evaluation», «imageDiagonal», row, column)",
			},
			Derive(func(d *Argument) {
				row := d.FixAs[Nat]("row")
				column := d.FixAs[Nat]("column")
				inside := d.Assume()
				bounds := d.Conjuncts(
					inside,
					"the row is below n",
					"the column is below n")
				rowBound, columnBound := bounds[0], bounds[1]
				activeIndices := d.Have(
					"both are indices of the sums",
					"row ∈ {i:num | i < n} ∧ column ∈ {i:num | i < n}",
					BySets(inside),
				)
				rightSummands := d.Have(
					"each term of the row of V D lies in O",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k ∈ {i:num | i < n}"},
						Conclusion: "«evaluation»(row, k) * «imageDiagonal»(k, column) ∈ field_ring(O).carrier",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Assume()
						b.Show(
							"a product of entries in O",
							By(
								entriesIn,
								At(
									comm_ring.MulIn.Read(targetRing),
									b.TermAs[B]("«evaluation»(row, k)"),
									b.TermAs[B]("«imageDiagonal»(k, column)"))))
					}),
				)
				offDiagonal := d.Have(
					"the terms of V D off the diagonal entry vanish",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k ∈ {i:num | i < n} ∧ k ≠ column"},
						Conclusion: "«evaluation»(row, k) * «imageDiagonal»(k, column) = field_ring(O).zero",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						offColumn := b.Assume()
						zeroEntry := b.Have(
							"D is zero off its diagonal",
							"COND(k < n ∧ k = column, σ(k, x), O.zero) = field_ring(O).zero",
							By(offColumn, targetOperations))
						b.Show(
							"a product with zero is zero",
							By(
								entriesIn,
								zeroEntry,
								At(comm_ring.MulRightZeroOn.Read(targetRing), b.TermAs[B]("«evaluation»(row, k)"))))
					}),
				)
				selected := d.Have(
					"only the diagonal term of the row of V D survives",
					"matrix_product(field_ring(O), n, «evaluation», «imageDiagonal», row, column) = "+
						"«evaluation»(row, column) * «imageDiagonal»(column, column)",
					By(
						activeIndices,
						num_segment.FiniteBelowStrict.At(n),
						rightSummands,
						offDiagonal,
						matrix.MatrixProductDef.At(over, n, evaluation, diagonal, row, column),
						At(
							finite_sum.ModuleSumAtOneIndex.Read(targetAddition),
							indices,
							column,
							d.TermAs[Fun[Nat, B]]("λk:num. «evaluation»(row, k) * «imageDiagonal»(k, column)"))),
				)
				rightEntry := d.Have(
					"the entry of V D is σ(column, e(row)) σ(column, x)",
					"matrix_product(field_ring(O), n, «evaluation», «imageDiagonal», row, column) = "+
						"σ(column, e(row)) * σ(column, x)",
					By(inside, selected),
				)
				extension := d.Have(
					"σ(column) is an embedding extending u",
					"σ(column) ∈ separable_embeddings(L, O, T, u)",
					By(h, columnBound),
				)
				homomorphism := d.Have(
					"σ(column) is a ring homomorphism",
					"ring_homomorphism(field_ring(L), field_ring(O), σ(column))",
					BySets(extension, SeparableEmbeddingsDef.At(source, target, T, u)),
				)
				productIn := d.Have(
					"x e(row) lies in L",
					"x * e(row) ∈ L.carrier",
					By(
						h,
						At(basisIn, row),
						rowBound,
						sourceOperations,
						At(comm_ring.MulIn.Read(sourceRing), x, d.TermAs[A]("e(row)"))),
				)
				coordinates := d.Have(
					"column row of M holds the coordinates of x e(row)",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k ∈ {i:num | i < n}"},
						Conclusion: "«multiplicationMatrix»(k, row) = " +
							"module_basis_coordinates(restrict_ring(field_ring(L), T), " +
							"    regular_module(field_ring(L)), " +
							"    {e(k):A | k:num | k < n}, " +
							"    x * e(row), " +
							"    e(k))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						below := b.Assume()
						b.Show(
							"unfold the matrix of multiplication by x at the entry",
							Simp(Fwd(linear_determinant.ModuleBasisMatrixDef)),
							BySets(rowBound, below))
					}),
				)
				expanded := d.Have(
					"σ(column) is determined by its values on the basis",
					"σ(column, x * e(row)) = "+
						"module_sum(O.add, "+
						"    O.zero, "+
						"    {i:num | i < n}, "+
						"    λk:num. "+
						"        u(module_basis_coordinates(restrict_ring(field_ring(L), T), "+
						"                regular_module(field_ring(L)), "+
						"                {e(i):A | i:num | i < n}, "+
						"                x * e(row), "+
						"                e(k))) * "+
						"        σ(column, e(k)))",
					By(
						L,
						h,
						productIn,
						extension,
						EmbeddingBasisExpansion.At(
							source,
							target,
							T,
							u,
							d.TermAs[Fun[A, B]]("σ(column)"),
							n,
							e,
							d.TermAs[A]("x * e(row)"))),
				)
				termsAgree := d.Have(
					"its coefficients are the entries of row row of u(M)ᵀ",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k ∈ {i:num | i < n}"},
						Conclusion: "«transportedTranspose»(row, k) * σ(column, e(k)) = " +
							"u(module_basis_coordinates(restrict_ring(field_ring(L), T), " +
							"        regular_module(field_ring(L)), " +
							"        {e(i):A | i:num | i < n}, " +
							"        x * e(row), " +
							"        e(k))) * " +
							"σ(column, e(k))",
					},
					Derive(func(b *Argument) {
						k := b.FixAs[Nat]("k")
						below := b.Assume()
						b.Show(
							"read the coordinate as an entry of M",
							By(At(coordinates, k), below))
					}),
				)
				mappedExpansion := d.Have(
					"σ(column, x e(row)) is row row of u(M)ᵀ combined with the values σ(column, e(k))",
					"σ(column, L.mul(x, e(row))) = "+
						"module_sum(O.add, "+
						"    O.zero, "+
						"    {i:num | i < n}, "+
						"    λk:num. «transportedTranspose»(row, k) * σ(column, e(k)))",
					By(
						expanded,
						termsAgree,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[B]]("O.add"),
							a.TermAs[B]("O.zero"),
							indices,
							d.TermAs[Fun[Nat, B]]("λk:num. «transportedTranspose»(row, k) * σ(column, e(k))"),
							d.TermAs[Fun[Nat, B]](
								"λk:num. "+
									"    u(module_basis_coordinates(restrict_ring(field_ring(L), T), "+
									"            regular_module(field_ring(L)), "+
									"            {e(i):A | i:num | i < n}, "+
									"            x * e(row), "+
									"            e(k))) * "+
									"    σ(column, e(k))"))),
				)
				activeProducts := d.Have(
					"the terms of the row of u(M)ᵀ V read V inside the square",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k ∈ {i:num | i < n}"},
						Conclusion: "«transportedTranspose»(row, k) * «evaluation»(k, column) = " +
							"«transportedTranspose»(row, k) * σ(column, e(k))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						below := b.Assume()
						b.Show(
							"read the entry of V",
							BySets(columnBound, below))
					}),
				)
				leftEntry := d.Have(
					"the entry of u(M)ᵀ V is σ(column, x e(row))",
					"matrix_product(field_ring(O), n, «transportedTranspose», «evaluation», row, column) = "+
						"σ(column, L.mul(x, e(row)))",
					By(
						mappedExpansion,
						activeProducts,
						targetOperations,
						matrix.MatrixProductDef.At(over, n, transposed, evaluation, row, column),
						finite_sum.ModuleSumCongruence.At(
							add,
							zero,
							indices,
							d.TermAs[Fun[Nat, B]]("λk:num. «transportedTranspose»(row, k) * σ(column, e(k))"),
							d.TermAs[Fun[Nat, B]]("λk:num. «transportedTranspose»(row, k) * «evaluation»(k, column)"))),
				)
				mapProduct := d.Have(
					"σ(column) is multiplicative",
					"σ(column, L.mul(x, e(row))) = O.mul(σ(column, x), σ(column, e(row)))",
					By(
						h,
						rowBound,
						At(basisIn, row),
						sourceOperations,
						targetOperations,
						At(ring_homomorphism.MapMul.Read(homomorphism), x, d.TermAs[A]("e(row)"))),
				)
				valuesIn := d.Have(
					"σ(column, x) and σ(column, e(row)) lie in O",
					"σ(column, x) ∈ field_ring(O).carrier ∧ σ(column, e(row)) ∈ field_ring(O).carrier",
					By(
						h,
						rowBound,
						At(basisIn, row),
						sourceOperations,
						At(ring_homomorphism.MapIn.Read(homomorphism), x),
						At(ring_homomorphism.MapIn.Read(homomorphism), d.TermAs[A]("e(row)"))),
				)
				d.Show(
					"O is commutative",
					By(
						mapProduct,
						leftEntry,
						rightEntry,
						valuesIn,
						targetOperations,
						At(
							comm_ring.MulCommOn.Read(targetRing),
							d.TermAs[B]("σ(column, x)"),
							d.TermAs[B]("σ(column, e(row))"))),
				)
			}),
		)
		a.Show(
			"the two products agree inside the square and vanish outside it",
			Funext(),
			Derive(func(b *Argument) {
				row := b.FixAs[Nat]("row")
				column := b.FixAs[Nat]("column")
				b.Cases(b.TermAs[Bool]("row < n ∧ column < n"))
				b.When(
					"both indices are below n",
					func(c *Argument, inside Fact) {
						c.Show(
							"the entries inside the square agree",
							By(inside, At(activeEntry, row, column)))
					})
				b.Otherwise(
					"an index is at least n",
					func(c *Argument, outside Fact) {
						padded := c.Have(
							"the row or the column is past n",
							"n ≤ row ∨ n ≤ column",
							ByArith(outside))
						c.Show(
							"both entries are zero",
							By(padded, At(padding, row, column)))
					})
			}),
		)
	}),
})}
