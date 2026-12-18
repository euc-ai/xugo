// module_matrices.go — the matrix of an endomorphism in an indexed basis. Its entries are
// scalars; its trace, the sum of its diagonal coordinates, is the trace of the map; it turns
// composition into the matrix product, powers into matrix powers and differences into matrix
// differences; and restricting scalars along a ring map reads it through that map.

package local_field_extension

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedBasisTrace — in an indexed basis b of n vectors, the trace of a linear endomorphism f
// is the sum over i < n of the b(i)-coordinate of f(b(i)), each a scalar: the basis trace over
// the finite basis {b(i)}, read along the indices, b being one to one on them.
var IndexedBasisTrace = indexedBasisTraceThm{family.Add(registry.ProofEntry{
	Name: "IndexedBasisTrace",
	Key:  "prop_8e93de22cee48037",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀b:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, b)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "module_trace(R, M, f) = " +
			"module_sum(R.add, R.zero, {i:num | i < n}, λi:num. «diagonal»(b(i))) ∧ " +
			"(∀i:num. i < n ⇒ «diagonal»(b(i)) ∈ R.carrier)",
		Abbrev: Abbrev{
			{Name: "basisVectors", Text: "{b(i):B | i:num | i < n}"},
			{Name: "diagonal", Text: "λe:B. module_basis_coordinates(R, M, «basisVectors», f(e), e)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			b *Arrow[Nat, B],
			f *Arrow[B, B],
			rModule, basis, linear Fact,
		) {
			basisSet := a.TermAs[Set[B]]("«basisVectors»")
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			asImage := a.Have(
				"the basis vectors are the image of b on the indices below n",
				"«basisVectors» = image(b, {i:num | i < n})",
				BySets(),
			)
			finiteBasis := a.Have(
				"they form a finite basis of M, on whose indices b is one to one",
				"finite(«basisVectors») ∧ module_basis(R, M, «basisVectors») ∧ injective_on({i:num | i < n}, b)",
				By(basis, linear_independence.IndexedBasisImage.At(R, M, n, b)),
			)
			summable := a.Have(
				"the indices are finitely many and the scalars add as a commutative monoid",
				"finite({i:num | i < n}) ∧ comm_monoid_on(R.carrier, R.add, R.zero)",
				By(
					rModule,
					num_segment.FiniteBelowStrict.At(n),
					module.RingOn.At(R, M),
					comm_ring.AddMonoidOn.At(R)),
			)
			inBasis := a.Have(
				"each b(i) with i < n is a basis vector in M",
				"∀i:num. i < n ⇒ b(i) ∈ «basisVectors» ∧ b(i) ∈ M.carrier",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"b(i) is a member of its own image, and a basis vector lies in M",
						BySets(below, basis, linear_independence.IndexedBasisInCarrier.At(R, M, n, b, i)),
					)
				}),
			)
			coordinates := a.Have(
				"the diagonal coordinates are scalars",
				"∀i:num. i < n ⇒ «diagonal»(b(i)) ∈ R.carrier",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"f(b(i)) lies in M, and its coordinates in the basis are scalars",
						By(
							inBasis,
							below,
							finiteBasis,
							rModule,
							basis,
							linear,
							module_dimension.BasisCoordinatesSpec.At(R, M, basisSet, f.Apply(b.Apply(i))),
							module_homomorphism.ModuleHomomorphismDef.At(R, M, M, f)),
					)
				}),
			)
			coordinatesOnIndices := a.Have(
				"so they are scalars at every index of the segment",
				"∀i:num. i ∈ {i:num | i < n} ⇒ «diagonal»(b(i)) ∈ R.carrier",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					inSegment := c.Assume()
					c.Show(
						"an index of the segment is below n",
						BySets(coordinates, inSegment))
				}),
			)
			reindexed := a.Have(
				"summing over the basis vectors is summing over their indices",
				"module_sum(R.add, R.zero, «basisVectors», «diagonal») = "+
					"module_sum(R.add, R.zero, {i:num | i < n}, λi:num. «diagonal»(b(i)))",
				By(
					coordinates,
					coordinatesOnIndices,
					asImage,
					summable,
					finiteBasis,
					At(
						finite_sum.ModuleSumImage.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindD[Nat](), TypeBinder.BindE[B]()),
						a.TermAs[Set[A]]("R.carrier"),
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						indices,
						b,
						a.TermAs[Fun[B, A]]("«diagonal»"))),
			)
			a.Show(
				"the trace is the basis trace over {b(i)}, the sum of the diagonal coordinates",
				By(
					coordinates,
					coordinatesOnIndices,
					reindexed,
					finiteBasis,
					rModule,
					basis,
					linear,
					module_dimension.TraceFromBasis.At(R, M, basisSet, f),
					module_dimension.ModuleBasisTraceDef.At(R, M, basisSet, f)),
			)
		}),
})}

// BasisMatrixCompose — in an indexed basis the matrix of f ∘ g is the product of the matrices
// of f and g: the coordinates of f(g(e(j))) are those of g(e(j)) against the matrix of f.
var BasisMatrixCompose = basisMatrixComposeThm{family.Add(registry.ProofEntry{
	Name: "BasisMatrixCompose",
	Key:  "prop_5e283550c0460ba8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀f g:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"module_homomorphism(R, M, M, f)",
			"module_homomorphism(R, M, M, g)",
		},
		Conclusion: "module_basis_matrix(R, M, n, e, f ∘ g) = " +
			"matrix_product(R, n, module_basis_matrix(R, M, n, e, f), module_basis_matrix(R, M, n, e, g))",
		Abbrev: Abbrev{
			{Name: "basisVectors", Text: "{e(k):B | k:num | k < n}"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Arrow[Nat, B],
			f, g *Arrow[B, B],
			rModule, basis, fLinear, gLinear Fact,
		) {
			matrixF := a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, f)")
			matrixG := a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, g)")
			basisSet := a.TermAs[Set[B]]("«basisVectors»")
			matricesOver := a.Have(
				"R is commutative and both matrices have scalar entries",
				"comm_ring_on(R) ∧ "+
					"matrix_over(R, n, module_basis_matrix(R, M, n, e, f)) ∧ "+
					"matrix_over(R, n, module_basis_matrix(R, M, n, e, g))",
				By(
					rModule,
					basis,
					fLinear,
					gLinear,
					module.RingOn.At(R, M),
					linear_determinant.ModuleBasisMatrixOver.At(R, M, n, e, f),
					linear_determinant.ModuleBasisMatrixOver.At(R, M, n, e, g)),
			)
			productOver := a.Have(
				"so has their product",
				"matrix_over(R, "+
					"    n, "+
					"    matrix_product(R, n, module_basis_matrix(R, M, n, e, f), module_basis_matrix(R, M, n, e, g)))",
				By(matricesOver, At(matrix.MatrixProductOver.Inst[A](), R, n, matrixF, matrixG)),
			)
			finiteBasis := a.Have(
				"the basis vectors form a finite basis of M",
				"finite(«basisVectors») ∧ module_basis(R, M, «basisVectors»)",
				By(basis, linear_independence.IndexedBasisImage.At(R, M, n, e)),
			)
			a.Do(Funext())
			i := a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			a.Cases(a.TermAs[Bool]("i < n ∧ j < n"))
			a.When(
				"inside the n × n block the (i, j) entry of f ∘ g sums the "+
					"entries of f along row i against those of g down column j",
				func(b *Argument, inside Fact) {
					imageIn := b.Have(
						"g(e(j)) lies in M",
						"g(e(j)) ∈ M.carrier",
						By(
							inside,
							basis,
							gLinear,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								n,
								e),
							module_homomorphism.ModuleHomomorphismDef),
					)
					rowVector := b.Have(
						"e(i) is one of the basis vectors",
						"e(i) ∈ «basisVectors»",
						BySets(inside),
					)
					expansion := b.Have(
						"the e(i)-coordinate of f(g(e(j))) sums the coordinates of f(e(k)) against those of g(e(j))",
						"module_basis_coordinates(R, M, «basisVectors», f(g(e(j))), e(i)) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    {k:num | k < n}, "+
							"    λk:num. "+
							"        module_basis_coordinates(R, M, «basisVectors», f(e(k)), e(i)) * "+
							"        module_basis_coordinates(R, M, «basisVectors», g(e(j)), e(k)))",
						By(
							imageIn,
							rowVector,
							finiteBasis,
							inside,
							matricesOver,
							rModule,
							basis,
							fLinear,
							module_dimension.IndexedImageCoordinates.At(
								R, M, basisSet, n, e, f, g.Apply(e.Apply(j)), e.Apply(i))),
					)
					entries := b.Have(
						"which are the entries of the two matrices",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"k ∈ {k:num | k < n}",
							},
							Conclusion: "(λk:num. " +
								"    module_basis_matrix(R, M, n, e, f, i, k) * module_basis_matrix(R, M, n, e, g, k, j))(k) = " +
								"(λk:num. " +
								"    module_basis_coordinates(R, M, «basisVectors», f(e(k)), e(i)) * " +
								"    module_basis_coordinates(R, M, «basisVectors», g(e(j)), e(k)))(k)",
						},
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							inSegment := c.Assume()
							c.Show(
								"inside the block an entry of a basis matrix is a coordinate",
								BySets(
									inSegment,
									inside,
									linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, f, i, k),
									linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, g, k, j)),
							)
						}),
					)
					b.Show(
						"so the (i, j) entry of the matrix of f ∘ g is the (i, j) entry of the product",
						By(
							entries,
							expansion,
							inside,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
								b.TermAs[Op[A]]("R.add"),
								b.TermAs[A]("R.zero"),
								b.TermAs[Set[Nat]]("{k:num | k < n}"),
								b.TermAs[Fun[Nat, A]](
									"λk:num. module_basis_matrix(R, M, n, e, f, i, k) * module_basis_matrix(R, M, n, e, g, k, j)"),
								b.TermAs[Fun[Nat, A]](
									"λk:num. "+
										"    module_basis_coordinates(R, M, «basisVectors», f(e(k)), e(i)) * "+
										"    module_basis_coordinates(R, M, «basisVectors», g(e(j)), e(k))")),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, b.TermAs[Fun[B, B]]("f ∘ g"), i, j),
							functions.ComposeApply,
							At(matrix.MatrixProductDef.Inst[A](), R, n, matrixF, matrixG, i, j)),
					)
				})
			a.Otherwise(
				"outside the block both entries are zero",
				func(b *Argument, outside Fact) {
					b.Show(
						"the matrix of f ∘ g is zero there by definition, and the product is a matrix over R of size n",
						By(
							outside,
							matricesOver,
							productOver,
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, b.TermAs[Fun[B, B]]("f ∘ g"), i, j),
							At(
								matrix.MatrixOverEntries.Inst[A](),
								R,
								n,
								b.TermAs[Fun2[Nat, Nat, A]](
									"matrix_product(R, n, module_basis_matrix(R, M, n, e, f), module_basis_matrix(R, M, n, e, g))")),
							At(nat_order.NotLessThan, i, n),
							At(nat_order.NotLessThan, j, n)),
					)
				})
		}),
})}

// BasisMatrixPower — the k-th power of a linear endomorphism f under composition is linear, and
// its matrix in an indexed basis is the k-th power of the matrix of f: by induction on k, the
// identity having the identity matrix and each further factor f multiplying on the left.
var BasisMatrixPower = basisMatrixPowerThm{family.Add(registry.ProofEntry{
	Name: "BasisMatrixPower",
	Key:  "prop_da698d2ea37f74af",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀f:(B → B). ∀k:num.",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "module_homomorphism(R, M, M, monoid_pow(o, identity_map, f, k)) ∧ " +
			"module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k)) = " +
			"matrix_pow(R, n, module_basis_matrix(R, M, n, e, f), k)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Arrow[Nat, B],
			f *Arrow[B, B],
			rModule, basis, linear Fact,
		) {
			baseMatrix := a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, f)")
			a.Show(
				"by induction on k",
				ByInduction(
					peano.Induction,
					Case(
						"the zeroth power is the identity, linear with the identity matrix",
						By(
							rModule,
							basis,
							linear,
							comm_monoid.MonoidPowDef.Inst[Fun[B, B]](),
							At(matrix.MatrixPowerEquations.Inst[A](), R, n, baseMatrix),
							module_homomorphism.HomIdentity.At(R, M),
							linear_determinant.ModuleBasisMatrixAsChange.At(R, M, n, e, a.TermAs[Fun[B, B]]("identity_map")),
							linear_determinant.BasisChangeIdentity.At(R, M, n, e),
							functions.IdentityApply),
					),
					Case(
						"the next power composes on the left by f and multiplies its matrix on the left",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("k")
							previous := b.Assume()
							power := b.TermAs[Fun[B, B]]("monoid_pow(o, identity_map, f, k)")
							nextPower := b.Have(
								"the successor power puts f on the left of the current power",
								"monoid_pow(o, identity_map, f, suc(k)) = f ∘ monoid_pow(o, identity_map, f, k)",
								By(comm_monoid.MonoidPowDef.Inst[Fun[B, B]]()))
							composite := b.Have(
								"the composition of the two linear maps is linear",
								"module_homomorphism(R, M, M, f ∘ monoid_pow(o, identity_map, f, k))",
								By(linear, previous, module_homomorphism.HomCompose.At(R, M, M, M, power, f)))
							composition := b.Have(
								"the matrix of that composition is the product of the two matrices",
								"module_basis_matrix(R, M, n, e, f ∘ monoid_pow(o, identity_map, f, k)) = "+
									"matrix_product(R, "+
									"    n, "+
									"    module_basis_matrix(R, M, n, e, f), "+
									"    module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k)))",
								By(
									rModule,
									basis,
									linear,
									previous,
									At(
										b.Ctx().AtTypeVars(BasisMatrixCompose, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
										R,
										M,
										n,
										e,
										f,
										power)))
							nextMatrix := b.Have(
								"the successor matrix power multiplies by the base matrix on the left",
								"matrix_pow(R, n, module_basis_matrix(R, M, n, e, f), suc(k)) = "+
									"matrix_product(R, "+
									"    n, "+
									"    module_basis_matrix(R, M, n, e, f), "+
									"    matrix_pow(R, n, module_basis_matrix(R, M, n, e, f), k))",
								By(At(matrix.MatrixPowerEquations, R, n, baseMatrix)))
							b.Show(
								"the two successor laws agree by the induction hypothesis",
								By(previous, nextPower, composite, composition, nextMatrix))
						}),
					),
				),
			)
		}),
})}

// PowerTraceMatrix — the trace of the k-th power of a linear endomorphism f is the trace of the
// k-th power of its matrix in an indexed basis: both are the sum of the diagonal coordinates of
// the power, whose matrix is the matrix power.
var PowerTraceMatrix = powerTraceMatrixThm{family.Add(registry.ProofEntry{
	Name: "PowerTraceMatrix",
	Key:  "prop_35cbdfe07bf29852",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n k:num. ∀e:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "module_trace(R, M, monoid_pow(o, identity_map, f, k)) = " +
			"matrix_trace(R, n, matrix_pow(R, n, module_basis_matrix(R, M, n, e, f), k))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n, k *Expr[Nat],
			e *Arrow[Nat, B],
			f *Arrow[B, B],
			rModule, basis, linear Fact,
		) {
			power := a.TermAs[Fun[B, B]]("monoid_pow(o, identity_map, f, k)")
			powerMatrix := a.Have(
				"the k-th power is linear, with the k-th power of the matrix of f as its matrix",
				"module_homomorphism(R, M, M, monoid_pow(o, identity_map, f, k)) ∧ "+
					"module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k)) = "+
					"matrix_pow(R, n, module_basis_matrix(R, M, n, e, f), k)",
				By(
					rModule,
					basis,
					linear,
					At(
						a.Ctx().AtTypeVars(BasisMatrixPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						n,
						e,
						f,
						k)),
			)
			diagonal := a.Have(
				"the diagonal entries of its matrix are its diagonal coordinates",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ {i:num | i < n}",
					},
					Conclusion: "(λi:num. module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k), i, i))( " +
						"    i) = " +
						"(λi:num. " +
						"    module_basis_coordinates(R, " +
						"        M, " +
						"        {e(p):B | p:num | p < n}, " +
						"        monoid_pow(o, identity_map, f, k, e(i)), " +
						"        e(i)))(i)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					inSegment := b.Assume()
					b.Show(
						"inside the block an entry of a basis matrix is a coordinate",
						BySets(inSegment, linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, power, i, i)),
					)
				}),
			)
			a.Show(
				"the trace of the power sums its diagonal coordinates, which is the trace of its matrix",
				By(
					diagonal,
					rModule,
					basis,
					powerMatrix,
					At(
						a.Ctx().AtTypeVars(IndexedBasisTrace, TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						n,
						e,
						power),
					At(
						matrix.MatrixTraceDef.Inst[A](),
						R,
						n,
						a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k))")),
					At(
						finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						a.TermAs[Fun[Nat, A]](
							"λi:num. module_basis_matrix(R, M, n, e, monoid_pow(o, identity_map, f, k), i, i)"),
						a.TermAs[Fun[Nat, A]](
							"λi:num. "+
								"    module_basis_coordinates(R, "+
								"        M, "+
								"        {e(p):B | p:num | p < n}, "+
								"        monoid_pow(o, identity_map, f, k, e(i)), "+
								"        e(i))"))),
			)
		}),
})}

// BasisMatrixDifference — in an indexed basis the matrix of f − g is the difference of the
// matrices of f and g: each coordinate is linear, so it takes f(e(j)) − g(e(j)) to the
// difference of the coordinates, and outside the n × n block both sides are zero.
var BasisMatrixDifference = basisMatrixDifferenceThm{family.Add(registry.ProofEntry{
	Name: "BasisMatrixDifference",
	Key:  "prop_8a4cde04970bb600",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀f g:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"module_homomorphism(R, M, M, f)",
			"module_homomorphism(R, M, M, g)",
		},
		Conclusion: "module_basis_matrix(R, M, n, e, λu:B. f(u) + -g(u)) = " +
			"matrix_sub(R, module_basis_matrix(R, M, n, e, f), module_basis_matrix(R, M, n, e, g))",
		Abbrev: Abbrev{
			{Name: "basisVectors", Text: "{e(k):B | k:num | k < n}"},
			{Name: "rowCoordinate", Text: "λi:num. λw:B. " +
				"    module_basis_coordinates(R, M, «basisVectors», w, e(i))"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Arrow[Nat, B],
			f, g *Arrow[B, B],
			rModule, basis, fLinear, gLinear Fact,
		) {
			matrixF := a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, f)")
			matrixG := a.TermAs[Fun2[Nat, Nat, A]]("module_basis_matrix(R, M, n, e, g)")
			difference := a.TermAs[Fun[B, B]]("λu:B. f(u) + -g(u)")
			a.Do(Funext())
			i := a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			a.Cases(a.TermAs[Bool]("i < n ∧ j < n"))
			a.When(
				"inside the n × n block the e(i)-coordinate takes the difference "+
					"f(e(j)) − g(e(j)) to the difference of the coordinates",
				func(b *Argument, inside Fact) {
					coordinate := b.TermAs[Fun[B, A]](
						"«rowCoordinate»(i)")
					imagesIn := b.Have(
						"f(e(j)) and g(e(j)) lie in M",
						"f(e(j)) ∈ M.carrier ∧ g(e(j)) ∈ M.carrier",
						By(
							inside,
							basis,
							fLinear,
							gLinear,
							At(
								linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
								R,
								M,
								n,
								e),
							module_homomorphism.HomIn.At(R, M, M, f, e.Apply(j)),
							module_homomorphism.HomIn.At(R, M, M, g, e.Apply(j))),
					)
					rowVector := b.Have(
						"e(i) is one of the basis vectors",
						"e(i) ∈ «basisVectors»",
						BySets(inside),
					)
					coordinateLinear := b.Have(
						"the e(i)-coordinate is a linear map from M to R",
						"module_homomorphism(R, M, regular_module(R), «rowCoordinate»(i))",
						By(
							rowVector,
							inside,
							imagesIn,
							rModule,
							basis,
							linear_independence.IndexedBasisImage.At(R, M, n, e),
							module_dimension.BasisCoordinateLinear.At(
								R, M, b.TermAs[Set[B]]("«basisVectors»"), e.Apply(i))),
					)
					negatedIn := b.Have(
						"−g(e(j)) lies in M",
						"-g(e(j)) ∈ M.carrier",
						By(
							imagesIn,
							rModule,
							module.AddGroupOn.At(R, M),
							At(module_record.ModuleAdditiveGroupFields.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), M),
							At(group.InvIn.Inst[B](), b.Term("module_additive_group(M)"), g.Apply(e.Apply(j)))),
					)
					coordinateOfDifference := b.Have(
						"the coordinate of f(e(j)) − g(e(j)) is the difference of the two coordinates, both scalars",
						"«rowCoordinate»(i, M.add(f(e(j)), M.neg(g(e(j))))) = "+
							"regular_module(R).add(«rowCoordinate»(i, f(e(j))), "+
							"    regular_module(R).neg(«rowCoordinate»(i, g(e(j))))) ∧ "+
							"«rowCoordinate»(i, f(e(j))) ∈ regular_module(R).carrier ∧ "+
							"«rowCoordinate»(i, g(e(j))) ∈ regular_module(R).carrier",
						By(
							negatedIn,
							imagesIn,
							coordinateLinear,
							At(
								module_homomorphism.HomAdd.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A]()),
								R,
								M,
								b.Term("regular_module(R)"),
								coordinate,
								f.Apply(e.Apply(j)),
								b.TermAs[B]("-g(e(j))")),
							At(
								module_homomorphism.HomNeg.Inst(
									TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A]()),
								R,
								M,
								b.Term("regular_module(R)"),
								coordinate,
								g.Apply(e.Apply(j))),
							At(
								module_homomorphism.HomIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A]()),
								R,
								M,
								b.Term("regular_module(R)"),
								coordinate,
								f.Apply(e.Apply(j))),
							At(
								module_homomorphism.HomIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[A]()),
								R,
								M,
								b.Term("regular_module(R)"),
								coordinate,
								g.Apply(e.Apply(j)))),
					)
					b.Show(
						"which is the (i, j) entry of the difference of the matrices",
						By(
							inside,
							coordinateOfDifference,
							rModule,
							module.RingOn.At(R, M),
							comm_ring.SubAddNegOn.At(
								R,
								b.TermAs[A]("«rowCoordinate»(i, f(e(j)))"),
								b.TermAs[A]("«rowCoordinate»(i, g(e(j)))")),
							At(matrix.MatrixSubDef.Inst[A](), R, matrixF, matrixG, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, f, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, g, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, difference, i, j),
							At(module_record.RegularModuleDef.Inst[A](), R),
							module_record.ModAddDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							module_record.ModNegDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
							module_record.ModCarrierDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]())),
					)
				})
			a.Otherwise(
				"outside the block every entry is zero, and zero minus zero is zero",
				func(b *Argument, outside Fact) {
					b.Show(
						"the three matrices vanish there by definition",
						By(
							outside,
							rModule,
							module.RingOn.At(R, M),
							comm_ring.ZeroIn.At(R),
							comm_ring.SubEqZeroIffOn.At(R, b.TermAs[A]("R.zero"), b.TermAs[A]("R.zero")),
							At(matrix.MatrixSubDef.Inst[A](), R, matrixF, matrixG, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, f, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, g, i, j),
							linear_determinant.ModuleBasisMatrixDef.At(R, M, n, e, difference, i, j)),
					)
				})
		}),
})}

// PowerTraceInCarrier — on a finite-dimensional module the k-th power of a linear endomorphism
// f is linear and its trace is a scalar: in an indexed basis it is the basis trace of the power,
// whose matrix is the k-th power of the matrix of f.
var PowerTraceInCarrier = powerTraceInCarrierThm{family.Add(registry.ProofEntry{
	Name: "PowerTraceInCarrier",
	Key:  "prop_462debad7d39a104",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀f:(B → B). ∀k:num.",
		Hypotheses: []string{
			"module_on(R, M)",
			"finite_dimensional(R, M)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "module_homomorphism(R, M, M, monoid_pow(o, identity_map, f, k)) ∧ " +
			"module_trace(R, M, monoid_pow(o, identity_map, f, k)) ∈ R.carrier",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			f *Arrow[B, B],
			k *Expr[Nat],
			rModule, finiteDimensional, linear Fact,
		) {
			n, e, basis := a.Obtain2(
				"M has an indexed basis e of some length n",
				"∃n:num. ∃e:(num → B). indexed_module_basis(R, M, n, e)",
				By(
					Normalized,
					finiteDimensional,
					module_dimension.FiniteDimensionalDef.At(R, M),
					At(
						linear_independence.FiniteBasisIndexed.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M)),
				Named("n", "e"),
			)
			power := a.TermAs[Fun[B, B]]("monoid_pow(o, identity_map, f, k)")
			basisSet := a.TermAs[Set[B]]("{e(i):B | i:num | i < n}")
			a.Show(
				"the power is linear, and its trace, the basis trace over {e(i)}, is a scalar",
				By(
					rModule,
					linear,
					basis,
					At(
						a.Ctx().AtTypeVars(BasisMatrixPower, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, M, n, e, f),
					At(
						linear_independence.IndexedBasisImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						R,
						M,
						n,
						e),
					module_dimension.TraceFromBasis.At(R, M, basisSet, power),
					module_dimension.BasisTraceInCarrier.At(R, M, basisSet, power)),
			)
		}),
})}

// BasisMatrixScalarRestriction — let f : R → T be a ring map and N a T-module that is a module over
// R through f and over the image of f, with one indexed basis b over both. The matrix of an
// R-linear h over the image of f is the matrix over R read through f: inside the n × n block each
// entry is a coordinate, which restriction of scalars reads through f, and outside it both are
// zero, f keeping zero.
var BasisMatrixScalarRestriction = basisMatrixScalarRestrictionThm{family.Add(registry.ProofEntry{
	Name: "BasisMatrixScalarRestriction",
	Key:  "prop_977740a429116228",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀T:ring_ops(C). " +
			"∀f:(A → C). " +
			"∀N:module_ops(C, B). " +
			"∀n:num. " +
			"∀b:(num → B). " +
			"∀h:(B → B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(R, scalar_restriction(f, N))",
			"module_on(restrict_ring(T, image(f, R.carrier)), N)",
			"indexed_module_basis(R, scalar_restriction(f, N), n, b)",
			"indexed_module_basis(restrict_ring(T, image(f, R.carrier)), N, n, b)",
			"module_homomorphism(R, scalar_restriction(f, N), scalar_restriction(f, N), h)",
		},
		Conclusion: "module_basis_matrix(restrict_ring(T, image(f, R.carrier)), N, n, b, h) = " +
			"λi:num. λj:num. f(module_basis_matrix(R, scalar_restriction(f, N), n, b, h, i, j))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			N *Expr[ModuleOps[C, B]],
			n *Expr[Nat],
			b *Arrow[Nat, B],
			h *Arrow[B, B],
			ringMap, restrictedModule, imageModule, restrictedBasis, imageBasis, linear Fact,
		) {
			restricted := a.TermAs[ModuleOps[A, B]]("scalar_restriction(f, N)")
			imageRing := a.TermAs[RingOps[C]]("restrict_ring(T, image(f, R.carrier))")
			basisSet := a.TermAs[Set[B]]("{b(i):B | i:num | i < n}")
			restrictionParts := a.Have(
				"restriction of scalars keeps the vectors, and the image ring keeps the zero of T",
				"scalar_restriction(f, N).carrier = N.carrier ∧ "+
					"restrict_ring(T, image(f, R.carrier)).zero = T.zero",
				By(
					At(
						module_record.ScalarRestrictionDef.Inst(
							TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
						f,
						N),
					module_record.ModCarrierDef,
					At(module_record.RestrictRingDef.Inst[C](), T, a.TermAs[Set[C]]("image(f, R.carrier)")),
					module_record.RingZeroDef),
			)
			zeroKept := a.Have(
				"f takes the zero of R to the zero of the image ring",
				"f(R.zero) = restrict_ring(T, image(f, R.carrier)).zero",
				By(restrictionParts, ringMap, ring_homomorphism.MapZero.At(R, T, f)),
			)
			finiteBases := a.Have(
				"the basis vectors form a finite basis over R and over the image of f",
				"finite({b(i):B | i:num | i < n}) ∧ "+
					"module_basis(R, scalar_restriction(f, N), {b(i):B | i:num | i < n}) ∧ "+
					"module_basis(restrict_ring(T, image(f, R.carrier)), N, {b(i):B | i:num | i < n})",
				By(
					restrictedBasis,
					imageBasis,
					linear_independence.IndexedBasisImage.At(R, restricted, n, b),
					linear_independence.IndexedBasisImage.At(imageRing, N, n, b)),
			)
			a.Do(Funext())
			a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			a.Cases(a.TermAs[Bool]("i < n ∧ j < n"))
			a.When(
				"inside the n × n block the entry is the b(i)-coordinate "+
					"of h(b(j)), which restriction of scalars reads through f",
				func(c *Argument, inside Fact) {
					c.Do(Simp(Fwd(linear_determinant.ModuleBasisMatrixDef), Fwd(inside)))
					imageIn := c.Have(
						"h(b(j)) lies in N",
						"h(b(j)) ∈ N.carrier",
						By(
							inside,
							restrictionParts,
							restrictedBasis,
							linear,
							linear_independence.IndexedBasisInCarrier.At(R, restricted, n, b, j),
							module_homomorphism.ModuleHomomorphismDef.At(R, restricted, restricted, h)),
					)
					c.Show(
						"restriction of scalars reads the coordinates through f",
						By(
							imageIn,
							finiteBases,
							ringMap,
							restrictedModule,
							imageModule,
							At(
								c.Ctx().AtTypeVars(
									ScalarRestrictionCoordinates,
									TypeBinder.BindA[A](),
									TypeBinder.BindB[B](),
									TypeBinder.BindC[C]()),
								R,
								T,
								f,
								N,
								basisSet,
								h.Apply(b.Apply(j)))),
					)
				})
			a.Otherwise(
				"outside the block both entries are zero, which f keeps",
				func(c *Argument, outside Fact) {
					c.Do(Simp(Fwd(linear_determinant.ModuleBasisMatrixDef), Fwd(outside)))
					c.Show(
						"f takes zero to zero",
						By(zeroKept))
				})
		}),
})}
