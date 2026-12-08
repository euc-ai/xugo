package linear_determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// BasisChangeCompose — changing coordinates from a basis e of M to a basis
// g of a submodule S, and from g to vectors f of S, composes to the change
// from e to f: inside the square the coordinate at e(i) is a linear
// functional on S, which expands f(j) along the basis g weighted by the
// g-coordinates of f(j), and its values at the g(k) and those weights are
// the entries of the two matrices; outside it every product has a zero
// factor, and the change from e to f is the zero padding.
var BasisChangeCompose = basisChangeComposeThm{family.Add(registry.ProofEntry{
	Name: "BasisChangeCompose",
	Key:  "prop_4add41e3216239bb",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀S:set(B). ∀n:num. ∀e g f:(num → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"submodule(R, M, S)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, restrict_module(M, S), n, g)",
			"∀j:num. j < n ⇒ f(j) ∈ S",
		},
		Conclusion: "matrix_product(R, " +
			"    n, " +
			"    basis_change_matrix(R, M, n, e, g), " +
			"    basis_change_matrix(R, restrict_module(M, S), n, g, f)) = " +
			"basis_change_matrix(R, M, n, e, f)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		S *Expr[Set[B]],
		n *Expr[Nat],
		e, g, f *Arrow[Nat, B],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"module_on(R, M)",
			"submodule(R, M, S)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, restrict_module(M, S), n, g)",
			"∀j:num. j < n ⇒ f(j) ∈ S")
		onM, sub, eIndexed, gIndexed, fIn := parts[0], parts[1], parts[2], parts[3], parts[4]
		W, wDef := a.LetAs[ModuleOps[A, B]]("W", "restrict_module(M, S)")
		I, iDef := a.LetAs[Set[Nat]]("I", "{i:num | i < n}")
		E, eDef := a.LetAs[Set[B]]("E", "{e(i):B | i:num | i < n}")
		G, gDef := a.LetAs[Set[B]]("G", "{g(i):B | i:num | i < n}")
		P, pDef := a.LetAs[Fun2[Nat, Nat, A]]("P", "basis_change_matrix(R, M, n, e, g)")
		Q, qDef := a.LetAs[Fun2[Nat, Nat, A]]("Q", "basis_change_matrix(R, W, n, g, f)")
		bDef := a.Let("Bmat", a.TermAs[Fun2[Nat, Nat, A]]("basis_change_matrix(R, M, n, e, f)"))
		ops := a.Have(
			"restriction keeps the module operations",
			"W.add = M.add ∧ W.zero = M.zero ∧ W.smul = M.smul ∧ W.carrier = S",
			Simp(
				Fwd(wDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModAddDef),
				Fwd(module_record.ModZeroDef),
				Fwd(module_record.ModSmulDef),
				Fwd(module_record.ModCarrierDef)),
			Basic())
		structure := a.Have(
			"the restriction is a module over the same commutative ring",
			"module_on(R, W) ∧ S ⊆ M.carrier ∧ comm_ring_on(R)",
			By(
				Normalized,
				wDef,
				onM,
				sub,
				submodule.SubmoduleModuleOn,
				submodule.SubmoduleSubset,
				module.RingOn))
		bases := a.Have(
			"the indexed images are bases",
			"injective_on(I, e) ∧ module_basis(R, M, E) ∧ injective_on(I, g) ∧ module_basis(R, W, G)",
			By(
				iDef,
				eDef,
				gDef,
				eIndexed,
				gIndexed,
				linear_independence.IndexedModuleBasisDef.At(R, M, n, e),
				linear_independence.IndexedModuleBasisDef.At(R, W, n, g)))
		images := a.Have(
			"the basis sets are the indexed images",
			"E = image(e, I) ∧ G = image(g, I)",
			BySets(iDef, eDef, gDef))
		finite := a.Have(
			"all indexing sets are finite",
			"finite(I) ∧ finite(E) ∧ finite(G)",
			By(
				iDef,
				images,
				num_segment.FiniteBelowStrict.At(n),
				finite_set.FiniteImage.At(e, I),
				finite_set.FiniteImage.At(g, I)))
		carrier := a.Have(
			"basis sets lie in their module carriers",
			"E ⊆ M.carrier ∧ G ⊆ W.carrier",
			By(
				bases,
				linear_independence.ModuleBasisDef.At(R, M, E),
				linear_independence.ModuleBasisDef.At(R, W, G),
				linear_independence.IndependentInCarrier.At(R, M, E),
				linear_independence.IndependentInCarrier.At(R, W, G)))
		points := a.Have(
			"the indexed vectors lie in their required carriers",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < n",
				},
				Conclusion: "e(i) ∈ E ∧ " +
					"e(i) ∈ M.carrier ∧ " +
					"g(i) ∈ G ∧ " +
					"g(i) ∈ W.carrier ∧ " +
					"g(i) ∈ M.carrier ∧ " +
					"f(i) ∈ W.carrier ∧ " +
					"f(i) ∈ M.carrier",
			},
			BySets(Normalized, eDef, gDef, carrier, ops, structure, fIn))
		entries := a.Have(
			"each matrix entry is the relevant basis coordinate",
			"∀i j:num. "+
				"    P(i, j) = COND(i < n ∧ j < n, module_basis_coordinates(R, M, E, g(j), e(i)), R.zero) ∧ "+
				"    Q(i, j) = COND(i < n ∧ j < n, module_basis_coordinates(R, W, G, f(j), g(i)), R.zero) ∧ "+
				"    Bmat(i, j) = COND(i < n ∧ j < n, module_basis_coordinates(R, M, E, f(j), e(i)), R.zero)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Show(
					"read the three coordinate matrices",
					By(
						pDef,
						qDef,
						bDef,
						eDef,
						gDef,
						BasisChangeMatrixDef.At(R, M, n, e, g, i, j),
						BasisChangeMatrixDef.At(R, W, n, g, f, i, j),
						BasisChangeMatrixDef.At(R, M, n, e, f, i, j)))
			}))
		regular := a.TermAs[ModuleOps[A, A]]("regular_module(R)")
		scalarEntries := a.Have(
			"finite-square entries are scalars",
			"∀i j:num. i < n ∧ j < n ⇒ P(i, j) ∈ R.carrier ∧ Q(i, j) ∈ R.carrier",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Show(
					"basis coordinate coefficients are scalars",
					By(
						Normalized,
						inside,
						onM,
						structure,
						finite,
						bases,
						points.At(i),
						points.At(j),
						entries.At(i, j),
						module_dimension.BasisCoordinatesSpec.At(R, M, E, g.Apply(j)),
						module_dimension.BasisCoordinatesSpec.At(R, W, G, f.Apply(j))))
			}))
		padding := a.Have(
			"all three matrices vanish outside the finite square",
			"∀i j:num. ¬(i < n ∧ j < n) ⇒ P(i, j) = R.zero ∧ Q(i, j) = R.zero ∧ Bmat(i, j) = R.zero",
			By(Normalized, entries))
		pointwise := a.Have(
			"matrix multiplication composes the coordinate changes",
			"∀i j:num. matrix_product(R, n, P, Q, i, j) = Bmat(i, j)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("i < n ∧ j < n"))
				b.When(
					"inside the finite square",
					func(c *Argument, inside Fact) {
						h, hDef := c.LetAs[Fun[B, A]]("h", "λv:B. module_basis_coordinates(R, M, E, v, e(i))")
						linear := c.Have(
							"the ambient e coordinate is linear",
							"module_homomorphism(R, M, regular_module(R), h)",
							By(
								hDef,
								onM,
								finite,
								bases,
								inside,
								points.At(i),
								module_dimension.BasisCoordinateLinear.At(R, M, E, e.Apply(i))))
						restricted := c.Have(
							"restrict the coordinate map to W",
							"module_homomorphism(R, W, regular_module(R), h)",
							By(Normalized, wDef, linear, sub, module_homomorphism.HomRestrictSource.At(R, M, regular, h, S)))
						expanded := c.Have(
							"the linear functional h expands f(j) along the basis g of W",
							"h(f(j)) = "+
								"module_sum(R.add, R.zero, I, λk:num. h(g(k)) * module_basis_coordinates(R, W, G, f(j), g(k)))",
							By(
								iDef,
								gDef,
								wDef,
								structure,
								gIndexed,
								inside,
								points.At(j),
								restricted,
								module_dimension.IndexedFunctionalExpansion.At(R, W, n, g, f.Apply(j), h)))
						products := c.Have(
							"each summand is a product of the two matrices' entries",
							"∀k:num. k ∈ I ⇒ h(g(k)) * module_basis_coordinates(R, W, G, f(j), g(k)) = P(i, k) * Q(k, j)",
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								inI := d.Assume()
								below := d.Have(
									"the summation index lies below n",
									"k < n",
									BySets(iDef, inI))
								d.Show(
									"the two factors are the entries P(i, k) and Q(k, j)",
									By(hDef, below, inside, entries.At(i, k), entries.At(k, j)))
							}))
						product := c.Have(
							"the scalar sum is the matrix product",
							"matrix_product(R, n, P, Q, i, j) = h(f(j))",
							By(
								expanded,
								products,
								finite_sum.ModuleSumCongruence.At(
									c.TermAs[Op[A]]("R.add"),
									c.TermAs[A]("R.zero"),
									I,
									c.TermAs[Fun[Nat, A]]("λk:num. h(g(k)) * module_basis_coordinates(R, W, G, f(j), g(k))"),
									c.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)")),
								iDef,
								matrix.MatrixProductDef.At(R, n, P, Q, i, j)))
						entry := c.Have(
							"the ambient coordinate of f(j) is the direct entry",
							"h(f(j)) = Bmat(i, j)",
							By(Normalized, hDef, inside, entries.At(i, j)))
						c.Show(
							"the product equals the direct coordinate change",
							By(Normalized, product, entry))
					})
				b.Otherwise(
					"outside the finite square",
					func(c *Argument, outside Fact) {
						ring := c.Have(
							"the scalar ring is commutative",
							"comm_ring_on(R)",
							By(structure))
						zeroTerms := c.Have(
							"each product has a zero factor",
							"∀k:num. k ∈ I ⇒ P(i, k) * Q(k, j) = R.zero",
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								d.Assume()
								factors := d.Have(
									"at least one factor is padded zero",
									"P(i, k) ∈ R.carrier ∧ Q(k, j) ∈ R.carrier ∧ (P(i, k) = R.zero ∨ Q(k, j) = R.zero)",
									BySets(
										Normalized,
										comm_ring.ZeroIn.Read(ring),
										outside,
										scalarEntries.At(i, k),
										scalarEntries.At(k, j),
										padding.At(i, k),
										padding.At(k, j)))
								d.Show(
									"multiplication by zero vanishes",
									By(
										Normalized,
										factors,
										comm_ring.MulLeftZeroOn.Read(ring).AsFact().At(d.TermAs[A]("Q(k, j)")),
										comm_ring.MulRightZeroOn.Read(ring).AsFact().At(d.TermAs[A]("P(i, k)"))))
							}))
						zeroSum := c.Have(
							"the product sum is zero",
							"module_sum(R.add, R.zero, I, λk:num. P(i, k) * Q(k, j)) = R.zero",
							By(
								finite,
								zeroTerms,
								finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)).At(
									I, c.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)"))))
						c.Show(
							"the product has the same zero padding",
							By(zeroSum, iDef, outside, padding.At(i, j), matrix.MatrixProductDef.At(R, n, P, Q, i, j)))
					})
			}))
		a.Show(
			"the matrices agree at every pair of indices",
			By(Normalized, pointwise))
	}),
})}

// BasisChangeIdentity — the change of coordinates from an indexed basis to
// itself is the identity matrix: the coordinates of a basis vector are its
// Kronecker delta, and injective indexing turns the delta on vectors into
// the delta on indices.
var BasisChangeIdentity = basisChangeIdentityThm{family.Add(registry.ProofEntry{
	Name: "BasisChangeIdentity",
	Key:  "prop_ba647632eaca05d3",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
		},
		Conclusion: "basis_change_matrix(R, M, n, e, e) = matrix_identity(R, n)",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		n *Expr[Nat],
		e *Vec[B, DimN],
		given Fact,
	) {
		a.Do(Funext())
		a.FixAs[Nat]("i")
		a.FixAs[Nat]("j")
		a.Do(Simp(Fwd(BasisChangeMatrixDef), Fwd(matrix.MatrixIdentityDef)))
		a.Cases(a.Term("i < n ∧ j < n"))
		a.When(
			"the active entries are the coordinate delta",
			func(b *Argument, active Fact) {
				E := b.TermAs[Set[B]]("{e(k):B | k:num | k < n}")
				basisVectors := b.Have(
					"e(i) and e(j) are basis vectors",
					"e(i) ∈ {e(k):B | k:num | k < n} ∧ e(j) ∈ {e(k):B | k:num | k < n}",
					BySets(active))
				delta := b.Have(
					"a basis vector has the corresponding delta coordinates",
					"module_basis_coordinates(R, M, {e(k):B | k:num | k < n}, e(j), e(i)) = "+
						"COND(e(i) = e(j), R.one, R.zero)",
					By(
						active,
						given,
						basisVectors,
						linear_independence.IndexedBasisImage.At(R, M, n, e),
						module_dimension.BasisCoordinateDelta.At(R, M, E, b.TermAs[B]("e(j)"))))
				injective := b.Have(
					"equal indexed basis vectors have equal indices",
					"e(i) = e(j) ⇔ i = j",
					BySets(
						active,
						given,
						linear_independence.IndexedModuleBasisDef.At(R, M, n, e),
						functions.InjectiveOnDef.At(b.TermAs[Set[Nat]]("{i:num | i < n}"), e)))
				b.Show(
					"the delta is the identity matrix entry",
					By(delta, injective, active))
			})
		a.Otherwise(
			"outside the active square both entries are zero",
			func(b *Argument, outside Fact) {
				b.Show(
					"the zero padding agrees",
					By(Normalized, outside))
			})
	}),
})}

// BasisChangeMatrixOver — the matrix of coordinates of vectors h of M in an
// indexed basis e is a matrix over R: past the n × n square it is the zero
// padding, and inside it an entry is a coordinate of h(j) at a basis
// vector, a scalar.
var BasisChangeMatrixOver = basisChangeMatrixOverThm{family.Add(registry.ProofEntry{
	Name: "BasisChangeMatrixOver",
	Key:  "prop_5d8e183867578026",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e h:(num → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"∀j:num. j < n ⇒ h(j) ∈ M.carrier",
		},
		Conclusion: "matrix_over(R, n, basis_change_matrix(R, M, n, e, h))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		n *Expr[Nat],
		e, h *Vec[B, DimN],
		given Fact,
	) {
		a.Do(Simp(
			Fwd(matrix.MatrixOverDef),
			Fwd(matrix.MatrixDef),
			Fwd(vec_space.VecDef),
			Fwd(vec_space.VecZeroDef),
			Fwd(BasisChangeMatrixDef),
			Rev(nat_order.NotLessThan)), SplitConj(
			Case(
				"the coordinate matrix is zero beyond its row and column bounds",
				By(given)),
			Case(
				"each active entry is a scalar coordinate",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					active := b.Assume()
					basisVector := b.Have(
						"e(i) is one of the basis vectors",
						"e(i) ∈ {e(k):B | k:num | k < n}",
						BySets(active))
					b.Show(
						"the coordinate of h(j) at e(i) belongs to R",
						By(
							active,
							given,
							basisVector,
							linear_independence.IndexedBasisImage.At(R, M, n, e),
							module_dimension.BasisCoordinatesSpec.At(
								R, M, b.TermAs[Set[B]]("{e(k):B | k:num | k < n}"), b.TermAs[B]("h(j)"))))
				}))))
	}),
})}

// BasisChangeInverse — the coordinate changes between two indexed bases e
// and h of M, there and back, are inverse matrices over R: M is a submodule
// of itself, so changing from e to h and back composes to the change from e
// to itself (BasisChangeCompose), which is the identity matrix
// (BasisChangeIdentity), and each change is a matrix over R
// (BasisChangeMatrixOver).
var BasisChangeInverse = basisChangeInverseThm{family.Add(registry.ProofEntry{
	Name: "BasisChangeInverse",
	Key:  "prop_34c3fd1018611682",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e h:(num → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, M, n, h)",
		},
		Conclusion: "matrix_product(R, " +
			"    n, " +
			"    basis_change_matrix(R, M, n, e, h), " +
			"    basis_change_matrix(R, M, n, h, e)) = " +
			"matrix_identity(R, n) ∧ " +
			"matrix_over(R, n, basis_change_matrix(R, M, n, e, h)) ∧ " +
			"matrix_over(R, n, basis_change_matrix(R, M, n, h, e))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		n *Expr[Nat],
		e, h *Vec[B, DimN],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"M is a module over R",
			"e is an indexed basis of M",
			"h is an indexed basis of M")
		onM, eBasis, hBasis := parts[0], parts[1], parts[2]
		whole := a.Have(
			"M's carrier is a submodule of M, and M restricted to its carrier is M",
			"submodule(R, M, M.carrier) ∧ restrict_module(M, M.carrier) = M",
			By(submodule.CarrierSubmodule.Read(onM), module_record.RestrictModuleCarrier.At(M)))
		inM := a.Have(
			"the e and h vectors lie in M",
			"(∀j:num. j < n ⇒ e(j) ∈ M.carrier) ∧ (∀j:num. j < n ⇒ h(j) ∈ M.carrier)",
			By(
				onM,
				eBasis,
				hBasis,
				At(linear_independence.IndexedBasisInCarrier, R, M, n, e),
				At(linear_independence.IndexedBasisInCarrier, R, M, n, h)))
		hWhole := a.Have(
			"h is a basis of M restricted to its carrier",
			"indexed_module_basis(R, restrict_module(M, M.carrier), n, h)",
			By(Normalized, whole, hBasis))
		composed := a.Have(
			"changing from e to h and back is the change from e to itself",
			"matrix_product(R, "+
				"    n, "+
				"    basis_change_matrix(R, M, n, e, h), "+
				"    basis_change_matrix(R, restrict_module(M, M.carrier), n, h, e)) = "+
				"basis_change_matrix(R, M, n, e, e)",
			By(
				onM,
				whole,
				eBasis,
				hWhole,
				inM,
				BasisChangeCompose.At(R, M, a.TermAs[Set[B]]("M.carrier"), n, e, h, e)))
		a.Show(
			"which is the identity matrix, and both changes are matrices over R",
			By(
				Normalized,
				onM,
				eBasis,
				hBasis,
				whole,
				composed,
				inM,
				BasisChangeIdentity.At(R, M, n, e),
				BasisChangeMatrixOver.At(R, M, n, e, h),
				BasisChangeMatrixOver.At(R, M, n, h, e)))
	}),
})}

// ModuleBasisMatrixAsChange — the matrix of an endomorphism f in an indexed
// basis e is the coordinate-change matrix from e to the images f(e(j)) of the
// basis vectors: both definitions give the coordinate of f(e(j)) at e(i)
// inside the n × n square and the zero padding outside it.
var ModuleBasisMatrixAsChange = moduleBasisMatrixAsChangeThm{family.Add(registry.ProofEntry{
	Name: "ModuleBasisMatrixAsChange",
	Key:  "prop_aae5b23b8f1f69c7",
	Build: family.Theorem("∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀f:(B → B). "+
		"    module_basis_matrix(R, M, n, e, f) = basis_change_matrix(R, M, n, e, λj:num. f(e(j)))",
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e *Vec[B, DimN],
			f *Arrow[B, B],
		) {
			a.Show(
				"the endomorphism matrix is its coordinate-change matrix",
				Simp(Fwd(ModuleBasisMatrixDef), Fwd(BasisChangeMatrixDef)),
				Refl())
		}),
})}

// moduleBasisMatrixOver — the matrix of an endomorphism f of M in an
// indexed basis e is a matrix over R: it is the coordinate-change matrix
// from e to the images f(e(j)), and f keeps the basis vectors in M.
var moduleBasisMatrixOver = moduleBasisMatrixOverThm{family.Add(registry.ProofEntry{
	Name: "moduleBasisMatrixOver",
	Key:  "prop_8bd65490c95d4bfa",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "matrix_over(R, n, module_basis_matrix(R, M, n, e, f))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		M *Expr[ModuleOps[A, B]],
		n *Expr[Nat],
		e *Vec[B, DimN],
		f *Arrow[B, B],
		given Fact,
	) {
		images := a.Have(
			"f carries the basis vectors into M",
			"∀j:num. j < n ⇒ f(e(j)) ∈ M.carrier",
			By(
				given,
				At(linear_independence.IndexedBasisInCarrier, R, M, n, e),
				module_homomorphism.ModuleHomomorphismDef.At(R, M, M, f)))
		a.Show(
			"the matrix of f is the coordinate change to the images of the basis",
			By(
				given,
				images,
				ModuleBasisMatrixAsChange.At(R, M, n, e, f),
				BasisChangeMatrixOver.At(R, M, n, e, a.VecAs[B, DimN]("λj:num. f(e(j))"))))
	}),
})}

// mappedCoordinateProduct — the matrix of f from the basis h to the basis
// e, applied to the h-coordinates of vectors t, gives the e-coordinates of
// their images f(t): inside the square an entry of the product is the
// e-coordinate of f applied to the expansion of t(j) along h, which f carries
// term by term, and outside it all three matrices are zero padding, so the
// two matrices agree.
var mappedCoordinateProduct = mappedCoordinateProductThm{family.Add(registry.ProofEntry{
	Name: "mappedCoordinateProduct",
	Key:  "prop_6c84a6c065ea6079",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e h t:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, M, n, h)",
			"∀j:num. j < n ⇒ t(j) ∈ M.carrier",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "matrix_product(R, " +
			"    n, " +
			"    basis_change_matrix(R, M, n, e, λk:num. f(h(k))), " +
			"    basis_change_matrix(R, M, n, h, t)) = " +
			"basis_change_matrix(R, M, n, e, λj:num. f(t(j)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		matrixExtensionality := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A).",
			Hypotheses: []string{
				"matrix_over(R, n, P)",
				"matrix_over(R, n, Q)",
				"∀i j:num. i < n ∧ j < n ⇒ P(i, j) = Q(i, j)",
			},
			Conclusion: "P = Q",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			n *Expr[Nat],
			P, Q *Mat[A, DimN, DimN],
			given Fact,
		) {
			a.Do(Funext())
			a.FixAs[Nat]("i")
			a.FixAs[Nat]("j")
			a.Show(
				"the entries agree inside the square, and outside it both matrices vanish",
				By(
					given,
					matrix.MatrixOverEntries.Read(R).At(n, P),
					matrix.MatrixOverEntries.Read(R).At(n, Q),
					nat_order.NotLessThan))
		})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				M *Expr[ModuleOps[A, B]],
				n *Expr[Nat],
				e, h, t *Vec[B, DimN],
				f *Arrow[B, B],
				given Fact,
			) {
				images := a.Have(
					"f carries the intermediate basis and the target vectors into M",
					"(∀j:num. j < n ⇒ f(h(j)) ∈ M.carrier) ∧ (∀j:num. j < n ⇒ f(t(j)) ∈ M.carrier)",
					By(
						given,
						At(linear_independence.IndexedBasisInCarrier, R, M, n, h),
						module_homomorphism.ModuleHomomorphismDef.At(R, M, M, f)))
				fh := a.VecAs[B, DimN]("λk:num. f(h(k))")
				ft := a.VecAs[B, DimN]("λj:num. f(t(j))")
				P, pDef := a.LetAs[Fun2[Nat, Nat, A]]("P", "basis_change_matrix(R, M, n, e, λk:num. f(h(k)))")
				Q, qDef := a.LetAs[Fun2[Nat, Nat, A]]("Q", "basis_change_matrix(R, M, n, h, t)")
				T, tDef := a.LetAs[Fun2[Nat, Nat, A]]("T", "basis_change_matrix(R, M, n, e, λj:num. f(t(j)))")
				over := a.Have(
					"all three coordinate matrices are over R",
					"matrix_over(R, n, P) ∧ matrix_over(R, n, Q) ∧ matrix_over(R, n, T)",
					By(
						Normalized,
						pDef,
						qDef,
						tDef,
						images,
						given,
						BasisChangeMatrixOver.At(R, M, n, e, fh),
						BasisChangeMatrixOver.At(R, M, n, h, t),
						BasisChangeMatrixOver.At(R, M, n, e, ft)))
				activeEntries := a.Have(
					"inside the square an entry of the product is an entry of T",
					"∀i j:num. i < n ∧ j < n ⇒ matrix_product(R, n, P, Q, i, j) = T(i, j)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.FixAs[Nat]("j")
						active := b.Assume()
						summands := b.Have(
							"inside the square each summand multiplies two coordinates",
							Statement{
								Binders: "∀k:num.",
								Hypotheses: []string{
									"k < n",
								},
								Conclusion: "P(i, k) * Q(k, j) = " +
									"module_basis_coordinates(R, M, {e(r):B | r:num | r < n}, f(h(k)), e(i)) * " +
									"module_basis_coordinates(R, M, {h(r):B | r:num | r < n}, t(j), h(k))",
							},
							Simp(Fwd(pDef), Fwd(qDef), Fwd(BasisChangeMatrixDef)),
							By(active))
						coefficients := b.TermAs[Fun[Nat, A]](
							"λk:num. " +
								"    module_basis_coordinates(R, M, {e(r):B | r:num | r < n}, f(h(k)), e(i)) * " +
								"    module_basis_coordinates(R, M, {h(r):B | r:num | r < n}, t(j), h(k))")
						E := b.TermAs[Set[B]]("{e(k):B | k:num | k < n}")
						basisVector := b.Have(
							"e(i) is one of the basis vectors",
							"e(i) ∈ {e(k):B | k:num | k < n}",
							BySets(active))
						b.Show(
							"the finite sum computes the coordinate of f(t(j))",
							Simp(Fwd(matrix.MatrixProductDef), Fwd(tDef), Fwd(BasisChangeMatrixDef)),
							By(
								summands,
								active,
								given,
								basisVector,
								linear_independence.IndexedBasisImage.At(R, M, n, e),
								module_dimension.IndexedImageCoordinates.At(
									R, M, E, n, h, f, b.TermAs[B]("t(j)"), b.TermAs[B]("e(i)")),
								finite_sum.ModuleSumCongruence.At(
									b.TermAs[Op[A]]("R.add"),
									b.TermAs[A]("R.zero"),
									b.TermAs[Set[Nat]]("{k:num | k < n}"),
									b.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)"),
									coefficients)))
					}))
				a.Show(
					"the product is determined by those active entries",
					By(
						activeEntries,
						given,
						over,
						module.RingOn.At(R, M),
						matrix.MatrixProductOver.At(R, n, P, Q),
						At(matrixExtensionality, R, n, a.TermAs[Fun2[Nat, Nat, A]]("matrix_product(R, n, P, Q)"), T)))
			})
	}),
})}

// LinearDeterminantFromBasis — the determinant of an endomorphism f is the
// determinant of its matrix in any indexed finite basis, and a scalar of K:
// the determinant is chosen as the matrix determinant in some indexed
// basis, which the given basis e shows exists; the chosen basis has e's
// length n, two indexed bases over a field having one length; the
// coordinate-change matrices between the two bases are inverse to each
// other and conjugate the two matrices of f, so the two determinants agree;
// and the determinant of a matrix over K's ring lies in K.
var LinearDeterminantFromBasis = linearDeterminantFromBasisThm{family.Add(registry.ProofEntry{
	Name: "LinearDeterminantFromBasis",
	Key:  "prop_aeae5f02e0d41e6",
	Build: family.Sections(Statement{
		Binders: "∀K:field_on(A). ∀M:module_ops(A, B). ∀f:(B → B). ∀n:num. ∀e:(num → B).",
		Hypotheses: []string{
			"module_on(field_ring(K), M)",
			"module_homomorphism(field_ring(K), M, M, f)",
			"indexed_module_basis(field_ring(K), M, n, e)",
		},
		Conclusion: "module_determinant(field_ring(K), M, f) = " +
			"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f)) ∧ " +
			"module_determinant(field_ring(K), M, f) ∈ K.carrier",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			conjugacy := basisMatrixConjugacy(ctx)
			independent := basisDeterminantIndependent(ctx, conjugacy)
			return ctx.Theorem(headline,
				func(
					a *Argument,
					K field.FieldFact[on.K],
					M *Expr[ModuleOps[A, B]],
					f *Arrow[B, B],
					n *Expr[Nat],
					e *Vec[B, DimN],
					given Fact,
				) {
					R := a.TermAs[RingOps[A]]("field_ring(K)")
					P := a.MatAs[A, DimN, DimN]("module_basis_matrix(field_ring(K), M, n, e, f)")
					possible := a.Have(
						"the displayed indexed basis witnesses the defining choice",
						"∃a:A. ∃m:num. ∃h:(num → B). "+
							"    indexed_module_basis(field_ring(K), M, m, h) ∧ "+
							"    a = determinant(field_ring(K), m, module_basis_matrix(field_ring(K), M, m, h, f))",
						Derive(func(b *Argument) {
							b.Take(b.TermAs[A]("determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f))"))
							b.Take(n)
							b.Take(e)
							b.Show(
								"this basis gives that scalar",
								By(given))
						}))
					selected := a.Have(
						"the chosen scalar is the determinant in an indexed basis",
						"∃m:num. ∃h:(num → B). "+
							"    indexed_module_basis(field_ring(K), M, m, h) ∧ "+
							"    module_determinant(field_ring(K), M, f) = "+
							"    determinant(field_ring(K), m, module_basis_matrix(field_ring(K), M, m, h, f))",
						Simp(Fwd(ModuleDeterminantDef)),
						By(possible))
					m, h, chosen := a.Unpack2As[Nat, Fun[Nat, B]](selected, "m", "h")
					size := a.Have(
						"the selected indexed basis has size n",
						"m = n",
						By(
							given,
							chosen,
							field.FieldRingSubfield.Read(K),
							module_dimension.IndexedBasisSizeUnique.At(R, M, a.TermAs[Fun[A, A]]("K.inv"), n, m, e, h)))
					value := a.Have(
						"basis independence identifies the selected scalar",
						"module_determinant(field_ring(K), M, f) = "+
							"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f))",
						By(size, given, chosen, At(independent, R, M, n, e, h, f)))
					scalar := a.Have(
						"the displayed determinant belongs to the scalar ring",
						"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f)) ∈ "+
							"field_ring(K).carrier",
						By(
							K,
							given,
							moduleBasisMatrixOver.At(R, M, n, e, f),
							field.RingOn.Read(K),
							determinant.DeterminantInCarrier.At(R, n, P)))
					carrier := a.Have(
						"the field ring has the field carrier",
						"field_ring(K).carrier = K.carrier",
						Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingCarrierDef)),
						Refl())
					a.Show(
						"the common determinant is a scalar of K",
						By(value, carrier, scalar))
				})
		}),
})}

// basisMatrixConjugacy — the matrix of f in a basis h is its matrix in a
// basis e conjugated by the coordinate changes between the two: f's e-matrix
// times the e-coordinates of h gives the e-coordinates of f∘h, which the change
// from e-coordinates to h-coordinates turns into the h-matrix of f.
func basisMatrixConjugacy(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e h:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, M, n, h)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "module_basis_matrix(R, M, n, h, f) = " +
			"matrix_product(R, " +
			"    n, " +
			"    basis_change_matrix(R, M, n, h, e), " +
			"    matrix_product(R, n, module_basis_matrix(R, M, n, e, f), basis_change_matrix(R, M, n, e, h)))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e, h *Vec[B, DimN],
			f *Arrow[B, B],
			given Fact,
		) {
			images := a.Have(
				"f keeps the h-vectors in M and the identity is linear",
				"(∀j:num. j < n ⇒ f(h(j)) ∈ M.carrier) ∧ module_homomorphism(R, M, M, λx:B. x)",
				By(
					Normalized,
					given,
					At(linear_independence.IndexedBasisInCarrier, R, M, n, h),
					module_homomorphism.ModuleHomomorphismDef.At(R, M, M, f),
					module_homomorphism.HomIdentity.At(R, M),
					functions.IdentityApply))
			firstChange := a.Have(
				"apply f to the h-vectors expressed in e-coordinates",
				"matrix_product(R, n, module_basis_matrix(R, M, n, e, f), basis_change_matrix(R, M, n, e, h)) = "+
					"basis_change_matrix(R, M, n, e, λj:num. f(h(j)))",
				By(
					given,
					At(linear_independence.IndexedBasisInCarrier, R, M, n, h),
					ModuleBasisMatrixAsChange.At(R, M, n, e, f),
					mappedCoordinateProduct.At(R, M, n, e, e, h, f)))
			fh := a.VecAs[B, DimN]("λj:num. f(h(j))")
			a.Show(
				"convert the resulting e-coordinates into h-coordinates",
				By(
					firstChange,
					images,
					given,
					mappedCoordinateProduct.At(R, M, n, h, e, fh, a.TermAs[Fun[B, B]]("λx:B. x")),
					ModuleBasisMatrixAsChange.At(R, M, n, e, f),
					ModuleBasisMatrixAsChange.At(R, M, n, h, f)))
		})
}

// basisDeterminantIndependent — the matrices of f in two bases e and h have
// one determinant: the coordinate changes between the bases are inverse to
// each other and conjugate the two matrices, and the e-matrix of f is a
// matrix over R.
func basisDeterminantIndependent(ctx *Script, conjugacy *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀n:num. ∀e h:(num → B). ∀f:(B → B).",
		Hypotheses: []string{
			"module_on(R, M)",
			"indexed_module_basis(R, M, n, e)",
			"indexed_module_basis(R, M, n, h)",
			"module_homomorphism(R, M, M, f)",
		},
		Conclusion: "determinant(R, n, module_basis_matrix(R, M, n, h, f)) = " +
			"determinant(R, n, module_basis_matrix(R, M, n, e, f))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			n *Expr[Nat],
			e, h *Vec[B, DimN],
			f *Arrow[B, B],
			given Fact,
		) {
			P := a.MatAs[A, DimN, DimN]("module_basis_matrix(R, M, n, e, f)")
			Q := a.MatAs[A, DimN, DimN]("basis_change_matrix(R, M, n, h, e)")
			U := a.MatAs[A, DimN, DimN]("basis_change_matrix(R, M, n, e, h)")
			a.Show(
				"inverse coordinate changes preserve the determinant",
				By(
					given,
					BasisChangeInverse.At(R, M, n, h, e),
					At(conjugacy, R, M, n, e, h, f),
					moduleBasisMatrixOver.At(R, M, n, e, f),
					module.RingOn.At(R, M),
					determinant.DeterminantChangeBasis.At(R, n, P, Q, U)))
		})
}

// LinearDeterminantCongruence — two endomorphisms of a finite-dimensional
// module that agree on it have one determinant: in an indexed basis they
// have one matrix.
var LinearDeterminantCongruence = linearDeterminantCongruenceThm{family.Add(registry.ProofEntry{
	Name: "LinearDeterminantCongruence",
	Key:  "prop_c25807f12c6974d5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_on(A). ∀M:module_ops(A, B). ∀f g:(B → B).",
		Hypotheses: []string{
			"module_on(field_ring(K), M)",
			"finite_dimensional(field_ring(K), M)",
			"module_homomorphism(field_ring(K), M, M, f)",
			"module_homomorphism(field_ring(K), M, M, g)",
			"∀x:B. x ∈ M.carrier ⇒ f(x) = g(x)",
		},
		Conclusion: "module_determinant(field_ring(K), M, f) = module_determinant(field_ring(K), M, g)",
	}, func(
		a *Argument,
		K field.FieldFact[on.K],
		M *Expr[ModuleOps[A, B]],
		f, g *Arrow[B, B],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"M is a module over K",
			"M is finite-dimensional",
			"f is linear",
			"g is linear",
			"f and g agree on M")
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		n, e, basis := a.Obtain2As[Nat, Fun[Nat, B]](
			"index a finite basis of M",
			"∃n:num. ∃e:(num → B). indexed_module_basis(field_ring(K), M, n, e)",
			By(
				Normalized,
				h[1],
				module_dimension.FiniteDimensionalDef.At(R, M),
				At(linear_independence.FiniteBasisIndexed, R, M)))
		vectors := a.Have(
			"the basis vectors lie in M",
			"∀j:num. j < n ⇒ e(j) ∈ M.carrier",
			By(basis, At(linear_independence.IndexedBasisInCarrier, R, M, n, e)))
		matrix := a.Have(
			"the two maps have one matrix in the basis",
			"module_basis_matrix(field_ring(K), M, n, e, f) = module_basis_matrix(field_ring(K), M, n, e, g)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"the maps agree at each basis vector",
					Simp(Fwd(ModuleBasisMatrixDef)),
					By(h[4], vectors))
			}))
		compute := LinearDeterminantFromBasis.Read(K)
		a.Show(
			"compute both determinants in the basis",
			By(h[0], h[2], h[3], basis, matrix, compute.At(M, f, n, e), compute.At(M, g, n, e)))
	}),
})}

// LinearDeterminantCompose — determinants multiply under composition, and the identity
// has determinant one. In a common finite basis the composite acts by the product
// of the two coordinate matrices and the identity acts by the identity matrix.
var LinearDeterminantCompose = linearDeterminantComposeThm{family.Add(registry.ProofEntry{
	Name: "LinearDeterminantCompose",
	Key:  "prop_1082e7cca0d3fcf",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_on(A). ∀M:module_ops(A, B). ∀f g:(B → B).",
		Hypotheses: []string{
			"module_on(field_ring(K), M)",
			"finite_dimensional(field_ring(K), M)",
			"module_homomorphism(field_ring(K), M, M, f)",
			"module_homomorphism(field_ring(K), M, M, g)",
		},
		Conclusion: "module_determinant(field_ring(K), M, λx:B. f(g(x))) = " +
			"module_determinant(field_ring(K), M, f) * module_determinant(field_ring(K), M, g) ∧ " +
			"module_determinant(field_ring(K), M, λx:B. x) = K.one",
	}, func(
		a *Argument,
		K field.FieldFact[on.K],
		M *Expr[ModuleOps[A, B]],
		f, g *Arrow[B, B],
		given Fact,
	) {
		R := a.TermAs[RingOps[A]]("field_ring(K)")
		n, e, basis := a.Obtain2As[Nat, Fun[Nat, B]](
			"index a finite basis of M",
			"∃n:num. ∃e:(num → B). indexed_module_basis(field_ring(K), M, n, e)",
			By(
				Normalized,
				given,
				module_dimension.FiniteDimensionalDef.At(R, M),
				At(linear_independence.FiniteBasisIndexed, R, M)))
		composite := a.TermAs[Fun[B, B]]("λx:B. f(g(x))")
		identity := a.TermAs[Fun[B, B]]("λx:B. x")
		linear := a.Have(
			"the composite and identity are endomorphisms",
			"module_homomorphism(field_ring(K), M, M, λx:B. f(g(x))) ∧ "+
				"module_homomorphism(field_ring(K), M, M, λx:B. x)",
			By(
				Normalized,
				given,
				module_homomorphism.HomCompose.At(R, M, M, M, g, f),
				functions.ComposeApply,
				module_homomorphism.HomIdentity.At(R, M),
				functions.IdentityApply))
		images := a.Have(
			"g sends the basis into M",
			"∀j:num. j < n ⇒ g(e(j)) ∈ M.carrier",
			By(
				given,
				basis,
				At(linear_independence.IndexedBasisInCarrier, R, M, n, e),
				module_homomorphism.ModuleHomomorphismDef.At(R, M, M, g)))
		P := a.MatAt[A](n, n, "module_basis_matrix(field_ring(K), M, n, e, f)")
		Q := a.MatAt[A](n, n, "module_basis_matrix(field_ring(K), M, n, e, g)")
		ge := a.VecAt[B](n, "λj:num. g(e(j))")
		over := a.Have(
			"both coordinate matrices have entries in the field",
			"matrix_over(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f)) ∧ "+
				"matrix_over(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, g))",
			By(given, basis, moduleBasisMatrixOver.At(R, M, n, e, f), moduleBasisMatrixOver.At(R, M, n, e, g)))
		product := a.Have(
			"applying f to the columns for g gives the columns of the composite",
			"matrix_product(field_ring(K), "+
				"    n, "+
				"    module_basis_matrix(field_ring(K), M, n, e, f), "+
				"    module_basis_matrix(field_ring(K), M, n, e, g)) = "+
				"module_basis_matrix(field_ring(K), M, n, e, λx:B. f(g(x)))",
			By(
				given,
				basis,
				images,
				mappedCoordinateProduct.At(R, M, n, e, e, ge, f),
				ModuleBasisMatrixAsChange.At(R, M, n, e, f),
				ModuleBasisMatrixAsChange.At(R, M, n, e, g),
				ModuleBasisMatrixAsChange.At(R, M, n, e, composite)))
		unit := a.Have(
			"the identity map has the identity coordinate matrix",
			"module_basis_matrix(field_ring(K), M, n, e, λx:B. x) = matrix_identity(field_ring(K), n)",
			By(
				given,
				basis,
				ModuleBasisMatrixAsChange.At(R, M, n, e, identity),
				BasisChangeIdentity.At(R, M, n, e)))
		scalars := a.Have(
			"the scalar ring uses field multiplication and one",
			"field_ring(K).mul = K.mul ∧ field_ring(K).one = K.one",
			Simp(Fwd(field.FieldRingDef), Fwd(module_record.RingMulDef), Fwd(module_record.RingOneDef)),
			Basic())
		ring := field.RingOn.Read(K)
		multiplicative := a.Have(
			"the determinant of the composite's matrix is the product of the determinants of the two matrices",
			"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, λx:B. f(g(x)))) = "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f)) * "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, g))",
			By(product, over, scalars, determinant.DeterminantMultiplicative.Read(ring).At(n, P, Q)))
		values := LinearDeterminantFromBasis.Read(K)
		inBasis := a.Have(
			"each of the four determinants is the determinant of the map's matrix in the basis e",
			"module_determinant(field_ring(K), M, f) = "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, f)) ∧ "+
				"module_determinant(field_ring(K), M, g) = "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, g)) ∧ "+
				"module_determinant(field_ring(K), M, λx:B. f(g(x))) = "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, λx:B. f(g(x)))) ∧ "+
				"module_determinant(field_ring(K), M, λx:B. x) = "+
				"determinant(field_ring(K), n, module_basis_matrix(field_ring(K), M, n, e, λx:B. x))",
			By(
				given,
				linear,
				basis,
				values.At(M, f, n, e),
				values.At(M, g, n, e),
				values.At(M, composite, n, e),
				values.At(M, identity, n, e)))
		a.Do(SplitConj(
			Case(
				"the determinant of a composite is the product of the determinants",
				By(inBasis, multiplicative)),
			Case(
				"the determinant of the identity is one",
				By(inBasis, unit, scalars, determinant.DeterminantIdentity.Read(ring).At(n)))))
	}),
})}

// LinearDeterminantScalar — scaling every vector by a has determinant a to the
// dimension. The coordinates of a scaled basis vector are a times its coordinate
// delta, so the triangular determinant formula multiplies one a per basis vector.
var LinearDeterminantScalar = linearDeterminantScalarThm{family.Add(registry.ProofEntry{
	Name: "LinearDeterminantScalar",
	Key:  "prop_8a7fe3b3cbf89916",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_on(A). ∀M:module_ops(A, B). ∀a:A.",
		Hypotheses: []string{
			"module_on(field_ring(K), M)",
			"finite_dimensional(field_ring(K), M)",
			"a ∈ K.carrier",
		},
		Conclusion: "module_determinant(field_ring(K), M, M.smul(a)) = " +
			"monoid_pow(K.mul, K.one, a, module_dim(field_ring(K), M))",
	}, func(arg *Argument, K field.FieldFact[on.K], M *Expr[ModuleOps[A, B]], a *Expr[A], given Fact) {
		R := arg.TermAs[RingOps[A]]("field_ring(K)")
		carrier := arg.TermAs[Set[A]]("field_ring(K).carrier")
		scale := arg.TermAs[Fun[B, B]]("M.smul(a)")
		ring := field.RingOn.Read(K)
		multiplicative := comm_ring.MulMonoidOn.Read(ring)
		n, e, basis := arg.Obtain2As[Nat, Fun[Nat, B]](
			"index a finite basis of M",
			"∃n:num. ∃e:(num → B). indexed_module_basis(field_ring(K), M, n, e)",
			By(
				Normalized,
				given,
				module_dimension.FiniteDimensionalDef.At(R, M),
				At(linear_independence.FiniteBasisIndexed, R, M)))
		E, eDef := arg.LetAs[Set[B]]("E", "{e(i):B | i:num | i < n}")
		I, iDef := arg.LetAs[Set[Nat]]("I", "{i:num | i < n}")
		P, pDef := arg.LetAs[Fun2[Nat, Nat, A]](
			"P", "module_basis_matrix(field_ring(K), M, n, e, M.smul(a))")
		scalars := arg.Have(
			"the scalar ring uses the field carrier, multiplication and one",
			"field_ring(K).carrier = K.carrier ∧ field_ring(K).mul = K.mul ∧ field_ring(K).one = K.one",
			Simp(
				Fwd(field.FieldRingDef),
				Fwd(module_record.RingCarrierDef),
				Fwd(module_record.RingMulDef),
				Fwd(module_record.RingOneDef)),
			Basic())
		linear := arg.Have(
			"scaling is linear over the whole scalar ring",
			"module_homomorphism(field_ring(K), M, M, M.smul(a))",
			By(
				Normalized,
				given,
				scalars,
				module_homomorphism.ScalingLinearOverSubring.At(R, carrier, carrier, M, a),
				module_record.RestrictRingCarrier.At(R),
				comm_ring.CarrierSubring.Read(ring),
				set_order.SubsetRefl.At(carrier)))
		indexed := arg.Have(
			"the enumeration is injective and its image is a finite basis of size n",
			"finite(E) ∧ module_basis(field_ring(K), M, E) ∧ card(E) = n ∧ injective_on(I, e)",
			By(eDef, iDef, basis, linear_independence.IndexedBasisImage.At(R, M, n, e)))
		dimension := arg.Have(
			"the dimension equals the number of basis vectors",
			"module_dim(field_ring(K), M) = n",
			By(
				Normalized,
				given,
				indexed,
				module_dimension.DimBasis.At(R, M, arg.TermAs[Fun[A, A]]("K.inv"), E),
				field.FieldRingSubfield.Read(K)))
		vectors := arg.Have(
			"the basis vectors belong to the basis set and to M",
			"∀j:num. j < n ⇒ e(j) ∈ E ∧ e(j) ∈ M.carrier",
			BySets(eDef, basis, At(linear_independence.IndexedBasisInCarrier, R, M, n, e)))
		over := arg.Have(
			"the matrix of the scaling is a matrix over the field",
			"matrix_over(field_ring(K), n, P)",
			By(Normalized, pDef, given, basis, linear, moduleBasisMatrixOver.At(R, M, n, e, scale)))
		entries := arg.Have(
			"the matrix has a on the diagonal and zero elsewhere in the square",
			"∀i j:num. i < n ∧ j < n ⇒ P(i, j) = COND(i = j, a, field_ring(K).zero)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				inside := b.Assume()
				equal := b.Have(
					"two basis vectors coincide exactly when their indices coincide",
					"e(i) = e(j) ⇔ i = j",
					BySets(iDef, indexed, inside, functions.InjectiveOnDef.At(I, e)))
				entry := b.Have(
					"scaling multiplies the coordinate delta of the jth basis vector by a",
					"P(i, j) = field_ring(K).mul(a, COND(e(i) = e(j), field_ring(K).one, field_ring(K).zero))",
					By(
						eDef,
						pDef,
						inside,
						scalars,
						given,
						indexed,
						vectors.At(j),
						ModuleBasisMatrixDef.At(R, M, n, e, scale, i, j),
						module_dimension.BasisCoordinatesSmul.At(R, M, E, a, b.TermAs[B]("e(j)")),
						module_dimension.BasisCoordinateDelta.At(R, M, E, b.TermAs[B]("e(j)"))))
				b.Show(
					"the delta selects a or zero",
					By(
						Normalized,
						entry,
						equal,
						scalars,
						given,
						comm_monoid.RightIdentityOn.Read(multiplicative).AsFact().At(a),
						comm_ring.MulRightZeroOn.Read(ring).AsFact().At(a)))
			}))
		upper := arg.Have(
			"all entries below the diagonal vanish",
			"∀i j:num. j < i ∧ i < n ⇒ P(i, j) = field_ring(K).zero",
			By(Normalized, entries, nat_order.LessThanTrans, nat_order.LessThanIrrefl))
		diagonal := arg.TermAs[Fun[Nat, A]]("λi:num. P(i, i)")
		constant := arg.TermAs[Fun[Nat, A]]("λi:num. a")
		factors := arg.Have(
			"the diagonal product is the product of the constant a on I",
			"module_sum(field_ring(K).mul, field_ring(K).one, I, λi:num. P(i, i)) = "+
				"module_sum(field_ring(K).mul, field_ring(K).one, I, λi:num. a)",
			BySets(
				iDef,
				entries,
				finite_sum.ModuleSumCongruence.At(
					arg.TermAs[Op[A]]("field_ring(K).mul"), arg.TermAs[A]("field_ring(K).one"), I, diagonal, constant)))
		size := arg.Have(
			"the diagonal has n entries",
			"finite(I) ∧ card(I) = n",
			By(iDef, num_segment.HasSizeBelowStrict.At(n), cardinality.HasSizeDef.At(I, n)))
		product := arg.Have(
			"the triangular determinant formula multiplies the diagonal entries",
			"determinant(field_ring(K), n, P) = module_sum(field_ring(K).mul, field_ring(K).one, I, λi:num. a)",
			By(upper, factors, iDef, over, determinant.DeterminantTriangular.Read(ring).At(n, P)))
		power := arg.Have(
			"the product of n copies of a is a to the n",
			"module_sum(field_ring(K).mul, field_ring(K).one, I, λi:num. a) = monoid_pow(K.mul, K.one, a, n)",
			By(size, scalars, given, finite_sum.ModuleSumConstant.Read(multiplicative).AsFact().At(I, a)))
		inBasis := arg.Have(
			"the determinant of the scaling is the determinant of its matrix in the basis e",
			"module_determinant(field_ring(K), M, M.smul(a)) = determinant(field_ring(K), n, P)",
			By(Normalized, pDef, given, basis, linear, LinearDeterminantFromBasis.Read(K).At(M, scale, n, e)))
		arg.Show(
			"so the determinant of the scaling is a to the dimension of M",
			By(inBasis, product, power, dimension))
	}),
})}
