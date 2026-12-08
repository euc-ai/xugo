// conjugate_product.go — the norm is the product of the conjugates: when L
// has [L : K] distinct automorphisms fixing K, the norm of x over K is the
// product of the values of x under them. The automorphisms evaluated on a
// K-basis form a nonsingular matrix, by Dedekind's lemma, and that matrix
// diagonalizes multiplication by x.

package galois_correspondence

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// basisEvaluationNonsingular — for a K-basis e(0), …, e(n − 1) of L and n
// distinct automorphisms σ(0), …, σ(n − 1) of L fixing K, the matrix
// (σ(j)(e(i))) is nonsingular: a vector its column map kills weights a
// combination of the σ(j) vanishing on the basis, which Dedekind's lemma on
// a basis clears.
var basisEvaluationNonsingular = basisEvaluationNonsingularThm{family.Add(registry.ProofEntry{
	Name: "basisEvaluationNonsingular",
	Key:  "prop_f70490434ea28cdf",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀K:set(A). " +
			"∀n:num. " +
			"∀e:(num → A). " +
			"∀H:set(permutation(A)). " +
			"∀σ:(num → permutation(A)).",
		Hypotheses: []string{
			"subfield(L, K)",
			"indexed_module_basis(«scalars», «space», n, e)",
			"H ⊆ field_automorphisms(L, K, L.carrier)",
			"image(σ, «indices») = H",
			"injective_on(«indices», σ)",
		},
		Conclusion: "matrix_over(field_ring(L), n, «evaluation») ∧ " +
			"determinant(field_ring(L), n, «evaluation») ≠ L.zero",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "space", Text: "regular_module(field_ring(L))"},
			{Name: "indices", Text: "{i:num | i < n}"},
			{Name: "evaluation", Text: "λi:num. λj:num. " +
				"    COND(i < n ∧ j < n, permutation_map(σ(j), e(i)), L.zero)"},
			{Name: "free", Text: "free_module_record(field_ring(L), «indices»)"},
			{Name: "columnMap", Text: "λu:(num → A). λi:num. " +
				"    module_sum(L.add, L.zero, «indices», λj:num. «evaluation»(i,j) * u(j))"},
		},
	}, func(a *Argument, L field.FieldFact[on.L], K *Expr[Set[A]], n *Expr[Nat], e *Arrow[Nat, A],
		H *Expr[Set[Permutation[A]]], σ *Arrow[Nat, Permutation[A]], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("L")
		R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
		scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
		space := a.TermAs[module_record.ModuleOps[A, A]]("«space»")
		free := a.TermAs[module_record.ModuleOps[A, Fun[Nat, A]]]("«free»")
		idx := a.TermAs[Set[Nat]]("«indices»")
		P := a.TermAs[Fun2[Nat, Nat, A]]("«evaluation»")
		f := a.TermAs[Fun[Fun[Nat, A], Fun[Nat, A]]]("«columnMap»")
		ring := field.RingOn.Read(L)
		finite := a.Have(
			"the index set and the enumerated automorphism group are finite",
			"finite(«indices») ∧ finite(H)",
			By(given, num_segment.FiniteBelowStrict.At(n), finite_set.FiniteImage.At(σ, idx)))
		imageBasis := a.TermAs[Set[A]]("{e(i):A | i:num | i < n}")
		basis := a.Have(
			"the indexed vectors form a finite basis over K",
			"finite({e(i):A | i:num | i < n}) ∧ module_basis(«scalars», «space», {e(i):A | i:num | i < n})",
			By(given, linear_independence.IndexedBasisImage.At(scalars, space, n, e)))
		values := a.Have(
			"the indexed automorphisms carry the basis vectors into L",
			"∀i j:num. i < n ∧ j < n ⇒ permutation_map(σ(j), e(i)) ∈ L.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				below := b.Assume()
				p := b.TermAs[Permutation[A]]("σ(j)")
				x := b.TermAs[A]("e(i)")
				aut := b.Have(
					"the automorphism at j fixes K and acts on L",
					"σ(j) ∈ field_automorphisms(L, K, L.carrier)",
					BySets(given, below))
				inL := b.Have(
					"the basis vector at i lies in L",
					"e(i) ∈ L.carrier",
					By(
						given,
						below,
						linear_independence.IndexedBasisInCarrier.At(scalars, space, n, e, i),
						module_record.RegularModuleDef.At(R)))
				b.Show(
					"the automorphism preserves the ambient carrier",
					BySets(
						aut,
						inL,
						field_automorphism.AutomorphismMapsInto.At(ambient, K, a.TermAs[Set[A]]("L.carrier"), p, x)))
			}))
		over := a.Have(
			"the padded evaluation matrix is over the field L",
			"matrix_over(field_ring(L), n, «evaluation»)",
			Simp(
				Fwd(matrix.MatrixOverDef),
				Fwd(matrix.MatrixDef),
				Fwd(vec_space.VecDef),
				Fwd(vec_space.VecZeroDef),
				Rev(nat_order.NotLessThan)),
			By(values))
		linear := a.Have(
			"the column map is linear on the finite free module",
			"module_homomorphism(field_ring(L), «free», «free», «columnMap»)",
			By(over, matrix.MatrixColumnMapLinear.Read(ring).At(n, P)))
		onlyZero := a.Have(
			"only the zero coordinate vector lies in the kernel",
			"∀u:(num → A). u ∈ «free».carrier ∧ «columnMap»(u) = «free».zero ⇒ u = «free».zero",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, A]]("u")
				kernel := b.Assume()
				w, wDef := b.LetAs[Fun[Permutation[A], A]]("w", "λp:permutation(A). u(inverse_on(«indices», σ, p))")
				coordinates := b.Have(
					"the coordinates lie in the field and vanish outside the index set",
					"∀i:num. u(i) ∈ L.carrier ∧ (n ≤ i ⇒ u(i) = L.zero)",
					By(kernel, matrix.CoordinateVectorMember.At(R, n, u)))
				weights := b.Have(
					"the reindexed weights lie in L",
					"∀p:permutation(A). p ∈ H ⇒ w(p) ∈ L.carrier",
					By(Normalized, wDef, coordinates))
				inverse := b.Have(
					"w at σ(j) equals the j-th coordinate",
					"∀j:num. j ∈ «indices» ⇒ w(σ(j)) = u(j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						inIndex := c.Assume()
						c.Show(
							"the inverse of the enumeration recovers its index",
							By(given, inIndex, wDef, functions.InverseOnLeft.At(idx, σ, j)))
					}))
				rows := b.Have(
					"the weighted sum of automorphisms vanishes at each basis vector",
					Statement{
						Binders:    "∀x:A.",
						Hypotheses: []string{"x ∈ {e(i):A | i:num | i < n}"},
						Conclusion: "module_sum(L.add, L.zero, H, λp:permutation(A). w(p) * permutation_map(p, x)) = " +
							"L.zero",
					},
					Derive(func(c *Argument) {
						c.FixAs[A]("x")
						inBasis := c.Assume()
						i, index := c.ObtainAs[Nat](
							"x has a basis index",
							"∃i:num. i < n ∧ e(i) = x",
							BySets(inBasis))
						weighted := c.TermAs[Fun[Permutation[A], A]]("λp:permutation(A). w(p) * permutation_map(p, x)")
						termIn := c.Have(
							"the reindexed summands lie in L",
							"∀j:num. j ∈ «indices» ⇒ w(σ(j)) * permutation_map(σ(j), x) ∈ L.carrier",
							BySets(given, index, coordinates, values.At(i), inverse, comm_ring.MulIn.Read(ring)))
						reevaluate := c.Have(
							"the sum over H is the corresponding sum over indices",
							"module_sum(L.add, L.zero, H, λp:permutation(A). w(p) * permutation_map(p, x)) = "+
								"module_sum(L.add, L.zero, «indices», λj:num. w(σ(j)) * permutation_map(σ(j), x))",
							By(
								given,
								finite,
								termIn,
								finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(ring)).At(idx, σ, weighted)))
						agreement := c.Have(
							"the indexed summands are precisely the entries of the column map",
							"∀j:num. j ∈ «indices» ⇒ w(σ(j)) * permutation_map(σ(j), x) = «evaluation»(i, j) * u(j)",
							BySets(
								index,
								inverse,
								comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring)),
								termIn,
								values.At(i),
								coordinates))
						vanishes := c.Have(
							"the column map vanishes at the index i",
							"«columnMap»(u, i) = L.zero",
							By(
								kernel,
								free_module.FreeModuleRecordDef.At(R, idx),
								function_module.FunZeroDef,
								module_record.ModZeroDef))
						c.Show(
							"the weighted sum is the vanished matrix coordinate",
							By(
								reevaluate,
								agreement,
								vanishes,
								finite_sum.ModuleSumCongruence.At(
									c.TermAs[Op[A]]("L.add"), c.TermAs[A]("L.zero"), idx,
									c.TermAs[Fun[Nat, A]]("λj:num. w(σ(j)) * permutation_map(σ(j), x)"),
									c.TermAs[Fun[Nat, A]]("λj:num. «evaluation»(i, j) * u(j)"))))
					}))
				clear := b.Have(
					"Dedekind independence clears every weight in H",
					"∀p:permutation(A). p ∈ H ⇒ w(p) = L.zero",
					By(
						L,
						given,
						finite,
						basis,
						weights,
						rows,
						At(field_automorphism.DedekindOnBasis, ambient, K, imageBasis, H, w)))
				b.Do(Suffices(
					MakeProp(b.Term("∀j:num. u(j) = L.zero")),
					"the zero of the coordinate module is the zero function, "+
						"so it suffices that every coordinate of u vanishes",
					Given(func(c *Argument, pointwise Fact) {
						c.Do(
							Simp(
								Fwd(free_module.FreeModuleRecordDef),
								Fwd(module_record.ModZeroDef),
								Fwd(function_module.FunZeroDef)),
							Funext())
						c.Show(
							"u vanishes at every coordinate",
							By(pointwise))
					})))
				j := b.FixAs[Nat]("j")
				b.Show(
					"inside the index set the weight is zero, and outside the coordinate is zero",
					BySets(
						given,
						clear.At(b.TermAs[Permutation[A]]("σ(j)")),
						inverse.At(j),
						coordinates.At(j),
						nat_order.NotLessThan))
			}))
		injective := a.Have(
			"the linear map sends only the zero vector to zero, so it is injective",
			"injective_on(«free».carrier, «columnMap»)",
			By(module_homomorphism.ZeroKernelInjective.Read(linear), onlyZero))
		delta := a.TermAs[Fun2[Nat, Nat, A]]("delta_at")
		generators := a.TermAs[Set[Fun[Nat, A]]]("image(delta_at, «indices»)")
		columns := a.TermAs[Set[Fun[Nat, A]]]("{transpose(«evaluation», j) | j:num | j < n}")
		standard := a.Have(
			"the standard vectors are a basis of the free module",
			"module_basis(field_ring(L), «free», image(delta_at, «indices»))",
			By(free_module.DeltaAtBasis.Read(ring).At(idx)))
		image := a.Have(
			"the column map sends the standard basis to the columns",
			"image(«columnMap», image(delta_at, «indices»)) = {transpose(«evaluation», j) | j:num | j < n}",
			Derive(func(b *Argument) {
				pointwise := b.Have(
					"the image of the j-th standard vector is column j",
					"∀j:num. j ∈ «indices» ⇒ «columnMap»(delta_at(j)) = transpose(«evaluation», j)",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"read the column map on the indicator vector",
							BySets(below, over, matrix.MatrixColumnMapOnDelta.Read(ring).At(n, P, j)))
					}))
				b.Show(
					"take the image of the agreeing index maps",
					CalcEq(
						Leg(
							b.TermAs[Set[Fun[Nat, A]]]("image(transpose(«evaluation»), «indices»)"),
							"the standard vector at j goes to column j",
							Simp(Rev(set_image.ImageCompose), Fwd(functions.ComposeApply)),
							By(
								pointwise,
								set_image.ImageCongruence.At(
									b.TermAs[Fun[Nat, Fun[Nat, A]]]("λj:num. «columnMap»(delta_at(j))"),
									b.TermAs[Fun[Nat, Fun[Nat, A]]]("transpose(«evaluation»)"), idx))),
						FinalLeg(
							"the column index map has the columns as its image",
							BySets())))
			}))
		independent := a.Have(
			"the columns given by the injective map are independent",
			"module_independent(field_ring(L), «free», {transpose(«evaluation», j) | j:num | j < n})",
			By(
				standard,
				linear,
				injective,
				image,
				linear_independence.ModuleBasisDef.At(R, free, generators),
				linear_independence.IndependentImage.At(R, free, free, f, generators)))
		indexSize := num_segment.HasSizeBelowStrict.At(n)
		standardSize := a.Have(
			"the standard basis has n elements",
			"has_size(image(delta_at, «indices»), n)",
			By(
				indexSize,
				field.OneNotZeroOn.Read(L),
				free_module.DeltaAtInjective.At(R, idx),
				cardinality.HasSizeImageInj.At(delta, idx, n)))
		count := a.Have(
			"the columns have as many vectors as the standard basis",
			"has_size({transpose(«evaluation», j) | j:num | j < n}, n)",
			By(
				image,
				linear,
				standard,
				injective,
				standardSize,
				cardinality.HasSizeDef.At(generators, n),
				cardinality.HasSizeDef.At(columns, n),
				linear_independence.InjectiveImageBasis.At(R, free, free, f, generators)))
		inv := a.TermAs[Fun[A, A]]("L.inv")
		dimension := a.Have(
			"the coordinate module is n-dimensional",
			"finite_dimensional(field_ring(L), «free») ∧ module_dim(field_ring(L), «free») = n",
			By(
				indexSize,
				field.FieldRingSubfield.Read(L),
				cardinality.HasSizeDef.At(idx, n),
				module_dimension.FreeModuleFiniteDim.At(R, inv, idx)))
		full := a.Have(
			"the independent columns fill the dimension of the free module, so they form a basis",
			"module_basis(field_ring(L), «free», {transpose(«evaluation», j) | j:num | j < n})",
			By(
				dimension,
				independent,
				count,
				field.FieldRingSubfield.Read(L),
				module_dimension.IndependentFullBasis.Read(module_homomorphism.HomSource.Read(linear)).At(
					inv, columns)))
		a.Show(
			"a matrix whose columns are a basis has nonzero determinant",
			By(over, full, determinant.DeterminantZeroIffDependent.Read(L).At(n, P)))
	}),
})}

// normFromIndexedConjugates — for a K-basis e(0), …, e(n − 1) of L and an
// enumeration σ, one-to-one on {i | i < n}, of a set H of automorphisms of L
// fixing K, the norm of x ∈ L over K is the product of the conjugates p(x),
// p ∈ H. With T the matrix of multiplication by x in the basis, P the matrix
// (σ(j)(e(i))) and D the diagonal of the σ(j)(x), Tᵀ·P = P·D, and P is
// nonsingular, so det Tᵀ = det D.
var normFromIndexedConjugates = normFromIndexedConjugatesThm{family.Add(registry.ProofEntry{
	Name: "normFromIndexedConjugates",
	Key:  "prop_ee402eb8ab62cb4d",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). " +
			"∀K:set(A). " +
			"∀x:A. " +
			"∀n:num. " +
			"∀e:(num → A). " +
			"∀H:set(permutation(A)). " +
			"∀σ:(num → permutation(A)).",
		Hypotheses: []string{
			"subfield(L, K)",
			"x ∈ L.carrier",
			"indexed_module_basis(«scalars», «space», n, e)",
			"H ⊆ field_automorphisms(L, K, L.carrier)",
			"image(σ, «indices») = H",
			"injective_on(«indices», σ)",
		},
		Conclusion: "field_norm(field_ring(L), K, x) = " +
			"module_sum(L.mul, L.one, H, λp:permutation(A). permutation_map(p, x))",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(L), K)"},
			{Name: "space", Text: "regular_module(field_ring(L))"},
			{Name: "indices", Text: "{i:num | i < n}"},
			{Name: "basis", Text: "{e(i):A | i:num | i < n}"},
			{Name: "evaluation", Text: "λi:num. λj:num. " +
				"    COND(i < n ∧ j < n, permutation_map(σ(j), e(i)), L.zero)"},
			{Name: "matrixOfMul", Text: "module_basis_matrix(«scalars», «space», n, e, L.mul(x))"},
			{Name: "conjugates", Text: "λi:num. λj:num. COND(i < n ∧ i = j, permutation_map(σ(i), x), L.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		intertwines := ctx.Lemma(Statement{
			Binders: "∀L:field_on(A). ∀K:set(A). ∀x:A. ∀n:num. ∀e:(num → A). ∀σ:(num → permutation(A)).",
			Hypotheses: []string{
				"subfield(L, K)",
				"x ∈ L.carrier",
				"indexed_module_basis(«scalars», «space», n, e)",
				"∀j:num. j < n ⇒ σ(j) ∈ field_automorphisms(L, K, L.carrier)",
			},
			Conclusion: "matrix_product(field_ring(L), n, transpose(«matrixOfMul»), «evaluation») = " +
				"matrix_product(field_ring(L), n, «evaluation», «conjugates»)",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			K *Expr[Set[A]],
			x *Expr[A],
			n *Expr[Nat],
			e *Arrow[Nat, A],
			σ *Arrow[Nat, Permutation[A]],
			given Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("L")
			scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
			space := a.TermAs[module_record.ModuleOps[A, A]]("«space»")
			idx := a.TermAs[Set[Nat]]("«indices»")
			carrier := a.TermAs[Set[A]]("L.carrier")
			P := a.TermAs[Fun2[Nat, Nat, A]]("«evaluation»")
			T := a.TermAs[Fun2[Nat, Nat, A]]("«matrixOfMul»")
			Tt := a.TermAs[Fun2[Nat, Nat, A]]("transpose(«matrixOfMul»)")
			D := a.TermAs[Fun2[Nat, Nat, A]]("«conjugates»")
			ring := field.RingOn.Read(L)
			finite := num_segment.FiniteBelowStrict.At(n)
			add := a.TermAs[Op[A]]("L.add")
			zero := a.TermAs[A]("L.zero")
			automorphisms := a.Conjuncts(
				given,
				"K is a subfield of L",
				"x lies in L",
				"e is a K-basis of L",
				"each σ(j) is an automorphism of L fixing K")[3]
			fields := a.Have(
				"both K and L are subfields of L",
				"subfield(L, L.carrier) ∧ K ⊆ L.carrier",
				By(given, field.SubfieldSubset.At(ambient, K), field.CarrierSubfield.Read(L)))
			spaceOn := a.Have(
				"L is a module over K",
				"module_on(«scalars», «space»)",
				By(given, field_extension.SubfieldScalars.Read(L).At(K)))
			spaceOps := a.Have(
				"the module uses the operations of L",
				"«space».carrier = L.carrier ∧ «space».zero = L.zero ∧ «space».add = L.add ∧ «space».smul = L.mul",
				Simp(Fwd(module_record.RegularModuleDef), Fwd(field.FieldRingDef)),
				Basic())
			basisIn := a.Have(
				"the basis vectors lie in L",
				"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
				By(given, spaceOps, linear_independence.IndexedBasisInCarrier))
			scaledIn := a.Have(
				"multiplying basis vectors by x keeps them in L",
				"∀i:num. i < n ⇒ x * e(i) ∈ «space».carrier",
				By(given, basisIn, spaceOps, comm_ring.MulIn.Read(ring)))
			overK := a.Have(
				"the multiplication matrix has coefficients in K",
				"matrix_over(«scalars», n, «matrixOfMul»)",
				By(
					spaceOn,
					given,
					scaledIn,
					linear_determinant.ModuleBasisMatrixAsChange.At(
						scalars, space, n, e, a.TermAs[Fun[A, A]]("L.mul(x)")),
					linear_determinant.BasisChangeMatrixOver.At(
						scalars, space, n, e, a.TermAs[Fun[Nat, A]]("λi:num. x * e(i)"))))
			ringK := a.Have(
				"K is a commutative ring with the scalar operations",
				"comm_ring_on(«scalars»)",
				By(given, field.SubfieldCommRing.Read(L).At(K)))
			coefficients := a.Have(
				"each matrix coefficient lies in K",
				"∀i j:num. «matrixOfMul»(i,j) ∈ K",
				By(given, overK, matrix.MatrixOverEntries.Read(ringK).At(n, T)))
			scalarZero := a.Have(
				"the scalar ring uses the field zero",
				"«scalars».zero = L.zero",
				Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
				Basic())
			padding := a.Have(
				"the multiplication matrix is padded with the zero of L",
				"matrix⟨n,n⟩(L.zero, «matrixOfMul»)",
				By(scalarZero, overK, matrix.MatrixOverDef.AsFact().At(scalars, n, T)))
			transposeOver := a.Have(
				"the transposed multiplication matrix is over L",
				"matrix_over(field_ring(L), n, transpose(«matrixOfMul»))",
				Simp(Fwd(matrix.MatrixOverDef)),
				BySets(
					fields,
					coefficients,
					padding,
					matrix.TransposeMatrix.AsFact().At(zero, n, n, T),
					matrix.TransposeDef))
			conjugatesIn := a.Have(
				"the conjugates of x belong to L",
				"∀i:num. i < n ⇒ permutation_map(σ(i), x) ∈ L.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"the enumerated automorphism preserves L",
						BySets(
							given,
							below,
							field_automorphism.AutomorphismMapsInto.At(
								ambient, K, carrier, b.TermAs[Permutation[A]]("σ(i)"), x)))
				}))
			diagOver := a.Have(
				"the diagonal matrix of conjugates is over L",
				"matrix_over(field_ring(L), n, «conjugates»)",
				Simp(
					Fwd(matrix.MatrixOverDef),
					Fwd(matrix.MatrixDef),
					Fwd(vec_space.VecDef),
					Fwd(vec_space.VecZeroDef),
					Rev(nat_order.NotLessThan)),
				By(conjugatesIn, comm_ring.ZeroIn.Read(ring)))
			values := a.Have(
				"the automorphisms carry the basis vectors into L",
				"∀i j:num. i < n ∧ j < n ⇒ permutation_map(σ(j), e(i)) ∈ L.carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					below := b.Assume()
					b.Show(
						"the automorphism σ(j) preserves L",
						BySets(
							below,
							basisIn.At(i),
							automorphisms.At(j),
							field_automorphism.AutomorphismMapsInto.At(
								ambient, K, carrier, b.TermAs[Permutation[A]]("σ(j)"), b.TermAs[A]("e(i)"))))
				}))
			evaluationOver := a.Have(
				"the padded evaluation matrix is over L",
				"matrix_over(field_ring(L), n, «evaluation»)",
				Simp(
					Fwd(matrix.MatrixOverDef),
					Fwd(matrix.MatrixDef),
					Fwd(vec_space.VecDef),
					Fwd(vec_space.VecZeroDef),
					Rev(nat_order.NotLessThan)),
				By(values))
			evalEntries := a.Have(
				"every evaluation matrix entry lies in L",
				"∀i j:num. «evaluation»(i,j) ∈ L.carrier",
				By(evaluationOver, matrix.MatrixOverEntries.Read(ring).At(n, P)))
			diagEntries := a.Have(
				"every diagonal matrix entry lies in L",
				"∀i j:num. «conjugates»(i,j) ∈ L.carrier",
				By(diagOver, matrix.MatrixOverEntries.Read(ring).At(n, D)))
			productsOver := a.Have(
				"both matrix products are over L",
				"matrix_over(field_ring(L), "+
					"    n, "+
					"    matrix_product(field_ring(L), n, transpose(«matrixOfMul»), «evaluation»)) ∧ "+
					"matrix_over(field_ring(L), n, matrix_product(field_ring(L), n, «evaluation», «conjugates»))",
				By(
					evaluationOver,
					transposeOver,
					diagOver,
					matrix.MatrixProductOver.Read(ring).At(n, Tt, P),
					matrix.MatrixProductOver.Read(ring).At(n, P, D)))
			basisImage := a.Have(
				"the indexed basis set is the image of its enumeration",
				"image(e, «indices») = «basis»",
				BySets())
			a.Do(Funext())
			i := a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			active := a.Assuming(
				a.Term("i < n ∧ j < n"),
				"outside the matrix both entries are zero",
				Given(func(c *Argument, off Fact) {
					shape := c.Simplified(
						productsOver,
						Fwd(matrix.MatrixOverDef),
						Fwd(matrix.MatrixDef),
						Fwd(vec_space.VecDef),
						Fwd(vec_space.VecZeroDef))
					c.Cases(c.Term("n ≤ i"))
					c.When(
						"past the last row both rows are zero",
						func(d *Argument, pastRow Fact) {
							d.Show(
								"read both zero rows at j",
								By(pastRow, shape))
						})
					c.Otherwise(
						"otherwise the column index is past n",
						func(d *Argument, row Fact) {
							pastColumn := d.Have(
								"the column index is outside",
								"n ≤ j",
								By(row, off, nat_order.NotLessThan.At(i, n), nat_order.NotLessThan.At(j, n)))
							d.Show(
								"both rows have zero in the padded column",
								By(pastColumn, shape))
						})
				}))
			p := a.TermAs[Permutation[A]]("σ(j)")
			f := a.TermAs[Fun[A, A]]("permutation_map(σ(j))")
			v := a.TermAs[A]("x * e(i)")
			F := a.TermAs[Fun[Nat, A]]("λk:num. «matrixOfMul»(k,i) * e(k)")
			aut := a.Have(
				"the indexed permutation is a K-automorphism",
				"σ(j) ∈ field_automorphisms(L, K, L.carrier)",
				By(active, automorphisms.At(j)))
			linear := a.Have(
				"it is linear over K",
				"module_homomorphism(«scalars», «space», «space», permutation_map(σ(j)))",
				By(
					given,
					fields,
					aut,
					spaceOps,
					module_record.RestrictModuleCarrier.At(space),
					field_automorphism.AutomorphismLinear.Read(L).At(K, carrier, p)))
			laws := a.Simplified(aut, Fwd(field_automorphism.FieldAutomorphismsDef))
			expand := a.Have(
				"the multiplication matrix column expresses x times the basis vector",
				"module_sum(L.add, L.zero, «indices», λk:num. «matrixOfMul»(k,i) * e(k)) = x * e(i)",
				Derive(func(c *Argument) {
					termEq := c.Have(
						"the active matrix coefficient is the indexed basis coordinate",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k ∈ «indices»"},
							Conclusion: "«matrixOfMul»(k,i) * e(k) = " +
								"«space».smul(module_basis_coordinates(«scalars», «space», image(e, «indices»), x * e(i), e(k)), " +
								"    e(k))",
						},
						Simp(Fwd(linear_determinant.ModuleBasisMatrixDef), Fwd(basisImage), Fwd(spaceOps)),
						BySets(active))
					c.Show(
						"apply the indexed basis expansion",
						By(
							active,
							given,
							spaceOn,
							spaceOps,
							scaledIn.At(i),
							termEq,
							module_dimension.IndexedBasisExpansion.At(scalars, space, n, e, v),
							finite_sum.ModuleSumCongruence.At(add, zero, idx, F,
								c.TermAs[Fun[Nat, A]](
									"λk:num. "+
										"    «space».smul( "+
										"        module_basis_coordinates(«scalars», «space», image(e, «indices»), x * e(i), e(k)), "+
										"        e(k))"))))
				}))
			termsIn := a.Have(
				"every summand of that expansion lies in L",
				"∀k:num. k ∈ «indices» ⇒ «matrixOfMul»(k,i) * e(k) ∈ «space».carrier",
				BySets(basisIn, coefficients, fields, comm_ring.MulIn.Read(ring)))
			mapped := a.Have(
				"applying the automorphism passes through the sum",
				"module_sum(L.add, "+
					"    L.zero, "+
					"    «indices», "+
					"    λk:num. permutation_map(σ(j), «matrixOfMul»(k,i) * e(k))) = "+
					"permutation_map(σ(j), x * e(i))",
				By(
					spaceOps,
					linear,
					finite,
					termsIn,
					expand,
					module_homomorphism.HomSum.At(scalars, space, space, f, idx, F)))
			mapTerms := a.Have(
				"the automorphism fixes each scalar coordinate and carries the basis member to its image",
				Statement{
					Binders:    "∀k:num.",
					Hypotheses: []string{"k ∈ «indices»"},
					Conclusion: "permutation_map(σ(j), «matrixOfMul»(k,i) * e(k)) = " +
						"transpose(«matrixOfMul», i, k) * «evaluation»(k,j)",
				},
				Simp(Fwd(matrix.TransposeDef)),
				BySets(active, fields, coefficients, basisIn, laws))
			left := a.Have(
				"the left matrix product entry is the image of the multiplied basis vector",
				"matrix_product(field_ring(L), n, transpose(«matrixOfMul»), «evaluation», i, j) = "+
					"permutation_map(σ(j), x * e(i))",
				Simp(Fwd(matrix.MatrixProductDef)),
				By(
					mapTerms,
					mapped,
					finite_sum.ModuleSumCongruence.At(add, zero, idx,
						a.TermAs[Fun[Nat, A]]("λk:num. permutation_map(σ(j), «matrixOfMul»(k,i) * e(k))"),
						a.TermAs[Fun[Nat, A]]("λk:num. transpose(«matrixOfMul», i, k) * «evaluation»(k,j)"))))
			right := a.Have(
				"the diagonal product selects the term at j",
				"matrix_product(field_ring(L), n, «evaluation», «conjugates», i, j) = "+
					"«evaluation»(i,j) * permutation_map(σ(j),x)",
				Derive(func(c *Argument) {
					term := c.TermAs[Fun[Nat, A]]("λk:num. «evaluation»(i,k) * «conjugates»(k,j)")
					termsIn := c.Have(
						"the products are field elements",
						"∀k:num. k ∈ «indices» ⇒ «evaluation»(i,k) * «conjugates»(k,j) ∈ «space».carrier",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							d.Assume()
							d.Show(
								"multiply two elements of L",
								By(evalEntries.At(i, k), diagEntries.At(k, j), comm_ring.MulIn.Read(ring)))
						}))
					termsOff := c.Have(
						"the right factor is zero off the diagonal",
						"∀k:num. k ∈ «indices» ∧ k ≠ j ⇒ «evaluation»(i,k) * «conjugates»(k,j) = «space».zero",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							unequal := d.Assume()
							d.Show(
								"multiplying by the off-diagonal entry gives zero",
								By(
									unequal,
									evalEntries.At(i, k),
									comm_ring.MulRightZeroOn.Read(ring).AsFact().At(d.TermAs[A]("«evaluation»(i,k)"))))
						}))
					jIn := c.Have(
						"j is one of the sum indices",
						"j ∈ «indices»",
						BySets(active))
					single := c.Have(
						"the sum reduces to the summand at j",
						"module_sum(L.add,L.zero,«indices»,λk:num. «evaluation»(i,k) * «conjugates»(k,j)) = "+
							"«evaluation»(i,j) * «conjugates»(j,j)",
						By(
							spaceOps,
							finite,
							jIn,
							termsIn,
							termsOff,
							finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
								idx, j, term)))
					c.Show(
						"the diagonal entry is the j-th conjugate",
						Simp(Fwd(matrix.MatrixProductDef)),
						By(active, single))
				}))
			a.Show(
				"multiplicativity identifies the two active entries",
				By(
					given,
					active,
					laws,
					basisIn.At(i),
					left,
					right,
					conjugatesIn.At(j),
					evalEntries.At(i, j),
					comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring))))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			K *Expr[Set[A]],
			x *Expr[A],
			n *Expr[Nat],
			e *Arrow[Nat, A],
			H *Expr[Set[Permutation[A]]],
			σ *Arrow[Nat, Permutation[A]],
			given Fact,
		) {
			ambient := a.TermAs[FieldOps[A]]("L")
			R := a.TermAs[module_record.RingOps[A]]("field_ring(L)")
			scalars := a.TermAs[module_record.RingOps[A]]("«scalars»")
			space := a.TermAs[module_record.ModuleOps[A, A]]("«space»")
			idx := a.TermAs[Set[Nat]]("«indices»")
			carrier := a.TermAs[Set[A]]("L.carrier")
			id := a.TermAs[Fun[A, A]]("λu:A. u")
			P := a.TermAs[Fun2[Nat, Nat, A]]("«evaluation»")
			T := a.TermAs[Fun2[Nat, Nat, A]]("«matrixOfMul»")
			Tt := a.TermAs[Fun2[Nat, Nat, A]]("transpose(«matrixOfMul»)")
			D := a.TermAs[Fun2[Nat, Nat, A]]("«conjugates»")
			ring := field.RingOn.Read(L)
			domain := integral_domain.FieldIntegralDomain.Read(L)
			finite := num_segment.FiniteBelowStrict.At(n)
			mul := a.TermAs[Op[A]]("L.mul")
			zero := a.TermAs[A]("L.zero")
			one := a.TermAs[A]("L.one")
			fields := a.Have(
				"both K and L are subfields of L",
				"subfield(L, L.carrier) ∧ K ⊆ L.carrier",
				By(given, field.SubfieldSubset.At(ambient, K), field.CarrierSubfield.Read(L)))
			spaceOn := a.Have(
				"L is a module over K",
				"module_on(«scalars», «space»)",
				By(given, field_extension.SubfieldScalars.Read(L).At(K)))
			spaceOps := a.Have(
				"the module uses the operations of L",
				"«space».carrier = L.carrier ∧ «space».zero = L.zero ∧ «space».add = L.add ∧ «space».smul = L.mul",
				Simp(Fwd(module_record.RegularModuleDef), Fwd(field.FieldRingDef)),
				Basic())
			square := a.Have(
				"the evaluation matrix is nonsingular over L",
				"matrix_over(field_ring(L), n, «evaluation») ∧ "+
					"determinant(field_ring(L), n, «evaluation») ≠ L.zero",
				By(L, given, At(basisEvaluationNonsingular, ambient, K, n, e, H, σ)))
			basisIn := a.Have(
				"the basis vectors lie in L",
				"∀i:num. i < n ⇒ e(i) ∈ L.carrier",
				By(given, spaceOps, linear_independence.IndexedBasisInCarrier))
			scaledIn := a.Have(
				"multiplying basis vectors by x keeps them in L",
				"∀i:num. i < n ⇒ x * e(i) ∈ «space».carrier",
				By(given, basisIn, spaceOps, comm_ring.MulIn.Read(ring)))
			overK := a.Have(
				"the multiplication matrix has coefficients in K",
				"matrix_over(«scalars», n, «matrixOfMul»)",
				By(
					spaceOn,
					given,
					scaledIn,
					linear_determinant.ModuleBasisMatrixAsChange.At(
						scalars, space, n, e, a.TermAs[Fun[A, A]]("L.mul(x)")),
					linear_determinant.BasisChangeMatrixOver.At(
						scalars, space, n, e, a.TermAs[Fun[Nat, A]]("λi:num. x * e(i)"))))
			ringK := a.Have(
				"K is a commutative ring with the scalar operations",
				"comm_ring_on(«scalars»)",
				By(given, field.SubfieldCommRing.Read(L).At(K)))
			coefficients := a.Have(
				"each matrix coefficient lies in K",
				"∀i j:num. «matrixOfMul»(i,j) ∈ K",
				By(given, overK, matrix.MatrixOverEntries.Read(ringK).At(n, T)))
			scalarZero := a.Have(
				"the scalar ring uses the field zero",
				"«scalars».zero = L.zero",
				Simp(Fwd(module_record.RestrictRingDef), Fwd(field.FieldRingDef)),
				Basic())
			padding := a.Have(
				"the multiplication matrix is padded with the zero of L",
				"matrix⟨n,n⟩(L.zero, «matrixOfMul»)",
				By(scalarZero, overK, matrix.MatrixOverDef.AsFact().At(scalars, n, T)))
			overL := a.Have(
				"the same matrix is over L",
				"matrix_over(field_ring(L), n, «matrixOfMul»)",
				Simp(Fwd(matrix.MatrixOverDef)),
				BySets(fields, coefficients, padding))
			transposeOver := a.Have(
				"the transposed multiplication matrix is over L",
				"matrix_over(field_ring(L), n, transpose(«matrixOfMul»))",
				Simp(Fwd(matrix.MatrixOverDef)),
				BySets(
					fields,
					coefficients,
					padding,
					matrix.TransposeMatrix.AsFact().At(zero, n, n, T),
					matrix.TransposeDef))
			detNorm := a.Have(
				"the determinant of the transposed multiplication matrix is the norm",
				"determinant(field_ring(L), n, transpose(«matrixOfMul»)) = field_norm(field_ring(L), K, x)",
				By(
					given,
					overK,
					overL,
					ring_homomorphism.SubfieldInclusionHom.Read(L).At(K),
					field_norm.FieldNormFromBasis.Read(L).AsFact().At(K, x, n, e),
					determinant.DeterminantRingMap.At(scalars, R, id, n, T),
					determinant.DeterminantTranspose.Read(ring).At(n, T)))
			automorphisms := a.Have(
				"each enumerated permutation is a K-automorphism of L",
				"∀i:num. i < n ⇒ σ(i) ∈ field_automorphisms(L, K, L.carrier)",
				BySets(given))
			conjugatesIn := a.Have(
				"the conjugates of x belong to L",
				"∀i:num. i < n ⇒ permutation_map(σ(i), x) ∈ L.carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"the enumerated automorphism preserves L",
						BySets(
							given,
							below,
							automorphisms.At(i),
							field_automorphism.AutomorphismMapsInto.At(
								ambient, K, carrier, b.TermAs[Permutation[A]]("σ(i)"), x)))
				}))
			diagOver := a.Have(
				"the diagonal matrix of conjugates is over L",
				"matrix_over(field_ring(L), n, «conjugates»)",
				Simp(
					Fwd(matrix.MatrixOverDef),
					Fwd(matrix.MatrixDef),
					Fwd(vec_space.VecDef),
					Fwd(vec_space.VecZeroDef),
					Rev(nat_order.NotLessThan)),
				By(conjugatesIn, comm_ring.ZeroIn.Read(ring)))
			diag := a.Have(
				"the diagonal matrix has determinant equal to the product of the conjugates",
				"determinant(field_ring(L), n, «conjugates») = "+
					"module_sum(L.mul, L.one, H, λp:permutation(A). permutation_map(p,x))",
				Derive(func(b *Argument) {
					below := b.Have(
						"the conjugates matrix vanishes below the diagonal",
						"∀i j:num. j < i ∧ i < n ⇒ «conjugates»(i,j) = L.zero",
						ByArith())
					det := b.Have(
						"its determinant is the product of the diagonal entries",
						"determinant(field_ring(L), n, «conjugates») = "+
							"module_sum(L.mul, L.one, «indices», λi:num. «conjugates»(i,i))",
						By(diagOver, below, determinant.DeterminantTriangular.Read(ring).At(n, D)))
					same := b.Have(
						"the diagonal entries give the conjugates in indexed order",
						"∀i:num. i ∈ «indices» ⇒ «conjugates»(i,i) = permutation_map(σ(i), x)",
						BySets())
					b.Show(
						"reindex the product by the enumerated automorphisms",
						By(
							given,
							finite,
							det,
							same,
							conjugatesIn,
							finite_sum.ModuleSumCongruence.At(mul, one, idx,
								b.TermAs[Fun[Nat, A]]("λi:num. «conjugates»(i,i)"),
								b.TermAs[Fun[Nat, A]]("λi:num. permutation_map(σ(i),x)")),
							finite_sum.ModuleSumImage.Read(comm_ring.MulMonoidOn.Read(ring)).At(
								idx, σ, b.TermAs[Fun[Permutation[A], A]]("λp:permutation(A). permutation_map(p,x)"))))
				}))
			factor := a.Have(
				"the determinants of the two products are equal",
				"determinant(field_ring(L), n, «evaluation») * "+
					"determinant(field_ring(L), n, transpose(«matrixOfMul»)) = "+
					"determinant(field_ring(L), n, «evaluation») * determinant(field_ring(L), n, «conjugates»)",
				By(
					square,
					diagOver,
					transposeOver,
					L,
					given,
					automorphisms,
					At(intertwines, ambient, K, x, n, e, σ),
					determinant.DeterminantMultiplicative.Read(ring).At(n, Tt, P),
					determinant.DeterminantMultiplicative.Read(ring).At(n, P, D),
					determinant.DeterminantInCarrier.Read(ring).At(n, P),
					determinant.DeterminantInCarrier.Read(ring).At(n, Tt),
					comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring))))
			a.Show(
				"cancelling the nonzero determinant of P leaves det "+
					"Tᵀ = det D: the norm is the product of the conjugates",
				By(
					square,
					diagOver,
					transposeOver,
					factor,
					detNorm,
					diag,
					determinant.DeterminantInCarrier.Read(ring).At(n, P),
					determinant.DeterminantInCarrier.Read(ring).At(n, D),
					determinant.DeterminantInCarrier.Read(ring).At(n, Tt),
					integral_domain.MulCancelLeft.Read(domain).AsFact().At(
						a.TermAs[A]("determinant(field_ring(L), n, «evaluation»)"),
						a.TermAs[A]("determinant(field_ring(L), n, transpose(«matrixOfMul»))"),
						a.TermAs[A]("determinant(field_ring(L), n, «conjugates»)"))))
		})
	}),
})}

// GaloisNormProduct — in a finite Galois extension L of K the norm of x ∈ L
// is the product of its conjugates, N(x) = ∏ σ(x) over the automorphisms σ
// of L fixing K, and lies in K. The automorphisms are as many as the degree
// [L : K], so enumerated alongside an indexed K-basis they diagonalize
// multiplication by x.
var GaloisNormProduct = galoisNormProductThm{family.Add(registry.ProofEntry{
	Name: "GaloisNormProduct",
	Key:  "prop_89c68e08746fca68",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K L:set(A). ∀x:A.",
		Hypotheses: []string{"subfield(M, K)", "subfield(M, L)", "K ⊆ L", "galois_over(M, K, L)", "x ∈ L"},
		Conclusion: "field_norm(restrict_ring(field_ring(M), L), K, x) = " +
			"module_sum(M.mul, " +
			"    M.one, " +
			"    field_automorphisms(M, K, L), " +
			"    λp:permutation(A). permutation_map(p, x)) ∧ " +
			"field_norm(restrict_ring(field_ring(M), L), K, x) ∈ K",
		Abbrev: Abbrev{
			{Name: "scalars", Text: "restrict_ring(field_ring(restrict_field(M, L)), K)"},
			{Name: "space", Text: "regular_module(field_ring(restrict_field(M, L)))"},
			{Name: "indices", Text: "{i:num | i < extension_degree(M, K, L)}"},
		},
	}, func(a *Argument, M field.FieldFact[on.M], K, L *Expr[Set[A]], x *Expr[A], given Fact) {
		ambient := a.TermAs[FieldOps[A]]("M")
		top := a.TermAs[FieldOps[A]]("restrict_field(M, L)")
		H := a.TermAs[Set[Permutation[A]]]("field_automorphisms(M, K, L)")
		idx := a.TermAs[Set[Nat]]("«indices»")
		deg := a.TermAs[Nat]("extension_degree(M, K, L)")
		ops := a.Have(
			"restriction changes only the carrier to L",
			"restrict_field(M, L).carrier = L ∧ "+
				"restrict_field(M, L).add = M.add ∧ "+
				"restrict_field(M, L).mul = M.mul ∧ "+
				"restrict_field(M, L).one = M.one",
			Simp(
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldAddDef),
				Fwd(field.FieldMulDef),
				Fwd(field.FieldOneDef)),
			Basic())
		structures := a.Have(
			"L is a field and K is a subfield of it",
			"field_on(restrict_field(M, L)) ∧ subfield(restrict_field(M, L), K)",
			By(M, given, field.SubfieldFieldOn.At(ambient, L), field.SubfieldRestrict.At(ambient, L, K)))
		finite := a.Have(
			"L is a finite extension",
			"finite_extension(M,K,L)",
			By(given, GaloisOverDef.At(ambient, K, L)))
		moduleRecords := a.Have(
			"the same scalar and vector records define the extension dimension",
			"«scalars» = restrict_ring(field_ring(M), K) ∧ "+
				"«space» = restrict_module(regular_module(field_ring(M)), L)",
			By(
				Normalized,
				field.RestrictFieldRecords.At(ambient, L, K),
				field.RestrictFieldRing.At(ambient, L),
				module_record.RegularModuleRestrict.At(a.TermAs[module_record.RingOps[A]]("field_ring(M)"), L)))
		e, indexed := a.ObtainAs[Fun[Nat, A]](
			"a basis of L over K indexed by the numbers below the extension degree",
			"∃e:(num → A). indexed_module_basis(«scalars», «space», extension_degree(M, K, L), e)",
			By(Normalized, given, finite, moduleRecords, field_extension.DegreeIndexedBasis.Read(M).At(K, L)),
			Named("e"))
		autSize := a.Have(
			"the Galois automorphisms form a finite set of the same size",
			"finite(field_automorphisms(M, K, L)) ∧ "+
				"card(field_automorphisms(M, K, L)) = extension_degree(M, K, L)",
			By(
				given,
				finite,
				field_automorphism.AutomorphismsBound.Read(M).At(K, L),
				GaloisIffCard.Read(M).At(K, L)))
		σ, enumerates := a.ObtainAs[Fun[Nat, Permutation[A]]](
			"enumerate the automorphisms on the same index set",
			"∃σ:(num → permutation(A)). "+
				"    (∀i:num. i ∈ «indices» ⇒ σ(i) ∈ field_automorphisms(M, K, L)) ∧ "+
				"    (∀p:permutation(A). p ∈ field_automorphisms(M, K, L) ⇒ ∃i:num. i ∈ «indices» ∧ σ(i) = p) ∧ "+
				"    injective_on(«indices», σ)",
			By(
				autSize,
				num_segment.HasSizeBelowStrict.At(deg),
				cardinality.HasSizeDef.At(idx, deg),
				cardinality.CardEqBijection.At(idx, H)),
			Named("σ"))
		image := a.Have(
			"the image of the enumeration is the set of automorphisms",
			"image(σ, «indices») = field_automorphisms(M, K, L)",
			BySets(enumerates))
		transport := a.Have(
			"automorphisms read in L use the same laws as in M",
			"field_automorphisms(M, K, L) ⊆ "+
				"field_automorphisms(restrict_field(M, L), K, restrict_field(M, L).carrier)",
			Simp(
				Fwd(field_automorphism.FieldAutomorphismsDef),
				Fwd(field.RestrictFieldDef),
				Fwd(field.FieldCarrierDef),
				Fwd(field.FieldAddDef),
				Fwd(field.FieldMulDef)),
			BySets())
		a.Show(
			"the norm is read off the basis and the enumeration of the automorphisms",
			SplitConjAll(
				Case(
					"it is the product of the conjugates",
					By(
						structures,
						ops,
						given,
						indexed,
						enumerates,
						image,
						transport,
						field.RestrictFieldRing.At(ambient, L),
						At(normFromIndexedConjugates, top, K, x, deg, e, H, σ))),
				Case(
					"it lies in K, the determinant of a matrix over K",
					By(
						Normalized,
						structures,
						ops,
						given,
						indexed,
						field.RestrictFieldRing.At(ambient, L),
						At(field_norm.FieldNormFromBasis, top, K, x, deg, e)))))
	}),
})}
