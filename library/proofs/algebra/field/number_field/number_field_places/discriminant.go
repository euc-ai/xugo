package number_field_places

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// ScaledBasisDiscriminant — scaling a family e of n elements of the host number
// field by a rational c multiplies its discriminant by c²ⁿ. The scaled family is
// e changed by the rational matrix c·1, of determinant cⁿ, and a change of basis
// multiplies the discriminant by the square of its determinant.
var ScaledBasisDiscriminant = scaledBasisDiscriminantThm{family.Add(registry.ProofEntry{
	Name: "ScaledBasisDiscriminant",
	Key:  "prop_721de5586940b6c1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀n:num. ∀e:(num → complex). ∀c:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"c ∈ rational_image(K)",
			"∀i:num. i < n ⇒ e(i) ∈ K.carrier",
		},
		Conclusion: "basis_discriminant(K, n, λi:num. K.mul(c, e(i))) = " +
			"K.mul(monoid_pow(K.mul, K.one, c, 2 * n), basis_discriminant(K, n, e))",
		Abbrev: Abbrev{
			{Name: "ℚ", Text: "restrict_ring(field_ring(K), rational_image(K))"},
			{Name: "U", Text: "λi:num. λj:num. «ℚ».mul(c, matrix_identity(«ℚ», n, i, j))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		e *Arrow[Nat, Complex],
		c *Expr[Complex],
		host, cRational, eInField Fact,
	) {
		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		subfieldQ := a.Have(
			"ℚ is a subfield of K",
			"subfield(K, rational_image(K))",
			By(numberField, number_field.NumberFieldScalars.Read(fieldK)))
		rationalRing := a.Have(
			"so ℚ is a commutative ring",
			"comm_ring_on(«ℚ»)",
			By(subfieldQ, field.SubfieldCommRing.Read(fieldK).At(Q)))
		ring := a.Have(
			"K is a commutative ring",
			"comm_ring_on(field_ring(K))",
			By(fieldK, field.RingOn))
		cScalar := a.Have(
			"c is a rational scalar",
			"c ∈ «ℚ».carrier",
			By(cRational, module_record.RestrictRingDef))
		cInField := a.Have(
			"c lies in K",
			"c ∈ K.carrier",
			BySets(subfieldQ, cRational, field.SubfieldSubset.At(K, Q)))
		cScalarMember := a.MemberOf[on.Any](c, cScalar)
		cm := a.MemberOf[on.Any](c, cInField)

		change := a.Conjuncts(
			a.Have(
				"c·1 is a rational matrix of determinant cⁿ",
				"matrix_over(«ℚ», n, «U») ∧ "+
					"determinant(«ℚ», n, «U») = K.mul(monoid_pow(K.mul, K.one, c, n), K.one)",
				By(
					cScalar,
					matrix.MatrixIdentityOver.Read(rationalRing).At(n),
					determinant.DeterminantScale.Read(rationalRing).At(
						n,
						cScalarMember,
						a.TermAs[Fun2[Nat, Nat, Complex]]("matrix_identity(«ℚ», n)")),
					determinant.DeterminantIdentity.Read(rationalRing).At(n))),
			"c·1 is a rational matrix",
			"its determinant is cⁿ")
		columns := a.Have(
			"the i-th element of c·e is the combination of e by the i-th column of c·1",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < n",
				},
				Conclusion: "e(i) ∈ K.carrier ∧ " +
					"K.mul(c, e(i)) = " +
					"module_sum(K.add, " +
					"    K.zero, " +
					"    {j:num | j < n}, " +
					"    λj:num. K.mul(e(j), «ℚ».mul(c, matrix_identity(«ℚ», n, j, i))))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				eI := b.Have(
					"e(i) lies in K",
					"e(i) ∈ K.carrier",
					By(below, eInField))
				vanish := b.Have(
					"every other term vanishes",
					"∀y:num. y < n ∧ y ≠ i ⇒ K.mul(e(y), «ℚ».mul(c, matrix_identity(«ℚ», n, y, i))) = K.zero",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("y")
						other := d.Conjuncts(
							d.Assume(),
							"y is below n",
							"y is not i")
						yBelow, distinct := other[0], other[1]
						eY := d.Have(
							"e(y) lies in K",
							"e(y) ∈ K.carrier",
							By(yBelow, eInField))
						d.Show(
							"the identity matrix is zero off the diagonal",
							ByArith(
								ring,
								eY,
								cInField,
								distinct,
								matrix.MatrixIdentityDef,
								module_record.RestrictRingDef,
								field.FieldRingDef))
					}))
				inField := b.Have(
					"every term lies in K",
					"∀y:num. y < n ⇒ K.mul(e(y), «ℚ».mul(c, matrix_identity(«ℚ», n, y, i))) ∈ K.carrier",
					Derive(func(d *Argument) {
						y := d.FixAs[Nat]("y")
						yBelow := d.Assume()
						eY := d.Have(
							"e(y) lies in K",
							"e(y) ∈ K.carrier",
							By(yBelow, eInField))
						entryRational := d.Have(
							"the entry of c·1 is rational",
							"«ℚ».mul(c, matrix_identity(«ℚ», n, y, i)) ∈ rational_image(K)",
							By(change[0], yBelow, below, matrix.MatrixOverDef, module_record.RestrictRingDef))
						entryInField := d.Have(
							"so it lies in K",
							"«ℚ».mul(c, matrix_identity(«ℚ», n, y, i)) ∈ K.carrier",
							BySets(entryRational, subfieldQ, field.SubfieldSubset.At(K, Q)))
						entry := d.MemberOf[on.Any](
							d.TermAs[Complex]("«ℚ».mul(c, matrix_identity(«ℚ», n, y, i))"),
							entryInField)
						eYm := d.MemberOf[on.Any](e.Apply(y), eY)
						d.Show(
							"a product of elements of K lies in K",
							By(comm_ring.MulIn.Read(ring).At(eYm, entry), field.FieldRingDef))
					}))
				diagonal := b.Have(
					"the i-th term is c·e(i)",
					"K.mul(e(i), «ℚ».mul(c, matrix_identity(«ℚ», n, i, i))) = K.mul(c, e(i))",
					ByArith(
						ring,
						eI,
						cInField,
						below,
						matrix.MatrixIdentityDef,
						module_record.RestrictRingDef,
						field.FieldRingDef))
				b.Show(
					"so the sum is its i-th term",
					By(
						eI,
						inField,
						vanish,
						diagonal,
						below,
						num_segment.FiniteBelowStrict.At(n),
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(ring)).At(
							b.TermAs[Set[Nat]]("{j:num | j < n}"),
							i,
							b.TermAs[Fun[Nat, Complex]]("λj:num. K.mul(e(j), «ℚ».mul(c, matrix_identity(«ℚ», n, j, i)))")),
						field.FieldRingDef))
			}))
		changed := a.Have(
			"so the discriminant of c·e is det(c·1)² times that of e",
			"basis_discriminant(K, n, λi:num. K.mul(c, e(i))) = "+
				"K.mul(monoid_pow(K.mul, K.one, determinant(«ℚ», n, «U»), 2), basis_discriminant(K, n, e))",
			By(
				numberField,
				change[0],
				columns,
				discriminant.DiscriminantBasisChange.Read(fieldK).At(
					n,
					e,
					a.TermAs[Fun[Nat, Complex]]("λi:num. K.mul(c, e(i))"),
					a.TermAs[Fun2[Nat, Nat, Complex]]("«U»"))))
		monoid := comm_ring.MulMonoidOn.Read(ring)
		unit := a.Have(
			"cⁿ·1 is cⁿ",
			"K.mul(monoid_pow(K.mul, K.one, c, n), K.one) = monoid_pow(K.mul, K.one, c, n)",
			ByArith(ring, comm_monoid.PowIn.Read(monoid).At(cm, n), field.FieldRingDef))
		a.Show(
			"and (cⁿ)² is c²ⁿ",
			By(
				changed,
				change[1],
				unit,
				comm_monoid.PowPowOn.Read(monoid).At(cm, n, a.TermAs[Nat]("2")),
				nat_arith.MulSym.At(n, a.TermAs[Nat]("2"))))
	}),
})}

// EmbeddingDeterminant — for elements b₀, …, b_{n−1} of the host number field
// K of degree n, and a list u₀, …, u_{n−1} of its embeddings into ℂ, the square
// of the determinant of the matrix (u_i(b_j)) is the discriminant of b. Over ℚ
// there are exactly n embeddings, so the list has no repetition and the trace
// of K over ℚ is the sum over it; the trace matrix (Tr(b_i b_j)) is then EᵀE
// for E the embedding matrix cut to the n × n square, and the determinant is
// multiplicative and unchanged by transposition.
var EmbeddingDeterminant = embeddingDeterminantThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingDeterminant",
	Key:  "prop_edf073a906d90cf9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀u:(num → complex → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"∀j:num. j < nf_degree(K) ⇒ b(j) ∈ K.carrier",
			"image(u, {i:num | i < nf_degree(K)}) = nf_embeddings(K)",
		},
		Conclusion: "determinant(complex_ring, nf_degree(K), «P») * " +
			"determinant(complex_ring, nf_degree(K), «P») = " +
			"basis_discriminant(K, nf_degree(K), b)",
		Abbrev: Abbrev{
			{Name: "P", Text: "λi:num. λj:num. u(i, b(j))"},
			{Name: "E", Text: "λi:num. λj:num. COND(i < nf_degree(K) ∧ j < nf_degree(K), u(i, b(j)), &0)"},
			{Name: "T", Text: "λi:num. λj:num. " +
				"    COND(i < nf_degree(K) ∧ j < nf_degree(K), " +
				"        field_trace(K, rational_image(K), b(i) * b(j)), " +
				"        &0)"},
			{Name: "indices", Text: "{i:num | i < nf_degree(K)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		b *Arrow[Nat, Complex],
		u *Arrow2[Nat, Complex, Complex],
		host, inK, enumerates Fact,
	) {
		n := a.TermAs[Nat]("nf_degree(K)")
		indices := a.TermAs[Set[Nat]]("«indices»")
		carrierK := a.TermAs[Set[Complex]]("K.carrier")
		Q := a.TermAs[Set[Complex]]("rational_image(K)")
		C := a.TermAs[FieldOps[Complex]]("complex_field_ops")
		complexRing := a.TermAs[module_record.RingOps[Complex]]("complex_ring")
		embeddings := a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		inside := a.Have(
			"K is ℂ restricted to its carrier",
			"K = restrict_field(complex_field_ops, K.carrier)",
			By(host, NfHostDef))
		operations := a.Have(
			"so the product and the zero of K are those of ℂ",
			"K.mul = complex_mul ∧ K.zero = &0",
			By(host, HostComplexOperations.At(K)))
		ringK := a.Have(
			"and the ring of K is the ring of ℂ restricted to K",
			"field_ring(K) = restrict_ring(complex_ring, K.carrier)",
			By(inside, field.RestrictFieldRing.At(C, carrierK), complex_field.ComplexFieldRing))
		subfieldK := a.Have(
			"K is a subfield of ℂ",
			"subfield(complex_field_ops, K.carrier)",
			By(
				Normalized,
				inside,
				fieldK,
				field.SubfieldFieldOn.Read(complex_field.FieldOn).At(carrierK),
				set_order.SubsetUniv.At(carrierK)))
		count := a.Have(
			"K has n embeddings into ℂ",
			"finite(nf_embeddings(K)) ∧ card(nf_embeddings(K)) = nf_degree(K)",
			By(host, EmbeddingCount.At(K)))
		indexCount := a.Have(
			"there are n indices below n",
			"finite(«indices») ∧ card(«indices») = nf_degree(K)",
			By(num_segment.FiniteBelowStrict.At(n), num_segment.CardBelowStrict.At(n)))
		injective := a.Have(
			"u lists the n embeddings without repetition",
			"injective_on(«indices», u)",
			By(enumerates, indexCount, count, cardinality.ImageImpInjectiveGen.At(indices, embeddings, u)))

		trace := a.Have(
			"the trace of K over ℚ is the sum of the embeddings u_k",
			Statement{
				Binders: "∀x:complex.",
				Hypotheses: []string{
					"x ∈ K.carrier",
				},
				Conclusion: "field_trace(K, rational_image(K), x) = " +
					"module_sum(complex_add, &0, «indices», λk:num. u(k, x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Complex]("x")
				xInK := c.Assume()
				overEmbeddings := c.Have(
					"the trace of x is the sum of its images under the embeddings of K",
					"field_trace(K, rational_image(K), x) = "+
						"module_sum(complex_add, &0, nf_embeddings(K), λf:(complex → complex). f(x))",
					By(host, xInK, TraceEmbeddingSum.At(K, x)))
				evaluation := c.TermAs[Fun[Fun[Complex, Complex], Complex]]("λf:(complex → complex). f(x)")
				listed := c.Have(
					"the sum over the image of u is the sum over the indices, u being injective",
					"module_sum(complex_add, &0, image(u, «indices»), λf:(complex → complex). f(x)) = "+
						"module_sum(complex_add, &0, «indices», λk:num. u(k, x))",
					By(
						injective,
						indexCount,
						finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)).At(
							indices,
							u,
							evaluation),
						complex_field.ComplexRingDef,
						set_basic.InUniv))
				c.Show(
					"the embeddings are the image of u",
					By(overEmbeddings, listed, enumerates))
			}))
		multiplicative := a.Have(
			"each u_k with k < n carries products in K to products",
			Statement{
				Binders: "∀k:num. ∀x y:complex.",
				Hypotheses: []string{
					"k < nf_degree(K)",
					"x ∈ K.carrier",
					"y ∈ K.carrier",
				},
				Conclusion: "u(k, x * y) = u(k, x) * u(k, y)",
			},
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				x := c.FixAs[Complex]("x")
				y := c.FixAs[Complex]("y")
				parts := c.Conjuncts(
					c.Assume(),
					"k is below n",
					"x lies in K",
					"y lies in K")
				listed := c.Have(
					"u_k is one of the embeddings of K",
					"u(k) ∈ nf_embeddings(K)",
					By(parts[0], enumerates, set_image.FunInImage.At(u, indices, k)))
				homomorphism := c.Conjuncts(
					c.Simplified(listed, Fwd(NfEmbeddingsDef)),
					"u_k is a ring homomorphism from K into ℂ",
					"vanishing off K")[0]
				c.Show(
					"a ring homomorphism keeps products",
					By(
						Normalized,
						homomorphism,
						parts[1],
						parts[2],
						operations,
						ring_homomorphism.MapMul.Read(homomorphism).AsFact().At(x, y)))
			}))

		matrixE := a.Have(
			"E is an n × n matrix over ℂ",
			"matrix_over(complex_ring, nf_degree(K), «E»)",
			Simp(
				Fwd(matrix.MatrixOverEntries.Read(complex_field.CommRingOn)),
				Fwd(complex_field.ComplexRingDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		matrixTransposeE := a.Have(
			"and so is its transpose",
			"matrix_over(complex_ring, nf_degree(K), transpose(«E»))",
			Simp(
				Fwd(matrix.MatrixOverEntries.Read(complex_field.CommRingOn)),
				Fwd(complex_field.ComplexRingDef),
				Fwd(matrix.TransposeDef)),
			By(set_basic.InUniv, nat_order.NotLessThan))
		entries := a.Have(
			"the entries of EᵀE are the traces Tr(b_i b_j)",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < nf_degree(K)",
					"j < nf_degree(K)",
				},
				Conclusion: "matrix_product(complex_ring, nf_degree(K), transpose(«E»), «E», i, j) = " +
					"field_trace(K, rational_image(K), b(i) * b(j))",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				below := c.Conjuncts(
					c.Assume(),
					"i is below n",
					"j is below n")
				bi, bj := b.Apply(i), b.Apply(j)
				product := c.TermAs[Complex]("b(i) * b(j)")
				inField := c.Have(
					"b_i, b_j and their product lie in K",
					"b(i) ∈ K.carrier ∧ b(j) ∈ K.carrier ∧ b(i) * b(j) ∈ K.carrier",
					By(below[0], below[1], inK.At(i), inK.At(j), subfieldK, field.SubfieldMul.At(C, carrierK, bi, bj)))
				termwise := c.Have(
					"below n, the k-th term E(k, i)·E(k, j) is u_k(b_i b_j)",
					"∀k:num. k ∈ «indices» ⇒ «E»(k, i) * «E»(k, j) = u(k, b(i) * b(j))",
					Derive(func(d *Argument) {
						k := d.FixAs[Nat]("k")
						kBelow := d.Assume()
						d.Show(
							"u_k is multiplicative on K",
							By(kBelow, below[0], below[1], inField, multiplicative.At(k, bi, bj)))
					}))
				c.Show(
					"so the entry is the sum of the u_k at b_i b_j, which is the trace",
					Simp(Fwd(matrix.MatrixProductDef), Fwd(matrix.TransposeDef), Fwd(complex_field.ComplexRingDef)),
					By(
						termwise,
						inField,
						trace.At(product),
						finite_sum.ModuleSumCongruence.At(
							c.TermAs[Op[Complex]]("complex_add"),
							c.TermAs[Complex]("&0"),
							indices,
							c.TermAs[Fun[Nat, Complex]]("λk:num. «E»(k, i) * «E»(k, j)"),
							c.TermAs[Fun[Nat, Complex]]("λk:num. u(k, b(i) * b(j))"))))
			}))
		P := a.TermAs[Fun2[Nat, Nat, Complex]]("«P»")
		E := a.TermAs[Fun2[Nat, Nat, Complex]]("«E»")
		T := a.TermAs[Fun2[Nat, Nat, Complex]]("«T»")
		transposeE := a.TermAs[Fun2[Nat, Nat, Complex]]("transpose(«E»)")
		gram := a.TermAs[Fun2[Nat, Nat, Complex]](
			"matrix_product(complex_ring, nf_degree(K), transpose(«E»), «E»)")
		ringOfK := a.TermAs[module_record.RingOps[Complex]]("field_ring(K)")

		a.Show(
			"det P · det P is the discriminant of b",
			CalcEq(
				Leg(
					a.TermAs[Complex](
						"determinant(complex_ring, nf_degree(K), «E») * determinant(complex_ring, nf_degree(K), «E»)"),
					"P and E agree on the n × n square",
					By(determinant.DeterminantSquareAgree.At(complexRing, n, P, E))),
				Leg(
					a.TermAs[Complex](
						"determinant(complex_ring, "+
							"    nf_degree(K), "+
							"    matrix_product(complex_ring, nf_degree(K), transpose(«E»), «E»))"),
					"the determinant is multiplicative and unchanged by transposition",
					By(
						matrixE,
						matrixTransposeE,
						determinant.DeterminantMultiplicative.Read(complex_field.CommRingOn).At(n, transposeE, E),
						determinant.DeterminantTranspose.Read(complex_field.CommRingOn).At(n, E))),
				Leg(
					a.TermAs[Complex]("determinant(complex_ring, nf_degree(K), «T»)"),
					"EᵀE and T agree on the n × n square",
					By(entries, determinant.DeterminantSquareAgree.At(complexRing, n, gram, T))),
				FinalLeg(
					"the discriminant of b is det T taken over ℚ, which is det T taken over ℂ",
					Simp(Fwd(discriminant.DiscriminantDef)),
					By(
						operations,
						ringK,
						determinant.DeterminantRestrictRing.At(ringOfK, Q, n, T),
						determinant.DeterminantRestrictRing.At(complexRing, carrierK, n, T))),
			))
	}),
})}
