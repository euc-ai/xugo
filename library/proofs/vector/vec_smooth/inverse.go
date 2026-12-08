// inverse.go — local smooth inverses and the estimates that give them.

package vec_smooth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/inverse_function"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// SmoothInverseFunction — a smooth map with nonzero Jacobian
// determinant at a point is a diffeomorphism on open neighborhoods of
// the point and its image. The derivative of the local inverse is the
// inverse Jacobian action at each point. Its smooth matrix entries
// supply the partial derivatives needed to increase the inverse's class.
var SmoothInverseFunction = smoothInverseFunctionThm{family.Add(registry.ProofEntry{
	Name: "SmoothInverseFunction",
	Key:  "prop_6502d9680c09cad6",
	Build: family.Sections(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀a:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, n⟩(U, f)",
			"a ∈ U",
			"vec_jacobian_determinant⟨n⟩(f, a) ≠ &0",
		},
		Conclusion: "∃V W:set(num → real). " +
			"    V ∈ euclidean_topology(n) ∧ " +
			"    W ∈ euclidean_topology(n) ∧ " +
			"    a ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    vec_diffeomorphic_map⟨n⟩(V, W, f)",
		Abbrev: Abbrev{
			{Name: "jacobians", Text: "λx:(num → real). vec_jacobian_matrix⟨n, n⟩(f, x)"},
			{Name: "jacobianInverses", Text: "λx:(num → real). " +
				"    matrix_inverse(real_field_ops, n, vec_jacobian_matrix⟨n, n⟩(f, x))"},
			{Name: "inverseActions", Text: "λx:(num → real). " +
				"    matrix_act⟨n⟩(matrix_inverse(real_field_ops, n, vec_jacobian_matrix⟨n, n⟩(f, x)))"},
			{Name: "determinants", Text: "λx:(num → real). " +
				"    determinant(real_ring, n, vec_jacobian_matrix⟨n, n⟩(f, x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type point = Fun[Nat, Real]
		type vmap = Fun[point, point]
		type scalar = Fun[point, Real]
		type matrices = Fun3[point, Nat, Nat, Real]
		type domain = Set[point]
		type topology = Set[domain]
		type planeMatrix = Fun2[Nat, Nat, Real]

		smoothEntries := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀i j:num.",
			Hypotheses: []string{"vec_smooth_map_on⟨n, n⟩(U, f)", "i < n", "j < n"},
			Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). «jacobians»(x, i, j))",
		}, func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			smooth Fact,
			i, j *Expr[Nat],
			active Fact,
		) {
			entry := a.Have(
				"the active entry is a partial derivative",
				"(λx:(num → real). «jacobians»(x, i, j)) = partial_derivative(λx:(num → real). f(x, i), j)",
				Simp(Fwd(JacobianMatrixDef)),
				Funext(),
				StripQuant(),
				Refl())
			a.Do(entry.Rw(), Simp(Fwd(SmoothOnDef)))
			k := a.FixAs[Nat]("k")
			coord := a.TermAs[scalar]("λx:(num → real). f(x, i)")
			class := a.Have(
				"the coordinate is of class Cᵏ⁺¹",
				"vec_continuously_differentiable_on⟨n⟩(U, suc(k), λx:(num → real). f(x, i))",
				By(smooth, active, At(SmoothMapOnDef, n, n, U, f), SmoothOnDef.At(n, U, coord)))
			a.Show(
				"its partial derivative is therefore of class Cᵏ",
				By(class, active, ContinuouslyDifferentiablePartial.At(n, U, k, coord, j)))
		})

		basisBound := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀L:((num → real) → num → real). ∀b:real.",
			Hypotheses: []string{
				"vec_linear(L)",
				"∀i j:num. i < n ∧ j < n ⇒ |L(basis_vector(j), i)| ≤ b",
			},
			Conclusion: "vec_op_norm⟨n, n⟩(L) ≤ &n * (&n * b)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			L *VecFun[Real, DimN, DimN],
			b *Expr[Real],
			linear, coordinates Fact,
		) {
			below := a.TermAs[Set[Nat]]("{j:num | j < n}")
			estimate := a.Have(
				"each basis image has norm at most n times the coordinate bound",
				"∀j:num. j < n ⇒ ‖L(basis_vector(j))‖_n ≤ &n * b",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					jBelow := c.Assume()
					atColumn := c.Have(
						"each coordinate of this basis image satisfies the bound",
						"∀i:num. i < n ⇒ |L(basis_vector(j), i)| ≤ b",
						By(jBelow, coordinates))
					c.Show(
						"bound the norm by the coordinate estimate",
						By(atColumn, At(euclidean.CoordinateNormBound, n, c.TermAs[point]("L(basis_vector(j))"), b)))
				}))
			termBound := a.Have(
				"the bound holds for the summands on the range",
				"∀j:num. j ∈ {i:num | i < n} ⇒ ‖L(basis_vector(j))‖_n ≤ &n * b",
				BySets(estimate))
			total := a.Have(
				"the total norm of the basis images is at most n times that norm bound",
				"Σ_{j<n} ‖L(basis_vector(j))‖_n ≤ &n * (&n * b)",
				By(
					termBound,
					num_segment.FiniteBelowStrict.At(n),
					num_segment.HasSizeBelowStrict.At(n),
					cardinality.HasSizeDef.At(below, n),
					real_sum.Bound.At(
						below, a.TermAs[Fun[Nat, Real]]("λj:num. ‖L(basis_vector(j))‖_n"), a.TermAs[Real]("&n * b"))))
			a.Show(
				"the total controls the operator norm",
				ByArith(linear, total, At(euclidean.LinearBasisBound, n, n, L)))
		})

		actionAtBasis := ctx.Lemma(Statement{
			Binders:    "∀n i j:num. ∀P:(num → num → real).",
			Hypotheses: []string{"j < n"},
			Conclusion: "matrix_act⟨n⟩(P, basis_vector(j), i) = P(i, j)",
		}, func(a *Argument, n, i, j *Expr[Nat], P *Expr[planeMatrix], below Fact) {
			row := a.VecAs[Real, DimN]("P(i)")
			basis := a.VecAs[Real, DimN]("basis_vector(j)")
			a.Show(
				"pairing the row with the basis vector reads its jth entry",
				By(
					below,
					matrix.MatrixActDef,
					At(dot.Sym.Read(real_ring.CommRing), n, row, basis),
					At(dot.BasisVectorLeft.Read(real_ring.CommRing), n, j, row)))
		})

		inverseAction := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀P:(num → num → real).",
			Hypotheses: []string{
				"matrix_over(real_ring, n, P)",
				"determinant(real_ring, n, P) ≠ &0",
			},
			Conclusion: "vec_inverse_on⟨n⟩(matrix_act⟨n⟩(P), " +
				"    matrix_act⟨n⟩(matrix_inverse(real_field_ops, n, P)))",
		}, func(a *Argument, n *Expr[Nat], P *Arrow2[Nat, Nat, Real], given Fact) {
			hypotheses := a.Conjuncts(
				given,
				"P is a real matrix of size n",
				"its determinant does not vanish")
			realRing := a.TermAs[module_record.RingOps[Real]]("real_ring")
			Q, inverseFormula := a.LetAs[Fun2[Nat, Nat, Real]]("Q", "matrix_inverse(real_field_ops, n, P)")
			fieldMatrix := a.Have(
				"P is a matrix over the underlying ring of the real field",
				"matrix_over(field_ring(real_field_ops), n, P)",
				By(hypotheses[0], real_field.RealFieldRing))
			determinantNonzero := a.Have(
				"P has nonzero determinant in that field",
				"determinant(field_ring(real_field_ops), n, P) ≠ real_field_ops.zero",
				By(Normalized, hypotheses[1], real_field.RealFieldRing, real_field.RealFieldOpsDef))
			inverseProducts := a.Have(
				"the cofactor inverse multiplies with P to the identity on either side",
				"matrix_over(real_ring, n, Q) ∧ "+
					"matrix_product(real_ring, n, P, Q) = matrix_identity(real_ring, n) ∧ "+
					"matrix_product(real_ring, n, Q, P) = matrix_identity(real_ring, n)",
				By(
					fieldMatrix,
					determinantNonzero,
					inverseFormula,
					determinant.MatrixInverse.Read(real_field.FieldOn).At(n, P),
					real_field.RealFieldRing))
			carrier := a.Have(
				"the real ring has the whole real carrier",
				"real_ring.carrier = 𝕌",
				By(real_ring.RealRingDef))
			products := a.Have(
				"both products of the real matrices are the identity",
				"matrix_mul(n, P, Q) = matrix_identity(real_ring, n) ∧ "+
					"matrix_mul(n, Q, P) = matrix_identity(real_ring, n)",
				By(
					Normalized,
					inverseProducts,
					carrier,
					real_ring.CommRingOn,
					matrix.MatrixProductAgrees.At(realRing, n, P, Q),
					matrix.MatrixProductAgrees.At(realRing, n, Q, P)))
			shape := a.Have(
				"the inverse is padded to the same matrix shape",
				"matrix⟨n, n⟩(Q)",
				By(inverseProducts, matrix.MatrixOverDef, real_ring.RealRingDef))
			a.Show(
				"the cofactor matrix gives the inverse linear action",
				Simp(Fwd(vec_derivative.VecInverseOnDef)),
				SplitConjAll(
					Case(
						"the action of the inverse matrix is linear",
						By(At(matrix.MatrixActLinear.Read(real_ring.CommRing), n, Q))),
					Case(
						"the inverse action takes n-vectors to n-vectors",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("h")
							b.Assume()
							b.Do(By(shape, matrix.MatrixActVec.Read(real_ring.CommRing)))
						})),
					Case(
						"applying the inverse action after P gives the input",
						Derive(func(b *Argument) {
							h := b.FixAs[Fun[Nat, Real]]("h")
							vector := b.Assume()
							b.Do(By(
								products,
								At(matrix.MatrixActAssoc.Read(real_ring.CommRing), n, n, Q, P, h),
								matrix.MatrixActIdentity.Read(real_ring.CommRing).At(proof.InhabitFrom(h, vector))))
						})),
					Case(
						"applying P after the inverse action also gives the input",
						Derive(func(b *Argument) {
							h := b.FixAs[Fun[Nat, Real]]("h")
							vector := b.Assume()
							b.Do(By(
								products,
								At(matrix.MatrixActAssoc.Read(real_ring.CommRing), n, n, P, Q, h),
								matrix.MatrixActIdentity.Read(real_ring.CommRing).At(proof.InhabitFrom(h, vector))))
						})),
				))
		})

		actionContinuous := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀a:(num → real). ∀ε:real.",
			Hypotheses: []string{"vec_smooth_map_on⟨n, n⟩(U, f)", "a ∈ U", "vec⟨n⟩(a)", "&0 < ε"},
			Conclusion: "∃δ:real. " +
				"    &0 < δ ∧ " +
				"    (∀y:(num → real). " +
				"        vec⟨n⟩(y) ∧ ‖y - a‖_n < δ ⇒ " +
				"        vec_op_norm⟨n, n⟩(λu:(num → real). " +
				"                matrix_act⟨n⟩(«jacobians»(y), u) - matrix_act⟨n⟩(«jacobians»(a), u)) ≤ " +
				"        ε)",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			a *Vec[Real, DimN],
			ε *Expr[Real],
			smooth, inU, centre, positive Fact,
		) {
			_, JDef := arg.LetAs[matrices]("J", "«jacobians»")
			dist, distDef := arg.LetAs[scalar]("D", "λy:(num → real). ‖y - a‖_n")
			_, scale := arg.LetAs[Real]("N", "&n + &1")
			η, tolerance := arg.LetAs[Real]("η", "ε / (N * N)")
			ηPos := arg.Have(
				"the entrywise tolerance is positive",
				"&0 < η",
				ByArith(scale, tolerance, positive, real_order_ring.NumNonneg.At(n)))
			local := arg.Have(
				"each Jacobian entry changes by less than η in some neighborhood",
				Statement{
					Binders:    "∀i j:num.",
					Hypotheses: []string{"i < n", "j < n"},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ (∀y:(num → real). D(y) < δ ⇒ vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					bounds := b.Assume()
					entry := b.TermAs[scalar]("λy:(num → real). J(y, i, j)")
					entrySmooth := b.Have(
						"this Jacobian entry is smooth",
						"vec_smooth_on⟨n⟩(U, λy:(num → real). J(y, i, j))",
						By(bounds, smooth, JDef, At(smoothEntries, n, U, f)))
					classZero := b.Have(
						"its class zero gives continuity",
						"vec_continuously_differentiable_on⟨n⟩(U, 0, λy:(num → real). J(y, i, j))",
						By(entrySmooth, SmoothOnDef.At(n, U, entry)))
					continuous := b.Have(
						"the entry is continuous at a in U",
						"continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). J(y, i, j), a)",
						By(classZero, inU, ContinuouslyDifferentiableOnDef))
					b.Show(
						"continuity gives a radius for the entrywise tolerance",
						By(continuous, distDef, centre, ηPos, At(euclidean_topology.ContinuousAtEpsilonDelta, n, entry, a)))
				}))
			rows := arg.Have(
				"for each row, finitely many column radii have a common choice",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    (∀y:(num → real). D(y) < δ ⇒ ∀j:num. j < n ⇒ vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					columns := b.Have(
						"each column of this row has a radius",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j < n"},
							Conclusion: "∃δ:real. " +
								"    &0 < δ ∧ (∀y:(num → real). D(y) < δ ⇒ vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η)",
						},
						By(below, local.At(i)))
					b.Show(
						"take a radius common to those columns",
						By(
							columns,
							real_order_ring.CommonRadius.At(
								n,
								dist,
								b.TermAs[Fun2[Nat, point, Bool]](
									"λj:num. λy:(num → real). vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η"))))
				}))
			δ, common := arg.ObtainAs[Real](
				"take a radius common to the finitely many rows",
				"∃δ:real. "+
					"    &0 < δ ∧ "+
					"    (∀y:(num → real). "+
					"        D(y) < δ ⇒ ∀i j:num. i < n ⇒ j < n ⇒ vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η)",
				By(
					rows,
					real_order_ring.CommonRadius.At(
						n,
						dist,
						arg.TermAs[Fun2[Nat, point, Bool]](
							"λi:num. λy:(num → real). ∀j:num. j < n ⇒ vec⟨n⟩(y) ⇒ |J(y, i, j) - J(a, i, j)| < η"))),
				Named("δ"))
			near := arg.Conjuncts(
				common,
				"the common radius is positive",
				"all entries stay within tolerance")
			arg.Take(δ)
			arg.Show(
				"the common radius controls the operator norm",
				SplitConj(
					Case(
						"the radius is positive",
						By(near[0])),
					Case(
						"bound the linear difference on the basis vectors",
						Derive(func(b *Argument) {
							y := b.FixAs[point]("y")
							localY := b.Assume()
							L, LDef := b.LetAs[vmap]("L", "λu:(num → real). matrix_act⟨n⟩(J(y), u) - matrix_act⟨n⟩(J(a), u)")
							linear := b.Have(
								"the difference of the two Jacobian actions is linear",
								"vec_linear(L)",
								LDef.Rw(),
								Simp(
									Fwd(vec_space.SubAddNeg.Read(real_ring.CommRing)),
									Fwd(vec_space.NegIsSmul.Read(real_ring.CommRing))),
								By(
									At(matrix.MatrixActLinear.Read(real_ring.CommRing), n, b.TermAs[planeMatrix]("J(y)")),
									At(matrix.MatrixActLinear.Read(real_ring.CommRing), n, b.TermAs[planeMatrix]("J(a)")),
									At(
										vec_space.LinearAdd.Read(real_ring.CommRing),
										b.TermAs[vmap]("matrix_act⟨n⟩(J(y))"),
										b.TermAs[vmap]("λu:(num → real). -&1 • matrix_act⟨n⟩(J(a), u)")),
									At(
										vec_space.LinearScale.Read(real_ring.CommRing),
										b.TermAs[vmap]("matrix_act⟨n⟩(J(a))"),
										b.TermAs[Real]("-&1"))))
							entries := b.Have(
								"every coordinate of a basis image is within the entrywise tolerance",
								"∀i j:num. i < n ∧ j < n ⇒ |L(basis_vector(j), i)| ≤ η",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									j := c.FixAs[Nat]("j")
									bounds := c.Assume()
									difference := c.Have(
										"evaluate the two Jacobian actions at the basis vector",
										"L(basis_vector(j), i) = J(y, i, j) - J(a, i, j)",
										LDef.Rw(),
										Simp(Fwd(vec_space.VecSubDef)),
										By(
											bounds,
											At(actionAtBasis, n, i, j, c.TermAs[planeMatrix]("J(y)")),
											At(actionAtBasis, n, i, j, c.TermAs[planeMatrix]("J(a)"))))
									c.Show(
										"apply the common entry bound",
										ByArith(bounds, localY, distDef, difference, near[1].At(y, i, j)))
								}))
							rescale := b.Have(
								"the entrywise tolerance times N squared equals ε",
								"N * N * η = ε",
								ByArith(scale, tolerance, real_order_ring.NumNonneg.At(n)))
							product := b.Have(
								"the dimension times the entrywise tolerance is nonnegative",
								"&0 ≤ &n * η",
								ByArith(ηPos, real_order_ring.NumNonneg.At(n)))
							within := b.Have(
								"the two dimension factors keep the bound within ε",
								"&n * (&n * η) ≤ ε",
								ByArith(scale, rescale, product, ηPos))
							normBound := b.Have(
								"the basis coordinate bound controls the operator norm",
								"vec_op_norm⟨n, n⟩(L) ≤ &n * (&n * η)",
								By(linear, entries, At(basisBound, n, L, η)))
							b.Show(
								"the operator norm is at most ε",
								ByArith(LDef, normBound, within))
						}))))
		})

		inverseGerm := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀a:(num → real). ∀s:real.",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨n, n⟩(U, f)",
				"a ∈ U",
				"«determinants»(a) ≠ &0",
				"&0 < s",
			},
			Conclusion: "∃ρ σ:real. ∃g:((num → real) → num → real). " +
				"    &0 < ρ ∧ " +
				"    &0 < σ ∧ " +
				"    g(f(a)) = a ∧ " +
				"    (∀x:(num → real). " +
				"        vec⟨n⟩(x) ∧ ‖x - f(a)‖_n < ρ ⇒ " +
				"        g(x) ∈ U ∧ ‖g(x) - a‖_n < s ∧ ‖g(x) - a‖_n < σ ∧ f(g(x)) = x) ∧ " +
				"    (∀x y:(num → real). " +
				"        vec⟨n⟩(x) ∧ y ∈ U ∧ ‖x - f(a)‖_n < ρ ∧ ‖y - a‖_n < σ ∧ f(y) = x ⇒ y = g(x)) ∧ " +
				"    vec_derivative_at⟨n, n⟩(g, f(a), «inverseActions»(a))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			a *Vec[Real, DimN],
			_ *Expr[Real],
			open, smooth, inU, nonzero, sPos Fact,
		) {
			_, JDef := arg.LetAs[matrices]("J", "«jacobians»")
			D, DDef := arg.LetAs[Fun[point, vmap]]("D", "λy:(num → real). matrix_act⟨n⟩(J(y))")
			F, FDef := arg.LetAs[vmap]("F", "λy:(num → real). COND(y ∈ U, f(y), vec_zero)")
			K, KDef := arg.LetAs[vmap]("K", "matrix_act⟨n⟩(matrix_inverse(real_field_ops, n, J(a)))")
			values := arg.Have(
				"f takes its values in the carrier on U",
				"∀y:(num → real). y ∈ U ⇒ vec⟨n⟩(f(y))",
				By(smooth, At(SmoothMapOnDef, n, n, U, f)))
			vectors := arg.Have(
				"U consists of n-vectors",
				"∀y:(num → real). y ∈ U ⇒ vec⟨n⟩(y)",
				By(open, euclidean_topology.OpenIffNorm))
			centre := arg.Have(
				"the centre is an n-vector",
				"vec⟨n⟩(a)",
				By(inU, vectors.At(a)))
			agrees := arg.Have(
				"the extension agrees with f on U",
				"∀y:(num → real). y ∈ U ⇒ F(y) = f(y)",
				By(FDef))
			FValues := arg.Have(
				"the extension takes values in the carrier everywhere",
				"∀y:(num → real). vec⟨n⟩(y) ⇒ vec⟨n⟩(F(y))",
				By(FDef, values, vec_space.VecZero.At(arg.TermAs[Real]("&0"), n)))
			derivatives := arg.Have(
				"the extension has the original derivative at each point of U",
				"∀y:(num → real). y ∈ U ⇒ vec_derivative_at⟨n, n⟩(F, y, D(y))",
				Derive(func(b *Argument) {
					y := b.VecFixAs[Real, DimN]("y")
					inside := b.Assume()
					t, ball := b.ObtainAs[Real](
						"an open ball at y lies inside U",
						"∃t:real. &0 < t ∧ (∀z:(num → real). vec⟨n⟩(z) ∧ ‖z - y‖_n < t ⇒ z ∈ U)",
						By(open, inside, euclidean_topology.OpenIffNorm.At(n, U)),
						Named("t"))
					radius := b.Conjuncts(
						ball,
						"the radius is positive",
						"the ball lies in U")
					locallyEqual := b.Have(
						"the two maps agree on that ball",
						"∀z:(num → real). vec⟨n⟩(z) ∧ ‖z - y‖_n < t ⇒ F(z) = f(z)",
						By(radius[1], agrees))
					atY := b.Have(
						"f, smooth and so of class C¹ on the open U, has its Jacobian action for derivative at y",
						"vec_derivative_at⟨n, n⟩(f, y, D(y))",
						By(
							Normalized,
							open,
							smooth,
							VecSmoothMapClassOne.At(U, f),
							inside,
							DDef,
							JDef,
							JacobianDerivative.At(U, f, y)))
					b.Show(
						"the derivative transfers across local equality",
						By(
							radius[0],
							locallyEqual,
							atY,
							At(vec_derivative.VecDerivativeLocal, n, n, F, f, b.TermAs[vmap]("D(y)"), y, t)))
				}))
			r, ball := arg.ObtainAs[Real](
				"an open ball at a lies in U",
				"∃r:real. &0 < r ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - a‖_n < r ⇒ y ∈ U)",
				By(open, inU, euclidean_topology.OpenIffNorm.At(n, U)),
				Named("r"))
			ballParts := arg.Conjuncts(
				ball,
				"r is positive",
				"the ball lies in U")
			ballDerivatives := arg.Have(
				"the extension has the stated derivative throughout this ball",
				"∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - a‖_n < r ⇒ vec_derivative_at⟨n, n⟩(F, y, D(y))",
				By(derivatives, ballParts[1]))
			over := arg.Have(
				"the Jacobian at a is a real matrix",
				"matrix_over(real_ring, n, J(a))",
				By(Normalized, JDef, At(JacobianMatrixOver, n, f, a)))
			inverse := arg.Have(
				"the inverse matrix action inverts the derivative at a",
				"vec_inverse_on⟨n⟩(D(a), K)",
				By(
					Normalized,
					DDef,
					JDef,
					KDef,
					over,
					nonzero,
					At(inverseAction, n, arg.TermAs[planeMatrix]("J(a)"))))
			continuity := arg.Have(
				"the derivative field is continuous in operator norm at a",
				Statement{
					Binders:    "∀ε:real.",
					Hypotheses: []string{"&0 < ε"},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ " +
						"    (∀y:(num → real). " +
						"        vec⟨n⟩(y) ∧ ‖y - a‖_n < δ ⇒ vec_op_norm⟨n, n⟩(λv:(num → real). D(y, v) - D(a, v)) ≤ ε)",
				},
				Derive(func(b *Argument) {
					ε := b.FixAs[Real]("ε")
					pos := b.Assume()
					b.Show(
						"apply operator-norm continuity of the Jacobian",
						By(pos, centre, inU, smooth, DDef, JDef, At(actionContinuous, n, U, f, a, ε)))
				}))
			atCentre := arg.Have(
				"the extension agrees at a",
				"F(a) = f(a)",
				By(inU, agrees.At(a)))
			_, σ, g, localInverse := arg.Obtain3(
				"the inverse function theorem supplies the inverse germ",
				"∃ρ σ:real. ∃g:((num → real) → num → real). "+
					"    &0 < ρ ∧ "+
					"    &0 < σ ∧ "+
					"    g(f(a)) = a ∧ "+
					"    (∀x:(num → real). "+
					"        vec⟨n⟩(x) ∧ ‖x - f(a)‖_n < ρ ⇒ vec⟨n⟩(g(x)) ∧ ‖g(x) - a‖_n < σ ∧ F(g(x)) = x) ∧ "+
					"    (∀x y:(num → real). "+
					"        vec⟨n⟩(x) ∧ vec⟨n⟩(y) ∧ ‖x - f(a)‖_n < ρ ∧ ‖y - a‖_n < σ ∧ F(y) = x ⇒ y = g(x)) ∧ "+
					"    vec_derivative_at⟨n, n⟩(g, f(a), K)",
				atCentre.RwRev(),
				By(
					centre,
					ballParts[0],
					FValues,
					ballDerivatives,
					continuity,
					inverse,
					At(inverse_function.InverseFunction, n, F, K, D, a, r)),
				Named("ρ", "σ", "g"))
			local := arg.Conjuncts(
				localInverse,
				"the target radius is positive",
				"the source radius is positive",
				"the inverse sends f(a) to a",
				"the inverse solves the equation",
				"the solution is unique",
				"the derivative at f(a) is K")
			_, tDef := arg.LetAs[Real]("t", "min(r, s)")
			tLimits := arg.Have(
				"choose a positive displacement smaller than both allowances",
				"&0 < t ∧ t ≤ r ∧ t ≤ s",
				ByArith(tDef, ballParts[0], sPos))
			gCont := arg.Have(
				"g is continuous at f(a) by differentiability",
				"vec_continuous_at⟨n, n⟩(g, f(a))",
				By(local[5], At(vec_derivative.VecDerivativeContinuous, n, n, g, K, f.Apply(a))))
			_, gRadius := arg.ObtainAs[Real](
				"near f(a), g stays within t of a",
				"∃δ:real. &0 < δ ∧ (∀x:(num → real). vec⟨n⟩(x) ∧ ‖x - f(a)‖_n < δ ⇒ ‖g(x) - a‖_n < t)",
				By(gCont, local[2], tLimits, At(vec_derivative.VecContinuousAtDef, n, n, g, f.Apply(a))),
				Named("δ"))
			gNear := arg.Conjuncts(
				gRadius,
				"δ is positive",
				"g moves by less than t")
			R, RDef := arg.LetAs[Real]("R", "min(ρ, δ)")
			RLimits := arg.Have(
				"shrink the target radius to meet both restrictions",
				"&0 < R ∧ R ≤ ρ ∧ R ≤ δ",
				ByArith(RDef, local[0], gNear[0]))
			rangeInU := arg.Have(
				"on the smaller target ball, g solves the equation inside U",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"vec⟨n⟩(x)", "‖x - f(a)‖_n < R"},
					Conclusion: "g(x) ∈ U ∧ ‖g(x) - a‖_n < s ∧ ‖g(x) - a‖_n < σ ∧ f(g(x)) = x",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					inBall := b.Assume()
					radii := b.Have(
						"x is within both target radii",
						"‖x - f(a)‖_n < ρ ∧ ‖x - f(a)‖_n < δ",
						ByArith(inBall, RLimits))
					solves := b.Have(
						"g solves the extended equation",
						"vec⟨n⟩(g(x)) ∧ ‖g(x) - a‖_n < σ ∧ F(g(x)) = x",
						By(inBall, radii, local[3].At(x)))
					nearA := b.Have(
						"g(x) is within both source restrictions",
						"‖g(x) - a‖_n < r ∧ ‖g(x) - a‖_n < s",
						ByArith(inBall, radii, tLimits, gNear[1].At(x)))
					member := b.Have(
						"g(x) lies in U",
						"g(x) ∈ U",
						By(solves, nearA, ballParts[1].At(b.TermAs[point]("g(x)"))))
					b.Show(
						"there it solves the original equation",
						By(Normalized, member, solves, nearA, agrees.At(b.TermAs[point]("g(x)"))))
				}))
			unique := arg.Have(
				"the uniqueness clause restricts to the original equation on U",
				"∀x y:(num → real). vec⟨n⟩(x) ∧ y ∈ U ∧ ‖x - f(a)‖_n < R ∧ ‖y - a‖_n < σ ∧ f(y) = x ⇒ y = g(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					y := b.FixAs[point]("y")
					given := b.Assume()
					inLarge := b.Have(
						"the smaller target ball lies in the original one",
						"‖x - f(a)‖_n < ρ",
						ByArith(given, RLimits))
					solves := b.Have(
						"the candidate solves the extended equation",
						"vec⟨n⟩(y) ∧ F(y) = x",
						By(Normalized, given, agrees.At(y), vectors.At(y)))
					b.Show(
						"apply uniqueness for the extension",
						By(given, inLarge, solves, local[4].At(x, y)))
				}))
			arg.Take(R)
			arg.Take(σ)
			arg.Take(g)
			arg.Show(
				"the smaller ball carries the inverse germ with its derivative",
				By(RLimits, local[1], local[2], rangeInU, unique, local[5], KDef, JDef))
		})

		smoothMapAt := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀x:(num → real).",
			Hypotheses: []string{"U ∈ euclidean_topology(n)", "vec_smooth_map_on⟨n, n⟩(U, f)", "x ∈ U"},
			Conclusion: "continuous_map_at(euclidean_topology(n), euclidean_topology(n), f, x)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			x *Vec[Real, DimN],
			open, smooth, inU Fact,
		) {
			mapDef := At(SmoothMapOnDef, n, n, U, f)
			values := a.Have(
				"the values lie in the Euclidean carrier",
				"∀y:(num → real). y ∈ U ⇒ vec⟨n⟩(f(y))",
				By(smooth, mapDef))
			coordinates := a.Have(
				"the active coordinates are continuous at x",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). f(y, i), x)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					active := b.Assume()
					p := b.TermAs[scalar]("λy:(num → real). f(y, i)")
					smoothCoordinate := b.Have(
						"the coordinate is smooth",
						"vec_smooth_on⟨n⟩(U, λy:(num → real). f(y, i))",
						By(active, smooth, mapDef))
					zeroClass := b.Have(
						"take its class zero",
						"vec_continuously_differentiable_on⟨n⟩(U, 0, λy:(num → real). f(y, i))",
						By(smoothCoordinate, SmoothOnDef.At(n, U, p)))
					b.Show(
						"class zero supplies continuity at x",
						By(inU, zeroClass, ContinuouslyDifferentiableOnDef))
				}))
			a.Show(
				"therefore the vector-valued map is continuous at x",
				By(
					open,
					inU,
					values,
					coordinates,
					euclidean_topology.EuclideanTopology.At(n),
					euclidean_topology.ContinuousAtCoordinates.At(
						n, a.TermAs[topology]("euclidean_topology(n)"), f, U, x)))
		})

		ballOpenNorm := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀x:(num → real). ∀r:real.",
			Hypotheses: []string{"vec⟨n⟩(x)"},
			Conclusion: "{y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n < r} ∈ euclidean_topology(n)",
		}, func(a *Argument, n *Expr[Nat], x *Vec[Real, DimN], r *Expr[Real], centre Fact) {
			asMetricBall := a.Have(
				"distance from the centre is the norm of the offset",
				"{y:num → real | vec⟨n⟩(y) ∧ ‖y - x‖_n < r} = {y:num → real | vec⟨n⟩(y) ∧ dist⟨n⟩(x, y) < r}",
				BySets(euclidean.DistSym, euclidean.VecDistDef))
			a.Show(
				"the metric ball is open",
				By(asMetricBall, centre, At(euclidean_topology.BallOpen, n, x, r)))
		})

		derivativeCoordinateContinuous := ctx.Lemma(Statement{
			Binders:    "∀n m i:num. ∀g L:((num → real) → num → real). ∀x:(num → real).",
			Hypotheses: []string{"vec_derivative_at⟨n, m⟩(g, x, L)", "i < m"},
			Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). g(y, i), x)",
		}, func(
			a *Argument,
			n, m, i *Expr[Nat],
			g, L *VecFun[Real, DimN, DimM],
			x *Vec[Real, DimN],
			derivative, active Fact,
		) {
			continuous := a.Have(
				"the differentiable vector map is continuous",
				"vec_continuous_at⟨n, m⟩(g, x)",
				By(derivative, vec_derivative.VecDerivativeContinuous.At(g, L, x)))
			centre := a.Have(
				"x lies in the domain carrier",
				"vec⟨n⟩(x)",
				By(continuous, vec_derivative.VecContinuousAtDef))
			scalarContinuity := a.Have(
				"the vector estimate controls the coordinate increment",
				Statement{
					Binders:    "∀ε:real.",
					Hypotheses: []string{"&0 < ε"},
					Conclusion: "∃δ:real. " +
						"    &0 < δ ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ |g(y, i) - g(x, i)| < ε)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Real]("ε")
					positive := b.Assume()
					δ, radius := b.ObtainAs[Real](
						"vector continuity provides a radius at this tolerance",
						"∃δ:real. &0 < δ ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - x‖_n < δ ⇒ ‖g(y) - g(x)‖_m < ε)",
						By(continuous, positive, At(vec_derivative.VecContinuousAtDef, n, m, g, x)),
						Named("δ"))
					near := b.Conjuncts(
						radius,
						"the radius is positive",
						"the norm of each local increment is less than ε")
					b.Take(δ)
					b.Show(
						"each coordinate inherits the same radius",
						SplitConj(
							Case(
								"retain the positive radius",
								By(near[0])),
							Case(
								"bound the coordinate by the norm",
								Derive(func(c *Argument) {
									y := c.FixAs[point]("y")
									inside := c.Assume()
									component := c.Have(
										"the coordinate of the vector increment is smaller than ε",
										"|(g(y) - g(x))(i)| < ε",
										ByArith(
											active,
											inside,
											near[1].At(y),
											At(euclidean.ComponentLeNorm, m, i, c.TermAs[point]("g(y) - g(x)"))))
									c.Show(
										"read the increment in that coordinate",
										By(Normalized, component, vec_space.VecSubDef))
								}))))
				}))
			a.Show(
				"the coordinate is continuous at x",
				By(
					centre,
					scalarContinuity,
					At(
						euclidean_topology.ContinuousAtEpsilonDelta, n, a.TermAs[scalar]("λy:(num → real). g(y, i)"), x)))
		})

		inverseChart := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀U:set(num → real). ∀f:((num → real) → num → real). ∀a:(num → real).",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)",
				"vec_smooth_map_on⟨n, n⟩(U, f)",
				"a ∈ U",
				"∀x:(num → real). x ∈ U ⇒ «determinants»(x) ≠ &0",
			},
			Conclusion: "∃V W:set(num → real). ∃g:((num → real) → num → real). " +
				"    V ∈ euclidean_topology(n) ∧ " +
				"    W ∈ euclidean_topology(n) ∧ " +
				"    a ∈ V ∧ " +
				"    V ⊆ U ∧ " +
				"    (∀x:(num → real). x ∈ V ⇒ f(x) ∈ W ∧ g(f(x)) = x) ∧ " +
				"    (∀y:(num → real). y ∈ W ⇒ g(y) ∈ V ∧ f(g(y)) = y) ∧ " +
				"    (∀y:(num → real). y ∈ W ⇒ vec_derivative_at⟨n, n⟩(g, y, «inverseActions»(g(y))))",
		}, func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			a *Vec[Real, DimN],
			open, smooth, inU, nonzero Fact,
		) {
			T := arg.TermAs[topology]("euclidean_topology(n)")
			atA := arg.Have(
				"the Jacobian at the centre is nonsingular",
				"«determinants»(a) ≠ &0",
				By(inU, nonzero.At(a)))
			ρ, σ, g, germ := arg.Obtain3(
				"take an inverse germ at a",
				"∃ρ σ:real. ∃g:((num → real) → num → real). "+
					"    &0 < ρ ∧ "+
					"    &0 < σ ∧ "+
					"    g(f(a)) = a ∧ "+
					"    (∀x:(num → real). "+
					"        vec⟨n⟩(x) ∧ ‖x - f(a)‖_n < ρ ⇒ "+
					"        g(x) ∈ U ∧ ‖g(x) - a‖_n < &1 ∧ ‖g(x) - a‖_n < σ ∧ f(g(x)) = x) ∧ "+
					"    (∀x y:(num → real). "+
					"        vec⟨n⟩(x) ∧ y ∈ U ∧ ‖x - f(a)‖_n < ρ ∧ ‖y - a‖_n < σ ∧ f(y) = x ⇒ y = g(x)) ∧ "+
					"    vec_derivative_at⟨n, n⟩(g, f(a), «inverseActions»(a))",
				ByArith(open, smooth, inU, atA, At(inverseGerm, n, U, f, a, arg.TermAs[Real]("&1"))),
				Named("ρ", "σ", "g"))
			germParts := arg.Conjuncts(
				germ,
				"ρ is positive",
				"σ is positive",
				"g sends f(a) to a",
				"g solves the equation on its target ball",
				"the solution in the source ball is unique",
				"the derivative at the centre")
			W, WDef := arg.LetAs[domain]("W", "{y:num → real | vec⟨n⟩(y) ∧ ‖y - f(a)‖_n < ρ}")
			C, CDef := arg.LetAs[domain]("C", "{x:num → real | vec⟨n⟩(x) ∧ ‖x - a‖_n < σ}")
			S, SDef := arg.LetAs[domain]("S", "{x:num → real | x ∈ U ∧ f(x) ∈ W}")
			V, VDef := arg.LetAs[domain]("V", "C ∩ S")
			vectors := arg.Have(
				"the open set U consists of n-vectors",
				"∀y:(num → real). y ∈ U ⇒ vec⟨n⟩(y)",
				By(open, euclidean_topology.OpenIffNorm))
			centres := arg.Have(
				"the two centres are n-vectors",
				"vec⟨n⟩(a) ∧ vec⟨n⟩(f(a))",
				By(inU, vectors.At(a), smooth, At(SmoothMapOnDef, n, n, U, f)))
			WOpen := arg.Have(
				"the target ball is open",
				"W ∈ euclidean_topology(n)",
				By(WDef, centres, At(ballOpenNorm, n, f.Apply(a), ρ)))
			COpen := arg.Have(
				"the source ball is open",
				"C ∈ euclidean_topology(n)",
				By(CDef, centres, At(ballOpenNorm, n, a, σ)))
			space := arg.Have(
				"Euclidean open sets form a topology",
				"is_topology(euclidean_topology(n))",
				By(euclidean_topology.EuclideanTopology.At(n)))
			neighborhoods := arg.Have(
				"each point of the preimage S has an open neighborhood contained in S",
				"∀x:(num → real). x ∈ S ⇒ ∃O:set(num → real). O ∈ euclidean_topology(n) ∧ O ⊆ S ∧ x ∈ O",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					inS := b.Assume()
					point := b.Have(
						"x belongs to U and its value belongs to W",
						"x ∈ U ∧ f(x) ∈ W",
						BySets(SDef, inS))
					cont := b.Have(
						"the map is continuous at x",
						"continuous_map_at(euclidean_topology(n), euclidean_topology(n), f, x)",
						By(open, smooth, point, At(smoothMapAt, n, U, f, x)))
					O, ambient := b.ObtainAs[domain](
						"an open neighborhood of x is carried into W",
						"∃O:set(num → real). O ∈ euclidean_topology(n) ∧ x ∈ O ∧ (∀y:(num → real). y ∈ O ⇒ f(y) ∈ W)",
						By(point, WOpen, cont, continuous.ContinuousMapAtDef.At(T, T, f, x)),
						Named("O"))
					b.Take(b.TermAs[domain]("O ∩ U"))
					b.Show(
						"its trace on U is an open neighborhood in S",
						BySets(ambient, open, point, SDef, At(topological_space.InterOpen.Read(space), O, U)))
				}))
			SOpen := arg.Have(
				"the preimage S is open",
				"S ∈ euclidean_topology(n)",
				By(neighborhoods, At(topological_space.OpenPointwise.Read(space), S)))
			VOpen := arg.Have(
				"V is the intersection of two open sets",
				"V ∈ euclidean_topology(n)",
				By(Normalized, VDef, SOpen, COpen, At(topological_space.InterOpen.Read(space), C, S)))
			faIn := arg.Have(
				"the target centre belongs to W",
				"f(a) ∈ W",
				BySets(WDef, germParts[0], centres, At(euclidean.NormSubRefl, n, f.Apply(a))))
			aIn := arg.Have(
				"the source centre belongs to V",
				"a ∈ V",
				BySets(VDef, CDef, SDef, inU, faIn, germParts[1], centres, At(euclidean.NormSubRefl, n, a)))
			subset := arg.Have(
				"V is contained in U",
				"V ⊆ U",
				BySets(VDef, SDef))
			forward := arg.Have(
				"f maps V into W and g reverses f there",
				"∀x:(num → real). x ∈ V ⇒ f(x) ∈ W ∧ g(f(x)) = x",
				Derive(func(b *Argument) {
					x := b.VecFixAs[Real, DimN]("x")
					inV := b.Assume()
					source := b.Have(
						"x is in the source ball and maps into W",
						"x ∈ U ∧ ‖x - a‖_n < σ ∧ f(x) ∈ W",
						BySets(inV, VDef, CDef, SDef))
					target := b.Have(
						"its value is within the target radius",
						"vec⟨n⟩(f(x)) ∧ ‖f(x) - f(a)‖_n < ρ",
						BySets(source, WDef))
					b.Show(
						"uniqueness recovers x from its value",
						By(source, target, germParts[4].At(f.Apply(x), x)))
				}))
			backward := arg.Have(
				"g maps W into V and f reverses g there",
				"∀y:(num → real). y ∈ W ⇒ g(y) ∈ V ∧ f(g(y)) = y",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					inW := b.Assume()
					target := b.Have(
						"y is in the target ball",
						"vec⟨n⟩(y) ∧ ‖y - f(a)‖_n < ρ",
						BySets(inW, WDef))
					source := b.Have(
						"the inverse value belongs to the source ball in U and solves the equation",
						"g(y) ∈ U ∧ ‖g(y) - a‖_n < σ ∧ f(g(y)) = y",
						By(target, germParts[3].At(y)))
					b.Show(
						"its image lies in W, so g(y) lies in V",
						BySets(inW, source, vectors.At(b.TermAs[point]("g(y)")), VDef, CDef, SDef))
				}))
			derivative := arg.Have(
				"the inverse has the inverse derivative at every point of W",
				"∀y:(num → real). y ∈ W ⇒ vec_derivative_at⟨n, n⟩(g, y, «inverseActions»(g(y)))",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					inW := b.Assume()
					x, xDef := b.LetAs[point]("b", "g(y)")
					target := b.Have(
						"y is within the original target radius",
						"vec⟨n⟩(y) ∧ ‖y - f(a)‖_n < ρ",
						BySets(inW, WDef))
					source := b.Have(
						"b lies inside the original source ball and maps to y",
						"b ∈ U ∧ ‖b - a‖_n < σ ∧ f(b) = y",
						By(xDef, target, germParts[3].At(y)))
					s, sDef := b.LetAs[Real]("s", "σ - ‖b - a‖_n")
					sPos := b.Have(
						"there is positive room in the source ball",
						"&0 < s",
						ByArith(source, sDef))
					nonsingular := b.Have(
						"b has nonzero determinant",
						"«determinants»(b) ≠ &0",
						By(source, nonzero.At(x)))
					_, _, h, second := b.Obtain3(
						"take an inverse germ at b whose values fit in the first source ball",
						"∃τ κ:real. ∃h:((num → real) → num → real). "+
							"    &0 < τ ∧ "+
							"    &0 < κ ∧ "+
							"    h(f(b)) = b ∧ "+
							"    (∀z:(num → real). "+
							"        vec⟨n⟩(z) ∧ ‖z - f(b)‖_n < τ ⇒ "+
							"        h(z) ∈ U ∧ ‖h(z) - b‖_n < s ∧ ‖h(z) - b‖_n < κ ∧ f(h(z)) = z) ∧ "+
							"    (∀x y:(num → real). "+
							"        vec⟨n⟩(x) ∧ y ∈ U ∧ ‖x - f(b)‖_n < τ ∧ ‖y - b‖_n < κ ∧ f(y) = x ⇒ y = h(x)) ∧ "+
							"    vec_derivative_at⟨n, n⟩(h, f(b), «inverseActions»(b))",
						By(open, smooth, source, nonsingular, sPos, At(inverseGerm, n, U, f, x, s)),
						Named("τ", "κ", "h"))
					hParts := b.Conjuncts(
						second,
						"the target radius is positive",
						"the source radius is positive",
						"the local inverse sends f(b) to b",
						"the local inverse solves the equation",
						"the second solution is locally unique",
						"the second inverse has the desired derivative")
					q, qDef := b.LetAs[Real]("q", "min(τ, ρ - ‖y - f(a)‖_n)")
					radii := b.Have(
						"choose a positive radius staying in both target balls",
						"&0 < q ∧ q ≤ τ ∧ q ≤ ρ - ‖y - f(a)‖_n",
						ByArith(qDef, hParts[0], target))
					agreement := b.Have(
						"both inverses agree on the common ball about y",
						"∀z:(num → real). vec⟨n⟩(z) ∧ ‖z - y‖_n < q ⇒ g(z) = h(z)",
						Derive(func(c *Argument) {
							z := c.VecFixAs[Real, DimN]("z")
							near := c.Assume()
							targets := c.Have(
								"z is within both target radii by the triangle inequality",
								"‖z - f(b)‖_n < τ ∧ ‖z - f(a)‖_n < ρ",
								ByArith(near, source, radii, At(euclidean.DistTriangle, n, z, y, f.Apply(a)), euclidean.VecDistDef))
							solves := c.Have(
								"h(z) stays in U and solves the equation",
								"h(z) ∈ U ∧ ‖h(z) - b‖_n < s ∧ f(h(z)) = z",
								By(near, targets, hParts[3].At(z)))
							within := c.Have(
								"h(z) is within the original source radius",
								"‖h(z) - a‖_n < σ",
								ByArith(
									solves,
									sDef,
									At(euclidean.DistTriangle, n, c.TermAs[point]("h(z)"), x, a),
									euclidean.VecDistDef))
							c.Show(
								"the first uniqueness clause identifies the two values",
								By(near, targets, solves, within, germParts[4].At(z, c.TermAs[point]("h(z)"))))
						}))
					atY := b.Have(
						"the second inverse has the desired derivative at y",
						"vec_derivative_at⟨n, n⟩(h, y, «inverseActions»(b))",
						By(source, hParts[5]))
					b.Show(
						"g has the derivative of the locally equal second inverse",
						By(
							radii,
							agreement,
							atY,
							xDef,
							At(vec_derivative.VecDerivativeLocal, n, n, g, h, b.TermAs[vmap]("«inverseActions»(b)"), y, q)))
				}))
			arg.Take(V)
			arg.Take(W)
			arg.Take(g)
			arg.Show(
				"the neighborhoods carry mutual inverses with the stated derivative",
				By(VOpen, WOpen, aIn, subset, forward, backward, derivative))
		})

		inverseSmooth := ctx.Lemma(Statement{
			Binders: "∀n:num. ∀U W:set(num → real). ∀f g:((num → real) → num → real).",
			Hypotheses: []string{
				"U ∈ euclidean_topology(n)", "W ∈ euclidean_topology(n)", "vec_smooth_map_on⟨n, n⟩(U, f)",
				"∀x:(num → real). x ∈ U ⇒ «determinants»(x) ≠ &0",
				"∀y:(num → real). y ∈ W ⇒ g(y) ∈ U",
				"∀y:(num → real). y ∈ W ⇒ vec_derivative_at⟨n, n⟩(g, y, «inverseActions»(g(y)))",
			},
			Conclusion: "vec_smooth_map_on⟨n, n⟩(W, g)",
		}, func(
			a *Argument,
			n *Expr[Nat],
			U, W *Expr[domain],
			f, g *VecFun[Real, DimN, DimN],
			openU, openW, smooth, nonzero, maps, derivative Fact,
		) {
			_, ADef := a.LetAs[matrices]("A", "«jacobianInverses»")
			entries := a.Have(
				"the Jacobian entries are smooth on U",
				"∀i j:num. i < n ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). «jacobians»(x, i, j))",
				By(smooth, At(smoothEntries, n, U, f)))
			coefficients := a.Have(
				"the inverse Jacobian coefficients are smooth on U",
				"∀i j:num. i < n ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). A(x, i, j))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Assume()
					b.Show(
						"apply smoothness of the inverse formula",
						By(
							openU,
							ADef,
							nonzero,
							entries,
							SmoothMatrixInverse.At(n, n, i, j, U, b.TermAs[matrices]("«jacobians»"))))
				}))
			action := a.Have(
				"the derivative acts by the inverse Jacobian A evaluated at g(y)",
				"∀y:(num → real). y ∈ W ⇒ vec_derivative_at⟨n, n⟩(g, y, matrix_act⟨n⟩(A(g(y))))",
				Derive(func(b *Argument) {
					y := b.FixAs[point]("y")
					inW := b.Assume()
					b.Show(
						"read the derivative with the notation for A",
						By(Normalized, inW, ADef, derivative.At(y)))
				}))
			partials := a.Have(
				"the partial derivatives are the coefficients of that action",
				Statement{
					Binders:    "∀i j:num.",
					Hypotheses: []string{"i < n", "j < n"},
					Conclusion: "∀y:(num → real). " +
						"    y ∈ W ⇒ partial_derivative_at(λz:(num → real). g(z, i), j, y, A(g(y), i, j))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					active := b.Assume()
					y := b.FixAs[point]("y")
					inW := b.Assume()
					L := b.TermAs[vmap]("matrix_act⟨n⟩(A(g(y)))")
					b.Show(
						"the action on a basis vector gives the partial derivative",
						By(
							active,
							inW,
							action.At(y),
							At(vec_derivative.PartialFromDerivative, n, n, i, j, g, L, y),
							At(actionAtBasis, n, i, j, b.TermAs[planeMatrix]("A(g(y))"))))
				}))
			continuous := a.Have(
				"differentiability gives continuity of each active coordinate",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "∀y:(num → real). " +
						"    y ∈ W ⇒ continuous_map_at(euclidean_topology(n), real_topology, λz:(num → real). g(z, i), y)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					active := b.Assume()
					y := b.FixAs[point]("y")
					inW := b.Assume()
					b.Show(
						"the derivative controls this coordinate at y",
						By(
							active,
							inW,
							action.At(y),
							At(derivativeCoordinateContinuous, n, n, i, g, b.TermAs[vmap]("matrix_act⟨n⟩(A(g(y)))"), y)))
				}))
			classes := a.Have(
				"the inverse map has every differentiability class",
				"∀k:num. vec_continuously_differentiable_map_on⟨n, n⟩(W, k, g)",
				Derive(func(b *Argument) {
					b.Induct("k")
					b.Base(
						"continuity gives class zero",
						Simp(Fwd(ContinuouslyDifferentiableMapOnDef), Fwd(ContinuouslyDifferentiableOnDef)),
						By(continuous))
					b.Step(
						"the class of the partials raises the class of the inverse",
						func(c *Argument, ih Fact) {
							k := c.TermAs[Nat]("k")
							c.Do(Simp(Fwd(ContinuouslyDifferentiableMapOnDef)))
							i := c.FixAs[Nat]("i")
							active := c.Assume()
							partialClass := c.Have(
								"the smooth coefficients composed with g are of class Cᵏ",
								"∀j:num. j < n ⇒ vec_continuously_differentiable_on⟨n⟩(W, k, λy:(num → real). A(g(y), i, j))",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									below := d.Assume()
									coefficient := d.TermAs[scalar]("λx:(num → real). A(x, i, j)")
									smoothCoefficient := d.Have(
										"this coefficient is smooth",
										"vec_smooth_on⟨n⟩(U, λx:(num → real). A(x, i, j))",
										By(active, below, coefficients.At(i, j)))
									class := d.Have(
										"take its class Cᵏ",
										"vec_continuously_differentiable_on⟨n⟩(U, k, λx:(num → real). A(x, i, j))",
										By(smoothCoefficient, SmoothOnDef.At(n, U, coefficient)))
									d.Show(
										"compose with g of class Cᵏ on W",
										By(
											openU,
											openW,
											maps,
											ih,
											class,
											At(ContinuouslyDifferentiableCompose, n, n, W, U, k, g, coefficient)))
								}))
							activePartials := c.Have(
								"fix the output coordinate in the partial derivative formulas",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j < n"},
									Conclusion: "∀y:(num → real). " +
										"    y ∈ W ⇒ partial_derivative_at(λz:(num → real). g(z, i), j, y, A(g(y), i, j))",
								},
								By(active, partials.At(i)))
							c.Show(
								"continuous coordinates with Cᵏ partials are of class Cᵏ⁺¹",
								By(
									openW,
									active,
									continuous.At(i),
									activePartials,
									partialClass,
									ContinuouslyDifferentiableFromPartials.At(
										n,
										W,
										k,
										c.TermAs[scalar]("λy:(num → real). g(y, i)"),
										c.TermAs[Fun2[Nat, point, Real]]("λj:num. λy:(num → real). A(g(y), i, j)"))))
						})
				}))
			a.Show(
				"g is a carrier-valued smooth map",
				Simp(Fwd(SmoothMapOnDef)),
				SplitConj(
					Case(
						"its values lie in the open set U and hence the Euclidean carrier",
						By(openU, maps, euclidean_topology.OpenIffNorm)),
					Case(
						"each active coordinate has every differentiability class",
						Simp(Fwd(SmoothOnDef)),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							iBelow := b.Assume()
							k := b.FixAs[Nat]("k")
							b.Show(
								"read class Cᵏ at that coordinate",
								By(iBelow, classes.At(k), At(ContinuouslyDifferentiableMapOnDef, n, n, W, k, g)))
						}))))
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			n *Expr[Nat],
			U *Expr[domain],
			f *VecFun[Real, DimN, DimN],
			a *Vec[Real, DimN],
			open, smooth, inU, nonzero Fact,
		) {
			Δ, ΔDef := arg.LetAs[scalar]("Δ", "«determinants»")
			entries := arg.Have(
				"the Jacobian entries of the smooth map are smooth",
				"∀i j:num. i < n ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, λx:(num → real). «jacobians»(x, i, j))",
				By(smooth, At(smoothEntries, n, U, f)))
			determinantSmooth := arg.Have(
				"the determinant is smooth",
				"vec_smooth_on⟨n⟩(U, Δ)",
				By(open, ΔDef, entries, SmoothDeterminant.At(n, n, U, arg.TermAs[matrices]("«jacobians»"))))
			classZero := arg.Have(
				"in particular it has class zero",
				"vec_continuously_differentiable_on⟨n⟩(U, 0, Δ)",
				By(determinantSmooth, SmoothOnDef.At(n, U, Δ)))
			continuous := arg.Have(
				"the determinant is continuous at a",
				"continuous_map_at(euclidean_topology(n), real_topology, Δ, a)",
				By(inU, classZero, ContinuouslyDifferentiableOnDef))
			centre := arg.Have(
				"a is an n-vector",
				"vec⟨n⟩(a)",
				By(inU, open, euclidean_topology.OpenIffNorm.At(n, U)))
			tolerance := arg.Have(
				"the absolute determinant at a is positive",
				"&0 < |Δ(a)|",
				By(ΔDef, nonzero, JacobianDeterminantDef, real_sgn_abs.AbsPosIffNonzero))
			_, determinantRadius := arg.ObtainAs[Real](
				"near a the determinant changes by less than that positive tolerance",
				"∃δ:real. &0 < δ ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - a‖_n < δ ⇒ |Δ(y) - Δ(a)| < |Δ(a)|)",
				By(tolerance, centre, continuous, At(euclidean_topology.ContinuousAtEpsilonDelta, n, Δ, a)),
				Named("δ"))
			detBall := arg.Conjuncts(
				determinantRadius,
				"δ is positive",
				"each determinant in the ball is within tolerance")
			_, domainRadius := arg.ObtainAs[Real](
				"an open ball about a also lies inside U",
				"∃r:real. &0 < r ∧ (∀y:(num → real). vec⟨n⟩(y) ∧ ‖y - a‖_n < r ⇒ y ∈ U)",
				By(open, inU, euclidean_topology.OpenIffNorm.At(n, U)),
				Named("r"))
			domainBall := arg.Conjuncts(
				domainRadius,
				"r is positive",
				"the ball of radius r lies in U")
			R, RDef := arg.LetAs[Real]("R", "min(r, δ)")
			B, BDef := arg.LetAs[domain]("B", "{y:num → real | vec⟨n⟩(y) ∧ ‖y - a‖_n < R}")
			radii := arg.Have(
				"take the smaller radius",
				"&0 < R ∧ R ≤ r ∧ R ≤ δ",
				ByArith(RDef, domainBall[0], detBall[0]))
			openB := arg.Have(
				"the smaller ball is open",
				"B ∈ euclidean_topology(n)",
				By(BDef, centre, At(ballOpenNorm, n, a, R)))
			centreB := arg.Have(
				"the ball contains its centre",
				"a ∈ B",
				BySets(BDef, radii, centre, At(euclidean.NormSubRefl, n, a)))
			inside := arg.Have(
				"the smaller ball lies in U",
				"B ⊆ U",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					member := b.Assume()
					near := b.Have(
						"x is a carrier point within R",
						"vec⟨n⟩(x) ∧ ‖x - a‖_n < R",
						BySets(member, BDef))
					b.Show(
						"it is in the ball inside U",
						ByArith(near, radii, domainBall[1].At(x)))
				}))
			smoothOnB := arg.Have(
				"the restriction to B is smooth",
				"vec_smooth_map_on⟨n, n⟩(B, f)",
				By(inside, smooth, VecSmoothMapSubset.At(U, B, f)))
			nonsingular := arg.Have(
				"no determinant vanishes on B",
				"∀x:(num → real). x ∈ B ⇒ «determinants»(x) ≠ &0",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					member := b.Assume()
					near := b.Have(
						"x is a carrier point within R",
						"vec⟨n⟩(x) ∧ ‖x - a‖_n < R",
						BySets(member, BDef))
					change := b.Have(
						"the determinant changes by less than its size at a",
						"|Δ(x) - Δ(a)| < |Δ(a)|",
						ByArith(near, radii, detBall[1].At(x)))
					b.Show(
						"that change cannot carry the determinant to zero",
						ByArith(ΔDef, change))
				}))
			V, W, g, chart := arg.Obtain3(
				"build the local inverse chart on the nonsingular ball",
				"∃V W:set(num → real). ∃g:((num → real) → num → real). "+
					"    V ∈ euclidean_topology(n) ∧ "+
					"    W ∈ euclidean_topology(n) ∧ "+
					"    a ∈ V ∧ "+
					"    V ⊆ B ∧ "+
					"    (∀x:(num → real). x ∈ V ⇒ f(x) ∈ W ∧ g(f(x)) = x) ∧ "+
					"    (∀y:(num → real). y ∈ W ⇒ g(y) ∈ V ∧ f(g(y)) = y) ∧ "+
					"    (∀y:(num → real). y ∈ W ⇒ vec_derivative_at⟨n, n⟩(g, y, «inverseActions»(g(y))))",
				By(openB, smoothOnB, centreB, nonsingular, At(inverseChart, n, B, f, a)),
				Named("V", "W", "g"))
			parts := arg.Conjuncts(
				chart,
				"V is open",
				"W is open",
				"a lies in V",
				"V lies inside B",
				"f maps into W with left inverse g",
				"g maps into V with right inverse f",
				"the inverse has the stated derivative")
			withinU := arg.Have(
				"V is contained in U",
				"V ⊆ U",
				BySets(parts[3], inside))
			gMaps := arg.Have(
				"g sends W into the nonsingular set B",
				"∀y:(num → real). y ∈ W ⇒ g(y) ∈ B",
				BySets(parts[3], parts[5]))
			fSmooth := arg.Have(
				"f is smooth on V",
				"vec_smooth_map_on⟨n, n⟩(V, f)",
				By(withinU, smooth, At(VecSmoothMapSubset, n, n, U, V, f)))
			gSmooth := arg.Have(
				"the inverse derivative bootstraps g to all classes",
				"vec_smooth_map_on⟨n, n⟩(W, g)",
				By(openB, parts[1], smoothOnB, nonsingular, gMaps, parts[6], At(inverseSmooth, n, B, W, f, g)))
			arg.Take(V)
			arg.Take(W)
			arg.Show(
				"the open neighborhoods carry a smooth diffeomorphism",
				SplitConj(
					Case(
						"the neighborhoods have the required containment and centre",
						By(parts[0], parts[1], parts[2], withinU)),
					Case(
						"f and g are smooth mutual inverses",
						Simp(Fwd(DiffeomorphicMapDef)),
						SplitConj(
							Case(
								"f is smooth and maps V to W",
								By(fSmooth, parts[4])),
							Case(
								"use g for the smooth inverse",
								Witness(g),
								By(gSmooth, parts[5], parts[4]))))))
		})
	}),
})}
