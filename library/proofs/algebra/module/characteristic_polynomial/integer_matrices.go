// integer_matrices.go — integer matrices modulo an integer p, and the
// growth of the ℓ-adic valuation of det(I − Cᵐ) along the powers of a
// prime ℓ.
//
// Congruence of integer matrices modulo p is the commutative-ring form of
// vector/matrix read at the integers: each entry of one matrix is the
// other's plus p times an integer, and products and powers of congruent
// matrices are congruent (matrix.MatrixProductCongruent and
// matrix.MatrixPowerCongruent at int_ring). A matrix whose determinant is
// invertible modulo p cancels on the left modulo p, through its adjugate;
// its powers take finitely many values modulo p, so they return to the
// identity at a positive exponent.
//
// UnipotentPowerDeterminant read at the integers factors det(I − Uᵇ) for a
// matrix U congruent to the identity modulo ℓ². For a prime ℓ not dividing
// det C, the power Cᵐ that is congruent to the identity modulo ℓ² is such
// a U, and the valuation of det(I − Cᵏ) at k = b·m·ℓʲ grows by d with j:
// a factor ℓᵈ times a unit modulo ℓ raises the multiplicity of ℓ by d.

package characteristic_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_congruence"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_div_rem"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_congruence"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// integerScaledMatrixProduct takes a common scalar out of every row-column product.
func integerScaledMatrixProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀P Q:(num → num → int). ∀d:num. ∀a:int. "+
		"    matrix_product(int_ring,d,λi:num. λj:num. a*P(i,j),Q)=( "+
		"        λi:num. λj:num. a*matrix_product(int_ring,d,P,Q,i,j))",
		func(q *Argument, P, Q *Arrow2[Nat, Nat, Int], d *Expr[Nat], a *Expr[Int]) {
			q.Do(Funext())
			q.FixAs[Nat]("i")
			q.FixAs[Nat]("j")
			scalar := q.Have(
				"the common coefficient distributes over the row-column sum",
				"a*module_sum(int_add,int_of_num(0),{k:num | k<d},λk:num. P(i,k)*Q(k,j))=module_sum( "+
					"    int_add,int_of_num(0),{k:num | k<d},λk:num. a*(P(i,k)*Q(k,j)))",
				By(
					At(
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(int_real_lift.CommRingOn)),
						q.TermAs[Set[Nat]]("{k:num | k<d}"),
						a,
						q.TermAs[Fun[Nat, Int]]("λk:num. P(i,k)*Q(k,j)")),
					num_segment.FiniteBelowStrict.At(d),
					int_real_lift.IntegerRingCarrierUniversal,
					int_real_lift.IntRingDef))
			q.Show(
				"associativity makes the scaled summands agree",
				Simp(Fwd(int_real_lift.IntRingDef), Fwd(matrix.MatrixProductDef)),
				scalar.Simp(Fwd(int_real_lift.MulAssoc)),
				By(scalar))
		})
}

// IntegerMatrixCancellation — an integer matrix C whose determinant is
// invertible modulo p cancels on the left modulo p: from C·U ≡ C·V follows
// U ≡ V. Multiplying on the left by the adjugate of C keeps the congruence
// and turns C·X into det(C)·X; multiplying by b, an inverse of det(C)
// modulo p, then removes the determinant.
var IntegerMatrixCancellation = integerMatrixCancellationThm{family.Add(registry.ProofEntry{
	Name: "IntegerMatrixCancellation", Key: "prop_9fcbfdc7f2d8d9fa",
	Build: family.Sections(Statement{
		Binders: "∀C U V:(num → num → int). ∀d:num. ∀p b:int. ∀i j:num.",
		Hypotheses: []string{
			"matrix_over(int_ring, d, C)",
			"matrix_over(int_ring, d, U)",
			"matrix_over(int_ring, d, V)",
			"b * determinant(int_ring, d, C) ≡ &1 (mod p)",
			"∀u v:num. ∃z:int. " +
				"    matrix_product(int_ring, d, C, U, u, v) = matrix_product(int_ring, d, C, V, u, v) + p * z",
		},
		Conclusion: "∃z:int. U(i, j) = V(i, j) + p * z",
		Abbrev: Abbrev{
			{Name: "adjLeft", Text: "λX:(num → num → int). " +
				"    matrix_product(int_ring, " +
				"        d, " +
				"        matrix_adjugate(int_ring, d, C), " +
				"        matrix_product(int_ring, d, C, X))"},
		},
	}, func(ctx *Script, head string) *GoalStackNode {
		scale := integerScaledMatrixProduct(ctx)
		return ctx.Theorem(head, func(
			a *Argument,
			C, U, V *Arrow2[Nat, Nat, Int],
			d *Expr[Nat],
			p, b *Expr[Int],
			i, j *Expr[Nat],
			overC, overU, overV, inverse, congruent Fact,
		) {
			integers := int_real_lift.CommRingOn
			adj := a.TermAs[Fun2[Nat, Nat, Int]]("matrix_adjugate(int_ring, d, C)")
			id := a.TermAs[Fun2[Nat, Nat, Int]]("matrix_identity(int_ring, d)")
			det := a.TermAs[Int]("determinant(int_ring, d, C)")
			over := a.Have(
				"the adjugate lies over the integers",
				"matrix_over(int_ring, d, matrix_adjugate(int_ring, d, C))",
				By(overC, determinant.AdjugateOver.Read(integers).At(d, C)))
			adjIdentity := a.Have(
				"the adjugate times C is its determinant times the identity",
				"matrix_product(int_ring, d, matrix_adjugate(int_ring, d, C), C) = "+
					"(λi:num. λj:num. determinant(int_ring, d, C) * matrix_identity(int_ring, d, i, j))",
				By(overC, int_real_lift.IntRingDef, determinant.AdjugateIdentity.Read(integers).At(d, C)))
			restore := func(X *Arrow2[Nat, Nat, Int], overX Fact, claim string) Fact {
				return a.Have(
					"left multiplication by the adjugate restores the matrix scaled by the determinant",
					claim,
					By(
						overC,
						overX,
						over,
						adjIdentity,
						matrix.MatrixProductAssociative.Read(integers).At(d, adj, C, X),
						matrix.MatrixProductLeftIdentity.Read(integers).At(d, X),
						At(scale, id, X, d, det)))
			}
			left := restore(U, overU, "«adjLeft»(U) = (λi:num. λj:num. determinant(int_ring, d, C) * U(i, j))")
			right := restore(V, overV, "«adjLeft»(V) = (λi:num. λj:num. determinant(int_ring, d, C) * V(i, j))")
			reflexive := a.Have(
				"the adjugate is congruent to itself",
				"∀u v:num. ∃z:int. "+
					"    matrix_adjugate(int_ring, d, C, u, v) = matrix_adjugate(int_ring, d, C, u, v) + p * z",
				Derive(func(q *Argument) {
					q.FixAs[Nat]("u")
					q.FixAs[Nat]("v")
					q.Take(q.TermAs[Int]("&0"))
					q.Show(
						"p times zero is zero",
						ByArith())
				}))
			scaled := a.Have(
				"the determinant times U is congruent to the determinant times V",
				"∃z:int. determinant(int_ring, d, C) * U(i, j) = determinant(int_ring, d, C) * V(i, j) + p * z",
				By(
					left,
					right,
					reflexive,
					congruent,
					set_basic.InUniv,
					matrix.MatrixProductCongruent.Read(integers).At(
						d,
						a.MemberOf[on.Any](p, int_real_lift.IntegerRingCarrierUniversal.At(p)),
						adj,
						adj,
						a.TermAs[Fun2[Nat, Nat, Int]]("matrix_product(int_ring, d, C, U)"),
						a.TermAs[Fun2[Nat, Nat, Int]]("matrix_product(int_ring, d, C, V)"),
						i,
						j)))
			_, multiple := a.UnpackAs[Int](scaled, "z")
			_, unit := a.ObtainAs[Int](
				"b inverts the determinant up to a multiple of p",
				"∃e:int. b * determinant(int_ring, d, C) - &1 = p * e",
				By(
					inverse,
					int_congruence.CongruentIffMultiple.At(
						a.TermAs[Int]("b * determinant(int_ring, d, C)"), a.TermAs[Int]("&1"), p)))
			a.Take(a.TermAs[Int]("b * z + e * V(i, j) - e * U(i, j)"))
			a.Show(
				"multiplying by b removes the determinant",
				ByArith(Scaled(b, multiple), Scaled(U.Apply(i, j), unit), Scaled(V.Apply(i, j), unit)))
		})
	}),
})}

// cancellableSequenceReturns — a sequence that takes finitely many values, and
// from which a common successor step cancels, returns to its initial term:
// two indices a < b carry one value, and cancelling a steps from f(a) = f(b)
// leaves f(b − a) = f(0).
func cancellableSequenceReturns(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀f:(num → num → num → int).",
		Hypotheses: []string{"finite(image(f,𝕌))", "∀a b:num. f(suc(a))=f(suc(b)) ⇒ f(a)=f(b)"},
		Conclusion: "∃m:num. 0<m ∧ f(m)=f(0)",
	}, func(arg *Argument, f *Expr[Fun3[Nat, Nat, Nat, Int]], h Fact) {
		all := arg.TermAs[Set[Nat]]("𝕌")
		collision := arg.Have(
			"the finite image cannot separate the natural indices",
			"¬injective_on(𝕌,f)",
			By(
				h,
				At(
					finite_set.FiniteImageInjEq.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun2[Nat, Nat, Int]]()),
					f,
					all),
				num_segment.Infinite,
				At(finite_set.InfiniteDef.Inst[Nat](), all)))
		duplicate := arg.Have(
			"two different indices give the same term",
			"∃a b:num. f(a)=f(b) ∧ a≠b",
			BySets(
				collision,
				At(
					functions.InjectiveOnDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Fun2[Nat, Nat, Int]]()),
					all,
					f)))
		ordered := arg.Have(
			"order the repeated positions",
			"∃a b:num. a<b ∧ f(a)=f(b)",
			By(duplicate, nat_order.LessThanTrichotomy))
		cancel := arg.Have(
			"cancel an arbitrary common shift",
			"∀m a:num. f(a+m)=f(a) ⇒ f(m)=f(0)",
			Derive(func(q *Argument) {
				q.FixAs[Nat]("m")
				q.Induct("a")
				q.Base(
					"there is no shift",
					func(e *Argument) {
						e.Show(
							"zero plus m is m",
							Simp(Fwd(nat_arith.Add)),
							Basic())
					})
				q.Step(
					"cancel one shift",
					func(e *Argument, ih Fact) {
						e.Show(
							"the remaining shift is the induction hypothesis",
							Simp(Fwd(nat_arith.Add)),
							By(h, ih))
					})
			}))
		gap := arg.Have(
			"the gap between the two indices is positive",
			"∀a b:num. a<b ⇒ 0<b-a ∧ a+(b-a)=b",
			Arith(),
			TrivialNormalized())
		arg.Show(
			"cancel the common initial index to leave its positive gap",
			By(ordered, cancel, gap))
	})
}

// finiteIntegerMatrixResidues proves finiteness by two applications of the finite indexed product.
func finiteIntegerMatrixResidues(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀F:(num → num → num → int). ∀d:num. ∀p:int.", Hypotheses: []string{
			"p≠int_of_num(0)",
			"∀v i j:num. d≤i ∨ d≤j ⇒ F(v,i,j)=int_of_num(0)",
		},
		Conclusion: "finite(image(λv:num. λi:num. λj:num. rem(F(v,i,j),p),𝕌))",
		Abbrev: Abbrev{
			{Name: "segment", Text: "{k:num | k<d}"},
			{Name: "residueValues", Text: "{z:int | -int_of_num(1)<z ∧ z<int_abs(p)}"},
			{Name: "residueRows", Text: "indexed_functions( " +
				"    «segment»,λk:num. int_of_num(0),λk:num. «residueValues»)"},
			{Name: "residueMatrices", Text: "indexed_functions( " +
				"    «segment»,λi:num. λk:num. int_of_num(0),λi:num. «residueRows»)"},
			{Name: "reduced", Text: "λv:num. λi:num. λj:num. rem(F(v,i,j),p)"},
		},
	}, func(a *Argument, F *Expr[Fun3[Nat, Nat, Nat, Int]], d *Expr[Nat], p *Expr[Int], h Fact) {
		J := a.TermAs[Set[Nat]]("«segment»")
		finiteIndices := num_segment.FiniteBelowStrict.At(d)
		values := a.Have(
			"there are finitely many possible integer remainders",
			"finite(«residueValues»)",
			By(int_embed.IntegersBetween.At(a.TermAs[Int]("-1"), a.TermAs[Int]("int_abs(p)"))))
		rows := a.Have(
			"the finite index set admits finitely many residue rows",
			"finite(«residueRows»)",
			By(
				finiteIndices,
				values,
				At(
					indexed_functions.IndexedFunctionsFinite.Inst(TypeBinder.BindA[Int](), TypeBinder.BindI[Nat]()),
					J,
					a.TermAs[Fun[Nat, Int]]("λk:num. int_of_num(0)"),
					a.TermAs[Fun[Nat, Set[Int]]]("λk:num. «residueValues»"))))
		matrices := a.Have(
			"there are finitely many finite rows of residue rows",
			"finite(«residueMatrices»)",
			By(
				finiteIndices,
				rows,
				At(
					indexed_functions.IndexedFunctionsFinite.Inst(
						TypeBinder.BindA[Fun[Nat, Int]](), TypeBinder.BindI[Nat]()),
					J,
					a.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λk:num. int_of_num(0)"),
					a.TermAs[Fun[Nat, Set[Fun[Nat, Int]]]]("λi:num. «residueRows»"))))
		bounds := a.Have(
			"division bounds every remainder",
			"∀x:int. -int_of_num(1)<rem(x,p) ∧ rem(x,p)<int_abs(p)",
			Derive(func(q *Argument) {
				x := q.FixAs[Int]("x")
				q.Show(
					"use the integer division algorithm",
					ByArith(h, int_div_rem.DivisionAlgorithm.At(x, p)))
			}))
		outside := a.Have(
			"zero padding remains zero after reduction",
			"∀v i j:num. ¬(i<d) ∨ ¬(j<d) ⇒ «reduced»(v,i,j)=int_of_num(0)",
			By(h, nat_order.NotLessThan, int_div_rem.ZeroRem.At(p)))
		outsideRows := a.Have(
			"all inactive rows are zero rows",
			"∀v i:num. ¬(i<d) ⇒ «reduced»(v,i)=(λk:num. int_of_num(0))",
			Derive(func(r *Argument) {
				r.FixAs[Nat]("v")
				r.FixAs[Nat]("i")
				past := r.Assume()
				r.Show(
					"each of their entries is zero",
					Funext(),
					By(outside, past))
			}))
		member := a.Have(
			"each reduced matrix belongs to the finite indexed product",
			"∀v:num. «reduced»(v)∈«residueMatrices»",
			Derive(func(r *Argument) {
				v := r.FixAs[Nat]("v")
				r.Show(
					"active entries meet the residue bounds and the two inactive indices are padded by zero",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(bounds, outside.At(v), outsideRows.At(v)))
			}))
		subset := a.Have(
			"the image is contained in the finite matrix set",
			"image(«reduced»,𝕌)⊆«residueMatrices»",
			BySets(member))
		a.Show(
			"a subset of a finite set is finite",
			By(
				matrices,
				subset,
				At(
					finite_set.FiniteSubset.Inst[Fun2[Nat, Nat, Int]](),
					a.TermAs[Set[Fun2[Nat, Nat, Int]]]("image(«reduced»,𝕌)"),
					a.TermAs[Set[Fun2[Nat, Nat, Int]]]("«residueMatrices»"))))
	})
}

// sameResidues — two integers leave the same remainder modulo p exactly
// when they differ by a multiple of p.
func sameResidues(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀x y p:int. rem(x, p) = rem(y, p) ⇔ ∃z:int. x = y + p * z",
		func(a *Argument, x, y, p *Expr[Int]) {
			a.Show(
				"both say that x and y are congruent modulo p",
				By(
					int_congruence.CongruentIffSameRem.At(x, y, p),
					int_congruence.CongruentIffMultiple.At(x, y, p),
					int_real_lift.EqSubRightAdd,
					int_real_lift.AddSym))
		})
}

// IntegerMatrixResiduePeriod — an integer matrix whose determinant is
// invertible modulo p has a positive power congruent to the identity
// modulo p. The powers take finitely many values modulo p, so two of them
// agree; cancelling C from congruent successor powers moves the repetition
// back to the zeroth power, the identity.
var IntegerMatrixResiduePeriod = integerMatrixResiduePeriodThm{family.Add(registry.ProofEntry{
	Name: "IntegerMatrixResiduePeriod", Key: "prop_9f0ef45956f0632",
	Build: family.Sections(Statement{
		Binders: "∀C:(num → num → int). ∀d:num. ∀p b:int.",
		Hypotheses: []string{
			"matrix_over(int_ring, d, C)",
			"p ≠ &0",
			"b * determinant(int_ring, d, C) ≡ &1 (mod p)",
		},
		Conclusion: "∃m:num. " +
			"    0 < m ∧ " +
			"    (∀i j:num. ∃z:int. " +
			"        matrix_pow(int_ring, d, C, m, i, j) = matrix_identity(int_ring, d, i, j) + p * z)",
		Abbrev: Abbrev{
			{Name: "residueAt", Text: "λm:num. λi:num. λj:num. rem(matrix_pow(int_ring, d, C, m, i, j), p)"},
		},
	}, func(ctx *Script, head string) *GoalStackNode {
		finite := finiteIntegerMatrixResidues(ctx)
		period := cancellableSequenceReturns(ctx)
		residues := sameResidues(ctx)
		return ctx.Theorem(head, func(
			a *Argument,
			C *Arrow2[Nat, Nat, Int],
			d *Expr[Nat],
			p, b *Expr[Int],
			over, nonzero, inverse Fact,
		) {
			integers := int_real_lift.CommRingOn
			Z := a.TermAs[RingOps[Int]]("int_ring")
			eq := matrix.MatrixPowerEquations.At(Z, d, C)
			powers := a.Have(
				"every power is an integer matrix",
				"∀m:num. matrix_over(int_ring, d, matrix_pow(int_ring, d, C, m))",
				By(over, matrix.MatrixPowerOver.Read(integers)))
			outside := a.Have(
				"the powers are zero outside the square",
				"∀m i j:num. d ≤ i ∨ d ≤ j ⇒ matrix_pow(int_ring, d, C, m, i, j) = &0",
				Derive(func(q *Argument) {
					m := q.FixAs[Nat]("m")
					q.FixAs[Nat]("i")
					q.FixAs[Nat]("j")
					q.Show(
						"read the matrix padding",
						By(
							powers.At(m),
							int_real_lift.IntRingDef,
							matrix.MatrixOverEntries.Read(integers).At(
								d, q.TermAs[Fun2[Nat, Nat, Int]]("matrix_pow(int_ring, d, C, m)"))))
				}))
			bounded := a.Have(
				"the powers take finitely many values modulo p",
				"finite(image(«residueAt», 𝕌))",
				By(
					nonzero,
					outside,
					At(finite, a.TermAs[Fun3[Nat, Nat, Nat, Int]]("matrix_pow(int_ring, d, C)"), d, p)))
			cancel := a.Have(
				"cancel a common copy of C from two congruent successor powers",
				"∀u v:num. «residueAt»(suc(u)) = «residueAt»(suc(v)) ⇒ «residueAt»(u) = «residueAt»(v)",
				Derive(func(q *Argument) {
					u := q.FixAs[Nat]("u")
					v := q.FixAs[Nat]("v")
					same := q.Assume()
					powerU := q.TermAs[Fun2[Nat, Nat, Int]]("matrix_pow(int_ring, d, C, u)")
					powerV := q.TermAs[Fun2[Nat, Nat, Int]]("matrix_pow(int_ring, d, C, v)")
					products := q.Have(
						"the congruent successors are left products by C",
						"∀i j:num. ∃z:int. "+
							"    matrix_product(int_ring, d, C, matrix_pow(int_ring, d, C, u), i, j) = "+
							"    matrix_product(int_ring, d, C, matrix_pow(int_ring, d, C, v), i, j) + p * z",
						Derive(func(r *Argument) {
							r.FixAs[Nat]("i")
							r.FixAs[Nat]("j")
							r.Show(
								"equal remainders differ by a multiple of p",
								By(
									same,
									eq,
									At(
										residues,
										r.TermAs[Int]("matrix_product(int_ring, d, C, matrix_pow(int_ring, d, C, u), i, j)"),
										r.TermAs[Int]("matrix_product(int_ring, d, C, matrix_pow(int_ring, d, C, v), i, j)"),
										p)))
						}))
					q.Do(Funext())
					i := q.FixAs[Nat]("i")
					j := q.FixAs[Nat]("j")
					entryU := q.TermAs[Int]("matrix_pow(int_ring, d, C, u, i, j)")
					entryV := q.TermAs[Int]("matrix_pow(int_ring, d, C, v, i, j)")
					q.Show(
						"cancel C by the modular inverse of its determinant",
						By(
							over,
							inverse,
							powers.At(u),
							powers.At(v),
							products,
							At(residues, entryU, entryV, p),
							At(IntegerMatrixCancellation, C, powerU, powerV, d, p, b, i, j)))
				}))
			m, again := a.ObtainAs[Nat](
				"the initial residue matrix occurs again at a positive exponent",
				"∃m:num. 0 < m ∧ «residueAt»(m) = «residueAt»(0)",
				By(cancel, bounded, At(period, a.TermAs[Fun3[Nat, Nat, Nat, Int]]("«residueAt»"))))
			a.Take(m)
			a.Show(
				"the zeroth power is the identity",
				SplitConjAll(
					Case(
						"the exponent is positive",
						By(again)),
					Case(
						"each entry of the power differs from the identity by a multiple of p",
						Derive(func(q *Argument) {
							q.FixAs[Nat]("i")
							q.FixAs[Nat]("j")
							q.Show(
								"the power and the identity leave equal remainders",
								By(
									again,
									eq,
									At(
										residues,
										q.TermAs[Int]("matrix_pow(int_ring, d, C, m, i, j)"),
										q.TermAs[Int]("matrix_identity(int_ring, d, i, j)"),
										p)))
						}))))
		})
	}),
})}

// integerAdditiveNumeral identifies a sum of copies of one with the natural number embedding.
func integerAdditiveNumeral(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n:num. "+
		"    monoid_pow(int_ring.add,int_ring.zero,int_ring.one,n)=int_of_num(n)", func(
		a *Argument,
		n *Expr[Nat],
	) {
		a.Do(Simp(
			Fwd(int_real_lift.IntRingDef),
			Fwd(module_record.RingAddDef),
			Fwd(module_record.RingZeroDef),
			Fwd(module_record.RingOneDef)))
		a.Induct(n)
		a.Base(
			"the empty sum is zero",
			func(r *Argument) {
				r.Show(
					"use the initial value",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					Basic())
			})
		a.Step(
			"add one more integer",
			func(r *Argument, ih Fact) {
				r.Show(
					"the integer embedding preserves successors",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					By(Normalized, ih, int_embed.OfNumSuc, int_real_lift.AddSym))
			})
	})
}

// integerNaturalPower identifies powers of embedded natural numbers with embedded powers.
func integerNaturalPower(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀b d:num. "+
		"    monoid_pow(int_ring.mul,int_ring.one,int_of_num(b),d)=int_of_num(b^d)", func(
		a *Argument,
		b, d *Expr[Nat],
	) {
		a.Do(Simp(
			Fwd(int_real_lift.IntRingDef),
			Fwd(module_record.RingMulDef),
			Fwd(module_record.RingOneDef)))
		a.Induct(d)
		a.Base(
			"both zero powers are one",
			func(q *Argument) {
				q.Show(
					"unfold both powers",
					Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.NatPow)),
					Basic())
			})
		a.Step(
			"the embedding preserves multiplication by the base",
			func(q *Argument, ih Fact) {
				q.Show(
					"apply the successor equations",
					Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.NatPow)),
					By(ih, int_embed.OfNumMul))
			})
	})
}

// integerUnipotentDeterminants — UnipotentPowerDeterminant read over the
// integers: for an integer matrix U congruent to the identity modulo ℓ²,
// det(I − U^ℓ) is ℓᵈ times one plus a multiple of ℓ times det(I − U), and
// det(I − U^b) is bᵈ plus a multiple of ℓ, times det(I − U).
var integerUnipotentDeterminants = integerUnipotentDeterminantsThm{family.Add(registry.ProofEntry{
	Name: "integerUnipotentDeterminants", Key: "prop_347343c75b78cf54",
	Build: family.Sections(Statement{
		Binders: "∀U:(num → num → int). ∀d l:num.",
		Hypotheses: []string{
			"matrix_over(int_ring, d, U)",
			"∀i j:num. ∃z:int. " +
				"    U(i, j) = matrix_identity(int_ring, d, i, j) + int_of_num(l) * int_of_num(l) * z",
		},
		Conclusion: "(∃w:int. " +
			"    «detDiff»(«Upow»(l))=int_of_num(l^d)*(int_of_num(1)+int_of_num(l)*w)*«detDiff»(U)) ∧ " +
			"(∀b:num. ∃w:int. «detDiff»(«Upow»(b))=(int_of_num(b^d)+int_of_num(l)*w)*«detDiff»(U))",
		Abbrev: Abbrev{
			{Name: "detDiff", Text: "λP:(num → num → int). " +
				"    determinant(int_ring,d,matrix_sub(int_ring,matrix_identity(int_ring,d),P))"},
			{Name: "Upow", Text: "λn:num. matrix_pow(int_ring,d,U,n)"},
			{Name: "numeral", Text: "λb:num. monoid_pow(int_ring.add,int_ring.zero,int_ring.one,b)"},
			{Name: "scalarPow", Text: "λb:num. monoid_pow(int_ring.mul,int_ring.one,«numeral»(b),d)"},
		},
	}, func(ctx *Script, head string) *GoalStackNode {
		numeral := integerAdditiveNumeral(ctx)
		power := integerNaturalPower(ctx)
		return ctx.Theorem(head, func(
			a *Argument,
			U *Arrow2[Nat, Nat, Int],
			d, l *Expr[Nat],
			over, congruent Fact,
		) {
			square := a.Have(
				"the square divides each entry difference in the integer ring",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < d",
						"j < d",
					},
					Conclusion: "∃z:int. " +
						"    z ∈ int_ring.carrier ∧ " +
						"    U(i, j) = " +
						"    int_ring.add(matrix_identity(int_ring, d, i, j), " +
						"        int_ring.mul(int_ring.mul(«numeral»(l), «numeral»(l)), z))",
				},
				Derive(func(q *Argument) {
					i := q.FixAs[Nat]("i")
					j := q.FixAs[Nat]("j")
					q.Assume()
					z, eq := q.UnpackAs[Int](congruent.At(i, j), "z")
					q.Take(z)
					q.Show(
						"read the integer operations as the ring's",
						ByArith(
							Normalized,
							eq,
							At(numeral, l),
							int_real_lift.IntRingDef,
							int_real_lift.IntegerRingCarrierUniversal))
				}))
			raw := a.Have(
				"the unipotent determinant gives the two ring factorizations",
				"(∃w:int. "+
					"    w∈int_ring.carrier ∧ "+
					"    «detDiff»(«Upow»(l))=int_ring.mul( "+
					"        int_ring.mul(«scalarPow»(l),int_ring.add(int_ring.one,int_ring.mul(«numeral»(l),w))),«detDiff»( "+
					"            U))) ∧ "+
					"(∀b:num. ∃w:int. "+
					"    w∈int_ring.carrier ∧ "+
					"    «detDiff»(«Upow»(b))=int_ring.mul( "+
					"        int_ring.add(«scalarPow»(b),int_ring.mul(«numeral»(l),w)),«detDiff»(U)))",
				By(over, square, UnipotentPowerDeterminant.Read(int_real_lift.CommRingOn).At(l, d, U)))
			reindex := a.Have(
				"ordinary integer powers give the scalar coefficients",
				"∀b:num. «scalarPow»(b)=int_of_num(b^d)",
				Derive(func(q *Argument) {
					b := q.FixAs[Nat]("b")
					q.Show(
						"apply the two numeral identities",
						By(At(numeral, b), At(power, b, d)))
				}))
			a.Show(
				"read the ring factorizations in integer arithmetic",
				By(raw, reindex, At(numeral, l), int_real_lift.IntRingDef))
		})
	}),
})}

// iteratePrimeGrowth sums a constant increment along the prime powers.
func iteratePrimeGrowth(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀f:(num → num). ∀m l d j b:num.",
		Hypotheses: []string{
			"0 < l",
			"∀t:num. 0 < t ⇒ f(m * t * l) = f(m * t) + d",
			"∀t c:num. 0 < t ∧ 0 < c ∧ ¬(l ∣ c) ⇒ f(c * m * t) = f(m * t)",
			"0 < b",
			"¬(l ∣ b)",
		},
		Conclusion: "f(b * m * l ^ j) = f(m) + d * j",
	}, func(
		a *Argument,
		f *Arrow[Nat, Nat],
		m, l, d, j, b *Expr[Nat],
		base, advance, stable, positive, coprime Fact,
	) {
		powers := a.Have(
			"powers of the positive prime are positive",
			"∀k:num. 0 < l ^ k",
			ByArith(base, nat_order.PowPositive))
		reorder := a.Have(
			"the next power contributes one extra prime factor",
			"∀k:num. m * l ^ suc(k) = m * l ^ k * l",
			By(nat_arith.NatPow, nat_arith.MulSym, nat_arith.MulAssoc))
		tower := a.Have(
			"each prime power adds its exponent times the increment",
			"∀k:num. f(m * l ^ k) = f(m) + d * k",
			Derive(func(q *Argument) {
				q.Induct("k")
				q.Base(
					"at exponent zero the index is m",
					func(r *Argument) {
						r.Show(
							"evaluate the zero power and the zero increment",
							By(Normalized, nat_arith.NatPow, nat_arith.MulOne, nat_arith.MulZero, nat_arith.AddZero))
					})
				q.Step(
					"one more prime adds d",
					func(r *Argument, ih Fact) {
						k := r.TermAs[Nat]("k")
						r.Show(
							"use the recurrence at the preceding power",
							ByArith(
								ih,
								powers.At(k),
								reorder.At(k),
								advance.At(r.TermAs[Nat]("l ^ k")),
								nat_arith.MulSuc.At(d, k)))
					})
			}))
		a.Show(
			"the factor prime to l preserves this value",
			By(positive, coprime, tower.At(j), powers.At(j), stable.At(a.TermAs[Nat]("l ^ j"), b)))
	})
}

// inverseModuloSquare — an integer that the prime l does not divide is
// invertible modulo l². It is congruent modulo l² to a natural number k,
// which l does not divide either; k is then prime to l², so it has an
// inverse modulo l² among the natural numbers, and that inverse serves x.
func inverseModuloSquare(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀l:num. ∀x:int.",
		Hypotheses: []string{"nat_prime(l)", "¬(l ∣ x)"},
		Conclusion: "∃b:int. b * x ≡ &1 (mod «squareMod»)",
	}, func(a *Argument, l *Expr[Nat], x *Expr[Int], prime, notDivides Fact) {
		square := a.TermAs[Int]("«squareMod»")
		least := a.Have(
			"a prime is at least two",
			"2 ≤ l",
			By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		nonzero := a.Have(
			"the square of the prime is not zero",
			"«squareMod» ≠ &0",
			ByArith(least))
		k, representative := a.ObtainAs[Nat](
			"x is congruent to a natural number modulo the square",
			"∃k:num. &k ≡ x (mod «squareMod»)",
			By(nonzero, int_congruence.NaturalRepresentative.At(x, square)))
		_, gap := a.ObtainAs[Int](
			"the representative differs from x by a multiple of the square",
			"∃e:int. &k - x = «squareMod» * e",
			By(representative, int_congruence.CongruentIffMultiple.At(a.TermAs[Int]("&k"), x, square)))
		primeTo := a.Have(
			"l does not divide the representative",
			"¬(l ∣ k)",
			Derive(func(q *Argument) {
				divides := q.SupposeNot()
				_, factor := q.ObtainAs[Int](
					"then l divides its image in the integers",
					"∃c:int. &k = &l * c",
					By(divides, int_divides.OfNumDivides.At(l, k), int_divides.IntDividesDef))
				multiple := q.Have(
					"so x is l times c − l·e",
					"x = &l * (c - &l * e)",
					ByArith(gap, factor))
				q.Show(
					"and l would divide x",
					By(Normalized, notDivides, multiple, int_divides.IntDividesDef))
			}))
		power := a.TermAs[Nat]("l ^ 2")
		positive := a.Have(
			"the square of the prime is positive",
			"0 < l ^ 2",
			ByArith(least, nat_order.PowPositive.At(l, a.TermAs[Nat]("2"))))
		coprime := a.Have(
			"the representative is prime to the square of l",
			"nat_coprime(k, l ^ 2)",
			By(prime, primeTo, nat_prime.CoprimePrimePowerIff.At(l, a.TermAs[Nat]("2"), k)))
		b, inverse := a.ObtainAs[Nat](
			"the representative has an inverse modulo the square of l",
			"∃b:num. b < l ^ 2 ∧ k * b ≡ 1 (mod l ^ 2)",
			By(positive, coprime, nat_congruence.InverseExists.At(power, k)))
		_, lifted := a.ObtainAs[Int](
			"the inverse persists in the integers",
			"∃f:int. &(k * b) - &1 = «squareMod» * f",
			By(
				inverse,
				int_congruence.OfNumCongruent.At(a.TermAs[Nat]("k * b"), a.TermAs[Nat]("1"), power),
				nat_arith.PowTwo.At(l),
				int_embed.OfNumMul.At(l, l),
				int_congruence.CongruentIffMultiple.At(a.TermAs[Int]("&(k * b)"), a.TermAs[Int]("&1"), square)))
		difference := a.Have(
			"b·x − 1 is the square times f − b·e",
			"&b * x - &1 = «squareMod» * (f - &b * e)",
			ByArith(Scaled(a.TermAs[Int]("&b"), gap), lifted, int_embed.OfNumMul.At(k, b)))
		a.Take(a.TermAs[Int]("&b"))
		a.Show(
			"so &b is an inverse of x modulo the square",
			By(
				difference,
				int_congruence.CongruentIffMultiple.At(a.TermAs[Int]("&b * x"), a.TermAs[Int]("&1"), square)))
	})
}

// unitFactor — an integer factor a + p·w with p ∤ a, between two positive
// natural numbers, contributes no multiplicity of p: it is positive, so
// it is the image of a natural number congruent to a modulo p, which p
// does not divide.
func unitFactor(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀p u v a:num. ∀w:int.",
		Hypotheses: []string{
			"nat_prime(p)",
			"0 < u",
			"0 < v",
			"¬(p ∣ a)",
			"int_of_num(v) = «unit» * int_of_num(u)",
		},
		Conclusion: "nat_multiplicity(p, v) = nat_multiplicity(p, u)",
	}, func(q *Argument, p, u, v, a *Expr[Nat], w *Expr[Int], h Fact) {
		pos := q.Have(
			"both natural factors are positive as integers",
			"int_of_num(0) < int_of_num(u) ∧ int_of_num(0) < int_of_num(v)",
			By(h, int_embed.OfNumLt))
		positive := q.Have(
			"the integer multiplier between the two positive numbers is positive",
			"int_of_num(0) < «unit»",
			ByArith(
				h,
				pos,
				int_real_lift.LessThanMulRightEq.At(
					q.TermAs[Int]("0"), q.TermAs[Int]("«unit»"), q.TermAs[Int]("int_of_num(u)"))))
		section := q.Have(
			"the multiplier is represented by its natural part",
			"int_of_num(«natural unit») = «unit»",
			ByArith(positive, int_embed.NumOfIntSection.At(q.TermAs[Int]("«unit»"))))
		nz := q.Have(
			"both natural factors are nonzero",
			"«natural unit» ≠ 0 ∧ u ≠ 0",
			ByArith(positive, section, h))
		k := q.TermAs[Nat]("«natural unit»")
		product := q.Have(
			"the integer equality is a natural factorization",
			"v = «natural unit» * u",
			By(
				h,
				section,
				int_embed.OfNumMul.At(k, u),
				int_embed.OfNumEq.At(v, q.TermAs[Nat]("«natural unit» * u"))))
		difference := q.Have(
			"the multiplier differs from a by a multiple of p",
			"int_of_num(«natural unit») - int_of_num(a) = int_of_num(p) * w",
			ByArith(section))
		residue := q.Have(
			"the multiplier and a are congruent modulo p",
			"nat_cong(«natural unit», a, p)",
			By(
				difference,
				int_congruence.CongruentIffMultiple.At(
					q.TermAs[Int]("int_of_num(«natural unit»)"),
					q.TermAs[Int]("int_of_num(a)"),
					q.TermAs[Int]("int_of_num(p)")),
				int_congruence.OfNumCongruent.At(k, a, p)))
		primeTo := q.Have(
			"the multiplier is not divisible by p",
			"¬(p ∣ «natural unit»)",
			By(h, residue, nat_congruence.CongDef.At(k, a, p), nat_divides.DividesMod))
		q.Show(
			"the extra factor contributes multiplicity zero",
			By(
				h,
				nz,
				product,
				primeTo,
				nat_multiplicity.MultiplicityOfNonDivisor.At(p, k),
				nat_multiplicity.MultiplicityMul.At(p, k, u),
				nat_arith.Add))
	})
}

// MultiplicityPrimePowerFactor — a factor pᵈ times a unit modulo p raises
// the multiplicity of p by d: when v = pᵈ·(a + p·w)·u in the integers,
// with u and v positive and p ∤ a, the factor a + p·w contributes nothing
// and pᵈ contributes d.
var MultiplicityPrimePowerFactor = multiplicityPrimePowerFactorThm{family.Add(registry.ProofEntry{
	Name: "MultiplicityPrimePowerFactor", Key: "prop_7ba09d665e2b783d",
	Build: family.Sections(Statement{
		Binders: "∀p u v a d:num. ∀w:int.",
		Hypotheses: []string{
			"nat_prime(p)",
			"0 < u",
			"0 < v",
			"¬(p ∣ a)",
			"int_of_num(v) = int_of_num(p ^ d) * «unit» * int_of_num(u)",
		},
		Conclusion: "nat_multiplicity(p, v) = nat_multiplicity(p, u) + d",
		Abbrev: Abbrev{
			{Name: "unit", Text: "int_of_num(a) + int_of_num(p) * w"},
			{Name: "natural unit", Text: "num_of_int(int_of_num(a) + int_of_num(p) * w)"},
		},
	}, func(ctx *Script, head string) *GoalStackNode {
		unchanged := unitFactor(ctx)
		return ctx.Theorem(head, func(a *Argument, p, u, v, aa, d *Expr[Nat], w *Expr[Int], h Fact) {
			big := a.Have(
				"a prime is at least two",
				"2 ≤ p",
				By(h, nat_prime.PrimeAtLeastTwo))
			power := a.Have(
				"the prime power is positive",
				"0 < p ^ d",
				ByArith(big, nat_order.PowPositive.At(p, d)))
			pd := a.TermAs[Nat]("p ^ d")
			unit := a.TermAs[Int]("«unit»")
			pi := a.TermAs[Int]("int_of_num(p ^ d)")
			factor := a.Have(
				"separate the prime power from the unit factor",
				"int_of_num(v) = «unit» * int_of_num(p ^ d * u)",
				By(
					h,
					int_embed.OfNumMul.At(pd, u),
					int_real_lift.MulSym.At(pi, unit),
					int_real_lift.MulAssoc.At(unit, pi, a.TermAs[Int]("int_of_num(u)"))))
			a.Show(
				"the unit factor contributes nothing and the prime power contributes d",
				ByArith(
					h,
					power,
					factor,
					At(unchanged, p, a.TermAs[Nat]("p ^ d * u"), v, aa, w),
					nat_multiplicity.MultiplicityMul.At(p, pd, u),
					nat_multiplicity.MultiplicityPrimePower.At(p, d)))
		})
	}),
})}

// IntegerDeterminantMultiplicityGrowth — for an integer matrix C and a
// prime l that does not divide det C, positive counts H(k) with H(k) =
// det(I − Cᵏ) have l-adic valuations that grow with slope the dimension
// along the powers of l: for some m, the valuation at b·m·lʲ is a constant
// plus d·j for every b prime to l. C is invertible modulo l², so a positive
// power Cᵐ is congruent to the identity modulo l²; from there a further
// l-th power multiplies the count by lᵈ times a unit modulo l, and a power
// prime to l multiplies it by a unit modulo l.
var IntegerDeterminantMultiplicityGrowth = integerDeterminantMultiplicityGrowthThm{family.Add(registry.ProofEntry{
	Name: "IntegerDeterminantMultiplicityGrowth", Key: "prop_72a622a1b752338a",
	Build: family.Sections(Statement{
		Binders: "∀C:(num → num → int). ∀H:(num → num). ∀d l:num.",
		Hypotheses: []string{
			"matrix_over(int_ring, d, C)",
			"nat_prime(l)",
			"¬(l ∣ determinant(int_ring, d, C))",
			"∀k:num. 0 < k ⇒ 0 < H(k) ∧ int_of_num(H(k)) = «detAt»(«matPower»(k))",
		},
		Conclusion: "∃m c:num. " +
			"    0 < m ∧ (∀j b:num. 0 < b ∧ ¬(l ∣ b) ⇒ «valuation»(b * m * l ^ j) = c + d * j)",
		Abbrev: Abbrev{
			{Name: "squareMod", Text: "int_of_num(l) * int_of_num(l)"},
			{Name: "matPower", Text: "λk:num. matrix_pow(int_ring, d, C, k)"},
			{Name: "detAt", Text: "λX:(num → num → int). " +
				"    determinant(int_ring, d, matrix_sub(int_ring, matrix_identity(int_ring, d), X))"},
			{Name: "valuation", Text: "λk:num. nat_multiplicity(l, H(k))"},
			{Name: "nested", Text: "λr:num. λs:num. matrix_pow(int_ring, d, «matPower»(r), s)"},
		},
	}, func(ctx *Script, head string) *GoalStackNode {
		iterate := iteratePrimeGrowth(ctx)
		invertible := inverseModuloSquare(ctx)
		return ctx.Theorem(head, func(
			a *Argument,
			C *Arrow2[Nat, Nat, Int],
			H *Arrow[Nat, Nat],
			d, l *Expr[Nat],
			over, prime, notDivides, counts Fact,
		) {
			integers := int_real_lift.CommRingOn
			square := a.TermAs[Int]("«squareMod»")
			least := a.Have(
				"a prime is at least two",
				"2 ≤ l",
				By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
			base := a.Have(
				"the prime is positive",
				"0 < l",
				ByArith(least))
			notOne := a.Have(
				"a prime does not divide one",
				"¬(l ∣ 1)",
				ByArith(least, nat_divides.DividesOne.At(l)))
			v, inverse := a.ObtainAs[Int](
				"the determinant is invertible modulo the square of the prime",
				"∃v:int. v * determinant(int_ring, d, C) ≡ &1 (mod «squareMod»)",
				By(prime, notDivides, At(invertible, l, a.TermAs[Int]("determinant(int_ring, d, C)"))))
			nonzero := a.Have(
				"the square of the prime is not zero",
				"«squareMod» ≠ &0",
				ByArith(least))
			m, period := a.ObtainAs[Nat](
				"choose a positive period of the matrix modulo the square",
				"∃m:num. "+
					"    0 < m ∧ "+
					"    (∀i j:num. ∃z:int. "+
					"        «matPower»(m, i, j) = matrix_identity(int_ring, d, i, j) + «squareMod» * z)",
				By(over, nonzero, inverse, IntegerMatrixResiduePeriod.At(C, d, square, v)))
			periodic := a.Conjuncts(
				period,
				"the period is positive",
				"its power is congruent to the identity")
			powers := a.Have(
				"powers are still integer matrices",
				"∀k:num. matrix_over(int_ring, d, «matPower»(k))",
				By(over, matrix.MatrixPowerOver.Read(integers)))
			compose := a.Have(
				"iterated powers multiply the exponents",
				"∀r t:num. «nested»(r, t) = «matPower»(r * t)",
				By(over, matrix.MatrixPowerMultiply.Read(integers)))
			identity := a.TermAs[Fun2[Nat, Nat, Int]]("matrix_identity(int_ring, d)")
			congruent := a.Have(
				"each multiple of the period gives the identity modulo the square",
				"∀t i j:num. ∃z:int. "+
					"    «matPower»(m * t, i, j) = matrix_identity(int_ring, d, i, j) + «squareMod» * z",
				Derive(func(q *Argument) {
					t := q.FixAs[Nat]("t")
					i := q.FixAs[Nat]("i")
					j := q.FixAs[Nat]("j")
					q.Show(
						"raise the congruence of the period matrix to the t-th power",
						By(
							over,
							periodic[1],
							powers.At(m),
							compose.At(m, t),
							compose.At(q.TermAs[Nat]("0"), t),
							matrix.MatrixIdentityOver.Read(integers).At(d),
							matrix.MatrixPowerEquations.At(q.TermAs[RingOps[Int]]("int_ring"), d, C),
							nat_arith.MulLeftZeroClause.At(t),
							set_basic.InUniv,
							matrix.MatrixPowerCongruent.Read(integers).At(
								d,
								q.MemberOf[on.Any](square, int_real_lift.IntegerRingCarrierUniversal.At(square)),
								q.TermAs[Fun2[Nat, Nat, Int]]("«matPower»(m)"),
								identity,
								t,
								i,
								j)))
				}))
			factors := a.Have(
				"unipotent powers yield the two integer factorizations",
				"∀t:num. "+
					"    (∃w:int. "+
					"        «detAt»(«nested»(m * t, l)) = "+
					"        int_of_num(l ^ d) * (int_of_num(1) + int_of_num(l) * w) * «detAt»(«matPower»(m * t))) ∧ "+
					"    (∀b:num. ∃w:int. "+
					"        «detAt»(«nested»(m * t, b)) = "+
					"        (int_of_num(b ^ d) + int_of_num(l) * w) * «detAt»(«matPower»(m * t)))",
				Derive(func(q *Argument) {
					t := q.FixAs[Nat]("t")
					q.Show(
						"apply the integer factorizations at this multiple of the period",
						By(
							powers.At(q.TermAs[Nat]("m * t")),
							congruent.At(t),
							integerUnipotentDeterminants.At(q.TermAs[Fun2[Nat, Nat, Int]]("«matPower»(m * t)"), d, l)))
				}))
			counted := a.Have(
				"H is positive at m·t, m·t·l and b·m·t, where it counts those powers",
				Statement{
					Binders: "∀t b:num.",
					Hypotheses: []string{
						"0 < t",
						"0 < b",
					},
					Conclusion: "0 < H(m * t) ∧ " +
						"0 < H(m * t * l) ∧ " +
						"0 < H(b * m * t) ∧ " +
						"int_of_num(H(m * t)) = «detAt»(«matPower»(m * t)) ∧ " +
						"int_of_num(H(m * t * l)) = «detAt»(«nested»(m * t, l)) ∧ " +
						"int_of_num(H(b * m * t)) = «detAt»(«nested»(m * t, b))",
				},
				Derive(func(q *Argument) {
					q.FixAs[Nat]("t")
					c := q.FixAs[Nat]("b")
					positive := q.Assume()
					q.Show(
						"the three indices are positive, and a further power multiplies the exponents",
						ByArith(
							periodic[0],
							base,
							positive,
							compose.At(q.TermAs[Nat]("m * t"), l),
							compose.At(q.TermAs[Nat]("m * t"), c),
							counts.At(q.TermAs[Nat]("m * t")),
							counts.At(q.TermAs[Nat]("m * t * l")),
							counts.At(q.TermAs[Nat]("b * m * t"))))
				}))
			advance := a.Have(
				"raising the matrix to the prime power increases the valuation by its dimension",
				"∀t:num. 0 < t ⇒ «valuation»(m * t * l) = «valuation»(m * t) + d",
				Derive(func(q *Argument) {
					t := q.FixAs[Nat]("t")
					positive := q.Assume()
					q.Show(
						"the unit factor contributes nothing and the prime power contributes d",
						By(
							prime,
							notOne,
							positive,
							base,
							counted.At(t, l),
							factors.At(t),
							At(
								MultiplicityPrimePowerFactor,
								l,
								q.TermAs[Nat]("H(m * t)"),
								q.TermAs[Nat]("H(m * t * l)"),
								q.TermAs[Nat]("1"),
								d)))
				}))
			stable := a.Have(
				"raising to a power prime to l preserves the valuation",
				"∀t b:num. 0 < t ∧ 0 < b ∧ ¬(l ∣ b) ⇒ «valuation»(b * m * t) = «valuation»(m * t)",
				Derive(func(q *Argument) {
					t := q.FixAs[Nat]("t")
					c := q.FixAs[Nat]("b")
					positive := q.Assume()
					q.Show(
						"the valuation at b·m·t is the valuation at m·t",
						By(
							prime,
							positive,
							counted.At(t, c),
							factors.At(t),
							nat_arith.NatPow,
							nat_arith.AddZero,
							int_real_lift.MulLeftIdentity,
							nat_prime.PrimeDividesPower.At(l, c, d),
							At(
								MultiplicityPrimePowerFactor,
								l,
								q.TermAs[Nat]("H(m * t)"),
								q.TermAs[Nat]("H(b * m * t)"),
								q.TermAs[Nat]("b ^ d"),
								q.TermAs[Nat]("0"))))
				}))
			a.Take(m)
			a.Take(a.TermAs[Nat]("«valuation»(m)"))
			a.Show(
				"the initial valuation provides the constant term",
				SplitConjAll(
					Case(
						"the chosen period is positive",
						By(periodic[0])),
					Case(
						"the prime powers sum the successive increments",
						Derive(func(q *Argument) {
							j := q.FixAs[Nat]("j")
							c := q.FixAs[Nat]("b")
							coprime := q.Assume()
							q.Show(
								"iterate the two valuation recurrences",
								By(
									base,
									advance,
									stable,
									coprime,
									At(iterate, q.TermAs[Fun[Nat, Nat]]("«valuation»"), m, l, d, j, c)))
						}))))
		})
	}),
})}
