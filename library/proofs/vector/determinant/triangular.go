package determinant

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// DeterminantTriangular — the determinant of an upper triangular matrix
// is its diagonal product: every other permutation p sends some row r
// below the diagonal, and the product of the entries p picks, its factor
// at row r singled out (ModuleSumDelete), is zero times a member of c.
var DeterminantTriangular = determinantTriangularThm{family.Add(registry.ProofEntry{
	Name: "DeterminantTriangular",
	Key:  "prop_f7a93f93facfca59",
	Build: family.Theorem(Statement{
		Binders: "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(c, n, P)",
			"∀i j:num. j < i ∧ i < n ⇒ P(i, j) = c.zero",
		},
		Conclusion: "determinant(c, n, P) = module_sum(c.mul, c.one, {i:num | i < n}, λi:num. P(i, i))",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		given Fact,
	) {
		hypotheses := a.Conjuncts(
			given,
			"P is a matrix over c",
			"and it vanishes below the diagonal")
		over, lower := hypotheses[0], hypotheses[1]
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		entries := a.Have(
			"every matrix entry lies in the ring carrier",
			"∀i j:num. P(i, j) ∈ c.carrier",
			By(over, matrix.MatrixOverEntries.Read(c).At(n, P)))
		finite := a.Have(
			"the index set and its supported permutation group are finite",
			"finite({i:num | i < n}) ∧ finite(symmetric_group({i:num | i < n}))",
			By(num_segment.FiniteBelowStrict.At(n), symmetric_group.SymmetricGroupFinite.At(indices)))
		term, termDef := a.LetAs[Fun[Permutation[Nat], A]](
			"term",
			"λp:permutation(num). "+
				"    «sign»(p) * module_sum(c.mul, c.one, {i:num | i < n}, λi:num. P(i, permutation_map(p, i)))")
		termsIn := a.Have(
			"each signed term lies in the carrier",
			"∀p:permutation(num). term(p) ∈ c.carrier",
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[Nat]]()
				b.Show(
					"its sign and its product of entries lie in c, which is closed under products",
					By(over, termDef, LeibnizFactorsIn.Read(c).At(n, P, p), comm_ring.MulIn.Read(c)))
			}))
		multiplicative := comm_ring.MulMonoidOn.Read(c)
		identity := a.TermAs[Permutation[Nat]]("permutation_identity")
		identityIn := a.Have(
			"the identity permutation is supported on the index set: "+
				"the permutations of the points below n are a subgroup",
			"permutation_identity ∈ symmetric_group({i:num | i < n})",
			By(
				group.SubgroupOne.At(
					a.TermAs[group.GroupOps[Permutation[Nat]]]("permutation_group"),
					a.TermAs[Set[Permutation[Nat]]]("symmetric_group({i:num | i < n})")),
				symmetric_group.SymmetricGroupSubgroup.At(indices)))
		vanishes := a.Have(
			"every supported nonidentity permutation contributes zero",
			Statement{
				Binders: "∀p:permutation(num).",
				Hypotheses: []string{
					"p ∈ symmetric_group({i:num | i < n})",
					"p ≠ permutation_identity",
				},
				Conclusion: "term(p) = c.zero",
			},
			Derive(func(b *Argument) {
				p := b.FixAs[Permutation[Nat]]()
				nonidentity := b.Assume()
				r, below := b.ObtainAs[Nat](
					"p sends some row r below the diagonal",
					"∃r:num. r < n ∧ permutation_map(p, r) < r",
					By(nonidentity, symmetric_group.PermutationMovesSomePointDown.At(n, p)))
				factors := b.TermAs[Fun[Nat, A]]("λi:num. P(i, permutation_map(p, i))")
				zeroEntry := b.Have(
					"the entry p picks in row r lies below the diagonal, so it is zero",
					"P(r, permutation_map(p, r)) = c.zero",
					By(below, lower))
				restIn := b.Have(
					"the product over the other rows lies in c",
					"module_sum(c.mul, c.one, delete({i:num | i < n}, r), λi:num. P(i, permutation_map(p, i))) ∈ "+
						"c.carrier",
					By(
						entries,
						finite,
						finite_set.FiniteDeleteImp.At(indices, r),
						finite_sum.ModuleSumIn.Read(multiplicative).At(
							b.TermAs[Set[Nat]]("delete({i:num | i < n}, r)"), factors)))
				zeroProduct := b.Have(
					"so the product of the entries p picks is zero, row r's factor singled out",
					"module_sum(c.mul, c.one, {i:num | i < n}, λi:num. P(i, permutation_map(p, i))) = c.zero",
					By(
						below,
						entries,
						finite,
						zeroEntry,
						restIn,
						finite_sum.ModuleSumDelete.Read(multiplicative).At(indices, r, factors),
						comm_ring.MulLeftZeroOn.Read(c)))
				b.Show(
					"either sign times the zero product is zero",
					By(
						zeroProduct,
						termDef,
						comm_ring.OneIn.Read(c),
						comm_ring.NegIn.Read(c),
						comm_ring.MulRightZeroOn.Read(c)))
			}))
		identityTerm := a.Have(
			"the identity summand is exactly the diagonal product",
			"term(permutation_identity) = module_sum(c.mul, c.one, {i:num | i < n}, λi:num. P(i, i))",
			Derive(func(b *Argument) {
				b.Do(termDef.Rw(), Simp(
					Fwd(symmetric_group.MapIdentity.Inst[Nat]()),
					Fwd(symmetric_group.PermutationIdentityEven)))
				diagonalIn := b.Have(
					"the diagonal product lies in the carrier",
					"module_sum(c.mul, c.one, {i:num | i < n}, λi:num. P(i, i)) ∈ c.carrier",
					By(
						entries,
						finite,
						finite_sum.ModuleSumIn.Read(multiplicative).At(
							indices, b.TermAs[Fun[Nat, A]]("λi:num. P(i, i)"))))
				b.Show(
					"multiplication by the sign one leaves that product unchanged",
					ByArith(c, diagonalIn))
			}))
		soleTerm := a.Have(
			"the finite Leibniz sum has only its identity term",
			"module_sum(c.add, c.zero, symmetric_group({i:num | i < n}), term) = term(permutation_identity)",
			By(
				termsIn,
				vanishes,
				finite,
				identityIn,
				finite_sum.ModuleSumAtOneIndex.Read(
					comm_ring.AddMonoidOn.Read(c)).AsFact().At(
					a.TermAs[Set[Permutation[Nat]]]("symmetric_group({i:num | i < n})"), identity, term)))
		a.Show(
			"evaluating the surviving identity term gives the diagonal product",
			Simp(Fwd(DeterminantDef), Rev(termDef), Fwd(soleTerm), Fwd(identityTerm)),
			Basic())
	}),
})}

// DeterminantScale — A scalar multiplying each row contributes its d-th power to the determinant.
var DeterminantScale = determinantScaleThm{family.Add(registry.ProofEntry{
	Name: "DeterminantScale",
	Key:  "prop_61f300a7e1ac47bb",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P:(num→num→A).",
		Hypotheses: []string{"c∈R.carrier ∧ matrix_over(R, d, P)"},
		Conclusion: "matrix_over(R, d, «scalar multiple»(c, P)) ∧ " +
			"determinant(R, d, «scalar multiple»(c, P))=monoid_pow(R.mul, R.one, c, d)*determinant(R, d, P)",
		Abbrev: Abbrev{
			{Name: "sDiag", Text: "λi:num. λj:num. COND(i=j ∧ i<d, c, R.zero)"},
			{Name: "rowsD", Text: "{k:num|k<d}"},
		},
	}, determinantScale),
})}

// scalarDiagonal — Multiply the constant diagonal entries.
func scalarDiagonal(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀c:A.",
		Hypotheses: []string{"c∈R.carrier"},
		Conclusion: "matrix_over(R, d, «sDiag») ∧ " +
			"determinant(R, d, «sDiag»)=monoid_pow(R.mul, R.one, c, d)",
	}, func(arg *Argument, R comm_ring.CommRingFact[on.R], d *Expr[Nat], c *Expr[A], given Fact) {
		over := arg.Have(
			"the scalar diagonal has ring entries and zero padding",
			"matrix_over(R, d, «sDiag»)",
			Derive(func(arg *Argument) {
				arg.Do(Simp(Fwd(matrix.MatrixOverDef)))
				arg.Do(Simp(Fwd(matrix.MatrixDef), Fwd(vec_space.VecDef)))
				zeroRows := arg.Have(
					"the rows outside the square are zero",
					"∀i:num. d ≤ i ⇒ (λj:num. «sDiag»(i, j)) = vec_zero(R.zero)",
					Derive(func(arg *Argument) {
						arg.FixAs[Nat]("i")
						outside := arg.Assume()
						arg.Show(
							"the scalar diagonal has ring entries and zero padding",
							Funext(),
							Simp(Fwd(vec_space.VecZeroDef)),
							By(outside, nat_order.NotLessThan))
					}))
				arg.Show(
					"the scalar diagonal has ring entries and zero padding",
					By(comm_ring.ZeroIn.Read(R), zeroRows, given, nat_order.NotLessThan))
			}))
		triangular := arg.Have(
			"the scalar diagonal vanishes below its diagonal",
			"∀i j:num. j < i ∧ i < d ⇒ «sDiag»(i, j) = R.zero",
			ByArith())
		diagonal := arg.Have(
			"its determinant is the product of its diagonal entries",
			"determinant(R, d, «sDiag») = module_sum(R.mul, R.one, «rowsD», λi:num. «sDiag»(i, i))",
			By(
				over,
				triangular,
				At(DeterminantTriangular.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("«sDiag»"))))
		multiplicative := arg.Have(
			"the factors multiply in the ring monoid",
			"comm_monoid_on(R.carrier, R.mul, R.one)",
			By(comm_ring.MulMonoidOn.Read(R)))
		size := arg.Have(
			"there are exactly d active diagonal positions",
			"finite(«rowsD») ∧ card(«rowsD») = d",
			By(num_segment.FiniteBelowStrict.At(d), num_segment.CardBelowStrict.At(d)))
		constant := arg.Have(
			"each factor on the diagonal equals the scalar",
			"module_sum(R.mul, R.one, «rowsD», λi:num. «sDiag»(i, i)) = "+
				"module_sum(R.mul, R.one, «rowsD», λi:num. c)",
			BySets(At(
				finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
				arg.TermAs[Op[A]]("R.mul"),
				arg.TermAs[A]("R.one"),
				arg.TermAs[Set[Nat]]("«rowsD»"),
				arg.TermAs[Fun[Nat, A]]("λi:num. «sDiag»(i, i)"),
				arg.TermAs[Fun[Nat, A]]("λi:num. c"))))
		arg.Show(
			"multiply the constant diagonal entries",
			By(
				given,
				over,
				diagonal,
				size,
				constant,
				At(finite_sum.ModuleSumConstant.Read(multiplicative), arg.TermAs[Set[Nat]]("«rowsD»"), c)))
	})
}

// determinantScale — A scalar multiplying each row contributes its d-th power to the determinant.
func determinantScale(ctx *Script, headline string) *GoalStackNode {
	scalarDiagonalRule := scalarDiagonal(ctx)
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		identity := arg.Have(
			"left multiplication by the identity preserves the matrix",
			"matrix_over(R, d, matrix_identity(R, d)) ∧ matrix_product(R, d, matrix_identity(R, d), P)=P",
			By(
				given,
				At(matrix.MatrixProductLeftIdentity.Inst[A](), arg.TermAs[RingOps[A]]("R"), d, P),
				At(matrix.MatrixIdentityOver.Read(R), d)))
		zero := arg.Have(
			"left multiplication by zero gives the zero matrix",
			"matrix_over(R, d, «zero matrix») ∧ matrix_product(R, d, «zero matrix», P)=«zero matrix»",
			By(R, given, At(matrix.MatrixProductZero, arg.TermAs[RingOps[A]]("R"), d, P)))
		diagonal := arg.Have(
			"the scalar diagonal has determinant equal to the scalar power",
			"matrix_over(R, d, «sDiag») ∧ determinant(R, d, «sDiag»)=monoid_pow(R.mul, R.one, c, d)",
			By(
				R,
				given,
				At(ctx.AtTypeVars(scalarDiagonalRule, TypeBinder.BindA[A]()), arg.TermAs[RingOps[A]]("R"), d, c)))
		asCombination := arg.Have(
			"the scalar diagonal is the scalar multiple of the identity",
			"«sDiag»=«linear combination»(c, «zero matrix», matrix_identity(R, d))",
			Funext(),
			Simp(Fwd(matrix.MatrixIdentityDef)),
			By(
				comm_ring.MulRightZeroOn.Read(R),
				comm_ring.MulMonoidOn.Read(R),
				comm_ring.AddMonoidOn.Read(R),
				comm_ring.ZeroIn.Read(R),
				given,
				comm_monoid.RightIdentityOn,
				comm_monoid.LeftIdentityOn))
		product := arg.Have(
			"the scalar diagonal scales every row of the matrix",
			"matrix_product(R, d, «sDiag», P)=«linear combination»(c, «zero matrix», P)",
			By(
				R,
				given,
				asCombination,
				zero,
				identity,
				At(
					matrix.MatrixProductDistributes,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]]("«zero matrix»"),
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					P)))
		entries := arg.Have(
			"the matrix entries belong to the ring",
			"∀i j:num. P(i, j)∈R.carrier",
			By(given, At(matrix.MatrixOverEntries.Read(R), d, P)))
		scaled := arg.Have(
			"adding zero leaves the scaled entries unchanged",
			"«linear combination»(c, «zero matrix», P)=«scalar multiple»(c, P)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"adding zero leaves the scaled entries unchanged",
					ByArith(R, given, At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
			}))
		arg.Show(
			"a scalar multiplying each row contributes its d-th power to the determinant",
			By(
				diagonal,
				scaled,
				product,
				given,
				At(matrix.MatrixProductOver.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("«sDiag»"), P),
				At(DeterminantMultiplicative.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("«sDiag»"), P)))
	})
}

// DeterminantIdentity — the identity matrix has determinant one: it is
// upper triangular, so its determinant is the product of its diagonal
// entries (DeterminantTriangular), each of them one, and a finite product
// of ones is one (ModuleSumIdentity), the empty product at n = 0
// among them.
var DeterminantIdentity = determinantIdentityThm{family.Add(registry.ProofEntry{
	Name: "DeterminantIdentity",
	Key:  "prop_91e7c27796281504",
	Build: family.Theorem(
		"∀c:comm_ring_on(A). ∀n:num. determinant(c, n, matrix_identity(c, n)) = c.one",
		determinantIdentity),
})}

func determinantIdentity(a *Argument, c comm_ring.CommRingFact[on.C], n *Expr[Nat]) {
	upper := a.Have(
		"every entry strictly below the diagonal is zero",
		"∀i j:num. j < i ∧ i < n ⇒ matrix_identity(c, n, i, j) = c.zero",
		Derive(func(b *Argument) {
			b.FixAs[Nat]("i")
			b.FixAs[Nat]("j")
			below := b.Assume()
			distinct := b.Have(
				"a below-diagonal entry has distinct indices",
				"i ≠ j",
				ByArith(below))
			b.Show(
				"the off-diagonal entry is zero",
				Simp(Fwd(matrix.MatrixIdentityDef)),
				By(distinct))
		}))
	unitDiagonal := a.Have(
		"the diagonal has finitely many entries below n, all equal to one",
		"finite({i:num | i < n}) ∧ (∀i:num. i ∈ {j:num | j < n} ⇒ matrix_identity(c, n, i, i) = c.one)",
		Simp(Fwd(matrix.MatrixIdentityDef)),
		BySets(num_segment.FiniteBelowStrict.At(n)))
	identity := a.MatAs[A, DimN, DimN]("matrix_identity(c, n)")
	a.Show(
		"the triangular formula reduces the determinant to a product of ones",
		CalcEq(Leg(
			a.TermAs[A]("module_sum(c.mul, c.one, {i:num | i < n}, λi:num. matrix_identity(c, n, i, i))"),
			"evaluate the upper triangular determinant",
			By(upper, matrix.MatrixIdentityOver.Read(c).At(n), DeterminantTriangular.Read(c).At(n, identity))),
			FinalLeg(
				"the finite product of its diagonal ones is one",
				By(
					unitDiagonal,
					finite_sum.ModuleSumIdentity.Read(comm_ring.MulMonoidOn.Read(c)).At(
						a.TermAs[Set[Nat]]("{i:num | i < n}"),
						a.TermAs[Fun[Nat, A]]("λi:num. matrix_identity(c, n, i, i)"))))))
}

// DiagonalTraceDeterminant — a diagonal matrix with its diagonal values in a
// commutative ring is a matrix over the ring, its trace is the sum and its
// determinant the product of the diagonal values: it vanishes below the
// diagonal, so its determinant is the product of its diagonal.
var DiagonalTraceDeterminant = diagonalTraceDeterminantThm{family.Add(registry.ProofEntry{
	Name: "DiagonalTraceDeterminant",
	Key:  "prop_8cc1f5b46c1a8c22",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀v:(num → A).",
		Hypotheses: []string{
			"∀i:num. i < n ⇒ v(i) ∈ R.carrier",
		},
		Conclusion: "matrix_over(R, n, «diagonal») ∧ " +
			"matrix_trace(R, n, «diagonal») = module_sum(R.add, R.zero, {i:num | i < n}, v) ∧ " +
			"determinant(R, n, «diagonal») = module_sum(R.mul, R.one, {i:num | i < n}, v)",
		Abbrev: Abbrev{
			{Name: "diagonal", Text: "λi:num. λj:num. COND(i < n ∧ i = j, v(i), R.zero)"},
		},
	},
		func(a *Argument, R comm_ring.CommRingFact[on.R], n *Expr[Nat], v *Arrow[Nat, A], h Fact) {
			ring := a.TermAs[RingOps[A]]("R")
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			diagonal := a.TermAs[Fun2[Nat, Nat, A]]("«diagonal»")
			entriesIn := a.Have(
				"each entry is a diagonal value or zero",
				"∀i j:num. «diagonal»(i, j) ∈ R.carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					b.Show(
						"the diagonal values and zero lie in the ring",
						By(comm_ring.ZeroIn.Read(R), At(h, i)))
				}),
			)
			padding := a.Have(
				"the matrix vanishes outside the n × n square",
				"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «diagonal»(i, j) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					padded := b.Assume()
					offDiagonal := b.Have(
						"a position outside the square is off the diagonal",
						"¬(i < n ∧ i = j)",
						ByArith(padded))
					b.Show(
						"zero fills it",
						By(offDiagonal))
				}),
			)
			diagonalOver := a.Have(
				"the diagonal matrix is a matrix over the ring",
				"matrix_over(R, n, «diagonal»)",
				By(R, entriesIn, padding, matrix.MatrixOverEntries.At(ring, n, diagonal)),
			)
			triangular := a.Have(
				"the entries below the diagonal vanish",
				"∀i j:num. j < i ∧ i < n ⇒ «diagonal»(i, j) = R.zero",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.FixAs[Nat]("j")
					below := b.Assume()
					offDiagonal := b.Have(
						"a position below the diagonal is off it",
						"¬(i < n ∧ i = j)",
						ByArith(below))
					b.Show(
						"zero fills it",
						By(offDiagonal))
				}),
			)
			diagonalEntries := a.Have(
				"the diagonal entries are the values",
				"∀i:num. i ∈ {i:num | i < n} ⇒ «diagonal»(i, i) = v(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					below := b.Assume()
					b.Show(
						"read the entry on the diagonal",
						BySets(below))
				}),
			)
			trace := a.Have(
				"the trace adds the diagonal values",
				"matrix_trace(R, n, «diagonal») = module_sum(R.add, R.zero, {i:num | i < n}, v)",
				By(
					diagonalEntries,
					matrix.MatrixTraceDef.At(ring, n, diagonal),
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[A]]("R.add"),
						a.TermAs[A]("R.zero"),
						indices,
						a.TermAs[Fun[Nat, A]]("λi:num. «diagonal»(i, i)"),
						v)),
			)
			a.Show(
				"a triangular matrix has the product of its diagonal as determinant",
				By(
					trace,
					R,
					diagonalOver,
					triangular,
					diagonalEntries,
					DeterminantTriangular.At(ring, n, diagonal),
					finite_sum.ModuleSumCongruence.At(
						a.TermAs[Op[A]]("R.mul"),
						a.TermAs[A]("R.one"),
						indices,
						a.TermAs[Fun[Nat, A]]("λi:num. «diagonal»(i, i)"),
						v)),
			)
		}),
})}
