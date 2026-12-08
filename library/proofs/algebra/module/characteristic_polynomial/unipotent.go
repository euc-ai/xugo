package characteristic_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// UnipotentPowerDeterminant — For U congruent to the identity modulo ℓ², det(I − U^b) is det(I − U) times a
// factor congruent to b^d modulo ℓ, and det(I − U^ℓ) is det(I − U) times ℓ^d times a factor congruent to one
// modulo ℓ: I − U^b is the geometric sum I + U + … + U^(b−1) times I − U, and that sum is b·I modulo ℓ².
var UnipotentPowerDeterminant = unipotentPowerDeterminantThm{family.Add(registry.ProofEntry{
	Name: "UnipotentPowerDeterminant",
	Key:  "prop_4c95a0e43b0cff06",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀l d:num. ∀U:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, d, U)",
			"∀i j:num. " +
				"    i < d ∧ j < d ⇒ " +
				"    (∃z:A. " +
				"        z ∈ R.carrier ∧ " +
				"        U(i, j) = " +
				"        matrix_identity(R, d, i, j) + " +
				"        monoid_pow(R.add, R.zero, R.one, l) * monoid_pow(R.add, R.zero, R.one, l) * z)",
		},
		Conclusion: "(∃w:A. " +
			"    w ∈ R.carrier ∧ " +
			"    determinant(R, d, «oneMinus»(matrix_pow(R, d, U, l))) = " +
			"    monoid_pow(R.mul, R.one, monoid_pow(R.add, R.zero, R.one, l), d) * " +
			"    (R.one + monoid_pow(R.add, R.zero, R.one, l) * w) * " +
			"    determinant(R, d, «oneMinus»(U))) ∧ " +
			"(∀b:num. ∃w:A. " +
			"    w ∈ R.carrier ∧ " +
			"    determinant(R, d, «oneMinus»(matrix_pow(R, d, U, b))) = " +
			"    (monoid_pow(R.mul, R.one, monoid_pow(R.add, R.zero, R.one, b), d) + " +
			"        monoid_pow(R.add, R.zero, R.one, l) * w) * " +
			"    determinant(R, d, «oneMinus»(U)))",
		Abbrev: Abbrev{
			// The linear combination P + c·Q, the scalar multiple c·P and the zero matrix, as the matrix
			// chapter names them.
			{Name: "linear combination", Text: "λc:A. " +
				"λP:(num → num → A). " +
				"λQ:(num → num → A). " +
				"λi:num. " +
				"λj:num. " +
				"    R.add(P(i, j), R.mul(c, Q(i, j)))"},
			{Name: "scalar multiple", Text: "λc:A. λP:(num → num → A). λi:num. λj:num. R.mul(c, P(i, j))"},
			{Name: "zero matrix", Text: "λi:num. λj:num. R.zero"},
			// I − P.
			{Name: "oneMinus", Text: "matrix_sub(R, matrix_identity(R, d))"},
			// The deviation E of U from the identity, U = I + c·E: inside the square its entries are chosen
			// multipliers, outside it zero.
			{Name: "deviation entry", Text: "λi:num. λj:num. εz:A. " +
				"    z∈R.carrier ∧ U(i, j)=matrix_identity(R, d, i, j)+c*z"},
			{Name: "deviation", Text: "λi:num. λj:num. COND(i<d ∧ j<d, «deviation entry»(i, j), R.zero)"},
			// G is the geometric sum of length b, G·(I − U) = I − U^b, and its residue N modulo c is
			// G = b·I + c·N.
			{Name: "geometric sum and residue", Text: "λb:num. λG:(num→num→A). λN:(num→num→A). " +
				"    matrix_over(R, d, G) ∧ " +
				"    matrix_over(R, d, N) ∧ " +
				"    matrix_product(R, d, G, «oneMinus»(U))=«oneMinus»(matrix_pow(R, d, U, b)) ∧ " +
				"    G=«linear combination»(c, " +
				"        «scalar multiple»(monoid_pow(R.add, R.zero, R.one, b), matrix_identity(R, d)), " +
				"        N)"},
			// One term longer: the next sum I + U·G and the next residue N + E·G.
			{Name: "next sum", Text: "λG:(num→num→A). " +
				"    «linear combination»(R.one, matrix_identity(R, d), matrix_product(R, d, U, G))"},
			{Name: "next residue", Text: "λG:(num→num→A). λN:(num→num→A). " +
				"    «linear combination»(R.one, N, matrix_product(R, d, E, G))"},
			// The scalar matrix a·I perturbed by c²·N, and the identity perturbed by c·N.
			{Name: "perturb", Text: "λa:A. λc:A. λN:(num→num→A). " +
				"    «linear combination»(c*c, «scalar multiple»(a, matrix_identity(R, d)), N)"},
			{Name: "unitPerturb", Text: "λc:A. λN:(num→num→A). " +
				"    «linear combination»(c, matrix_identity(R, d), N)"},
			// a^d.
			{Name: "powerD", Text: "λa:A. monoid_pow(R.mul, R.one, a, d)"},
		},
	}, unipotentPowerDeterminant),
	Reading: "monoid_pow(R.add, R.zero, R.one, l) is the image of the natural number ℓ in R, and " +
		"a congruence modulo it is an equation with a multiple w added. Nothing asks ℓ to be prime or " +
		"b to be positive: at b = 0 the factor is det of the zero matrix, and at ℓ = 0 the matrix U " +
		"is the identity. The use is at a prime ℓ, where the first factor has ℓ-adic valuation " +
		"exactly d and the second is a unit modulo ℓ when ℓ does not divide b. The congruence is " +
		"modulo the square of ℓ, which the first conjunct needs at ℓ = 2: over the integers the 1 × 1 " +
		"matrix 3 is the identity modulo 2, and 1 − 3² = −8 is not 2·(1 + 2w)·(−2) for any integer w.",
})}

// deviationMatrix — The deviation of U from the identity, U = I + c·E, is a matrix over the ring: its entries
// are the multipliers the entrywise congruence chooses.
func deviationMatrix(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀U:(num→num→A).",
		Hypotheses: []string{
			"c∈R.carrier ∧ " +
				"matrix_over(R, d, U) ∧ " +
				"(∀i j:num. i<d ∧ j<d ⇒ ∃z:A. z∈R.carrier ∧ U(i, j)=matrix_identity(R, d, i, j)+c*z)",
		},
		Conclusion: "∃E:(num→num→A). " +
			"    matrix_over(R, d, E) ∧ U=«linear combination»(c, matrix_identity(R, d), E)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		U *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		chosen := arg.Have(
			"the deviation entry represents each entry inside the square",
			Statement{
				Binders: "∀i j:num.",
				Hypotheses: []string{
					"i < d",
					"j < d",
				},
				Conclusion: "«deviation entry»(i, j) ∈ R.carrier ∧ " +
					"U(i, j) = matrix_identity(R, d, i, j) + c * «deviation entry»(i, j)",
			},
			Derive(func(arg *Argument) {
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				active := arg.Assume()
				entryWitness := arg.Have(
					"an entry inside the square has a congruence witness",
					"∃z:A. z∈R.carrier ∧ U(i, j)=matrix_identity(R, d, i, j)+c*z",
					By(given, active))
				arg.Show(
					"the deviation entry represents each entry inside the square",
					By(entryWitness))
			}))
		entries := arg.Have(
			"the deviation has ring-valued entries",
			"∀i j:num. «deviation»(i, j)∈R.carrier",
			By(comm_ring.ZeroIn.Read(R), chosen))
		padding := arg.Have(
			"the deviation is zero outside the square",
			"∀i j:num. d≤i ∨ d≤j ⇒ «deviation»(i, j)=R.zero",
			By(nat_order.NotLessThan))
		over := arg.Have(
			"the deviation is a matrix over the ring",
			"matrix_over(R, d, «deviation»)",
			By(
				entries,
				padding,
				At(matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("«deviation»"))))
		outside := arg.Have(
			"the original and identity matrices vanish outside the square",
			"∀i j:num. d≤i ∨ d≤j ⇒ U(i, j)=R.zero ∧ matrix_identity(R, d, i, j)=R.zero",
			By(
				given,
				At(matrix.MatrixOverEntries.Read(R), d, U),
				At(
					matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)")),
				At(matrix.MatrixIdentityOver.Read(R), d)))
		representation := arg.Have(
			"U is the identity plus c times the deviation",
			"U=«linear combination»(c, matrix_identity(R, d), «deviation»)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				i := arg.FixAs[Nat]("i")
				j := arg.FixAs[Nat]("j")
				arg.Cases(arg.Term("i < d ∧ j < d"))
				arg.When(
					"inside the square the deviation entry is the multiplier the congruence chose",
					func(arg *Argument, inside Fact) {
						arg.Show(
							"U is the identity plus c times the deviation",
							By(inside, At(chosen, i, j)))
					})
				arg.Otherwise(
					"outside the square U, the identity and the deviation all vanish, and 0 = 0 + c·0",
					func(arg *Argument, beyond Fact) {
						outsideIJ := arg.Have(
							"off the square d ≤ i or d ≤ j",
							"d ≤ i ∨ d ≤ j",
							ByArith(beyond))
						zeros := arg.Have(
							"U, the identity and the deviation vanish at (i, j)",
							"U(i, j)=R.zero ∧ matrix_identity(R, d, i, j)=R.zero ∧ «deviation»(i, j)=R.zero",
							By(outsideIJ, At(padding, i, j), At(outside, i, j)))
						arg.Show(
							"U is the identity plus c times the deviation",
							ByArith(R, given, zeros))
					})
			}))
		arg.Show(
			"the deviation of U from the identity is a matrix over the ring",
			Witness(arg.Term("«deviation»")),
			By(representation, over))
	})
}

// linearCombinationOver — A linear combination P + c·Q of two matrices over the ring is a matrix over the
// ring: the closure MatrixProductDistributes states beside the two distributive laws, read with Q as the
// third matrix.
func linearCombinationOver(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P Q:(num→num→A).",
		Hypotheses: []string{"c∈R.carrier ∧ matrix_over(R, d, P) ∧ matrix_over(R, d, Q)"},
		Conclusion: "matrix_over(R, d, «linear combination»(c, P, Q))",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		P, Q *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		arg.Show(
			"P + c·Q is a matrix over the ring",
			By(R, given, At(matrix.MatrixProductDistributes, arg.TermAs[RingOps[A]]("R"), d, c, P, Q, Q)))
	})
}

// identityDifference — I − P is a matrix over the ring, the linear combination I + (−1)·P.
func identityDifference(ctx *Script, linearCombinationOverRule *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, d, P)"},
		Conclusion: "matrix_over(R, d, «oneMinus»(P)) ∧ " +
			"«oneMinus»(P)=«linear combination»(-R.one, matrix_identity(R, d), P)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		identity := arg.Have(
			"the identity matrix lies over the ring",
			"matrix_over(R, d, matrix_identity(R, d))",
			By(At(matrix.MatrixIdentityOver.Read(R), d)))
		entries := arg.Have(
			"entries of the matrix and identity belong to the ring",
			"∀i j:num. P(i, j)∈R.carrier ∧ matrix_identity(R, d, i, j)∈R.carrier",
			By(
				identity,
				given,
				At(matrix.MatrixOverEntries.Read(R), d, P),
				At(
					matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"))))
		sign := arg.Have(
			"minus one belongs to the ring",
			"-R.one∈R.carrier",
			By(comm_ring.NegIn.Read(R), comm_ring.OneIn.Read(R)))
		difference := arg.Have(
			"subtracting the matrix adds minus one times its entries",
			"«oneMinus»(P)=«linear combination»(-R.one, matrix_identity(R, d), P)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"subtracting the matrix adds minus one times its entries",
					Simp(Fwd(matrix.MatrixSubDef)),
					ByArith(R, At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
			}))
		arg.Show(
			"I − P is the matrix I + (−1)·P over the ring",
			By(
				R,
				given,
				identity,
				sign,
				difference,
				At(
					linearCombinationOverRule,
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[A]("-R.one"),
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					P)))
	})
}

// geometricProductStep — One more term of the geometric sum: if G·(I − U) = I − P, then
// (I + U·G)·(I − U) = I − U·P.
func geometricProductStep(ctx *Script, identityDifferenceRule *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀U G P:(num→num→A).",
		Hypotheses: []string{
			"matrix_over(R, d, U) ∧ " +
				"matrix_over(R, d, G) ∧ " +
				"matrix_over(R, d, P) ∧ " +
				"matrix_product(R, d, G, «oneMinus»(U))=«oneMinus»(P)",
		},
		Conclusion: "matrix_over(R, d, «next sum»(G)) ∧ " +
			"matrix_product(R, d, «next sum»(G), «oneMinus»(U))=«oneMinus»(matrix_product(R, d, U, P))",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		U, G, P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		identity := arg.Have(
			"the identity lies over the ring and U·I = U",
			"matrix_over(R, d, matrix_identity(R, d)) ∧ matrix_product(R, d, U, matrix_identity(R, d))=U",
			By(
				given,
				At(matrix.MatrixIdentityOver.Read(R), d),
				At(matrix.MatrixProductRightIdentity.Read(R), d, U)))
		units := arg.Have(
			"both signs of the unit belong to the ring",
			"R.one∈R.carrier ∧ -R.one∈R.carrier",
			By(comm_ring.OneIn.Read(R), comm_ring.NegIn.Read(R)))
		products := arg.Have(
			"U·G and U·P lie over the ring",
			"matrix_over(R, d, matrix_product(R, d, U, G)) ∧ matrix_over(R, d, matrix_product(R, d, U, P))",
			By(
				given,
				At(matrix.MatrixProductOver.Read(R), d, U, G),
				At(matrix.MatrixProductOver.Read(R), d, U, P)))
		differences := arg.Have(
			"I − U lies over the ring and I − P is I + (−1)·P",
			"matrix_over(R, d, «oneMinus»(U)) ∧ "+
				"«oneMinus»(P)=«linear combination»(-R.one, matrix_identity(R, d), P)",
			By(
				given,
				R,
				At(identityDifferenceRule, arg.TermAs[RingOps[A]]("R"), d, U),
				At(identityDifferenceRule, arg.TermAs[RingOps[A]]("R"), d, P)))
		distribute := arg.Have(
			"multiply I + U·G by I − U term by term",
			"matrix_over(R, d, «next sum»(G)) ∧ "+
				"matrix_product(R, d, «next sum»(G), «oneMinus»(U))=«linear combination»(R.one, "+
				"    matrix_product(R, d, matrix_identity(R, d), «oneMinus»(U)), "+
				"    matrix_product(R, d, matrix_product(R, d, U, G), «oneMinus»(U)))",
			By(
				R,
				identity,
				products,
				units,
				differences,
				At(
					matrix.MatrixProductDistributes,
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[A]("R.one"),
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_product(R, d, U, G)"),
					arg.TermAs[Fun2[Nat, Nat, A]]("«oneMinus»(U)"))))
		unitProduct := arg.Have(
			"I·(I − U) = I − U",
			"matrix_product(R, d, matrix_identity(R, d), «oneMinus»(U))=«oneMinus»(U)",
			By(
				R,
				differences,
				At(
					matrix.MatrixProductLeftIdentity.Inst[A](),
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[Fun2[Nat, Nat, A]]("«oneMinus»(U)"))))
		associate := arg.Have(
			"(U·G)·(I − U) = U·(G·(I − U)) = U·(I − P)",
			"matrix_product(R, d, matrix_product(R, d, U, G), «oneMinus»(U))=matrix_product(R, "+
				"    d, "+
				"    U, "+
				"    «oneMinus»(P))",
			By(
				R,
				given,
				differences,
				At(
					matrix.MatrixProductAssociative.Inst[A](),
					arg.TermAs[RingOps[A]]("R"),
					d,
					U,
					G,
					arg.TermAs[Fun2[Nat, Nat, A]]("«oneMinus»(U)"))))
		expand := arg.Have(
			"U·(I − P) = U − U·P",
			"matrix_product(R, d, U, «oneMinus»(P))=«linear combination»(-R.one, "+
				"    U, "+
				"    matrix_product(R, d, U, P))",
			By(
				R,
				given,
				identity,
				units,
				differences,
				At(
					matrix.MatrixProductDistributes,
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[A]("-R.one"),
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					P,
					U)))
		entries := arg.Have(
			"each entry in the resulting cancellation belongs to the ring",
			"∀i j:num. "+
				"    matrix_identity(R, d, i, j)∈R.carrier ∧ "+
				"    U(i, j)∈R.carrier ∧ "+
				"    matrix_product(R, d, U, P, i, j)∈R.carrier",
			By(
				given,
				identity,
				products,
				At(
					matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)")),
				At(matrix.MatrixOverEntries.Read(R), d, U),
				At(
					matrix.MatrixOverEntries.Read(R),
					d,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_product(R, d, U, P)"))))
		cancel := arg.Have(
			"(I − U) + (U − U·P) = I − U·P",
			"«linear combination»(R.one, «oneMinus»(U), «linear combination»(-R.one, U, matrix_product(R, d, U, P)))=«oneMinus»( "+
				"    matrix_product(R, d, U, P))",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"(I − U) + (U − U·P) = I − U·P",
					Simp(Fwd(matrix.MatrixSubDef)),
					ByArith(R, At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
			}))
		arg.Show(
			"(I + U·G)·(I − U) = (I − U) + U·(I − P) = I − U·P",
			By(distribute, unitProduct, associate, expand, cancel))
	})
}

// geometricResidueStep — The residue of the next geometric sum is the old residue plus E·G.
func geometricResidueStep(ctx *Script, linearCombinationOverRule *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀a c:A. ∀U E G N:(num→num→A).",
		Hypotheses: []string{
			"a∈R.carrier ∧ " +
				"c∈R.carrier ∧ " +
				"matrix_over(R, d, E) ∧ " +
				"matrix_over(R, d, G) ∧ " +
				"matrix_over(R, d, N) ∧ " +
				"U=«linear combination»(c, matrix_identity(R, d), E) ∧ " +
				"G=«linear combination»(c, «scalar multiple»(a, matrix_identity(R, d)), N)",
		},
		Conclusion: "matrix_over(R, d, «next residue»(G, N)) ∧ " +
			"«next sum»(G)=«linear combination»(c, " +
			"    «scalar multiple»(R.one+a, matrix_identity(R, d)), " +
			"    «next residue»(G, N))",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		a, c *Expr[A],
		U, E, G, N *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		identity := arg.Have(
			"the left identity preserves the preceding geometric sum",
			"matrix_over(R, d, matrix_identity(R, d)) ∧ matrix_product(R, d, matrix_identity(R, d), G)=G",
			By(
				given,
				At(matrix.MatrixIdentityOver.Read(R), d),
				At(matrix.MatrixProductLeftIdentity.Inst[A](), arg.TermAs[RingOps[A]]("R"), d, G)))
		product := arg.Have(
			"the deviation times the preceding geometric sum lies over the ring",
			"matrix_over(R, d, matrix_product(R, d, E, G))",
			By(given, At(matrix.MatrixProductOver.Read(R), d, E, G)))
		nextOver := arg.Have(
			"the next residue is a matrix over the ring",
			"matrix_over(R, d, «next residue»(G, N))",
			By(
				comm_ring.OneIn.Read(R),
				given,
				product,
				At(
					linearCombinationOverRule,
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[A]("R.one"),
					N,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_product(R, d, E, G)"))))
		expand := arg.Have(
			"distribute U = I + c·E over the preceding sum",
			"matrix_product(R, d, U, G)=«linear combination»(c, G, matrix_product(R, d, E, G))",
			By(
				given,
				identity,
				R,
				At(
					matrix.MatrixProductDistributes,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					E,
					G)))
		entries := arg.Have(
			"each entry in the residue calculation belongs to the ring",
			"∀i j:num. "+
				"    matrix_identity(R, d, i, j)∈R.carrier ∧ "+
				"    N(i, j)∈R.carrier ∧ "+
				"    matrix_product(R, d, E, G, i, j)∈R.carrier",
			By(
				given,
				identity,
				product,
				At(
					matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)")),
				At(matrix.MatrixOverEntries.Read(R), d, N),
				At(
					matrix.MatrixOverEntries.Read(R),
					d,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_product(R, d, E, G)"))))
		collect := arg.Have(
			"collect the scalar 1 + a and the next residue in the next sum",
			"«linear combination»(R.one, matrix_identity(R, d), «linear combination»(c, «linear combination»(c, «scalar multiple»(a, matrix_identity(R, d)), N), matrix_product(R, d, E, G)))=«linear combination»( "+
				"    c, «scalar multiple»(R.one+a, matrix_identity(R, d)), «next residue»(G, N))",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"collect the scalar 1 + a and the next residue in the next sum",
					ByArith(R, given, At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
			}))
		arg.Show(
			"the next sum is (1 + a)·I plus c times the next residue",
			By(given, nextOver, expand, collect))
	})
}

// numeralsIn — Every natural multiple of one lies in the ring: it is a power of one in the additive monoid.
func numeralsIn(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀R:comm_ring_on(A). ∀b:num. monoid_pow(R.add, R.zero, R.one, b)∈R.carrier",
		func(arg *Argument, R comm_ring.CommRingFact[on.R], b *Expr[Nat]) {
			arg.Show(
				"b times one lies in the ring",
				By(
					comm_ring.OneIn.Read(R),
					At(comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(R)), arg.TermAs[A]("R.one"), b)))
		})
}

// geometricFactorization — The geometric sum factors the power difference,
// I − U^b = (I + U + … + U^(b−1))·(I − U), and for U = I + c·E it is b·I plus c times a residue N: by
// induction on b, from the empty sum and the zero residue, the next sum being I + U·G and the next
// residue N + E·G.
func geometricFactorization(
	ctx *Script,
	identityDifferenceRule *GoalStackNode,
	geometricProductStepRule *GoalStackNode,
	geometricResidueStepRule *GoalStackNode,
	numeralsInRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀U E:(num→num→A).",
		Hypotheses: []string{
			"c∈R.carrier ∧ " +
				"matrix_over(R, d, U) ∧ " +
				"matrix_over(R, d, E) ∧ " +
				"U=«linear combination»(c, matrix_identity(R, d), E)",
		},
		Conclusion: "∀b:num. ∃G N:(num→num→A). «geometric sum and residue»(b, G, N)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		U, E *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		powers := arg.Have(
			"U^0 is the identity and U^(b+1) is U·U^b",
			"matrix_pow(R, d, U, 0)=matrix_identity(R, d) ∧ "+
				"(∀b:num. matrix_pow(R, d, U, suc(b))=matrix_product(R, d, U, matrix_pow(R, d, U, b)))",
			By(At(matrix.MatrixPowerEquations.Inst[A](), arg.TermAs[RingOps[A]]("R"), d, U)))
		numerals := arg.Have(
			"the ring image of 0 is zero and that of b + 1 is one plus that of b",
			"monoid_pow(R.add, R.zero, R.one, 0)=R.zero ∧ "+
				"(∀b:num. monoid_pow(R.add, R.zero, R.one, suc(b))=R.one+monoid_pow(R.add, R.zero, R.one, b))",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			Arith(),
			TrivialNormalized())
		arg.Induct("b")
		arg.Base(
			"the empty sum is the zero matrix, with the zero residue",
			func(arg *Argument) {
				difference := arg.Have(
					"I − U lies over the ring",
					"matrix_over(R, d, «oneMinus»(U))",
					By(given, R, At(identityDifferenceRule, arg.TermAs[RingOps[A]]("R"), d, U)))
				zero := arg.Have(
					"the zero matrix lies over the ring and annihilates I − U",
					"matrix_over(R, d, «zero matrix») ∧ "+
						"matrix_product(R, d, «zero matrix», «oneMinus»(U))=«zero matrix»",
					By(
						difference,
						R,
						At(
							matrix.MatrixProductZero,
							arg.TermAs[RingOps[A]]("R"),
							d,
							arg.TermAs[Fun2[Nat, Nat, A]]("«oneMinus»(U)"))))
				identityEntries := arg.Have(
					"the entries of the identity belong to the ring",
					"∀i j:num. matrix_identity(R, d, i, j)∈R.carrier",
					By(
						At(matrix.MatrixIdentityOver.Read(R), d),
						At(
							matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"))))
				zeroDifference := arg.Have(
					"I − U^0 is I − I, the zero matrix",
					"«oneMinus»(matrix_identity(R, d))=«zero matrix»",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.FixAs[Nat]("i")
						arg.FixAs[Nat]("j")
						arg.Show(
							"I − U^0 is I − I, the zero matrix",
							Simp(Fwd(matrix.MatrixSubDef)),
							ByArith(R, At(identityEntries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
					}))
				zeroResidue := arg.Have(
					"0·I plus c times the zero residue is the zero matrix",
					"«linear combination»(c, «scalar multiple»(R.zero, matrix_identity(R, d)), «zero matrix»)=«zero matrix»",
					Derive(func(arg *Argument) {
						arg.Do(Funext())
						arg.FixAs[Nat]("i")
						arg.FixAs[Nat]("j")
						arg.Show(
							"0·I plus c times the zero residue is the zero matrix",
							ByArith(R, given, At(identityEntries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
					}))
				arg.Show(
					"I − U^b = (I + U + … + U^(b−1))·(I − U), and the sum is b·I plus c times a residue",
					Witness(arg.Term("«zero matrix»")),
					Witness(arg.Term("«zero matrix»")),
					By(powers, numerals, zero, zeroDifference, zeroResidue))
			})
		arg.Step(
			"one more term: I + U·G is the next sum and N + E·G its residue",
			func(arg *Argument, inductive Fact) {
				G, N, previous := arg.Unpack2As[Fun2[Nat, Nat, A], Fun2[Nat, Nat, A]](inductive, "G", "N")
				b := arg.TermAs[Nat]("b")
				nextProduct := arg.Have(
					"the next sum times I − U is I − U·U^b",
					"matrix_over(R, d, «next sum»(G)) ∧ "+
						"matrix_product(R, d, «next sum»(G), «oneMinus»(U))=«oneMinus»( "+
						"    matrix_product(R, d, U, matrix_pow(R, d, U, b)))",
					By(
						R,
						given,
						previous,
						At(matrix.MatrixPowerOver.Read(R), d, U, b),
						At(
							geometricProductStepRule,
							arg.TermAs[RingOps[A]]("R"),
							d,
							U,
							G,
							arg.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, d, U, b)"))))
				nextResidue := arg.Have(
					"the next sum is (b + 1)·I plus c times the next residue N + E·G",
					"matrix_over(R, d, «next residue»(G, N)) ∧ "+
						"«next sum»(G)=«linear combination»(c, "+
						"    «scalar multiple»(R.one+monoid_pow(R.add, R.zero, R.one, b), matrix_identity(R, d)), "+
						"    «next residue»(G, N))",
					By(
						R,
						given,
						previous,
						At(numeralsInRule, arg.TermAs[RingOps[A]]("R"), b),
						At(
							geometricResidueStepRule,
							arg.TermAs[RingOps[A]]("R"),
							d,
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, b)"),
							c,
							U,
							E,
							G,
							N)))
				arg.Show(
					"I − U^b = (I + U + … + U^(b−1))·(I − U), and the sum is b·I plus c times a residue",
					Witness(arg.Term("«next sum»(G)")),
					Witness(arg.Term("«next residue»(G, N)")),
					By(nextProduct, nextResidue, numerals, powers))
			})
	})
}

// determinantOfPerturbation — det(a·I + c·N) is a^d modulo c: the matrix agrees with a·I entrywise modulo c,
// and det(a·I) = a^d.
func determinantOfPerturbation(
	ctx *Script,
	linearCombinationOverRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀a c:A. ∀N:(num→num→A).",
		Hypotheses: []string{"a∈R.carrier ∧ c∈R.carrier ∧ matrix_over(R, d, N)"},
		Conclusion: "∃w:A. " +
			"    w∈R.carrier ∧ " +
			"    determinant(R, d, «linear combination»(c, «scalar multiple»(a, matrix_identity(R, d)), N))=monoid_pow(R.mul, R.one, a, d)+c*w",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		a, c *Expr[A],
		N *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		identity := arg.Have(
			"the identity lies over the ring and has determinant one",
			"matrix_over(R, d, matrix_identity(R, d)) ∧ determinant(R, d, matrix_identity(R, d))=R.one",
			By(At(matrix.MatrixIdentityOver.Read(R), d), At(determinant.DeterminantIdentity.Read(R), d)))
		scalar := arg.Have(
			"scale the identity to compute the scalar diagonal determinant",
			"matrix_over(R, d, «scalar multiple»(a, matrix_identity(R, d))) ∧ "+
				"determinant(R, d, «scalar multiple»(a, matrix_identity(R, d)))=monoid_pow(R.mul, R.one, a, d)*R.one",
			By(
				R,
				identity,
				given,
				At(
					determinant.DeterminantScale,
					arg.TermAs[RingOps[A]]("R"),
					d,
					a,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"))))
		over := arg.Have(
			"a·I + c·N is a matrix over the ring",
			"matrix_over(R, d, «linear combination»(c, «scalar multiple»(a, matrix_identity(R, d)), N))",
			By(
				R,
				given,
				scalar,
				At(
					linearCombinationOverRule,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]]("«scalar multiple»(a, matrix_identity(R, d))"),
					N)))
		entries := arg.Have(
			"the entries of N belong to the ring",
			"∀i j:num. N(i, j)∈R.carrier",
			By(given, At(matrix.MatrixOverEntries.Read(R), d, N)))
		entrywise := arg.Have(
			"the entries of N witness the congruence modulo c",
			"∀i j:num. ∃z:A. "+
				"    z∈R.carrier ∧ "+
				"    a * matrix_identity(R, d, i, j) + c * N(i, j) = a * matrix_identity(R, d, i, j) + c * z",
			Derive(func(arg *Argument) {
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"the entries of N witness the congruence modulo c",
					Witness(arg.Term("N(i,j)")),
					By(At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j"))))
			}))
		multiplicative := comm_ring.MulMonoidOn.Read(R)
		powerIn := arg.Have(
			"the scalar power belongs to the ring",
			"monoid_pow(R.mul, R.one, a, d)∈R.carrier",
			By(given, At(comm_monoid.PowIn.Read(multiplicative), a, d)))
		base := arg.Have(
			"multiplying the scalar power by one leaves it unchanged",
			"determinant(R, d, «scalar multiple»(a, matrix_identity(R, d)))=monoid_pow(R.mul, R.one, a, d)",
			By(comm_monoid.RightIdentityOn.Read(multiplicative), powerIn, scalar))
		arg.Show(
			"det(a·I + c·N) is a^d plus a multiple of c",
			By(
				R,
				given,
				over,
				entrywise,
				scalar,
				base,
				At(
					determinant.DeterminantCongruent,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]](
						"«linear combination»(c, «scalar multiple»(a, matrix_identity(R, d)), N)"),
					arg.TermAs[Fun2[Nat, Nat, A]]("«scalar multiple»(a, matrix_identity(R, d))"))))
	})
}

// determinantFactors — det(a·I + c²·N) is a^d plus a multiple of c, and det(c·I + c²·N) is c^d times one
// plus a multiple of c: the first is a^d modulo c² (determinantOfPerturbation), the second factors c out of
// every row, c·I + c²·N = c·(I + c·N), and det(I + c·N) is one modulo c.
func determinantFactors(
	ctx *Script,
	linearCombinationOverRule *GoalStackNode,
	determinantOfPerturbationRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀a c:A. ∀N:(num→num→A).",
		Hypotheses: []string{"a∈R.carrier ∧ c∈R.carrier ∧ matrix_over(R, d, N)"},
		Conclusion: "(∃w:A. w∈R.carrier ∧ determinant(R, d, «perturb»(a, c, N))=«powerD»(a)+c*w) ∧ " +
			"(∃w:A. w∈R.carrier ∧ determinant(R, d, «perturb»(c, c, N))=«powerD»(c)*(R.one+c*w))",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		a, c *Expr[A],
		N *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		squareIn := arg.Have(
			"the square of the congruence modulus belongs to the ring",
			"c*c∈R.carrier",
			By(comm_ring.MulIn.Read(R), given))
		squareDivides := arg.Have(
			"first reduce the determinant modulo the square",
			"∃v:A. v∈R.carrier ∧ determinant(R, d, «perturb»(a, c, N))=«powerD»(a)+(c*c)*v",
			By(
				R,
				given,
				squareIn,
				At(determinantOfPerturbationRule, arg.TermAs[RingOps[A]]("R"), d, a, arg.TermAs[A]("c * c"), N)))
		multiplicative := comm_ring.MulMonoidOn.Read(R)
		powers := arg.Have(
			"the scalar power is in the ring and the power of one is one",
			"«powerD»(a)∈R.carrier ∧ «powerD»(R.one)=R.one",
			By(
				given,
				At(comm_monoid.PowIn.Read(multiplicative), a, d),
				At(comm_monoid.IdentityPowOn.Read(multiplicative), d)))
		general := arg.Have(
			"a multiple of the square of c is a multiple of c",
			"∃w:A. w∈R.carrier ∧ determinant(R, d, «perturb»(a, c, N))=«powerD»(a)+c*w",
			Derive(func(arg *Argument) {
				_, divisible := arg.UnpackAs[A](squareDivides, "v")
				associate := arg.Have(
					"regroup c²·v as c·(c·v)",
					"«powerD»(a)+(c*c)*v=«powerD»(a)+c*(c*v)",
					ByArith(R, given, powers, divisible))
				arg.Show(
					"a multiple of the square of c is a multiple of c",
					Witness(arg.Term("c*v")),
					By(comm_ring.MulIn.Read(R), associate, divisible, given))
			}))
		identity := arg.Have(
			"the identity lies over the ring",
			"matrix_over(R, d, matrix_identity(R, d))",
			By(At(matrix.MatrixIdentityOver.Read(R), d)))
		entries := arg.Have(
			"the identity and N have ring-valued entries",
			"∀i j:num. matrix_identity(R, d, i, j)∈R.carrier ∧ N(i, j)∈R.carrier",
			By(
				given,
				identity,
				At(
					matrix.MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)")),
				At(matrix.MatrixOverEntries.Read(R), d, N)))
		unitScale := arg.Have(
			"scaling the identity by one leaves it unchanged",
			"«scalar multiple»(R.one, matrix_identity(R, d))=matrix_identity(R, d)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"scaling the identity by one leaves it unchanged",
					ByArith(At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j")), R))
			}))
		unitResidue := arg.Have(
			"the determinant of the unit perturbation is one modulo the scalar",
			"∃w:A. w∈R.carrier ∧ determinant(R, d, «unitPerturb»(c, N))=R.one+c*w",
			By(
				comm_ring.OneIn.Read(R),
				given,
				unitScale,
				powers,
				At(determinantOfPerturbationRule, arg.TermAs[RingOps[A]]("R"), d, arg.TermAs[A]("R.one"), c, N)))
		unitOver := arg.Have(
			"the unit perturbation is a matrix over the ring",
			"matrix_over(R, d, «unitPerturb»(c, N))",
			By(
				R,
				given,
				identity,
				At(
					linearCombinationOverRule,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]]("matrix_identity(R, d)"),
					N)))
		factor := arg.Have(
			"when the two scalars agree the common scalar factors out of every row",
			"«perturb»(c, c, N)=«scalar multiple»(c, «unitPerturb»(c, N))",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"when the two scalars agree the common scalar factors out of every row",
					ByArith(given, At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("j")), R))
			}))
		rowFactor := arg.Have(
			"factoring the scalar from all rows contributes its d-th power",
			"determinant(R, d, «perturb»(c, c, N))=«powerD»(c)*determinant(R, d, «unitPerturb»(c, N))",
			By(
				R,
				given,
				unitOver,
				factor,
				At(
					determinant.DeterminantScale,
					arg.TermAs[RingOps[A]]("R"),
					d,
					c,
					arg.TermAs[Fun2[Nat, Nat, A]]("«unitPerturb»(c, N)"))))
		arg.Show(
			"det(a·I + c²·N) is a^d modulo c, and det(c·I + c²·N) is c^d times one modulo c",
			By(general, unitResidue, rowFactor))
	})
}

// unipotentPowerDeterminant — Write U = I + ℓ²·E; then det(I − U^b) = det(G)·det(I − U) for the geometric sum
// G = b·I + ℓ²·N, and determinantFactors reads det G at every b and at b = ℓ.
func unipotentPowerDeterminant(ctx *Script, headline string) *GoalStackNode {
	deviationMatrixRule := deviationMatrix(ctx)
	linearCombinationOverRule := linearCombinationOver(ctx)
	identityDifferenceRule := identityDifference(ctx, linearCombinationOverRule)
	geometricProductStepRule := geometricProductStep(ctx, identityDifferenceRule)
	geometricResidueStepRule := geometricResidueStep(ctx, linearCombinationOverRule)
	numeralsInRule := numeralsIn(ctx)
	geometricFactorizationRule := geometricFactorization(
		ctx, identityDifferenceRule, geometricProductStepRule, geometricResidueStepRule, numeralsInRule)
	determinantOfPerturbationRule := determinantOfPerturbation(ctx, linearCombinationOverRule)
	determinantFactorsRule := determinantFactors(
		ctx, linearCombinationOverRule, determinantOfPerturbationRule)
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		l, d *Expr[Nat],
		U *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		squareIn := arg.Have(
			"the square of the modulus belongs to the ring",
			"monoid_pow(R.add, R.zero, R.one, l)*monoid_pow(R.add, R.zero, R.one, l)∈R.carrier",
			By(R, comm_ring.MulIn.Read(R), At(numeralsInRule, arg.TermAs[RingOps[A]]("R"), l)))
		representation := arg.Have(
			"choose a matrix representing the congruence modulo the square",
			"∃E:(num→num→A). "+
				"    matrix_over(R, d, E) ∧ "+
				"    U=«linear combination»( "+
				"        monoid_pow(R.add, R.zero, R.one, l)*monoid_pow(R.add, R.zero, R.one, l), "+
				"        matrix_identity(R, d), "+
				"        E)",
			By(
				R,
				given,
				squareIn,
				At(
					deviationMatrixRule,
					arg.TermAs[RingOps[A]]("R"),
					d,
					arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, l) * monoid_pow(R.add, R.zero, R.one, l)"),
					U)))
		E, represented := arg.UnpackAs[Fun2[Nat, Nat, A]](representation, "E")
		difference := arg.Have(
			"I − U is a matrix over the ring",
			"matrix_over(R, d, «oneMinus»(U))",
			By(R, given, At(identityDifferenceRule, arg.TermAs[RingOps[A]]("R"), d, U)))
		geometric := arg.Have(
			"det(I − U^b) is det(I − U) times the determinant of b·I plus ℓ² times a residue",
			"∀b:num. ∃N:(num→num→A). "+
				"    matrix_over(R, d, N) ∧ "+
				"    determinant(R, d, «oneMinus»(matrix_pow(R, d, U, b))) = "+
				"    determinant(R, "+
				"        d, "+
				"        «perturb»(monoid_pow(R.add, R.zero, R.one, b), "+
				"            monoid_pow(R.add, R.zero, R.one, l), "+
				"            N)) * "+
				"    determinant(R, d, «oneMinus»(U))",
			Derive(func(arg *Argument) {
				b := arg.FixAs[Nat]("b")
				G, N, factorization := arg.Unpack2As[Fun2[Nat, Nat, A], Fun2[Nat, Nat, A]](
					GroupPremises(
						R,
						given,
						squareIn,
						represented,
						At(
							geometricFactorizationRule,
							arg.TermAs[RingOps[A]]("R"),
							d,
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, l) * monoid_pow(R.add, R.zero, R.one, l)"),
							U,
							E,
							b)),
					"G",
					"N")
				arg.Show(
					"det(I − U^b) is det(I − U) times the determinant of b·I plus ℓ² times a residue",
					Witness(N),
					By(
						factorization,
						difference,
						At(
							determinant.DeterminantMultiplicative.Read(R),
							d,
							G,
							arg.TermAs[Fun2[Nat, Nat, A]]("«oneMinus»(U)"))))
			}))
		atModulus := arg.Have(
			"at b = ℓ the factor is ℓ^d times one plus a multiple of ℓ",
			"∃w:A. "+
				"    w∈R.carrier ∧ "+
				"    determinant(R, d, «oneMinus»(matrix_pow(R, d, U, l)))=«powerD»(monoid_pow(R.add, R.zero, R.one, l))*(R.one+monoid_pow(R.add, R.zero, R.one, l)*w)*determinant( "+
				"        R, d, «oneMinus»(U))",
			Derive(func(arg *Argument) {
				N, factored := arg.UnpackAs[Fun2[Nat, Nat, A]](At(geometric, l), "N")
				arg.Show(
					"at b = ℓ the factor is ℓ^d times one plus a multiple of ℓ",
					By(
						R,
						factored,
						At(numeralsInRule, arg.TermAs[RingOps[A]]("R"), l),
						At(
							determinantFactorsRule,
							arg.TermAs[RingOps[A]]("R"),
							d,
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, l)"),
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, l)"),
							N)))
			}))
		allPowers := arg.Have(
			"at every b the factor is b^d plus a multiple of ℓ",
			"∀b:num. ∃w:A. "+
				"    w∈R.carrier ∧ "+
				"    determinant(R, d, «oneMinus»(matrix_pow(R, d, U, b)))=(«powerD»(monoid_pow(R.add, R.zero, R.one, b))+monoid_pow(R.add, R.zero, R.one, l)*w)*determinant( "+
				"        R, d, «oneMinus»(U))",
			Derive(func(arg *Argument) {
				b := arg.FixAs[Nat]("b")
				N, factored := arg.UnpackAs[Fun2[Nat, Nat, A]](At(geometric, b), "N")
				arg.Show(
					"at every b the factor is b^d plus a multiple of ℓ",
					By(
						R,
						factored,
						At(numeralsInRule, arg.TermAs[RingOps[A]]("R"), b),
						At(numeralsInRule, arg.TermAs[RingOps[A]]("R"), l),
						At(
							determinantFactorsRule,
							arg.TermAs[RingOps[A]]("R"),
							d,
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, b)"),
							arg.TermAs[A]("monoid_pow(R.add, R.zero, R.one, l)"),
							N)))
			}))
		arg.Show(
			"the factor at b = ℓ and the factor at every b",
			By(allPowers, atModulus))
	})
}
