// product.go — the laws of the product of square matrices over a
// commutative ring, beyond its identities (on_carrier.go).
//
// The product is associative: an entry of either triple product is the
// same double sum, once each inner sum is multiplied out and the two
// summations are interchanged. A zero matrix annihilates either factor,
// and the product distributes over a linear combination P + c·Q in
// either factor, one summand of each entry's sum at a time. Two matrices
// are congruent modulo c when each entry of one is the other's plus c
// times an element of the ring, and the product respects congruence in
// both factors at once.

package matrix

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// MatrixProductAssociative — Expanding an entry of either triple product gives the same double sum.
var MatrixProductAssociative = matrixProductAssociativeThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductAssociative",
	Key:  "prop_6b00c5fde092b110",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P Q T:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"matrix_over(R, n, Q)",
			"matrix_over(R, n, T)",
		},
		Conclusion: "matrix_product(R, n, matrix_product(R, n, P, Q), T) = " +
			"matrix_product(R, n, P, matrix_product(R, n, Q, T))",
		Abbrev: Abbrev{
			{Name: "range", Text: "{k:num | k<n}"},
			{Name: "sum", Text: "module_sum(R.add,R.zero,«range»)"},
			{Name: "pq", Text: "λu:num. λv:num. P(i,u)*Q(u,v)"},
			{Name: "qt", Text: "λu:num. λv:num. Q(u,v)*T(v,j)"},
			{Name: "left", Text: "λu:num. λv:num. «pq»(u,v)*T(v,j)"},
			{Name: "right", Text: "λu:num. λv:num. P(i,u)*«qt»(u,v)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P, Q, T *Arrow2[Nat, Nat, A],
		h Fact,
	) {
		a.Do(Funext())
		a.FixAs[Nat]("i")
		a.FixAs[Nat]("j")
		pEntries := a.Have(
			"the first factor has entries in the ring",
			"∀u v:num. P(u,v)∈R.carrier",
			By(h, MatrixOverEntries.Read(R).At(n, P)))
		qEntries := a.Have(
			"the middle factor has entries in the ring",
			"∀u v:num. Q(u,v)∈R.carrier",
			By(h, MatrixOverEntries.Read(R).At(n, Q)))
		tEntries := a.Have(
			"the last factor has entries in the ring",
			"∀u v:num. T(u,v)∈R.carrier",
			By(h, MatrixOverEntries.Read(R).At(n, T)))
		finite := num_segment.FiniteBelowStrict.At(n)
		closure := comm_ring.MulIn.Read(R)
		pq := a.Have(
			"the products from the first two factors lie in the ring",
			"∀u v:num. «pq»(u,v)∈R.carrier",
			By(pEntries, qEntries, closure))
		qt := a.Have(
			"the products from the last two factors lie in the ring",
			"∀u v:num. «qt»(u,v)∈R.carrier",
			By(qEntries, tEntries, closure))
		triple := a.Have(
			"each product of three entries lies in the ring",
			"∀u v:num. «left»(u,v)∈R.carrier",
			By(pq, tEntries, closure))
		assoc := a.Have(
			"the three entries multiply associatively",
			"∀u v:num. «left»(u,v)=«right»(u,v)",
			By(pEntries, qEntries, tEntries, comm_monoid.AssocOn.Read(comm_ring.MulMonoidOn.Read(R))))
		indices := a.TermAs[Set[Nat]]("«range»")
		left := a.Have(
			"right multiplication distributes over the first inner sum",
			"∀v:num. «sum»(λu:num. «pq»(u,v))*T(v,j)=«sum»(λu:num. «left»(u,v))",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("v")
				d.Show(
					"T(v,j) comes out of the finite sum on the right",
					By(
						pq,
						tEntries,
						finite,
						ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(R)).AsFact().At(
							indices,
							d.TermAs[A]("T(v,j)"),
							d.TermAs[Fun[Nat, A]]("λu:num. «pq»(u,v)"))))
			}))
		right := a.Have(
			"left multiplication distributes over the other inner sum",
			"∀u:num. P(i,u)*«sum»(λv:num. «qt»(u,v))=«sum»(λv:num. «right»(u,v))",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("u")
				d.Show(
					"P(i,u) comes out of the finite sum on the left",
					By(
						qt,
						pEntries,
						finite,
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)).AsFact().At(
							indices,
							d.TermAs[A]("P(i,u)"),
							d.TermAs[Fun[Nat, A]]("λv:num. «qt»(u,v)"))))
			}))
		swap := a.Have(
			"interchange the finite sums over the two intermediate indices",
			"«sum»(λv:num. «sum»(λu:num. «left»(u,v)))=«sum»(λu:num. «sum»(λv:num. «left»(u,v)))",
			By(
				finite,
				triple,
				finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(
					indices,
					indices,
					a.TermAs[Fun2[Nat, Nat, A]]("λv:num. λu:num. «left»(u,v)"))))
		a.Show(
			"the two entries agree after distributing and interchanging the summations",
			Simp(Fwd(MatrixProductDef), Fwd(left), Fwd(right), Fwd(assoc)),
			swap.Simp(Fwd(assoc)),
			By(swap))
	}),
})}

// MatrixProductZero — A zero matrix annihilates either factor of a matrix product.
var MatrixProductZero = matrixProductZeroThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductZero",
	Key:  "prop_ffbac6413c9e9dc0",
	Build: family.Sections(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀d:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, d, P)"},
		Conclusion: "matrix_over(R, d, «zero matrix») ∧ " +
			"matrix_product(R, d, «zero matrix», P)=«zero matrix» ∧ " +
			"matrix_product(R, d, P, «zero matrix»)=«zero matrix»",
		Abbrev: Abbrev{
			{Name: "rowsD", Text: "{k:num|k<d}"},
		},
	}, matrixProductZero),
})}

// matrixProductZero — A zero matrix annihilates either factor of a matrix product.
func matrixProductZero(ctx *Script, headline string) *GoalStackNode {
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		zeroOver := arg.Have(
			"the zero matrix has ring entries and zero padding",
			"matrix_over(R, d, «zero matrix»)",
			By(
				comm_ring.ZeroIn.Read(R),
				At(MatrixOverEntries.Read(R), d, arg.TermAs[Fun2[Nat, Nat, A]]("«zero matrix»"))))
		entries := arg.Have(
			"the given matrix has ring-valued entries",
			"∀i j:num. P(i, j) ∈ R.carrier",
			By(given, At(MatrixOverEntries.Read(R), d, P)))
		additive := arg.Have(
			"the matrix product sums in the additive monoid",
			"comm_monoid_on(R.carrier, R.add, R.zero)",
			By(comm_ring.AddMonoidOn.Read(R)))
		finite := arg.Have(
			"the product has finitely many summands",
			"finite(«rowsD»)",
			By(At(num_segment.FiniteBelowStrict, d)))
		left := arg.Have(
			"a zero left factor gives the zero matrix",
			"matrix_product(R, d, «zero matrix», P) = «zero matrix»",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"a zero left factor gives the zero matrix",
					Simp(Fwd(MatrixProductDef)),
					By(
						comm_ring.MulLeftZeroOn.Read(R),
						entries,
						finite,
						At(
							finite_sum.ModuleSumIdentity.Read(additive),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(R.zero, P, k, j)"))))
			}))
		right := arg.Have(
			"a zero right factor gives the zero matrix",
			"matrix_product(R, d, P, «zero matrix») = «zero matrix»",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				arg.Show(
					"a zero right factor gives the zero matrix",
					Simp(Fwd(MatrixProductDef)),
					By(
						comm_ring.MulRightZeroOn.Read(R),
						entries,
						finite,
						At(
							finite_sum.ModuleSumIdentity.Read(additive),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							arg.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * R.zero"))))
			}))
		arg.Show(
			"a zero matrix annihilates either factor of a matrix product",
			By(zeroOver, left, right))
	})
}

// MatrixProductDistributes — Matrix multiplication distributes over a linear combination in either factor.
var MatrixProductDistributes = matrixProductDistributesThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductDistributes",
	Key:  "prop_33d4cae2dfd5c157",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P Q Z:(num→num→A).",
		Hypotheses: []string{
			"c∈R.carrier ∧ matrix_over(R, d, P) ∧ matrix_over(R, d, Q) ∧ matrix_over(R, d, Z)",
		},
		Conclusion: "matrix_over(R, d, «linear combination»(c, P, Q)) ∧ " +
			"matrix_product(R, d, «linear combination»(c, P, Q), Z)=«linear combination»(c, " +
			"    matrix_product(R, d, P, Z), " +
			"    matrix_product(R, d, Q, Z)) ∧ " +
			"matrix_product(R, d, Z, «linear combination»(c, P, Q))=«linear combination»(c, " +
			"    matrix_product(R, d, Z, P), " +
			"    matrix_product(R, d, Z, Q))",
		Abbrev: Abbrev{
			{Name: "rowsD", Text: "{k:num|k<d}"},
		},
	}, matrixProductDistributes),
})}

// sumLinearCombination — Distribute the finite sum over a linear combination.
func sumLinearCombination(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀s:set(B). ∀c:A. ∀f g:(B→A).",
		Hypotheses: []string{"finite(s) ∧ c∈R.carrier ∧ (∀i:B. i∈s ⇒ f(i)∈R.carrier ∧ g(i)∈R.carrier)"},
		Conclusion: "module_sum(R.add, R.zero, s, λi:B. f(i)+c*g(i))=module_sum(R.add, R.zero, s, f)+c*module_sum( " +
			"    R.add, R.zero, s, g)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		s *Expr[Set[B]],
		c *Expr[A],
		f, g *Arrow[B, A],
		given Fact,
	) {
		termsIn := arg.Have(
			"each scaled summand belongs to the ring",
			"∀i:B. i ∈ s ⇒ c * g(i) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), given))
		split := arg.Have(
			"the finite sum distributes over the entrywise addition",
			"module_sum(R.add, R.zero, s, λi:B. f(i) + c * g(i)) = "+
				"module_sum(R.add, R.zero, s, f) + module_sum(R.add, R.zero, s, λi:B. c * g(i))",
			By(
				given,
				termsIn,
				At(
					finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(R)),
					s,
					f,
					arg.TermAs[Fun[B, A]]("λi:B. c * g(i)"))))
		arg.Show(
			"distribute the finite sum over a linear combination",
			By(split, given, At(ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)), s, c, g)))
	})
}

// matrixProductDistributes — Matrix multiplication distributes over a linear combination in either factor.
func matrixProductDistributes(ctx *Script, headline string) *GoalStackNode {
	sumLinearCombinationRule := sumLinearCombination(ctx)
	return ctx.Theorem(headline, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		d *Expr[Nat],
		c *Expr[A],
		P, Q, Z *Arrow2[Nat, Nat, A],
		given Fact,
	) {
		entries := arg.Have(
			"all three matrices have ring-valued entries",
			"∀i j:num. P(i, j) ∈ R.carrier ∧ Q(i, j) ∈ R.carrier ∧ Z(i, j) ∈ R.carrier",
			By(
				given,
				At(MatrixOverEntries.Read(R), d, P),
				At(MatrixOverEntries.Read(R), d, Q),
				At(MatrixOverEntries.Read(R), d, Z)))
		outside := arg.Have(
			"both summands vanish outside the square",
			"∀i j:num. d ≤ i ∨ d ≤ j ⇒ P(i, j) = R.zero ∧ Q(i, j) = R.zero",
			By(given, At(MatrixOverEntries.Read(R), d, P), At(MatrixOverEntries.Read(R), d, Q)))
		closed := arg.Have(
			"each linear combination belongs to the ring",
			"∀i j:num. «linear combination»(c, P, Q, i, j) ∈ R.carrier",
			By(comm_ring.AddIn.Read(R), comm_ring.MulIn.Read(R), entries, given))
		padding := arg.Have(
			"the linear combination vanishes outside the square",
			"∀i j:num. d ≤ i ∨ d ≤ j ⇒ «linear combination»(c, P, Q, i, j) = R.zero",
			ByArith(outside, given, R))
		over := arg.Have(
			"the linear combination is a matrix over the ring",
			"matrix_over(R, d, λi:num. λj:num. «linear combination»(c, P, Q, i, j))",
			By(
				closed,
				padding,
				At(
					MatrixOverEntries.Read(R),
					d,
					arg.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «linear combination»(c, P, Q, i, j)"))))
		finite := arg.Have(
			"the summation indices form a finite set",
			"finite(«rowsD»)",
			By(At(num_segment.FiniteBelowStrict, d)))
		left := arg.Have(
			"multiplying the linear combination on the right distributes over its summands",
			"matrix_product(R, d, λi:num. λj:num. «linear combination»(c, P, Q, i, j), Z) = "+
				"λi:num. λj:num. "+
				"    «linear combination»(c, matrix_product(R, d, P, Z), matrix_product(R, d, Q, Z), i, j)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				distribute := arg.Have(
					"distribute the common right factor in each summand",
					"∀k:num. "+
						"    «linear combination»(c, P, Q, i, k) * Z(k, j) = P(i, k) * Z(k, j) + c * (Q(i, k) * Z(k, j))",
					Derive(func(arg *Argument) {
						arg.FixAs[Nat]("k")
						arg.Show(
							"distribute the common right factor in each summand",
							ByArith(
								R,
								given,
								At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("k")),
								At(entries, arg.TermAs[Nat]("k"), arg.TermAs[Nat]("j"))))
					}))
				productsIn := arg.Have(
					"each product in the expanded sum belongs to the ring",
					"∀k:num. P(i, k) * Z(k, j) ∈ R.carrier ∧ Q(i, k) * Z(k, j) ∈ R.carrier",
					By(comm_ring.MulIn.Read(R), entries))
				expand := arg.Have(
					"sum the distributed products term by term",
					"module_sum(R.add, R.zero, «rowsD», λk:num. «linear combination»(c, P, Q, i, k) * Z(k, j)) = "+
						"module_sum(R.add, R.zero, «rowsD», λk:num. P(i, k) * Z(k, j) + c * (Q(i, k) * Z(k, j)))",
					By(
						distribute,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
							arg.TermAs[Op[A]]("R.add"),
							arg.TermAs[A]("R.zero"),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(«linear combination»(c, P, Q, i, k), Z, k, j)"),
							arg.TermAs[Fun[Nat, A]](
								"λk:num. «scalar multiple»(P(i, k), Z, k, j) + c * «scalar multiple»(Q(i, k), Z, k, j)"))))
				arg.Show(
					"multiplying the linear combination on the right distributes over its summands",
					Simp(Fwd(MatrixProductDef)),
					By(
						expand,
						productsIn,
						finite,
						given,
						R,
						At(
							ctx.AtTypeVars(sumLinearCombinationRule, TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
							arg.TermAs[RingOps[A]]("R"),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							c,
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(P(i, k), Z, k, j)"),
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(Q(i, k), Z, k, j)"))))
			}))
		right := arg.Have(
			"multiplying the linear combination on the left distributes over its summands",
			"matrix_product(R, d, Z, λi:num. λj:num. «linear combination»(c, P, Q, i, j)) = "+
				"λi:num. λj:num. "+
				"    «linear combination»(c, matrix_product(R, d, Z, P), matrix_product(R, d, Z, Q), i, j)",
			Derive(func(arg *Argument) {
				arg.Do(Funext())
				arg.FixAs[Nat]("i")
				arg.FixAs[Nat]("j")
				distribute := arg.Have(
					"distribute the common left factor in each summand",
					"∀k:num. "+
						"    Z(i, k) * «linear combination»(c, P, Q, k, j) = Z(i, k) * P(k, j) + c * (Z(i, k) * Q(k, j))",
					Derive(func(arg *Argument) {
						arg.FixAs[Nat]("k")
						arg.Show(
							"distribute the common left factor in each summand",
							ByArith(
								R,
								given,
								At(entries, arg.TermAs[Nat]("i"), arg.TermAs[Nat]("k")),
								At(entries, arg.TermAs[Nat]("k"), arg.TermAs[Nat]("j"))))
					}))
				productsIn := arg.Have(
					"each product in the expanded sum belongs to the ring",
					"∀k:num. Z(i, k) * P(k, j) ∈ R.carrier ∧ Z(i, k) * Q(k, j) ∈ R.carrier",
					By(comm_ring.MulIn.Read(R), entries))
				expand := arg.Have(
					"sum the distributed products term by term",
					"module_sum(R.add, R.zero, «rowsD», λk:num. Z(i, k) * «linear combination»(c, P, Q, k, j)) = "+
						"module_sum(R.add, R.zero, «rowsD», λk:num. Z(i, k) * P(k, j) + c * (Z(i, k) * Q(k, j)))",
					By(
						distribute,
						At(
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[Nat]()),
							arg.TermAs[Op[A]]("R.add"),
							arg.TermAs[A]("R.zero"),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							arg.TermAs[Fun[Nat, A]]("λk:num. Z(i, k) * «linear combination»(c, P, Q, k, j)"),
							arg.TermAs[Fun[Nat, A]](
								"λk:num. «scalar multiple»(Z(i, k), P, k, j) + c * «scalar multiple»(Z(i, k), Q, k, j)"))))
				arg.Show(
					"multiplying the linear combination on the left distributes over its summands",
					Simp(Fwd(MatrixProductDef)),
					By(
						expand,
						productsIn,
						finite,
						given,
						R,
						At(
							ctx.AtTypeVars(sumLinearCombinationRule, TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
							arg.TermAs[RingOps[A]]("R"),
							arg.TermAs[Set[Nat]]("«rowsD»"),
							c,
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(Z(i, k), P, k, j)"),
							arg.TermAs[Fun[Nat, A]]("λk:num. «scalar multiple»(Z(i, k), Q, k, j)"))))
			}))
		arg.Show(
			"matrix multiplication distributes over a linear combination in either factor",
			By(over, left, right))
	})
}

// MatrixProductCongruent — matrix multiplication respects congruence
// modulo c: when P ≡ P′ and Q ≡ Q′ entry by entry, P·Q ≡ P′·Q′. If
// P(i, k) = P′(i, k) + c·x and Q(k, j) = Q′(k, j) + c·y, the product of
// the entries is P′(i, k)·Q′(k, j) plus c times x·Q(k, j) + P′(i, k)·y;
// the multiples chosen at each index of the row-column sum add up to the
// multiple for the whole entry.
var MatrixProductCongruent = matrixProductCongruentThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductCongruent",
	Key:  "prop_64a3121b2e8c38b1",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀d:num. ∀c:A. ∀P P' Q Q':(num → num → A). ∀i j:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"∀u v:num. P(u, v) ∈ R.carrier ∧ P'(u, v) ∈ R.carrier ∧ Q(u, v) ∈ R.carrier ∧ Q'(u, v) ∈ R.carrier",
			"∀u v:num. ∃z:A. z ∈ R.carrier ∧ P(u, v) = P'(u, v) + c * z",
			"∀u v:num. ∃z:A. z ∈ R.carrier ∧ Q(u, v) = Q'(u, v) + c * z",
		},
		Conclusion: "∃z:A. " +
			"    z ∈ R.carrier ∧ matrix_product(R, d, P, Q, i, j) = matrix_product(R, d, P', Q', i, j) + c * z",
		Abbrev: Abbrev{
			{Name: "indices", Text: "{k:num | k < d}"},
			{Name: "multiple", Text: "λk:num. εw:A. " +
				"    w ∈ R.carrier ∧ P(i, k) * Q(k, j) = P'(i, k) * Q'(k, j) + c * w"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		sumLinearCombinationRule := sumLinearCombination(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			R comm_ring.CommRingFact[on.R],
			d *Expr[Nat],
			c *Expr[A],
			P, PPrime, Q, QPrime *Arrow2[Nat, Nat, A],
			i, j *Expr[Nat],
			scalar, entries, congruentP, congruentQ Fact,
		) {
			termwise := arg.Have(
				"each product of entries is congruent to the product of their counterparts",
				"∀k:num. ∃w:A. w ∈ R.carrier ∧ P(i, k) * Q(k, j) = P'(i, k) * Q'(k, j) + c * w",
				Derive(func(arg *Argument) {
					k := arg.FixAs[Nat]("k")
					_, fromP := arg.UnpackAs[A](congruentP.At(i, k), "x")
					_, fromQ := arg.UnpackAs[A](congruentQ.At(k, j), "y")
					left := arg.Conjuncts(
						fromP,
						"x lies in the ring",
						"P(i, k) is P'(i, k) plus c·x")
					right := arg.Conjuncts(
						fromQ,
						"y lies in the ring",
						"Q(k, j) is Q'(k, j) plus c·y")
					arg.Take(arg.TermAs[A]("x * Q(k, j) + P'(i, k) * y"))
					arg.Show(
						"the difference of the two products is c·(x·Q(k, j) + P'(i, k)·y)",
						SplitConjAll(
							Case(
								"the multiple lies in the ring",
								By(
									left[0],
									right[0],
									entries.At(i, k),
									entries.At(k, j),
									comm_ring.MulIn.Read(R),
									comm_ring.AddIn.Read(R))),
							Case(
								"expand P(i, k)·Q(k, j) at the two congruences",
								ByArith(
									R,
									scalar,
									left[0],
									right[0],
									entries.At(i, k),
									entries.At(k, j),
									Scaled(Q.Apply(k, j), left[1]),
									Scaled(PPrime.Apply(i, k), right[1])))))
				}))
			chosen := arg.Have(
				"choose such a multiple at each index",
				"∀k:num. «multiple»(k) ∈ R.carrier ∧ P(i, k) * Q(k, j) = P'(i, k) * Q'(k, j) + c * «multiple»(k)",
				arg.ForEach(func(k *Expr[Nat]) Action { return By(HilbertDenoted, termwise.At(k)) }))
			indices := arg.TermAs[Set[Nat]]("«indices»")
			multiple := arg.TermAs[Fun[Nat, A]]("«multiple»")
			arg.Take(arg.TermAs[A]("module_sum(R.add, R.zero, «indices», «multiple»)"))
			arg.Show(
				"the chosen multiples add up to a multiple for the whole entry",
				SplitConjAll(
					Case(
						"a finite sum of elements of the ring lies in the ring",
						By(
							chosen,
							num_segment.FiniteBelowStrict.At(d),
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(indices, multiple))),
					Case(
						"sum the congruences of the products over the row-column index",
						Simp(Fwd(MatrixProductDef)),
						By(
							chosen,
							entries,
							scalar,
							num_segment.FiniteBelowStrict.At(d),
							comm_ring.MulIn.Read(R),
							finite_sum.ModuleSumCongruence.At(
								arg.TermAs[Op[A]]("R.add"),
								arg.TermAs[A]("R.zero"),
								indices,
								arg.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)"),
								arg.TermAs[Fun[Nat, A]]("λk:num. P'(i, k) * Q'(k, j) + c * «multiple»(k)")),
							At(
								ctx.AtTypeVars(sumLinearCombinationRule, TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
								arg.TermAs[RingOps[A]]("R"),
								indices,
								c,
								arg.TermAs[Fun[Nat, A]]("λk:num. P'(i, k) * Q'(k, j)"),
								multiple)))))
		})
	}),
})}

// MatrixProductWeightedSum — the product of P with a weighted finite sum of
// matrices is the weighted sum of the products. Each entry of the product
// is a sum over the matrix index of sums over s; the two finite sums are
// interchanged, and each weight comes out of the sum over the matrix index.
var MatrixProductWeightedSum = matrixProductWeightedSumThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductWeightedSum",
	Key:  "prop_24f73b6451603457",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀n:num. " +
			"∀s:set(B). " +
			"∀a:(B → A). " +
			"∀P:(num → num → A). " +
			"∀F:(B → num → num → A). " +
			"∀i j:num.",
		Hypotheses: []string{
			"finite(s)",
			"∀t:B. t ∈ s ⇒ a(t) ∈ R.carrier",
			"∀u v:num. P(u, v) ∈ R.carrier",
			"∀t:B. ∀u v:num. t ∈ s ⇒ F(t, u, v) ∈ R.carrier",
		},
		Conclusion: "matrix_product(R, n, P, «weightedSum», i, j) = " +
			"module_sum(R.add, R.zero, s, «weights»(i, j))",
		Abbrev: Abbrev{
			{Name: "range", Text: "{r:num | r < n}"},
			{Name: "weightedSum", Text: "λu:num. λv:num. " +
				"    module_sum(R.add, R.zero, s, λt:B. R.mul(a(t), F(t, u, v)))"},
			{Name: "cross", Text: "λi:num. λj:num. λl:num. λt:B. R.mul(P(i, l), R.mul(a(t), F(t, l, j)))"},
			{Name: "weights", Text: "λi:num. λj:num. λt:B. R.mul(a(t), matrix_product(R, n, P, F(t), i, j))"},
		},
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		s *Expr[Set[B]],
		a *Arrow[B, A],
		P *Arrow2[Nat, Nat, A],
		F *Expr[Fun3[B, Nat, Nat, A]],
		i, j *Expr[Nat],
		inRing Fact,
	) {
		productsIn := arg.Have(
			"the weights and matrix entries give ring-valued products",
			Statement{
				Binders:    "∀l:num. ∀t:B.",
				Hypotheses: []string{"t ∈ s"},
				Conclusion: "a(t) * F(t, l, j) ∈ R.carrier ∧ " +
					"P(i, l) * F(t, l, j) ∈ R.carrier ∧ " +
					"«cross»(i, j, l, t) ∈ R.carrier",
			},
			By(comm_ring.MulIn.Read(R), inRing))
		distribute := arg.Have(
			"distribute a matrix entry over the weighted sum",
			"∀l:num. P(i, l) * «weightedSum»(l, j) = module_sum(R.add, R.zero, s, λt:B. «cross»(i, j, l, t))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				b.Show(
					"a scalar distributes over a finite sum",
					By(
						inRing,
						productsIn,
						At(
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)),
							s,
							b.TermAs[A]("P(i, l)"),
							b.TermAs[Fun[B, A]]("λt:B. a(t) * F(t, l, j)"))))
			}))
		expand := arg.Have(
			"expand the matrix product as an iterated sum",
			"matrix_product(R, n, P, «weightedSum», i, j) = "+
				"module_sum⟨B:A, D:num⟩(R.add, "+
				"    R.zero, "+
				"    «range», "+
				"    λl:num. module_sum⟨B:A, D:B⟩(R.add, R.zero, s, λt:B. «cross»(i, j, l, t)))",
			Simp(Fwd(MatrixProductDef)),
			By(
				distribute,
				finite_sum.ModuleSumCongruence.At(
					arg.TermAs[Op[A]]("R.add"),
					arg.TermAs[A]("R.zero"),
					arg.TermAs[Set[Nat]]("«range»"),
					arg.TermAs[Fun[Nat, A]]("λl:num. P(i, l) * «weightedSum»(l, j)"),
					arg.TermAs[Fun[Nat, A]]("λl:num. module_sum(R.add, R.zero, s, λt:B. «cross»(i, j, l, t))"))))
		exchange := arg.Have(
			"exchange the finite matrix and coefficient sums",
			"module_sum⟨B:A, D:num⟩(R.add, "+
				"    R.zero, "+
				"    «range», "+
				"    λl:num. module_sum⟨B:A, D:B⟩(R.add, R.zero, s, λt:B. «cross»(i, j, l, t))) = "+
				"module_sum⟨B:A, D:B⟩(R.add, "+
				"    R.zero, "+
				"    s, "+
				"    λt:B. module_sum⟨B:A, D:num⟩(R.add, R.zero, «range», λl:num. «cross»(i, j, l, t)))",
			By(
				num_segment.FiniteBelowStrict.At(n),
				inRing,
				productsIn,
				At(
					finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)),
					arg.TermAs[Set[Nat]]("«range»"),
					s,
					arg.TermAs[Fun2[Nat, B, A]]("λl:num. λt:B. «cross»(i, j, l, t)"))))
		factor := arg.Have(
			"take the common weight out of the matrix product",
			Statement{
				Binders:    "∀t:B.",
				Hypotheses: []string{"t ∈ s"},
				Conclusion: "module_sum(R.add, R.zero, «range», λl:num. «cross»(i, j, l, t)) = «weights»(i, j, t)",
			},
			Derive(func(b *Argument) {
				b.FixAs[B]("t")
				member := b.Assume()
				associate := b.Have(
					"move each weight to the left using the ring laws",
					"∀l:num. «cross»(i, j, l, t) = a(t) * (P(i, l) * F(t, l, j))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("l")
						factorsIn := c.Have(
							"all three factors belong to the ring",
							"a(t) ∈ R.carrier ∧ P(i, l) ∈ R.carrier ∧ F(t, l, j) ∈ R.carrier",
							By(inRing, member))
						c.Show(
							"the ring laws regroup the three factors",
							ByArith(factorsIn, R))
					}))
				rearrange := b.Have(
					"sum the equal products over the matrix index",
					"module_sum(R.add, R.zero, «range», λl:num. «cross»(i, j, l, t)) = "+
						"module_sum(R.add, R.zero, «range», λl:num. a(t) * (P(i, l) * F(t, l, j)))",
					By(
						associate,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("«range»"),
							b.TermAs[Fun[Nat, A]]("λl:num. «cross»(i, j, l, t)"),
							b.TermAs[Fun[Nat, A]]("λl:num. a(t)*(P(i, l)*F(t, l, j))"))))
				b.Show(
					"the common weight comes out of the sum over the matrix index",
					Simp(Fwd(MatrixProductDef)),
					By(
						rearrange,
						num_segment.FiniteBelowStrict.At(n),
						inRing,
						member,
						productsIn,
						At(
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)),
							b.TermAs[Set[Nat]]("«range»"),
							b.TermAs[A]("a(t)"),
							b.TermAs[Fun[Nat, A]]("λl:num. P(i, l)*F(t, l, j)"))))
			}))
		arg.Show(
			"expand the product, exchange the two sums, and take each weight out",
			By(
				expand,
				exchange,
				factor,
				finite_sum.ModuleSumCongruence.At(
					arg.TermAs[Op[A]]("R.add"),
					arg.TermAs[A]("R.zero"),
					s,
					arg.TermAs[Fun[B, A]]("λt:B. module_sum(R.add, R.zero, «range», λl:num. «cross»(i, j, l, t))"),
					arg.TermAs[Fun[B, A]]("λt:B. «weights»(i, j, t)"))))
	}),
})}
