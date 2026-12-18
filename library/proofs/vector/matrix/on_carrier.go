// on_carrier.go — square matrices read inside a ring's carrier.
//
// `matrix_over(R, n, P)` is an n×n matrix, `matrix⟨n, n⟩`, whose entries
// in the n × n block lie in the carrier. The identity, the replacement of
// one column by a vector, the product, which starts each entry's sum at
// the ring's zero, the entrywise difference and the trace are the
// carrier's operations on such matrices.
//
// Over a commutative ring c a matrix over c is exactly an array whose
// entries lie in c and vanish outside the block, and each operation stays
// among them: the identity; the matrix whose column s is the basis vector
// at f(s), for a map f fixing every point from n on; a matrix with one
// column replaced by a vector of the free module on the points below n;
// and a product of two of them. A column of the identity below n is the
// indicator of its index, the identity is an identity for the product on
// either side, and on a commutative ring whose carrier is the whole type the
// product is the form-based matrix_mul.

package matrix

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

var MatrixOverDef = matrixOverDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixOverDef",
	Key:   "prop_d2e078835955c005",
	Deps:  []registry.EntryLike{MatrixDef},
	Const: "matrix_over",
	Type:  "ring_ops(A) → num → (num → num → A) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). " +
			"    matrix_over(R, n, P) ⇔ " +
			"    matrix⟨n, n⟩(R.zero, P) ∧ (∀i j:num. i < n ∧ j < n ⇒ P(i, j) ∈ R.carrier)",
	},
})}

var MatrixIdentityDef = matrixIdentityDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixIdentityDef",
	Key:   "prop_d171c72951d47a58",
	Deps:  []registry.EntryLike{},
	Const: "matrix_identity",
	Type:  "ring_ops(A) → num → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n i j:num. matrix_identity(R, n, i, j) = COND(i < n ∧ i = j, R.one, R.zero)",
	},
})}

var ColumnReplaceDef = columnReplaceDefThm{family.Define(registry.DefEntry{
	Name:  "ColumnReplaceDef",
	Key:   "prop_e887065cd1309470",
	Deps:  []registry.EntryLike{},
	Const: "matrix_replace_column",
	Type:  "ring_ops(A) → num → (num → num → A) → num → (num → A) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). ∀j:num. ∀v:(num → A). ∀r c:num. " +
			"    matrix_replace_column(R, n, P, j, v, r, c) = " +
			"    COND(r < n ∧ c < n, COND(c = j, v(r), P(r, c)), R.zero)",
	},
})}

var MatrixProductDef = matrixProductDefThm{family.Define(registry.DefEntry{
	Name: "MatrixProductDef",
	Key:  "prop_efdd8835ed40c6a2",
	Reading: "The carrier-ring product starts its finite sum at the specified ring " +
		"zero. The dot-based matrix_mul uses the identity of addition on the whole host type.",
	Deps:  []registry.EntryLike{},
	Const: "matrix_product",
	Type:  "ring_ops(A) → num → (num → num → A) → (num → num → A) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P Q:(num → num → A). ∀i j:num. " +
			"    matrix_product(R, n, P, Q, i, j) = " +
			"    module_sum(R.add, R.zero, {k:num | k < n}, λk:num. R.mul(P(i, k), Q(k, j)))",
	},
})}

// MatrixSubDef — The entrywise difference of two matrices over a ring.
var MatrixSubDef = matrixSubDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixSubDef",
	Key:   "prop_319a60fb214427a9",
	Const: "matrix_sub",
	Type:  "ring_ops(A) → (num → num → A) → (num → num → A) → num → num → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀P Q:(num → num → A). ∀i j:num. " +
			"    matrix_sub(R, P, Q, i, j) = R.sub(P(i, j), Q(i, j))",
	},
	Reading: "The difference is taken at every index, so it reads no size. Outside the n by " +
		"n block two matrices over a commutative ring both hold zero and so does their difference.",
})}

// MatrixTraceDef — The trace of an n by n matrix: the sum of its first n diagonal entries.
var MatrixTraceDef = matrixTraceDefThm{family.Define(registry.DefEntry{
	Name:  "MatrixTraceDef",
	Key:   "prop_f03e22bdbfa01348",
	Const: "matrix_trace",
	Type:  "ring_ops(A) → num → (num → num → A) → A",
	Equations: []string{
		"∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). " +
			"    matrix_trace(R, n, P) = module_sum(R.add, R.zero, {i:num | i < n}, λi:num. P(i, i))",
	},
	Reading: "At n = 0 the sum is empty and the trace is the zero of the ring.",
})}

// MatrixProductAgrees — on a commutative ring whose carrier is the whole
// type, the carrier-ring product of two matrices is the product read off
// the form: entry by entry, both are the finite sum over k < n of
// P(i, k) * Q(k, j). The carrier product folds that sum from the ring's
// zero, the form iterates the addition, and the two folds agree because
// the addition and the zero are a commutative monoid on the whole type.
var MatrixProductAgrees = matrixProductAgreesThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductAgrees",
	Key:  "prop_b3eb7bf938ae8cc6",
	Reading: "The universe premise includes dimension zero: an operation " +
		"may have a different global identity outside a proper ring carrier.",
	Build: family.Theorem(Statement{
		Binders: "∀c:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A).",
		Hypotheses: []string{
			"c.carrier = 𝕌",
		},
		Conclusion: "matrix_product(c, n, P, Q) = matrix_mul(n, P, Q)",
	},
		func(
			a *Argument,
			c comm_ring.CommRingFact[on.C],
			n *Expr[Nat],
			P, Q *Arrow2[Nat, Nat, A],
			universe Fact,
		) {
			monoid := a.Have(
				"with the whole type for carrier, the ring's addition and zero form a commutative monoid",
				"comm_monoid(c.add, c.zero)",
				By(comm_ring.AddMonoidOn.Read(c), universe, comm_monoid.CommMonoidOnUniverse))
			a.Do(Funext())
			a.FixAs[Nat]("i")
			a.FixAs[Nat]("j")
			a.Show(
				"at entry (i, j) both products sum P(i, k) * Q(k, j) over k < n, "+
					"and on that finite range the fold from c.zero is the iterated sum",
				Unfold(MatrixProductDef),
				Unfold(MatrixMulDef),
				Unfold(dot.DotDef),
				Unfold(TransposeDef),
				By(finite_sum.ModuleSumIteratedOp.Read(monoid), num_segment.FiniteBelowStrict.At(n)))
		}),
})}

// MatrixOverEntries — a matrix over c is an array whose entries all lie in
// c and vanish outside the n × n block. Unfolded, matrix_over asks for the
// entries inside the block to lie in c, the rows past n to be the zero
// vector and every row to vanish past column n; an entry past the block is
// then c.zero, itself a member of c.
var MatrixOverEntries = matrixOverEntriesThm{family.Add(registry.ProofEntry{
	Name: "MatrixOverEntries",
	Key:  "prop_5d956dcbf26ac891",
	Build: family.Theorem("∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A). "+
		"    matrix_over(c, n, P) ⇔ "+
		"    (∀i j:num. P(i, j) ∈ c.carrier) ∧ (∀i j:num. n ≤ i ∨ n ≤ j ⇒ P(i, j) = c.zero)",
		func(a *Argument, c comm_ring.CommRingFact[on.C], n *Expr[Nat], P *Arrow2[Nat, Nat, A]) {
			a.Iff()
			a.Forward(
				"inside the block an entry lies in c by definition, "+
					"and past it the entry is c.zero, which lies in c",
				func(b *Argument, over Fact) {
					block := b.Simplified(
						over,
						Fwd(MatrixOverDef),
						Fwd(MatrixDef),
						Fwd(vec_space.VecDef),
						Fwd(vec_space.VecZeroDef))
					b.Show(
						"so every entry lies in c, and the entries past the block are zero",
						By(block, comm_ring.ZeroIn.Read(c), nat_order.NotLessThan))
				})
			a.Backward(
				"entries in c that vanish past the block are what matrix_over asks for",
				func(b *Argument, entries Fact) {
					parts := b.Conjuncts(
						entries,
						"every entry lies in c",
						"and the entries past the block are zero")
					inC, outside := parts[0], parts[1]
					b.Show(
						"the rows past n are zero, each row vanishes past column n, and the block's entries lie in c",
						Simp(Fwd(MatrixOverDef), Fwd(MatrixDef), Fwd(vec_space.VecDef), Fwd(vec_space.VecZeroDef)),
						By(inC, outside))
				})
		}),
})}

// MatrixIdentityOver — the identity matrix is a matrix over c. Its entries
// are c.one and c.zero, both in c, and an entry past the n × n block is off
// the diagonal below n, so it is c.zero (MatrixOverEntries).
var MatrixIdentityOver = matrixIdentityOverThm{family.Add(registry.ProofEntry{
	Name: "MatrixIdentityOver",
	Key:  "prop_b0d1a767c15bbf87",
	Build: family.Theorem("∀c:comm_ring_on(A). ∀n:num. matrix_over(c, n, matrix_identity(c, n))",
		func(a *Argument, c comm_ring.CommRingFact[on.C], n *Expr[Nat]) {
			a.Show(
				"its entries are one or zero, and zero past the block",
				Simp(Fwd(MatrixOverEntries.Read(c)), Fwd(MatrixIdentityDef)),
				SplitConj(
					Case(
						"each entry is one or zero, both in c",
						By(comm_ring.OneIn.Read(c), comm_ring.ZeroIn.Read(c))),
					Case(
						"an entry past the block is off the diagonal below n",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.FixAs[Nat]("j")
							past := b.Assume()
							off := b.Have(
								"a row or a column past n is no diagonal place below n",
								"¬(i < n ∧ i = j)",
								ByArith(past))
							b.Show(
								"so the entry is c.zero",
								By(off))
						})),
				))
		}),
})}

// MatrixIdentityColumn — a column of the identity matrix below n is the
// indicator of its index: both are one at that row and zero at every other.
var MatrixIdentityColumn = matrixIdentityColumnThm{family.Add(registry.ProofEntry{
	Name: "MatrixIdentityColumn",
	Key:  "prop_16536398bf8e3363",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀n m:num.",
		Hypotheses: []string{
			"m < n",
		},
		Conclusion: "(λr:num. matrix_identity(R, n, r, m)) = delta_at(R.zero, R.one, m)",
	},
		func(a *Argument, R *Expr[RingOps[A]], n, m *Expr[Nat], below Fact) {
			a.Do(Funext())
			r := a.FixAs[Nat]("r")
			a.Show(
				"both are one at row m and zero at every other row",
				By(
					below,
					MatrixIdentityDef.At(R, n, r, m),
					free_module.DeltaAtDef.At(a.TermAs[A]("R.zero"), a.TermAs[A]("R.one"), m, r)))
		}),
})}

// IndexMapMatrixOver — for a map f fixing every point from n on, the
// matrix whose column s is the basis vector at f(s) is a matrix over c.
// Its entries are c.one and c.zero, both in c, and an entry past the
// n × n block is off the diagonal below n: a row past n is no row below n,
// and f fixes a column past n, so it stays past n (MatrixOverEntries).
var IndexMapMatrixOver = indexMapMatrixOverThm{family.Add(registry.ProofEntry{
	Name: "IndexMapMatrixOver",
	Key:  "prop_ec8e0c8cd3bf0f99",
	Build: family.Theorem(Statement{
		Binders: "∀c:comm_ring_on(A). ∀n:num. ∀f:(num → num).",
		Hypotheses: []string{
			"∀j:num. n ≤ j ⇒ f(j) = j",
		},
		Conclusion: "matrix_over(c, n, λr:num. λs:num. matrix_identity(c, n, r, f(s)))",
	},
		func(a *Argument, c comm_ring.CommRingFact[on.C], n *Expr[Nat], f *Arrow[Nat, Nat], fixed Fact) {
			a.Show(
				"its entries are one or zero, and zero past the block",
				Simp(Fwd(MatrixOverEntries.Read(c)), Fwd(MatrixIdentityDef)),
				SplitConj(
					Case(
						"each entry is one or zero, both in c",
						By(comm_ring.OneIn.Read(c), comm_ring.ZeroIn.Read(c))),
					Case(
						"past the block the entry is off the diagonal below n: a "+
							"row past n is no row below n, and f fixes a column past n",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							j := d.FixAs[Nat]("j")
							past := d.Assume()
							off := d.Have(
								"the entry lies off the diagonal below n",
								"¬(i < n ∧ i = f(j))",
								ByArith(past, fixed.At(j)))
							d.Show(
								"so it is zero",
								By(off))
						})),
				))
		}),
})}

// ReplaceColumnMatrixOver — replacing a column of a matrix over R by a
// vector of the free module on the points below n leaves a matrix over R:
// outside the n×n block the replacement is zero by construction, and
// inside it each entry is the vector's or the matrix's own.
var ReplaceColumnMatrixOver = replaceColumnMatrixOverThm{family.Add(registry.ProofEntry{
	Name: "ReplaceColumnMatrixOver",
	Key:  "prop_b8235c4cdde2be79",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀n:num. ∀P:(num → num → A). ∀j:num. ∀u:(num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"u ∈ free_module_record(R, {i:num | i < n}).carrier",
		},
		Conclusion: "matrix_over(R, n, matrix_replace_column(R, n, P, j, u))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			n *Expr[Nat],
			P *Arrow2[Nat, Nat, A],
			j *Expr[Nat],
			u *Arrow[Nat, A],
			h Fact,
		) {
			parts := a.Conjuncts(
				h,
				"P is a matrix over R",
				"and u a vector of the free module on the points below n")
			over := parts[0]
			values := a.Have(
				"u takes its values in R's carrier",
				"∀x:num. u(x) ∈ R.carrier",
				By(parts[1], function_module.FiniteSuppMember))
			a.Show(
				"the replacement is zero past row n and past column n, and inside the block an entry of u or of P",
				Simp(Fwd(MatrixOverDef), Fwd(MatrixDef), Fwd(vec_space.VecDef), Fwd(ColumnReplaceDef)),
				SplitConjAll(
					Case(
						"a row past n is the zero vector",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							past := b.Assume()
							b.Show(
								"each of its entries is zero",
								Funext(),
								Simp(Fwd(vec_space.VecZeroDef)),
								ByArith(past))
						})),
					Case(
						"an entry past column n is zero",
						ByArith()),
					Case(
						"an entry inside the block is u's or P's, in R's carrier",
						By(values, over, MatrixOverDef.At(R, a.MatAt[A](n, n, "P")))),
				))
		}),
})}

// MatrixProductOver — multiplying two matrices over a commutative ring
// preserves their carrier and square support, by closure of finite sums.
var MatrixProductOver = matrixProductOverThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductOver",
	Key:  "prop_455c316e2f7c7a10",
	Build: family.Sections(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A).",
		Hypotheses: []string{"matrix_over(c, n, P)", "matrix_over(c, n, Q)"},
		Conclusion: "matrix_over(c, n, matrix_product(c, n, P, Q))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		products := ctx.Lemma(Statement{
			Binders: "∀c:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A).",
			Hypotheses: []string{
				"matrix_over(c, n, P)",
				"matrix_over(c, n, Q)",
			},
			Conclusion: "∀i j:num. " +
				"    matrix_product(c, n, P, Q, i, j) ∈ c.carrier ∧ " +
				"    (n ≤ i ∨ n ≤ j ⇒ matrix_product(c, n, P, Q, i, j) = c.zero)",
		},
			func(
				a *Argument,
				c comm_ring.CommRingFact[on.C],
				n *Expr[Nat],
				P, Q *Mat[A, DimN, DimN],
				members Fact,
				i, j *Expr[Nat],
			) {
				terms := a.Have(
					"each summand lies in the carrier and vanishes outside the product square",
					"∀k:num. P(i, k) * Q(k, j) ∈ c.carrier ∧ (n ≤ i ∨ n ≤ j ⇒ P(i, k) * Q(k, j) = c.zero)",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						p, q := b.TermAs[A]("P(i, k)"), b.TermAs[A]("Q(k, j)")
						b.Show(
							"a zero row or column annihilates the corresponding product",
							By(
								members,
								MatrixOverEntries.Read(c).At(n, P),
								MatrixOverEntries.Read(c).At(n, Q),
								comm_ring.MulIn.Read(c).AsFact().At(p, q),
								comm_ring.MulLeftZeroOn.Read(c).AsFact().At(q),
								comm_ring.MulRightZeroOn.Read(c).AsFact().At(p)))
					}))
				indices := a.TermAs[Set[Nat]]("{k:num | k < n}")
				summand := a.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * Q(k, j)")
				a.Show(
					"the finite sum preserves membership and zero absorption",
					Simp(Fwd(MatrixProductDef)),
					By(
						terms,
						num_segment.FiniteBelowStrict.At(n),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(c)).AsFact().At(indices, summand),
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(c)).AsFact().At(
							indices, summand)))
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			c comm_ring.CommRingFact[on.C],
			n *Expr[Nat],
			P, Q *Mat[A, DimN, DimN],
			members Fact,
		) {
			product := a.MatAs[A, DimN, DimN]("matrix_product(c, n, P, Q)")
			a.Show(
				"the product entry conditions make it a matrix over the ring",
				By(members, Read(products, c).At(n, P, Q), MatrixOverEntries.Read(c).At(n, product)))
		})
	}),
})}

// MatrixProductLeftIdentity — Each row of the identity selects the corresponding entry of its right factor.
var MatrixProductLeftIdentity = matrixProductLeftIdentityThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductLeftIdentity",
	Key:  "prop_8faccfd3677560bd",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "matrix_product(R, n, matrix_identity(R, n), P) = P",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		a.Do(Funext())
		i := a.FixAs[Nat]("i")
		a.FixAs[Nat]("j")
		entries := a.Have(
			"the entries lie in the ring and vanish outside the square",
			"(∀u v:num. P(u,v)∈R.carrier) ∧ (∀u v:num. n≤u ∨ n≤v ⇒ P(u,v)=R.zero)",
			By(over, MatrixOverEntries.Read(R).At(n, P)))
		finite := num_segment.FiniteBelowStrict.At(n)
		terms := a.Have(
			"the only surviving product is the diagonal one",
			"∀k:num. matrix_identity(R,n,i,k)*P(k,j)=COND(i<n ∧ k=i,P(k,j),R.zero)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				p := b.TermAs[A]("P(k,j)")
				b.Show(
					"the identity contributes either one or zero",
					By(
						entries,
						MatrixIdentityDef.At(b.TermAs[RingOps[A]]("R"), n, i, k),
						comm_ring.MulLeftZeroOn.Read(R).AsFact().At(p),
						comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(R)).AsFact().At(p)))
			}))
		in := a.Have(
			"every summand lies in the ring",
			"∀k:num. matrix_identity(R,n,i,k)*P(k,j)∈R.carrier",
			By(terms, entries, comm_ring.ZeroIn.Read(R)))
		indices := a.TermAs[Set[Nat]]("{k:num | k<n}")
		summand := a.TermAs[Fun[Nat, A]]("λk:num. matrix_identity(R,n,i,k)*P(k,j)")
		a.Cases(a.Term("i<n"))
		a.When(
			"the row is in range",
			func(b *Argument, inside Fact) {
				b.Show(
					"the finite sum reduces to its diagonal term",
					Simp(Fwd(MatrixProductDef)),
					By(
						Normalized,
						inside,
						terms,
						in,
						finite,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(
							indices, i, summand)))
			})
		a.Otherwise(
			"the row is outside the matrix",
			func(b *Argument, outside Fact) {
				b.Show(
					"every product and the padded entry vanish",
					Simp(Fwd(MatrixProductDef)),
					By(
						Normalized,
						outside,
						entries,
						terms,
						finite,
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).AsFact().At(
							indices, summand),
						nat_order.NotLessThan.At(i, n)))
			})
	}),
})}

// MatrixProductRightIdentity — the identity matrix leaves each matrix
// unchanged: each column below n selects one summand, and every entry outside
// the square stays zero.
var MatrixProductRightIdentity = matrixProductRightIdentityThm{family.Add(registry.ProofEntry{
	Name: "MatrixProductRightIdentity",
	Key:  "prop_2dda7b53bbfa2d0b",
	Build: family.Theorem(Statement{
		Binders:    "∀c:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{"matrix_over(c, n, P)"},
		Conclusion: "matrix_product(c, n, P, matrix_identity(c, n)) = P",
	}, func(
		a *Argument,
		c comm_ring.CommRingFact[on.C],
		n *Expr[Nat],
		P *Mat[A, DimN, DimN],
		member Fact,
	) {
		a.Do(Funext())
		a.FixAs[Nat]("i")
		j := a.FixAs[Nat]("j")
		entries := MatrixOverEntries.Read(c).At(n, P)
		terms := a.Have(
			"the identity column keeps the matching index and kills every other one",
			"∀k:num. k < n ⇒ P(i, k) * matrix_identity(c, n, k, j) = COND(k = j, P(i, j), c.zero)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				below := b.Assume()
				p := b.TermAs[A]("P(i, k)")
				b.Show(
					"the identity entry is one at the matching index and zero elsewhere",
					Simp(Fwd(MatrixIdentityDef)),
					By(
						below,
						member,
						entries,
						comm_ring.MulRightZeroOn.Read(c).AsFact().At(p),
						comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(c)).AsFact().At(p)))
			}))
		values := a.Have(
			"each summand lies in the ring carrier",
			"∀k:num. k ∈ {r:num | r < n} ⇒ P(i, k) * matrix_identity(c, n, k, j) ∈ c.carrier",
			BySets(terms, member, entries, comm_ring.ZeroIn.Read(c)))
		finiteIndices := num_segment.FiniteBelowStrict.At(n)
		indices := a.TermAs[Set[Nat]]("{k:num | k < n}")
		summand := a.TermAs[Fun[Nat, A]]("λk:num. P(i, k) * matrix_identity(c, n, k, j)")
		a.Do(Simp(Fwd(MatrixProductDef)))
		a.Cases(a.Term("j < n"))
		a.When(
			"a column below n has its unique diagonal index",
			func(b *Argument, below Fact) {
				b.Show(
					"the finite sum is its one surviving diagonal term",
					BySets(
						terms,
						values,
						below,
						finiteIndices,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(c)).AsFact().At(
							indices, j, summand)))
			})
		a.Otherwise(
			"a column from n on has only zero summands",
			func(b *Argument, outside Fact) {
				b.Show(
					"the finite sum and the matrix entry are both zero",
					BySets(
						outside,
						terms,
						member,
						entries,
						nat_order.NotLessThan.At(j, n),
						finiteIndices,
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(c)).AsFact().At(
							indices, summand)))
			})
	}),
})}

// MatrixTraceProductCommute — the trace of a product of two square matrices
// over a commutative ring does not depend on the order of the factors: both
// traces are the double sum of the products P(i, j)·Q(j, i), summed in the
// two orders, and the ring commutes each product.
var MatrixTraceProductCommute = matrixTraceProductCommuteThm{family.Add(registry.ProofEntry{
	Name: "MatrixTraceProductCommute",
	Key:  "prop_633e97d4311416a8",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P Q:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
			"matrix_over(R, n, Q)",
		},
		Conclusion: "matrix_trace(R, n, matrix_product(R, n, P, Q)) = " +
			"matrix_trace(R, n, matrix_product(R, n, Q, P))",
	},
		func(a *Argument, R comm_ring.CommRingFact[on.R], n *Expr[Nat], P, Q *Arrow2[Nat, Nat, A], h Fact) {
			ring := a.TermAs[RingOps[A]]("R")
			indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
			add := a.TermAs[Op[A]]("R.add")
			zero := a.TermAs[A]("R.zero")
			entries := a.Have(
				"the entries of both matrices lie in the ring",
				"∀i j:num. P(i, j) ∈ R.carrier ∧ Q(i, j) ∈ R.carrier",
				By(R, h, MatrixOverEntries.At(ring, n, P), MatrixOverEntries.At(ring, n, Q)),
			)
			addition := a.Have(
				"addition is a commutative monoid",
				"comm_monoid_on(R.carrier, R.add, R.zero)",
				By(comm_ring.AddMonoidOn.Read(R)),
			)
			productsIn := a.Have(
				"every product in the double sum lies in the ring",
				"∀i j:num. i ∈ {i:num | i < n} ∧ j ∈ {i:num | i < n} ⇒ P(i, j) * Q(j, i) ∈ R.carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					b.Assume()
					b.Show(
						"a product of entries",
						By(
							At(entries, i, j),
							At(entries, j, i),
							At(comm_ring.MulIn.Read(R), b.TermAs[A]("P(i, j)"), b.TermAs[A]("Q(j, i)"))))
				}),
			)
			exchanged := a.Have(
				"interchange the two finite sums",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i < n}, "+
					"    λi:num. module_sum(R.add, R.zero, {i:num | i < n}, λj:num. P(i, j) * Q(j, i))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i < n}, "+
					"    λj:num. module_sum(R.add, R.zero, {i:num | i < n}, λi:num. P(i, j) * Q(j, i)))",
				By(
					num_segment.FiniteBelowStrict.At(n),
					productsIn,
					At(
						finite_sum.ModuleSumSwap.Read(addition),
						indices,
						indices,
						a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. R.mul(P(i, j), Q(j, i))"))),
			)
			innerReversed := a.Have(
				"reverse the order of multiplication in each inner sum",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ {i:num | i < n}"},
					Conclusion: "module_sum(R.add, R.zero, {i:num | i < n}, λi:num. P(i, j) * Q(j, i)) = " +
						"module_sum(R.add, R.zero, {i:num | i < n}, λi:num. Q(j, i) * P(i, j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Assume()
					commuted := b.Have(
						"the two factors of each term commute",
						"∀k:num. k ∈ {i:num | i < n} ⇒ R.mul(P(k, j), Q(j, k)) = R.mul(Q(j, k), P(k, j))",
						Derive(func(c *Argument) {
							k := c.FixAs[Nat]("k")
							c.Assume()
							c.Show(
								"the ring is commutative",
								By(
									At(entries, k, j),
									At(entries, j, k),
									At(comm_ring.MulCommOn.Read(R), c.TermAs[A]("P(k, j)"), c.TermAs[A]("Q(j, k)"))))
						}))
					b.Show(
						"sum the commuted terms",
						By(
							commuted,
							finite_sum.ModuleSumCongruence.At(
								add,
								zero,
								indices,
								b.TermAs[Fun[Nat, A]]("λi:num. R.mul(P(i, j), Q(j, i))"),
								b.TermAs[Fun[Nat, A]]("λi:num. R.mul(Q(j, i), P(i, j))"))))
				}),
			)
			reversed := a.Have(
				"sum the equal inner sums",
				"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i < n}, "+
					"    λj:num. module_sum(R.add, R.zero, {i:num | i < n}, λi:num. P(i, j) * Q(j, i))) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    {i:num | i < n}, "+
					"    λi:num. module_sum(R.add, R.zero, {i:num | i < n}, λj:num. Q(i, j) * P(j, i)))",
				By(
					innerReversed,
					finite_sum.ModuleSumCongruence.At(
						add,
						zero,
						indices,
						a.TermAs[Fun[Nat, A]](
							"λj:num. module_sum(R.add, R.zero, {i:num | i < n}, λi:num. R.mul(P(i, j), Q(j, i)))"),
						a.TermAs[Fun[Nat, A]](
							"λj:num. module_sum(R.add, R.zero, {i:num | i < n}, λi:num. R.mul(Q(j, i), P(i, j)))"))),
			)
			a.Show(
				"expand the trace of each product and use the two sum identities",
				Simp(Fwd(MatrixTraceDef), Fwd(MatrixProductDef)),
				By(exchanged, reversed),
			)
		}),
})}
