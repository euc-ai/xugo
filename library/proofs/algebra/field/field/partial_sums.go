// partial_sums.go — the partial sums of a sequence in a field: the first, the
// step from k to k + 1, membership, and the product of two partial sums
// against the partial sum of the Cauchy product.

package field

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldPartialSumDef — the k-th partial sum of a sequence t in a field L: the
// sum of t(i) over i ≤ k.
var FieldPartialSumDef = fieldPartialSumDefThm{family.Define(registry.DefEntry{
	Name:  "FieldPartialSumDef",
	Key:   "prop_911198b28883f828",
	Const: "field_partial_sum",
	Type:  "field_ops(A) → (num → A) → num → A",
	Equations: []string{
		"∀L:field_ops(A). ∀t:(num → A). ∀k:num. " +
			"    field_partial_sum(L, t, k) = module_sum(L.add, L.zero, {i:num | i ≤ k}, t)",
	},
	Deps: []registry.EntryLike{FieldOpsData.Fields[0], FieldOpsData.Fields[1]},
})}

// PartialSumFirst — the partial sum of a sequence up to 0 is its first term.
var PartialSumFirst = partialSumFirstThm{family.Add(registry.ProofEntry{
	Name: "PartialSumFirst",
	Key:  "prop_6dcabf209957bc0b",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀t:(num → A).",
		Hypotheses: []string{"∀i:num. t(i) ∈ L.carrier"},
		Conclusion: "field_partial_sum(L, t, 0) = t(0)",
	}, func(a *Argument, L FieldFact[on.L], t *Arrow[Nat, A], terms Fact) {
		a.Show(
			"the numbers up to 0 are 0 alone, and a sum over one point is its term",
			Simp(Fwd(FieldPartialSumDef), Fwd(num_segment.BelowClauses)),
			BySets(
				terms,
				At(
					finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(RingOn.Read(L))),
					a.TermAs[Set[Nat]]("{0}"),
					a.TermAs[Nat]("0"),
					t)))
	}),
})}

// PartialSumStep — the partial sum up to k + 1 is the one up to k plus the
// term t(k + 1).
var PartialSumStep = partialSumStepThm{family.Add(registry.ProofEntry{
	Name: "PartialSumStep",
	Key:  "prop_11d688f51fb15ec1",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀t:(num → A). ∀k:num.",
		Hypotheses: []string{"∀i:num. t(i) ∈ L.carrier"},
		Conclusion: "field_partial_sum(L, t, k + 1) = t(k + 1) + field_partial_sum(L, t, k)",
	}, func(a *Argument, L FieldFact[on.L], t *Arrow[Nat, A], k *Expr[Nat], terms Fact) {
		segment := a.Have(
			"the numbers up to k + 1 are those up to k and k + 1 itself",
			"{i:num | i ≤ k + 1} = insert(k + 1, {i:num | i ≤ k})",
			Simp(Rev(nat_arith.Add1), Fwd(num_segment.BelowClauses)),
			Refl())
		a.Do(Simp(Fwd(FieldPartialSumDef)), segment.Rw())
		a.Show(
			"a sum over a set with one new point adds that point's term",
			ByArith(
				terms,
				At(num_segment.FiniteBelow, k),
				FieldRingDef,
				At(
					finite_sum.ModuleSumInsert.Read(comm_ring.AddMonoidOn.Read(RingOn.Read(L))),
					a.TermAs[Set[Nat]]("{i:num | i ≤ k}"),
					a.TermAs[Nat]("k + 1"),
					t)))
	}),
})}

// PartialSumIn — every partial sum of a sequence in a field lies in the
// field.
var PartialSumIn = partialSumInThm{family.Add(registry.ProofEntry{
	Name: "PartialSumIn",
	Key:  "prop_c0c7f30f563915fe",
	Build: family.Theorem(Statement{
		Binders:    "∀L:field_on(A). ∀t:(num → A). ∀k:num.",
		Hypotheses: []string{"∀i:num. t(i) ∈ L.carrier"},
		Conclusion: "field_partial_sum(L, t, k) ∈ L.carrier",
	}, func(a *Argument, L FieldFact[on.L], t *Arrow[Nat, A], k *Expr[Nat], terms Fact) {
		a.Show(
			"a finite sum of elements of the field lies in it",
			Simp(Fwd(FieldPartialSumDef)),
			By(
				terms,
				FieldRingDef,
				At(num_segment.FiniteBelow, k),
				At(
					finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(RingOn.Read(L))),
					a.TermAs[Set[Nat]]("{i:num | i ≤ k}"),
					t)))
	}),
})}

// CauchyProductPartialSums — the product of the n-th partial sums of two
// sequences in a field is the n-th partial sum of their Cauchy product plus
// the sum over i ≤ n of a(i) times the tail S_n(b) − S_{n−i}(b). The partial
// sum of the Cauchy product sums a(i)b(j) over the triangle i + j ≤ n;
// grouped by i it is the sum of a(i)·S_{n−i}(b), and a(i)·S_n(b) is that
// term plus a(i) times the tail.
var CauchyProductPartialSums = cauchyProductPartialSumsThm{family.Add(registry.ProofEntry{
	Name: "CauchyProductPartialSums",
	Key:  "prop_3d4e68e4cf16d2c7",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀a b:(num → A). ∀N:num.",
		Hypotheses: []string{
			"∀i:num. a(i) ∈ L.carrier",
			"∀i:num. b(i) ∈ L.carrier",
		},
		Conclusion: "L.mul(field_partial_sum(L, a, N), field_partial_sum(L, b, N)) = " +
			"L.add(field_partial_sum(L, «cauchy», N), " +
			"    field_partial_sum(L, " +
			"        λi:num. L.mul(a(i), L.sub(field_partial_sum(L, b, N), field_partial_sum(L, b, N - i))), " +
			"        N))",
		Abbrev: Abbrev{
			{Name: "cauchy", Text: "λk:num. field_partial_sum(L, λi:num. L.mul(a(i), b(k - i)), k)"},
		},
	}, func(
		arg *Argument,
		L FieldFact[on.L],
		a, b *Arrow[Nat, A],
		N *Expr[Nat],
		aIn, bIn Fact,
	) {
		fieldRing := RingOn.Read(L)
		swap := arg.Have(
			"the triangle i ≤ k ≤ N grouped by i, the second index running as k = i + j over j ≤ N − i",
			"field_partial_sum(L, «cauchy», N) = "+
				"field_partial_sum(L, λi:num. field_partial_sum(L, λj:num. L.mul(a(i), b(i + j - i)), N - i), N)",
			Simp(Fwd(FieldPartialSumDef)),
			By(
				L,
				aIn,
				bIn,
				comm_ring.MulIn.Read(fieldRing),
				finite_sum.ModuleSumTriangleSwap.Read(comm_ring.AddMonoidOn.Read(fieldRing)).At(
					N,
					arg.TermAs[Fun2[Nat, Nat, A]]("λi:num. λk:num. L.mul(a(i), b(k - i))"))))
		row := arg.Have(
			"in the row of i, whose second index i + j − i is j, a(i) factors out",
			"∀i:num. "+
				"    field_partial_sum(L, λj:num. L.mul(a(i), b(i + j - i)), N - i) = "+
				"    L.mul(a(i), field_partial_sum(L, b, N - i))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				c.Show(
					"a(i) passes out of a finite sum",
					Simp(Fwd(FieldPartialSumDef), Fwd(nat_monus.AddSubLeftCancel)),
					By(
						aIn,
						bIn,
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
							c.TermAs[Set[Nat]]("{j:num | j ≤ N - i}"),
							c.TermAs[A]("a(i)"),
							b),
						num_segment.FiniteBelow.At(c.TermAs[Nat]("N - i"))))
			}))
		rows := arg.Have(
			"so the Cauchy partial sum is the sum over i of a(i) times the partial sum of b up to N − i",
			"field_partial_sum(L, «cauchy», N) = "+
				"field_partial_sum(L, λi:num. L.mul(a(i), field_partial_sum(L, b, N - i)), N)",
			By(row, swap, FieldPartialSumDef))
		pieces := arg.Have(
			"a(i) times the partial sum of b up to N is a(i) "+
				"times the one up to N − i plus a(i) times the tail",
			"∀i:num. "+
				"    L.mul(a(i), field_partial_sum(L, b, N)) = "+
				"    L.add(L.mul(a(i), field_partial_sum(L, b, N - i)), "+
				"        L.mul(a(i), L.sub(field_partial_sum(L, b, N), field_partial_sum(L, b, N - i))))",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"a(i) distributes over the difference",
					ByArith(
						L,
						aIn.At(i),
						bIn,
						PartialSumIn.Read(L).At(b, N),
						PartialSumIn.Read(L).At(b, c.TermAs[Nat]("N - i"))))
			}))
		piecesIn := arg.Have(
			"both pieces lie in L",
			"∀i:num. "+
				"    L.mul(a(i), field_partial_sum(L, b, N - i)) ∈ L.carrier ∧ "+
				"    L.mul(a(i), L.sub(field_partial_sum(L, b, N), field_partial_sum(L, b, N - i))) ∈ L.carrier",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"products and differences of elements of L",
					By(
						aIn.At(i),
						bIn,
						comm_ring.MulIn.Read(fieldRing),
						comm_ring.SubIn.Read(fieldRing),
						PartialSumIn.Read(L).At(b, N),
						PartialSumIn.Read(L).At(b, c.TermAs[Nat]("N - i"))))
			}))
		split := arg.Have(
			"so the sum of a(i) times the partial sum of b up to N is the sum of the two pieces' sums",
			"field_partial_sum(L, λi:num. L.mul(a(i), field_partial_sum(L, b, N)), N) = "+
				"L.add(field_partial_sum(L, λi:num. L.mul(a(i), field_partial_sum(L, b, N - i)), N), "+
				"    field_partial_sum(L, "+
				"        λi:num. L.mul(a(i), L.sub(field_partial_sum(L, b, N), field_partial_sum(L, b, N - i))), "+
				"        N))",
			By(
				pieces,
				piecesIn,
				FieldPartialSumDef,
				finite_sum.ModuleSumCongruence,
				num_segment.FiniteBelow.At(N),
				finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(fieldRing)).At(
					arg.TermAs[Set[Nat]]("{i:num | i ≤ N}"),
					arg.TermAs[Fun[Nat, A]]("λi:num. L.mul(a(i), field_partial_sum(L, b, N - i))"),
					arg.TermAs[Fun[Nat, A]](
						"λi:num. L.mul(a(i), L.sub(field_partial_sum(L, b, N), field_partial_sum(L, b, N - i)))"))))
		arg.Show(
			"and that sum is the product of the partial sums of a and b",
			By(
				aIn,
				bIn,
				split,
				rows,
				FieldPartialSumDef,
				num_segment.FiniteBelow.At(N),
				PartialSumIn.Read(L).At(b, N),
				ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(
					arg.TermAs[Set[Nat]]("{i:num | i ≤ N}"),
					arg.TermAs[A]("field_partial_sum(L, b, N)"),
					a)))
	}),
})}
