package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// IntSumAbsBound — a finite integer sum is at most, in absolute value, the
// number of its terms times a common bound on theirs: by induction on the set,
// each fresh term adds at most the bound, by the triangle inequality.
var IntSumAbsBound = intSumAbsBoundThm{family.Add(registry.ProofEntry{
	Name: "IntSumAbsBound",
	Key:  "prop_1c48a106cb7eee0f",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → int). ∀B:int.",
		Hypotheses: []string{
			"finite(S)",
			"∀x:A. x ∈ S ⇒ |f(x)| ≤ B",
		},
		Conclusion: "|sum(S, f)| ≤ card(S) * B",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Int], B *Expr[Int], finite, bounded Fact) {
			zeroSum := a.Have(
				"the empty sum is zero",
				"sum(∅⟨A:A⟩, f) = 0",
				By(Normalized, int_sum.IntSumClauses))
			zeroCount := a.Have(
				"the empty set has no elements",
				"card(∅⟨A:A⟩) = 0",
				By(cardinality.CardClauses))
			empty := a.Have(
				"the bound holds on the empty set with both sides zero",
				"|sum(∅⟨A:A⟩, f)| ≤ card(∅⟨A:A⟩) * B",
				ByArith(zeroSum, zeroCount))
			step := a.Have(
				"a fresh bounded term raises the sum by at most B and the count by one",
				Statement{
					Binders: "∀x:A. ∀T:set(A).",
					Hypotheses: []string{
						"|sum(T, f)| ≤ card(T) * B",
						"x ∉ T",
						"finite(T)",
						"|f(x)| ≤ B",
						"∀y:A. y ∈ T ⇒ |f(y)| ≤ B",
					},
					Conclusion: "|sum(insert(x, T), f)| ≤ card(insert(x, T)) * B",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					T := b.FixAs[Set[A]]("T")
					parts := b.Conjuncts(
						b.Assume(),
						"the bound holds on T",
						"x is not in T",
						"T is finite",
						"the fresh term is bounded by B",
						"the terms on T are bounded by B")
					split := b.Have(
						"the sum over the enlarged set adds f(x)",
						"sum(insert(x, T), f) = f(x) + sum(T, f)",
						By(parts[1], parts[2], int_sum.IntSumClauses))
					count := b.Have(
						"the enlarged set has one more element",
						"card(insert(x, T)) = suc(card(T))",
						By(parts[1], parts[2], At(cardinality.InsertCountsOneMore.Inst[A](), T, x)))
					triangle := b.Have(
						"the triangle inequality splits the new sum",
						"|sum(insert(x, T), f)| ≤ |f(x)| + |sum(T, f)|",
						By(split, At(int_ring.AbsTriangle, b.TermAs[Int]("f(x)"), b.TermAs[Int]("sum(T, f)"))))
					countInt := b.Have(
						"the count goes up by one as an integer",
						"int_of_num(card(insert(x, T))) = &card(T) + 1",
						ByArith(count, At(int_embed.OfNumAdd, b.TermAs[Nat]("card(T)"), b.TermAs[Nat]("1"))))
					grows := b.Have(
						"the bound goes up by B",
						"card(insert(x, T)) * B = card(T) * B + B",
						ByArith(countInt))
					b.Show(
						"add the bound on the fresh term to the bound on T",
						ByArith(triangle, parts[3], parts[0], grows))
				}))
			a.Show(
				"induct over the finite set, adding one bounded term at a time",
				By(
					step,
					empty,
					finite,
					bounded,
					At(
						finite_set.FiniteInductFreshOn.Inst[A](),
						a.TermAs[Set[Set[A]]]("λS:set(A). |sum(S, f)| ≤ card(S) * B"),
						a.TermAs[Set[A]]("λx:A. |f(x)| ≤ B"),
						S)))
		}),
})}

// IntProductAbsBound — a finite integer product of factors bounded in absolute
// value by a nonnegative B is at most B to the number of factors: by induction
// on the set, each fresh factor multiplies the bound by B.
var IntProductAbsBound = intProductAbsBoundThm{family.Add(registry.ProofEntry{
	Name: "IntProductAbsBound",
	Key:  "prop_a6bc8e26a7c710cb",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → int). ∀B:int.",
		Hypotheses: []string{
			"0 ≤ B",
			"finite(S)",
			"∀x:A. x ∈ S ⇒ |f(x)| ≤ B",
		},
		Conclusion: "|product(S, f)| ≤ B ^ card(S)",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Int], B *Expr[Int], nonneg, finite, bounded Fact) {
			empty := a.Have(
				"the empty product is one, as is B to the zero",
				"|product(∅⟨A:A⟩, f)| ≤ B ^ card(∅⟨A:A⟩)",
				ByArith(nonneg, int_product.IntProductClauses, cardinality.CardClauses, At(int_pow.PowClauses, B)))
			step := a.Have(
				"a fresh bounded factor multiplies the product by at most B",
				Statement{
					Binders: "∀x:A. ∀T:set(A).",
					Hypotheses: []string{
						"|product(T, f)| ≤ B ^ card(T)",
						"x ∉ T",
						"finite(T)",
						"|f(x)| ≤ B",
						"∀y:A. y ∈ T ⇒ |f(y)| ≤ B",
					},
					Conclusion: "|product(insert(x, T), f)| ≤ B ^ card(insert(x, T))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					T := b.FixAs[Set[A]]("T")
					parts := b.Conjuncts(
						b.Assume(),
						"the bound holds on T",
						"x is not in T",
						"T is finite",
						"the fresh factor is bounded by B",
						"the factors on T are bounded by B")
					split := b.Have(
						"the product over the enlarged set gains the factor f(x)",
						"product(insert(x, T), f) = f(x) * product(T, f)",
						By(parts[2], parts[1], int_product.IntProductClauses))
					absSplit := b.Have(
						"absolute values multiply",
						"|product(insert(x, T), f)| = |f(x)| * |product(T, f)|",
						By(split, At(int_ring.AbsMul, b.TermAs[Int]("f(x)"), b.TermAs[Int]("product(T, f)"))))
					count := b.Have(
						"the enlarged set has one more element",
						"card(insert(x, T)) = suc(card(T))",
						By(parts[1], parts[2], At(cardinality.InsertCountsOneMore.Inst[A](), T, x)))
					power := b.Have(
						"the power of B gains one factor B",
						"B ^ card(insert(x, T)) = B * B ^ card(T)",
						By(Normalized, count, At(int_pow.PowClauses, B)))
					restNonneg := b.Have(
						"the product over T is nonnegative in absolute value",
						"0 ≤ |product(T, f)|",
						By(At(int_ring.AbsNonneg, b.TermAs[Int]("product(T, f)"))))
					freshFactor := b.Have(
						"the fresh factor is at most B",
						"|f(x)| * |product(T, f)| ≤ B * |product(T, f)|",
						By(
							restNonneg,
							parts[3],
							At(
								int_ring.LessEqMulRight,
								b.TermAs[Int]("|f(x)|"),
								B,
								b.TermAs[Int]("|product(T, f)|"))))
					restFactors := b.Have(
						"the product over T is at most B to the count of T",
						"B * |product(T, f)| ≤ B * B ^ card(T)",
						By(
							nonneg,
							parts[0],
							At(
								int_ring.LessEqMulLeft,
								B,
								b.TermAs[Int]("|product(T, f)|"),
								b.TermAs[Int]("B ^ card(T)"))))
					b.Show(
						"chain the bound on the fresh factor with the bound on T",
						ByArith(absSplit, power, freshFactor, restFactors))
				}))
			a.Show(
				"induct over the finite set, adding one bounded factor at a time",
				By(
					finite,
					step,
					bounded,
					empty,
					At(
						finite_set.FiniteInductFreshOn.Inst[A](),
						a.TermAs[Set[Set[A]]]("λS:set(A). |product(S, f)| ≤ B ^ card(S)"),
						a.TermAs[Set[A]]("λx:A. |f(x)| ≤ B"),
						S)))
		}),
})}

// IntProductBridge — the real image of a finite integer product is the product
// of the real images of its factors: the embedding of the integers in the
// reals is a homomorphism of the multiplicative monoids, so it passes through
// the iterated product.
var IntProductBridge = intProductBridgeThm{family.Add(registry.ProofEntry{
	Name: "IntProductBridge",
	Key:  "prop_d4532887a96dcc52",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f:(A → int).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "real_of_int(product(S, f)) = Π_{i∈S} real_of_int(f(i))",
	},
		func(a *Argument, S *Expr[Set[A]], f *Arrow[A, Int], finite Fact) {
			unit := a.Have(
				"the embedding sends the integer unit to the real unit",
				"real_of_int(neutral_elem(int_mul)) = neutral_elem(real_mul)",
				By(
					Normalized,
					int_ring.NeutralMul,
					real_ring.NeutralMul,
					At(real_int.OfNumBridge, a.TermAs[Nat]("1"))))
			a.Show(
				"read both products as iterated products, through which the embedding passes",
				Unfold(int_product.IntProductDef),
				Unfold(real_product.RealProductDef),
				By(
					finite,
					unit,
					At(
						monoidal.Homomorphic.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Int](), TypeBinder.BindC[Real]()),
						a.TermAs[Op[Int]]("int_mul"),
						a.TermAs[Op[Real]]("real_mul"),
						a.TermAs[Fun[Int, Real]]("real_of_int"),
						S,
						f),
					int_ring.MonoidalMul,
					real_ring.MonoidalMul,
					real_int.MulBridge))
		}),
})}

// BoundedAssignmentsSize — the assignments giving each point i of a finite set
// a value below 2^u(i), and zero off the set, number two to the total width:
// their count is the product of the range sizes 2^u(i), and a product of
// powers of two is two to the sum of the exponents.
var BoundedAssignmentsSize = boundedAssignmentsSizeThm{family.Add(registry.ProofEntry{
	Name: "BoundedAssignmentsSize",
	Key:  "prop_1e88b89cc637d8bf",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀u:(A → num).",
		Hypotheses: []string{
			"finite(S)",
		},
		Conclusion: "has_size(indexed_functions(S, λi:A. 0, λi:A. {v:num | v < 2 ^ u(i)}), 2 ^ sum(S, u))",
	},
		func(a *Argument, S *Expr[Set[A]], u *Arrow[A, Nat], finite Fact) {
			ranges := a.Have(
				"each range of values is finite",
				"∀i:A. i ∈ S ⇒ finite({v:num | v < 2 ^ u(i)})",
				By(num_segment.FiniteBelowStrict))
			sized := a.Have(
				"the assignments number the product of the range sizes",
				"has_size(indexed_functions(S, λi:A. 0, λi:A. {v:num | v < 2 ^ u(i)}), "+
					"    Π_{i∈S} card({v:num | v < 2 ^ u(i)}))",
				By(
					finite,
					ranges,
					At(
						nat_product.HasSizeIndexedFunctions.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindI[A]()),
						S,
						a.TermAs[Fun[A, Nat]]("λi:A. 0"),
						a.TermAs[Fun2[A, Nat, Bool]]("λi:A. {v:num | v < 2 ^ u(i)}"))))
			rangeSizes := a.Have(
				"the range at i has 2^u(i) values",
				"Π_{i∈S} card({v:num | v < 2 ^ u(i)}) = Π_{i∈S} 2 ^ u(i)",
				Unfold(nat_product.NatProductDef),
				By(
					At(
						monoidal.Congruence.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat]()),
						a.TermAs[Op[Nat]]("λa:num. λb:num. a * b"),
						S,
						a.TermAs[Fun[A, Nat]]("λi:A. card({v:num | v < 2 ^ u(i)})"),
						a.TermAs[Fun[A, Nat]]("λi:A. 2 ^ u(i)")),
					nat_product.MonoidalNatMul,
					num_segment.CardBelowStrict))
			unit := a.Have(
				"two to the empty sum is the empty product",
				"2 ^ neutral_elem(λa:num. λb:num. a + b) = neutral_elem(λa:num. λb:num. a * b)",
				Simp(Fwd(nat_sum.NeutralNatAdd), Fwd(nat_product.NeutralNatMul)),
				ByArith())
			exponents := a.Have(
				"a product of powers of two is two to the sum of the exponents",
				"2 ^ sum(S, u) = Π_{i∈S} 2 ^ u(i)",
				Unfold(nat_sum.NatSumDef),
				Unfold(nat_product.NatProductDef),
				By(
					finite,
					unit,
					At(
						monoidal.Homomorphic.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Nat](), TypeBinder.BindC[Nat]()),
						a.TermAs[Op[Nat]]("λa:num. λb:num. a + b"),
						a.TermAs[Op[Nat]]("λa:num. λb:num. a * b"),
						a.TermAs[Fun[Nat, Nat]]("λd:num. 2 ^ d"),
						S,
						u),
					nat_sum.MonoidalNatAdd,
					nat_product.MonoidalNatMul,
					At(nat_arith.PowAdd, a.TermAs[Nat]("2"))))
			a.Show(
				"the count is two to the total width",
				By(sized, rangeSizes, exponents))
		}),
})}

// IntSumCrossProduct — a sum over a product set of a function of the first
// coordinate times a function of the second is the product of the two sums:
// the sum over pairs is a double sum, and each factor comes out of the sum
// that does not run over it.
var IntSumCrossProduct = intSumCrossProductThm{family.Add(registry.ProofEntry{
	Name: "IntSumCrossProduct",
	Key:  "prop_d2482f84522e7988",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀f:(A → int). ∀g:(B → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
		},
		Conclusion: "Σ_{p∈set_cross(S, T)} f(fst(p)) * g(snd(p)) = int_sum(S, f) * int_sum(T, g)",
	},
		func(
			a *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			f *Arrow[A, Int],
			g *Arrow[B, Int],
			finiteS, finiteT Fact,
		) {
			double := a.Have(
				"the sum over pairs is the double sum",
				"Σ_{p∈set_cross(S, T)} f(fst(p)) * g(snd(p)) = Σ_{x∈S} Σ_{y∈T} f(x) * g(y)",
				By(
					finiteS,
					finiteT,
					At(
						int_sum.CrossSum.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
						S,
						T,
						a.TermAs[Fun2[A, B, Int]]("λx:A. λy:B. f(x) * g(y)"))))
			inner := a.Have(
				"f(x) comes out of the inner sum",
				"∀x:A. Σ_{y∈T} f(x) * g(y) = f(x) * sum(T, g)",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					b.Show(
						"a constant factor comes out of a finite sum",
						By(finiteT, At(int_sum.ScalarLeft.Inst[B](), b.TermAs[Int]("f(x)"), T, g)))
				}))
			swapped := a.Have(
				"so the double sum sums sum(T, g) times f",
				"Σ_{x∈S} (Σ_{y∈T} f(x) * g(y)) = Σ_{x∈S} int_sum(T, g) * f(x)",
				By(
					inner,
					At(
						int_sum.Congruence.Inst[A](),
						S,
						a.TermAs[Fun[A, Int]]("λx:A. sum(T, g) * f(x)"),
						a.TermAs[Fun[A, Int]]("λx:A. Σ_{y∈T} f(x) * g(y)")),
					int_ring.MulSym))
			outer := a.Have(
				"sum(T, g) comes out of the outer sum",
				"Σ_{x∈S} int_sum(T, g) * f(x) = int_sum(T, g) * int_sum(S, f)",
				By(finiteS, At(int_sum.ScalarLeft.Inst[A](), a.TermAs[Int]("sum(T, g)"), S, f)))
			a.Show(
				"which is the product of the two sums",
				By(outer, swapped, double, int_ring.MulSym))
		}),
})}

// IntSumAbsDominated — a finite integer sum is at most, in absolute value, the
// sum of bounds on the absolute values of its terms: by induction on the set,
// each fresh term adds at most its own bound, by the triangle inequality.
var IntSumAbsDominated = intSumAbsDominatedThm{family.Add(registry.ProofEntry{
	Name: "IntSumAbsDominated",
	Key:  "prop_936a6a301ad8307a",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀f g:(A → int).",
		Hypotheses: []string{
			"finite(S)",
			"∀x:A. x ∈ S ⇒ |f(x)| ≤ g(x)",
		},
		Conclusion: "|sum(S, f)| ≤ sum(S, g)",
	},
		func(a *Argument, S *Expr[Set[A]], f, g *Arrow[A, Int], finite, dominated Fact) {
			zeroF := a.Have(
				"the empty sum of f is zero",
				"sum(∅⟨A:A⟩, f) = 0",
				By(Normalized, int_sum.IntSumClauses))
			zeroG := a.Have(
				"the empty sum of g is zero",
				"sum(∅⟨A:A⟩, g) = 0",
				By(Normalized, int_sum.IntSumClauses))
			empty := a.Have(
				"the bound holds on the empty set with both sides zero",
				"|sum(∅⟨A:A⟩, f)| ≤ sum(∅⟨A:A⟩, g)",
				ByArith(zeroF, zeroG))
			step := a.Have(
				"a fresh term raises the sum by at most its own bound",
				Statement{
					Binders: "∀x:A. ∀T:set(A).",
					Hypotheses: []string{
						"|sum(T, f)| ≤ sum(T, g)",
						"x ∉ T",
						"finite(T)",
						"|f(x)| ≤ g(x)",
						"∀y:A. y ∈ T ⇒ |f(y)| ≤ g(y)",
					},
					Conclusion: "|sum(insert(x, T), f)| ≤ sum(insert(x, T), g)",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					b.FixAs[Set[A]]("T")
					parts := b.Conjuncts(
						b.Assume(),
						"the bound holds on T",
						"x is not in T",
						"T is finite",
						"the fresh term is within its bound",
						"the terms on T are within their bounds")
					splitF := b.Have(
						"the sum of f over the enlarged set adds f(x)",
						"sum(insert(x, T), f) = f(x) + sum(T, f)",
						By(parts[1], parts[2], int_sum.IntSumClauses))
					splitG := b.Have(
						"the sum of g over the enlarged set adds g(x)",
						"sum(insert(x, T), g) = g(x) + sum(T, g)",
						By(parts[1], parts[2], int_sum.IntSumClauses))
					triangle := b.Have(
						"the triangle inequality splits the new sum",
						"|sum(insert(x, T), f)| ≤ |f(x)| + |sum(T, f)|",
						By(splitF, int_ring.AbsTriangle.At(f.Apply(x), b.TermAs[Int]("sum(T, f)"))))
					b.Show(
						"add the bound on the fresh term to the bound on T",
						ByArith(triangle, splitG, parts[3], parts[0]))
				}))
			a.Show(
				"induct over the finite set, adding one term at a time",
				By(
					step,
					empty,
					finite,
					dominated,
					finite_set.FiniteInductFreshOn.At(
						a.TermAs[Set[Set[A]]]("λT:set(A). |sum(T, f)| ≤ sum(T, g)"),
						a.TermAs[Set[A]]("λx:A. |f(x)| ≤ g(x)"),
						S)))
		}),
})}

// IntSumWeightedBound — a finite weighted sum of integers bounded by B in
// absolute value is at most, in absolute value, the total absolute weight
// times B: each term is at most its absolute weight times B.
var IntSumWeightedBound = intSumWeightedBoundThm{family.Add(registry.ProofEntry{
	Name: "IntSumWeightedBound",
	Key:  "prop_6160a6884cd0a7bf",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀a z:(A → int). ∀B:int.",
		Hypotheses: []string{
			"finite(S)",
			"∀i:A. i ∈ S ⇒ |z(i)| ≤ B",
		},
		Conclusion: "|Σ_{i∈S} a(i) * z(i)| ≤ (Σ_{i∈S} |a(i)|) * B",
	},
		func(arg *Argument, S *Expr[Set[A]], a, z *Arrow[A, Int], B *Expr[Int], finite, bounded Fact) {
			termwise := arg.Have(
				"each weighted term is at most B times its absolute weight",
				"∀i:A. i ∈ S ⇒ |a(i) * z(i)| ≤ B * |a(i)|",
				Derive(func(b *Argument) {
					i := b.FixAs[A]("i")
					inS := b.Assume()
					product := b.Have(
						"the absolute value of a product is the product of the absolute values",
						"|a(i) * z(i)| = |a(i)| * |z(i)|",
						By(int_ring.AbsMul.At(a.Apply(i), z.Apply(i))))
					b.Show(
						"and |z(i)| is at most B",
						ByArith(inS, bounded.At(i), product))
				}))
			dominated := arg.Have(
				"so the weighted sum is dominated by the sum of B times the absolute weights",
				"|Σ_{i∈S} a(i) * z(i)| ≤ Σ_{i∈S} B * |a(i)|",
				By(
					termwise,
					finite,
					At(
						arg.Ctx().AtTypeVars(IntSumAbsDominated, TypeBinder.BindA[A]()),
						S,
						arg.TermAs[Fun[A, Int]]("λi:A. a(i) * z(i)"),
						arg.TermAs[Fun[A, Int]]("λi:A. B * |a(i)|"))))
			scaled := arg.Have(
				"B comes out of the sum of the absolute weights",
				"Σ_{i∈S} B * |a(i)| = B * Σ_{i∈S} |a(i)|",
				By(finite, int_sum.ScalarLeft.At(B, S, arg.TermAs[Fun[A, Int]]("λi:A. |a(i)|"))))
			arg.Show(
				"so the weighted sum is at most the total absolute weight times B",
				ByArith(scaled, dominated))
		}),
})}

// IntSumCompositionBound — composing a row a of total absolute weight at most M
// with a kernel R whose rows have total absolute weight at most K gives a row of
// total absolute weight at most M · K: each entry of the composite is dominated
// by Σ_i |a(i)| · |R(i, j)|, and summing over j first bounds each row of R by K.
var IntSumCompositionBound = intSumCompositionBoundThm{family.Add(registry.ProofEntry{
	Name: "IntSumCompositionBound",
	Key:  "prop_47c07165570020f",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀a:(A → int). ∀R:(A → B → int). ∀M K:int.",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"0 ≤ K",
			"Σ_{i∈S} |a(i)| ≤ M",
			"∀i:A. i ∈ S ⇒ Σ_{j∈T} |R(i, j)| ≤ K",
		},
		Conclusion: "Σ_{j∈T} |Σ_{i∈S} a(i) * R(i, j)| ≤ M * K",
	},
		func(
			arg *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			a *Arrow[A, Int],
			R *Arrow2[A, B, Int],
			M, K *Expr[Int],
			finiteS, finiteT, nonneg, rowWeight, kernelRows Fact,
		) {
			entries := arg.Have(
				"each entry of the composite is dominated by Σ_i |a(i)| · |R(i, j)|",
				"∀j:B. j ∈ T ⇒ |Σ_{i∈S} a(i) * R(i, j)| ≤ Σ_{i∈S} |a(i)| * |R(i, j)|",
				Derive(func(b *Argument) {
					j := b.FixAs[B]("j")
					b.Assume()
					termwise := b.Have(
						"the absolute value of a product is the product of the absolute values",
						"∀i:A. i ∈ S ⇒ |a(i) * R(i, j)| ≤ |a(i)| * |R(i, j)|",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							c.Assume()
							c.Show(
								"|a(i) · R(i, j)| is |a(i)| · |R(i, j)|",
								ByArith(int_ring.AbsMul.At(a.Apply(i), R.Apply(i, j))))
						}))
					b.Show(
						"so the entry is dominated termwise",
						By(
							termwise,
							finiteS,
							At(
								b.Ctx().AtTypeVars(IntSumAbsDominated, TypeBinder.BindA[A]()),
								S,
								b.TermAs[Fun[A, Int]]("λi:A. a(i) * R(i, j)"),
								b.TermAs[Fun[A, Int]]("λi:A. |a(i)| * |R(i, j)|"))))
				}))
			entriesAbs := arg.Have(
				"the absolute values of the entries obey the same bounds",
				"∀j:B. j ∈ T ⇒ ||Σ_{i∈S} a(i) * R(i, j)|| ≤ Σ_{i∈S} |a(i)| * |R(i, j)|",
				Derive(func(b *Argument) {
					j := b.FixAs[B]("j")
					inT := b.Assume()
					b.Show(
						"an absolute value is its own absolute value",
						ByArith(entries.At(j), inT))
				}))
			composite := arg.Have(
				"summing over j, the composite row is dominated by the double sum",
				"|Σ_{j∈T} |Σ_{i∈S} a(i) * R(i, j)|| ≤ Σ_{j∈T} Σ_{i∈S} |a(i)| * |R(i, j)|",
				By(
					entriesAbs,
					finiteT,
					At(
						arg.Ctx().AtTypeVars(IntSumAbsDominated, TypeBinder.BindA[B]()),
						T,
						arg.TermAs[Fun[B, Int]]("λj:B. |Σ_{i∈S} a(i) * R(i, j)|"),
						arg.TermAs[Fun[B, Int]]("λj:B. Σ_{i∈S} |a(i)| * |R(i, j)|"))))
			swapped := arg.Have(
				"the double sum may be taken over j first",
				"Σ_{j∈T} (Σ_{i∈S} |a(i)| * |R(i, j)|) = Σ_{i∈S} Σ_{j∈T} |a(i)| * |R(i, j)|",
				By(
					finiteS,
					finiteT,
					int_sum.Swap.At(S, T, arg.TermAs[Fun2[A, B, Int]]("λi:A. λj:B. |a(i)| * |R(i, j)|"))))
			rows := arg.Have(
				"for each i the inner sum over j is at most K · |a(i)|",
				"∀i:A. i ∈ S ⇒ |Σ_{j∈T} |a(i)| * |R(i, j)|| ≤ K * |a(i)|",
				Derive(func(b *Argument) {
					b.FixAs[A]("i")
					inS := b.Assume()
					rowAbs := b.Have(
						"the row sum of absolute values is its own absolute value",
						"|Σ_{j∈T} |R(i, j)|| ≤ Σ_{j∈T} |R(i, j)|",
						Derive(func(c *Argument) {
							absAbs := c.Have(
								"an absolute value is its own absolute value",
								"∀j:B. j ∈ T ⇒ ||R(i, j)|| ≤ |R(i, j)|",
								Derive(func(d *Argument) {
									d.FixAs[B]("j")
									d.Assume()
									d.Show(
										"||R(i, j)|| is |R(i, j)|",
										ByArith())
								}))
							c.Show(
								"so the row sum is dominated by itself",
								By(
									absAbs,
									finiteT,
									At(
										c.Ctx().AtTypeVars(IntSumAbsDominated, TypeBinder.BindA[B]()),
										T,
										c.TermAs[Fun[B, Int]]("λj:B. |R(i, j)|"),
										c.TermAs[Fun[B, Int]]("λj:B. |R(i, j)|"))))
						}))
					factored := b.Have(
						"|a(i)| comes out of the row sum",
						"Σ_{j∈T} |a(i)| * |R(i, j)| = |a(i)| * Σ_{j∈T} |R(i, j)|",
						By(
							finiteT,
							int_sum.ScalarLeft.At(
								b.TermAs[Int]("|a(i)|"),
								T,
								b.TermAs[Fun[B, Int]]("λj:B. |R(i, j)|"))))
					factoredAbs := b.Have(
						"so its absolute value is |a(i)| times that of the row sum",
						"|Σ_{j∈T} |a(i)| * |R(i, j)|| = |a(i)| * |Σ_{j∈T} |R(i, j)||",
						ByArith(factored, int_ring.AbsMul.At(b.TermAs[Int]("|a(i)|"), b.TermAs[Int]("Σ_{j∈T} |R(i, j)|"))))
					rowBound := b.Have(
						"the row of R at i has total absolute weight at most K",
						"Σ_{j∈T} |R(i, j)| ≤ K",
						By(inS, kernelRows))
					b.Show(
						"multiply the row bound by |a(i)|",
						ByArith(factoredAbs, rowAbs, rowBound))
				}))
			outer := arg.Have(
				"summing over i, the double sum is dominated by K times the absolute weights",
				"|Σ_{i∈S} Σ_{j∈T} |a(i)| * |R(i, j)|| ≤ Σ_{i∈S} K * |a(i)|",
				By(
					rows,
					finiteS,
					At(
						arg.Ctx().AtTypeVars(IntSumAbsDominated, TypeBinder.BindA[A]()),
						S,
						arg.TermAs[Fun[A, Int]]("λi:A. Σ_{j∈T} |a(i)| * |R(i, j)|"),
						arg.TermAs[Fun[A, Int]]("λi:A. K * |a(i)|"))))
			scaled := arg.Have(
				"K comes out of the sum of the absolute weights",
				"Σ_{i∈S} K * |a(i)| = K * Σ_{i∈S} |a(i)|",
				By(finiteS, int_sum.ScalarLeft.At(K, S, arg.TermAs[Fun[A, Int]]("λi:A. |a(i)|"))))
			arg.Show(
				"chain the bounds and use the total weight M of the row",
				ByArith(outer, scaled, swapped, composite, nonneg, rowWeight))
		}),
})}

// IntSumRowColumnExchange — applying a kernel R to a column z and then pairing
// with a row a is pairing the composite row a · R with z: the two sums exchange.
var IntSumRowColumnExchange = intSumRowColumnExchangeThm{family.Add(registry.ProofEntry{
	Name: "IntSumRowColumnExchange",
	Key:  "prop_877ad56ef1222e51",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀T:set(B). ∀a:(A → int). ∀z:(B → int). ∀R:(A → B → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
		},
		Conclusion: "Σ_{i∈S} a(i) * (Σ_{j∈T} R(i, j) * z(j)) = Σ_{j∈T} (Σ_{i∈S} a(i) * R(i, j)) * z(j)",
	},
		func(
			arg *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			a *Arrow[A, Int],
			z *Arrow[B, Int],
			R *Arrow2[A, B, Int],
			finiteS, finiteT Fact,
		) {
			exchanged := arg.Have(
				"the sums over i and j exchange",
				"Σ_{i∈S} a(i) * (Σ_{j∈T} z(j) * R(i, j)) = Σ_{j∈T} z(j) * Σ_{i∈S} a(i) * R(i, j)",
				By(finiteS, finiteT, int_sum.Exchange.At(S, T, a, z, R)))
			arg.Show(
				"the remaining products only commute",
				ByArith(exchanged))
		}),
})}

// IntSumNestingReversed — three nested weighted sums may be taken in the
// reverse order: the outer two exchange with the innermost, and then with each
// other.
var IntSumNestingReversed = intSumNestingReversedThm{family.Add(registry.ProofEntry{
	Name: "IntSumNestingReversed",
	Key:  "prop_55a10ce0b4cc399e",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). " +
			"∀T:set(B). " +
			"∀U:set(C). " +
			"∀a:(A → int). " +
			"∀L:(B → int). " +
			"∀R:(C → int). " +
			"∀F:(A → B → C → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"finite(U)",
		},
		Conclusion: "Σ_{i∈S} a(i) * (Σ_{j∈T} L(j) * Σ_{k∈U} R(k) * F(i, j, k)) = " +
			"Σ_{k∈U} R(k) * Σ_{j∈T} L(j) * Σ_{i∈S} a(i) * F(i, j, k)",
	},
		func(
			arg *Argument,
			S *Expr[Set[A]],
			T *Expr[Set[B]],
			U *Expr[Set[C]],
			a *Arrow[A, Int],
			L *Arrow[B, Int],
			R *Arrow[C, Int],
			F *Expr[Fun3[A, B, C, Int]],
			finiteS, finiteT, finiteU Fact,
		) {
			innermostOut := arg.Have(
				"the sum over k comes outermost",
				"Σ_{i∈S} a(i) * (Σ_{j∈T} L(j) * Σ_{k∈U} R(k) * F(i, j, k)) = "+
					"Σ_{k∈U} R(k) * Σ_{i∈S} Σ_{j∈T} a(i) * L(j) * F(i, j, k)",
				By(finiteS, finiteT, finiteU, int_sum.ExchangeThree.At(S, T, U, a, L, R, F)))
			inner := arg.Have(
				"for each k the sums over i and j exchange",
				Statement{
					Binders: "∀k:C.",
					Hypotheses: []string{
						"k ∈ U",
					},
					Conclusion: "R(k) * (Σ_{i∈S} Σ_{j∈T} a(i) * L(j) * F(i, j, k)) = " +
						"R(k) * Σ_{j∈T} L(j) * Σ_{i∈S} a(i) * F(i, j, k)",
				},
				Derive(func(b *Argument) {
					b.FixAs[C]("k")
					b.Assume()
					exchanged := b.Have(
						"the weighted sums over i and j exchange",
						"Σ_{i∈S} a(i) * (Σ_{j∈T} L(j) * F(i, j, k)) = Σ_{j∈T} L(j) * Σ_{i∈S} a(i) * F(i, j, k)",
						By(
							finiteS,
							finiteT,
							int_sum.Exchange.At(S, T, a, L, b.TermAs[Fun2[A, B, Int]]("λi:A. λj:B. F(i, j, k)"))))
					weights := b.Have(
						"a(i) comes out of each inner sum over j",
						"∀i:A. i ∈ S ⇒ Σ_{j∈T} a(i) * L(j) * F(i, j, k) = a(i) * Σ_{j∈T} L(j) * F(i, j, k)",
						Derive(func(c *Argument) {
							i := c.FixAs[A]("i")
							c.Assume()
							c.Show(
								"a(i) is a common factor",
								ByArith(
									finiteT,
									int_sum.ScalarLeft.At(
										a.Apply(i),
										T,
										c.TermAs[Fun[B, Int]]("λj:B. L(j) * F(i, j, k)"))))
						}))
					regrouped := b.Have(
						"so the double sum is the weighted sum over i",
						"Σ_{i∈S} (Σ_{j∈T} a(i) * L(j) * F(i, j, k)) = Σ_{i∈S} a(i) * Σ_{j∈T} L(j) * F(i, j, k)",
						By(
							weights,
							int_sum.Congruence.At(
								S,
								b.TermAs[Fun[A, Int]]("λi:A. Σ_{j∈T} a(i) * L(j) * F(i, j, k)"),
								b.TermAs[Fun[A, Int]]("λi:A. a(i) * Σ_{j∈T} L(j) * F(i, j, k)"))))
					b.Show(
						"multiply by R(k)",
						By(exchanged, regrouped))
				}))
			reordered := arg.Have(
				"summing over k keeps the equality of the terms",
				"Σ_{k∈U} R(k) * (Σ_{i∈S} Σ_{j∈T} a(i) * L(j) * F(i, j, k)) = "+
					"Σ_{k∈U} R(k) * Σ_{j∈T} L(j) * Σ_{i∈S} a(i) * F(i, j, k)",
				By(
					inner,
					int_sum.Congruence.At(
						U,
						arg.TermAs[Fun[C, Int]]("λk:C. R(k) * Σ_{i∈S} Σ_{j∈T} a(i) * L(j) * F(i, j, k)"),
						arg.TermAs[Fun[C, Int]]("λk:C. R(k) * Σ_{j∈T} L(j) * Σ_{i∈S} a(i) * F(i, j, k)"))))
			arg.Show(
				"chain the two rearrangements",
				By(reordered, innermostOut))
		}),
})}

// IntProductPivotSplit — the product over a pivot added to two disjoint finite
// sets is the pivot's factor times the products over the two sets.
var IntProductPivotSplit = intProductPivotSplitThm{family.Add(registry.ProofEntry{
	Name: "IntProductPivotSplit",
	Key:  "prop_f6e6ea164cd7e57d",
	Build: family.Theorem(Statement{
		Binders: "∀S T:set(A). ∀a:A. ∀f:(A → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"disjoint(S, T)",
			"a ∉ S ∪ T",
		},
		Conclusion: "product(insert(a, S ∪ T), f) = f(a) * product(S, f) * product(T, f)",
	},
		func(
			arg *Argument,
			S, T *Expr[Set[A]],
			a *Expr[A],
			f *Arrow[A, Int],
			finiteS, finiteT, disjointST, fresh Fact,
		) {
			union := arg.Have(
				"the product over the disjoint union is the product of the two products",
				"product(S ∪ T, f) = product(S, f) * product(T, f)",
				By(
					Normalized,
					finiteS,
					finiteT,
					disjointST,
					int_product.IntProductDef,
					int_ring.MonoidalMul,
					monoidal.Union.At(arg.TermAs[Op[Int]]("int_mul"), S, T, f)))
			finiteUnion := arg.Have(
				"the union of the two sets is finite",
				"finite(S ∪ T)",
				By(finiteS, finiteT, finite_set.FiniteUnionImp.At(S, T)))
			pivot := arg.Have(
				"the fresh pivot contributes its own factor",
				"product(insert(a, S ∪ T), f) = f(a) * product(S ∪ T, f)",
				By(fresh, finiteUnion, int_product.IntProductClauses))
			arg.Show(
				"regroup the three factors",
				By(
					pivot,
					union,
					int_ring.MulAssoc.At(
						f.Apply(a), arg.TermAs[Int]("product(S, f)"), arg.TermAs[Int]("product(T, f)"))))
		}),
})}

// RowKernelProductBound — a kernel K on the labels below 2^h whose rows have
// absolute sum at most 2^A, composed with a kernel R whose rows have absolute sum
// at most 2^B, has rows of absolute sum at most 2^(A + B): composing a row of K
// with the rows of R multiplies the two bounds.
var RowKernelProductBound = rowKernelProductBoundThm{family.Add(registry.ProofEntry{
	Name: "RowKernelProductBound",
	Key:  "prop_9cec65ee1cbb8137",
	Build: family.Theorem(Statement{
		Binders: "∀h A B:num. ∀K R:(num → num → int). ∀z:num.",
		Hypotheses: []string{
			"∀y:num. y < 2 ^ h ⇒ Σ_{j<2 ^ h} |K(y, j)| ≤ 2 ^ A",
			"∀y:num. y < 2 ^ h ⇒ Σ_{j<2 ^ h} |R(y, j)| ≤ 2 ^ B",
			"z < 2 ^ h",
		},
		Conclusion: "Σ_{j<2 ^ h} |Σ_{i<2 ^ h} K(z, i) * R(i, j)| ≤ 2 ^ (A + B)",
	},
		func(
			a *Argument,
			h, A, B *Expr[Nat],
			K, R *Arrow2[Nat, Nat, Int],
			kRows, rRows Fact,
			z *Expr[Nat],
			label Fact,
		) {
			labels := a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}")
			finiteAndNonnegative := a.Have(
				"the labels are finitely many, and 2^B is nonnegative",
				"finite({i:num | i < 2 ^ h}) ∧ int_of_num(0) ≤ 2 ^ B",
				ByArith(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ h"))))
			composite := a.Have(
				"composing the row of K at z with the rows of R multiplies their bounds",
				"Σ_{j<2 ^ h} |Σ_{i<2 ^ h} K(z, i) * R(i, j)| ≤ &(2 ^ A) * 2 ^ B",
				By(
					label,
					finiteAndNonnegative,
					kRows,
					rRows,
					IntSumCompositionBound.At(
						labels,
						labels,
						a.TermAs[Fun[Nat, Int]]("λi:num. K(z, i)"),
						R,
						a.TermAs[Int]("2 ^ A"),
						a.TermAs[Int]("2 ^ B"))))
			powers := a.Have(
				"2^(A + B) is 2^A times 2^B",
				"2 ^ (A + B) = 2 ^ A * 2 ^ B",
				By(nat_arith.PowAdd))
			a.Show(
				"so the row of the composite at z has absolute sum at most 2^(A + B)",
				ByArith(powers, composite))
		}),
})}

// RowKernelProductApply — applying the composite of two kernels on the labels
// below 2^h to a column T is applying the second kernel to T and then the first:
// the row of K at z paired with R · T is the composite row paired with T.
var RowKernelProductApply = rowKernelProductApplyThm{family.Add(registry.ProofEntry{
	Name: "RowKernelProductApply",
	Key:  "prop_5cca038c85c38377",
	Build: family.Theorem(Statement{
		Binders: "∀h z:num. ∀K R:(num → num → int). ∀U T:(num → int).",
		Hypotheses: []string{
			"∀j:num. j < 2 ^ h ⇒ U(j) = Σ_{i<2 ^ h} R(j, i) * T(i)",
		},
		Conclusion: "Σ_{j<2 ^ h} K(z, j) * U(j) = Σ_{j<2 ^ h} (Σ_{i<2 ^ h} K(z, i) * R(i, j)) * T(j)",
	},
		func(
			a *Argument,
			h, z *Expr[Nat],
			K, R *Arrow2[Nat, Nat, Int],
			U, T *Arrow[Nat, Int],
			applied Fact,
		) {
			labels := a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}")
			termwise := a.Have(
				"each term K(z, j) · U(j) is K(z, j) times R applied to T at j",
				"∀j:num. j < 2 ^ h ⇒ K(z, j) * U(j) = K(z, j) * Σ_{i<2 ^ h} R(j, i) * T(i)",
				Derive(func(sub *Argument) {
					j := sub.FixAs[Nat]("j")
					label := sub.Assume()
					sub.Show(
						"U(j) is R applied to T at j",
						By(label, applied.At(j)))
				}))
			substituted := a.Have(
				"so the row of K at z pairs with R applied to T",
				"Σ_{j<2 ^ h} K(z, j) * U(j) = Σ_{j<2 ^ h} K(z, j) * Σ_{i<2 ^ h} R(j, i) * T(i)",
				BySets(
					termwise,
					int_sum.Congruence.At(
						labels,
						a.TermAs[Fun[Nat, Int]]("λj:num. K(z, j) * U(j)"),
						a.TermAs[Fun[Nat, Int]]("λj:num. K(z, j) * Σ_{i<2 ^ h} R(j, i) * T(i)"))))
			exchanged := a.Have(
				"pairing the row of K with R applied to T is pairing the composite row with T",
				"Σ_{j<2 ^ h} K(z, j) * (Σ_{i<2 ^ h} R(j, i) * T(i)) = "+
					"Σ_{j<2 ^ h} (Σ_{i<2 ^ h} K(z, i) * R(i, j)) * T(j)",
				By(
					IntSumRowColumnExchange.At(labels, labels, a.TermAs[Fun[Nat, Int]]("λi:num. K(z, i)"), T, R),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ h"))))
			a.Show(
				"chain the two equations",
				By(substituted, exchanged))
		}),
})}

// RowKernelApply — a kernel K on the labels below 2^h whose rows have absolute
// sum at most 2^A, applied to a column T bounded by 2^B, gives a column bounded
// by 2^(A + B): each entry is at most the absolute weight of its row times 2^B.
var RowKernelApply = rowKernelApplyThm{family.Add(registry.ProofEntry{
	Name: "RowKernelApply",
	Key:  "prop_41a4bd3e5a90d3e4",
	Build: family.Theorem(Statement{
		Binders: "∀h A B:num. ∀K:(num → num → int). ∀T:(num → int). ∀z:num.",
		Hypotheses: []string{
			"∀y:num. y < 2 ^ h ⇒ Σ_{j<2 ^ h} |K(y, j)| ≤ 2 ^ A",
			"∀i:num. i < 2 ^ h ⇒ |T(i)| ≤ 2 ^ B",
			"z < 2 ^ h",
		},
		Conclusion: "|Σ_{i<2 ^ h} K(z, i) * T(i)| ≤ 2 ^ (A + B)",
	},
		func(
			a *Argument,
			h, A, B *Expr[Nat],
			K *Arrow2[Nat, Nat, Int],
			T *Arrow[Nat, Int],
			rows, column Fact,
			z *Expr[Nat],
			label Fact,
		) {
			finiteLabels := a.Have(
				"the labels are finitely many",
				"finite({i:num | i < 2 ^ h})",
				By(num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ h"))))
			weighted := a.Have(
				"the entry at z is at most the absolute weight of the row of K at z times 2^B",
				"|Σ_{i<2 ^ h} K(z, i) * T(i)| ≤ (Σ_{i<2 ^ h} |K(z, i)|) * 2 ^ B",
				By(
					finiteLabels,
					column,
					IntSumWeightedBound.At(
						a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]]("λi:num. K(z, i)"),
						T,
						a.TermAs[Int]("2 ^ B"))))
			row := a.Have(
				"the row of K at z has absolute weight at most 2^A",
				"Σ_{i<2 ^ h} |K(z, i)| ≤ 2 ^ A",
				By(label, rows))
			powers := a.Have(
				"2^(A + B) is 2^A times 2^B",
				"2 ^ (A + B) = 2 ^ A * 2 ^ B",
				By(nat_arith.PowAdd))
			nonnegative := a.Have(
				"2^B is nonnegative",
				"int_of_num(0) ≤ 2 ^ B",
				ByArith())
			a.Show(
				"so the entry at z is at most 2^(A + B)",
				ByArith(powers, weighted, row, nonnegative))
		}),
})}

// RowKernelIdentityBound — the identity kernel on the labels below 2^h has rows
// of absolute sum one: the row at a label z has the single entry one, at z.
var RowKernelIdentityBound = rowKernelIdentityBoundThm{family.Add(registry.ProofEntry{
	Name: "RowKernelIdentityBound",
	Key:  "prop_e73df1da5a9e0768",
	Build: family.Theorem(Statement{
		Binders: "∀h z:num.",
		Hypotheses: []string{
			"z < 2 ^ h",
		},
		Conclusion: "Σ_{j<2 ^ h} |COND(j = z, int_of_num(1), 0)| ≤ 2 ^ 0",
	},
		func(a *Argument, h, z *Expr[Nat], label Fact) {
			delta := a.Have(
				"the row at z sums to one",
				"Σ_{j<2 ^ h} COND(j = z, int_of_num(1), 0) = 1",
				BySets(label, int_sum.Delta))
			entries := a.Have(
				"its entries are nonnegative",
				"∀j:num. j < 2 ^ h ⇒ |COND(j = z, int_of_num(1), 0)| = COND(j = z, int_of_num(1), 0)",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("j")
					sub.Assume()
					sub.Cases(sub.TermAs[Bool]("j = z"))
					sub.When(
						"at z the entry is one",
						func(branch *Argument, atZ Fact) {
							branch.Show(
								"one is its own absolute value",
								ByArith(atZ))
						})
					sub.Otherwise(
						"elsewhere it is zero",
						func(branch *Argument, offZ Fact) {
							branch.Show(
								"zero is its own absolute value",
								ByArith(offZ))
						})
				}))
			absolute := a.Have(
				"so its absolute sum is its sum",
				"Σ_{j<2 ^ h} |COND(j = z, int_of_num(1), 0)| = Σ_{j<2 ^ h} COND(j = z, int_of_num(1), 0)",
				BySets(
					entries,
					int_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]]("λj:num. |COND(j = z, int_of_num(1), 0)|"),
						a.TermAs[Fun[Nat, Int]]("λj:num. COND(j = z, int_of_num(1), 0)"))))
			a.Show(
				"which is one",
				ByArith(absolute, delta))
		}),
})}

// RowKernelIdentityApply — applying the identity kernel on the labels below 2^h
// to a column T reads T: at a label z only the term at z survives.
var RowKernelIdentityApply = rowKernelIdentityApplyThm{family.Add(registry.ProofEntry{
	Name: "RowKernelIdentityApply",
	Key:  "prop_9e27a886d3e04be8",
	Build: family.Theorem(Statement{
		Binders: "∀h z:num. ∀T:(num → int).",
		Hypotheses: []string{
			"z < 2 ^ h",
		},
		Conclusion: "Σ_{j<2 ^ h} COND(j = z, int_of_num(1), 0) * T(j) = T(z)",
	},
		func(a *Argument, h, z *Expr[Nat], T *Arrow[Nat, Int], label Fact) {
			delta := a.Have(
				"the sum of T over the single label z is T(z)",
				"Σ_{j<2 ^ h} COND(j = z, T(j), 0) = T(z)",
				BySets(label, int_sum.Delta))
			terms := a.Have(
				"each term is T(j) at z and zero elsewhere",
				"∀j:num. j < 2 ^ h ⇒ COND(j = z, int_of_num(1), 0) * T(j) = COND(j = z, T(j), 0)",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("j")
					sub.Assume()
					sub.Cases(sub.TermAs[Bool]("j = z"))
					sub.When(
						"at z the term is T(z)",
						func(branch *Argument, atZ Fact) {
							branch.Show(
								"one times T(z) is T(z)",
								ByArith(atZ))
						})
					sub.Otherwise(
						"elsewhere it is zero",
						func(branch *Argument, offZ Fact) {
							branch.Show(
								"zero times T(j) is zero",
								ByArith(offZ))
						})
				}))
			collapsed := a.Have(
				"so the sum collapses to the term at z",
				"Σ_{j<2 ^ h} COND(j = z, int_of_num(1), 0) * T(j) = Σ_{j<2 ^ h} COND(j = z, T(j), 0)",
				BySets(
					terms,
					int_sum.Congruence.At(
						a.TermAs[Set[Nat]]("{j:num | j < 2 ^ h}"),
						a.TermAs[Fun[Nat, Int]]("λj:num. COND(j = z, int_of_num(1), 0) * T(j)"),
						a.TermAs[Fun[Nat, Int]]("λj:num. COND(j = z, T(j), 0)"))))
			a.Show(
				"which is T(z)",
				ByArith(collapsed, delta))
		}),
})}

// IntSumDyadicBound — 2^m integers each at most 2^h in absolute value have a sum,
// and a sum of absolute values, at most 2^(m + h): each is dominated by the sum
// of 2^m copies of 2^h.
var IntSumDyadicBound = intSumDyadicBoundThm{family.Add(registry.ProofEntry{
	Name: "IntSumDyadicBound",
	Key:  "prop_c511a6b855c05a38",
	Build: family.Theorem(Statement{
		Binders: "∀m h:num. ∀f:(num → int).",
		Hypotheses: []string{
			"∀i:num. i < 2 ^ m ⇒ |f(i)| ≤ 2 ^ h",
		},
		Conclusion: "|Σ_{i<2 ^ m} f(i)| ≤ 2 ^ (m + h) ∧ Σ_{i<2 ^ m} |f(i)| ≤ 2 ^ (m + h)",
	},
		func(a *Argument, m, h *Expr[Nat], f *Arrow[Nat, Int], bounded Fact) {
			labels := a.TermAs[Set[Nat]]("{i:num | i < 2 ^ m}")
			power := a.TermAs[Fun[Nat, Int]]("λi:num. 2 ^ h")
			finite := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ m"))
			cast := a.Have(
				"the sum of 2^m copies of 2^h is the natural sum, cast",
				"Σ_{i<2 ^ m} int_of_num(2 ^ h) = &(Σ_{i<2 ^ m} 2 ^ h)",
				By(finite, int_sum.IntOfNatSum.At(labels, a.TermAs[Fun[Nat, Nat]]("λi:num. 2 ^ h"))))
			count := a.Have(
				"which counts 2^m copies of 2^h",
				"Σ_{i<2 ^ m} 2 ^ h = 2 ^ m * 2 ^ h",
				By(
					finite,
					nat_sum.SumConst.At(labels, a.TermAs[Nat]("2 ^ h")),
					num_segment.CardBelowStrict.At(a.TermAs[Nat]("2 ^ m"))))
			total := a.Have(
				"so the copies sum to 2^(m + h)",
				"Σ_{i<2 ^ m} int_of_num(2 ^ h) = 2 ^ (m + h)",
				By(cast, count, nat_arith.PowAdd.At(a.TermAs[Nat]("2"), m, h)))
			signed := a.Have(
				"the sum of f is dominated by the sum of the copies",
				"|Σ_{i<2 ^ m} f(i)| ≤ Σ_{i<2 ^ m} 2 ^ h",
				By(finite, bounded, IntSumAbsDominated.At(labels, f, power)))
			absBounded := a.Have(
				"each |f(i)| is its own absolute value, at most 2^h",
				"∀i:num. i ∈ {i:num | i < 2 ^ m} ⇒ ||f(i)|| ≤ 2 ^ h",
				By(Normalized, bounded, int_ring.AbsIdempotent))
			absolute := a.Have(
				"so is the sum of the absolute values of f",
				"|Σ_{i<2 ^ m} |f(i)|| ≤ Σ_{i<2 ^ m} 2 ^ h",
				By(
					finite,
					absBounded,
					IntSumAbsDominated.At(labels, a.TermAs[Fun[Nat, Int]]("λi:num. |f(i)|"), power)))
			a.Show(
				"both are at most 2^(m + h)",
				SplitConj(
					Case(
						"the sum of f",
						By(signed, total)),
					Case(
						"the sum of the absolute values, a nonnegative number",
						ByArith(absolute, total, int_ring.AbsDominates.At(a.TermAs[Int]("Σ_{i<2 ^ m} |f(i)|"))))))
		}),
})}

// IntProductDyadicBound — integers at most 2^a and 2^b in absolute value have a
// product at most 2^(a + b) in absolute value.
var IntProductDyadicBound = intProductDyadicBoundThm{family.Add(registry.ProofEntry{
	Name: "IntProductDyadicBound",
	Key:  "prop_d825384e2259874c",
	Build: family.Theorem(Statement{
		Binders: "∀a b:num. ∀x y:int.",
		Hypotheses: []string{
			"|x| ≤ 2 ^ a",
			"|y| ≤ 2 ^ b",
		},
		Conclusion: "|x * y| ≤ 2 ^ (a + b)",
	},
		func(arg *Argument, a, b *Expr[Nat], x, y *Expr[Int], boundX, boundY Fact) {
			split := arg.Have(
				"2^(a + b) is 2^a · 2^b",
				"int_of_num(2 ^ (a + b)) = &(2 ^ a) * 2 ^ b",
				By(nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), a, b), int_embed.OfNumMul))
			arg.Show(
				"and |x · y| is |x| · |y|",
				ByArith(
					split,
					boundX,
					boundY,
					int_ring.AbsMul.At(x, y),
					int_ring.AbsNonneg.At(x),
					int_ring.AbsNonneg.At(y)))
		}),
})}

// IntTripleProductBound — integers at most 2^a, 2^b and 2^c in absolute value
// have a product at most 2^(a + b + c) in absolute value: bound the product of
// the first two, then multiply by the third.
var IntTripleProductBound = intTripleProductBoundThm{family.Add(registry.ProofEntry{
	Name: "IntTripleProductBound",
	Key:  "prop_8773d022ab3e1d94",
	Build: family.Theorem(Statement{
		Binders: "∀a b c:num. ∀x y z:int.",
		Hypotheses: []string{
			"|x| ≤ 2 ^ a",
			"|y| ≤ 2 ^ b",
			"|z| ≤ 2 ^ c",
		},
		Conclusion: "|x * y * z| ≤ 2 ^ (a + b + c)",
	},
		func(arg *Argument, a, b, c *Expr[Nat], x, y, z *Expr[Int], boundX, boundY, boundZ Fact) {
			pair := arg.Have(
				"|x · y| ≤ 2^(a + b)",
				"|x * y| ≤ 2 ^ (a + b)",
				By(boundX, boundY, At(IntProductDyadicBound, a, b, x, y)))
			arg.Show(
				"and so |x · y · z| ≤ 2^(a + b + c)",
				By(
					pair,
					boundZ,
					At(IntProductDyadicBound, arg.TermAs[Nat]("a + b"), c, arg.TermAs[Int]("x * y"), z)))
		}),
})}

// PacketKernelFold — 2^m packets v, each with a coefficient C(v) at most 2^A in
// absolute value and labels p(v), q(v) below 2^h, make a kernel on the labels
// whose entries are at most 2^(m + A) in absolute value and which folds U and V
// to the sum of C weighted by U after p and V after q.
var PacketKernelFold = packetKernelFoldThm{family.Add(registry.ProofEntry{
	Name: "PacketKernelFold",
	Key:  "prop_5769bfa7c60ae83a",
	Build: family.Theorem(Statement{
		Binders: "∀m h A:num. ∀p q:(num → num). ∀C U V:(num → int).",
		Hypotheses: []string{
			"∀v:num. v < 2 ^ m ⇒ |C(v)| ≤ 2 ^ A ∧ p(v) < 2 ^ h ∧ q(v) < 2 ^ h",
		},
		Conclusion: "(∀k j:num. " +
			"    |Σ_{v<2 ^ m} COND(j = q(v), COND(k = p(v), C(v), 0), 0)| ≤ 2 ^ (m + A)) ∧ " +
			"Σ_{i<2 ^ h} U(i) * " +
			"(Σ_{j<2 ^ h} V(j) * Σ_{v<2 ^ m} COND(j = q(v), COND(i = p(v), C(v), 0), 0)) = " +
			"Σ_{v<2 ^ m} C(v) * U(p(v)) * V(q(v))",
	},
		func(
			a *Argument,
			m, h, A *Expr[Nat],
			p, q *Arrow[Nat, Nat],
			C, U, V *Arrow[Nat, Int],
			packets Fact,
		) {
			a.Show(
				"the kernel's entries are bounded, and it folds U and V",
				SplitConj(
					Case(
						"each entry sums the coefficients of the packets labelled (k, j), at most 2^m of them",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("k")
							b.FixAs[Nat]("j")
							terms := b.Have(
								"each packet adds its coefficient or zero",
								"∀v:num. v < 2 ^ m ⇒ |COND(j = q(v), COND(k = p(v), C(v), 0), 0)| ≤ 2 ^ A",
								Derive(func(c *Argument) {
									v := c.FixAs[Nat]("v")
									packet := c.Assume()
									onRow := c.Assuming(
										c.TermAs[Bool]("j = q(v)"),
										"a packet off the row j adds zero",
										Given(func(side *Argument, off Fact) {
											side.Show(
												"|0| ≤ 2^A",
												ByArith(off, int_ring.AbsOfZero))
										}))
									onColumn := c.Assuming(
										c.TermAs[Bool]("k = p(v)"),
										"a packet off the column k adds zero",
										Given(func(side *Argument, off Fact) {
											side.Show(
												"|0| ≤ 2^A",
												ByArith(onRow, off, int_ring.AbsOfZero))
										}))
									c.Show(
										"a packet labelled (k, j) adds C(v), at most 2^A",
										ByArith(onRow, onColumn, packet, packets.At(v)))
								}))
							b.Show(
								"2^m such terms sum to at most 2^(m + A)",
								By(
									terms,
									At(
										IntSumDyadicBound,
										m,
										A,
										b.TermAs[Fun[Nat, Int]]("λv:num. COND(j = q(v), COND(k = p(v), C(v), 0), 0)"))))
						})),
					Case(
						"folding U and V against the fibres of the packets along p and q",
						By(
							packets,
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ m")),
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 ^ h")),
							At(
								a.Ctx().AtTypeVars(IntSumFibreFoldPair, TypeBinder.BindD[Nat]()),
								a.TermAs[Set[Nat]]("{v:num | v < 2 ^ m}"),
								a.TermAs[Set[Nat]]("{i:num | i < 2 ^ h}"),
								p,
								q,
								C,
								U,
								V)))))
		}),
})}

// InjectivePacketRowFold — 2^m packets v, each with a coefficient C(v) at most
// 2^A and a weight V(q(v)) at most 2^D in absolute value, placed one-to-one at
// labels p(v) below 2^h, make a row of total absolute weight at most
// 2^(m + A + D) which folds U to the sum of C weighted by U after p and V after
// q: each label holds at most one packet.
var InjectivePacketRowFold = injectivePacketRowFoldThm{family.Add(registry.ProofEntry{
	Name: "InjectivePacketRowFold",
	Key:  "prop_12fce87dc08cd027",
	Build: family.Theorem(Statement{
		Binders: "∀m h A D:num. ∀p q:(num → num). ∀C U V:(num → int).",
		Hypotheses: []string{
			"∀v:num. v < 2 ^ m ⇒ |C(v)| ≤ 2 ^ A ∧ |V(q(v))| ≤ 2 ^ D ∧ p(v) < 2 ^ h",
			"injective_on({v:num | v < 2 ^ m}, p)",
		},
		Conclusion: "Σ_{i<2 ^ h} |Σ_{v<2 ^ m} COND(i = p(v), C(v) * V(q(v)), 0)| ≤ 2 ^ (m + A + D) ∧ " +
			"Σ_{i<2 ^ h} (Σ_{v<2 ^ m} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i) = " +
			"Σ_{v<2 ^ m} C(v) * U(p(v)) * V(q(v))",
	},
		func(
			arg *Argument,
			m, h, A, D *Expr[Nat],
			p, q *Arrow[Nat, Nat],
			C, U, V *Arrow[Nat, Int],
			packets, injective Fact,
		) {
			packetSet := arg.TermAs[Set[Nat]]("{v:num | v < 2 ^ m}")
			labels := arg.TermAs[Set[Nat]]("{i:num | i < 2 ^ h}")
			weighted := arg.TermAs[Fun[Nat, Int]]("λv:num. C(v) * V(q(v))")
			finitePackets := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("2 ^ m"))
			finiteLabels := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("2 ^ h"))
			into := arg.Have(
				"p places the packets at labels below 2^h",
				"∀v:num. v ∈ {v:num | v < 2 ^ m} ⇒ p(v) ∈ {i:num | i < 2 ^ h}",
				By(packets))
			transfer := arg.Have(
				"each label holds at most one packet, so the row's total absolute weight is that of the packets",
				"Σ_{i<2 ^ h} |Σ_{v<2 ^ m} COND(i = p(v), C(v) * V(q(v)), 0)| = Σ_{v<2 ^ m} |C(v) * V(q(v))|",
				By(
					finitePackets,
					finiteLabels,
					into,
					injective,
					At(
						arg.Ctx().AtTypeVars(IntSumInjectiveFibresAbs, TypeBinder.BindD[Nat]()),
						packetSet,
						labels,
						p,
						weighted)))
			terms := arg.Have(
				"each packet weighs at most 2^(A + D)",
				"∀v:num. v < 2 ^ m ⇒ |C(v) * V(q(v))| ≤ 2 ^ (A + D)",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					packet := b.Assume()
					b.Show(
						"|C(v)| ≤ 2^A and |V(q(v))| ≤ 2^D",
						By(packet, packets.At(v), At(IntProductDyadicBound, A, D, C.Apply(v), V.Apply(q.Apply(v)))))
				}))
			total := arg.Have(
				"so the 2^m packets weigh at most 2^(m + (A + D))",
				"Σ_{v<2 ^ m} |C(v) * V(q(v))| ≤ 2 ^ (m + (A + D))",
				By(terms, At(IntSumDyadicBound, m, arg.TermAs[Nat]("A + D"), weighted)))
			folded := arg.Have(
				"folding U against the fibres along p gives C weighted by V after q and U after p",
				"Σ_{i<2 ^ h} (Σ_{v<2 ^ m} COND(i = p(v), C(v) * V(q(v)), 0)) * U(i) = "+
					"Σ_{v<2 ^ m} C(v) * V(q(v)) * U(p(v))",
				By(
					finitePackets,
					finiteLabels,
					into,
					At(
						arg.Ctx().AtTypeVars(IntSumFibreFold, TypeBinder.BindD[Nat]()), packetSet, labels, p, weighted, U)))
			arg.Show(
				"the row is bounded and folds U",
				SplitConj(
					Case(
						"its total absolute weight is at most 2^(m + A + D)",
						ByArith(transfer, total)),
					Case(
						"its fold, the factors of each term reordered",
						ByArith(
							folded,
							int_sum.Congruence.At(
								packetSet,
								arg.TermAs[Fun[Nat, Int]]("λv:num. C(v) * V(q(v)) * U(p(v))"),
								arg.TermAs[Fun[Nat, Int]]("λv:num. C(v) * U(p(v)) * V(q(v))"))))))
		}),
})}

// IntervalRecurrenceBound — values Z on the intervals (a, b) up to N, at most 1
// on the intervals of length one and on the longer ones a sum over 2^M choices of
// a coefficient at most 2^A times the values on the two halves at a split point,
// are at most 2^((A + M)(b − a − 1)): by strong induction on the length, each
// split point taking one off the interior.
var IntervalRecurrenceBound = intervalRecurrenceBoundThm{family.Add(registry.ProofEntry{
	Name: "IntervalRecurrenceBound",
	Key:  "prop_76ae8d5d5804e339",
	Build: family.Theorem(Statement{
		Binders: "∀N A M:num. " +
			"∀Z:(prod(num, num) → num → int). " +
			"∀S:(prod(num, num) → num). " +
			"∀C:(prod(num, num) → num → num → int). " +
			"∀L R:(prod(num, num) → num → num → num). " +
			"∀a b j:num.",
		Hypotheses: []string{
			"∀u v k:num. u + 1 = v ∧ v ≤ N ⇒ |Z((u, v), k)| ≤ 1",
			"∀u v:num. u + 1 < v ∧ v ≤ N ⇒ u < S((u, v)) ∧ S((u, v)) < v",
			"∀u v k w:num. |C((u, v), k, w)| ≤ 2 ^ A",
			"∀u v k:num. " +
				"    u + 1 < v ∧ v ≤ N ⇒ " +
				"    Z((u, v), k) = " +
				"    Σ_{w<2 ^ M} C((u, v), k, w) * " +
				"    Z((u, S((u, v))), L((u, v), k, w)) * " +
				"    Z((S((u, v)), v), R((u, v), k, w))",
			"a < b",
			"b ≤ N",
		},
		Conclusion: "|Z((a, b), j)| ≤ 2 ^ ((A + M) * (b - a - 1))",
	},
		func(
			arg *Argument,
			N, A, M *Expr[Nat],
			Z *Arrow2[Prod[Nat, Nat], Nat, Int],
			S *Arrow[Prod[Nat, Nat], Nat],
			C *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Int]],
			L, R *Expr[Fun3[Prod[Nat, Nat], Nat, Nat, Nat]],
			unit, split, coefficients, recurrence Fact,
		) {
			arg.Show(
				"by strong induction on the length of (a, b)",
				ByInduction(IntervalLengthInduction,
					Case(
						"the bound holds on (a, b) once it holds on every shorter interval",
						Derive(func(d *Argument) {
							lo := d.FixAs[Nat]("a")
							hi := d.FixAs[Nat]("b")
							shorter := d.Assume()
							j := d.FixAs[Nat]("j")
							inRange := d.Assume()
							long := d.Unless(
								d.TermAs[Bool]("a + 1 = b"),
								"on an interval of length one the bound is 1 = 2^0",
								Given(func(side *Argument, adjacent Fact) {
									flat := side.Have(
										"the exponent is zero",
										"(A + M) * (b - a - 1) = 0",
										ByArith(adjacent))
									side.Show(
										"so the bound is 1",
										ByArith(unit.At(lo, hi, j), adjacent, inRange, flat))
								}))
							longer := d.Have(
								"so (a, b) is longer than one",
								"a + 1 < b ∧ b ≤ N",
								ByArith(long, inRange))
							splitPoint := d.TermAs[Nat]("S((a, b))")
							inside := d.Have(
								"its split point lies inside it",
								"a < S((a, b)) ∧ S((a, b)) < b",
								By(split.At(lo, hi), longer))
							leftBound := d.Have(
								"the shorter interval (a, S(a, b)) obeys the bound",
								"∀k:num. |Z((a, S((a, b))), k)| ≤ 2 ^ ((A + M) * (S((a, b)) - a - 1))",
								ByArith(shorter.At(lo, splitPoint), inside, longer))
							rightBound := d.Have(
								"and so does the shorter interval (S(a, b), b)",
								"∀k:num. |Z((S((a, b)), b), k)| ≤ 2 ^ ((A + M) * (b - S((a, b)) - 1))",
								ByArith(shorter.At(splitPoint, hi), inside, longer))
							recurrent := d.Have(
								"Z on (a, b) is the recurrence over the split",
								"Z((a, b), j) = "+
									"Σ_{w<2 ^ M} C((a, b), j, w) * "+
									"Z((a, S((a, b))), L((a, b), j, w)) * "+
									"Z((S((a, b)), b), R((a, b), j, w))",
								By(recurrence.At(lo, hi, j), longer))
							leftExponent := d.TermAs[Nat]("(A + M) * (S((a, b)) - a - 1)")
							rightExponent := d.TermAs[Nat]("(A + M) * (b - S((a, b)) - 1)")
							terms := d.Have(
								"each term is a coefficient times the values on the two halves",
								Statement{
									Binders: "∀w:num.",
									Hypotheses: []string{
										"w < 2 ^ M",
									},
									Conclusion: "|C((a, b), j, w) * " +
										"    Z((a, S((a, b))), L((a, b), j, w)) * " +
										"    Z((S((a, b)), b), R((a, b), j, w))| ≤ " +
										"2 ^ (A + (A + M) * (S((a, b)) - a - 1) + (A + M) * (b - S((a, b)) - 1))",
								},
								Derive(func(e *Argument) {
									e.FixAs[Nat]("w")
									e.Assume()
									e.Show(
										"bounded by 2^A and by the two shorter intervals",
										By(
											coefficients,
											leftBound,
											rightBound,
											At(
												IntTripleProductBound,
												A,
												leftExponent,
												rightExponent,
												e.TermAs[Int]("C((a, b), j, w)"),
												e.TermAs[Int]("Z((a, S((a, b))), L((a, b), j, w))"),
												e.TermAs[Int]("Z((S((a, b)), b), R((a, b), j, w))"))))
								}))
							sum := d.Have(
								"so the 2^M terms sum to at most 2^M times that bound",
								"|Σ_{w<2 ^ M} C((a, b), j, w) * "+
									"    Z((a, S((a, b))), L((a, b), j, w)) * "+
									"    Z((S((a, b)), b), R((a, b), j, w))| ≤ "+
									"2 ^ (M + A + (A + M) * (S((a, b)) - a - 1) + (A + M) * (b - S((a, b)) - 1))",
								ByArith(
									terms,
									At(
										IntSumDyadicBound,
										M,
										d.TermAs[Nat]("A + (A + M) * (S((a, b)) - a - 1) + (A + M) * (b - S((a, b)) - 1)"),
										d.TermAs[Fun[Nat, Int]](
											"λw:num. "+
												"    C((a, b), j, w) * Z((a, S((a, b))), L((a, b), j, w)) * Z((S((a, b)), b), R((a, b), j, w))"))))
							interior := d.Have(
								"the interior of (a, b) is the split point and the interiors of the halves",
								"b - a - 1 = 1 + (S((a, b)) - a - 1) + (b - S((a, b)) - 1)",
								ByArith(inside))
							exponent := d.Have(
								"so the exponents add up to (A + M)(b - a - 1)",
								"M + A + (A + M) * (S((a, b)) - a - 1) + (A + M) * (b - S((a, b)) - 1) = (A + M) * (b - a - 1)",
								ByArith(interior))
							d.Show(
								"hence |Z((a, b), j)| ≤ 2^((A + M)(b - a - 1))",
								By(exponent, sum, recurrent))
						}))))
		}),
})}
