// Adding finite integer sums termwise, and exchanging the order of two or
// three of them, with a factor attached to each index carried along to its
// own sum.

package int_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// Add — two sums over one finite index set add termwise: the fold
// mechanism's pointwise law read at integer addition.
var Add = addThm{family.Add(registry.ProofEntry{
	Name: "Add",
	Key:  "prop_e3a25e87a99b69da",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀f g:(A → int).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Σ_{x∈s} (f(x) + g(x)) = Σ_{x∈s} f(x) + Σ_{x∈s} g(x)",
	}, func(a *Argument) {
		a.Do(Unfold(IntSumDef), By(monoidal.Pointwise, int_ring.MonoidalAdd))
	}),
})}

// Swap — two sums over finite index sets may be taken in either order: the
// fold mechanism's exchange law read at integer addition.
var Swap = swapThm{family.Add(registry.ProofEntry{
	Name: "Swap",
	Key:  "prop_a7881bda0fc33f5b",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀t:set(B). ∀f:(A → B → int).",
		Hypotheses: []string{"finite(s)", "finite(t)"},
		Conclusion: "Σ_{x∈s} Σ_{y∈t} f(x, y) = Σ_{y∈t} Σ_{x∈s} f(x, y)",
	}, func(a *Argument) {
		a.Do(Unfold(IntSumDef), By(monoidal.Swap, int_ring.MonoidalAdd))
	}),
})}

// Exchange — a double sum whose terms carry a factor c(x) of the outer index
// and a factor d(y) of the inner one is the same sum taken in the other
// order, each factor in front of its own sum: bring c(x) inside, exchange
// the sums, and take d(y) out.
var Exchange = exchangeThm{family.Add(registry.ProofEntry{
	Name: "Exchange",
	Key:  "prop_112f882548e32d8",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀t:set(B). ∀c:(A → int). ∀d:(B → int). ∀f:(A → B → int).",
		Hypotheses: []string{"finite(s)", "finite(t)"},
		Conclusion: "Σ_{x∈s} c(x) * Σ_{y∈t} d(y) * f(x, y) = Σ_{y∈t} d(y) * Σ_{x∈s} c(x) * f(x, y)",
	}, func(
		a *Argument,
		s *Expr[Set[A]],
		t *Expr[Set[B]],
		c *Arrow[A, Int],
		d *Arrow[B, Int],
		f *Arrow2[A, B, Int],
		finS, finT Fact,
	) {
		inside := a.Have(
			"c(x) goes inside the sum over t",
			"∀x:A. c(x) * Σ_{y∈t} d(y) * f(x, y) = Σ_{y∈t} c(x) * (d(y) * f(x, y))",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Show(
					"a constant factor passes through a finite sum",
					ByArith(finT, ScalarLeft.At(c.Apply(x), t, b.TermAs[Fun[B, Int]]("λy:B. d(y) * f(x, y)"))))
			}))
		outside := a.Have(
			"and d(y) comes out of the sum over s",
			"∀y:B. Σ_{x∈s} c(x) * (d(y) * f(x, y)) = d(y) * Σ_{x∈s} c(x) * f(x, y)",
			Derive(func(b *Argument) {
				y := b.FixAs[B]("y")
				b.Show(
					"a constant factor passes through a finite sum",
					ByArith(finS, ScalarLeft.At(d.Apply(y), s, b.TermAs[Fun[A, Int]]("λx:A. c(x) * f(x, y)"))))
			}))
		a.Show(
			"take the double sum in the other order",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{x∈s} Σ_{y∈t} c(x) * (d(y) * f(x, y))"),
					"term by term",
					By(inside, Congruence)),
				Leg(
					a.TermAs[Int]("Σ_{y∈t} Σ_{x∈s} c(x) * (d(y) * f(x, y))"),
					"exchange the sums",
					By(finS, finT, At(Swap, s, t, a.TermAs[Fun2[A, B, Int]]("λx:A. λy:B. c(x) * (d(y) * f(x, y))")))),
				FinalLeg(
					"term by term",
					By(outside, Congruence))))
	}),
})}

// ExchangeThree — a triple sum whose terms carry a factor of each index is
// the sum over the innermost index of its factor times the double sum of the
// rest, the other two factors inside: exchange the two inner sums, then the
// outer sum with the innermost one, and spread c(x) over the sum over t.
var ExchangeThree = exchangeThreeThm{family.Add(registry.ProofEntry{
	Name: "ExchangeThree",
	Key:  "prop_84ac76f6fd047a48",
	Build: family.Theorem(Statement{
		Binders: "∀s:set(A). " +
			"∀t:set(B). " +
			"∀u:set(C). " +
			"∀c:(A → int). " +
			"∀d:(B → int). " +
			"∀e:(C → int). " +
			"∀f:(A → B → C → int).",
		Hypotheses: []string{"finite(s)", "finite(t)", "finite(u)"},
		Conclusion: "Σ_{x∈s} c(x) * Σ_{y∈t} d(y) * Σ_{z∈u} e(z) * f(x, y, z) = " +
			"Σ_{z∈u} e(z) * Σ_{x∈s} Σ_{y∈t} c(x) * d(y) * f(x, y, z)",
	}, func(
		a *Argument,
		s *Expr[Set[A]],
		t *Expr[Set[B]],
		u *Expr[Set[C]],
		c *Arrow[A, Int],
		d *Arrow[B, Int],
		e *Arrow[C, Int],
		f Term,
		finS, finT, finU Fact,
	) {
		inner := a.Have(
			"for each x, exchange the sums over t and over u",
			"∀x:A. Σ_{y∈t} d(y) * Σ_{z∈u} e(z) * f(x, y, z) = Σ_{z∈u} e(z) * Σ_{y∈t} d(y) * f(x, y, z)",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				b.Show(
					"the factors follow their indices",
					By(finT, finU, At(Exchange, t, u, d, e, b.TermAs[Fun2[B, C, Int]]("λy:B. λz:C. f(x, y, z)"))))
			}))
		spread := a.Have(
			"c(x) spreads over the sum over t",
			"∀z:C. Σ_{x∈s} c(x) * Σ_{y∈t} d(y) * f(x, y, z) = Σ_{x∈s} Σ_{y∈t} c(x) * d(y) * f(x, y, z)",
			Derive(func(b *Argument) {
				b.FixAs[C]("z")
				each := b.Have(
					"a constant factor passes through a finite sum",
					"∀x:A. c(x) * Σ_{y∈t} d(y) * f(x, y, z) = Σ_{y∈t} c(x) * d(y) * f(x, y, z)",
					Derive(func(g *Argument) {
						x := g.FixAs[A]("x")
						g.Show(
							"c(x) goes inside",
							ByArith(finT, ScalarLeft.At(c.Apply(x), t, g.TermAs[Fun[B, Int]]("λy:B. d(y) * f(x, y, z)"))))
					}))
				b.Show(
					"term by term",
					By(each, Congruence))
			}))
		a.Show(
			"exchange, then spread",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{x∈s} c(x) * Σ_{z∈u} e(z) * Σ_{y∈t} d(y) * f(x, y, z)"),
					"term by term",
					By(inner, Congruence)),
				Leg(
					a.TermAs[Int]("Σ_{z∈u} e(z) * Σ_{x∈s} c(x) * Σ_{y∈t} d(y) * f(x, y, z)"),
					"exchange the sums over s and over u",
					By(
						finS,
						finU,
						At(Exchange, s, u, c, e,
							a.TermAs[Fun2[A, C, Int]]("λx:A. λz:C. Σ_{y∈t} d(y) * f(x, y, z)")))),
				FinalLeg(
					"term by term",
					By(spread, Congruence))))
	}),
})}

// Delta — a sum whose terms vanish off one index a is its term at a, if a is
// an index at all: the fold mechanism's delta law read at integer addition.
var Delta = deltaThm{family.Add(registry.ProofEntry{
	Name: "Delta",
	Key:  "prop_2744eb51a5bfa3e3",
	Build: family.Theorem(
		"∀s:set(A). ∀f:(A → int). ∀a:A. Σ_{x∈s} COND(x = a, f(x), &0) = COND(a ∈ s, f(a), &0)",
		func(arg *Argument) {
			arg.Do(Unfold(IntSumDef), By(monoidal.Delta, int_ring.MonoidalAdd, int_ring.NeutralAdd))
		}),
})}

// Sing — a sum over one index is its term there: the fold mechanism's
// one-point law read at integer addition.
var Sing = singThm{family.Add(registry.ProofEntry{
	Name: "Sing",
	Key:  "prop_fa75ef8b68fddd65",
	Build: family.Theorem("∀f:(A → int). ∀x:A. Σ_{y∈{x}} f(y) = f(x)",
		func(a *Argument) {
			a.Do(Unfold(IntSumDef), By(monoidal.Sing, int_ring.MonoidalAdd))
		}),
})}

// FiniteListing — a finite set is listed without repetition by the numbers below its
// count, and an integer sum over the set is the sum along the list: the list's image is
// the set and the list is one-to-one there, so the sum is reindexed through it.
var FiniteListing = finiteListingThm{family.Add(registry.ProofEntry{
	Name: "FiniteListing",
	Key:  "prop_67c30eef2f13909c",
	Build: family.Theorem(Statement{
		Binders:    "∀X:set(D).",
		Hypotheses: []string{"finite(X)"},
		Conclusion: "∃x:(num → D). " +
			"    (∀s:num. s < card(X) ⇒ x(s) ∈ X) ∧ " +
			"    (∀s t:num. s < card(X) ∧ t < card(X) ∧ x(s) = x(t) ⇒ s = t) ∧ " +
			"    (∀φ:(D → int). Σ_{Z∈X} φ(Z) = Σ_{s<card(X)} φ(x(s)))",
	}, func(a *Argument, X *Expr[Set[D]], finite Fact) {
		x, listing := a.UnpackAs[Fun[Nat, D]](
			GroupPremises(finite, At(num_segment.FiniteEnumeration, X)), "x")
		parts := a.Conjuncts(
			listing,
			"every listed element lies in X",
			"every element of X is listed",
			"no element is listed twice")
		image := a.Have(
			"X is the image of the numbers below its count",
			"X = image(x, {i:num | i < card(X)})",
			BySets(parts[0], parts[1]))
		reindexed := a.Have(
			"a sum over the image of a one-to-one list is the sum along the list",
			Statement{
				Binders: "∀n:num. ∀φ:(D → int).",
				Hypotheses: []string{
					"image(x, {i:num | i < n}) = X",
					"injective_on({i:num | i < n}, x)",
				},
				Conclusion: "Σ_{Z∈X} φ(Z) = Σ_{s<n} φ(x(s))",
			},
			Derive(func(d *Argument) {
				d.FixAs[Nat]("n")
				φ := d.FixAs[Fun[D, Int]]("φ")
				listed := d.Assume()
				d.Show(
					"reindex the sum through the list",
					Simp(Fwd(IntSumDef)),
					By(
						listed,
						int_ring.MonoidalAdd,
						At(functions.ComposeApply, φ, x),
						At(monoidal.Image, d.TermAs[Op[Int]]("int_add"), x, φ, d.TermAs[Set[Nat]]("{i:num | i < n}"))))
			}))
		a.Take(x)
		a.Show(
			"the enumeration lists X once over, and sums follow it",
			By(parts[0], parts[2], functions.InjectiveOnDef, reindexed.At(a.TermAs[Nat]("card(X)")), image))
	}),
})}

// CrossSum — an integer sum over the pairs of two finite sets, of a summand read
// through the two coordinates, is the double sum: Fubini's theorem for the fold at
// integer addition, the pairs of s × t being the pairs (x, y) with x in s and y in t.
var CrossSum = crossSumThm{family.Add(registry.ProofEntry{
	Name: "CrossSum",
	Key:  "prop_713d46426f27a585",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀t:set(B). ∀h:(A → B → int).",
		Hypotheses: []string{"finite(s)", "finite(t)"},
		Conclusion: "Σ_{p∈set_cross(s, t)} h(fst(p), snd(p)) = Σ_{x∈s} Σ_{y∈t} h(x, y)",
	}, func(a *Argument, s *Expr[Set[A]], t *Expr[Set[B]], h *Arrow2[A, B, Int], finS, finT Fact) {
		a.Show(
			"the double fold is the fold over the pairs, read through the projections",
			Unfold(IntSumDef),
			By(
				finS,
				finT,
				int_ring.MonoidalAdd,
				At(
					monoidal.Fubini.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Int](), TypeBinder.BindC[B]()),
					a.TermAs[Op[Int]]("int_add"),
					s,
					a.TermAs[Fun2[A, B, Bool]]("λx:A. t"),
					h),
				At(set_product.SetCrossDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), s, t),
				At(
					pairs.PairedLambda.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[Int]()), h)))
	}),
})}

// CrossBlockSum — a sum over the pairs (x, β) of X × N, whose first factor
// is a sum of blocks, the block of w sitting at the one index c(w) of N, pairs with a
// second factor g as the blocks do with g read at their own indices. Taking the pairs
// row by row, the factor g(x, β) enters each block, the sum over β then picks out
// β = c(w) in each block, and the two remaining sums are exchanged.
var CrossBlockSum = crossBlockSumThm{family.Add(registry.ProofEntry{
	Name: "CrossBlockSum",
	Key:  "prop_b3b171eab70c64b7",
	Build: family.Theorem(Statement{
		Binders: "∀X:set(D). " +
			"∀S:set(E). " +
			"∀N:set(num). " +
			"∀c:(E → num). " +
			"∀f:(E → D → int). " +
			"∀g:(D → num → int).",
		Hypotheses: []string{
			"finite(X)",
			"finite(S)",
			"finite(N)",
			"∀w:E. w ∈ S ⇒ c(w) ∈ N",
		},
		Conclusion: "Σ_{p∈set_cross(X, N)} (Σ_{w∈S} COND(snd(p) = c(w), f(w, fst(p)), &0)) * " +
			"g(fst(p), snd(p)) = " +
			"Σ_{w∈S} Σ_{x∈X} f(w, x) * g(x, c(w))",
	}, func(
		a *Argument,
		X *Expr[Set[D]],
		S *Expr[Set[E]],
		N *Expr[Set[Nat]],
		c *Arrow[E, Nat],
		f *Arrow2[E, D, Int],
		g *Arrow2[D, Nat, Int],
		finX, finS, finN, coded Fact,
	) {
		byRow := a.Have(
			"in each row x the sum over the indices β picks out each block at its own index",
			"∀x:D. Σ_{β∈N} (Σ_{w∈S} COND(β = c(w), f(w, x), &0)) * g(x, β) = Σ_{w∈S} f(w, x) * g(x, c(w))",
			Derive(func(d *Argument) {
				d.FixAs[D]("x")
				inside := d.Have(
					"the factor g(x, β) goes inside each block",
					"∀β:num. "+
						"    (Σ_{w∈S} COND(β = c(w), f(w, x), &0)) * g(x, β) = "+
						"    Σ_{w∈S} COND(β = c(w), f(w, x) * g(x, β), &0)",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("β")
						blockwise := e.Have(
							"a block vanishing off its index stays so once multiplied",
							"∀w:E. g(x, β) * COND(β = c(w), f(w, x), &0) = COND(β = c(w), f(w, x) * g(x, β), &0)",
							Derive(func(h *Argument) {
								h.FixAs[E]("w")
								h.Show(
									"by cases on β = c(w)",
									ByArith())
							}))
						e.Show(
							"a constant factor passes through the finite sum of blocks",
							ByArith(
								finS,
								blockwise,
								At(
									ScalarLeft.Inst[E](),
									e.TermAs[Int]("g(x, β)"),
									S,
									e.TermAs[Fun[E, Int]]("λw:E. COND(β = c(w), f(w, x), &0)")),
								At(
									Congruence.Inst[E](),
									S,
									e.TermAs[Fun[E, Int]]("λw:E. g(x, β) * COND(β = c(w), f(w, x), &0)"),
									e.TermAs[Fun[E, Int]]("λw:E. COND(β = c(w), f(w, x) * g(x, β), &0)"))))
					}))
				picked := d.Have(
					"the block of w sums over β to its value at c(w), an index of N",
					"∀w:E. w ∈ S ⇒ Σ_{β∈N} COND(β = c(w), f(w, x) * g(x, β), &0) = f(w, x) * g(x, c(w))",
					Derive(func(e *Argument) {
						w := e.FixAs[E]("w")
						in := e.Assume()
						e.Show(
							"the sum of a function vanishing off one point",
							By(
								in,
								coded.At(w),
								At(
									Delta.Inst[Nat](),
									N,
									e.TermAs[Fun[Nat, Int]]("λβ:num. f(w, x) * g(x, β)"),
									e.TermAs[Nat]("c(w)"))))
					}))
				d.Show(
					"exchange the sums over β and over the blocks",
					By(
						finS,
						finN,
						picked,
						inside,
						At(
							Congruence.Inst[Nat](),
							N,
							d.TermAs[Fun[Nat, Int]]("λβ:num. (Σ_{w∈S} COND(β = c(w), f(w, x), &0)) * g(x, β)"),
							d.TermAs[Fun[Nat, Int]]("λβ:num. Σ_{w∈S} COND(β = c(w), f(w, x) * g(x, β), &0)")),
						At(
							Swap.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[E]()),
							N,
							S,
							d.TermAs[Fun2[Nat, E, Int]]("λβ:num. λw:E. COND(β = c(w), f(w, x) * g(x, β), &0)")),
						At(
							Congruence.Inst[E](),
							S,
							d.TermAs[Fun[E, Int]]("λw:E. Σ_{β∈N} COND(β = c(w), f(w, x) * g(x, β), &0)"),
							d.TermAs[Fun[E, Int]]("λw:E. f(w, x) * g(x, c(w))"))))
			}))
		a.Show(
			"take the pairs row by row, then exchange the rows and the blocks",
			By(
				finX,
				finS,
				finN,
				byRow,
				At(
					CrossSum,
					X,
					N,
					a.TermAs[Fun2[D, Nat, Int]]("λx:D. λβ:num. (Σ_{w∈S} COND(β = c(w), f(w, x), &0)) * g(x, β)")),
				At(
					Congruence.Inst[D](),
					X,
					a.TermAs[Fun[D, Int]]("λx:D. Σ_{β∈N} (Σ_{w∈S} COND(β = c(w), f(w, x), &0)) * g(x, β)"),
					a.TermAs[Fun[D, Int]]("λx:D. Σ_{w∈S} f(w, x) * g(x, c(w))")),
				At(
					Swap.Inst(TypeBinder.BindA[D](), TypeBinder.BindB[E]()),
					X,
					S,
					a.TermAs[Fun2[D, E, Int]]("λx:D. λw:E. f(w, x) * g(x, c(w))"))))
	}),
})}

// EnumerationFibreSum — summing G over the places of a one-to-one enumeration e of R that lie over
// q and satisfy P gives G(q) when q is in R and satisfies P, and 0 otherwise: the place of q is
// then the only such place, and otherwise there is none.
var EnumerationFibreSum = enumerationFibreSumThm{family.Add(registry.ProofEntry{
	Name: "EnumerationFibreSum",
	Key:  "prop_7e5d459cfc41771",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(B). ∀r:num. ∀e:(num → B). ∀P:(B → bool). ∀G:(B → int). ∀q:B.",
		Hypotheses: []string{
			"∀j:num. j < r ⇒ e(j) ∈ R",
			"∀u:B. u ∈ R ⇒ ∃j:num. j < r ∧ e(j) = u",
			"injective_on({j:num | j < r}, e)",
		},
		Conclusion: "Σ_{j∈{j:num | j < r ∧ e(j) = q ∧ P(e(j))}} G(e(j)) = " +
			"COND(q ∈ R ∧ P(q), G(q), int_of_num(0))",
	},
		func(
			a *Argument,
			R *Expr[Set[B]],
			r *Expr[Nat],
			e *Arrow[Nat, B],
			P *Expr[Set[B]],
			G *Arrow[B, Int],
			q *Expr[B],
			inR, onto, oneToOne Fact,
		) {
			a.Cases(a.TermAs[Bool]("q ∈ R ∧ P(q)"))
			a.When(
				"q lies in R and satisfies P: its place is the only one",
				func(b *Argument, listed Fact) {
					_, place := b.ObtainAs[Nat](
						"q has a place k",
						"∃k:num. k < r ∧ e(k) = q",
						By(onto.At(q), listed))
					only := b.Have(
						"no other place lies over q",
						"{j:num | j < r ∧ e(j) = q ∧ P(e(j))} = {k}",
						BySets(oneToOne, place, listed, functions.InjectiveOnDef))
					b.Show(
						"a sum over one place is its term",
						By(only, place, listed, Sing))
				})
			a.Otherwise(
				"otherwise no place lies over q",
				func(b *Argument, missing Fact) {
					none := b.Have(
						"the enumeration stays in R, so no place lies over q",
						"{j:num | j < r ∧ e(j) = q ∧ P(e(j))} = ∅",
						BySets(inR, missing))
					empty := b.Have(
						"and the empty sum vanishes",
						"Σ_{j∈{j:num | j < r ∧ e(j) = q ∧ P(e(j))}} G(e(j)) = int_of_num(0)",
						By(none, IntSumClauses))
					b.Show(
						"as the condition's value does",
						By(empty, missing))
				})
		}),
})}
