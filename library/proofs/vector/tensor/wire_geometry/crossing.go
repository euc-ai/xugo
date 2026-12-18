package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// CrossingMonotone — a factorization of the identity through two channels of sizes p
// and q is one through any larger channels: the factor tables are cut off at p and q,
// so the extra channel indices contribute nothing.
var CrossingMonotone = crossingMonotoneThm{family.Add(registry.ProofEntry{
	Name: "CrossingMonotone",
	Key:  "prop_9c46d50de2ab653b",
	Build: family.Sections(Statement{
		Binders: "∀a b p q p' q':num.",
		Hypotheses: []string{
			"crossing_matrices(a, b, p, q)",
			"p ≤ p'",
			"q ≤ q'",
		},
		Conclusion: "crossing_matrices(a, b, p', q')",
	}, func(ctx *Script, headline string) *GoalStackNode {
		truncated := ctx.Lemma(Statement{
			Binders:    "∀p q:num. ∀f g:(num → int).",
			Hypotheses: []string{"p ≤ q"},
			Conclusion: "Σ_{s<q} COND(s < p, f(s), &0) * g(s) = Σ_{s<p} f(s) * g(s)",
		}, func(arg *Argument, p, q *Expr[Nat], f, g *Arrow[Nat, Int], below Fact) {
			extended := arg.Have(
				"running the sum d places past p adds only terms cut to zero",
				"∀d:num. Σ_{s<p + d} COND(s < p, f(s), &0) * g(s) = Σ_{s<p} f(s) * g(s)",
				Derive(func(d *Argument) {
					d.Induct("d")
					d.Base(
						"with d = 0 the two ranges agree",
						func(e *Argument) {
							e.Show(
								"below p no term is cut",
								Simp(Fwd(nat_arith.AddZero)),
								By(
									e.Have(
										"below p the cut-off term is the term",
										"∀s:num. s ∈ {i:num | i < p} ⇒ COND(s < p, f(s), &0) * g(s) = f(s) * g(s)",
										BySets()),
									At(
										int_sum.Congruence.Inst[Nat](),
										e.TermAs[Set[Nat]]("{s:num | s < p}"),
										e.TermAs[Fun[Nat, Int]]("λs:num. COND(s < p, f(s), &0) * g(s)"),
										e.TermAs[Fun[Nat, Int]]("λs:num. f(s) * g(s)"))))
						})
					d.Step(
						"one place further",
						func(e *Argument, shorter Fact) {
							e.Show(
								"the new last term, at p + d, is cut to zero",
								ByArith(
									shorter,
									At(int_sum.BelowClauses, e.TermAs[Fun[Nat, Int]]("λs:num. COND(s < p, f(s), &0) * g(s)")),
									nat_arith.AddClauses))
						})
				}))
			arg.Show(
				"q lies q − p places past p",
				ByArith(extended.At(arg.TermAs[Nat]("q - p")), below))
		})
		return ctx.Theorem(headline, func(arg *Argument, a, b, p, q, pWide, qWide *Expr[Nat],
			crossing, widerFirst, widerSecond Fact) {
			_, _, _, _, factors := arg.Obtain4(
				"the factor tables of the narrower channels",
				"∃F G H K:(num → num → num → int). ∀i j k l:num. "+
					"    i < a ∧ k < a ∧ j < b ∧ l < b ⇒ "+
					"    COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = "+
					"    Σ_{s<p} F(i, j, s) * G(k, l, s) + Σ_{s<q} H(i, l, s) * K(k, j, s)",
				By(crossing, CrossingMatricesDef),
				Named("F", "G", "H", "K"))
			cutOff := arg.Have(
				"the tables cut off at p and q factor the identity through p' and q' indices",
				Statement{
					Binders:    "∀i j k l:num.",
					Hypotheses: []string{"i < a ∧ k < a ∧ j < b ∧ l < b"},
					Conclusion: "COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = " +
						"Σ_{s<p'} COND(s < p, F(i, j, s), &0) * G(k, l, s) + " +
						"Σ_{s<q'} COND(s < q, H(i, l, s), &0) * K(k, j, s)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					j := d.FixAs[Nat]("j")
					k := d.FixAs[Nat]("k")
					l := d.FixAs[Nat]("l")
					inRange := d.Assume()
					d.Show(
						"the cut-off sums are the narrower ones",
						By(
							factors.At(i, j, k, l),
							inRange,
							widerFirst,
							widerSecond,
							At(truncated, p, pWide,
								d.TermAs[Fun[Nat, Int]]("λs:num. F(i, j, s)"),
								d.TermAs[Fun[Nat, Int]]("λs:num. G(k, l, s)")),
							At(truncated, q, qWide,
								d.TermAs[Fun[Nat, Int]]("λs:num. H(i, l, s)"),
								d.TermAs[Fun[Nat, Int]]("λs:num. K(k, j, s)"))))
				}))
			arg.Show(
				"the cut-off tables witness the wider crossing",
				Unfold(CrossingMatricesDef),
				Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi j s:num. COND(s < p, F(i, j, s), &0)")),
				Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("G")),
				Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi l s:num. COND(s < q, H(i, l, s), &0)")),
				Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("K")),
				By(cutOff))
		})
	}),
})}

// CrossingFromFamilies — an identity on R × C factored through two channels indexed by
// finite sets X and W is a crossing of the counts: listing R, C, X and W by the numbers
// below their counts turns the factor tables into tables of integers, a pair of listed
// indices agreeing exactly where the elements they list agree, and the channel sums into
// sums along the lists.
var CrossingFromFamilies = crossingFromFamiliesThm{family.Add(registry.ProofEntry{
	Name: "CrossingFromFamilies",
	Key:  "prop_4f10ce3e1d6c85da",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀C:set(B). " +
			"∀X:set(D). " +
			"∀W:set(E). " +
			"∀F G:(A → B → D → int). " +
			"∀H K:(A → B → E → int).",
		Hypotheses: []string{
			"finite(R)",
			"finite(C)",
			"finite(X)",
			"finite(W)",
			"∀I J:A. ∀U V:B. " +
				"    I ∈ R ∧ J ∈ R ∧ U ∈ C ∧ V ∈ C ⇒ " +
				"    COND(I = J ∧ U = V, int_of_num(1), int_of_num(0)) = " +
				"    Σ_{Z∈X} F(I, U, Z) * G(J, V, Z) + Σ_{Z∈W} H(I, V, Z) * K(J, U, Z)",
		},
		Conclusion: "crossing_matrices(card(R), card(C), card(X), card(W))",
	}, func(arg *Argument, R *Expr[Set[A]], C *Expr[Set[B]], X *Expr[Set[D]], W *Expr[Set[E]],
		F, G *Expr[Fun3[A, B, D, Int]], H, K *Expr[Fun3[A, B, E, Int]],
		finR, finC, finX, finW, identity Fact) {
		_, rows := arg.UnpackAs[Fun[Nat, A]](GroupPremises(finR, At(int_sum.FiniteListing, R)), "r")
		_, columns := arg.UnpackAs[Fun[Nat, B]](GroupPremises(finC, At(int_sum.FiniteListing, C)), "c")
		_, first := arg.UnpackAs[Fun[Nat, D]](GroupPremises(finX, At(int_sum.FiniteListing, X)), "x")
		_, second := arg.UnpackAs[Fun[Nat, E]](GroupPremises(finW, At(int_sum.FiniteListing, W)), "w")
		row := arg.Conjuncts(
			rows,
			"each listed row is a row",
			"no row is listed twice",
			"row sums follow the list")
		column := arg.Conjuncts(
			columns,
			"each listed column is a column",
			"no column is listed twice",
			"column sums follow the list")
		firstSum := arg.Conjuncts(
			first,
			"the first list lies in X",
			"the first list is one-to-one",
			"first channel sums follow the list")
		secondSum := arg.Conjuncts(
			second,
			"the second list lies in W",
			"the second list is one-to-one",
			"second channel sums follow the list")
		listed := arg.Have(
			"the listed tables factor the identity on the listed indices",
			Statement{
				Binders:    "∀i j k l:num.",
				Hypotheses: []string{"i < card(R) ∧ k < card(R) ∧ j < card(C) ∧ l < card(C)"},
				Conclusion: "COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = " +
					"Σ_{s<card(X)} F(r(i), c(j), x(s)) * G(r(k), c(l), x(s)) + " +
					"Σ_{s<card(W)} H(r(i), c(l), w(s)) * K(r(k), c(j), w(s))",
			},
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				j := d.FixAs[Nat]("j")
				k := d.FixAs[Nat]("k")
				l := d.FixAs[Nat]("l")
				inRange := d.Assume()
				same := d.Have(
					"two listed indices agree exactly where the rows and columns they list agree",
					"(i = k ∧ j = l) ⇔ (r(i) = r(k) ∧ c(j) = c(l))",
					// Normalized: the two injectivities meet the claim's equations as they stand, no refutation.
					By(Normalized, row[1].At(i, k), column[1].At(j, l), inRange))
				d.Show(
					"the identity at the listed rows and columns, its channel sums taken along the lists",
					By(
						identity.At(
							d.TermAs[A]("r(i)"), d.TermAs[A]("r(k)"), d.TermAs[B]("c(j)"), d.TermAs[B]("c(l)")),
						firstSum[2].At(d.TermAs[Fun[D, Int]]("λZ:D. F(r(i), c(j), Z) * G(r(k), c(l), Z)")),
						secondSum[2].At(d.TermAs[Fun[E, Int]]("λZ:E. H(r(i), c(l), Z) * K(r(k), c(j), Z)")),
						row[0].At(i),
						row[0].At(k),
						column[0].At(j),
						column[0].At(l),
						same,
						inRange))
			}))
		arg.Show(
			"the listed tables witness the crossing",
			Unfold(CrossingMatricesDef),
			Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi j s:num. F(r(i), c(j), x(s))")),
			Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λk l s:num. G(r(k), c(l), x(s))")),
			Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λi l s:num. H(r(i), c(l), w(s))")),
			Witness(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("λk j s:num. K(r(k), c(j), w(s))")),
			By(listed))
	}),
})}
