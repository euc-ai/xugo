package fermion_channels

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/fock_space"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// WedgeAntisymmetric — expanding a table Φ of minors along two rows g and h, first g at a
// column k of J and then h at a column l of the rest, gives minus the expansion along h
// first and g second. Both run over the pairs of distinct columns k, l of J; the term at
// a pair met from k is minus the term met from l, since deleting the lower of the two
// columns turns over the sign of the higher one and leaves the other sign as it is.
var WedgeAntisymmetric = wedgeAntisymmetricThm{family.Add(registry.ProofEntry{
	Name: "WedgeAntisymmetric",
	Key:  "prop_d191c0f2bc8be776",
	Build: family.Sections(Statement{
		Binders:    "∀J:set(num). ∀g h:(num → int). ∀Φ:(set(num) → int).",
		Hypotheses: []string{"finite(J)"},
		Conclusion: "Σ_{k∈J} fock_sign(k, J) * " +
			"g(k) * " +
			"Σ_{l∈J ∖ {k}} fock_sign(l, J ∖ {k}) * " +
			"h(l) * " +
			"Φ(J ∖ {k} ∖ {l}) = " +
			"-(Σ_{l∈J} fock_sign(l, J) * h(l) * Σ_{k∈J ∖ {l}} fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k}))",
		Abbrev: Abbrev{
			{Name: "pair", Text: "λk l:num. " +
				"    fock_sign(k, J) * g(k) * (fock_sign(l, J ∖ {k}) * h(l) * Φ(J ∖ {k} ∖ {l}))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		offDiagonal := ctx.Lemma(
			"∀J:set(num). ∀E:(num → num → int). ∀k:num. "+
				"    Σ_{l∈J ∖ {k}} E(k, l) = Σ_{l∈J} COND(k = l, &0, E(k, l))",
			func(arg *Argument, J *Expr[Set[Nat]], E *Arrow2[Nat, Nat, Int], k *Expr[Nat]) {
				arg.Show(
					"the term at k is zero, and the others are the terms over J ∖ {k}",
					BySets(
						int_sum.Congruence.At(
							arg.TermAs[Set[Nat]]("J ∖ {k}"),
							arg.TermAs[Fun[Nat, Int]]("λl:num. E(k, l)"),
							arg.TermAs[Fun[Nat, Int]]("λl:num. COND(k = l, &0, E(k, l))")),
						int_sum.Superset.At(
							arg.TermAs[Set[Nat]]("J ∖ {k}"),
							J,
							arg.TermAs[Fun[Nat, Int]]("λl:num. COND(k = l, &0, E(k, l))"))))
			})
		swap := ctx.Lemma(Statement{
			Binders:    "∀J:set(num). ∀E:(num → num → int).",
			Hypotheses: []string{"finite(J)"},
			Conclusion: "Σ_{k∈J} Σ_{l∈J ∖ {k}} E(k, l) = Σ_{l∈J} Σ_{k∈J ∖ {l}} E(k, l)",
		}, func(arg *Argument, J *Expr[Set[Nat]], E *Arrow2[Nat, Nat, Int], finite Fact) {
			arg.Show(
				"both sum E over the pairs of J off the diagonal",
				By(
					finite,
					At(offDiagonal, J, E),
					At(offDiagonal, J, arg.TermAs[Fun2[Nat, Nat, Int]]("λa b:num. E(b, a)")),
					At(
						int_sum.Swap.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
						J,
						J,
						arg.TermAs[Fun2[Nat, Nat, Int]]("λk l:num. COND(k = l, &0, E(k, l))"))))
		})
		return ctx.Theorem(headline, func(arg *Argument, J *Expr[Set[Nat]], g, h *Arrow[Nat, Int],
			Φ *Arrow[Set[Nat], Int], finite Fact) {
			pairs := arg.Have(
				"at two different columns the term met from l is minus the term met from k",
				Statement{
					Binders:    "∀k l:num.",
					Hypotheses: []string{"k ∈ J", "l ∈ J", "k ≠ l"},
					Conclusion: "fock_sign(l, J) * h(l) * (fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k})) = " +
						"-«pair»(k, l)",
				},
				Derive(func(d *Argument) {
					k := d.FixAs[Nat]("k")
					l := d.FixAs[Nat]("l")
					columns := d.Conjuncts(
						d.Assume(),
						"k is a column of J",
						"l is a column of J",
						"k and l differ")
					same := d.Have(
						"deleting the two columns in either order leaves the same set",
						"J ∖ {l} ∖ {k} = J ∖ {k} ∖ {l}",
						BySets())
					d.Cases(d.Term("k < l"))
					d.When(
						"k lies below l, so deleting k turns over the sign of l",
						func(e *Argument, below Fact) {
							e.Show(
								"and deleting l leaves the sign of k",
								ByArith(
									finite,
									below,
									same,
									columns[0],
									columns[1],
									columns[2],
									At(fock_space.SignDelete, J, k, l),
									At(fock_space.SignDelete, J, l, k)))
						})
					d.Otherwise(
						"l lies below k, so deleting l turns over the sign of k",
						func(e *Argument, notBelow Fact) {
							above := e.Have(
								"l lies below k",
								"l < k",
								ByArith(notBelow, columns[2]))
							e.Show(
								"and deleting k leaves the sign of l",
								ByArith(
									finite,
									above,
									same,
									columns[0],
									columns[1],
									columns[2],
									At(fock_space.SignDelete, J, k, l),
									At(fock_space.SignDelete, J, l, k)))
						})
				}))
			fromK := arg.Have(
				"the factor at k goes into the sum over l",
				"∀k:num. "+
					"    fock_sign(k, J) * g(k) * Σ_{l∈J ∖ {k}} fock_sign(l, J ∖ {k}) * h(l) * Φ(J ∖ {k} ∖ {l}) = "+
					"    Σ_{l∈J ∖ {k}} «pair»(k, l)",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("k")
					d.Show(
						"the columns other than k are finitely many",
						By(
							finite,
							At(finite_set.FiniteDiff.Inst[Nat](), J, d.TermAs[Set[Nat]]("{k}")),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("fock_sign(k, J) * g(k)"),
								d.TermAs[Set[Nat]]("J ∖ {k}"),
								d.TermAs[Fun[Nat, Int]]("λl:num. fock_sign(l, J ∖ {k}) * h(l) * Φ(J ∖ {k} ∖ {l})"))))
				}))
			fromL := arg.Have(
				"the factor at l goes into the sum over k, where each term is minus the term met from k",
				Statement{
					Binders:    "∀l:num.",
					Hypotheses: []string{"l ∈ J"},
					Conclusion: "fock_sign(l, J) * " +
						"h(l) * " +
						"Σ_{k∈J ∖ {l}} fock_sign(k, J ∖ {l}) * " +
						"g(k) * " +
						"Φ(J ∖ {l} ∖ {k}) = " +
						"-(Σ_{k∈J ∖ {l}} «pair»(k, l))",
				},
				Derive(func(d *Argument) {
					d.FixAs[Nat]("l")
					occupied := d.Assume()
					termwise := d.Have(
						"term by term over the columns other than l",
						Statement{
							Binders:    "∀k:num.",
							Hypotheses: []string{"k ∈ J ∖ {l}"},
							Conclusion: "fock_sign(l, J) * h(l) * (fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k})) = " +
								"-«pair»(k, l)",
						},
						BySets(pairs, occupied))
					d.Show(
						"so the sums agree up to sign",
						ByArith(
							finite,
							termwise,
							occupied,
							At(finite_set.FiniteDiff.Inst[Nat](), J, d.TermAs[Set[Nat]]("{l}")),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("fock_sign(l, J) * h(l)"),
								d.TermAs[Set[Nat]]("J ∖ {l}"),
								d.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k})")),
							At(
								int_sum.Congruence.Inst[Nat](),
								d.TermAs[Set[Nat]]("J ∖ {l}"),
								d.TermAs[Fun[Nat, Int]](
									"λk:num. fock_sign(l, J) * h(l) * (fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k}))"),
								d.TermAs[Fun[Nat, Int]]("λk:num. -«pair»(k, l)")),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("-1"),
								d.TermAs[Set[Nat]]("J ∖ {l}"),
								d.TermAs[Fun[Nat, Int]]("λk:num. «pair»(k, l)"))))
				}))
			arg.Show(
				"both sides sum the terms over the pairs of distinct columns",
				ByArith(
					finite,
					fromK,
					fromL,
					At(
						int_sum.Congruence.Inst[Nat](),
						J,
						arg.TermAs[Fun[Nat, Int]](
							"λk:num. fock_sign(k, J) * g(k) * Σ_{l∈J ∖ {k}} fock_sign(l, J ∖ {k}) * h(l) * Φ(J ∖ {k} ∖ {l})"),
						arg.TermAs[Fun[Nat, Int]]("λk:num. Σ_{l∈J ∖ {k}} «pair»(k, l)")),
					At(
						int_sum.Congruence.Inst[Nat](),
						J,
						arg.TermAs[Fun[Nat, Int]](
							"λl:num. fock_sign(l, J) * h(l) * Σ_{k∈J ∖ {l}} fock_sign(k, J ∖ {l}) * g(k) * Φ(J ∖ {l} ∖ {k})"),
						arg.TermAs[Fun[Nat, Int]]("λl:num. -(Σ_{k∈J ∖ {l}} «pair»(k, l))")),
					At(
						int_sum.ScalarLeft.Inst[Nat](),
						arg.TermAs[Int]("-1"),
						J,
						arg.TermAs[Fun[Nat, Int]]("λl:num. Σ_{k∈J ∖ {l}} «pair»(k, l)")),
					At(swap, J, arg.TermAs[Fun2[Nat, Nat, Int]]("λk l:num. «pair»(k, l)"))))
		})
	}),
})}

// MinorsExist — every integer matrix X has a table of minors on finite sets of rows and
// columns, expanded along the least row: with no rows the minor is 1 on no columns and 0
// on any other set, and otherwise it is the alternating sum over the columns k of X at
// the least row and k times the minor with that row and column struck out. It is a
// recursion along the least row of a finite set of rows.
var MinorsExist = minorsExistThm{family.Add(registry.ProofEntry{
	Name: "MinorsExist",
	Key:  "prop_a3f49347e4076d9",
	Build: family.Theorem(Statement{
		Binders:    "∀X:(num → num → int).",
		Conclusion: "∃D:(set(num) → set(num) → int). fock_minor(X, D)",
	},
		func(a *Argument, X *Arrow2[Nat, Nat, Int]) {
			D, solved := a.UnpackAs[Fun2[Set[Nat], Set[Nat], Int]](
				At(cardinality.LeastRecursion,
					a.Term("λV:set(num). COND(V = ∅, int_of_num(1), int_of_num(0))"),
					a.Term("λU:set(num). λu:num. λH:(set(num) → int). λV:set(num). "+
						"    Σ_{k∈V} fock_sign(k, V) * X(u, k) * H(V ∖ {k})")),
				"D")
			a.Take(D)
			a.Show(
				"the recursion along the least row is the expansion",
				fock_space.FockMinor.Intro(By(solved)))
		}),
})}

// RowExpansion — a table of minors expands along any row m, not only the least one: the
// alternating sum over the columns k of J of B(m, k) times the minor on the rows N and the
// columns J ∖ {k} is the minor with m put among the rows, signed by the rows of N below m,
// and it vanishes when m is already a row. By induction on the rows, removing the least
// one. A row m below every row of N is the least row of N ∪ {m}, where the expansion is the
// definition. Otherwise expand each minor on N along its least row j: the double sum,
// first along m and then along j, is minus the sum first along j and then along m
// (WedgeAntisymmetric). For m = j that makes it minus itself; for any other m the
// hypothesis of induction expands each inner sum along m, and putting j back is the
// definition of the minor on N ∪ {m} at its least row j, the sign of m turned over.
var RowExpansion = rowExpansionThm{family.Add(registry.ProofEntry{
	Name: "RowExpansion",
	Key:  "prop_1730fdbf9f454cb9",
	Build: family.Sections(Statement{
		Binders:    "∀B:(num → num → int). ∀D:(set(num) → set(num) → int). ∀N J:set(num). ∀m:num.",
		Hypotheses: []string{"fock_minor(B, D)", "finite(N)", "finite(J)"},
		Conclusion: "Σ_{k∈J} fock_sign(k, J) * B(m, k) * D(N, J ∖ {k}) = " +
			"COND(m ∈ N, &0, fock_sign(m, N) * D(insert(m, N), J))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		belowAll := ctx.Lemma(Statement{
			Binders:    "∀B:(num → num → int). ∀D:(set(num) → set(num) → int). ∀M K:set(num). ∀r:num.",
			Hypotheses: []string{"fock_minor(B, D)", "finite(M)", "finite(K)", "∀j:num. j ∈ M ⇒ r < j"},
			Conclusion: "Σ_{k∈K} fock_sign(k, K) * B(r, k) * D(M, K ∖ {k}) = " +
				"COND(r ∈ M, &0, fock_sign(r, M) * D(insert(r, M), K))",
		}, func(
			arg *Argument,
			B *Arrow2[Nat, Nat, Int],
			D *Arrow2[Set[Nat], Set[Nat], Int],
			minors Fact,
			M, K *Expr[Set[Nat]],
			r *Expr[Nat],
			finM, finK, below Fact,
		) {
			order := arg.Have(
				"every row of M lies above r",
				"∀j:num. j ∈ M ⇒ r ≤ j ∧ ¬(j < r) ∧ j ≠ r",
				ByArith(below))
			placed := arg.Have(
				"r is not a row of M, and it is the least row once put in",
				"r ∉ M ∧ insert(r, M) ∖ {r} = M ∧ r ∈ insert(r, M) ∧ (∀j:num. j ∈ insert(r, M) ⇒ r ≤ j)",
				BySets(order, nat_order.LessEqRefl))
			sign := arg.Have(
				"no row of M lies below r, so its sign is 1",
				"fock_sign(r, M) = &1",
				ByArith(
					arg.Have(
						"the rows of M below r are none",
						"{j:num | j ∈ M ∧ j < r} = ∅",
						BySets(order)),
					At(fock_space.FockSignDef, r, M),
					cardinality.CardClauses,
					At(int_pow.PowClauses, arg.TermAs[Int]("-1"))))
			atLeast := arg.Have(
				"the minor with r among the rows expands along its least row r",
				"D(insert(r, M), K) = Σ_{k∈K} fock_sign(k, K) * B(r, k) * D(M, K ∖ {k})",
				By(
					finK,
					finM,
					placed,
					fock_space.FockMinorExpand.Read(minors).At(arg.TermAs[Set[Nat]]("insert(r, M)"), K, r),
					At(finite_set.FiniteInsert.Inst[Nat](), r, M)))
			arg.Show(
				"which is the sum",
				ByArith(atLeast, sign, placed))
		})
		pastLeast := ctx.Lemma(Statement{
			Binders: "∀B:(num → num → int). ∀D:(set(num) → set(num) → int). ∀M K:set(num). ∀j r:num.",
			Hypotheses: []string{
				"fock_minor(B, D)",
				"finite(M)",
				"finite(K)",
				"j ∈ M",
				"∀i:num. i ∈ M ⇒ j ≤ i",
				"j ≤ r",
				"∀L:set(num). " +
					"    finite(L) ⇒ " +
					"    Σ_{k∈L} fock_sign(k, L) * B(r, k) * D(M ∖ {j}, L ∖ {k}) = " +
					"    COND(r ∈ M ∖ {j}, &0, fock_sign(r, M ∖ {j}) * D(insert(r, M ∖ {j}), L))",
			},
			Conclusion: "Σ_{k∈K} fock_sign(k, K) * B(r, k) * D(M, K ∖ {k}) = " +
				"COND(r ∈ M, &0, fock_sign(r, M) * D(insert(r, M), K))",
		}, func(
			arg *Argument,
			B *Arrow2[Nat, Nat, Int],
			D *Arrow2[Set[Nat], Set[Nat], Int],
			minors Fact,
			M, K *Expr[Set[Nat]],
			j, r *Expr[Nat],
			finM, finK, occupied, lowest, above, fewer Fact,
		) {
			expanded := arg.Have(
				"each minor on M expands along its least row j",
				"∀k:num. D(M, K ∖ {k}) = Σ_{l∈K ∖ {k}} fock_sign(l, K ∖ {k}) * B(j, l) * D(M ∖ {j}, K ∖ {k} ∖ {l})",
				Derive(func(d *Argument) {
					d.FixAs[Nat]("k")
					d.Show(
						"the minor on M and the finite set of columns K ∖ {k} expands along j",
						By(
							occupied,
							lowest,
							finM,
							finK,
							fock_space.FockMinorExpand.Read(minors).At(M, d.TermAs[Set[Nat]]("K ∖ {k}"), j),
							At(finite_set.FiniteDiff.Inst[Nat](), K, d.TermAs[Set[Nat]]("{k}"))))
				}))
			swapped := arg.Have(
				"expanding along r and then along j is minus expanding along j and then along r",
				"Σ_{k∈K} fock_sign(k, K) * B(r, k) * D(M, K ∖ {k}) = "+
					"-(Σ_{l∈K} fock_sign(l, K) * "+
					"    B(j, l) * "+
					"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * "+
					"    B(r, k) * "+
					"    D(M ∖ {j}, K ∖ {l} ∖ {k}))",
				By(
					finK,
					expanded,
					At(
						int_sum.Congruence.Inst[Nat](),
						K,
						arg.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, K) * B(r, k) * D(M, K ∖ {k})"),
						arg.TermAs[Fun[Nat, Int]]("λk:num. "+
							"    fock_sign(k, K) * "+
							"    B(r, k) * "+
							"    Σ_{l∈K ∖ {k}} fock_sign(l, K ∖ {k}) * "+
							"    B(j, l) * "+
							"    D(M ∖ {j}, K ∖ {k} ∖ {l})")),
					At(
						WedgeAntisymmetric,
						K,
						arg.TermAs[Fun[Nat, Int]]("λk:num. B(r, k)"),
						arg.TermAs[Fun[Nat, Int]]("λl:num. B(j, l)"),
						arg.TermAs[Fun[Set[Nat], Int]]("λS:set(num). D(M ∖ {j}, S)"))))
			arg.Cases(arg.Term("r = j"))
			arg.When(
				"r is the least row j: the double expansion is minus itself",
				func(b *Argument, same Fact) {
					b.Show(
						"so it vanishes, as r is a row of M",
						ByArith(
							finK,
							same,
							occupied,
							swapped,
							At(
								WedgeAntisymmetric,
								K,
								b.TermAs[Fun[Nat, Int]]("λk:num. B(j, k)"),
								b.TermAs[Fun[Nat, Int]]("λl:num. B(j, l)"),
								b.TermAs[Fun[Set[Nat], Int]]("λS:set(num). D(M ∖ {j}, S)"))))
				})
			arg.Otherwise(
				"r lies above j",
				func(b *Argument, other Fact) {
					inner := b.Have(
						"each inner sum expands along r on the rows M ∖ {j}",
						"∀l:num. "+
							"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * B(r, k) * D(M ∖ {j}, K ∖ {l} ∖ {k}) = "+
							"    COND(r ∈ M ∖ {j}, &0, fock_sign(r, M ∖ {j}) * D(insert(r, M ∖ {j}), K ∖ {l}))",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("l")
							d.Show(
								"the expansion along r on the rows M ∖ {j}, read at the finite set of columns K ∖ {l}",
								By(
									fewer.At(d.TermAs[Set[Nat]]("K ∖ {l}")),
									finK,
									At(finite_set.FiniteDiff.Inst[Nat](), K, d.TermAs[Set[Nat]]("{l}"))))
						}))
					b.Cases(b.Term("r ∈ M"))
					b.When(
						"r is a row of M, and so of M ∖ {j}",
						func(c *Argument, inM Fact) {
							kept := c.Have(
								"r is a row of M ∖ {j}",
								"r ∈ M ∖ {j}",
								BySets(other, inM))
							vanish := c.Have(
								"so every inner sum vanishes",
								"∀l:num. "+
									"    fock_sign(l, K) * "+
									"    B(j, l) * "+
									"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * "+
									"    B(r, k) * "+
									"    D(M ∖ {j}, K ∖ {l} ∖ {k}) = "+
									"    int_of_num(0) * B(j, l)",
								Derive(func(d *Argument) {
									l := d.FixAs[Nat]("l")
									d.Show(
										"the inner sum at l is 0",
										ByArith(kept, inner.At(l)))
								}))
							c.Show(
								"and the whole sum is 0",
								ByArith(
									finK,
									inM,
									vanish,
									swapped,
									At(
										int_sum.Congruence.Inst[Nat](),
										K,
										c.TermAs[Fun[Nat, Int]]("λl:num. "+
											"    fock_sign(l, K) * "+
											"    B(j, l) * "+
											"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * "+
											"    B(r, k) * "+
											"    D(M ∖ {j}, K ∖ {l} ∖ {k})"),
										c.TermAs[Fun[Nat, Int]]("λl:num. int_of_num(0) * B(j, l)")),
									At(
										int_sum.ScalarLeft.Inst[Nat](),
										c.TermAs[Int]("int_of_num(0)"),
										K,
										c.TermAs[Fun[Nat, Int]]("λl:num. B(j, l)"))))
						})
					b.Otherwise(
						"r is not a row of M",
						func(c *Argument, outside Fact) {
							placed := c.Have(
								"putting r among the rows keeps j the least row, and taking j out leaves the rows of M ∖ {j} and r",
								"r ∉ M ∖ {j} ∧ j ∈ insert(r, M) ∧ insert(r, M) ∖ {j} = insert(r, M ∖ {j})",
								BySets(other, outside, occupied))
							lowestUp := c.Have(
								"j is the least row with r among the rows",
								"∀i:num. i ∈ insert(r, M) ⇒ j ≤ i",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									added := d.Assume()
									either := d.Have(
										"i is a row of M or is r",
										"i ∈ M ∨ i = r",
										BySets(added))
									d.Show(
										"j lies below every row of M and below r",
										ByArith(above, lowest, either))
								}))
							atLeast := c.Have(
								"the minor with r among the rows expands along its least row j",
								"D(insert(r, M), K) = Σ_{l∈K} fock_sign(l, K) * B(j, l) * D(insert(r, M ∖ {j}), K ∖ {l})",
								By(
									finM,
									finK,
									placed,
									lowestUp,
									fock_space.FockMinorExpand.Read(minors).At(c.TermAs[Set[Nat]]("insert(r, M)"), K, j),
									At(finite_set.FiniteInsert.Inst[Nat](), r, M)))
							factored := c.Have(
								"each inner sum is the minor on M ∖ {j} with r among the rows, signed",
								"∀l:num. "+
									"    fock_sign(l, K) * "+
									"    B(j, l) * "+
									"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * "+
									"    B(r, k) * "+
									"    D(M ∖ {j}, K ∖ {l} ∖ {k}) = "+
									"    fock_sign(r, M ∖ {j}) * (fock_sign(l, K) * B(j, l) * D(insert(r, M ∖ {j}), K ∖ {l}))",
								Derive(func(d *Argument) {
									l := d.FixAs[Nat]("l")
									d.Show(
										"as r is not a row of M ∖ {j}",
										ByArith(placed, inner.At(l)))
								}))
							flipped := c.Have(
								"j lies below r, so taking j out turns over the sign of r",
								"fock_sign(r, M ∖ {j}) = -fock_sign(r, M)",
								ByArith(above, other, finM, occupied, At(fock_space.SignDelete, M, j, r)))
							c.Show(
								"so the sum is the signed minor with r among the rows",
								ByArith(
									outside,
									finK,
									factored,
									atLeast,
									flipped,
									swapped,
									At(
										int_sum.Congruence.Inst[Nat](),
										K,
										c.TermAs[Fun[Nat, Int]]("λl:num. "+
											"    fock_sign(l, K) * "+
											"    B(j, l) * "+
											"    Σ_{k∈K ∖ {l}} fock_sign(k, K ∖ {l}) * "+
											"    B(r, k) * "+
											"    D(M ∖ {j}, K ∖ {l} ∖ {k})"),
										c.TermAs[Fun[Nat, Int]]("λl:num. "+
											"    fock_sign(r, M ∖ {j}) * (fock_sign(l, K) * B(j, l) * D(insert(r, M ∖ {j}), K ∖ {l}))")),
									At(
										int_sum.ScalarLeft.Inst[Nat](),
										c.TermAs[Int]("fock_sign(r, M ∖ {j})"),
										K,
										c.TermAs[Fun[Nat, Int]]("λl:num. fock_sign(l, K) * B(j, l) * D(insert(r, M ∖ {j}), K ∖ {l})"))))
						})
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			B *Arrow2[Nat, Nat, Int],
			D *Arrow2[Set[Nat], Set[Nat], Int],
			minors Fact,
			N, J *Expr[Set[Nat]],
			m *Expr[Nat],
			finN, finJ Fact,
		) {
			expansion := arg.Have(
				"the expansion along m holds on the rows N against every set of columns",
				Statement{
					Binders:    "∀K:set(num).",
					Hypotheses: []string{"finite(K)"},
					Conclusion: "Σ_{k∈K} fock_sign(k, K) * B(m, k) * D(N, K ∖ {k}) = " +
						"COND(m ∈ N, &0, fock_sign(m, N) * D(insert(m, N), K))",
				},
				ByInduction(finite_set.FiniteInductLeast, finN,
					Case(
						"with no rows, m lies below every row",
						Derive(func(e *Argument) {
							K := e.FixAs[Set[Nat]]("K")
							finK := e.Assume()
							e.Show(
								"so the expansion along m is the definition",
								By(
									minors,
									finite_set.FiniteRules,
									finK,
									e.Have(
										"m lies below every row of ∅",
										"∀i:num. i ∈ ∅ ⇒ m < i",
										BySets()),
									At(belowAll, B, D, e.TermAs[Set[Nat]]("∅"), K, m)))
						})),
					Case(
						"take the least row j of M",
						Derive(func(e *Argument) {
							M := e.FixAs[Set[Nat]]("M")
							j := e.FixAs[Nat]("j")
							facts := e.Conjuncts(
								e.Assume(),
								"M is finite",
								"j is a row of M",
								"no row of M lies below j",
								"the expansion along m holds on the rows M ∖ {j}")
							lowest, ih := facts[:3], facts[3]
							K := e.FixAs[Set[Nat]]("K")
							finK := e.Assume()
							e.Cases(e.Term("m < j"))
							e.When(
								"m lies below j",
								func(g *Argument, below Fact) {
									g.Show(
										"so m lies below every row of M, where the expansion is the definition",
										By(
											minors,
											lowest[0],
											finK,
											g.Have(
												"m lies below every row of M",
												"∀i:num. i ∈ M ⇒ m < i",
												ByArith(below, lowest[2])),
											At(belowAll, B, D, M, K, m)))
								})
							e.Otherwise(
								"j lies at or below m",
								func(g *Argument, notBelow Fact) {
									g.Show(
										"so the expansion goes past the least row",
										By(
											minors,
											lowest[0],
											finK,
											lowest[1],
											lowest[2],
											g.Have(
												"j lies at or below m",
												"j ≤ m",
												ByArith(notBelow)),
											ih,
											At(pastLeast, B, D, M, K, j, m)))
								})
						}))))
			arg.Show(
				"read at the columns J",
				By(expansion.At(J), finJ))
		})
	}),
})}

// MinorCauchyBinet — the Cauchy–Binet formula for minors: where X = AB through the
// indices below n, the minor P of X on a set of rows I below n and a set of columns J of
// the same size is the sum over the sets M of indices below n of the minor of A on I and
// M times the minor of B on M and J. By induction on the rows, removing the least one.
// Expand the minor of A along the least row i of I: a term is a pair of a set M and an index m of
// it, or equally a set N and an index m below n vacant in it, m then put in. The sum
// over m of A(i, m) times the minor of B with the row m put in is the expansion of the
// minor of B along the row X(i, ·) of the product (RowExpansion), and exchanging the sums
// over N and the columns k leaves the hypothesis of induction at each column k, which
// puts back the expansion of P along i.
var MinorCauchyBinet = minorCauchyBinetThm{family.Add(registry.ProofEntry{
	Name: "MinorCauchyBinet",
	Key:  "prop_c744ac9f26f04a4",
	Build: family.Sections(Statement{
		Binders: "∀X A B:(num → num → int). ∀P D E:(set(num) → set(num) → int). ∀n:num. ∀I J:set(num).",
		Hypotheses: []string{
			"P(∅, ∅) = int_of_num(1)",
			"∀U V:set(num). ∀u:num. " +
				"    finite(U) ∧ finite(V) ∧ card(U) = card(V) ∧ u ∈ U ∧ (∀j:num. j ∈ U ⇒ u ≤ j) ⇒ " +
				"    P(U, V) = Σ_{k∈V} fock_sign(k, V) * X(u, k) * P(U ∖ {u}, V ∖ {k})",
			"fock_minor(A, D)",
			"fock_minor(B, E)",
			"∀i k:num. i < n ⇒ X(i, k) = Σ_{m<n} A(i, m) * B(m, k)",
			"I ∈ fock_cut(n)",
			"finite(J)",
			"card(I) = card(J)",
		},
		Conclusion: "P(I, J) = Σ_{M∈fock_cut(n)} D(I, M) * E(M, J)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		alongLeast := ctx.Lemma(Statement{
			Binders: "∀A:(num → num → int). " +
				"∀D E:(set(num) → set(num) → int). " +
				"∀n:num. " +
				"∀I J:set(num). " +
				"∀i:num.",
			Hypotheses: []string{
				"fock_minor(A, D)",
				"finite(I)",
				"i ∈ I",
				"∀j:num. j ∈ I ⇒ i ≤ j",
			},
			Conclusion: "Σ_{M∈fock_cut(n)} D(I, M) * E(M, J) = " +
				"Σ_{N∈fock_cut(n)} D(I ∖ {i}, N) * " +
				"Σ_{m<n} A(i, m) * " +
				"COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J))",
		}, func(arg *Argument, A *Arrow2[Nat, Nat, Int], D, E *Arrow2[Set[Nat], Set[Nat], Int], minors Fact,
			n *Expr[Nat], I, J *Expr[Set[Nat]], i *Expr[Nat], finI, occupied, lowest Fact) {
			split := arg.Have(
				"each term splits over the columns m of M, the minor on I expanded along its least row i",
				Statement{
					Binders:    "∀M:set(num).",
					Hypotheses: []string{"M ∈ fock_cut(n)"},
					Conclusion: "D(I, M) * E(M, J) = Σ_{m∈M} fock_sign(m, M) * A(i, m) * D(I ∖ {i}, M ∖ {m}) * E(M, J)",
				},
				Derive(func(d *Argument) {
					M := d.FixAs[Set[Nat]]("M")
					below := d.Assume()
					finM := d.Have(
						"M is finite",
						"finite(M)",
						BySets(below, fock_space.FockCutDef))
					d.Show(
						"the factor E(M, J) goes into the sum",
						ByArith(
							finI,
							finM,
							lowest,
							occupied,
							fock_space.FockMinorExpand.Read(minors).At(I, M, i),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("E(M, J)"),
								M,
								d.TermAs[Fun[Nat, Int]]("λm:num. fock_sign(m, M) * A(i, m) * D(I ∖ {i}, M ∖ {m})"))))
				}))
			inserted := arg.Have(
				"a term at a site m put into a state N where it is vacant is the term of N at m",
				Statement{
					Binders:    "∀m:num. ∀N:set(num).",
					Hypotheses: []string{"N ∈ fock_cut(n)"},
					Conclusion: "COND(m ∈ N, " +
						"    &0, " +
						"    fock_sign(m, insert(m, N)) * " +
						"    A(i, m) * " +
						"    D(I ∖ {i}, insert(m, N) ∖ {m}) * " +
						"    E(insert(m, N), J)) = " +
						"D(I ∖ {i}, N) * (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))",
				},
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					N := d.FixAs[Set[Nat]]("N")
					below := d.Assume()
					d.Cases(d.Term("m ∈ N"))
					d.When(
						"m is occupied in N",
						func(e *Argument, taken Fact) {
							e.Show(
								"both sides vanish",
								ByArith(taken))
						})
					d.Otherwise(
						"m is vacant in N",
						func(e *Argument, vacant Fact) {
							back := e.Have(
								"N is finite, and taking m out again gives N",
								"finite(N) ∧ insert(m, N) ∖ {m} = N",
								BySets(vacant, below, fock_space.FockCutDef))
							e.Show(
								"and no site of N below m changes the sign of m",
								ByArith(vacant, back, At(fock_space.FockSignInsert, N, m, m)))
						})
				}))
			paired := arg.Have(
				"the pairs of a state and one of its sites are the pairs of a site and a state where it is vacant",
				"Σ_{M∈fock_cut(n)} D(I, M) * E(M, J) = "+
					"Σ_{m<n} Σ_{N∈fock_cut(n)} COND(m ∈ N, &0, fock_sign(m, insert(m, N)) * A(i, m) * D(I ∖ {i}, insert(m, N) ∖ {m}) * E(insert(m, N), J))",
				By(
					split,
					At(
						int_sum.Congruence.Inst[Set[Nat]](),
						arg.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
						arg.TermAs[Fun[Set[Nat], Int]]("λM:set(num). D(I, M) * E(M, J)"),
						arg.TermAs[Fun[Set[Nat], Int]](
							"λM:set(num). Σ_{m∈M} fock_sign(m, M) * A(i, m) * D(I ∖ {i}, M ∖ {m}) * E(M, J)")),
					At(
						fock_space.FockCutSites,
						n,
						arg.TermAs[Fun2[Nat, Set[Nat], Int]](
							"λm:num. λM:set(num). fock_sign(m, M) * A(i, m) * D(I ∖ {i}, M ∖ {m}) * E(M, J)"))))
			bySite := arg.Have(
				"at each site m the terms are those of the states N",
				"∀m:num. "+
					"    Σ_{N∈fock_cut(n)} COND(m ∈ N, &0, fock_sign(m, insert(m, N)) * A(i, m) * D(I ∖ {i}, insert(m, N) ∖ {m}) * E(insert(m, N), J)) = "+
					"    Σ_{N∈fock_cut(n)} D(I ∖ {i}, N) * "+
					"    (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))",
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					d.Show(
						"term by term",
						By(
							inserted.At(m),
							At(
								int_sum.Congruence.Inst[Set[Nat]](),
								d.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
								d.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
									"    COND(m ∈ N, "+
									"        &0, "+
									"        fock_sign(m, insert(m, N)) * "+
									"        A(i, m) * "+
									"        D(I ∖ {i}, insert(m, N) ∖ {m}) * "+
									"        E(insert(m, N), J))"),
								d.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
									"    D(I ∖ {i}, N) * (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))"))))
				}))
			byState := arg.Have(
				"at each state N the factor D(I ∖ {i}, N) goes into the sum over the sites",
				"∀N:set(num). "+
					"    D(I ∖ {i}, N) * Σ_{m<n} A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)) = "+
					"    Σ_{m<n} D(I ∖ {i}, N) * (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))",
				Derive(func(d *Argument) {
					d.FixAs[Set[Nat]]("N")
					d.Show(
						"there are finitely many sites below n",
						By(
							At(num_segment.FiniteBelowStrict, n),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("D(I ∖ {i}, N)"),
								d.TermAs[Set[Nat]]("{m:num | m < n}"),
								d.TermAs[Fun[Nat, Int]](
									"λm:num. A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J))"))))
				}))
			arg.Show(
				"exchanging the sums over the sites and the states",
				ByArith(
					paired,
					bySite,
					byState,
					At(num_segment.FiniteBelowStrict, n),
					At(fock_space.FockCutFinite, n),
					At(
						int_sum.Congruence.Inst[Nat](),
						arg.TermAs[Set[Nat]]("{m:num | m < n}"),
						arg.TermAs[Fun[Nat, Int]]("λm:num. "+
							"    Σ_{N∈fock_cut(n)} COND(m ∈ N, &0, fock_sign(m, insert(m, N)) * A(i, m) * D(I ∖ {i}, insert(m, N) ∖ {m}) * E(insert(m, N), J))"),
						arg.TermAs[Fun[Nat, Int]]("λm:num. "+
							"    Σ_{N∈fock_cut(n)} D(I ∖ {i}, N) * "+
							"    (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))")),
					At(
						int_sum.Swap.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Set[Nat]]()),
						arg.TermAs[Set[Nat]]("{m:num | m < n}"),
						arg.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
						arg.TermAs[Fun2[Nat, Set[Nat], Int]]("λm:num. λN:set(num). "+
							"    D(I ∖ {i}, N) * (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))")),
					At(
						int_sum.Congruence.Inst[Set[Nat]](),
						arg.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
						arg.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
							"    D(I ∖ {i}, N) * Σ_{m<n} A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J))"),
						arg.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
							"    Σ_{m<n} D(I ∖ {i}, N) * (A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)))"))))
		})
		productRow := ctx.Lemma(Statement{
			Binders: "∀A B X:(num → num → int). ∀E:(set(num) → set(num) → int). ∀n i:num. ∀N J:set(num).",
			Hypotheses: []string{
				"fock_minor(B, E)",
				"finite(N)",
				"finite(J)",
				"∀k:num. X(i, k) = Σ_{m<n} A(i, m) * B(m, k)",
			},
			Conclusion: "Σ_{m<n} A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)) = " +
				"Σ_{k∈J} fock_sign(k, J) * X(i, k) * E(N, J ∖ {k})",
		}, func(
			arg *Argument,
			A, B, X *Arrow2[Nat, Nat, Int],
			E *Arrow2[Set[Nat], Set[Nat], Int],
			minors Fact,
			n, i *Expr[Nat],
			N, J *Expr[Set[Nat]],
			finN, finJ, product Fact,
		) {
			rows := arg.Have(
				"at each row m of B the minor with m put in expands along m",
				"∀m:num. "+
					"    A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J)) = "+
					"    A(i, m) * Σ_{k∈J} fock_sign(k, J) * (B(m, k) * E(N, J ∖ {k}))",
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					d.Show(
						"by the expansion along any row",
						ByArith(minors, finN, finJ, At(RowExpansion, B, E, N, J, m)))
				}))
			columns := arg.Have(
				"at each column k the sum over the rows m is X(i, k)",
				"∀k:num. "+
					"    fock_sign(k, J) * Σ_{m<n} A(i, m) * (B(m, k) * E(N, J ∖ {k})) = "+
					"    fock_sign(k, J) * (X(i, k) * E(N, J ∖ {k}))",
				Derive(func(d *Argument) {
					k := d.FixAs[Nat]("k")
					d.Show(
						"the factor E(N, J ∖ {k}) comes out of the sum",
						ByArith(
							product.At(k),
							At(num_segment.FiniteBelowStrict, n),
							At(
								int_sum.ScalarLeft.Inst[Nat](),
								d.TermAs[Int]("E(N, J ∖ {k})"),
								d.TermAs[Set[Nat]]("{m:num | m < n}"),
								d.TermAs[Fun[Nat, Int]]("λm:num. A(i, m) * B(m, k)"))))
				}))
			arg.Show(
				"exchanging the sums over the rows and the columns",
				ByArith(
					finJ,
					rows,
					columns,
					At(num_segment.FiniteBelowStrict, n),
					At(
						int_sum.Congruence.Inst[Nat](),
						arg.TermAs[Set[Nat]]("{m:num | m < n}"),
						arg.TermAs[Fun[Nat, Int]](
							"λm:num. A(i, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), J))"),
						arg.TermAs[Fun[Nat, Int]]("λm:num. A(i, m) * Σ_{k∈J} fock_sign(k, J) * (B(m, k) * E(N, J ∖ {k}))")),
					At(
						int_sum.Exchange.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
						arg.TermAs[Set[Nat]]("{m:num | m < n}"),
						J,
						arg.TermAs[Fun[Nat, Int]]("λm:num. A(i, m)"),
						arg.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J)"),
						arg.TermAs[Fun2[Nat, Nat, Int]]("λm k:num. B(m, k) * E(N, J ∖ {k})")),
					At(
						int_sum.Congruence.Inst[Nat](),
						J,
						arg.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * Σ_{m<n} A(i, m) * (B(m, k) * E(N, J ∖ {k}))"),
						arg.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * (X(i, k) * E(N, J ∖ {k}))"))))
		})
		return ctx.Theorem(headline, func(arg *Argument, X, A, B *Arrow2[Nat, Nat, Int],
			P, D, E *Arrow2[Set[Nat], Set[Nat], Int], n *Expr[Nat], I, J *Expr[Set[Nat]],
			unit, recursion, minorsD, minorsE, product, cut, finJ, sameCount Fact) {
			finI := arg.Have(
				"I is finite",
				"finite(I)",
				BySets(cut, fock_space.FockCutDef))
			formula := arg.Have(
				"the product formula holds on the rows I against every set of as many columns",
				"∀V:set(num). finite(V) ∧ card(I) = card(V) ⇒ P(I, V) = Σ_{M∈fock_cut(n)} D(I, M) * E(M, V)",
				ByInduction(finite_set.FiniteInductLeast, finI, Generalizing(cut),
					Case(
						"with no rows and no columns both sides are 1",
						Derive(func(e *Argument) {
							belowN := e.Assume()
							V := e.FixAs[Set[Nat]]("V")
							parts := e.Conjuncts(
								e.Assume(),
								"V is finite",
								"V has no columns")
							empty := e.Have(
								"V is empty",
								"V = ∅",
								ByArith(parts[0], parts[1], cardinality.CardClauses.Inst[Nat](), At(cardinality.CardEqZero, V)))
							single := e.Have(
								"with no rows only the empty set of columns counts",
								"∀M:set(num). D(∅, M) * E(M, ∅) = COND(M = ∅, E(M, ∅), &0)",
								Derive(func(f *Argument) {
									M := f.FixAs[Set[Nat]]("M")
									f.Cases(f.Term("M = ∅"))
									f.When(
										"M is empty",
										func(g *Argument, none Fact) {
											g.Show(
												"the minor of A on no rows and no columns is 1",
												ByArith(none, fock_space.FockMinorEmpty.Read(minorsD).At(M)))
										})
									f.Otherwise(
										"M is not empty",
										func(g *Argument, some Fact) {
											g.Show(
												"the minor of A on no rows and some columns is 0",
												ByArith(some, fock_space.FockMinorEmpty.Read(minorsD).At(M)))
										})
								}))
							e.Show(
								"so the sum is the minor of B on no rows and no columns",
								ByArith(
									unit,
									empty,
									belowN,
									fock_space.FockMinorEmpty.Read(minorsE).At(e.TermAs[Set[Nat]]("∅")),
									single,
									At(
										int_sum.Congruence.Inst[Set[Nat]](),
										e.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
										e.TermAs[Fun[Set[Nat], Int]]("λM:set(num). D(∅, M) * E(M, ∅)"),
										e.TermAs[Fun[Set[Nat], Int]]("λM:set(num). COND(M = ∅, E(M, ∅), int_of_num(0))")),
									At(
										int_sum.Delta.Inst[Set[Nat]](),
										e.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
										e.TermAs[Fun[Set[Nat], Int]]("λM:set(num). E(M, ∅)"),
										e.TermAs[Set[Nat]]("∅"))))
						})),
					Case(
						"expand along the least row u",
						Derive(func(e *Argument) {
							U := e.FixAs[Set[Nat]]("U")
							u := e.FixAs[Nat]("u")
							facts := e.Conjuncts(
								e.Assume(),
								"U is finite",
								"u is a row of U",
								"no row of U lies below u",
								"the product formula holds on the rows U ∖ {u} where they lie below n")
							lowest, ih := facts[:3], facts[3]
							belowN := e.Assume()
							V := e.FixAs[Set[Nat]]("V")
							parts := e.Conjuncts(
								e.Assume(),
								"V is finite",
								"V has as many columns as U has rows")
							bounded := e.Have(
								"U is a finite set of sites below n",
								"finite(U) ∧ (∀i:num. i ∈ U ⇒ i < n)",
								BySets(belowN, fock_space.FockCutDef))
							rest := e.Have(
								"U ∖ {u} is a state below n with one row fewer, and u lies below n",
								"card(U) = card(U ∖ {u}) + 1 ∧ U ∖ {u} ∈ fock_cut(n) ∧ u < n",
								ByArith(
									bounded,
									lowest[1],
									belowN,
									At(fock_space.FockRemoveSite, U, u),
									At(fock_space.FockCutRemove, U, u, n)))
							expanded := e.Have(
								"P expands along the least row u",
								"P(U, V) = Σ_{k∈V} fock_sign(k, V) * X(u, k) * P(U ∖ {u}, V ∖ {k})",
								By(bounded, lowest[1], lowest[2], parts[0], parts[1], recursion.At(U, V, u)))
							row := e.Have(
								"u lies below n, so X at the row u is the product of the rows of A and B",
								"∀k:num. X(u, k) = Σ_{m<n} A(u, m) * B(m, k)",
								Derive(func(f *Argument) {
									k := f.FixAs[Nat]("k")
									f.Show(
										"as u < n",
										By(rest, product.At(u, k)))
								}))
							fewer := e.Have(
								"at each column k of V the hypothesis of induction gives the minor of X with u and k struck out",
								Statement{
									Binders:    "∀k:num.",
									Hypotheses: []string{"k ∈ V"},
									Conclusion: "fock_sign(k, V) * X(u, k) * P(U ∖ {u}, V ∖ {k}) = " +
										"fock_sign(k, V) * X(u, k) * Σ_{N∈fock_cut(n)} D(U ∖ {u}, N) * E(N, V ∖ {k})",
								},
								Derive(func(f *Argument) {
									k := f.FixAs[Nat]("k")
									column := f.Assume()
									f.Show(
										"V ∖ {k} is finite with c columns",
										ByArith(
											column,
											parts[0],
											parts[1],
											rest,
											ih.At(f.TermAs[Set[Nat]]("V ∖ {k}")),
											At(fock_space.FockRemoveSite, V, k)))
								}))
							perState := e.Have(
								"at each state N below n the product row expands the minor of B",
								Statement{
									Binders:    "∀N:set(num).",
									Hypotheses: []string{"N ∈ fock_cut(n)"},
									Conclusion: "D(U ∖ {u}, N) * " +
										"Σ_{m<n} A(u, m) * " +
										"COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), V)) = " +
										"D(U ∖ {u}, N) * Σ_{k∈V} fock_sign(k, V) * X(u, k) * E(N, V ∖ {k})",
								},
								Derive(func(f *Argument) {
									N := f.FixAs[Set[Nat]]("N")
									below := f.Assume()
									finN := f.Have(
										"N is finite",
										"finite(N)",
										BySets(below, fock_space.FockCutDef))
									f.Show(
										"by the expansion along the product row",
										ByArith(minorsE, finN, parts[0], row, At(productRow, A, B, X, E, n, u, N, V)))
								}))
							e.Show(
								"exchanging the sums over the states and the columns puts back the expansion of P",
								ByArith(
									bounded,
									lowest[1],
									lowest[2],
									parts[0],
									minorsD,
									expanded,
									fewer,
									perState,
									At(fock_space.FockCutFinite, n),
									At(alongLeast, A, D, E, n, U, V, u),
									At(
										int_sum.Congruence.Inst[Set[Nat]](),
										e.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
										e.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
											"    D(U ∖ {u}, N) * Σ_{m<n} A(u, m) * COND(m ∈ N, &0, fock_sign(m, N) * E(insert(m, N), V))"),
										e.TermAs[Fun[Set[Nat], Int]]("λN:set(num). "+
											"    D(U ∖ {u}, N) * Σ_{k∈V} fock_sign(k, V) * X(u, k) * E(N, V ∖ {k})")),
									At(
										int_sum.Exchange.Inst(TypeBinder.BindA[Set[Nat]](), TypeBinder.BindB[Nat]()),
										e.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
										V,
										e.TermAs[Fun[Set[Nat], Int]]("λN:set(num). D(U ∖ {u}, N)"),
										e.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, V) * X(u, k)"),
										e.TermAs[Fun2[Set[Nat], Nat, Int]]("λN:set(num). λk:num. E(N, V ∖ {k})")),
									At(
										int_sum.Congruence.Inst[Nat](),
										V,
										e.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, V) * X(u, k) * P(U ∖ {u}, V ∖ {k})"),
										e.TermAs[Fun[Nat, Int]]("λk:num. "+
											"    fock_sign(k, V) * X(u, k) * Σ_{N∈fock_cut(n)} D(U ∖ {u}, N) * E(N, V ∖ {k})"))))
						}))))
			arg.Show(
				"read at the columns J",
				By(formula.At(J), finJ, sameCount))
		})
	}),
})}

// MinorsLowerUnitriangular — the minors of a lower unitriangular matrix are lower
// unitriangular on finite sets of sites: the diagonal minor is 1, and a nonzero minor on
// rows I and columns J has as many columns as rows and lies below I, J = I or the
// weight of J below the weight of I. By induction on the rows, removing the least row i
// and expanding along it: on the diagonal only the column i has X(i, k) ≠ 0, and a
// nonzero term at a column k has k ≤ i and a nonzero minor one row smaller.
var MinorsLowerUnitriangular = minorsLowerUnitriangularThm{family.Add(registry.ProofEntry{
	Name: "MinorsLowerUnitriangular",
	Key:  "prop_5d46a37e6212176f",
	Build: family.Theorem(Statement{
		Binders:    "∀X:(num → num → int). ∀D:(set(num) → set(num) → int).",
		Hypotheses: []string{"∀i k:num. X(i, k) ≠ &0 ⇒ k ≤ i", "∀i:num. X(i, i) = &1", "fock_minor(X, D)"},
		Conclusion: "(∀I:set(num). finite(I) ⇒ D(I, I) = &1) ∧ " +
			"(∀I J:set(num). " +
			"    finite(I) ∧ finite(J) ∧ D(I, J) ≠ &0 ⇒ " +
			"    card(J) = card(I) ∧ (J = I ∨ fock_weight(J) < fock_weight(I)))",
	}, func(
		a *Argument,
		X *Arrow2[Nat, Nat, Int],
		triangular, unit Fact,
		D *Arrow2[Set[Nat], Set[Nat], Int],
		minors Fact,
	) {
		byLeast := a.Have(
			"on every finite set of rows the diagonal minor is 1, and a nonzero minor lies below its rows",
			Statement{
				Binders:    "∀I:set(num).",
				Hypotheses: []string{"finite(I)"},
				Conclusion: "D(I, I) = &1 ∧ " +
					"(∀J:set(num). " +
					"    finite(J) ∧ D(I, J) ≠ &0 ⇒ card(J) = card(I) ∧ (J = I ∨ fock_weight(J) < fock_weight(I)))",
			},
			ByInduction(finite_set.FiniteInductLeast,
				Case(
					"with no rows the minor is 1 on no columns and 0 on any other set",
					By(fock_space.FockMinorEmpty.Read(minors))),
				Case(
					"expand along the least row i",
					Derive(func(e *Argument) {
						I := e.FixAs[Set[Nat]]("I")
						i := e.FixAs[Nat]("i")
						facts := e.Conjuncts(
							e.Assume(),
							"I is finite",
							"i is a row of I",
							"no row of I lies below i",
							"the diagonal minor on the rows I ∖ {i} is 1",
							"and a nonzero minor on them lies below them")
						lowest, ihDiagonal, ihSupport := facts[:3], facts[3], facts[4]
						rest := e.Have(
							"I has one row more than I ∖ {i}, and weighs 2i + 1 more",
							"card(I) = card(I ∖ {i}) + 1 ∧ fock_weight(I) = fock_weight(I ∖ {i}) + 2 * i + 1",
							ByArith(lowest[0], lowest[1], At(fock_space.FockRemoveSite, I, i)))
						diagonal := e.Have(
							"only the column i contributes to the diagonal minor",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k ∈ I"},
								Conclusion: "fock_sign(k, I) * X(i, k) * D(I ∖ {i}, I ∖ {k}) = " +
									"COND(k = i, int_of_num(1), int_of_num(0))",
							},
							Derive(func(f *Argument) {
								k := f.FixAs[Nat]("k")
								column := f.Assume()
								f.Cases(f.Term("k = i"))
								f.When(
									"k is the least row i",
									func(g *Argument, same Fact) {
										none := g.Have(
											"no row of I lies below i",
											"{j:num | j ∈ I ∧ j < i} = ∅",
											BySets(lowest[2], nat_order.NotLessThan))
										g.Show(
											"so the sign of i is 1, and so are X(i, i) and the diagonal minor on I ∖ {i}",
											ByArith(
												same,
												none,
												ihDiagonal,
												unit.At(i),
												At(fock_space.FockSignDef, i, I),
												cardinality.CardClauses,
												At(int_pow.PowClauses, g.TermAs[Int]("-1"))))
									})
								f.Otherwise(
									"k lies above i",
									func(g *Argument, other Fact) {
										g.Show(
											"so the entry X(i, k) is 0",
											ByArith(other, column, lowest[2], triangular.At(i, k)))
									})
							}))
						ones := e.Have(
							"so the diagonal minor on I is 1",
							"D(I, I) = &1",
							ByArith(
								lowest[0],
								lowest[1],
								lowest[2],
								diagonal,
								fock_space.FockMinorExpand.Read(minors).At(I, I, i),
								At(
									int_sum.Congruence.Inst[Nat](),
									I,
									e.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, I) * X(i, k) * D(I ∖ {i}, I ∖ {k})"),
									e.TermAs[Fun[Nat, Int]]("λk:num. COND(k = i, int_of_num(1), int_of_num(0))")),
								At(
									int_sum.Delta.Inst[Nat](),
									I,
									e.TermAs[Fun[Nat, Int]]("λk:num. int_of_num(1)"),
									i)))
						support := e.Have(
							"a nonzero minor on I lies below its rows",
							Statement{
								Binders:    "∀J:set(num).",
								Hypotheses: []string{"finite(J)", "D(I, J) ≠ &0"},
								Conclusion: "card(J) = card(I) ∧ (J = I ∨ fock_weight(J) < fock_weight(I))",
							},
							Derive(func(f *Argument) {
								J := f.FixAs[Set[Nat]]("J")
								held := f.Assume()
								k, term := f.Obtain(
									"some column k of J gives a nonzero term of the expansion along i",
									"∃k:num. k ∈ J ∧ fock_sign(k, J) * X(i, k) * D(I ∖ {i}, J ∖ {k}) ≠ &0",
									By(
										held,
										lowest[0],
										lowest[1],
										lowest[2],
										fock_space.FockMinorExpand.Read(minors).At(I, J, i),
										At(
											int_sum.Vanish,
											J,
											f.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * X(i, k) * D(I ∖ {i}, J ∖ {k})"))),
									Named("k"))
								smaller := f.Have(
									"so X(i, k) ≠ 0 puts k at or below i, and the minor on I ∖ {i} and J ∖ {k} is nonzero",
									"k ≤ i ∧ "+
										"finite(J ∖ {k}) ∧ "+
										"card(J ∖ {k}) = card(I ∖ {i}) ∧ "+
										"(J ∖ {k} = I ∖ {i} ∨ fock_weight(J ∖ {k}) < fock_weight(I ∖ {i}))",
									ByArith(term, held, triangular.At(i, k), ihSupport, At(fock_space.FockRemoveSite, J, k)))
								back := f.Have(
									"putting back the row i and the column k",
									"J ∖ {k} = I ∖ {i} ∧ k = i ⇒ J = I",
									BySets(term, lowest[1]))
								weighed := f.Have(
									"equal sets weigh the same",
									"J ∖ {k} = I ∖ {i} ⇒ fock_weight(J ∖ {k}) = fock_weight(I ∖ {i})",
									Basic())
								f.Show(
									"so J has as many sites as I, and J is I or weighs less",
									ByArith(back, weighed, smaller, rest, term, held, At(fock_space.FockRemoveSite, J, k)))
							}))
						e.Show(
							"so on the rows I the diagonal minor is 1, and a nonzero minor lies below them",
							By(ones, support))
					}))))
		a.Show(
			"so every diagonal minor is 1, and every nonzero minor lies below its rows",
			By(byLeast))
	}),
})}

// MinorsUpperUnitriangular — the minors of an upper unitriangular matrix are upper
// unitriangular on finite sets of sites: the diagonal minor is 1, and a nonzero minor on
// rows I and columns J has as many columns as rows and lies above I, I = J or the
// weight of I below the weight of J. By induction on the rows, removing the least row i
// and expanding along it: on the diagonal a column k above i leaves the rows I ∖ {i}
// heavier than the columns I ∖ {k}, where the minor vanishes, and a nonzero term at a
// column k has i ≤ k and a nonzero minor one row smaller.
var MinorsUpperUnitriangular = minorsUpperUnitriangularThm{family.Add(registry.ProofEntry{
	Name: "MinorsUpperUnitriangular",
	Key:  "prop_59fa676e534eacba",
	Build: family.Theorem(Statement{
		Binders:    "∀X:(num → num → int). ∀D:(set(num) → set(num) → int).",
		Hypotheses: []string{"∀i k:num. X(i, k) ≠ &0 ⇒ i ≤ k", "∀i:num. X(i, i) = &1", "fock_minor(X, D)"},
		Conclusion: "(∀I:set(num). finite(I) ⇒ D(I, I) = &1) ∧ " +
			"(∀I J:set(num). " +
			"    finite(I) ∧ finite(J) ∧ D(I, J) ≠ &0 ⇒ " +
			"    card(J) = card(I) ∧ (I = J ∨ fock_weight(I) < fock_weight(J)))",
	}, func(
		a *Argument,
		X *Arrow2[Nat, Nat, Int],
		triangular, unit Fact,
		D *Arrow2[Set[Nat], Set[Nat], Int],
		minors Fact,
	) {
		byLeast := a.Have(
			"on every finite set of rows the diagonal minor is 1, and a nonzero minor lies above its rows",
			Statement{
				Binders:    "∀I:set(num).",
				Hypotheses: []string{"finite(I)"},
				Conclusion: "D(I, I) = &1 ∧ " +
					"(∀J:set(num). " +
					"    finite(J) ∧ D(I, J) ≠ &0 ⇒ card(J) = card(I) ∧ (I = J ∨ fock_weight(I) < fock_weight(J)))",
			},
			ByInduction(finite_set.FiniteInductLeast,
				Case(
					"with no rows the minor is 1 on no columns and 0 on any other set",
					By(fock_space.FockMinorEmpty.Read(minors))),
				Case(
					"expand along the least row i",
					Derive(func(e *Argument) {
						I := e.FixAs[Set[Nat]]("I")
						i := e.FixAs[Nat]("i")
						facts := e.Conjuncts(
							e.Assume(),
							"I is finite",
							"i is a row of I",
							"no row of I lies below i",
							"the diagonal minor on the rows I ∖ {i} is 1",
							"and a nonzero minor on them lies above them")
						lowest, ihDiagonal, ihSupport := facts[:3], facts[3], facts[4]
						rest := e.Have(
							"I has one row more than I ∖ {i}, and weighs 2i + 1 more",
							"card(I) = card(I ∖ {i}) + 1 ∧ fock_weight(I) = fock_weight(I ∖ {i}) + 2 * i + 1",
							ByArith(lowest[0], lowest[1], At(fock_space.FockRemoveSite, I, i)))
						diagonal := e.Have(
							"only the column i contributes to the diagonal minor",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k ∈ I"},
								Conclusion: "fock_sign(k, I) * X(i, k) * D(I ∖ {i}, I ∖ {k}) = " +
									"COND(k = i, int_of_num(1), int_of_num(0))",
							},
							Derive(func(f *Argument) {
								k := f.FixAs[Nat]("k")
								column := f.Assume()
								f.Cases(f.Term("k = i"))
								f.When(
									"k is the least row i",
									func(g *Argument, same Fact) {
										none := g.Have(
											"no row of I lies below i",
											"{j:num | j ∈ I ∧ j < i} = ∅",
											BySets(lowest[2], nat_order.NotLessThan))
										g.Show(
											"so the sign of i is 1, and so are X(i, i) and the diagonal minor on I ∖ {i}",
											ByArith(
												same,
												none,
												ihDiagonal,
												unit.At(i),
												At(fock_space.FockSignDef, i, I),
												cardinality.CardClauses,
												At(int_pow.PowClauses, g.TermAs[Int]("-1"))))
									})
								f.Otherwise(
									"k lies above i",
									func(g *Argument, other Fact) {
										apart := g.Have(
											"striking out i or k leaves different sets",
											"I ∖ {i} ≠ I ∖ {k}",
											BySets(other, column))
										g.Show(
											"I ∖ {i} is heavier than I ∖ {k}, so the minor on them is 0",
											ByArith(
												other,
												column,
												lowest[0],
												lowest[2],
												apart,
												rest,
												ihSupport,
												At(fock_space.FockRemoveSite, I, k)))
									})
							}))
						ones := e.Have(
							"so the diagonal minor on I is 1",
							"D(I, I) = &1",
							ByArith(
								lowest[0],
								lowest[1],
								lowest[2],
								diagonal,
								fock_space.FockMinorExpand.Read(minors).At(I, I, i),
								At(
									int_sum.Congruence.Inst[Nat](),
									I,
									e.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, I) * X(i, k) * D(I ∖ {i}, I ∖ {k})"),
									e.TermAs[Fun[Nat, Int]]("λk:num. COND(k = i, int_of_num(1), int_of_num(0))")),
								At(
									int_sum.Delta.Inst[Nat](),
									I,
									e.TermAs[Fun[Nat, Int]]("λk:num. int_of_num(1)"),
									i)))
						support := e.Have(
							"a nonzero minor on I lies above its rows",
							Statement{
								Binders:    "∀J:set(num).",
								Hypotheses: []string{"finite(J)", "D(I, J) ≠ &0"},
								Conclusion: "card(J) = card(I) ∧ (I = J ∨ fock_weight(I) < fock_weight(J))",
							},
							Derive(func(f *Argument) {
								J := f.FixAs[Set[Nat]]("J")
								held := f.Assume()
								k, term := f.Obtain(
									"some column k of J gives a nonzero term of the expansion along i",
									"∃k:num. k ∈ J ∧ fock_sign(k, J) * X(i, k) * D(I ∖ {i}, J ∖ {k}) ≠ &0",
									By(
										held,
										lowest[0],
										lowest[1],
										lowest[2],
										fock_space.FockMinorExpand.Read(minors).At(I, J, i),
										At(
											int_sum.Vanish,
											J,
											f.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * X(i, k) * D(I ∖ {i}, J ∖ {k})"))),
									Named("k"))
								smaller := f.Have(
									"so X(i, k) ≠ 0 puts i at or below k, and the minor on I ∖ {i} and J ∖ {k} is nonzero",
									"i ≤ k ∧ "+
										"finite(J ∖ {k}) ∧ "+
										"card(J ∖ {k}) = card(I ∖ {i}) ∧ "+
										"(I ∖ {i} = J ∖ {k} ∨ fock_weight(I ∖ {i}) < fock_weight(J ∖ {k}))",
									ByArith(term, held, triangular.At(i, k), ihSupport, At(fock_space.FockRemoveSite, J, k)))
								back := f.Have(
									"putting back the row i and the column k",
									"I ∖ {i} = J ∖ {k} ∧ i = k ⇒ I = J",
									BySets(term, lowest[1]))
								weighed := f.Have(
									"equal sets weigh the same",
									"I ∖ {i} = J ∖ {k} ⇒ fock_weight(I ∖ {i}) = fock_weight(J ∖ {k})",
									Basic())
								f.Show(
									"so J has as many sites as I, and J is I or weighs more",
									ByArith(back, weighed, smaller, rest, term, held, At(fock_space.FockRemoveSite, J, k)))
							}))
						e.Show(
							"so on the rows I the diagonal minor is 1, and a nonzero minor lies above them",
							By(ones, support))
					}))))
		a.Show(
			"so every diagonal minor is 1, and every nonzero minor lies above its rows",
			By(byLeast))
	}),
})}

// PascalLeftInverse — the binomial minors P(I, J) = det[C(i + j, i)] on the sets of c sites
// of weight at most T have an integer left inverse there. Through the indices below T,
// C(i + j, i) = Σ_m C(i, m) C(j, m) (BinomialVandermonde), so by Cauchy–Binet
// (MinorCauchyBinet) P is the product of the minors Λ of the lower unitriangular binomial
// matrix C(i, m) and the minors Λᵀ of its transpose. Both are unitriangular for the
// weight (MinorsLowerUnitriangular, MinorsUpperUnitriangular), and the columns M of a
// nonzero Λ(I, M) at a set I of S again lie in S, so on S P is the product of two
// unitriangular matrices, each with an integer left inverse (UnitriangularInverse), and
// so has one (ProductLeftInverse).
var PascalLeftInverse = pascalLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "PascalLeftInverse",
	Key:  "prop_d9eac035b673d602",
	Build: family.Theorem(Statement{
		Binders:    "∀P:(set(num) → set(num) → int). ∀c T:num.",
		Hypotheses: []string{"fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P)"},
		Conclusion: "∃Q:(set(num) → set(num) → int). ∀I J:set(num). " +
			"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ⇒ " +
			"    Σ_{K∈«Blocks»(c, T)} Q(I, K) * P(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
		Abbrev: Abbrev{
			{Name: "Blocks", Text: "λc T:num. {S:set(num) | finite(S) ∧ card(S) = c ∧ fock_weight(S) ≤ T}"},
		},
	}, func(a *Argument, P *Arrow2[Set[Nat], Set[Nat], Int], c, T *Expr[Nat], minor Fact) {
		lowerMatrix := a.TermAs[Fun2[Nat, Nat, Int]]("λi m:num. int_of_num(binomial(i, m))")
		upperMatrix := a.TermAs[Fun2[Nat, Nat, Int]]("λm k:num. int_of_num(binomial(k, m))")
		D, minorsL := a.UnpackAs[Fun2[Set[Nat], Set[Nat], Int]](At(MinorsExist, lowerMatrix), "D")
		E, minorsU := a.UnpackAs[Fun2[Set[Nat], Set[Nat], Int]](At(MinorsExist, upperMatrix), "E")
		lowerEntries := a.Have(
			"C(i, k) vanishes past the diagonal",
			"∀i k:num. int_of_num(binomial(i, k)) ≠ int_of_num(0) ⇒ k ≤ i",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				k := d.FixAs[Nat]("k")
				nonzero := d.Assume()
				d.Show(
					"C(i, k) = 0 for i < k",
					By(
						d.Have(
							"C(i, k) is not 0",
							"binomial(i, k) ≠ 0",
							ByArith(nonzero)),
						At(binomial.EqZero, i, k),
						At(nat_order.NotLessThan, i, k)))
			}))
		unitDiagonal := a.Have(
			"and both are 1 on the diagonal",
			"∀i:num. int_of_num(binomial(i, i)) = int_of_num(1)",
			ByArith(binomial.Diagonal))
		lower := a.Have(
			"so the minors D are lower unitriangular",
			"(∀I:set(num). finite(I) ⇒ D(I, I) = &1) ∧ "+
				"(∀I J:set(num). "+
				"    finite(I) ∧ finite(J) ∧ D(I, J) ≠ &0 ⇒ "+
				"    card(J) = card(I) ∧ (J = I ∨ fock_weight(J) < fock_weight(I)))",
			By(lowerEntries, unitDiagonal, minorsL, At(MinorsLowerUnitriangular, lowerMatrix, D)))
		upper := a.Have(
			"and the minors E upper unitriangular",
			"(∀I:set(num). finite(I) ⇒ E(I, I) = &1) ∧ "+
				"(∀I J:set(num). "+
				"    finite(I) ∧ finite(J) ∧ E(I, J) ≠ &0 ⇒ "+
				"    card(J) = card(I) ∧ (I = J ∨ fock_weight(I) < fock_weight(J)))",
			By(lowerEntries, unitDiagonal, minorsU, At(MinorsUpperUnitriangular, upperMatrix, E)))
		inCut := a.Have(
			"every set of S is a state below T, weighing at most T",
			"∀K:set(num). K ∈ «Blocks»(c, T) ⇒ K ∈ fock_cut(T)",
			Derive(func(d *Argument) {
				K := d.FixAs[Set[Nat]]("K")
				parts := d.Conjuncts(
					d.Assume(),
					"K is finite",
					"K has c sites",
					"K weighs at most T")
				d.Show(
					"so K is a finite set of weight at most T ≤ 2T",
					By(
						parts[0],
						At(fock_space.FockCutWeight, K, T),
						d.Have(
							"K weighs at most 2T",
							"fock_weight(K) ≤ 2 * T",
							ByArith(parts[2]))))
			}))
		inside := a.Have(
			"S lies among the states below T",
			"«Blocks»(c, T) ⊆ fock_cut(T)",
			BySets(inCut))
		finS := a.Have(
			"so S is finite",
			"finite(«Blocks»(c, T))",
			By(inside, At(fock_space.FockCutFinite, T), finite_set.FiniteSubset))
		vandermonde := a.Have(
			"Vandermonde's identity below T, read in the integers",
			Statement{
				Binders:    "∀i k:num.",
				Hypotheses: []string{"i < T"},
				Conclusion: "int_of_num(binomial(i + k, i)) = " +
					"Σ_{m<T} int_of_num(binomial(i, m)) * int_of_num(binomial(k, m))",
			},
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				k := d.FixAs[Nat]("k")
				below := d.Assume()
				cast := d.Have(
					"the cast of a sum below T is the sum of the casts",
					"int_of_num(Σ_{m<T} binomial(i, m) * binomial(k, m)) = "+
						"Σ_{m<T} int_of_num(binomial(i, m)) * int_of_num(binomial(k, m))",
					By(
						At(num_segment.FiniteBelowStrict, T),
						d.Simplified(
							int_sum.IntOfNatSum.At(
								d.TermAs[Set[Nat]]("{m:num | m < T}"),
								d.TermAs[Fun[Nat, Nat]]("λm:num. binomial(i, m) * binomial(k, m)")),
							Fwd(int_embed.OfNumMul))))
				d.Show(
					"Vandermonde's identity in ℕ, carried across the cast",
					ByArith(cast, At(binomial.Vandermonde, T, i, k), below))
			}))
		factored := a.Have(
			"on S, P is the product of D and E",
			Statement{
				Binders:    "∀I J:set(num).",
				Hypotheses: []string{"I ∈ «Blocks»(c, T)", "J ∈ «Blocks»(c, T)"},
				Conclusion: "P(I, J) = Σ_{M∈«Blocks»(c, T)} D(I, M) * E(M, J)",
			},
			Derive(func(d *Argument) {
				I := d.FixAs[Set[Nat]]("I")
				J := d.FixAs[Set[Nat]]("J")
				held := d.Assume()
				guards := d.Have(
					"I is a state below T, J is finite, and both have c sites",
					"I ∈ fock_cut(T) ∧ finite(J) ∧ card(I) = card(J)",
					BySets(held, inCut))
				binet := d.Have(
					"by Cauchy–Binet through the indices below T",
					"P(I, J) = Σ_{M∈fock_cut(T)} D(I, M) * E(M, J)",
					By(
						fock_space.FockMinorEmpty.Read(minor),
						fock_space.FockMinorExpand.Read(minor),
						minorsL,
						minorsU,
						guards,
						vandermonde,
						At(
							MinorCauchyBinet,
							d.TermAs[Fun2[Nat, Nat, Int]]("λi k:num. int_of_num(binomial(i + k, i))"),
							lowerMatrix,
							upperMatrix,
							P,
							D,
							E,
							T,
							I,
							J)))
				sites := d.Have(
					"I is finite with c sites and weight at most T",
					"finite(I) ∧ card(I) = c ∧ fock_weight(I) ≤ T",
					BySets(held))
				outside := d.Have(
					"the states M below T outside S add nothing",
					"∀M:set(num). M ∈ fock_cut(T) ∧ M ∉ «Blocks»(c, T) ⇒ D(I, M) * E(M, J) = &0",
					Derive(func(e *Argument) {
						e.FixAs[Set[Nat]]("M")
						away := e.Assume()
						finM := e.Have(
							"M is finite",
							"finite(M)",
							BySets(away, fock_space.FockCutDef))
						vanish := e.Have(
							"D vanishes at I and M",
							"D(I, M) = &0",
							Derive(func(f *Argument) {
								nonzero := f.SupposeNot()
								below := f.Have(
									"else M has as many sites as I and lies below it",
									"card(M) = card(I) ∧ (M = I ∨ fock_weight(M) < fock_weight(I))",
									By(nonzero, finM, sites, lower))
								heavy := f.Have(
									"so M has c sites and weighs at most T",
									"card(M) = c ∧ fock_weight(M) ≤ T",
									ByArith(
										below,
										sites,
										f.Have(
											"equal sets weigh the same",
											"M = I ⇒ fock_weight(M) = fock_weight(I)",
											Basic())))
								f.Show(
									"and M would lie in S",
									BySets(heavy, away, finM))
							}))
						e.Show(
							"so the term is 0",
							ByArith(vanish))
					}))
				d.Show(
					"so the sum runs over S",
					By(
						binet,
						inside,
						outside,
						int_sum.Superset.At(
							d.TermAs[Set[Set[Nat]]]("«Blocks»(c, T)"),
							d.TermAs[Set[Set[Nat]]]("fock_cut(T)"),
							d.TermAs[Fun[Set[Nat], Int]]("λM:set(num). D(I, M) * E(M, J)"))))
			}))
		lowerOnS := a.Have(
			"on S, D is 1 on the diagonal and nonzero only towards lighter columns",
			"(∀I:set(num). I ∈ «Blocks»(c, T) ⇒ D(I, I) = int_of_num(1)) ∧ "+
				"(∀I J:set(num). "+
				"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ∧ D(I, J) ≠ int_of_num(0) ⇒ "+
				"    I = J ∨ fock_weight(J) < fock_weight(I))",
			BySets(lower))
		upperOnS := a.Have(
			"on S, E is 1 on the diagonal and nonzero only "+
				"towards heavier columns, lighter by T minus the weight",
			"(∀I:set(num). I ∈ «Blocks»(c, T) ⇒ E(I, I) = int_of_num(1)) ∧ "+
				"(∀I J:set(num). "+
				"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ∧ E(I, J) ≠ int_of_num(0) ⇒ "+
				"    I = J ∨ T - fock_weight(J) < T - fock_weight(I))",
			Derive(func(d *Argument) {
				diagonal := d.Have(
					"the diagonal",
					"∀I:set(num). I ∈ «Blocks»(c, T) ⇒ E(I, I) = int_of_num(1)",
					BySets(upper))
				offDiagonal := d.Have(
					"off the diagonal",
					Statement{
						Binders:    "∀I J:set(num).",
						Hypotheses: []string{"I ∈ «Blocks»(c, T)", "J ∈ «Blocks»(c, T)", "E(I, J) ≠ int_of_num(0)"},
						Conclusion: "I = J ∨ T - fock_weight(J) < T - fock_weight(I)",
					},
					Derive(func(e *Argument) {
						e.FixAs[Set[Nat]]("I")
						e.FixAs[Set[Nat]]("J")
						held := e.Assume()
						sites := e.Have(
							"I and J are finite, and J weighs at most T",
							"finite(I) ∧ finite(J) ∧ fock_weight(J) ≤ T",
							BySets(held))
						above := e.Have(
							"E is upper unitriangular",
							"I = J ∨ fock_weight(I) < fock_weight(J)",
							By(held, sites, upper))
						e.Cases(e.Term("I = J"))
						e.When(
							"on the diagonal",
							func(f *Argument, same Fact) {
								f.Show(
									"I = J",
									// Normalized: I = J makes the claim's left disjunct an identity, no refutation.
									By(Normalized, same))
							})
						e.Otherwise(
							"off it",
							func(f *Argument, other Fact) {
								f.Show(
									"J weighs more than I and at most T",
									ByArith(other, above, sites))
							})
					}))
				d.Show(
					"both",
					By(diagonal, offDiagonal))
			}))
		invL := a.Have(
			"so D has a left inverse on S",
			"∃Y:(set(num) → set(num) → int). ∀I J:set(num). "+
				"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ⇒ "+
				"    Σ_{K∈«Blocks»(c, T)} Y(I, K) * D(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
			By(
				finS,
				lowerOnS,
				At(
					matrix.UnitriangularInverse,
					a.TermAs[Set[Set[Nat]]]("«Blocks»(c, T)"),
					a.TermAs[Fun[Set[Nat], Nat]]("λK:set(num). fock_weight(K)"),
					D)))
		invU := a.Have(
			"and E has one",
			"∃Y:(set(num) → set(num) → int). ∀I J:set(num). "+
				"    I ∈ «Blocks»(c, T) ∧ J ∈ «Blocks»(c, T) ⇒ "+
				"    Σ_{K∈«Blocks»(c, T)} Y(I, K) * E(K, J) = COND(I = J, int_of_num(1), int_of_num(0))",
			By(
				finS,
				upperOnS,
				At(
					matrix.UnitriangularInverse,
					a.TermAs[Set[Set[Nat]]]("«Blocks»(c, T)"),
					a.TermAs[Fun[Set[Nat], Nat]]("λK:set(num). T - fock_weight(K)"),
					E)))
		a.Show(
			"so the product P has one",
			By(
				finS,
				factored,
				invL,
				invU,
				At(matrix.ProductLeftInverse, a.TermAs[Set[Set[Nat]]]("«Blocks»(c, T)"), D, E, P)))
	}),
})}
