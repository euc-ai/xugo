package fock_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/binomial_convolution"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// fockSignInsert — occupying a vacant site s flips the sign at a site r exactly when
// s lies below r: the occupied sites below r gain s in that case and are unchanged
// otherwise.
var fockSignInsert = fockSignInsertThm{family.Add(registry.ProofEntry{
	Name: "fockSignInsert",
	Key:  "prop_590edb09c44e8885",
	Build: family.Theorem(Statement{
		Binders:    "∀U:set(num). ∀s r:num.",
		Hypotheses: []string{"finite(U)", "s ∉ U"},
		Conclusion: "fock_sign(r, insert(s, U)) = COND(s < r, -fock_sign(r, U), fock_sign(r, U))",
	}, func(a *Argument, U *Expr[Set[Nat]], s, r *Expr[Nat], finite, vacant Fact) {
		a.Cases(a.Term("s < r"))
		a.When(
			"s lies below r and joins the occupied sites below r",
			func(b *Argument, below Fact) {
				joins := b.Have(
					"the occupied sites below r gain s",
					"{j:num | j ∈ insert(s, U) ∧ j < r} = insert(s, {j:num | j ∈ U ∧ j < r})",
					BySets(below))
				counted := b.Have(
					"so there is one more of them",
					"card({j:num | j ∈ insert(s, U) ∧ j < r}) = suc(card({j:num | j ∈ U ∧ j < r}))",
					By(
						joins,
						finite,
						vacant,
						cardinality.CardClauses,
						At(finite_set.FiniteRestrict.Inst[Nat](), U, b.TermAs[Set[Nat]]("λj:num. j < r"))))
				b.Show(
					"one more occupied site below r flips the sign",
					ByArith(
						below,
						counted,
						At(FockSignDef, r, U),
						At(FockSignDef, r, b.TermAs[Set[Nat]]("insert(s, U)")),
						At(int_pow.PowClauses, b.TermAs[Int]("-int_of_num(1)"))))
			})
		a.Otherwise(
			"s does not lie below r",
			func(b *Argument, above Fact) {
				same := b.Have(
					"the occupied sites below r are unchanged",
					"{j:num | j ∈ insert(s, U) ∧ j < r} = {j:num | j ∈ U ∧ j < r}",
					BySets(above))
				b.Show(
					"so is the sign",
					By(above, same, FockSignDef))
			})
	}),
})}

// fockSignSquare — a sign squares to one: it is a power of −1.
var fockSignSquare = fockSignSquareThm{family.Add(registry.ProofEntry{
	Name: "fockSignSquare",
	Key:  "prop_bf5f7432b5c2db73",
	Build: family.Theorem("∀r:num. ∀U:set(num). fock_sign(r, U) * fock_sign(r, U) = &1",
		func(a *Argument, r *Expr[Nat], U *Expr[Set[Nat]]) {
			a.Show(
				"the sign is 1 or −1",
				ByArith(
					At(FockSignDef, r, U),
					At(int_pow.NegOnePowValues, a.TermAs[Nat]("card({j:num | j ∈ U ∧ j < r})"))))
		}),
})}

// fockCreatedRecursion — the coefficient with a site r created on the output side
// expands along the least mode k as the coefficient itself does, with one extra term:
// the mode k creating at r gives C(r, k) times the coefficient without k. Expanding
// Y(J, b, U ∪ {r}, V) along k, the creation at r returns U; every other creation at a
// site s of U passes r and changes the sign at r by the factor −1; and a contraction
// leaves r created. When r is already occupied the coefficient is zero, and so is the
// right side: the only creation term whose output can still take r is the one at r,
// and it cancels the extra term.
var fockCreatedRecursion = fockCreatedRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockCreatedRecursion",
	Key:  "prop_86ae82fb38a8b931",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«created»(J, b, U, V) = " +
			"&binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V) - " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) + " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"Σ_{s∈V} &binomial(s + k, k) * " +
			"fock_sign(s, V) * " +
			"«created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
		Abbrev: Abbrev{
			{Name: "created", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ S, &0, fock_sign(r, S) * Y(K, t, insert(r, S), T))"},
			{Name: "creation", Text: "λs:num. " +
				"    &binomial(s, k) * " +
				"    fock_sign(s, insert(r, U)) * " +
				"    Y(J ∖ {k}, b - &s + &k, insert(r, U) ∖ {s}, V)"},
			{Name: "contraction", Text: "λs:num. " +
				"    &binomial(s + k, k) * fock_sign(s, V) * Y(J ∖ {k}, b + &(s + 1 + k), insert(r, U), V ∖ {s})"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		a.Cases(a.Term("r ∈ U"))
		a.Otherwise(
			"r is vacant in U: expand Y at U ∪ {r} along k",
			func(c *Argument, vacant Fact) {
				grown := c.Have(
					"U ∪ {r} is finite",
					"finite(insert(r, U))",
					By(finU, finite_set.FiniteInsert))
				expansion := c.Have(
					"the expansion along k at U ∪ {r}, with the creation at r split off",
					"Y(J, b, insert(r, U), V) = "+
						"«creation»(r) + Σ_{s∈U} «creation»(s) + (-&1) ^ (card(J) - 1 + k) * Σ_{s∈V} «contraction»(s)",
					By(
						FockModesExpand.Read(modes).At(J, c.TermAs[Set[Nat]]("insert(r, U)"), V, k, b),
						finJ,
						grown,
						finV,
						kIn,
						least,
						finU,
						vacant,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						At(monoidal.OneTurn, c.TermAs[Op[Int]]("int_add"), U, r, c.TermAs[Fun[Nat, Int]]("«creation»"))))
				returned := c.Have(
					"creating at r and removing r again returns U",
					"insert(r, U) ∖ {r} = U",
					BySets(vacant))
				atR := c.Have(
					"the creation at r",
					"«creation»(r) = &binomial(r, k) * fock_sign(r, U) * Y(J ∖ {k}, b - &r + &k, U, V)",
					ByArith(returned, finU, vacant, At(fockSignInsert, U, r, r)))
				moved := c.Have(
					"every other creation passes r, which flips the sign at r",
					"fock_sign(r, U) * Σ_{s∈U} «creation»(s) = "+
						"-&1 * Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					By(
						finU,
						At(int_sum.MatchScaled, U, c.TermAs[Fun[Nat, Int]]("«creation»"),
							c.TermAs[Fun[Nat, Int]](
								"λs:num. &binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"),
							c.TermAs[Int]("fock_sign(r, U)"), c.TermAs[Int]("-&1")),
						c.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ U"},
								Conclusion: "fock_sign(r, U) * «creation»(s) = " +
									"-&1 * (&binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V))",
							},
							Derive(func(d *Argument) {
								s := d.FixAs[Nat]("s")
								occupied := d.Assume()
								rest := d.Have(
									"U ∖ {s} is finite",
									"finite(U ∖ {s})",
									By(finU, At(finite_set.FiniteDiff, U, d.TermAs[Set[Nat]]("{s}"))))
								sites := d.Conjuncts(
									d.Have(
										"r and s are distinct sites, and s comes back to U ∖ {s} as U",
										"r ∉ U ∖ {s} ∧ "+
											"s ∉ U ∖ {s} ∧ "+
											"r ≠ s ∧ "+
											"insert(s, U ∖ {s}) = U ∧ "+
											"insert(r, U) ∖ {s} = insert(r, U ∖ {s})",
										BySets(occupied, vacant)),
									"r is vacant in U ∖ {s}",
									"s is vacant in U ∖ {s}",
									"r is not s",
									"putting s back gives U",
									"removing s commutes with creating r")
								term := d.TermAs[Int](
									"&binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, insert(r, U ∖ {s}), V)")
								d.Cases(d.Term("s < r"))
								d.When(
									"s lies below r: the sign at r flips",
									func(e *Argument, below Fact) {
										flip := e.Have(
											"the sign at r counts s",
											"fock_sign(r, U) = -fock_sign(r, U ∖ {s})",
											By(below, rest, sites[1], sites[3], At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {s}"), s, r)))
										e.Show(
											"the sign at s does not count r",
											ByArith(below, Scaled(term, flip), sites[0], sites[4], finU, vacant, At(fockSignInsert, U, r, s)))
									})
								d.Otherwise(
									"r lies below s: the sign at s flips",
									func(e *Argument, above Fact) {
										flip := e.Have(
											"the sign at s counts r",
											"fock_sign(s, insert(r, U)) = -fock_sign(s, U)",
											ByArith(above, sites[2], finU, vacant, At(fockSignInsert, U, r, s)))
										e.Show(
											"the sign at r does not count s",
											ByArith(
												above,
												Scaled(e.TermAs[Int]("&binomial(s, k) * "+
													"fock_sign(r, U) * "+
													"Y(J ∖ {k}, b - &s + &k, insert(r, U ∖ {s}), V)"), flip),
												sites[0],
												sites[4],
												rest,
												sites[1],
												sites[3],
												At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {s}"), s, r)))
									})
							}))))
				kept := c.Have(
					"a contraction leaves r created",
					"fock_sign(r, U) * Σ_{s∈V} «contraction»(s) = "+
						"Σ_{s∈V} &binomial(s + k, k) * fock_sign(s, V) * «created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					By(
						finV,
						At(
							int_sum.ScaleTermwise,
							V,
							c.TermAs[Fun[Nat, Int]]("«contraction»"),
							c.TermAs[Fun[Nat, Int]](
								"λs:num. &binomial(s + k, k) * fock_sign(s, V) * «created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"),
							c.TermAs[Int]("fock_sign(r, U)")),
						c.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ V"},
								Conclusion: "fock_sign(r, U) * «contraction»(s) = " +
									"&binomial(s + k, k) * fock_sign(s, V) * «created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
							},
							c.ForEach(func(s *Expr[Nat]) Action { return ByArith(vacant) }))))
				c.Show(
					"the creation at r is the extra term, as the sign at r squares to one",
					ByArith(
						vacant,
						Scaled(c.TermAs[Int]("fock_sign(r, U)"), expansion),
						Scaled(c.TermAs[Int]("fock_sign(r, U)"), atR),
						Scaled(c.TermAs[Int]("&binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V)"), At(fockSignSquare, r, U)),
						moved,
						Scaled(c.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), kept)))
			})
		a.When(
			"r is occupied in U: both sides vanish",
			func(c *Argument, occupied Fact) {
				contracted := c.Have(
					"no contraction term survives",
					"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"«created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = "+
						"&0",
					By(
						c.Have(
							"r stays occupied in every term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ V"},
								Conclusion: "&binomial(s + k, k) * " +
									"fock_sign(s, V) * " +
									"«created»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = " +
									"&0",
							},
							c.ForEach(func(s *Expr[Nat]) Action { return ByArith(occupied) })),
						int_sum.Vanish))
				term := c.TermAs[Fun[Nat, Int]](
					"λs:num. &binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)")
				others := c.Have(
					"no creation at another site of U leaves r vacant",
					"Σ_{s∈delete(U, r)} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"«created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) = "+
						"&0",
					By(
						c.Have(
							"r stays occupied after removing another site",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ delete(U, r)"},
								Conclusion: "&binomial(s, k) * fock_sign(s, U) * «created»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) = &0",
							},
							Derive(func(d *Argument) {
								d.Fix("s")
								other := d.Assume()
								stays := d.Have(
									"r is still occupied",
									"r ∈ U ∖ {s}",
									BySets(occupied, other))
								d.Show(
									"so the term vanishes",
									ByArith(stays))
							})),
						int_sum.Vanish))
				rest := c.Have(
					"U ∖ {r} is finite",
					"finite(U ∖ {r})",
					By(finU, At(finite_set.FiniteDiff, U, c.TermAs[Set[Nat]]("{r}"))))
				removed := c.Conjuncts(
					c.Have(
						"removing r and creating it again returns U",
						"r ∉ U ∖ {r} ∧ insert(r, U ∖ {r}) = U",
						BySets(occupied)),
					"r is vacant in U ∖ {r}",
					"creating r returns U")
				atR := c.Have(
					"the creation at r recovers the extra term",
					"&binomial(r, k) * fock_sign(r, U) * «created»(J ∖ {k}, b - &r + &k, U ∖ {r}, V) = "+
						"&binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V)",
					ByArith(
						removed[0],
						removed[1],
						rest,
						At(fockSignInsert, c.TermAs[Set[Nat]]("U ∖ {r}"), r, r),
						Scaled(c.TermAs[Int]("&binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V)"), At(fockSignSquare, r, U))))
				c.Show(
					"the creation at r cancels the extra term",
					ByArith(
						occupied,
						contracted,
						others,
						atR,
						finU,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						monoidal.Delete.Read(int_ring.MonoidalAdd).At(U, term, r)))
			})
	}),
})}

// fockAnnihilatedRecursion — the coefficient with a site r annihilated on the input
// side expands along the least mode k as the coefficient itself does, with the sign of
// the contractions reversed. Expanding Y(J, b, U, V ∖ {r}) along k, a creation leaves r
// annihilated; a contraction at a site s of V other than r passes r and changes the sign
// at r by the factor −1; and the contraction at r itself has nothing left to annihilate.
// When r is not occupied in V there is nothing to annihilate on either side.
var fockAnnihilatedRecursion = fockAnnihilatedRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockAnnihilatedRecursion",
	Key:  "prop_93baddaa2bdb2532",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«annihilated»(J, b, U, V) = " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) - " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"Σ_{s∈V} &binomial(s + k, k) * " +
			"fock_sign(s, V) * " +
			"«annihilated»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
		Abbrev: Abbrev{
			{Name: "annihilated", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ T, fock_sign(r, T) * Y(K, t, S, T ∖ {r}), &0)"},
			{Name: "contractionTerm", Text: "λs:num. " +
				"    &binomial(s + k, k) * fock_sign(s, V) * «annihilated»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		a.Cases(a.Term("r ∈ V"))
		a.Otherwise(
			"r is vacant in V: nothing is annihilated on either side",
			func(c *Argument, vacant Fact) {
				creations := c.Have(
					"after a creation r is still vacant",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ U"},
						Conclusion: "&binomial(s, k) * " +
							"fock_sign(s, U) * " +
							"«annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) = " +
							"&0",
					},
					c.ForEach(func(s *Expr[Nat]) Action { return ByArith(vacant) }))
				contractions := c.Have(
					"after a contraction r is still vacant",
					"∀s:num. s ∈ V ⇒ «contractionTerm»(s) = &0",
					Derive(func(d *Argument) {
						d.Fix("s")
						d.Assume()
						stays := d.Have(
							"r is vacant in V ∖ {s}",
							"r ∉ V ∖ {s}",
							BySets(vacant))
						d.Show(
							"so the term vanishes",
							ByArith(stays))
					}))
				c.Show(
					"both sums vanish",
					ByArith(
						vacant,
						At(int_sum.Vanish, U, c.TermAs[Fun[Nat, Int]](
							"λs:num. &binomial(s, k) * fock_sign(s, U) * «annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)")),
						creations,
						At(int_sum.Vanish, V, c.TermAs[Fun[Nat, Int]]("«contractionTerm»")),
						contractions))
			})
		a.When(
			"r is occupied in V: expand Y at V ∖ {r} along k",
			func(c *Argument, occupied Fact) {
				rest := c.Have(
					"V ∖ {r} is finite",
					"finite(V ∖ {r})",
					By(finV, At(finite_set.FiniteDiff, V, c.TermAs[Set[Nat]]("{r}"))))
				expansion := c.Have(
					"the expansion along k at V ∖ {r}",
					"Y(J, b, U, V ∖ {r}) = "+
						"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, V ∖ {r}) + "+
						"(-&1) ^ (card(J) - 1 + k) * "+
						"Σ_{s∈V ∖ {r}} &binomial(s + k, k) * "+
						"fock_sign(s, V ∖ {r}) * "+
						"Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s})",
					By(
						FockModesExpand.Read(modes).At(J, U, c.TermAs[Set[Nat]]("V ∖ {r}"), k, b),
						finJ,
						finU,
						rest,
						kIn,
						least))
				creationTermwise := c.Have(
					"a creation leaves r annihilated",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ U"},
						Conclusion: "fock_sign(r, V) * " +
							"(&binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, V ∖ {r})) = " +
							"&binomial(s, k) * fock_sign(s, U) * «annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					},
					c.ForEach(func(s *Expr[Nat]) Action { return ByArith(occupied) }))
				creations := c.Have(
					"the creation terms",
					"fock_sign(r, V) * "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y(J ∖ {k}, b - &s + &k, U ∖ {s}, V ∖ {r}) = "+
						"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					By(
						finU,
						creationTermwise,
						At(
							int_sum.ScaleTermwise,
							U,
							c.TermAs[Fun[Nat, Int]](
								"λs:num. &binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, V ∖ {r})"),
							c.TermAs[Fun[Nat, Int]](
								"λs:num. &binomial(s, k) * fock_sign(s, U) * «annihilated»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"),
							c.TermAs[Int]("fock_sign(r, V)"))))
				contractionTermwise := c.Have(
					"a contraction at another site s passes r, which flips the sign",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V ∖ {r}"},
						Conclusion: "fock_sign(r, V) * " +
							"(&binomial(s + k, k) * " +
							"    fock_sign(s, V ∖ {r}) * " +
							"    Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s})) = " +
							"-&1 * «contractionTerm»(s)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Nat]("s")
						other := d.Assume()
						restS := d.Have(
							"V ∖ {s} is finite",
							"finite(V ∖ {s})",
							By(finV, At(finite_set.FiniteDiff, V, d.TermAs[Set[Nat]]("{s}"))))
						sites := d.Conjuncts(
							d.Have(
								"r and s are distinct occupied sites of V",
								"r ∉ V ∖ {r} ∧ "+
									"s ∉ V ∖ {s} ∧ "+
									"r ≠ s ∧ "+
									"r ∈ V ∖ {s} ∧ "+
									"insert(r, V ∖ {r}) = V ∧ "+
									"insert(s, V ∖ {s}) = V ∧ "+
									"(V ∖ {r}) ∖ {s} = (V ∖ {s}) ∖ {r}",
								BySets(occupied, other)),
							"r is vacant in V ∖ {r}",
							"s is vacant in V ∖ {s}",
							"r is not s",
							"r stays occupied in V ∖ {s}",
							"putting r back gives V",
							"putting s back gives V",
							"the two removals commute")
						d.Cases(d.Term("s < r"))
						d.When(
							"s lies below r: the sign at r flips",
							func(e *Argument, below Fact) {
								flip := e.Have(
									"the sign at r counts s",
									"fock_sign(r, V) = -fock_sign(r, V ∖ {s})",
									By(below, restS, sites[1], sites[5], At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {s}"), s, r)))
								e.Show(
									"the sign at s does not count r",
									ByArith(
										below,
										Scaled(e.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(s, V ∖ {r}) * "+
											"Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s})"), flip),
										sites[3],
										sites[6],
										rest,
										sites[0],
										sites[4],
										At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {r}"), r, s)))
							})
						d.Otherwise(
							"r lies below s: the sign at s flips",
							func(e *Argument, above Fact) {
								flip := e.Have(
									"the sign at s counts r",
									"fock_sign(s, V) = -fock_sign(s, V ∖ {r})",
									ByArith(
										above,
										sites[2],
										rest,
										sites[0],
										sites[4],
										At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {r}"), r, s)))
								e.Show(
									"the sign at r does not count s",
									ByArith(
										above,
										Scaled(e.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(r, V) * "+
											"Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s})"), flip),
										sites[3],
										sites[6],
										restS,
										sites[1],
										sites[5],
										At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {s}"), s, r)))
							})
					}))
				contractions := c.Have(
					"the contraction terms at sites other than r",
					"fock_sign(r, V) * "+
						"Σ_{s∈V ∖ {r}} &binomial(s + k, k) * "+
						"fock_sign(s, V ∖ {r}) * "+
						"Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s}) = "+
						"-&1 * Σ_{s∈V ∖ {r}} «contractionTerm»(s)",
					By(
						rest,
						contractionTermwise,
						At(int_sum.MatchScaled, c.TermAs[Set[Nat]]("V ∖ {r}"),
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * "+
								"    fock_sign(s, V ∖ {r}) * "+
								"    Y(J ∖ {k}, b + &(s + 1 + k), U, (V ∖ {r}) ∖ {s})"),
							c.TermAs[Fun[Nat, Int]]("«contractionTerm»"),
							c.TermAs[Int]("fock_sign(r, V)"), c.TermAs[Int]("-&1"))))
				atR := c.Have(
					"the contraction at r has nothing left to annihilate",
					"«contractionTerm»(r) = &0",
					ByArith(c.Have(
						"r is vacant in V ∖ {r}",
						"r ∉ V ∖ {r}",
						BySets())))
				split := c.Have(
					"the contraction sum splits off r",
					"«contractionTerm»(r) + Σ_{s∈V ∖ {r}} «contractionTerm»(s) = Σ_{s∈V} «contractionTerm»(s)",
					By(
						c.Have(
							"removing r is deleting it",
							"V ∖ {r} = delete(V, r)",
							BySets()),
						finV,
						occupied,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						monoidal.Delete.Read(int_ring.MonoidalAdd).At(V, c.TermAs[Fun[Nat, Int]]("«contractionTerm»"), r)))
				c.Show(
					"collect the two sums",
					ByArith(
						occupied,
						Scaled(c.TermAs[Int]("fock_sign(r, V)"), expansion),
						creations,
						Scaled(c.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contractions),
						atR,
						split))
			})
	}),
})}

// fockContractedRecursion — the sum of single contractions of a site r against the
// modes of J expands along the least mode k as the coefficient with r created does.
// The contraction with k itself is C(r, k) times the coefficient without k, its sign
// being one as no mode of J lies below k. Every other mode q lies above k, so its sign
// in J is the opposite of its sign in J ∖ {k}; expanding the coefficient without q
// along k and exchanging the sums over q and over the sites gives the contractions of
// r against J ∖ {k} inside the expansion along k.
var fockContractedRecursion = fockContractedRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockContractedRecursion",
	Key:  "prop_4cfe71363bb6fe56",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«contracted»(J, b, U, V) = " +
			"&binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V) - " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) + " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"Σ_{s∈V} &binomial(s + k, k) * " +
			"fock_sign(s, V) * " +
			"«contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
		Abbrev: Abbrev{
			{Name: "contracted", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    Σ_{q∈K} fock_sign(q, K) * &binomial(r, q) * Y(K ∖ {q}, t - &r + &q, S, T)"},
			{Name: "single", Text: "λq:num. fock_sign(q, J) * &binomial(r, q) * Y(J ∖ {q}, b - &r + &q, U, V)"},
			{Name: "createdPair", Text: "λq:num. λs:num. " +
				"    &binomial(s, k) * " +
				"    fock_sign(s, U) * " +
				"    (fock_sign(q, J ∖ {k}) * " +
				"        &binomial(r, q) * " +
				"        Y((J ∖ {k}) ∖ {q}, b - &s + &k - &r + &q, U ∖ {s}, V))"},
			{Name: "contractedPair", Text: "λq:num. λs:num. " +
				"    &binomial(s + k, k) * " +
				"    fock_sign(s, V) * " +
				"    (fock_sign(q, J ∖ {k}) * " +
				"        &binomial(r, q) * " +
				"        Y((J ∖ {k}) ∖ {q}, b + &(s + 1 + k) - &r + &q, U, V ∖ {s}))"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		others := a.TermAs[Set[Nat]]("J ∖ {k}")
		rest := a.Conjuncts(
			GroupPremises(finJ, kIn, At(FockRemoveSite, J, k)),
			"J ∖ {k} is finite",
			"J has one mode more than J ∖ {k}",
			"and weighs 2k + 1 more",
			"and its sites sum to k more")
		split := a.Have(
			"the contraction with k splits off",
			"«contracted»(J, b, U, V) = «single»(k) + Σ_{q∈J ∖ {k}} «single»(q)",
			By(
				a.Have(
					"removing k is deleting it",
					"J ∖ {k} = delete(J, k)",
					BySets()),
				finJ,
				kIn,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				monoidal.Delete.Read(int_ring.MonoidalAdd).At(J, a.TermAs[Fun[Nat, Int]]("«single»"), k)))
		below := a.Have(
			"no mode of J lies below k",
			"{j:num | j ∈ J ∧ j < k} = ∅",
			BySets(least, nat_order.NotLessThan))
		atK := a.Have(
			"the contraction with k has sign one",
			"«single»(k) = &binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V)",
			ByArith(
				below,
				At(FockSignDef, k, J),
				cardinality.CardClauses,
				At(int_pow.PowClauses, a.TermAs[Int]("-int_of_num(1)"))))
		perMode := a.Have(
			"each other contraction, expanded along k",
			Statement{
				Binders:    "∀q:num.",
				Hypotheses: []string{"q ∈ J ∖ {k}"},
				Conclusion: "«single»(q) = " +
					"-&1 * (Σ_{s∈U} «createdPair»(q, s)) + (-&1) ^ (card(J) - 1 + k) * Σ_{s∈V} «contractedPair»(q, s)",
			},
			Derive(func(d *Argument) {
				q := d.FixAs[Nat]("q")
				other := d.Assume()
				modesQ := d.Conjuncts(
					d.Have(
						"k and q are distinct modes of J, and k is still the least mode of J ∖ {q}",
						"q ∈ J ∧ "+
							"k ≠ q ∧ "+
							"k ∈ J ∖ {q} ∧ "+
							"(∀i:num. i ∈ J ∖ {q} ⇒ k ≤ i) ∧ "+
							"k ∉ J ∖ {k} ∧ "+
							"insert(k, J ∖ {k}) = J ∧ "+
							"(J ∖ {q}) ∖ {k} = (J ∖ {k}) ∖ {q}",
						BySets(other, kIn, least)),
					"q is a mode of J",
					"k is not q",
					"k is a mode of J ∖ {q}",
					"no mode of J ∖ {q} lies below k",
					"k is not a mode of J ∖ {k}",
					"putting k back gives J",
					"the two removals commute")
				kBelowQ := d.Have(
					"k lies below q",
					"k < q",
					ByArith(modesQ[1], GroupPremises(modesQ[0], least.At(q))))
				withoutQ := d.Conjuncts(
					GroupPremises(finJ, modesQ[0], At(FockRemoveSite, J, q)),
					"J ∖ {q} is finite",
					"J has one mode more than J ∖ {q}",
					"and weighs 2q + 1 more",
					"and its sites sum to q more")
				withoutQK := d.Conjuncts(
					GroupPremises(withoutQ[0], modesQ[2], At(FockRemoveSite, d.TermAs[Set[Nat]]("J ∖ {q}"), k)),
					"J ∖ {q} ∖ {k} is finite",
					"J ∖ {q} has one mode more than J ∖ {q} ∖ {k}",
					"and weighs 2k + 1 more",
					"and its sites sum to k more")
				shift := d.TermAs[Int]("b - &r + &q")
				expansion := d.Have(
					"expand the coefficient without q along k",
					"Y(J ∖ {q}, b - &r + &q, U, V) = "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y((J ∖ {q}) ∖ {k}, b - &r + &q - &s + &k, U ∖ {s}, V) + "+
						"(-&1) ^ (card(J ∖ {q}) - 1 + k) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y((J ∖ {q}) ∖ {k}, b - &r + &q + &(s + 1 + k), U, V ∖ {s})",
					By(
						FockModesExpand.Read(modes).At(d.TermAs[Set[Nat]]("J ∖ {q}"), U, V, k, shift),
						withoutQ[0],
						finU,
						finV,
						modesQ[2],
						modesQ[3]))
				flip := d.Have(
					"the sign of q counts k",
					"fock_sign(q, J) = -fock_sign(q, J ∖ {k})",
					By(kBelowQ, modesQ[5], rest[0], modesQ[4], At(fockSignInsert, others, k, q)))
				parity := d.Have(
					"one mode fewer flips the parity",
					"(-int_of_num(1)) ^ (card(J) - 1 + k) = "+
						"-int_of_num(1) * (-int_of_num(1)) ^ (card(J ∖ {q}) - 1 + k)",
					By(
						d.Have(
							"J has one mode more than J ∖ {q}, which has a mode",
							"card(J) - 1 + k = suc(card(J ∖ {q}) - 1 + k)",
							ByArith(withoutQ[1], withoutQK[1])),
						At(int_pow.PowClauses, d.TermAs[Int]("-int_of_num(1)"))))
				scale := d.TermAs[Int]("fock_sign(q, J ∖ {k}) * &binomial(r, q)")
				created := d.Have(
					"the creations",
					"fock_sign(q, J ∖ {k}) * "+
						"&binomial(r, q) * "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y((J ∖ {q}) ∖ {k}, b - &r + &q - &s + &k, U ∖ {s}, V) = "+
						"Σ_{s∈U} «createdPair»(q, s)",
					By(
						finU,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ U"},
								Conclusion: "fock_sign(q, J ∖ {k}) * " +
									"&binomial(r, q) * " +
									"(&binomial(s, k) * fock_sign(s, U) * Y((J ∖ {q}) ∖ {k}, b - &r + &q - &s + &k, U ∖ {s}, V)) = " +
									"«createdPair»(q, s)",
							},
							d.ForEach(func(s *Expr[Nat]) Action { return ByArith(modesQ[6]) })),
						At(
							int_sum.ScaleTermwise,
							U,
							d.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s, k) * fock_sign(s, U) * Y((J ∖ {q}) ∖ {k}, b - &r + &q - &s + &k, U ∖ {s}, V)"),
							d.TermAs[Fun[Nat, Int]]("«createdPair»(q)"),
							scale)))
				contracted := d.Have(
					"the contractions",
					"fock_sign(q, J ∖ {k}) * "+
						"&binomial(r, q) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y((J ∖ {q}) ∖ {k}, b - &r + &q + &(s + 1 + k), U, V ∖ {s}) = "+
						"Σ_{s∈V} «contractedPair»(q, s)",
					By(
						finV,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ V"},
								Conclusion: "fock_sign(q, J ∖ {k}) * " +
									"&binomial(r, q) * " +
									"(&binomial(s + k, k) * " +
									"    fock_sign(s, V) * " +
									"    Y((J ∖ {q}) ∖ {k}, b - &r + &q + &(s + 1 + k), U, V ∖ {s})) = " +
									"«contractedPair»(q, s)",
							},
							d.ForEach(func(s *Expr[Nat]) Action { return ByArith(modesQ[6]) })),
						At(
							int_sum.ScaleTermwise,
							V,
							d.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * "+
								"    fock_sign(s, V) * "+
								"    Y((J ∖ {q}) ∖ {k}, b - &r + &q + &(s + 1 + k), U, V ∖ {s})"),
							d.TermAs[Fun[Nat, Int]]("«contractedPair»(q)"),
							scale)))
				d.Show(
					"the sign of q and the parity both flip",
					ByArith(
						Scaled(scale, expansion),
						Scaled(d.TermAs[Int]("&binomial(r, q) * Y(J ∖ {q}, b - &r + &q, U, V)"), flip),
						Scaled(d.TermAs[Int]("fock_sign(q, J ∖ {k}) * "+
							"&binomial(r, q) * "+
							"Σ_{s∈V} &binomial(s + k, k) * "+
							"fock_sign(s, V) * "+
							"Y((J ∖ {q}) ∖ {k}, b - &r + &q + &(s + 1 + k), U, V ∖ {s})"), parity),
						created,
						Scaled(d.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contracted)))
			}))
		summed := a.Have(
			"sum over the other modes",
			"Σ_{q∈J ∖ {k}} «single»(q) = "+
				"-&1 * (Σ_{q∈J ∖ {k}} Σ_{s∈U} «createdPair»(q, s)) + "+
				"(-&1) ^ (card(J) - 1 + k) * Σ_{q∈J ∖ {k}} Σ_{s∈V} «contractedPair»(q, s)",
			By(
				rest[0],
				perMode,
				int_sum.Congruence.At(
					others,
					a.TermAs[Fun[Nat, Int]](
						"«single»"),
					a.TermAs[Fun[Nat, Int]]("λq:num. "+
						"    -&1 * (Σ_{s∈U} «createdPair»(q, s)) + "+
						"    (-&1) ^ (card(J) - 1 + k) * Σ_{s∈V} «contractedPair»(q, s)")),
				At(int_sum.Combine, others,
					a.TermAs[Fun[Nat, Int]]("λq:num. Σ_{s∈U} «createdPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λq:num. Σ_{s∈V} «contractedPair»(q, s)"),
					a.TermAs[Int]("-&1"), a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"))))
		exchangedU := a.Have(
			"exchange the sums over modes and over the sites of U",
			"Σ_{q∈J ∖ {k}} Σ_{s∈U} «createdPair»(q, s) = Σ_{s∈U} Σ_{q∈J ∖ {k}} «createdPair»(q, s)",
			By(
				rest[0],
				finU,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				At(
					monoidal.Swap,
					a.TermAs[Op[Int]]("int_add"),
					others,
					U,
					a.TermAs[Fun2[Nat, Nat, Int]]("«createdPair»"))))
		exchangedV := a.Have(
			"exchange the sums over modes and over the sites of V",
			"Σ_{q∈J ∖ {k}} Σ_{s∈V} «contractedPair»(q, s) = Σ_{s∈V} Σ_{q∈J ∖ {k}} «contractedPair»(q, s)",
			By(
				rest[0],
				finV,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				At(
					monoidal.Swap,
					a.TermAs[Op[Int]]("int_add"),
					others,
					V,
					a.TermAs[Fun2[Nat, Nat, Int]]("«contractedPair»"))))
		creations := a.Have(
			"at each site of U the inner sum is the contraction of r against J ∖ {k}",
			"Σ_{s∈U} Σ_{q∈J ∖ {k}} «createdPair»(q, s) = "+
				"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ U"},
						Conclusion: "Σ_{q∈J ∖ {k}} «createdPair»(q, s) = " +
							"&binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					},
					Derive(func(e *Argument) {
						e.FixAs[Nat]("s")
						e.Assume()
						e.Show(
							"the inner sum carries the factor of the site",
							ByArith(
								rest[0],
								At(
									int_sum.ScaleTermwise,
									others,
									e.TermAs[Fun[Nat, Int]]("λq:num. "+
										"    fock_sign(q, J ∖ {k}) * "+
										"    &binomial(r, q) * "+
										"    Y((J ∖ {k}) ∖ {q}, b - &s + &k - &r + &q, U ∖ {s}, V)"),
									e.TermAs[Fun[Nat, Int]]("λq:num. «createdPair»(q, s)"),
									e.TermAs[Int]("&binomial(s, k) * fock_sign(s, U)"))))
					})),
				int_sum.Congruence.At(
					U,
					a.TermAs[Fun[Nat, Int]](
						"λs:num. Σ_{q∈J ∖ {k}} «createdPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λs:num. "+
						"    &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"))))
		contractions := a.Have(
			"at each site of V the inner sum is the contraction of r against J ∖ {k}",
			"Σ_{s∈V} Σ_{q∈J ∖ {k}} «contractedPair»(q, s) = "+
				"Σ_{s∈V} &binomial(s + k, k) * "+
				"fock_sign(s, V) * "+
				"«contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V"},
						Conclusion: "Σ_{q∈J ∖ {k}} «contractedPair»(q, s) = " +
							"&binomial(s + k, k) * fock_sign(s, V) * «contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					},
					Derive(func(e *Argument) {
						e.FixAs[Nat]("s")
						e.Assume()
						e.Show(
							"the inner sum carries the factor of the site",
							ByArith(
								rest[0],
								At(
									int_sum.ScaleTermwise,
									others,
									e.TermAs[Fun[Nat, Int]]("λq:num. "+
										"    fock_sign(q, J ∖ {k}) * "+
										"    &binomial(r, q) * "+
										"    Y((J ∖ {k}) ∖ {q}, b + &(s + 1 + k) - &r + &q, U, V ∖ {s})"),
									e.TermAs[Fun[Nat, Int]]("λq:num. «contractedPair»(q, s)"),
									e.TermAs[Int]("&binomial(s + k, k) * fock_sign(s, V)"))))
					})),
				int_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Int]](
						"λs:num. Σ_{q∈J ∖ {k}} «contractedPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λs:num. "+
						"    &binomial(s + k, k) * "+
						"    fock_sign(s, V) * "+
						"    «contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"))))
		a.Show(
			"collect the contraction with k and the exchanged sums",
			ByArith(
				split,
				atK,
				summed,
				exchangedU,
				creations,
				Scaled(a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), exchangedV),
				Scaled(a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contractions)))
	}),
})}

// FockAnnihilatorBracket — the annihilator of a site r anticommutes with a Fock mode
// coefficient up to single contractions. Annihilating r on the output side of Y(J, b, ·, ·)
// and, with the sign (−1)^|J|, on its input side differ by the sum over the modes k of J of
// C(r, k) times the coefficient without k, shifted by r − k and signed by the position
// of k in J. By induction on the number of modes: with none, both sides of the bracket
// are the identity at the same place, and otherwise the bracket and the contractions
// expand along the least mode by the same recursion.
var FockAnnihilatorBracket = fockAnnihilatorBracketThm{family.Add(registry.ProofEntry{
	Name: "FockAnnihilatorBracket",
	Key:  "prop_12f04da715369d8",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
		},
		Conclusion: "COND(r ∈ U, &0, fock_sign(r, U) * Y(J, b, insert(r, U), V)) - " +
			"(-&1) ^ card(J) * COND(r ∈ V, fock_sign(r, V) * Y(J, b, U, V ∖ {r}), &0) = " +
			"Σ_{k∈J} fock_sign(k, J) * &binomial(r, k) * Y(J ∖ {k}, b - &r + &k, U, V)",
		Abbrev: Abbrev{
			{Name: "created", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ S, &0, fock_sign(r, S) * Y(K, t, insert(r, S), T))"},
			{Name: "annihilated", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ T, fock_sign(r, T) * Y(K, t, S, T ∖ {r}), &0)"},
			{Name: "contracted", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    Σ_{q∈K} fock_sign(q, K) * &binomial(r, q) * Y(K ∖ {q}, t - &r + &q, S, T)"},
		},
	}, func(
		a *Argument,
		Y Term,
		J, U, V *Expr[Set[Nat]],
		b *Expr[Int],
		r *Expr[Nat],
		modes, finJ, finU, finV Fact,
	) {
		byCount := a.Have(
			"the bracket holds at every number of modes",
			Statement{
				Binders:    "∀n:num. ∀K W X:set(num). ∀t:int.",
				Hypotheses: []string{"card(K) = n", "finite(K)", "finite(W)", "finite(X)"},
				Conclusion: "«created»(K, t, W, X) - (-&1) ^ card(K) * «annihilated»(K, t, W, X) = " +
					"«contracted»(K, t, W, X)",
			},
			Derive(func(d *Argument) {
				d.Induct("n")
				d.Base(
					"with no modes both sides of the bracket are the identity at one place",
					func(e *Argument) {
						K := e.FixAs[Set[Nat]]("K")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						t := e.FixAs[Int]("t")
						parts := e.Conjuncts(
							e.Assume(),
							"K has no modes",
							"K is finite",
							"W is finite",
							"X is finite")
						empty := e.Have(
							"K is empty",
							"K = ∅",
							By(parts[1], parts[0], At(cardinality.CardEqZero, K)))
						e.Do(empty.Rw())
						nothing := e.Have(
							"there is nothing to contract",
							"«contracted»(∅, t, W, X) = &0",
							By(int_sum.IntSumClauses))
						even := e.Have(
							"no modes give the sign one",
							"(-int_of_num(1)) ^ card⟨A:num⟩(∅) = int_of_num(1)",
							ByArith(cardinality.CardClauses, At(int_pow.PowClauses, e.TermAs[Int]("-int_of_num(1)"))))
						removed := FockModesEmpty.Read(modes).At(t, W, e.TermAs[Set[Nat]]("X ∖ {r}"))
						e.Cases(e.Term("r ∈ W"))
						e.When(
							"r is occupied in W: it is never annihilated into W",
							func(g *Argument, occupied Fact) {
								g.Show(
									"both sides vanish",
									ByArith(
										occupied,
										nothing,
										even,
										removed,
										g.Have(
											"W is not X ∖ {r}",
											"W ≠ X ∖ {r}",
											BySets(occupied))))
							})
						e.Otherwise(
							"r is vacant in W",
							func(g *Argument, vacant Fact) {
								created := FockModesEmpty.Read(modes).At(t, g.TermAs[Set[Nat]]("insert(r, W)"), X)
								g.Cases(g.Term("insert(r, W) = X"))
								g.When(
									"creating r in W gives X: both sides are the identity at shift 0",
									func(h *Argument, grows Fact) {
										annihilating := h.Have(
											"annihilating r in X gives W",
											"r ∈ X ∧ W = X ∖ {r}",
											BySets(vacant, grows))
										sameSign := h.Have(
											"the signs at r in W and in X agree",
											"fock_sign(r, X) = fock_sign(r, W)",
											ByArith(grows, GroupPremises(parts[2], vacant, At(fockSignInsert, W, r, r))))
										sameIdentity := h.Have(
											"both coefficients are the identity at shift 0 on the diagonal",
											"Y(∅, t, insert(r, W), X) = Y(∅, t, W, X ∖ {r})",
											By(grows, annihilating, created, removed))
										h.Show(
											"so the two sides of the bracket agree",
											ByArith(
												vacant,
												annihilating,
												nothing,
												even,
												Scaled(h.TermAs[Int]("fock_sign(r, W)"), sameIdentity),
												Scaled(h.TermAs[Int]("Y(∅, t, W, X ∖ {r})"), sameSign)))
									})
								g.Otherwise(
									"creating r in W does not give X: both sides vanish",
									func(h *Argument, other Fact) {
										h.Cases(h.Term("r ∈ X"))
										h.When(
											"r is occupied in X, but annihilating it does not give W",
											func(m *Argument, inX Fact) {
												m.Show(
													"neither identity coefficient is reached",
													ByArith(
														vacant,
														nothing,
														even,
														created,
														removed,
														other,
														inX,
														m.Have(
															"W is not X ∖ {r}",
															"W ≠ X ∖ {r}",
															BySets(other, inX))))
											})
										h.Otherwise(
											"r is vacant in X as well",
											func(m *Argument, outX Fact) {
												m.Show(
													"neither identity coefficient is reached",
													ByArith(vacant, nothing, even, created, other, outX))
											})
									})
							})
					})
				d.Step(
					"expand the bracket and the contractions along the least mode",
					func(e *Argument, ih Fact) {
						K := e.FixAs[Set[Nat]]("K")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						t := e.FixAs[Int]("t")
						parts := e.Conjuncts(
							e.Assume(),
							"K has n + 1 modes",
							"K is finite",
							"W is finite",
							"X is finite")
						occupied := e.Have(
							"K has a mode",
							"∃m:num. m ∈ K",
							By(
								// Normalized: card = n + 1 reads through CardEqZero and MemberNotEmpty as the claim.
								Normalized,
								parts[1],
								parts[0],
								At(cardinality.CardEqZero, K),
								peano.SucNotZero,
								set_basic.MemberNotEmpty))
						k, least := e.Obtain(
							"so K has a least mode k",
							"∃k:num. k ∈ K ∧ (∀i:num. i ∈ K ⇒ k ≤ i)",
							By(occupied, At(nat_order.WellOrdering, e.Term("λm:num. m ∈ K")), nat_order.NotLessThan),
							Named("k"))
						lowest := e.Conjuncts(
							least,
							"k is a mode of K",
							"no mode of K lies below k")
						rest := e.Conjuncts(
							GroupPremises(parts[1], lowest[0], At(FockRemoveSite, K, k)),
							"K ∖ {k} is finite",
							"K has one mode more than K ∖ {k}",
							"and weighs 2k + 1 more",
							"and its sites sum to k more")
						count := e.Have(
							"K ∖ {k} has n modes",
							"card(K ∖ {k}) = n",
							ByArith(parts[0], rest[1]))
						parity := e.Have(
							"one mode more flips the sign of the bracket",
							"(-int_of_num(1)) ^ card(K) = -int_of_num(1) * (-int_of_num(1)) ^ card(K ∖ {k})",
							By(
								e.Have(
									"K has one mode more than K ∖ {k}",
									"card(K) = suc(card(K ∖ {k}))",
									ByArith(rest[1])),
								At(int_pow.PowClauses, e.TermAs[Int]("-int_of_num(1)"))))
						sign := e.TermAs[Int]("(-&1) ^ card(K)")
						creations := e.Have(
							"site by site over W, the hypothesis of induction",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ W"},
								Conclusion: "&binomial(s, k) * fock_sign(s, W) * «created»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + " +
									"(-&1) ^ card(K) * " +
									"(&binomial(s, k) * fock_sign(s, W) * «annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)) = " +
									"&binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)",
							},
							Derive(func(g *Argument) {
								s := g.FixAs[Nat]("s")
								g.Assume()
								smaller := g.Have(
									"W ∖ {s} is finite",
									"finite(W ∖ {s})",
									By(parts[2], At(finite_set.FiniteDiff, W, g.TermAs[Set[Nat]]("{s}"))))
								g.Show(
									"the bracket on K ∖ {k} is its contractions",
									ByArith(
										Scaled(g.TermAs[Int]("&binomial(s, k) * fock_sign(s, W)"),
											GroupPremises(count, rest[0], smaller, parts[3],
												ih.At(g.TermAs[Set[Nat]]("K ∖ {k}"), g.TermAs[Set[Nat]]("W ∖ {s}"), X,
													g.TermAs[Int]("t - &s + &k")))),
										Scaled(g.TermAs[Int]("&binomial(s, k) * "+
											"fock_sign(s, W) * "+
											"«annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"), parity)))
								_ = s
							}))
						contractions := e.Have(
							"site by site over X, the hypothesis of induction",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ X"},
								Conclusion: "&binomial(s + k, k) * " +
									"fock_sign(s, X) * " +
									"«created»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + " +
									"(-&1) ^ card(K) * " +
									"(&binomial(s + k, k) * " +
									"    fock_sign(s, X) * " +
									"    «annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})) = " +
									"&binomial(s + k, k) * fock_sign(s, X) * «contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})",
							},
							Derive(func(g *Argument) {
								s := g.FixAs[Nat]("s")
								g.Assume()
								smaller := g.Have(
									"X ∖ {s} is finite",
									"finite(X ∖ {s})",
									By(parts[3], At(finite_set.FiniteDiff, X, g.TermAs[Set[Nat]]("{s}"))))
								g.Show(
									"the bracket on K ∖ {k} is its contractions",
									ByArith(
										Scaled(g.TermAs[Int]("&binomial(s + k, k) * fock_sign(s, X)"),
											GroupPremises(count, rest[0], parts[2], smaller,
												ih.At(g.TermAs[Set[Nat]]("K ∖ {k}"), W, g.TermAs[Set[Nat]]("X ∖ {s}"),
													g.TermAs[Int]("t + &(s + 1 + k)")))),
										Scaled(g.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(s, X) * "+
											"«annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"), parity)))
								_ = s
							}))
						summedW := e.Have(
							"summed over W",
							"Σ_{s∈W} &binomial(s, k) * fock_sign(s, W) * «created»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + "+
								"(-&1) ^ card(K) * "+
								"Σ_{s∈W} &binomial(s, k) * "+
								"fock_sign(s, W) * "+
								"«annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) = "+
								"Σ_{s∈W} &binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)",
							ByArith(
								parts[2],
								creations,
								int_sum.Add.At(
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «created»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    (-&1) ^ card(K) * "+
											"    (&binomial(s, k) * fock_sign(s, W) * «annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X))")),
								int_sum.ScalarLeft.At(
									sign,
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)")),
								int_sum.Congruence.At(
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «created»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + "+
										"    (-&1) ^ card(K) * "+
										"    (&binomial(s, k) * fock_sign(s, W) * «annihilated»(K ∖ {k}, t - &s + &k, W ∖ {s}, X))"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. &binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"))))
						summedX := e.Have(
							"summed over X",
							"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«created»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + "+
								"(-&1) ^ card(K) * "+
								"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) = "+
								"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})",
							ByArith(
								parts[3],
								contractions,
								int_sum.Add.At(
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * fock_sign(s, X) * «created»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    (-&1) ^ card(K) * "+
											"    (&binomial(s + k, k) * "+
											"        fock_sign(s, X) * "+
											"        «annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}))")),
								int_sum.ScalarLeft.At(
									sign,
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * "+
										"    fock_sign(s, X) * "+
										"    «annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})")),
								int_sum.Congruence.At(
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * fock_sign(s, X) * «created»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + "+
										"    (-&1) ^ card(K) * "+
										"    (&binomial(s + k, k) * "+
										"        fock_sign(s, X) * "+
										"        «annihilated»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}))"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    &binomial(s + k, k) * "+
											"    fock_sign(s, X) * "+
											"    «contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"))))
						e.Show(
							"the three expansions along k match term by term",
							ByArith(
								GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockCreatedRecursion, Y, K, W, X, t, r, k)),
								Scaled(sign, GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockAnnihilatedRecursion, Y, K, W, X, t, r, k))),
								GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockContractedRecursion, Y, K, W, X, t, r, k)),
								summedW,
								Scaled(e.TermAs[Int]("(-&1) ^ (card(K) - 1 + k)"), summedX)))
					})
			}))
		a.Show(
			"read the bracket at the number of modes of J",
			By(byCount.At(a.TermAs[Nat]("card(J)"), J, U, V, b), finJ, finU, finV))
	}),
})}

// fockCreatorLeftRecursion — the coefficient with a site r annihilated on the output
// side, ⟨U| a_r† Y, expands along the least mode k with the sign of the creations
// reversed. Expanding Y(J, b, U ∖ {r}, V) along k, a creation at a site s of U other
// than r passes r and changes the sign at r by the factor −1, the creation at r itself
// would need r vacant, and a contraction leaves r in place. When r is vacant in U there
// is nothing to remove on either side.
var fockCreatorLeftRecursion = fockCreatorLeftRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockCreatorLeftRecursion",
	Key:  "prop_1314d7a43199cf56",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«removed»(J, b, U, V) = " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"Σ_{s∈V} &binomial(s + k, k) * " +
			"fock_sign(s, V) * " +
			"«removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) - " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «removed»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
		Abbrev: Abbrev{
			{Name: "removed", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ S, fock_sign(r, S) * Y(K, t, S ∖ {r}, T), &0)"},
			{Name: "creationTerm", Text: "λs:num. " +
				"    &binomial(s, k) * fock_sign(s, U) * «removed»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		a.Cases(a.Term("r ∈ U"))
		a.Otherwise(
			"r is vacant in U: nothing is removed on either side",
			func(c *Argument, vacant Fact) {
				creations := c.Have(
					"after a creation r is still vacant",
					"∀s:num. s ∈ U ⇒ «creationTerm»(s) = &0",
					Derive(func(d *Argument) {
						d.Fix("s")
						d.Assume()
						stays := d.Have(
							"r is vacant in U ∖ {s}",
							"r ∉ U ∖ {s}",
							BySets(vacant))
						d.Show(
							"so the term vanishes",
							ByArith(stays))
					}))
				contractions := c.Have(
					"after a contraction r is still vacant",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V"},
						Conclusion: "&binomial(s + k, k) * " +
							"fock_sign(s, V) * " +
							"«removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = " +
							"&0",
					},
					c.ForEach(func(s *Expr[Nat]) Action { return ByArith(vacant) }))
				c.Show(
					"both sums vanish",
					ByArith(
						vacant,
						At(int_sum.Vanish, U, c.TermAs[Fun[Nat, Int]]("«creationTerm»")),
						creations,
						At(int_sum.Vanish, V, c.TermAs[Fun[Nat, Int]](
							"λs:num. "+
								"    &binomial(s + k, k) * fock_sign(s, V) * «removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})")),
						contractions))
			})
		a.When(
			"r is occupied in U: expand Y at U ∖ {r} along k",
			func(c *Argument, occupied Fact) {
				rest := c.Have(
					"U ∖ {r} is finite",
					"finite(U ∖ {r})",
					By(finU, At(finite_set.FiniteDiff, U, c.TermAs[Set[Nat]]("{r}"))))
				expansion := c.Have(
					"the expansion along k at U ∖ {r}",
					"Y(J, b, U ∖ {r}, V) = "+
						"Σ_{s∈U ∖ {r}} &binomial(s, k) * "+
						"fock_sign(s, U ∖ {r}) * "+
						"Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V) + "+
						"(-&1) ^ (card(J) - 1 + k) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y(J ∖ {k}, b + &(s + 1 + k), U ∖ {r}, V ∖ {s})",
					By(
						FockModesExpand.Read(modes).At(J, c.TermAs[Set[Nat]]("U ∖ {r}"), V, k, b),
						finJ,
						rest,
						finV,
						kIn,
						least))
				creationTermwise := c.Have(
					"a creation at another site s passes r, which flips the sign",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ U ∖ {r}"},
						Conclusion: "fock_sign(r, U) * " +
							"(&binomial(s, k) * fock_sign(s, U ∖ {r}) * Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V)) = " +
							"-&1 * «creationTerm»(s)",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Nat]("s")
						other := d.Assume()
						restS := d.Have(
							"U ∖ {s} is finite",
							"finite(U ∖ {s})",
							By(finU, At(finite_set.FiniteDiff, U, d.TermAs[Set[Nat]]("{s}"))))
						sites := d.Conjuncts(
							d.Have(
								"r and s are distinct occupied sites of U",
								"r ∉ U ∖ {r} ∧ "+
									"s ∉ U ∖ {s} ∧ "+
									"r ≠ s ∧ "+
									"r ∈ U ∖ {s} ∧ "+
									"insert(r, U ∖ {r}) = U ∧ "+
									"insert(s, U ∖ {s}) = U ∧ "+
									"(U ∖ {r}) ∖ {s} = (U ∖ {s}) ∖ {r}",
								BySets(occupied, other)),
							"r is vacant in U ∖ {r}",
							"s is vacant in U ∖ {s}",
							"r is not s",
							"r stays occupied in U ∖ {s}",
							"putting r back gives U",
							"putting s back gives U",
							"the two removals commute")
						d.Cases(d.Term("s < r"))
						d.When(
							"s lies below r: the sign at r flips",
							func(e *Argument, below Fact) {
								flip := e.Have(
									"the sign at r counts s",
									"fock_sign(r, U) = -fock_sign(r, U ∖ {s})",
									By(below, restS, sites[1], sites[5], At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {s}"), s, r)))
								e.Show(
									"the sign at s does not count r",
									ByArith(
										below,
										Scaled(e.TermAs[Int]("&binomial(s, k) * "+
											"fock_sign(s, U ∖ {r}) * "+
											"Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V)"), flip),
										sites[3],
										sites[6],
										rest,
										sites[0],
										sites[4],
										At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {r}"), r, s)))
							})
						d.Otherwise(
							"r lies below s: the sign at s flips",
							func(e *Argument, above Fact) {
								flip := e.Have(
									"the sign at s counts r",
									"fock_sign(s, U) = -fock_sign(s, U ∖ {r})",
									ByArith(
										above,
										sites[2],
										rest,
										sites[0],
										sites[4],
										At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {r}"), r, s)))
								e.Show(
									"the sign at r does not count s",
									ByArith(
										above,
										Scaled(e.TermAs[Int]("&binomial(s, k) * "+
											"fock_sign(r, U) * "+
											"Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V)"), flip),
										sites[3],
										sites[6],
										restS,
										sites[1],
										sites[5],
										At(fockSignInsert, e.TermAs[Set[Nat]]("U ∖ {s}"), s, r)))
							})
					}))
				creations := c.Have(
					"the creation terms at sites other than r",
					"fock_sign(r, U) * "+
						"Σ_{s∈U ∖ {r}} &binomial(s, k) * "+
						"fock_sign(s, U ∖ {r}) * "+
						"Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V) = "+
						"-&1 * Σ_{s∈U ∖ {r}} «creationTerm»(s)",
					By(
						rest,
						creationTermwise,
						At(int_sum.MatchScaled, c.TermAs[Set[Nat]]("U ∖ {r}"),
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s, k) * fock_sign(s, U ∖ {r}) * Y(J ∖ {k}, b - &s + &k, (U ∖ {r}) ∖ {s}, V)"),
							c.TermAs[Fun[Nat, Int]]("«creationTerm»"),
							c.TermAs[Int]("fock_sign(r, U)"), c.TermAs[Int]("-&1"))))
				atR := c.Have(
					"the creation at r would need r vacant",
					"«creationTerm»(r) = &0",
					ByArith(c.Have(
						"r is vacant in U ∖ {r}",
						"r ∉ U ∖ {r}",
						BySets())))
				split := c.Have(
					"the creation sum splits off r",
					"«creationTerm»(r) + Σ_{s∈U ∖ {r}} «creationTerm»(s) = Σ_{s∈U} «creationTerm»(s)",
					By(
						c.Have(
							"removing r is deleting it",
							"U ∖ {r} = delete(U, r)",
							BySets()),
						finU,
						occupied,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						monoidal.Delete.Read(int_ring.MonoidalAdd).At(U, c.TermAs[Fun[Nat, Int]]("«creationTerm»"), r)))
				contractionTermwise := c.Have(
					"a contraction leaves r in place",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V"},
						Conclusion: "fock_sign(r, U) * " +
							"(&binomial(s + k, k) * fock_sign(s, V) * Y(J ∖ {k}, b + &(s + 1 + k), U ∖ {r}, V ∖ {s})) = " +
							"&binomial(s + k, k) * fock_sign(s, V) * «removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					},
					c.ForEach(func(s *Expr[Nat]) Action { return ByArith(occupied) }))
				contractions := c.Have(
					"the contraction terms",
					"fock_sign(r, U) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y(J ∖ {k}, b + &(s + 1 + k), U ∖ {r}, V ∖ {s}) = "+
						"Σ_{s∈V} &binomial(s + k, k) * fock_sign(s, V) * «removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					By(
						finV,
						contractionTermwise,
						At(
							int_sum.ScaleTermwise,
							V,
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * fock_sign(s, V) * Y(J ∖ {k}, b + &(s + 1 + k), U ∖ {r}, V ∖ {s})"),
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * fock_sign(s, V) * «removed»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"),
							c.TermAs[Int]("fock_sign(r, U)"))))
				c.Show(
					"collect the two sums",
					ByArith(
						occupied,
						Scaled(c.TermAs[Int]("fock_sign(r, U)"), expansion),
						creations,
						atR,
						split,
						Scaled(c.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contractions)))
			})
	}),
})}

// fockCreatorRightRecursion — the coefficient with a site r created on the input side,
// Y a_r† |V⟩, expands along the least mode k as the coefficient itself does, with the
// contractions reversed in sign and one extra term: the mode k contracting with r gives
// C(r + k, k) times the coefficient without k. Expanding Y(J, b, U, V ∪ {r}) along k, a
// creation leaves r in place; the contraction at r returns V; every other contraction at
// a site s of V passes r and changes the sign at r by the factor −1. When r is already
// occupied in V the coefficient is zero, and the contraction at r cancels the extra term.
var fockCreatorRightRecursion = fockCreatorRightRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockCreatorRightRecursion",
	Key:  "prop_f8dde52d24ced6ae",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«added»(J, b, U, V) = " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) + " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"(&binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V) - " +
			"    Σ_{s∈V} &binomial(s + k, k) * " +
			"    fock_sign(s, V) * " +
			"    «added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}))",
		Abbrev: Abbrev{
			{Name: "added", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ T, &0, fock_sign(r, T) * Y(K, t, S, insert(r, T)))"},
			{Name: "contraction", Text: "λs:num. " +
				"    &binomial(s + k, k) * " +
				"    fock_sign(s, insert(r, V)) * " +
				"    Y(J ∖ {k}, b + &(s + 1 + k), U, insert(r, V) ∖ {s})"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		sign := a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)")
		a.Cases(a.Term("r ∈ V"))
		a.Otherwise(
			"r is vacant in V: expand Y at V ∪ {r} along k",
			func(c *Argument, vacant Fact) {
				grown := c.Have(
					"V ∪ {r} is finite",
					"finite(insert(r, V))",
					By(finV, finite_set.FiniteInsert))
				expansion := c.Have(
					"the expansion along k at V ∪ {r}, with the contraction at r split off",
					"Y(J, b, U, insert(r, V)) = "+
						"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, insert(r, V)) + "+
						"(-&1) ^ (card(J) - 1 + k) * («contraction»(r) + Σ_{s∈V} «contraction»(s))",
					By(
						FockModesExpand.Read(modes).At(J, U, c.TermAs[Set[Nat]]("insert(r, V)"), k, b),
						finJ,
						finU,
						grown,
						kIn,
						least,
						finV,
						vacant,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						At(monoidal.OneTurn, c.TermAs[Op[Int]]("int_add"), V, r, c.TermAs[Fun[Nat, Int]]("«contraction»"))))
				returned := c.Have(
					"creating r and removing it again returns V",
					"insert(r, V) ∖ {r} = V",
					BySets(vacant))
				atR := c.Have(
					"the contraction at r",
					"«contraction»(r) = &binomial(r + k, k) * fock_sign(r, V) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)",
					ByArith(returned, finV, vacant, At(fockSignInsert, V, r, r)))
				creations := c.Have(
					"a creation leaves r created",
					"fock_sign(r, V) * "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y(J ∖ {k}, b - &s + &k, U ∖ {s}, insert(r, V)) = "+
						"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					By(
						finU,
						c.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ U"},
								Conclusion: "fock_sign(r, V) * " +
									"(&binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, insert(r, V))) = " +
									"&binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
							},
							c.ForEach(func(s *Expr[Nat]) Action { return ByArith(vacant) })),
						At(
							int_sum.ScaleTermwise,
							U,
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s, k) * fock_sign(s, U) * Y(J ∖ {k}, b - &s + &k, U ∖ {s}, insert(r, V))"),
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"),
							c.TermAs[Int]("fock_sign(r, V)"))))
				movedTermwise := c.Have(
					"every other contraction passes r, which flips the sign at r",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V"},
						Conclusion: "fock_sign(r, V) * «contraction»(s) = " +
							"-&1 * (&binomial(s + k, k) * fock_sign(s, V) * «added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}))",
					},
					Derive(func(d *Argument) {
						s := d.FixAs[Nat]("s")
						occupied := d.Assume()
						rest := d.Have(
							"V ∖ {s} is finite",
							"finite(V ∖ {s})",
							By(finV, At(finite_set.FiniteDiff, V, d.TermAs[Set[Nat]]("{s}"))))
						sites := d.Conjuncts(
							d.Have(
								"r and s are distinct sites, and s comes back to V ∖ {s} as V",
								"r ∉ V ∖ {s} ∧ "+
									"s ∉ V ∖ {s} ∧ "+
									"r ≠ s ∧ "+
									"insert(s, V ∖ {s}) = V ∧ "+
									"insert(r, V) ∖ {s} = insert(r, V ∖ {s})",
								BySets(occupied, vacant)),
							"r is vacant in V ∖ {s}",
							"s is vacant in V ∖ {s}",
							"r is not s",
							"putting s back gives V",
							"removing s commutes with creating r")
						d.Cases(d.Term("s < r"))
						d.When(
							"s lies below r: the sign at r flips",
							func(e *Argument, below Fact) {
								flip := e.Have(
									"the sign at r counts s",
									"fock_sign(r, V) = -fock_sign(r, V ∖ {s})",
									By(below, rest, sites[1], sites[3], At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {s}"), s, r)))
								e.Show(
									"the sign at s does not count r",
									ByArith(
										below,
										Scaled(e.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(s, V) * "+
											"Y(J ∖ {k}, b + &(s + 1 + k), U, insert(r, V ∖ {s}))"), flip),
										sites[0],
										sites[4],
										finV,
										vacant,
										At(fockSignInsert, V, r, s)))
							})
						d.Otherwise(
							"r lies below s: the sign at s flips",
							func(e *Argument, above Fact) {
								flip := e.Have(
									"the sign at s counts r",
									"fock_sign(s, insert(r, V)) = -fock_sign(s, V)",
									ByArith(above, sites[2], finV, vacant, At(fockSignInsert, V, r, s)))
								e.Show(
									"the sign at r does not count s",
									ByArith(
										above,
										Scaled(e.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(r, V) * "+
											"Y(J ∖ {k}, b + &(s + 1 + k), U, insert(r, V ∖ {s}))"), flip),
										sites[0],
										sites[4],
										rest,
										sites[1],
										sites[3],
										At(fockSignInsert, e.TermAs[Set[Nat]]("V ∖ {s}"), s, r)))
							})
					}))
				moved := c.Have(
					"the other contractions",
					"fock_sign(r, V) * Σ_{s∈V} «contraction»(s) = "+
						"-&1 * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"«added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					By(
						finV,
						movedTermwise,
						At(int_sum.MatchScaled, V, c.TermAs[Fun[Nat, Int]]("«contraction»"),
							c.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * fock_sign(s, V) * «added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"),
							c.TermAs[Int]("fock_sign(r, V)"), c.TermAs[Int]("-&1"))))
				c.Show(
					"the contraction at r is the extra term, as the sign at r squares to one",
					ByArith(
						vacant,
						Scaled(c.TermAs[Int]("fock_sign(r, V)"), expansion),
						creations,
						Scaled(c.TermAs[Int]("(-&1) ^ (card(J) - 1 + k) * fock_sign(r, V)"), atR),
						Scaled(c.TermAs[Int]("(-&1) ^ (card(J) - 1 + k) * "+
							"&binomial(r + k, k) * "+
							"Y(J ∖ {k}, b + &(r + 1 + k), U, V)"), At(fockSignSquare, r, V)),
						Scaled(sign, moved)))
			})
		a.When(
			"r is occupied in V: both sides vanish",
			func(c *Argument, occupied Fact) {
				created := c.Have(
					"no creation term survives",
					"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) = &0",
					By(
						c.Have(
							"r stays occupied in every term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ U"},
								Conclusion: "&binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) = &0",
							},
							c.ForEach(func(s *Expr[Nat]) Action { return ByArith(occupied) })),
						At(int_sum.Vanish, U, c.TermAs[Fun[Nat, Int]]("λs:num. "+
							"    &binomial(s, k) * fock_sign(s, U) * «added»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"))))
				term := c.TermAs[Fun[Nat, Int]]("λs:num. " +
					"    &binomial(s + k, k) * fock_sign(s, V) * «added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})")
				others := c.Have(
					"no contraction at another site of V leaves r vacant",
					"Σ_{s∈delete(V, r)} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"«added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = "+
						"&0",
					By(
						c.Have(
							"r stays occupied after removing another site",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ delete(V, r)"},
								Conclusion: "&binomial(s + k, k) * " +
									"fock_sign(s, V) * " +
									"«added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = " +
									"&0",
							},
							Derive(func(d *Argument) {
								d.Fix("s")
								other := d.Assume()
								stays := d.Have(
									"r is still occupied",
									"r ∈ V ∖ {s}",
									BySets(occupied, other))
								d.Show(
									"so the term vanishes",
									ByArith(stays))
							})),
						At(int_sum.Vanish, c.TermAs[Set[Nat]]("delete(V, r)"), term)))
				rest := c.Have(
					"V ∖ {r} is finite",
					"finite(V ∖ {r})",
					By(finV, At(finite_set.FiniteDiff, V, c.TermAs[Set[Nat]]("{r}"))))
				removed := c.Conjuncts(
					c.Have(
						"removing r and creating it again returns V",
						"r ∉ V ∖ {r} ∧ insert(r, V ∖ {r}) = V",
						BySets(occupied)),
					"r is vacant in V ∖ {r}",
					"creating r returns V")
				atR := c.Have(
					"the contraction at r recovers the extra term",
					"&binomial(r + k, k) * fock_sign(r, V) * «added»(J ∖ {k}, b + &(r + 1 + k), U, V ∖ {r}) = "+
						"&binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)",
					ByArith(
						removed[0],
						removed[1],
						rest,
						At(fockSignInsert, c.TermAs[Set[Nat]]("V ∖ {r}"), r, r),
						Scaled(
							c.TermAs[Int]("&binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)"),
							At(fockSignSquare, r, V))))
				contracted := c.Have(
					"only the contraction at r survives",
					"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"«added»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s}) = "+
						"&binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)",
					ByArith(
						others,
						atR,
						finV,
						occupied,
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						monoidal.Delete.Read(int_ring.MonoidalAdd).At(V, term, r)))
				c.Show(
					"the contraction at r cancels the extra term",
					ByArith(occupied, created, Scaled(sign, contracted)))
			})
	}),
})}

// fockCreatorContractedRecursion — the sum of the single contractions of a creator at
// the site r against the modes of J, the mode q contributing (−1)^q C(r + q, q) times the
// coefficient without q shifted by r + 1 + q, expands along the least mode k as the
// coefficient with r created on the input side does. The contraction with k has sign
// one; every other mode q lies above k, so its sign in J is the opposite of its sign in
// J ∖ {k}; expanding the coefficient without q along k and exchanging the sums over q and
// over the sites gives the contractions against J ∖ {k} inside the expansion along k.
var fockCreatorContractedRecursion = fockCreatorContractedRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockCreatorContractedRecursion",
	Key:  "prop_bf3ad1a041410e2a",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r k:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"k ∈ J",
			"∀i:num. i ∈ J ⇒ k ≤ i",
		},
		Conclusion: "«contracted»(J, b, U, V) = " +
			"(-int_of_num(1)) ^ k * &binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V) - " +
			"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V) + " +
			"(-&1) ^ (card(J) - 1 + k) * " +
			"Σ_{s∈V} &binomial(s + k, k) * " +
			"fock_sign(s, V) * " +
			"«contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
		Abbrev: Abbrev{
			{Name: "contracted", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    Σ_{q∈K} fock_sign(q, K) * " +
				"    (-int_of_num(1)) ^ q * " +
				"    &binomial(r + q, q) * " +
				"    Y(K ∖ {q}, t + &(r + 1 + q), S, T)"},
			{Name: "single", Text: "λq:num. " +
				"    fock_sign(q, J) * " +
				"    (-int_of_num(1)) ^ q * " +
				"    &binomial(r + q, q) * " +
				"    Y(J ∖ {q}, b + &(r + 1 + q), U, V)"},
			{Name: "createdPair", Text: "λq:num. λs:num. " +
				"    &binomial(s, k) * " +
				"    fock_sign(s, U) * " +
				"    (fock_sign(q, J ∖ {k}) * " +
				"        (-int_of_num(1)) ^ q * " +
				"        &binomial(r + q, q) * " +
				"        Y((J ∖ {k}) ∖ {q}, b - &s + &k + &(r + 1 + q), U ∖ {s}, V))"},
			{Name: "contractedPair", Text: "λq:num. λs:num. " +
				"    &binomial(s + k, k) * " +
				"    fock_sign(s, V) * " +
				"    (fock_sign(q, J ∖ {k}) * " +
				"        (-int_of_num(1)) ^ q * " +
				"        &binomial(r + q, q) * " +
				"        Y((J ∖ {k}) ∖ {q}, b + &(s + 1 + k) + &(r + 1 + q), U, V ∖ {s}))"},
		},
	}, func(a *Argument, Y Term, J, U, V *Expr[Set[Nat]], b *Expr[Int], r, k *Expr[Nat],
		modes, finJ, finU, finV, kIn, least Fact) {
		others := a.TermAs[Set[Nat]]("J ∖ {k}")
		rest := a.Conjuncts(
			GroupPremises(finJ, kIn, At(FockRemoveSite, J, k)),
			"J ∖ {k} is finite",
			"J has one mode more than J ∖ {k}",
			"and weighs 2k + 1 more",
			"and its sites sum to k more")
		split := a.Have(
			"the contraction with k splits off",
			"«contracted»(J, b, U, V) = «single»(k) + Σ_{q∈J ∖ {k}} «single»(q)",
			By(
				a.Have(
					"removing k is deleting it",
					"J ∖ {k} = delete(J, k)",
					BySets()),
				finJ,
				kIn,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				monoidal.Delete.Read(int_ring.MonoidalAdd).At(J, a.TermAs[Fun[Nat, Int]]("«single»"), k)))
		below := a.Have(
			"no mode of J lies below k",
			"{j:num | j ∈ J ∧ j < k} = ∅",
			BySets(least, nat_order.NotLessThan))
		atK := a.Have(
			"the contraction with k has sign one",
			"«single»(k) = (-int_of_num(1)) ^ k * &binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)",
			ByArith(
				below,
				At(FockSignDef, k, J),
				cardinality.CardClauses,
				At(int_pow.PowClauses, a.TermAs[Int]("-int_of_num(1)"))))
		perMode := a.Have(
			"each other contraction, expanded along k",
			Statement{
				Binders:    "∀q:num.",
				Hypotheses: []string{"q ∈ J ∖ {k}"},
				Conclusion: "«single»(q) = " +
					"-&1 * (Σ_{s∈U} «createdPair»(q, s)) + (-&1) ^ (card(J) - 1 + k) * Σ_{s∈V} «contractedPair»(q, s)",
			},
			Derive(func(d *Argument) {
				q := d.FixAs[Nat]("q")
				other := d.Assume()
				modesQ := d.Conjuncts(
					d.Have(
						"k and q are distinct modes of J, and k is still the least mode of J ∖ {q}",
						"q ∈ J ∧ "+
							"k ≠ q ∧ "+
							"k ∈ J ∖ {q} ∧ "+
							"(∀i:num. i ∈ J ∖ {q} ⇒ k ≤ i) ∧ "+
							"k ∉ J ∖ {k} ∧ "+
							"insert(k, J ∖ {k}) = J ∧ "+
							"(J ∖ {q}) ∖ {k} = (J ∖ {k}) ∖ {q}",
						BySets(other, kIn, least)),
					"q is a mode of J",
					"k is not q",
					"k is a mode of J ∖ {q}",
					"no mode of J ∖ {q} lies below k",
					"k is not a mode of J ∖ {k}",
					"putting k back gives J",
					"the two removals commute")
				kBelowQ := d.Have(
					"k lies below q",
					"k < q",
					ByArith(modesQ[1], GroupPremises(modesQ[0], least.At(q))))
				withoutQ := d.Conjuncts(
					GroupPremises(finJ, modesQ[0], At(FockRemoveSite, J, q)),
					"J ∖ {q} is finite",
					"J has one mode more than J ∖ {q}",
					"and weighs 2q + 1 more",
					"and its sites sum to q more")
				withoutQK := d.Conjuncts(
					GroupPremises(withoutQ[0], modesQ[2], At(FockRemoveSite, d.TermAs[Set[Nat]]("J ∖ {q}"), k)),
					"J ∖ {q} ∖ {k} is finite",
					"J ∖ {q} has one mode more than J ∖ {q} ∖ {k}",
					"and weighs 2k + 1 more",
					"and its sites sum to k more")
				shift := d.TermAs[Int]("b + &(r + 1 + q)")
				expansion := d.Have(
					"expand the coefficient without q along k",
					"Y(J ∖ {q}, b + &(r + 1 + q), U, V) = "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) - &s + &k, U ∖ {s}, V) + "+
						"(-&1) ^ (card(J ∖ {q}) - 1 + k) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) + &(s + 1 + k), U, V ∖ {s})",
					By(
						FockModesExpand.Read(modes).At(d.TermAs[Set[Nat]]("J ∖ {q}"), U, V, k, shift),
						withoutQ[0],
						finU,
						finV,
						modesQ[2],
						modesQ[3]))
				flip := d.Have(
					"the sign of q counts k",
					"fock_sign(q, J) = -fock_sign(q, J ∖ {k})",
					By(kBelowQ, modesQ[5], rest[0], modesQ[4], At(fockSignInsert, others, k, q)))
				parity := d.Have(
					"one mode fewer flips the parity",
					"(-int_of_num(1)) ^ (card(J) - 1 + k) = "+
						"-int_of_num(1) * (-int_of_num(1)) ^ (card(J ∖ {q}) - 1 + k)",
					By(
						d.Have(
							"J has one mode more than J ∖ {q}, which has a mode",
							"card(J) - 1 + k = suc(card(J ∖ {q}) - 1 + k)",
							ByArith(withoutQ[1], withoutQK[1])),
						At(int_pow.PowClauses, d.TermAs[Int]("-int_of_num(1)"))))
				scale := d.TermAs[Int]("fock_sign(q, J ∖ {k}) * (-int_of_num(1)) ^ q * &binomial(r + q, q)")
				created := d.Have(
					"the creations",
					"fock_sign(q, J ∖ {k}) * "+
						"(-int_of_num(1)) ^ q * "+
						"&binomial(r + q, q) * "+
						"Σ_{s∈U} &binomial(s, k) * "+
						"fock_sign(s, U) * "+
						"Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) - &s + &k, U ∖ {s}, V) = "+
						"Σ_{s∈U} «createdPair»(q, s)",
					By(
						finU,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ U"},
								Conclusion: "fock_sign(q, J ∖ {k}) * " +
									"(-int_of_num(1)) ^ q * " +
									"&binomial(r + q, q) * " +
									"(&binomial(s, k) * " +
									"    fock_sign(s, U) * " +
									"    Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) - &s + &k, U ∖ {s}, V)) = " +
									"«createdPair»(q, s)",
							},
							d.ForEach(func(s *Expr[Nat]) Action { return ByArith(modesQ[6]) })),
						At(
							int_sum.ScaleTermwise,
							U,
							d.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s, k) * "+
								"    fock_sign(s, U) * "+
								"    Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) - &s + &k, U ∖ {s}, V)"),
							d.TermAs[Fun[Nat, Int]]("«createdPair»(q)"),
							scale)))
				contracted := d.Have(
					"the contractions",
					"fock_sign(q, J ∖ {k}) * "+
						"(-int_of_num(1)) ^ q * "+
						"&binomial(r + q, q) * "+
						"Σ_{s∈V} &binomial(s + k, k) * "+
						"fock_sign(s, V) * "+
						"Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) + &(s + 1 + k), U, V ∖ {s}) = "+
						"Σ_{s∈V} «contractedPair»(q, s)",
					By(
						finV,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ V"},
								Conclusion: "fock_sign(q, J ∖ {k}) * " +
									"(-int_of_num(1)) ^ q * " +
									"&binomial(r + q, q) * " +
									"(&binomial(s + k, k) * " +
									"    fock_sign(s, V) * " +
									"    Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) + &(s + 1 + k), U, V ∖ {s})) = " +
									"«contractedPair»(q, s)",
							},
							d.ForEach(func(s *Expr[Nat]) Action { return ByArith(modesQ[6]) })),
						At(
							int_sum.ScaleTermwise,
							V,
							d.TermAs[Fun[Nat, Int]]("λs:num. "+
								"    &binomial(s + k, k) * "+
								"    fock_sign(s, V) * "+
								"    Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) + &(s + 1 + k), U, V ∖ {s})"),
							d.TermAs[Fun[Nat, Int]]("«contractedPair»(q)"),
							scale)))
				d.Show(
					"the sign of q and the parity both flip",
					ByArith(
						Scaled(scale, expansion),
						Scaled(
							d.TermAs[Int]("(-int_of_num(1)) ^ q * &binomial(r + q, q) * Y(J ∖ {q}, b + &(r + 1 + q), U, V)"),
							flip),
						Scaled(d.TermAs[Int]("fock_sign(q, J ∖ {k}) * "+
							"(-int_of_num(1)) ^ q * "+
							"&binomial(r + q, q) * "+
							"Σ_{s∈V} &binomial(s + k, k) * "+
							"fock_sign(s, V) * "+
							"Y((J ∖ {q}) ∖ {k}, b + &(r + 1 + q) + &(s + 1 + k), U, V ∖ {s})"), parity),
						created,
						Scaled(d.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contracted)))
			}))
		summed := a.Have(
			"sum over the other modes",
			"Σ_{q∈J ∖ {k}} «single»(q) = "+
				"-&1 * (Σ_{q∈J ∖ {k}} Σ_{s∈U} «createdPair»(q, s)) + "+
				"(-&1) ^ (card(J) - 1 + k) * Σ_{q∈J ∖ {k}} Σ_{s∈V} «contractedPair»(q, s)",
			By(
				rest[0],
				perMode,
				int_sum.Congruence.At(
					others,
					a.TermAs[Fun[Nat, Int]](
						"«single»"),
					a.TermAs[Fun[Nat, Int]]("λq:num. "+
						"    -&1 * (Σ_{s∈U} «createdPair»(q, s)) + "+
						"    (-&1) ^ (card(J) - 1 + k) * Σ_{s∈V} «contractedPair»(q, s)")),
				At(int_sum.Combine, others,
					a.TermAs[Fun[Nat, Int]]("λq:num. Σ_{s∈U} «createdPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λq:num. Σ_{s∈V} «contractedPair»(q, s)"),
					a.TermAs[Int]("-&1"), a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"))))
		exchangedU := a.Have(
			"exchange the sums over modes and over the sites of U",
			"Σ_{q∈J ∖ {k}} Σ_{s∈U} «createdPair»(q, s) = Σ_{s∈U} Σ_{q∈J ∖ {k}} «createdPair»(q, s)",
			By(
				rest[0],
				finU,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				At(
					monoidal.Swap,
					a.TermAs[Op[Int]]("int_add"),
					others,
					U,
					a.TermAs[Fun2[Nat, Nat, Int]]("«createdPair»"))))
		exchangedV := a.Have(
			"exchange the sums over modes and over the sites of V",
			"Σ_{q∈J ∖ {k}} Σ_{s∈V} «contractedPair»(q, s) = Σ_{s∈V} Σ_{q∈J ∖ {k}} «contractedPair»(q, s)",
			By(
				rest[0],
				finV,
				int_ring.MonoidalAdd,
				int_sum.IntSumDef,
				At(
					monoidal.Swap,
					a.TermAs[Op[Int]]("int_add"),
					others,
					V,
					a.TermAs[Fun2[Nat, Nat, Int]]("«contractedPair»"))))
		creations := a.Have(
			"at each site of U the inner sum is the contraction of r against J ∖ {k}",
			"Σ_{s∈U} Σ_{q∈J ∖ {k}} «createdPair»(q, s) = "+
				"Σ_{s∈U} &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ U"},
						Conclusion: "Σ_{q∈J ∖ {k}} «createdPair»(q, s) = " +
							"&binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)",
					},
					Derive(func(e *Argument) {
						e.FixAs[Nat]("s")
						e.Assume()
						e.Show(
							"the inner sum carries the factor of the site",
							ByArith(
								rest[0],
								At(
									int_sum.ScaleTermwise,
									others,
									e.TermAs[Fun[Nat, Int]]("λq:num. "+
										"    fock_sign(q, J ∖ {k}) * "+
										"    (-int_of_num(1)) ^ q * "+
										"    &binomial(r + q, q) * "+
										"    Y((J ∖ {k}) ∖ {q}, b - &s + &k + &(r + 1 + q), U ∖ {s}, V)"),
									e.TermAs[Fun[Nat, Int]]("λq:num. «createdPair»(q, s)"),
									e.TermAs[Int]("&binomial(s, k) * fock_sign(s, U)"))))
					})),
				int_sum.Congruence.At(
					U,
					a.TermAs[Fun[Nat, Int]](
						"λs:num. Σ_{q∈J ∖ {k}} «createdPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λs:num. "+
						"    &binomial(s, k) * fock_sign(s, U) * «contracted»(J ∖ {k}, b - &s + &k, U ∖ {s}, V)"))))
		contractions := a.Have(
			"at each site of V the inner sum is the contraction of r against J ∖ {k}",
			"Σ_{s∈V} Σ_{q∈J ∖ {k}} «contractedPair»(q, s) = "+
				"Σ_{s∈V} &binomial(s + k, k) * "+
				"fock_sign(s, V) * "+
				"«contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀s:num.",
						Hypotheses: []string{"s ∈ V"},
						Conclusion: "Σ_{q∈J ∖ {k}} «contractedPair»(q, s) = " +
							"&binomial(s + k, k) * fock_sign(s, V) * «contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})",
					},
					Derive(func(e *Argument) {
						e.FixAs[Nat]("s")
						e.Assume()
						e.Show(
							"the inner sum carries the factor of the site",
							ByArith(
								rest[0],
								At(
									int_sum.ScaleTermwise,
									others,
									e.TermAs[Fun[Nat, Int]]("λq:num. "+
										"    fock_sign(q, J ∖ {k}) * "+
										"    (-int_of_num(1)) ^ q * "+
										"    &binomial(r + q, q) * "+
										"    Y((J ∖ {k}) ∖ {q}, b + &(s + 1 + k) + &(r + 1 + q), U, V ∖ {s})"),
									e.TermAs[Fun[Nat, Int]]("λq:num. «contractedPair»(q, s)"),
									e.TermAs[Int]("&binomial(s + k, k) * fock_sign(s, V)"))))
					})),
				int_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Int]](
						"λs:num. Σ_{q∈J ∖ {k}} «contractedPair»(q, s)"),
					a.TermAs[Fun[Nat, Int]]("λs:num. "+
						"    &binomial(s + k, k) * "+
						"    fock_sign(s, V) * "+
						"    «contracted»(J ∖ {k}, b + &(s + 1 + k), U, V ∖ {s})"))))
		a.Show(
			"collect the contraction with k and the exchanged sums",
			ByArith(
				split,
				atK,
				summed,
				exchangedU,
				creations,
				Scaled(a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), exchangedV),
				Scaled(a.TermAs[Int]("(-&1) ^ (card(J) - 1 + k)"), contractions)))
	}),
})}

// FockCreatorBracket — the creator of a site r anticommutes with a Fock mode coefficient
// up to single contractions. Removing r on the output side of Y(J, b, ·, ·) and, with the
// sign (−1)^|J|, creating it on the input side differ by the sum over the modes k of J of
// (−1)^k C(r + k, k) times the coefficient without k, shifted by r + 1 + k and signed by
// the position of k in J. By induction on the number of modes, as for the annihilator:
// the two sides of the bracket and the contractions expand along the least mode by the
// same recursion, the extra contraction of the input side giving the contraction with k.
var FockCreatorBracket = fockCreatorBracketThm{family.Add(registry.ProofEntry{
	Name: "FockCreatorBracket",
	Key:  "prop_b0585207e808dfa0",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀b:int. ∀r:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
		},
		Conclusion: "COND(r ∈ U, fock_sign(r, U) * Y(J, b, U ∖ {r}, V), &0) - " +
			"(-&1) ^ card(J) * COND(r ∈ V, &0, fock_sign(r, V) * Y(J, b, U, insert(r, V))) = " +
			"Σ_{k∈J} fock_sign(k, J) * (-&1) ^ k * &binomial(r + k, k) * Y(J ∖ {k}, b + &(r + 1 + k), U, V)",
		Abbrev: Abbrev{
			{Name: "removed", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ S, fock_sign(r, S) * Y(K, t, S ∖ {r}, T), &0)"},
			{Name: "added", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    COND(r ∈ T, &0, fock_sign(r, T) * Y(K, t, S, insert(r, T)))"},
			{Name: "contracted", Text: "λK:set(num). λt:int. λS:set(num). λT:set(num). " +
				"    Σ_{q∈K} fock_sign(q, K) * " +
				"    (-int_of_num(1)) ^ q * " +
				"    &binomial(r + q, q) * " +
				"    Y(K ∖ {q}, t + &(r + 1 + q), S, T)"},
		},
	}, func(
		a *Argument,
		Y Term,
		J, U, V *Expr[Set[Nat]],
		b *Expr[Int],
		r *Expr[Nat],
		modes, finJ, finU, finV Fact,
	) {
		byCount := a.Have(
			"the bracket holds at every number of modes",
			Statement{
				Binders:    "∀n:num. ∀K W X:set(num). ∀t:int.",
				Hypotheses: []string{"card(K) = n", "finite(K)", "finite(W)", "finite(X)"},
				Conclusion: "«removed»(K, t, W, X) - (-&1) ^ card(K) * «added»(K, t, W, X) = " +
					"«contracted»(K, t, W, X)",
			},
			Derive(func(d *Argument) {
				d.Induct("n")
				d.Base(
					"with no modes both sides of the bracket are the identity at one place",
					func(e *Argument) {
						K := e.FixAs[Set[Nat]]("K")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						t := e.FixAs[Int]("t")
						parts := e.Conjuncts(
							e.Assume(),
							"K has no modes",
							"K is finite",
							"W is finite",
							"X is finite")
						empty := e.Have(
							"K is empty",
							"K = ∅",
							By(parts[1], parts[0], At(cardinality.CardEqZero, K)))
						e.Do(empty.Rw())
						nothing := e.Have(
							"there is nothing to contract",
							"«contracted»(∅, t, W, X) = &0",
							By(int_sum.IntSumClauses))
						even := e.Have(
							"no modes give the sign one",
							"(-int_of_num(1)) ^ card⟨A:num⟩(∅) = int_of_num(1)",
							ByArith(cardinality.CardClauses, At(int_pow.PowClauses, e.TermAs[Int]("-int_of_num(1)"))))
						removed := FockModesEmpty.Read(modes).At(t, e.TermAs[Set[Nat]]("W ∖ {r}"), X)
						e.Cases(e.Term("r ∈ X"))
						e.When(
							"r is occupied in X: it is never created into X",
							func(g *Argument, occupied Fact) {
								g.Show(
									"both sides vanish",
									ByArith(
										occupied,
										nothing,
										even,
										removed,
										g.Have(
											"W ∖ {r} is not X",
											"W ∖ {r} ≠ X",
											BySets(occupied))))
							})
						e.Otherwise(
							"r is vacant in X",
							func(g *Argument, vacant Fact) {
								added := FockModesEmpty.Read(modes).At(t, W, g.TermAs[Set[Nat]]("insert(r, X)"))
								g.Cases(g.Term("insert(r, X) = W"))
								g.When(
									"creating r in X gives W: both sides are the identity at shift 0",
									func(h *Argument, grows Fact) {
										removing := h.Have(
											"removing r from W gives X",
											"r ∈ W ∧ W ∖ {r} = X",
											BySets(vacant, grows))
										sameSign := h.Have(
											"the signs at r in W and in X agree",
											"fock_sign(r, W) = fock_sign(r, X)",
											ByArith(grows, GroupPremises(parts[3], vacant, At(fockSignInsert, X, r, r))))
										sameIdentity := h.Have(
											"both coefficients are the identity at shift 0 on the diagonal",
											"Y(∅, t, W ∖ {r}, X) = Y(∅, t, W, insert(r, X))",
											By(grows, removing, removed, added))
										h.Show(
											"so the two sides of the bracket agree",
											ByArith(
												vacant,
												removing,
												nothing,
												even,
												Scaled(h.TermAs[Int]("fock_sign(r, W)"), sameIdentity),
												Scaled(h.TermAs[Int]("Y(∅, t, W, insert(r, X))"), sameSign)))
									})
								g.Otherwise(
									"creating r in X does not give W: both sides vanish",
									func(h *Argument, other Fact) {
										missed := h.Have(
											"the input side misses the identity",
											"Y(∅, t, W, insert(r, X)) = &0",
											By(added, other))
										h.Cases(h.Term("r ∈ W"))
										h.When(
											"r is occupied in W, but removing it does not give X",
											func(m *Argument, inW Fact) {
												m.Show(
													"neither identity coefficient is reached",
													ByArith(
														vacant,
														nothing,
														even,
														removed,
														missed,
														inW,
														m.Have(
															"W ∖ {r} is not X",
															"W ∖ {r} ≠ X",
															BySets(other, inW))))
											})
										h.Otherwise(
											"r is vacant in W as well",
											func(m *Argument, outW Fact) {
												m.Show(
													"neither identity coefficient is reached",
													ByArith(vacant, nothing, even, missed, outW))
											})
									})
							})
					})
				d.Step(
					"expand the bracket and the contractions along the least mode",
					func(e *Argument, ih Fact) {
						K := e.FixAs[Set[Nat]]("K")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						t := e.FixAs[Int]("t")
						parts := e.Conjuncts(
							e.Assume(),
							"K has n + 1 modes",
							"K is finite",
							"W is finite",
							"X is finite")
						occupied := e.Have(
							"K has a mode",
							"∃m:num. m ∈ K",
							By(
								// Normalized: card = n + 1 reads through CardEqZero and MemberNotEmpty as the claim.
								Normalized,
								parts[1],
								parts[0],
								At(cardinality.CardEqZero, K),
								peano.SucNotZero,
								set_basic.MemberNotEmpty))
						k, least := e.Obtain(
							"so K has a least mode k",
							"∃k:num. k ∈ K ∧ (∀i:num. i ∈ K ⇒ k ≤ i)",
							By(occupied, At(nat_order.WellOrdering, e.Term("λm:num. m ∈ K")), nat_order.NotLessThan),
							Named("k"))
						lowest := e.Conjuncts(
							least,
							"k is a mode of K",
							"no mode of K lies below k")
						rest := e.Conjuncts(
							GroupPremises(parts[1], lowest[0], At(FockRemoveSite, K, k)),
							"K ∖ {k} is finite",
							"K has one mode more than K ∖ {k}",
							"and weighs 2k + 1 more",
							"and its sites sum to k more")
						count := e.Have(
							"K ∖ {k} has n modes",
							"card(K ∖ {k}) = n",
							ByArith(parts[0], rest[1]))
						parity := e.Have(
							"one mode more flips the sign of the bracket",
							"(-int_of_num(1)) ^ card(K) = -int_of_num(1) * (-int_of_num(1)) ^ card(K ∖ {k})",
							By(
								e.Have(
									"K has one mode more than K ∖ {k}",
									"card(K) = suc(card(K ∖ {k}))",
									ByArith(rest[1])),
								At(int_pow.PowClauses, e.TermAs[Int]("-int_of_num(1)"))))
						sign := e.TermAs[Int]("(-&1) ^ card(K)")
						creations := e.Have(
							"site by site over W, the hypothesis of induction",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ W"},
								Conclusion: "&binomial(s, k) * fock_sign(s, W) * «removed»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + " +
									"(-&1) ^ card(K) * " +
									"(&binomial(s, k) * fock_sign(s, W) * «added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)) = " +
									"&binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)",
							},
							Derive(func(g *Argument) {
								s := g.FixAs[Nat]("s")
								g.Assume()
								smaller := g.Have(
									"W ∖ {s} is finite",
									"finite(W ∖ {s})",
									By(parts[2], At(finite_set.FiniteDiff, W, g.TermAs[Set[Nat]]("{s}"))))
								g.Show(
									"the bracket on K ∖ {k} is its contractions",
									ByArith(
										Scaled(g.TermAs[Int]("&binomial(s, k) * fock_sign(s, W)"),
											GroupPremises(count, rest[0], smaller, parts[3],
												ih.At(g.TermAs[Set[Nat]]("K ∖ {k}"), g.TermAs[Set[Nat]]("W ∖ {s}"), X,
													g.TermAs[Int]("t - &s + &k")))),
										Scaled(g.TermAs[Int]("&binomial(s, k) * "+
											"fock_sign(s, W) * "+
											"«added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"), parity)))
								_ = s
							}))
						contractions := e.Have(
							"site by site over X, the hypothesis of induction",
							Statement{
								Binders:    "∀s:num.",
								Hypotheses: []string{"s ∈ X"},
								Conclusion: "&binomial(s + k, k) * " +
									"fock_sign(s, X) * " +
									"«removed»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + " +
									"(-&1) ^ card(K) * " +
									"(&binomial(s + k, k) * fock_sign(s, X) * «added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})) = " +
									"&binomial(s + k, k) * fock_sign(s, X) * «contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})",
							},
							Derive(func(g *Argument) {
								s := g.FixAs[Nat]("s")
								g.Assume()
								smaller := g.Have(
									"X ∖ {s} is finite",
									"finite(X ∖ {s})",
									By(parts[3], At(finite_set.FiniteDiff, X, g.TermAs[Set[Nat]]("{s}"))))
								g.Show(
									"the bracket on K ∖ {k} is its contractions",
									ByArith(
										Scaled(g.TermAs[Int]("&binomial(s + k, k) * fock_sign(s, X)"),
											GroupPremises(count, rest[0], parts[2], smaller,
												ih.At(g.TermAs[Set[Nat]]("K ∖ {k}"), W, g.TermAs[Set[Nat]]("X ∖ {s}"),
													g.TermAs[Int]("t + &(s + 1 + k)")))),
										Scaled(g.TermAs[Int]("&binomial(s + k, k) * "+
											"fock_sign(s, X) * "+
											"«added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"), parity)))
								_ = s
							}))
						summedW := e.Have(
							"summed over W",
							"Σ_{s∈W} &binomial(s, k) * fock_sign(s, W) * «removed»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + "+
								"(-&1) ^ card(K) * "+
								"Σ_{s∈W} &binomial(s, k) * "+
								"fock_sign(s, W) * "+
								"«added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) = "+
								"Σ_{s∈W} &binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)",
							ByArith(
								parts[2],
								creations,
								int_sum.Add.At(
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «removed»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    (-&1) ^ card(K) * "+
											"    (&binomial(s, k) * fock_sign(s, W) * «added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X))")),
								int_sum.ScalarLeft.At(
									sign,
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)")),
								int_sum.Congruence.At(
									W,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s, k) * fock_sign(s, W) * «removed»(K ∖ {k}, t - &s + &k, W ∖ {s}, X) + "+
										"    (-&1) ^ card(K) * "+
										"    (&binomial(s, k) * fock_sign(s, W) * «added»(K ∖ {k}, t - &s + &k, W ∖ {s}, X))"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. &binomial(s, k) * fock_sign(s, W) * «contracted»(K ∖ {k}, t - &s + &k, W ∖ {s}, X)"))))
						summedX := e.Have(
							"summed over X",
							"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«removed»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + "+
								"(-&1) ^ card(K) * "+
								"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) = "+
								"Σ_{s∈X} &binomial(s + k, k) * "+
								"fock_sign(s, X) * "+
								"«contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})",
							ByArith(
								parts[3],
								contractions,
								int_sum.Add.At(
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * fock_sign(s, X) * «removed»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    (-&1) ^ card(K) * "+
											"    (&binomial(s + k, k) * fock_sign(s, X) * «added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}))")),
								int_sum.ScalarLeft.At(
									sign,
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * fock_sign(s, X) * «added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})")),
								int_sum.Congruence.At(
									X,
									e.TermAs[Fun[Nat, Int]]("λs:num. "+
										"    &binomial(s + k, k) * fock_sign(s, X) * «removed»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}) + "+
										"    (-&1) ^ card(K) * "+
										"    (&binomial(s + k, k) * fock_sign(s, X) * «added»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s}))"),
									e.TermAs[Fun[Nat, Int]](
										"λs:num. "+
											"    &binomial(s + k, k) * "+
											"    fock_sign(s, X) * "+
											"    «contracted»(K ∖ {k}, t + &(s + 1 + k), W, X ∖ {s})"))))
						alternating := e.Have(
							"the sign of the bracket and of the expansion along k combine to the sign of k",
							"(-int_of_num(1)) ^ card(K) * (-int_of_num(1)) ^ (card(K) - 1 + k) = -((-int_of_num(1)) ^ k)",
							ByArith(
								Scaled(e.TermAs[Int]("(-int_of_num(1)) ^ (card(K) - 1 + k)"), parity),
								Scaled(e.TermAs[Int]("(-int_of_num(1)) ^ card(K ∖ {k})"), e.Have(
									"the expansion sign splits",
									"(-int_of_num(1)) ^ (card(K) - 1 + k) = (-int_of_num(1)) ^ card(K ∖ {k}) * (-int_of_num(1)) ^ k",
									By(
										e.Have(
											"the exponent",
											"card(K) - 1 + k = card(K ∖ {k}) + k",
											ByArith(rest[1])),
										At(int_pow.PowAdd, e.TermAs[Int]("-int_of_num(1)"), e.TermAs[Nat]("card(K ∖ {k})"), k)))),
								Scaled(e.TermAs[Int]("(-int_of_num(1)) ^ k"),
									e.Have(
										"a sign squares to one",
										"(-int_of_num(1)) ^ card(K ∖ {k}) * (-int_of_num(1)) ^ card(K ∖ {k}) = int_of_num(1)",
										ByArith(At(int_pow.NegOnePowValues, e.TermAs[Nat]("card(K ∖ {k})")))))))
						e.Show(
							"the three expansions along k match term by term",
							ByArith(
								GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockCreatorLeftRecursion, Y, K, W, X, t, r, k)),
								Scaled(sign, GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockCreatorRightRecursion, Y, K, W, X, t, r, k))),
								GroupPremises(modes, parts[1], parts[2], parts[3], lowest[0], lowest[1],
									At(fockCreatorContractedRecursion, Y, K, W, X, t, r, k)),
								summedW,
								Scaled(e.TermAs[Int]("(-&1) ^ (card(K) - 1 + k)"), summedX),
								Scaled(e.TermAs[Int]("&binomial(r + k, k) * Y(K ∖ {k}, t + &(r + 1 + k), W, X)"), alternating)))
					})
			}))
		a.Show(
			"read the bracket at the number of modes of J",
			By(byCount.At(a.TermAs[Nat]("card(J)"), J, U, V, b), finJ, finU, finV))
	}),
})}

// fockCutSites — summing over the states below a cutoff and over the occupied sites of
// each is summing over the sites r below the cutoff and over the states with r vacant,
// r then created. A state Z below n is read through the sites below n it occupies, the
// two sums are exchanged, and for each site r below n the toggle of r, an involution of
// the states below n, exchanges the states that occupy r with those that do not.
var fockCutSites = fockCutSitesThm{family.Add(registry.ProofEntry{
	Name: "fockCutSites",
	Key:  "prop_66f145cfd1707e60",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀F:(num → set(num) → int).",
		Conclusion: "Σ_{Z∈fock_cut(n)} Σ_{r∈Z} F(r, Z) = " +
			"Σ_{r<n} Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, F(r, insert(r, Z)))",
		Abbrev: Abbrev{
			{Name: "toggle", Text: "λr:num. λZ:set(num). COND(r ∈ Z, Z ∖ {r}, insert(r, Z))"},
		},
	}, func(a *Argument, n *Expr[Nat], F *Arrow2[Nat, Set[Nat], Int]) {
		states := a.TermAs[Set[Set[Nat]]]("fock_cut(n)")
		sites := a.TermAs[Set[Nat]]("{x:num | x < n}")
		bounded := a.Have(
			"the sum over the occupied sites of a state below n runs over the sites below n it occupies",
			"∀Z:set(num). Z ∈ fock_cut(n) ⇒ Σ_{r∈Z} F(r, Z) = Σ_{r<n} COND(r ∈ Z, F(r, Z), &0)",
			Derive(func(d *Argument) {
				d.FixAs[Set[Nat]]("Z")
				below := d.Assume()
				d.Show(
					"the sites below n that Z occupies are the sites of Z",
					By(
						d.Have(
							"they are the sites of Z",
							"{x:num | x ∈ {x:num | x < n} ∧ x ∈ Z} = Z",
							BySets(below, FockCutDef)),
						int_ring.MonoidalAdd,
						int_ring.NeutralAdd,
						int_sum.IntSumDef,
						At(monoidal.Restrict, d.TermAs[Op[Int]]("int_add"), sites,
							d.TermAs[Fun[Nat, Bool]]("λr:num. r ∈ Z"), d.TermAs[Fun[Nat, Int]]("λr:num. F(r, Z)"))))
			}))
		exchanged := a.Have(
			"exchange the sums over states and sites",
			"Σ_{Z∈fock_cut(n)} Σ_{r<n} COND(r ∈ Z, F(r, Z), &0) = "+
				"Σ_{r<n} Σ_{Z∈fock_cut(n)} COND(r ∈ Z, F(r, Z), &0)",
			Unfold(int_sum.IntSumDef),
			By(
				At(FockCutFinite, n),
				At(num_segment.FiniteBelowStrict, n),
				int_ring.MonoidalAdd,
				At(monoidal.Swap, a.TermAs[Op[Int]]("int_add"), states, sites,
					a.TermAs[Fun2[Set[Nat], Nat, Int]]("λZ:set(num). λr:num. COND(r ∈ Z, F(r, Z), &0)"))))
		toggled := a.Have(
			"toggling r exchanges the states that occupy r with those that do not",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"r < n"},
				Conclusion: "Σ_{Z∈fock_cut(n)} COND(r ∈ Z, F(r, Z), &0) = " +
					"Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, F(r, insert(r, Z)))",
			},
			Derive(func(d *Argument) {
				r := d.FixAs[Nat]("r")
				below := d.Assume()
				involution := d.Have(
					"the toggle of r is an involution of the states below n that moves r",
					Statement{
						Binders:    "∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n)"},
						Conclusion: "«toggle»(r, Z) ∈ fock_cut(n) ∧ " +
							"«toggle»(r, «toggle»(r, Z)) = Z ∧ " +
							"COND(r ∈ «toggle»(r, Z), F(r, «toggle»(r, Z)), &0) = COND(r ∈ Z, &0, F(r, insert(r, Z)))",
					},
					Derive(func(e *Argument) {
						Z := e.FixAs[Set[Nat]]("Z")
						state := e.Assume()
						finZ := e.Have(
							"Z is finite",
							"finite(Z)",
							BySets(state, FockCutDef))
						e.Cases(e.Term("r ∈ Z"))
						e.When(
							"r is occupied: the toggle removes it",
							func(g *Argument, occupied Fact) {
								g.Show(
									"removing r stays below n, and creating it again returns Z",
									BySets(occupied, state, FockCutDef, At(finite_set.FiniteDiff, Z, g.TermAs[Set[Nat]]("{r}")), finZ))
							})
						e.Otherwise(
							"r is vacant: the toggle creates it",
							func(g *Argument, vacant Fact) {
								g.Show(
									"creating r stays below n, and removing it again returns Z",
									BySets(vacant, state, below, FockCutDef, At(finite_set.FiniteInsert, r, Z), finZ))
							})
					}))
				d.Show(
					"reindex the states by the toggle",
					By(
						int_ring.MonoidalAdd,
						int_sum.IntSumDef,
						involution,
						At(monoidal.Reindex, d.TermAs[Op[Int]]("int_add"), states, states,
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(r ∈ Z, &0, F(r, insert(r, Z)))"),
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(r ∈ Z, F(r, Z), &0)"),
							d.TermAs[Fun[Set[Nat], Set[Nat]]]("«toggle»(r)"),
							d.TermAs[Fun[Set[Nat], Set[Nat]]]("«toggle»(r)"))))
			}))
		read := a.Have(
			"read each state through the sites below n it occupies",
			"Σ_{Z∈fock_cut(n)} Σ_{r∈Z} F(r, Z) = Σ_{Z∈fock_cut(n)} Σ_{r<n} COND(r ∈ Z, F(r, Z), &0)",
			By(
				bounded,
				int_sum.Congruence.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r∈Z} F(r, Z)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r<n} COND(r ∈ Z, F(r, Z), &0)"))))
		swapped := a.Have(
			"toggle each site below n",
			"Σ_{r<n} Σ_{Z∈fock_cut(n)} COND(r ∈ Z, F(r, Z), &0) = "+
				"Σ_{r<n} Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, F(r, insert(r, Z)))",
			By(
				toggled,
				int_sum.Congruence.At(
					sites,
					a.TermAs[Fun[Nat, Int]]("λr:num. Σ_{Z∈fock_cut(n)} COND(r ∈ Z, F(r, Z), &0)"),
					a.TermAs[Fun[Nat, Int]]("λr:num. Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, F(r, insert(r, Z)))"))))
		a.Show(
			"read each state through its sites, exchange the sums, and toggle",
			By(read, exchanged, swapped))
	}),
})}

// fockProductFirst — a product of two mode coefficients over the states below a cutoff,
// expanded along the least mode j of the first factor. A creation of j at a site r of U
// stays in front; a contraction of j at a site r of the intermediate state is carried
// through the second factor, which it passes with the sign (−1)^|J| and up to the single
// contractions of r against J, by the bracket of the annihilator with Y. The sites r of
// the intermediate states are the sites below the cutoff, and the annihilator that has
// passed the second factor reaches a site of V.
var fockProductFirst = fockProductFirstThm{family.Add(registry.ProofEntry{
	Name: "fockProductFirst",
	Key:  "prop_6be007abd3f48520",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀b c:int. " +
			"∀n j:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(J)",
			"finite(U)",
			"V ∈ fock_cut(n)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
		},
		Conclusion: "fock_product(Y, n, I, b, U, J, c, V) = " +
			"Σ_{r∈U} &binomial(r, j) * " +
			"fock_sign(r, U) * " +
			"fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V) + " +
			"(-&1) ^ (card(I) - 1 + j) * " +
			"((-&1) ^ card(J) * " +
			"    Σ_{r∈V} &binomial(r + j, j) * " +
			"    fock_sign(r, V) * " +
			"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}) + " +
			"    Σ_{r<n} &binomial(r + j, j) * " +
			"    Σ_{k∈J} fock_sign(k, J) * " +
			"    &binomial(r, k) * " +
			"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V))",
		Abbrev: Abbrev{
			{Name: "first", Text: "λr:num. λZ:set(num). " +
				"    &binomial(r, j) * fock_sign(r, U) * Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z) * Y(J, c, Z, V)"},
			{Name: "second", Text: "λr:num. λZ:set(num). " +
				"    &binomial(r + j, j) * " +
				"    fock_sign(r, Z) * " +
				"    Y(I ∖ {j}, b + &(r + 1 + j), U, Z ∖ {r}) * " +
				"    Y(J, c, Z, V)"},
			{Name: "rest", Text: "λr:num. λZ:set(num). Y(I ∖ {j}, b + &(r + 1 + j), U, Z)"},
			{Name: "createdAt", Text: "λr:num. λZ:set(num). " +
				"    COND(r ∈ Z, &0, fock_sign(r, Z) * Y(J, c, insert(r, Z), V))"},
			{Name: "annihilatedAt", Text: "λr:num. λZ:set(num). " +
				"    COND(r ∈ V, fock_sign(r, V) * Y(J, c, Z, V ∖ {r}), &0)"},
			{Name: "contractedAt", Text: "λr:num. λZ:set(num). " +
				"    Σ_{k∈J} fock_sign(k, J) * &binomial(r, k) * Y(J ∖ {k}, c - &r + &k, Z, V)"},
		},
	}, func(a *Argument, Y Term, I, J, U, V *Expr[Set[Nat]], b, c *Expr[Int], n, j *Expr[Nat],
		modes, finI, finJ, finU, belowV, jIn, least Fact) {
		states := a.TermAs[Set[Set[Nat]]]("fock_cut(n)")
		sites := a.TermAs[Set[Nat]]("{x:num | x < n}")
		signI := a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j)")
		finite := a.Have(
			"the states below n are finite, V among them",
			"finite(V) ∧ (∀Z:set(num). Z ∈ fock_cut(n) ⇒ finite(Z))",
			BySets(belowV, FockCutDef))
		finiteParts := a.Conjuncts(
			finite,
			"V is finite",
			"every state below n is finite")
		finiteV, finiteStates := finiteParts[0], finiteParts[1]
		cutFinite := At(FockCutFinite, n)
		expanded := a.Have(
			"expand the first factor along j at every intermediate state",
			Statement{
				Binders:    "∀Z:set(num).",
				Hypotheses: []string{"Z ∈ fock_cut(n)"},
				Conclusion: "Y(I, b, U, Z) * Y(J, c, Z, V) = " +
					"Σ_{r∈U} «first»(r, Z) + (-&1) ^ (card(I) - 1 + j) * Σ_{r∈Z} «second»(r, Z)",
			},
			Derive(func(d *Argument) {
				Z := d.FixAs[Set[Nat]]("Z")
				inZ := d.Assume()
				finZ := d.Have(
					"Z is finite",
					"finite(Z)",
					By(inZ, finiteStates))
				second := d.TermAs[Int]("Y(J, c, Z, V)")
				firsts := d.Have(
					"the creations, times the second factor",
					"Y(J, c, Z, V) * "+
						"Σ_{r∈U} &binomial(r, j) * "+
						"fock_sign(r, U) * "+
						"Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z) = "+
						"Σ_{r∈U} «first»(r, Z)",
					By(
						finU,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r ∈ U"},
								Conclusion: "Y(J, c, Z, V) * " +
									"(&binomial(r, j) * fock_sign(r, U) * Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z)) = " +
									"«first»(r, Z)",
							},
							d.ForEach(func(r *Expr[Nat]) Action { return ByArith() })),
						At(
							int_sum.ScaleTermwise,
							U,
							d.TermAs[Fun[Nat, Int]](
								"λr:num. &binomial(r, j) * fock_sign(r, U) * Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z)"),
							d.TermAs[Fun[Nat, Int]]("λr:num. «first»(r, Z)"),
							second)))
				seconds := d.Have(
					"the contractions, times the second factor",
					"Y(J, c, Z, V) * "+
						"Σ_{r∈Z} &binomial(r + j, j) * "+
						"fock_sign(r, Z) * "+
						"Y(I ∖ {j}, b + &(r + 1 + j), U, Z ∖ {r}) = "+
						"Σ_{r∈Z} «second»(r, Z)",
					By(
						finZ,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r ∈ Z"},
								Conclusion: "Y(J, c, Z, V) * " +
									"(&binomial(r + j, j) * fock_sign(r, Z) * Y(I ∖ {j}, b + &(r + 1 + j), U, Z ∖ {r})) = " +
									"«second»(r, Z)",
							},
							d.ForEach(func(r *Expr[Nat]) Action { return ByArith() })),
						At(
							int_sum.ScaleTermwise,
							Z,
							d.TermAs[Fun[Nat, Int]]("λr:num. "+
								"    &binomial(r + j, j) * fock_sign(r, Z) * Y(I ∖ {j}, b + &(r + 1 + j), U, Z ∖ {r})"),
							d.TermAs[Fun[Nat, Int]]("λr:num. «second»(r, Z)"),
							second)))
				d.Show(
					"the expansion of the first factor, times the second",
					ByArith(
						Scaled(
							second, GroupPremises(finI, finU, finZ, jIn, least, FockModesExpand.Read(modes).At(I, U, Z, j, b))),
						firsts,
						Scaled(signI, seconds)))
			}))
		summed := a.Have(
			"sum over the intermediate states",
			"fock_product(Y, n, I, b, U, J, c, V) = "+
				"Σ_{Z∈fock_cut(n)} Σ_{r∈U} «first»(r, Z) + "+
				"(-&1) ^ (card(I) - 1 + j) * Σ_{Z∈fock_cut(n)} Σ_{r∈Z} «second»(r, Z)",
			Simp(Fwd(FockProductDef)),
			ByArith(
				cutFinite,
				expanded,
				int_sum.Congruence.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]](
						"λZ:set(num). Y(I, b, U, Z) * Y(J, c, Z, V)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
						"    Σ_{r∈U} «first»(r, Z) + (-&1) ^ (card(I) - 1 + j) * Σ_{r∈Z} «second»(r, Z)")),
				int_sum.Add.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r∈U} «first»(r, Z)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). (-&1) ^ (card(I) - 1 + j) * (Σ_{r∈Z} «second»(r, Z))")),
				int_sum.ScalarLeft.At(
					signI,
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r∈Z} «second»(r, Z)"))))
		exchangedU := a.Have(
			"exchange the sums over the states and over the sites of U",
			"Σ_{Z∈fock_cut(n)} Σ_{r∈U} «first»(r, Z) = Σ_{r∈U} Σ_{Z∈fock_cut(n)} «first»(r, Z)",
			Unfold(int_sum.IntSumDef),
			By(
				cutFinite,
				finU,
				int_ring.MonoidalAdd,
				At(monoidal.Swap, a.TermAs[Op[Int]]("int_add"), states, U,
					a.TermAs[Fun2[Set[Nat], Nat, Int]]("λZ:set(num). λr:num. «first»(r, Z)"))))
		creations := a.Have(
			"the creations of j stay in front of the product",
			"Σ_{r∈U} Σ_{Z∈fock_cut(n)} «first»(r, Z) = "+
				"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V)",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ U"},
						Conclusion: "Σ_{Z∈fock_cut(n)} «first»(r, Z) = " +
							"&binomial(r, j) * fock_sign(r, U) * fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V)",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("r")
						d.Assume()
						d.Show(
							"the factor of the creation comes out of the sum over states",
							Simp(Fwd(FockProductDef)),
							ByArith(
								cutFinite,
								d.Have(
									"state by state",
									Statement{
										Binders:    "∀Z:set(num).",
										Hypotheses: []string{"Z ∈ fock_cut(n)"},
										Conclusion: "&binomial(r, j) * " +
											"fock_sign(r, U) * " +
											"(Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z) * Y(J, c, Z, V)) = " +
											"«first»(r, Z)",
									},
									d.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith() })),
								At(
									int_sum.ScaleTermwise,
									states,
									d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(I ∖ {j}, b - &r + &j, U ∖ {r}, Z) * Y(J, c, Z, V)"),
									d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «first»(r, Z)"),
									d.TermAs[Int]("&binomial(r, j) * fock_sign(r, U)"))))
					})),
				int_sum.Congruence.At(
					U,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. Σ_{Z∈fock_cut(n)} «first»(r, Z)"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r, j) * "+
						"    fock_sign(r, U) * "+
						"    fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V)"))))
		pointwise := a.Have(
			"a contraction of j at a site r vacant in Z is the first factor without j times r created in Z",
			Statement{
				Binders:    "∀r:num. ∀Z:set(num).",
				Hypotheses: []string{"Z ∈ fock_cut(n)"},
				Conclusion: "COND(r ∈ Z, &0, «second»(r, insert(r, Z))) = " +
					"&binomial(r + j, j) * («rest»(r, Z) * «createdAt»(r, Z))",
			},
			Derive(func(d *Argument) {
				r := d.FixAs[Nat]("r")
				Z := d.FixAs[Set[Nat]]("Z")
				inZ := d.Assume()
				finZ := d.Have(
					"Z is finite",
					"finite(Z)",
					By(inZ, finiteStates))
				d.Cases(d.Term("r ∈ Z"))
				d.When(
					"r is occupied in Z: both sides vanish",
					func(e *Argument, occupied Fact) {
						e.Show(
							"nothing is created at an occupied site",
							ByArith(occupied))
					})
				d.Otherwise(
					"r is vacant in Z: contracting at r in Z ∪ {r} returns Z",
					func(e *Argument, vacant Fact) {
						e.Show(
							"the sign at r is the same in Z and in Z ∪ {r}",
							ByArith(
								vacant,
								e.Have(
									"removing the created r returns Z",
									"insert(r, Z) ∖ {r} = Z",
									BySets(vacant)),
								GroupPremises(finZ, vacant, At(fockSignInsert, Z, r, r))))
					})
			}))
		annihilations := a.Have(
			"a contraction that has passed the second factor annihilates a site of V",
			"∀r:num. "+
				"    Σ_{Z∈fock_cut(n)} «rest»(r, Z) * «annihilatedAt»(r, Z) = "+
				"    COND(r ∈ V, "+
				"        fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
				"        &0)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("r")
				d.Cases(d.Term("r ∈ V"))
				d.When(
					"r is occupied in V",
					func(e *Argument, occupied Fact) {
						e.Show(
							"the sign at r comes out of the sum over states",
							Simp(Fwd(FockProductDef)),
							ByArith(
								occupied,
								cutFinite,
								e.Have(
									"state by state",
									Statement{
										Binders:    "∀Z:set(num).",
										Hypotheses: []string{"Z ∈ fock_cut(n)"},
										Conclusion: "fock_sign(r, V) * (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J, c, Z, V ∖ {r})) = " +
											"«rest»(r, Z) * «annihilatedAt»(r, Z)",
									},
									e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith(occupied) })),
								At(
									int_sum.ScaleTermwise,
									states,
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
										"    Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J, c, Z, V ∖ {r})"),
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «rest»(r, Z) * «annihilatedAt»(r, Z)"),
									e.TermAs[Int]("fock_sign(r, V)"))))
					})
				d.Otherwise(
					"r is vacant in V: nothing is annihilated",
					func(e *Argument, vacant Fact) {
						e.Show(
							"every term vanishes",
							ByArith(
								vacant,
								e.Have(
									"state by state",
									"∀Z:set(num). Z ∈ fock_cut(n) ⇒ «rest»(r, Z) * «annihilatedAt»(r, Z) = &0",
									e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith(vacant) })),
								At(int_sum.Vanish, states,
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «rest»(r, Z) * «annihilatedAt»(r, Z)"))))
					})
			}))
		contractions := a.Have(
			"the single contractions of r against J",
			"∀r:num. "+
				"    Σ_{Z∈fock_cut(n)} «rest»(r, Z) * «contractedAt»(r, Z) = "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    &binomial(r, k) * "+
				"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("r")
				inner := d.Have(
					"the first factor enters the sum over the modes of J",
					Statement{
						Binders:    "∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n)"},
						Conclusion: "«rest»(r, Z) * «contractedAt»(r, Z) = " +
							"Σ_{k∈J} fock_sign(k, J) * " +
							"&binomial(r, k) * " +
							"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))",
					},
					Derive(func(e *Argument) {
						e.FixAs[Set[Nat]]("Z")
						e.Assume()
						e.Show(
							"term by term",
							ByArith(
								finJ,
								e.Have(
									"mode by mode",
									Statement{
										Binders:    "∀k:num.",
										Hypotheses: []string{"k ∈ J"},
										Conclusion: "«rest»(r, Z) * " +
											"(fock_sign(k, J) * &binomial(r, k) * Y(J ∖ {k}, c - &r + &k, Z, V)) = " +
											"fock_sign(k, J) * " +
											"&binomial(r, k) * " +
											"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))",
									},
									e.ForEach(func(k *Expr[Nat]) Action { return ByArith() })),
								At(
									int_sum.ScaleTermwise,
									J,
									e.TermAs[Fun[Nat, Int]](
										"λk:num. fock_sign(k, J) * &binomial(r, k) * Y(J ∖ {k}, c - &r + &k, Z, V)"),
									e.TermAs[Fun[Nat, Int]]("λk:num. "+
										"    fock_sign(k, J) * "+
										"    &binomial(r, k) * "+
										"    (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))"),
									e.TermAs[Int]("«rest»(r, Z)"))))
					}))
				entered := d.Have(
					"the first factor enters the sum over the modes, state by state",
					"Σ_{Z∈fock_cut(n)} «rest»(r, Z) * «contractedAt»(r, Z) = "+
						"Σ_{Z∈fock_cut(n)} Σ_{k∈J} fock_sign(k, J) * "+
						"&binomial(r, k) * "+
						"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))",
					By(
						inner,
						int_sum.Congruence.At(
							states,
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). «rest»(r, Z) * «contractedAt»(r, Z)"),
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
								"    Σ_{k∈J} fock_sign(k, J) * "+
								"    &binomial(r, k) * "+
								"    (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))"))))
				exchanged := d.Have(
					"exchange the sums over states and modes",
					"Σ_{Z∈fock_cut(n)} Σ_{k∈J} fock_sign(k, J) * "+
						"&binomial(r, k) * "+
						"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V)) = "+
						"Σ_{k∈J} Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
						"&binomial(r, k) * "+
						"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))",
					Unfold(int_sum.IntSumDef),
					By(
						cutFinite,
						finJ,
						int_ring.MonoidalAdd,
						At(monoidal.Swap, d.TermAs[Op[Int]]("int_add"), states, J,
							d.TermAs[Fun2[Set[Nat], Nat, Int]]("λZ:set(num). λk:num. "+
								"    fock_sign(k, J) * "+
								"    &binomial(r, k) * "+
								"    (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))"))))
				factored := d.Have(
					"the factor of each mode comes out",
					"Σ_{k∈J} Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
						"&binomial(r, k) * "+
						"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V)) = "+
						"Σ_{k∈J} fock_sign(k, J) * "+
						"&binomial(r, k) * "+
						"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)",
					By(
						d.Have(
							"the factor of each mode comes out of the sum over states",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k ∈ J"},
								Conclusion: "Σ_{Z∈fock_cut(n)} fock_sign(k, J) * " +
									"&binomial(r, k) * " +
									"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V)) = " +
									"fock_sign(k, J) * " +
									"&binomial(r, k) * " +
									"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)",
							},
							Derive(func(e *Argument) {
								e.FixAs[Nat]("k")
								e.Assume()
								e.Show(
									"a constant factor passes through the sum",
									Simp(Fwd(FockProductDef)),
									ByArith(
										cutFinite,
										e.Have(
											"state by state",
											Statement{
												Binders:    "∀Z:set(num).",
												Hypotheses: []string{"Z ∈ fock_cut(n)"},
												Conclusion: "fock_sign(k, J) * " +
													"&binomial(r, k) * " +
													"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V)) = " +
													"fock_sign(k, J) * " +
													"&binomial(r, k) * " +
													"(Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))",
											},
											e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith() })),
										At(
											int_sum.ScaleTermwise,
											states,
											e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
												"    Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V)"),
											e.TermAs[Fun[Set[Nat], Int]](
												"λZ:set(num). "+
													"    fock_sign(k, J) * "+
													"    &binomial(r, k) * "+
													"    (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))"),
											e.TermAs[Int]("fock_sign(k, J) * &binomial(r, k)"))))
							})),
						int_sum.Congruence.At(
							J,
							d.TermAs[Fun[Nat, Int]]("λk:num. "+
								"    Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
								"    &binomial(r, k) * "+
								"    (Y(I ∖ {j}, b + &(r + 1 + j), U, Z) * Y(J ∖ {k}, c - &r + &k, Z, V))"),
							d.TermAs[Fun[Nat, Int]](
								"λk:num. "+
									"    fock_sign(k, J) * "+
									"    &binomial(r, k) * "+
									"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)"))))
				d.Show(
					"the single contractions of r against J",
					By(entered, exchanged, factored))
			}))
		perSite := a.Have(
			"at a site r below n the contraction of j passes the second factor",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"r < n"},
				Conclusion: "Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, «second»(r, insert(r, Z))) = " +
					"&binomial(r + j, j) * " +
					"((-&1) ^ card(J) * " +
					"    COND(r ∈ V, " +
					"        fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), " +
					"        &0) + " +
					"    Σ_{k∈J} fock_sign(k, J) * " +
					"    &binomial(r, k) * " +
					"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V))",
			},
			Derive(func(d *Argument) {
				r := d.FixAs[Nat]("r")
				d.Assume()
				bracket := d.Have(
					"state by state, the bracket of the annihilator at r with the second factor",
					Statement{
						Binders:    "∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n)"},
						Conclusion: "COND(r ∈ Z, &0, «second»(r, insert(r, Z))) = " +
							"&binomial(r + j, j) * (-&1) ^ card(J) * («rest»(r, Z) * «annihilatedAt»(r, Z)) + " +
							"&binomial(r + j, j) * («rest»(r, Z) * «contractedAt»(r, Z))",
					},
					Derive(func(e *Argument) {
						Z := e.FixAs[Set[Nat]]("Z")
						inZ := e.Assume()
						finZ := e.Have(
							"Z is finite",
							"finite(Z)",
							By(inZ, finiteStates))
						e.Show(
							"the bracket at r",
							ByArith(
								GroupPremises(inZ, pointwise.At(r, Z)),
								Scaled(e.TermAs[Int]("&binomial(r + j, j) * «rest»(r, Z)"),
									GroupPremises(modes, finJ, finZ, finiteV, At(FockAnnihilatorBracket, Y, J, Z, V, c, r)))))
					}))
				d.Show(
					"sum the two parts over the states",
					ByArith(
						cutFinite,
						bracket,
						int_sum.Congruence.At(
							states,
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). COND(r ∈ Z, &0, «second»(r, insert(r, Z)))"),
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    &binomial(r + j, j) * (-&1) ^ card(J) * («rest»(r, Z) * «annihilatedAt»(r, Z)) + "+
									"    &binomial(r + j, j) * («rest»(r, Z) * «contractedAt»(r, Z))")),
						At(int_sum.Combine, states,
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «rest»(r, Z) * «annihilatedAt»(r, Z)"),
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «rest»(r, Z) * «contractedAt»(r, Z)"),
							d.TermAs[Int]("&binomial(r + j, j) * (-&1) ^ card(J)"), d.TermAs[Int]("&binomial(r + j, j)")),
						Scaled(d.TermAs[Int]("&binomial(r + j, j) * (-&1) ^ card(J)"), annihilations.At(r)),
						Scaled(d.TermAs[Int]("&binomial(r + j, j)"), contractions.At(r))))
			}))
		toSites := a.Have(
			"pass to the sites below n and toggle",
			"Σ_{Z∈fock_cut(n)} Σ_{r∈Z} «second»(r, Z) = "+
				"Σ_{r<n} &binomial(r + j, j) * "+
				"((-&1) ^ card(J) * "+
				"    COND(r ∈ V, "+
				"        fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
				"        &0) + "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    &binomial(r, k) * "+
				"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V))",
			By(
				At(fockCutSites, n, a.TermAs[Fun2[Nat, Set[Nat], Int]]("«second»")),
				perSite,
				int_sum.Congruence.At(
					sites,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, «second»(r, insert(r, Z)))"),
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    &binomial(r + j, j) * "+
							"    ((-&1) ^ card(J) * "+
							"        COND(r ∈ V, "+
							"            fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
							"            &0) + "+
							"        Σ_{k∈J} fock_sign(k, J) * "+
							"        &binomial(r, k) * "+
							"        fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V))"))))
		separated := a.Have(
			"separate the annihilations of V from the contractions",
			"Σ_{r<n} &binomial(r + j, j) * "+
				"((-&1) ^ card(J) * "+
				"    COND(r ∈ V, "+
				"        fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
				"        &0) + "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    &binomial(r, k) * "+
				"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)) = "+
				"(-&1) ^ card(J) * "+
				"Σ_{r<n} COND(r ∈ V, &binomial(r + j, j) * fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), &0) + "+
				"Σ_{r<n} &binomial(r + j, j) * "+
				"Σ_{k∈J} fock_sign(k, J) * "+
				"&binomial(r, k) * "+
				"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)",
			By(
				At(num_segment.FiniteBelowStrict, n),
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ {x:num | x < n}"},
						Conclusion: "&binomial(r + j, j) * " +
							"((-&1) ^ card(J) * " +
							"    COND(r ∈ V, " +
							"        fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), " +
							"        &0) + " +
							"    Σ_{k∈J} fock_sign(k, J) * " +
							"    &binomial(r, k) * " +
							"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)) = " +
							"(-&1) ^ card(J) * " +
							"COND(r ∈ V, " +
							"    &binomial(r + j, j) * " +
							"    fock_sign(r, V) * " +
							"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), " +
							"    &0) + " +
							"&binomial(r + j, j) * " +
							"Σ_{k∈J} fock_sign(k, J) * " +
							"&binomial(r, k) * " +
							"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("r")
						d.Assume()
						d.Cases(d.Term("r ∈ V"))
						d.When(
							"r is occupied in V",
							func(e *Argument, occupied Fact) {
								e.Show(
									"the factor enters the annihilation",
									ByArith(occupied))
							})
						d.Otherwise(
							"r is vacant in V",
							func(e *Argument, vacant Fact) {
								e.Show(
									"there is no annihilation",
									ByArith(vacant))
							})
					})),
				int_sum.Congruence.At(
					sites,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r + j, j) * "+
						"    ((-&1) ^ card(J) * "+
						"        COND(r ∈ V, "+
						"            fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
						"            &0) + "+
						"        Σ_{k∈J} fock_sign(k, J) * "+
						"        &binomial(r, k) * "+
						"        fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V))"),
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    (-&1) ^ card(J) * "+
							"    COND(r ∈ V, "+
							"        &binomial(r + j, j) * "+
							"        fock_sign(r, V) * "+
							"        fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
							"        &0) + "+
							"    &binomial(r + j, j) * "+
							"    Σ_{k∈J} fock_sign(k, J) * "+
							"    &binomial(r, k) * "+
							"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)")),
				int_sum.Add.At(
					sites,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    (-&1) ^ card(J) * "+
							"    (COND(r ∈ V, "+
							"            &binomial(r + j, j) * "+
							"            fock_sign(r, V) * "+
							"            fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
							"            &0))"),
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    &binomial(r + j, j) * "+
							"    Σ_{k∈J} fock_sign(k, J) * "+
							"    &binomial(r, k) * "+
							"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)")),
				int_sum.ScalarLeft.At(
					a.TermAs[Int]("(-&1) ^ card(J)"),
					sites,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    COND(r ∈ V, "+
						"        &binomial(r + j, j) * "+
						"        fock_sign(r, V) * "+
						"        fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), "+
						"        &0)"))))
		onV := a.Have(
			"the annihilations below n are those of the sites of V",
			"Σ_{r<n} COND(r ∈ V, &binomial(r + j, j) * fock_sign(r, V) * fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r}), &0) = "+
				"Σ_{r∈V} &binomial(r + j, j) * "+
				"fock_sign(r, V) * "+
				"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r})",
			By(
				int_ring.MonoidalAdd,
				int_ring.NeutralAdd,
				int_sum.IntSumDef,
				a.Have(
					"the sites below n that V occupies are the sites of V",
					"{x:num | x ∈ {x:num | x < n} ∧ x ∈ V} = V",
					BySets(belowV, FockCutDef)),
				At(monoidal.Restrict, a.TermAs[Op[Int]](
					"int_add"), sites, a.TermAs[Fun[Nat, Bool]]("λr:num. r ∈ V"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r + j, j) * "+
						"    fock_sign(r, V) * "+
						"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r})"))))
		a.Show(
			"collect the creations and the contractions of j",
			ByArith(
				summed,
				exchangedU,
				creations,
				Scaled(signI, toSites),
				Scaled(signI, separated),
				Scaled(a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j) * (-&1) ^ card(J)"), onV)))
	}),
})}

// fockProductSecond — a product of two mode coefficients over the states below a cutoff,
// expanded along the least mode j of the second factor. A contraction of j at a site r
// of V stays behind; a creation of j at a site r of the intermediate state is carried
// through the first factor, which it passes with the sign (−1)^|J| and up to the single
// contractions of the creator at r against J, by the bracket of the creator with Y. The
// sites r of the intermediate states are the sites below the cutoff, and the creator that
// has passed the first factor removes a site of U.
var fockProductSecond = fockProductSecondThm{family.Add(registry.ProofEntry{
	Name: "fockProductSecond",
	Key:  "prop_1679cc5cc0216f2",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀b c:int. " +
			"∀n j:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(J)",
			"U ∈ fock_cut(n)",
			"finite(V)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
		},
		Conclusion: "fock_product(Y, n, J, c, U, I, b, V) = " +
			"(-&1) ^ card(J) * " +
			"Σ_{r∈U} &binomial(r, j) * " +
			"fock_sign(r, U) * " +
			"fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V) + " +
			"(-&1) ^ (card(I) - 1 + j) * " +
			"Σ_{r∈V} &binomial(r + j, j) * " +
			"fock_sign(r, V) * " +
			"fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r}) - " +
			"(-&1) ^ card(J) * " +
			"Σ_{r<n} &binomial(r, j) * " +
			"Σ_{k∈J} fock_sign(k, J) * " +
			"(-&1) ^ k * " +
			"&binomial(r + k, k) * " +
			"fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)",
		Abbrev: Abbrev{
			{Name: "first", Text: "λr:num. λZ:set(num). " +
				"    &binomial(r, j) * fock_sign(r, Z) * (Y(J, c, U, Z) * Y(I ∖ {j}, b - &r + &j, Z ∖ {r}, V))"},
			{Name: "second", Text: "λr:num. λZ:set(num). " +
				"    &binomial(r + j, j) * " +
				"    fock_sign(r, V) * " +
				"    (Y(J, c, U, Z) * Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r}))"},
			{Name: "rest", Text: "λr:num. λZ:set(num). Y(I ∖ {j}, b - &r + &j, Z, V)"},
			{Name: "addedAt", Text: "λr:num. λZ:set(num). " +
				"    COND(r ∈ Z, &0, fock_sign(r, Z) * Y(J, c, U, insert(r, Z)))"},
			{Name: "removedAt", Text: "λr:num. λZ:set(num). " +
				"    COND(r ∈ U, fock_sign(r, U) * Y(J, c, U ∖ {r}, Z), &0)"},
			{Name: "contractedAt", Text: "λr:num. λZ:set(num). " +
				"    Σ_{k∈J} fock_sign(k, J) * " +
				"    (-&1) ^ k * " +
				"    &binomial(r + k, k) * " +
				"    Y(J ∖ {k}, c + &(r + 1 + k), U, Z)"},
		},
	}, func(a *Argument, Y Term, I, J, U, V *Expr[Set[Nat]], b, c *Expr[Int], n, j *Expr[Nat],
		modes, finI, finJ, belowU, finV, jIn, least Fact) {
		states := a.TermAs[Set[Set[Nat]]]("fock_cut(n)")
		sites := a.TermAs[Set[Nat]]("{x:num | x < n}")
		signI := a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j)")
		signJ := a.TermAs[Int]("(-&1) ^ card(J)")
		finiteParts := a.Conjuncts(
			a.Have(
				"the states below n are finite, U among them",
				"finite(U) ∧ (∀Z:set(num). Z ∈ fock_cut(n) ⇒ finite(Z))",
				BySets(belowU, FockCutDef)),
			"U is finite",
			"every state below n is finite")
		finiteU, finiteStates := finiteParts[0], finiteParts[1]
		cutFinite := At(FockCutFinite, n)
		expanded := a.Have(
			"expand the second factor along j at every intermediate state",
			Statement{
				Binders:    "∀Z:set(num).",
				Hypotheses: []string{"Z ∈ fock_cut(n)"},
				Conclusion: "Y(J, c, U, Z) * Y(I, b, Z, V) = " +
					"Σ_{r∈Z} «first»(r, Z) + (-&1) ^ (card(I) - 1 + j) * Σ_{r∈V} «second»(r, Z)",
			},
			Derive(func(d *Argument) {
				Z := d.FixAs[Set[Nat]]("Z")
				inZ := d.Assume()
				finZ := d.Have(
					"Z is finite",
					"finite(Z)",
					By(inZ, finiteStates))
				front := d.TermAs[Int]("Y(J, c, U, Z)")
				firsts := d.Have(
					"the creations, behind the first factor",
					"Y(J, c, U, Z) * "+
						"Σ_{r∈Z} &binomial(r, j) * "+
						"fock_sign(r, Z) * "+
						"Y(I ∖ {j}, b - &r + &j, Z ∖ {r}, V) = "+
						"Σ_{r∈Z} «first»(r, Z)",
					By(
						finZ,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r ∈ Z"},
								Conclusion: "Y(J, c, U, Z) * " +
									"(&binomial(r, j) * fock_sign(r, Z) * Y(I ∖ {j}, b - &r + &j, Z ∖ {r}, V)) = " +
									"«first»(r, Z)",
							},
							d.ForEach(func(r *Expr[Nat]) Action { return ByArith() })),
						At(
							int_sum.ScaleTermwise,
							Z,
							d.TermAs[Fun[Nat, Int]](
								"λr:num. &binomial(r, j) * fock_sign(r, Z) * Y(I ∖ {j}, b - &r + &j, Z ∖ {r}, V)"),
							d.TermAs[Fun[Nat, Int]]("λr:num. «first»(r, Z)"),
							front)))
				seconds := d.Have(
					"the contractions, behind the first factor",
					"Y(J, c, U, Z) * "+
						"Σ_{r∈V} &binomial(r + j, j) * "+
						"fock_sign(r, V) * "+
						"Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r}) = "+
						"Σ_{r∈V} «second»(r, Z)",
					By(
						finV,
						d.Have(
							"term by term",
							Statement{
								Binders:    "∀r:num.",
								Hypotheses: []string{"r ∈ V"},
								Conclusion: "Y(J, c, U, Z) * " +
									"(&binomial(r + j, j) * fock_sign(r, V) * Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r})) = " +
									"«second»(r, Z)",
							},
							d.ForEach(func(r *Expr[Nat]) Action { return ByArith() })),
						At(
							int_sum.ScaleTermwise,
							V,
							d.TermAs[Fun[Nat, Int]]("λr:num. "+
								"    &binomial(r + j, j) * fock_sign(r, V) * Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r})"),
							d.TermAs[Fun[Nat, Int]]("λr:num. «second»(r, Z)"),
							front)))
				d.Show(
					"the expansion of the second factor, behind the first",
					ByArith(
						Scaled(
							front, GroupPremises(finI, finZ, finV, jIn, least, FockModesExpand.Read(modes).At(I, Z, V, j, b))),
						firsts,
						Scaled(signI, seconds)))
			}))
		summed := a.Have(
			"sum over the intermediate states",
			"fock_product(Y, n, J, c, U, I, b, V) = "+
				"Σ_{Z∈fock_cut(n)} Σ_{r∈Z} «first»(r, Z) + "+
				"(-&1) ^ (card(I) - 1 + j) * Σ_{Z∈fock_cut(n)} Σ_{r∈V} «second»(r, Z)",
			Simp(Fwd(FockProductDef)),
			ByArith(
				cutFinite,
				expanded,
				int_sum.Congruence.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]](
						"λZ:set(num). Y(J, c, U, Z) * Y(I, b, Z, V)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
						"    Σ_{r∈Z} «first»(r, Z) + (-&1) ^ (card(I) - 1 + j) * Σ_{r∈V} «second»(r, Z)")),
				int_sum.Add.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r∈Z} «first»(r, Z)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). (-&1) ^ (card(I) - 1 + j) * (Σ_{r∈V} «second»(r, Z))")),
				int_sum.ScalarLeft.At(
					signI,
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Σ_{r∈V} «second»(r, Z)"))))
		exchangedV := a.Have(
			"exchange the sums over the states and over the sites of V",
			"Σ_{Z∈fock_cut(n)} Σ_{r∈V} «second»(r, Z) = Σ_{r∈V} Σ_{Z∈fock_cut(n)} «second»(r, Z)",
			Unfold(int_sum.IntSumDef),
			By(
				cutFinite,
				finV,
				int_ring.MonoidalAdd,
				At(monoidal.Swap, a.TermAs[Op[Int]]("int_add"), states, V,
					a.TermAs[Fun2[Set[Nat], Nat, Int]]("λZ:set(num). λr:num. «second»(r, Z)"))))
		contractionsV := a.Have(
			"the contractions of j stay behind the product",
			"Σ_{r∈V} Σ_{Z∈fock_cut(n)} «second»(r, Z) = "+
				"Σ_{r∈V} &binomial(r + j, j) * "+
				"fock_sign(r, V) * "+
				"fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r})",
			By(
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ V"},
						Conclusion: "Σ_{Z∈fock_cut(n)} «second»(r, Z) = " +
							"&binomial(r + j, j) * " +
							"fock_sign(r, V) * " +
							"fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r})",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("r")
						d.Assume()
						d.Show(
							"the factor of the contraction comes out of the sum over states",
							Simp(Fwd(FockProductDef)),
							ByArith(
								cutFinite,
								d.Have(
									"state by state",
									Statement{
										Binders:    "∀Z:set(num).",
										Hypotheses: []string{"Z ∈ fock_cut(n)"},
										Conclusion: "&binomial(r + j, j) * " +
											"fock_sign(r, V) * " +
											"(Y(J, c, U, Z) * Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r})) = " +
											"«second»(r, Z)",
									},
									d.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith() })),
								At(
									int_sum.ScaleTermwise,
									states,
									d.TermAs[Fun[Set[Nat], Int]](
										"λZ:set(num). Y(J, c, U, Z) * Y(I ∖ {j}, b + &(r + 1 + j), Z, V ∖ {r})"),
									d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «second»(r, Z)"),
									d.TermAs[Int]("&binomial(r + j, j) * fock_sign(r, V)"))))
					})),
				int_sum.Congruence.At(
					V,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. Σ_{Z∈fock_cut(n)} «second»(r, Z)"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r + j, j) * "+
						"    fock_sign(r, V) * "+
						"    fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r})"))))
		pointwise := a.Have(
			"a creation of j at a site r vacant in Z is r created in Z, then the second factor without j",
			Statement{
				Binders:    "∀r:num. ∀Z:set(num).",
				Hypotheses: []string{"Z ∈ fock_cut(n)"},
				Conclusion: "COND(r ∈ Z, &0, «first»(r, insert(r, Z))) = " +
					"&binomial(r, j) * («addedAt»(r, Z) * «rest»(r, Z))",
			},
			Derive(func(d *Argument) {
				r := d.FixAs[Nat]("r")
				Z := d.FixAs[Set[Nat]]("Z")
				inZ := d.Assume()
				finZ := d.Have(
					"Z is finite",
					"finite(Z)",
					By(inZ, finiteStates))
				d.Cases(d.Term("r ∈ Z"))
				d.When(
					"r is occupied in Z: both sides vanish",
					func(e *Argument, occupied Fact) {
						e.Show(
							"nothing is created at an occupied site",
							ByArith(occupied))
					})
				d.Otherwise(
					"r is vacant in Z: creating at r in Z ∪ {r} returns Z",
					func(e *Argument, vacant Fact) {
						e.Show(
							"the sign at r is the same in Z and in Z ∪ {r}",
							ByArith(
								vacant,
								e.Have(
									"removing the created r returns Z",
									"insert(r, Z) ∖ {r} = Z",
									BySets(vacant)),
								GroupPremises(finZ, vacant, At(fockSignInsert, Z, r, r))))
					})
			}))
		removals := a.Have(
			"a creation that has passed the first factor removes a site of U",
			"∀r:num. "+
				"    Σ_{Z∈fock_cut(n)} «removedAt»(r, Z) * «rest»(r, Z) = "+
				"    COND(r ∈ U, fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), &0)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("r")
				d.Cases(d.Term("r ∈ U"))
				d.When(
					"r is occupied in U",
					func(e *Argument, occupied Fact) {
						e.Show(
							"the sign at r comes out of the sum over states",
							Simp(Fwd(FockProductDef)),
							ByArith(
								occupied,
								cutFinite,
								e.Have(
									"state by state",
									Statement{
										Binders:    "∀Z:set(num).",
										Hypotheses: []string{"Z ∈ fock_cut(n)"},
										Conclusion: "fock_sign(r, U) * (Y(J, c, U ∖ {r}, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)) = " +
											"«removedAt»(r, Z) * «rest»(r, Z)",
									},
									e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith(occupied) })),
								At(
									int_sum.ScaleTermwise,
									states,
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(J, c, U ∖ {r}, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)"),
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «removedAt»(r, Z) * «rest»(r, Z)"),
									e.TermAs[Int]("fock_sign(r, U)"))))
					})
				d.Otherwise(
					"r is vacant in U: nothing is removed",
					func(e *Argument, vacant Fact) {
						e.Show(
							"every term vanishes",
							ByArith(
								vacant,
								e.Have(
									"state by state",
									"∀Z:set(num). Z ∈ fock_cut(n) ⇒ «removedAt»(r, Z) * «rest»(r, Z) = &0",
									e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith(vacant) })),
								At(int_sum.Vanish, states,
									e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «removedAt»(r, Z) * «rest»(r, Z)"))))
					})
			}))
		contractions := a.Have(
			"the single contractions of the creator at r against J",
			"∀r:num. "+
				"    Σ_{Z∈fock_cut(n)} «contractedAt»(r, Z) * «rest»(r, Z) = "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    (-&1) ^ k * "+
				"    &binomial(r + k, k) * "+
				"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("r")
				inner := d.Have(
					"the second factor enters the sum over the modes of J",
					Statement{
						Binders:    "∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n)"},
						Conclusion: "«contractedAt»(r, Z) * «rest»(r, Z) = " +
							"Σ_{k∈J} fock_sign(k, J) * " +
							"(-&1) ^ k * " +
							"&binomial(r + k, k) * " +
							"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))",
					},
					Derive(func(e *Argument) {
						e.FixAs[Set[Nat]]("Z")
						e.Assume()
						e.Show(
							"term by term",
							ByArith(
								finJ,
								e.Have(
									"mode by mode",
									Statement{
										Binders:    "∀k:num.",
										Hypotheses: []string{"k ∈ J"},
										Conclusion: "«rest»(r, Z) * " +
											"(fock_sign(k, J) * (-&1) ^ k * &binomial(r + k, k) * Y(J ∖ {k}, c + &(r + 1 + k), U, Z)) = " +
											"fock_sign(k, J) * " +
											"(-&1) ^ k * " +
											"&binomial(r + k, k) * " +
											"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))",
									},
									e.ForEach(func(k *Expr[Nat]) Action { return ByArith() })),
								At(
									int_sum.ScaleTermwise,
									J,
									e.TermAs[Fun[Nat, Int]]("λk:num. "+
										"    fock_sign(k, J) * (-&1) ^ k * &binomial(r + k, k) * Y(J ∖ {k}, c + &(r + 1 + k), U, Z)"),
									e.TermAs[Fun[Nat, Int]]("λk:num. "+
										"    fock_sign(k, J) * "+
										"    (-&1) ^ k * "+
										"    &binomial(r + k, k) * "+
										"    (Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))"),
									e.TermAs[Int]("«rest»(r, Z)"))))
					}))
				entered := d.Have(
					"the second factor enters the sum over the modes, state by state",
					"Σ_{Z∈fock_cut(n)} «contractedAt»(r, Z) * «rest»(r, Z) = "+
						"Σ_{Z∈fock_cut(n)} Σ_{k∈J} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"&binomial(r + k, k) * "+
						"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))",
					By(
						inner,
						int_sum.Congruence.At(
							states,
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). «contractedAt»(r, Z) * «rest»(r, Z)"),
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
								"    Σ_{k∈J} fock_sign(k, J) * "+
								"    (-&1) ^ k * "+
								"    &binomial(r + k, k) * "+
								"    (Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))"))))
				exchanged := d.Have(
					"exchange the sums over states and modes",
					"Σ_{Z∈fock_cut(n)} Σ_{k∈J} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"&binomial(r + k, k) * "+
						"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)) = "+
						"Σ_{k∈J} Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"&binomial(r + k, k) * "+
						"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))",
					Unfold(int_sum.IntSumDef),
					By(
						cutFinite,
						finJ,
						int_ring.MonoidalAdd,
						At(monoidal.Swap, d.TermAs[Op[Int]]("int_add"), states, J,
							d.TermAs[Fun2[Set[Nat], Nat, Int]]("λZ:set(num). λk:num. "+
								"    fock_sign(k, J) * "+
								"    (-&1) ^ k * "+
								"    &binomial(r + k, k) * "+
								"    (Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))"))))
				factored := d.Have(
					"the factor of each mode comes out",
					"Σ_{k∈J} Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"&binomial(r + k, k) * "+
						"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)) = "+
						"Σ_{k∈J} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"&binomial(r + k, k) * "+
						"fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)",
					By(
						d.Have(
							"mode by mode",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k ∈ J"},
								Conclusion: "Σ_{Z∈fock_cut(n)} fock_sign(k, J) * " +
									"(-&1) ^ k * " +
									"&binomial(r + k, k) * " +
									"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)) = " +
									"fock_sign(k, J) * " +
									"(-&1) ^ k * " +
									"&binomial(r + k, k) * " +
									"fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)",
							},
							Derive(func(e *Argument) {
								e.FixAs[Nat]("k")
								e.Assume()
								e.Show(
									"a constant factor passes through the sum",
									Simp(Fwd(FockProductDef)),
									ByArith(
										cutFinite,
										e.Have(
											"state by state",
											Statement{
												Binders:    "∀Z:set(num).",
												Hypotheses: []string{"Z ∈ fock_cut(n)"},
												Conclusion: "fock_sign(k, J) * " +
													"(-&1) ^ k * " +
													"&binomial(r + k, k) * " +
													"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)) = " +
													"fock_sign(k, J) * " +
													"(-&1) ^ k * " +
													"&binomial(r + k, k) * " +
													"(Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))",
											},
											e.ForEach(func(Z *Expr[Set[Nat]]) Action { return ByArith() })),
										At(
											int_sum.ScaleTermwise,
											states,
											e.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). "+
												"    Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V)"),
											e.TermAs[Fun[Set[Nat], Int]](
												"λZ:set(num). "+
													"    fock_sign(k, J) * "+
													"    (-&1) ^ k * "+
													"    &binomial(r + k, k) * "+
													"    (Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))"),
											e.TermAs[Int]("fock_sign(k, J) * (-&1) ^ k * &binomial(r + k, k)"))))
							})),
						int_sum.Congruence.At(
							J,
							d.TermAs[Fun[Nat, Int]](
								"λk:num. "+
									"    Σ_{Z∈fock_cut(n)} fock_sign(k, J) * "+
									"    (-&1) ^ k * "+
									"    &binomial(r + k, k) * "+
									"    (Y(J ∖ {k}, c + &(r + 1 + k), U, Z) * Y(I ∖ {j}, b - &r + &j, Z, V))"),
							d.TermAs[Fun[Nat, Int]](
								"λk:num. "+
									"    fock_sign(k, J) * "+
									"    (-&1) ^ k * "+
									"    &binomial(r + k, k) * "+
									"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)"))))
				d.Show(
					"the single contractions of the creator against J",
					By(entered, exchanged, factored))
			}))
		perSite := a.Have(
			"at a site r below n the creation of j passes the first factor",
			Statement{
				Binders:    "∀r:num.",
				Hypotheses: []string{"r < n"},
				Conclusion: "Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, «first»(r, insert(r, Z))) = " +
					"&binomial(r, j) * " +
					"((-&1) ^ card(J) * " +
					"    COND(r ∈ U, " +
					"        fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), " +
					"        &0) - " +
					"    (-&1) ^ card(J) * " +
					"    Σ_{k∈J} fock_sign(k, J) * " +
					"    (-&1) ^ k * " +
					"    &binomial(r + k, k) * " +
					"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))",
			},
			Derive(func(d *Argument) {
				r := d.FixAs[Nat]("r")
				d.Assume()
				square := d.Have(
					"the sign of J squares to one",
					"(-int_of_num(1)) ^ card(J) * (-int_of_num(1)) ^ card(J) = int_of_num(1)",
					ByArith(At(int_pow.NegOnePowValues, d.TermAs[Nat]("card(J)"))))
				bracket := d.Have(
					"state by state, the bracket of the creator at r with the first factor",
					Statement{
						Binders:    "∀Z:set(num).",
						Hypotheses: []string{"Z ∈ fock_cut(n)"},
						Conclusion: "COND(r ∈ Z, &0, «first»(r, insert(r, Z))) = " +
							"&binomial(r, j) * (-&1) ^ card(J) * («removedAt»(r, Z) * «rest»(r, Z)) + " +
							"-(&binomial(r, j) * (-&1) ^ card(J)) * («contractedAt»(r, Z) * «rest»(r, Z))",
					},
					Derive(func(e *Argument) {
						Z := e.FixAs[Set[Nat]]("Z")
						inZ := e.Assume()
						finZ := e.Have(
							"Z is finite",
							"finite(Z)",
							By(inZ, finiteStates))
						e.Show(
							"the bracket at r",
							ByArith(
								GroupPremises(inZ, pointwise.At(r, Z)),
								Scaled(e.TermAs[Int]("&binomial(r, j) * (-&1) ^ card(J) * «rest»(r, Z)"),
									GroupPremises(modes, finJ, finiteU, finZ, At(FockCreatorBracket, Y, J, U, Z, c, r))),
								Scaled(e.TermAs[Int]("&binomial(r, j) * «addedAt»(r, Z) * «rest»(r, Z)"), square)))
					}))
				d.Show(
					"sum the two parts over the states",
					ByArith(
						cutFinite,
						bracket,
						int_sum.Congruence.At(
							states,
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). COND(r ∈ Z, &0, «first»(r, insert(r, Z)))"),
							d.TermAs[Fun[Set[Nat], Int]](
								"λZ:set(num). "+
									"    &binomial(r, j) * (-&1) ^ card(J) * («removedAt»(r, Z) * «rest»(r, Z)) + "+
									"    -(&binomial(r, j) * (-&1) ^ card(J)) * («contractedAt»(r, Z) * «rest»(r, Z))")),
						At(int_sum.Combine, states,
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «removedAt»(r, Z) * «rest»(r, Z)"),
							d.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). «contractedAt»(r, Z) * «rest»(r, Z)"),
							d.TermAs[Int]("&binomial(r, j) * (-&1) ^ card(J)"),
							d.TermAs[Int]("-(&binomial(r, j) * (-&1) ^ card(J))")),
						Scaled(d.TermAs[Int]("&binomial(r, j) * (-&1) ^ card(J)"), removals.At(r)),
						Scaled(d.TermAs[Int]("&binomial(r, j) * (-&1) ^ card(J)"), contractions.At(r))))
			}))
		toSites := a.Have(
			"pass to the sites below n and toggle",
			"Σ_{Z∈fock_cut(n)} Σ_{r∈Z} «first»(r, Z) = "+
				"Σ_{r<n} &binomial(r, j) * "+
				"((-&1) ^ card(J) * "+
				"    COND(r ∈ U, "+
				"        fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
				"        &0) - "+
				"    (-&1) ^ card(J) * "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    (-&1) ^ k * "+
				"    &binomial(r + k, k) * "+
				"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))",
			By(
				At(fockCutSites, n, a.TermAs[Fun2[Nat, Set[Nat], Int]]("«first»")),
				perSite,
				int_sum.Congruence.At(
					sites,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. Σ_{Z∈fock_cut(n)} COND(r ∈ Z, &0, «first»(r, insert(r, Z)))"),
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    &binomial(r, j) * "+
							"    ((-&1) ^ card(J) * "+
							"        COND(r ∈ U, "+
							"            fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
							"            &0) - "+
							"        (-&1) ^ card(J) * "+
							"        Σ_{k∈J} fock_sign(k, J) * "+
							"        (-&1) ^ k * "+
							"        &binomial(r + k, k) * "+
							"        fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))"))))
		separated := a.Have(
			"separate the removals from U from the contractions",
			"Σ_{r<n} &binomial(r, j) * "+
				"((-&1) ^ card(J) * "+
				"    COND(r ∈ U, "+
				"        fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
				"        &0) - "+
				"    (-&1) ^ card(J) * "+
				"    Σ_{k∈J} fock_sign(k, J) * "+
				"    (-&1) ^ k * "+
				"    &binomial(r + k, k) * "+
				"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)) = "+
				"(-&1) ^ card(J) * "+
				"Σ_{r<n} COND(r ∈ U, &binomial(r, j) * fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), &0) + "+
				"-((-&1) ^ card(J)) * "+
				"Σ_{r<n} &binomial(r, j) * "+
				"Σ_{k∈J} fock_sign(k, J) * "+
				"(-&1) ^ k * "+
				"&binomial(r + k, k) * "+
				"fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)",
			By(
				At(num_segment.FiniteBelowStrict, n),
				a.Have(
					"site by site",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ {x:num | x < n}"},
						Conclusion: "&binomial(r, j) * " +
							"((-&1) ^ card(J) * " +
							"    COND(r ∈ U, " +
							"        fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), " +
							"        &0) - " +
							"    (-&1) ^ card(J) * " +
							"    Σ_{k∈J} fock_sign(k, J) * " +
							"    (-&1) ^ k * " +
							"    &binomial(r + k, k) * " +
							"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)) = " +
							"(-&1) ^ card(J) * " +
							"COND(r ∈ U, " +
							"    &binomial(r, j) * " +
							"    fock_sign(r, U) * " +
							"    fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), " +
							"    &0) + " +
							"-((-&1) ^ card(J)) * " +
							"(&binomial(r, j) * " +
							"    Σ_{k∈J} fock_sign(k, J) * " +
							"    (-&1) ^ k * " +
							"    &binomial(r + k, k) * " +
							"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))",
					},
					Derive(func(d *Argument) {
						d.FixAs[Nat]("r")
						d.Assume()
						d.Cases(d.Term("r ∈ U"))
						d.When(
							"r is occupied in U",
							func(e *Argument, occupied Fact) {
								e.Show(
									"the factor enters the removal",
									ByArith(occupied))
							})
						d.Otherwise(
							"r is vacant in U",
							func(e *Argument, vacant Fact) {
								e.Show(
									"there is no removal",
									ByArith(vacant))
							})
					})),
				int_sum.Congruence.At(
					sites,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r, j) * "+
						"    ((-&1) ^ card(J) * "+
						"        COND(r ∈ U, "+
						"            fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
						"            &0) - "+
						"        (-&1) ^ card(J) * "+
						"        Σ_{k∈J} fock_sign(k, J) * "+
						"        (-&1) ^ k * "+
						"        &binomial(r + k, k) * "+
						"        fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))"),
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    (-&1) ^ card(J) * "+
							"    COND(r ∈ U, "+
							"        &binomial(r, j) * "+
							"        fock_sign(r, U) * "+
							"        fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
							"        &0) + "+
							"    -((-&1) ^ card(J)) * "+
							"    (&binomial(r, j) * "+
							"        Σ_{k∈J} fock_sign(k, J) * "+
							"        (-&1) ^ k * "+
							"        &binomial(r + k, k) * "+
							"        fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V))")),
				At(int_sum.Combine, sites,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    COND(r ∈ U, "+
						"        &binomial(r, j) * "+
						"        fock_sign(r, U) * "+
						"        fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), "+
						"        &0)"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r, j) * "+
						"    Σ_{k∈J} fock_sign(k, J) * "+
						"    (-&1) ^ k * "+
						"    &binomial(r + k, k) * "+
						"    fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)"),
					signJ, a.TermAs[Int]("-((-&1) ^ card(J))"))))
		onU := a.Have(
			"the removals below n are those of the sites of U",
			"Σ_{r<n} COND(r ∈ U, &binomial(r, j) * fock_sign(r, U) * fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V), &0) = "+
				"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V)",
			By(
				int_ring.MonoidalAdd,
				int_ring.NeutralAdd,
				int_sum.IntSumDef,
				a.Have(
					"the sites below n that U occupies are the sites of U",
					"{x:num | x ∈ {x:num | x < n} ∧ x ∈ U} = U",
					BySets(belowU, FockCutDef)),
				At(monoidal.Restrict, a.TermAs[Op[Int]](
					"int_add"), sites, a.TermAs[Fun[Nat, Bool]]("λr:num. r ∈ U"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r, j) * "+
						"    fock_sign(r, U) * "+
						"    fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V)"))))
		a.Show(
			"collect the creations and the contractions of j",
			ByArith(
				summed,
				toSites,
				separated,
				Scaled(signJ, onU),
				Scaled(signI, exchangedV),
				Scaled(signI, contractionsV)))
	}),
})}

// fockBracketExpand — the supercommutator of two mode coefficients over the states below a
// cutoff, expanded along the least mode j of the first: the creations of j at the sites of U
// and its contractions at the sites of V give supercommutators without j, and what is left
// are the single contractions of j with the modes of J, in either order of the product.
// Expand each order by the product expansions along j; the sign of the exchange of I with J
// is that of I ∖ {j} with J times (−1)^|J|.
var fockBracketExpand = fockBracketExpandThm{family.Add(registry.ProofEntry{
	Name: "fockBracketExpand",
	Key:  "prop_791982b4df8fab09",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀b c:int. " +
			"∀n j:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(J)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
		},
		Conclusion: "fock_supercommutator(Y, n, I, J, b, c, U, V) = " +
			"Σ_{r∈U} &binomial(r, j) * " +
			"fock_sign(r, U) * " +
			"fock_supercommutator(Y, n, I ∖ {j}, J, b - &r + &j, c, U ∖ {r}, V) + " +
			"(-&1) ^ (card(I) - 1 + j) * " +
			"((-&1) ^ card(J) * " +
			"    Σ_{r∈V} &binomial(r + j, j) * " +
			"    fock_sign(r, V) * " +
			"    fock_supercommutator(Y, n, I ∖ {j}, J, b + &(r + 1 + j), c, U, V ∖ {r}) + " +
			"    «forward») + " +
			"(-&1) ^ (card(I ∖ {j}) * card(J)) * «backward»",
		Abbrev: Abbrev{
			{Name: "forward", Text: "Σ_{r<n} &binomial(r + j, j) * " +
				"Σ_{k∈J} fock_sign(k, J) * " +
				"&binomial(r, k) * " +
				"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J ∖ {k}, c - &r + &k, V)"},
			{Name: "backward", Text: "Σ_{r<n} &binomial(r, j) * " +
				"Σ_{k∈J} fock_sign(k, J) * " +
				"(-&1) ^ k * " +
				"&binomial(r + k, k) * " +
				"fock_product(Y, n, J ∖ {k}, c + &(r + 1 + k), U, I ∖ {j}, b - &r + &j, V)"},
			{Name: "createdFirst", Text: "Σ_{r∈U} &binomial(r, j) * " +
				"fock_sign(r, U) * " +
				"fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V)"},
			{Name: "createdSecond", Text: "Σ_{r∈U} &binomial(r, j) * " +
				"fock_sign(r, U) * " +
				"fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V)"},
			{Name: "contractedFirst", Text: "Σ_{r∈V} &binomial(r + j, j) * " +
				"fock_sign(r, V) * " +
				"fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r})"},
			{Name: "contractedSecond", Text: "Σ_{r∈V} &binomial(r + j, j) * " +
				"fock_sign(r, V) * " +
				"fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r})"},
		},
	}, func(a *Argument, Y Term, I, J, U, V *Expr[Set[Nat]], b, c *Expr[Int], n, j *Expr[Nat],
		modes, finI, finJ, belowU, belowV, jIn, least Fact) {
		finU := a.Have(
			"U is finite",
			"finite(U)",
			BySets(belowU, FockCutDef))
		finV := a.Have(
			"V is finite",
			"finite(V)",
			BySets(belowV, FockCutDef))
		removed := a.Conjuncts(
			GroupPremises(finI, jIn, At(FockRemoveSite, I, j)),
			"I ∖ {j} is finite",
			"I has one mode more than I ∖ {j}",
			"and the weight of j more",
			"and its sites sum to j more")
		signJ := a.TermAs[Int]("(-&1) ^ card(J)")
		exchanged := a.TermAs[Int]("(-&1) ^ (card(I ∖ {j}) * card(J))")
		exponent := a.Have(
			"the exponent of the exchange sign loses card(J) with j",
			"card(I) * card(J) = card(I ∖ {j}) * card(J) + card(J)",
			ByArith(Scaled(a.TermAs[Nat]("card(J)"), removed[1])))
		split := a.Have(
			"so the exchange sign of I and J is that of I ∖ {j} and J times (−1)^|J|",
			"(-int_of_num(1)) ^ (card(I) * card(J)) = "+
				"(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J)) * (-int_of_num(1)) ^ card(J)",
			ByArith(
				exponent,
				int_pow.PowAdd.At(
					a.TermAs[Int]("-int_of_num(1)"),
					a.TermAs[Nat]("card(I ∖ {j}) * card(J)"),
					a.TermAs[Nat]("card(J)"))))
		square := a.Have(
			"(−1)^|J| squares to one",
			"(-int_of_num(1)) ^ card(J) * (-int_of_num(1)) ^ card(J) = &1",
			ByArith(int_pow.NegOnePowValues.At(a.TermAs[Nat]("card(J)"))))
		sign := a.Have(
			"and the exchange sign of I and J times (−1)^|J| is that of I ∖ {j} and J",
			"(-int_of_num(1)) ^ (card(I) * card(J)) * (-int_of_num(1)) ^ card(J) = "+
				"(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J))",
			ByArith(Scaled(signJ, split), Scaled(exchanged, square)))
		created := a.Have(
			"the creations of j in the two orders make the supercommutators without j",
			"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_supercommutator(Y, n, I ∖ {j}, J, b - &r + &j, c, U ∖ {r}, V) = "+
				"«createdFirst» - (-&1) ^ (card(I ∖ {j}) * card(J)) * «createdSecond»",
			Simp(Fwd(FockSupercommutatorDef)),
			ByArith(
				finU,
				int_sum.Sub.At(U,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    &binomial(r, j) * "+
							"    fock_sign(r, U) * "+
							"    fock_product(Y, n, I ∖ {j}, b - &r + &j, U ∖ {r}, J, c, V)"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    (-&1) ^ (card(I ∖ {j}) * card(J)) * "+
						"    (&binomial(r, j) * "+
						"        fock_sign(r, U) * "+
						"        fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V))")),
				int_sum.ScalarLeft.At(
					exchanged,
					U,
					a.TermAs[Fun[Nat, Int]](
						"λr:num. "+
							"    &binomial(r, j) * "+
							"    fock_sign(r, U) * "+
							"    fock_product(Y, n, J, c, U ∖ {r}, I ∖ {j}, b - &r + &j, V)"))))
		contracted := a.Have(
			"and so do its contractions with the sites of V",
			"Σ_{r∈V} &binomial(r + j, j) * "+
				"fock_sign(r, V) * "+
				"fock_supercommutator(Y, n, I ∖ {j}, J, b + &(r + 1 + j), c, U, V ∖ {r}) = "+
				"«contractedFirst» - (-&1) ^ (card(I ∖ {j}) * card(J)) * «contractedSecond»",
			Simp(Fwd(FockSupercommutatorDef)),
			ByArith(
				finV,
				int_sum.Sub.At(V,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r + j, j) * "+
						"    fock_sign(r, V) * "+
						"    fock_product(Y, n, I ∖ {j}, b + &(r + 1 + j), U, J, c, V ∖ {r})"),
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    (-&1) ^ (card(I ∖ {j}) * card(J)) * "+
						"    (&binomial(r + j, j) * "+
						"        fock_sign(r, V) * "+
						"        fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r}))")),
				int_sum.ScalarLeft.At(
					exchanged,
					V,
					a.TermAs[Fun[Nat, Int]]("λr:num. "+
						"    &binomial(r + j, j) * "+
						"    fock_sign(r, V) * "+
						"    fock_product(Y, n, J, c, U, I ∖ {j}, b + &(r + 1 + j), V ∖ {r})"))))
		a.Show(
			"expand both orders of the product along j and collect",
			CalcEq(
				Leg(
					a.TermAs[Int]("«createdFirst» + "+
						"(-&1) ^ (card(I) - 1 + j) * ((-&1) ^ card(J) * «contractedFirst» + «forward») - "+
						"(-&1) ^ (card(I) * card(J)) * "+
						"((-&1) ^ card(J) * «createdSecond» + "+
						"    (-&1) ^ (card(I) - 1 + j) * «contractedSecond» - "+
						"    (-&1) ^ card(J) * «backward»)"),
					"expand each order of the product along j",
					ByArith(
						At(FockSupercommutatorDef, Y, n, I, J, b, c, U, V),
						GroupPremises(
							modes, finI, finJ, finU, belowV, jIn, least, At(fockProductFirst, Y, I, J, U, V, b, c, n, j)),
						GroupPremises(
							modes, finI, finJ, belowU, finV, jIn, least, At(fockProductSecond, Y, I, J, U, V, b, c, n, j)))),
				Leg(
					a.TermAs[Int]("(«createdFirst» - (-&1) ^ (card(I ∖ {j}) * card(J)) * «createdSecond») + "+
						"(-&1) ^ (card(I) - 1 + j) * "+
						"((-&1) ^ card(J) * "+
						"    («contractedFirst» - (-&1) ^ (card(I ∖ {j}) * card(J)) * «contractedSecond») + "+
						"    «forward») + "+
						"(-&1) ^ (card(I ∖ {j}) * card(J)) * «backward»"),
					"the exchange signs of I and of I ∖ {j} with J differ by (−1)^|J|",
					ByArith(
						Scaled(a.TermAs[Int]("«createdSecond»"), sign),
						Scaled(a.TermAs[Int]("«backward»"), sign),
						Scaled(a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j) * «contractedSecond»"), split))),
				FinalLeg(
					"the creations and the contractions of j make the supercommutators without j",
					ByArith(created, contracted))))
	}),
})}

// fockWickExpand — the binomially weighted supercommutator Q(I, J, M, x, y) of two mode
// coefficients, expanded along the least mode j of I: the creations of j at the sites of U
// and its contractions at the sites of V give the same weighted supercommutators without
// j, at shifted x, and the contractions of j with each mode k of J leave a double sum
// over the weight index a and the site r, forward and backward. Expand the
// supercommutator at every weight by fockBracketExpand, split the sum over the weights,
// and carry each factor of a site or a mode out to its own sum.
var fockWickExpand = fockWickExpandThm{family.Add(registry.ProofEntry{
	Name: "fockWickExpand",
	Key:  "prop_3cd719477d023305",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀x y:int. " +
			"∀M n j:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(J)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
		},
		Conclusion: "fock_weighted_supercommutator(Y, n, I, J, M, x, y, U, V) = " +
			"Σ_{r∈U} &binomial(r, j) * " +
			"fock_sign(r, U) * " +
			"fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x + &r - &j, y, U ∖ {r}, V) + " +
			"(-&1) ^ (card(I) - 1 + j) * " +
			"((-&1) ^ card(J) * " +
			"    Σ_{r∈V} &binomial(r + j, j) * " +
			"    fock_sign(r, V) * " +
			"    fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x - &(r + 1 + j), y, U, V ∖ {r}) + " +
			"    Σ_{k∈J} fock_sign(k, J) * «forward»(k)) + " +
			"(-&1) ^ (card(I ∖ {j}) * card(J)) * Σ_{k∈J} fock_sign(k, J) * (-&1) ^ k * «backward»(k)",
		Abbrev: Abbrev{
			{Name: "forward", Text: "λk:num. " +
				"    Σ_{a<M + 1} (Σ_{r<n} (-&1) ^ a * &binomial(M, a) * &binomial(r + j, j) * &binomial(r, k) * fock_product(Y, n, I ∖ {j}, &(a + r) + &j - x - &M, U, J ∖ {k}, y - &(a + r) + &k, V))"},
			{Name: "backward", Text: "λk:num. " +
				"    Σ_{a<M + 1} (Σ_{r<n} (-&1) ^ a * &binomial(M, a) * &binomial(r, j) * &binomial(r + k, k) * fock_product(Y, n, J ∖ {k}, y - (&a - &r) + &1 + &k, U, I ∖ {j}, &a - &r - x - &(M + 1) + &j, V))"},
			{Name: "createdAt", Text: "λa:num. " +
				"    Σ_{r∈U} &binomial(r, j) * " +
				"    fock_sign(r, U) * " +
				"    fock_supercommutator(Y, n, I ∖ {j}, J, &a - x - &(M + 1) - &r + &j, y - &a, U ∖ {r}, V)"},
			{Name: "contractedAt", Text: "λa:num. " +
				"    Σ_{r∈V} &binomial(r + j, j) * " +
				"    fock_sign(r, V) * " +
				"    fock_supercommutator(Y, n, I ∖ {j}, J, &a - x - &(M + 1) + &(r + 1 + j), y - &a, U, V ∖ {r})"},
			{Name: "forwardAt", Text: "λa:num. " +
				"    Σ_{r<n} &binomial(r + j, j) * " +
				"    Σ_{k∈J} fock_sign(k, J) * " +
				"    &binomial(r, k) * " +
				"    fock_product(Y, " +
				"        n, " +
				"        I ∖ {j}, " +
				"        &a - x - &(M + 1) + &(r + 1 + j), " +
				"        U, " +
				"        J ∖ {k}, " +
				"        y - &a - &r + &k, " +
				"        V)"},
			{Name: "backwardAt", Text: "λa:num. " +
				"    Σ_{r<n} &binomial(r, j) * " +
				"    Σ_{k∈J} fock_sign(k, J) * " +
				"    (-&1) ^ k * " +
				"    &binomial(r + k, k) * " +
				"    fock_product(Y, " +
				"        n, " +
				"        J ∖ {k}, " +
				"        y - &a + &(r + 1 + k), " +
				"        U, " +
				"        I ∖ {j}, " +
				"        &a - x - &(M + 1) - &r + &j, " +
				"        V)"},
		},
	}, func(a *Argument, Y Term, I, J, U, V *Expr[Set[Nat]], x, y *Expr[Int], M, n, j *Expr[Nat],
		modes, finI, finJ, belowU, belowV, jIn, least Fact) {
		weights := a.TermAs[Set[Nat]]("{a:num | a < M + 1}")
		sites := a.TermAs[Set[Nat]]("{r:num | r < n}")
		finWeights := num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("M + 1"))
		finSites := num_segment.FiniteBelowStrict.At(n)
		finU := a.Have(
			"U is finite",
			"finite(U)",
			BySets(belowU, FockCutDef))
		finV := a.Have(
			"V is finite",
			"finite(V)",
			BySets(belowV, FockCutDef))
		signI := a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j)")
		exchanged := a.TermAs[Int]("(-&1) ^ (card(I ∖ {j}) * card(J))")
		termwise := a.Have(
			"at every weight a the supercommutator expands along j",
			"∀a:num. "+
				"    (-&1) ^ a * "+
				"    &binomial(M, a) * "+
				"    fock_supercommutator(Y, n, I, J, &a - x - &(M + 1), y - &a, U, V) = "+
				"    (-&1) ^ a * &binomial(M, a) * «createdAt»(a) + "+
				"    (-&1) ^ (card(I) - 1 + j) * "+
				"    (-&1) ^ card(J) * "+
				"    ((-&1) ^ a * &binomial(M, a) * «contractedAt»(a)) + "+
				"    (-&1) ^ (card(I) - 1 + j) * ((-&1) ^ a * &binomial(M, a) * «forwardAt»(a)) + "+
				"    (-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ a * &binomial(M, a) * «backwardAt»(a))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				b.Show(
					"fockBracketExpand at the shifts of the weight a",
					ByArith(Scaled(b.TermAs[Int]("(-&1) ^ a * &binomial(M, a)"),
						GroupPremises(modes, finI, finJ, belowU, belowV, jIn, least,
							At(fockBracketExpand, Y, I, J, U, V,
								b.TermAs[Int]("&a - x - &(M + 1)"), b.TermAs[Int]("y - &a"), n, j)))))
			}))
		parts := a.Have(
			"so the weighted sum splits into the sums of the four parts",
			"fock_weighted_supercommutator(Y, n, I, J, M, x, y, U, V) = "+
				"Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «createdAt»(a) + "+
				"(-&1) ^ (card(I) - 1 + j) * "+
				"(-&1) ^ card(J) * "+
				"Σ_{a<M + 1} (-&1) ^ a * "+
				"&binomial(M, a) * "+
				"«contractedAt»(a) + "+
				"(-&1) ^ (card(I) - 1 + j) * Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «forwardAt»(a) + "+
				"(-&1) ^ (card(I ∖ {j}) * card(J)) * Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «backwardAt»(a)",
			CalcEq(
				Leg(
					a.TermAs[Int](
						"Σ_{a<M + 1} ((-&1) ^ a * &binomial(M, a) * «createdAt»(a) + (-&1) ^ (card(I) - 1 + j) * (-&1) ^ card(J) * ((-&1) ^ a * &binomial(M, a) * «contractedAt»(a)) + (-&1) ^ (card(I) - 1 + j) * ((-&1) ^ a * &binomial(M, a) * «forwardAt»(a)) + (-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ a * &binomial(M, a) * «backwardAt»(a)))"),
					"weight by weight",
					Simp(Fwd(FockWeightedSupercommutatorDef)),
					By(termwise, int_sum.Congruence)),
				FinalLeg(
					"the sum of the four parts is the sum of their sums",
					ByArith(
						finWeights,
						At(int_sum.Add, weights,
							a.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-&1) ^ a * &binomial(M, a) * «createdAt»(a) + "+
									"    (-&1) ^ (card(I) - 1 + j) * "+
									"    (-&1) ^ card(J) * "+
									"    ((-&1) ^ a * &binomial(M, a) * «contractedAt»(a)) + "+
									"    (-&1) ^ (card(I) - 1 + j) * ((-&1) ^ a * &binomial(M, a) * «forwardAt»(a))"),
							a.TermAs[Fun[Nat, Int]](
								"λa:num. (-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ a * &binomial(M, a) * «backwardAt»(a))")),
						At(int_sum.Add, weights,
							a.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-&1) ^ a * &binomial(M, a) * «createdAt»(a) + "+
									"    (-&1) ^ (card(I) - 1 + j) * "+
									"    (-&1) ^ card(J) * "+
									"    ((-&1) ^ a * &binomial(M, a) * «contractedAt»(a))"),
							a.TermAs[Fun[Nat, Int]](
								"λa:num. (-&1) ^ (card(I) - 1 + j) * ((-&1) ^ a * &binomial(M, a) * «forwardAt»(a))")),
						At(int_sum.Add, weights,
							a.TermAs[Fun[Nat, Int]]("λa:num. (-&1) ^ a * &binomial(M, a) * «createdAt»(a)"),
							a.TermAs[Fun[Nat, Int]](
								"λa:num. "+
									"    (-&1) ^ (card(I) - 1 + j) * "+
									"    (-&1) ^ card(J) * "+
									"    ((-&1) ^ a * &binomial(M, a) * «contractedAt»(a))")),
						int_sum.ScalarLeft.At(
							a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j) * (-&1) ^ card(J)"),
							weights,
							a.TermAs[Fun[Nat, Int]]("λa:num. (-&1) ^ a * &binomial(M, a) * «contractedAt»(a)")),
						int_sum.ScalarLeft.At(
							signI,
							weights,
							a.TermAs[Fun[Nat, Int]]("λa:num. (-&1) ^ a * &binomial(M, a) * «forwardAt»(a)")),
						int_sum.ScalarLeft.At(
							exchanged,
							weights,
							a.TermAs[Fun[Nat, Int]]("λa:num. (-&1) ^ a * &binomial(M, a) * «backwardAt»(a)"))))))
		weight := a.TermAs[Fun[Nat, Int]]("λa:num. (-&1) ^ a * &binomial(M, a)")
		created := a.Have(
			"the creations of j: each site of U carries its factor out of the sum over the weights",
			"Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «createdAt»(a) = "+
				"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x + &r - &j, y, U ∖ {r}, V)",
			Simp(Fwd(FockWeightedSupercommutatorDef)),
			ByArith(
				finWeights,
				finU,
				At(int_sum.Exchange, weights, U, weight,
					a.TermAs[Fun[Nat, Int]]("λr:num. &binomial(r, j) * fock_sign(r, U)"),
					a.TermAs[Fun2[Nat, Nat, Int]]("λa:num. λr:num. "+
						"    fock_supercommutator(Y, n, I ∖ {j}, J, &a - x - &(M + 1) - &r + &j, y - &a, U ∖ {r}, V)"))))
		contracted := a.Have(
			"the contractions of j at the sites of V, the same way",
			"Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «contractedAt»(a) = "+
				"Σ_{r∈V} &binomial(r + j, j) * "+
				"fock_sign(r, V) * "+
				"fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x - &(r + 1 + j), y, U, V ∖ {r})",
			Simp(Fwd(FockWeightedSupercommutatorDef)),
			ByArith(
				finWeights,
				finV,
				At(int_sum.Exchange, weights, V, weight,
					a.TermAs[Fun[Nat, Int]]("λr:num. &binomial(r + j, j) * fock_sign(r, V)"),
					a.TermAs[Fun2[Nat, Nat, Int]]("λa:num. λr:num. "+
						"    fock_supercommutator(Y, "+
						"        n, "+
						"        I ∖ {j}, "+
						"        J, "+
						"        &a - x - &(M + 1) + &(r + 1 + j), "+
						"        y - &a, "+
						"        U, "+
						"        V ∖ {r})"))))
		forward := a.Have(
			"the contractions of j with the modes of J, in the first order: each mode carries its sign out",
			"Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «forwardAt»(a) = Σ_{k∈J} fock_sign(k, J) * «forward»(k)",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{k∈J} fock_sign(k, J) * "+
						"Σ_{a<M + 1} Σ_{r<n} (-&1) ^ a * "+
						"&binomial(M, a) * "+
						"&binomial(r + j, j) * "+
						"(&binomial(r, k) * "+
						"    fock_product(Y, "+
						"        n, "+
						"        I ∖ {j}, "+
						"        &a - x - &(M + 1) + &(r + 1 + j), "+
						"        U, "+
						"        J ∖ {k}, "+
						"        y - &a - &r + &k, "+
						"        V))"),
					"exchange the sums over the weights, the sites and the modes",
					ByArith(
						finWeights,
						finSites,
						finJ,
						At(int_sum.ExchangeThree, weights, sites, J, weight,
							a.TermAs[Fun[Nat, Int]]("λr:num. &binomial(r + j, j)"),
							a.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J)"),
							a.Term(
								"λa:num. λr:num. λk:num. "+
									"    &binomial(r, k) * "+
									"    fock_product(Y, "+
									"        n, "+
									"        I ∖ {j}, "+
									"        &a - x - &(M + 1) + &(r + 1 + j), "+
									"        U, "+
									"        J ∖ {k}, "+
									"        y - &a - &r + &k, "+
									"        V)")))),
				Leg(
					a.TermAs[Int]("Σ_{k∈J} fock_sign(k, J) * "+
						"Σ_{a<M + 1} Σ_{r<n} (-&1) ^ a * "+
						"&binomial(M, a) * "+
						"&binomial(r + j, j) * "+
						"&binomial(r, k) * "+
						"fock_product(Y, n, I ∖ {j}, &a - x - &(M + 1) + &(r + 1 + j), U, J ∖ {k}, y - &a - &r + &k, V)"),
					"regroup the factors",
					ByArith()),
				FinalLeg(
					"and read the shifts at a + r",
					ByArith())))
		backward := a.Have(
			"and in the second order",
			"Σ_{a<M + 1} (-&1) ^ a * &binomial(M, a) * «backwardAt»(a) = "+
				"Σ_{k∈J} fock_sign(k, J) * (-&1) ^ k * «backward»(k)",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{k∈J} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"Σ_{a<M + 1} Σ_{r<n} (-&1) ^ a * "+
						"&binomial(M, a) * "+
						"&binomial(r, j) * "+
						"(&binomial(r + k, k) * "+
						"    fock_product(Y, "+
						"        n, "+
						"        J ∖ {k}, "+
						"        y - &a + &(r + 1 + k), "+
						"        U, "+
						"        I ∖ {j}, "+
						"        &a - x - &(M + 1) - &r + &j, "+
						"        V))"),
					"exchange the sums over the weights, the sites and the modes",
					ByArith(
						finWeights,
						finSites,
						finJ,
						At(int_sum.ExchangeThree, weights, sites, J, weight,
							a.TermAs[Fun[Nat, Int]]("λr:num. &binomial(r, j)"),
							a.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * (-&1) ^ k"),
							a.Term(
								"λa:num. λr:num. λk:num. "+
									"    &binomial(r + k, k) * "+
									"    fock_product(Y, "+
									"        n, "+
									"        J ∖ {k}, "+
									"        y - &a + &(r + 1 + k), "+
									"        U, "+
									"        I ∖ {j}, "+
									"        &a - x - &(M + 1) - &r + &j, "+
									"        V)")))),
				Leg(
					a.TermAs[Int]("Σ_{k∈J} fock_sign(k, J) * "+
						"(-&1) ^ k * "+
						"Σ_{a<M + 1} Σ_{r<n} (-&1) ^ a * "+
						"&binomial(M, a) * "+
						"&binomial(r, j) * "+
						"&binomial(r + k, k) * "+
						"fock_product(Y, n, J ∖ {k}, y - &a + &(r + 1 + k), U, I ∖ {j}, &a - x - &(M + 1) - &r + &j, V)"),
					"regroup the factors",
					ByArith()),
				FinalLeg(
					"and read the shifts at a − r",
					ByArith())))
		a.Do(parts.Rw(), created.Rw(), contracted.Rw(), forward.Rw(), backward.Rw())
		a.Show(
			"collect the four parts",
			ByArith())
	}),
})}

// fockProdVanish — a product of two mode coefficients over the states below a cutoff
// vanishes when the shift of the first factor is more than half the weight of its output
// state: a nonzero coefficient Y(A, b, S, Z) has 2b = w(S) − w(Z) − w(A), at most w(S).
var fockProdVanish = fockProdVanishThm{family.Add(registry.ProofEntry{
	Name: "fockProdVanish",
	Key:  "prop_446e47cf653585f2",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀A B S T:set(num). ∀b c:int. ∀n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(A)",
			"finite(S)",
			"&fock_weight(S) < &2 * b",
		},
		Conclusion: "fock_product(Y, n, A, b, S, B, c, T) = &0",
	}, func(a *Argument, Y Term, A, B, S, T *Expr[Set[Nat]], b, c *Expr[Int], n *Expr[Nat],
		modes, finA, finS, large Fact) {
		termwise := a.Have(
			"every term vanishes",
			"∀Z:set(num). Z ∈ fock_cut(n) ⇒ Y(A, b, S, Z) * Y(B, c, Z, T) = &0",
			Derive(func(d *Argument) {
				Z := d.FixAs[Set[Nat]]("Z")
				inZ := d.Assume()
				finZ := d.Have(
					"Z is finite",
					"finite(Z)",
					BySets(inZ, FockCutDef))
				d.Cases(d.Term("Y(A, b, S, Z) = &0"))
				d.When(
					"the first factor vanishes",
					func(e *Argument, zero Fact) {
						e.Show(
							"so does the product",
							ByArith(zero))
					})
				d.Otherwise(
					"the first factor does not vanish",
					func(e *Argument, nonzero Fact) {
						e.Show(
							"then 2b is at most the weight of S, against the hypothesis",
							ByArith(
								large,
								GroupPremises(modes, finA, finS, finZ, nonzero, At(FockModesHomogeneous, Y, A, S, Z, b))))
					})
			}))
		a.Show(
			"a sum of vanishing terms",
			Simp(Fwd(FockProductDef)),
			By(
				termwise,
				At(int_sum.Vanish, a.TermAs[Set[Set[Nat]]]("fock_cut(n)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(A, b, S, Z) * Y(B, c, Z, T)"))))
	}),
})}

// fockWickRecursion — the weighted supercommutator Q(I, J, M, x, y) of two mode coefficients
// recurs along the least mode j of I when j + k < M for every mode k of J and the cutoff n
// is large against the weight of U: the creations and contractions of j at the sites of U
// and V give the same supercommutators without j, and the contraction of j with each mode k
// of J gives C(j + k, j) times the supercommutator without j and k at the order
// M − j − k − 1. Expand along j (fockWickExpand); for each k the double sums of the two
// orders are binomial convolutions (BinomialConvolutionForward and Backward), the first
// order's terms vanishing once the weight index passes n and the second's once it falls
// below M − n, because a coefficient's shift is at most half the weight of its output.
var fockWickRecursion = fockWickRecursionThm{family.Add(registry.ProofEntry{
	Name: "fockWickRecursion",
	Key:  "prop_8011457046b831ae",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀x y:int. " +
			"∀M n j:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"finite(I)",
			"finite(J)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
			"∀k:num. k ∈ J ⇒ j + k < M",
			"&fock_weight(U) + &2 * &M + &2 * x + &2 < &n",
			"&fock_weight(U) + &2 * &M - &2 * y < &n",
		},
		Conclusion: "fock_weighted_supercommutator(Y, n, I, J, M, x, y, U, V) = " +
			"Σ_{r∈U} &binomial(r, j) * " +
			"fock_sign(r, U) * " +
			"fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x + &r - &j, y, U ∖ {r}, V) + " +
			"(-&1) ^ (card(I) - 1 + j) * " +
			"((-&1) ^ card(J) * " +
			"    Σ_{r∈V} &binomial(r + j, j) * " +
			"    fock_sign(r, V) * " +
			"    fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x - &(r + 1 + j), y, U, V ∖ {r}) + " +
			"    Σ_{k∈J} fock_sign(k, J) * " +
			"    &binomial(j + k, j) * " +
			"    fock_weighted_supercommutator(Y, n, I ∖ {j}, J ∖ {k}, M - j - k - 1, x, y, U, V))",
		Abbrev: Abbrev{
			{Name: "forward", Text: "λk:num. " +
				"    Σ_{a<M + 1} (Σ_{r<n} (-&1) ^ a * &binomial(M, a) * &binomial(r + j, j) * &binomial(r, k) * fock_product(Y, n, I ∖ {j}, &(a + r) + &j - x - &M, U, J ∖ {k}, y - &(a + r) + &k, V))"},
			{Name: "backward", Text: "λk:num. " +
				"    Σ_{a<M + 1} (Σ_{r<n} (-&1) ^ a * &binomial(M, a) * &binomial(r, j) * &binomial(r + k, k) * fock_product(Y, n, J ∖ {k}, y - (&a - &r) + &1 + &k, U, I ∖ {j}, &a - &r - x - &(M + 1) + &j, V))"},
			{Name: "first", Text: "λk:num. λt:num. " +
				"    fock_product(Y, n, I ∖ {j}, &t + &j - x - &M, U, J ∖ {k}, y - &t + &k, V)"},
			{Name: "second", Text: "λk:num. λt:int. " +
				"    fock_product(Y, n, J ∖ {k}, y - t + &1 + &k, U, I ∖ {j}, t - x - &(M + 1) + &j, V)"},
			{Name: "contracted", Text: "λk:num. " +
				"    fock_weighted_supercommutator(Y, n, I ∖ {j}, J ∖ {k}, M - j - k - 1, x, y, U, V)"},
		},
	}, func(a *Argument, Y Term, I, J, U, V *Expr[Set[Nat]], x, y *Expr[Int], M, n, j *Expr[Nat],
		modes, finI, finJ, belowU, belowV, jIn, least, fits, boundX, boundY Fact) {
		finU := a.Have(
			"U is finite",
			"finite(U)",
			BySets(belowU, FockCutDef))
		removedI := a.Conjuncts(
			GroupPremises(finI, jIn, At(FockRemoveSite, I, j)),
			"I ∖ {j} is finite",
			"I has one mode more than I ∖ {j}",
			"and the weight of j more",
			"and its sites sum to j more")
		minusOne := a.TermAs[Int]("-int_of_num(1)")
		withoutJ := a.TermAs[Set[Nat]]("I ∖ {j}")
		contraction := a.Have(
			"for each mode k of J the two orders of the contraction of j "+
				"with k make C(j + k, j) times the supercommutator without j and k",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k ∈ J"},
				Conclusion: "(-&1) ^ (card(I) - 1 + j) * «forward»(k) + " +
					"(-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ k * «backward»(k)) = " +
					"(-&1) ^ (card(I) - 1 + j) * (&binomial(j + k, j) * «contracted»(k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				kIn := b.Assume()
				short := b.Have(
					"the order exceeds j + k",
					"j + k < M",
					By(kIn, fits))
				removedJ := b.Conjuncts(
					GroupPremises(finJ, kIn, At(FockRemoveSite, J, k)),
					"J ∖ {k} is finite",
					"J has one mode more than J ∖ {k}",
					"and the weight of k more",
					"and its sites sum to k more")
				withoutK := b.TermAs[Set[Nat]]("J ∖ {k}")
				firstVanishes := b.Have(
					"in the first order the terms vanish from n on: the "+
						"shift of the first factor exceeds half the weight of U",
					"∀t:num. n ≤ t ⇒ «first»(k, t) = &0",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("t")
						late := e.Assume()
						e.Show(
							"the first factor's shift is past the weight of U",
							By(GroupPremises(
								modes,
								removedI[0],
								finU,
								e.Have(
									"2(t + j − x − M) exceeds the weight of U",
									"&fock_weight(U) < &2 * (&t + &j - x - &M)",
									ByArith(late, boundX)),
								At(fockProdVanish, Y, withoutJ, withoutK, U, V,
									e.TermAs[Int]("&t + &j - x - &M"), e.TermAs[Int]("y - &t + &k"), n))))
					}))
				secondVanishes := b.Have(
					"in the second order the terms vanish up to M − n: the "+
						"shift of the first factor exceeds half the weight of U",
					"∀t:int. t + &n ≤ &M ⇒ «second»(k, t) = &0",
					Derive(func(e *Argument) {
						e.FixAs[Int]("t")
						early := e.Assume()
						e.Show(
							"the first factor's shift is past the weight of U",
							By(GroupPremises(
								modes,
								removedJ[0],
								finU,
								e.Have(
									"2(y − t + 1 + k) exceeds the weight of U",
									"&fock_weight(U) < &2 * (y - t + &1 + &k)",
									ByArith(early, boundY)),
								At(fockProdVanish, Y, withoutK, withoutJ, U, V,
									e.TermAs[Int]("y - t + &1 + &k"), e.TermAs[Int]("t - x - &(M + 1) + &j"), n))))
					}))
				forward := b.Have(
					"so the first order is a binomial convolution",
					"«forward»(k) = "+
						"&binomial(j + k, j) * Σ_{a<M - j - k} (-&1) ^ a * &binomial(M - j - k - 1, a) * «first»(k, a + k)",
					By(GroupPremises(short, firstVanishes,
						binomial_convolution.BinomialConvolutionForward.At(
							M, j, k, n, b.TermAs[Fun[Nat, Int]]("λt:num. «first»(k, t)")))))
				backward := b.Have(
					"and so is the second, read backwards",
					"«backward»(k) = "+
						"(-&1) ^ (j + k + 1) * "+
						"&binomial(j + k, j) * "+
						"Σ_{a<M - j - k} (-&1) ^ a * "+
						"&binomial(M - j - k - 1, a) * "+
						"«second»(k, int_of_num(a) + int_of_num(1) + int_of_num(k))",
					By(GroupPremises(short, secondVanishes,
						binomial_convolution.BinomialConvolutionBackward.At(
							M, j, k, n, b.TermAs[Fun[Int, Int]]("λt:int. «second»(k, t)")))))
				top := b.Have(
					"the order of the contracted supercommutator is M − j − k − 1",
					"M - j - k - 1 + 1 = M - j - k",
					ByArith(short))
				cast := b.Have(
					"and its cast is M − j − k",
					"int_of_num(M - j - k) = int_of_num(M) - int_of_num(j) - int_of_num(k)",
					ByArith(
						GroupPremises(b.Have(
							"j is at most M",
							"j ≤ M",
							ByArith(short)), int_embed.OfNumSub.At(j, M)),
						GroupPremises(b.Have(
							"k is at most M − j",
							"k ≤ M - j",
							ByArith(short)),
							int_embed.OfNumSub.At(k, b.TermAs[Nat]("M - j")))))
				reduced := b.TermAs[Set[Nat]]("{a:num | a < M - j - k}")
				split := b.Have(
					"the contracted supercommutator is the difference of the two convolutions",
					"«contracted»(k) = "+
						"Σ_{a<M - j - k} (-&1) ^ a * &binomial(M - j - k - 1, a) * «first»(k, a + k) - "+
						"(-&1) ^ (card(I ∖ {j}) * card(J ∖ {k})) * "+
						"Σ_{a<M - j - k} (-&1) ^ a * "+
						"&binomial(M - j - k - 1, a) * "+
						"«second»(k, int_of_num(a) + int_of_num(1) + int_of_num(k))",
					Derive(func(e *Argument) {
						e.Do(Simp(Fwd(FockWeightedSupercommutatorDef), Fwd(FockSupercommutatorDef)), top.Rw(), cast.Rw())
						e.Show(
							"the weighted sum of a difference",
							CalcEq(
								Leg(
									e.TermAs[Int](
										"Σ_{a<M - j - k} ((-&1) ^ a * &binomial(M - j - k - 1, a) * fock_product(Y, n, I ∖ {j}, &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), U, J ∖ {k}, y - &a, V) - (-&1) ^ (card(I ∖ {j}) * card(J ∖ {k})) * ((-&1) ^ a * &binomial(M - j - k - 1, a) * fock_product(Y, n, J ∖ {k}, y - &a, U, I ∖ {j}, &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), V)))"),
									"multiply out each weight",
									ByArith()),
								Leg(
									e.TermAs[Int](
										"Σ_{a<M - j - k} (-&1) ^ a * "+
											"&binomial(M - j - k - 1, a) * "+
											"fock_product(Y, "+
											"    n, "+
											"    I ∖ {j}, "+
											"    &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), "+
											"    U, "+
											"    J ∖ {k}, "+
											"    y - &a, "+
											"    V) - "+
											"(-&1) ^ (card(I ∖ {j}) * card(J ∖ {k})) * "+
											"Σ_{a<M - j - k} (-&1) ^ a * "+
											"&binomial(M - j - k - 1, a) * "+
											"fock_product(Y, "+
											"    n, "+
											"    J ∖ {k}, "+
											"    y - &a, "+
											"    U, "+
											"    I ∖ {j}, "+
											"    &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), "+
											"    V)"),
									"the sum of a difference, and the sign out of the second",
									ByArith(
										num_segment.FiniteBelowStrict.At(e.TermAs[Nat]("M - j - k")),
										int_sum.Sub.At(reduced,
											e.TermAs[Fun[Nat, Int]](
												"λa:num. "+
													"    (-&1) ^ a * "+
													"    &binomial(M - j - k - 1, a) * "+
													"    fock_product(Y, "+
													"        n, "+
													"        I ∖ {j}, "+
													"        &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), "+
													"        U, "+
													"        J ∖ {k}, "+
													"        y - &a, "+
													"        V)"),
											e.TermAs[Fun[Nat, Int]](
												"λa:num. "+
													"    (-&1) ^ (card(I ∖ {j}) * card(J ∖ {k})) * "+
													"    ((-&1) ^ a * "+
													"        &binomial(M - j - k - 1, a) * "+
													"        fock_product(Y, "+
													"            n, "+
													"            J ∖ {k}, "+
													"            y - &a, "+
													"            U, "+
													"            I ∖ {j}, "+
													"            &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), "+
													"            V))")),
										int_sum.ScalarLeft.At(
											e.TermAs[Int]("(-&1) ^ (card(I ∖ {j}) * card(J ∖ {k}))"),
											reduced,
											e.TermAs[Fun[Nat, Int]](
												"λa:num. "+
													"    (-&1) ^ a * "+
													"    &binomial(M - j - k - 1, a) * "+
													"    fock_product(Y, "+
													"        n, "+
													"        J ∖ {k}, "+
													"        y - &a, "+
													"        U, "+
													"        I ∖ {j}, "+
													"        &a - x - (int_of_num(M) - int_of_num(j) - int_of_num(k)), "+
													"        V)")))),
								FinalLeg(
									"read the shifts at a + k and at a + 1 + k",
									ByArith())))
					}))
				exponent := b.Have(
					"one mode fewer in J takes card(I ∖ {j}) off the exponent",
					"card(I ∖ {j}) * card(J) = card(I ∖ {j}) * card(J ∖ {k}) + card(I ∖ {j})",
					ByArith(Scaled(b.TermAs[Nat]("card(I ∖ {j})"), removedJ[1])))
				exchangeSplit := b.Have(
					"so the exchange sign of I ∖ {j} and J is that of I ∖ {j} and J ∖ {k} times (−1)^|I ∖ {j}|",
					"(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J)) = "+
						"(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J ∖ {k})) * (-int_of_num(1)) ^ card(I ∖ {j})",
					ByArith(
						exponent,
						int_pow.PowAdd.At(
							minusOne, b.TermAs[Nat]("card(I ∖ {j}) * card(J ∖ {k})"), b.TermAs[Nat]("card(I ∖ {j})"))))
				positionSplit := b.Have(
					"the sign of the least mode is (−1)^|I ∖ {j}| times (−1)^j",
					"(-int_of_num(1)) ^ (card(I) - 1 + j) = (-int_of_num(1)) ^ card(I ∖ {j}) * (-int_of_num(1)) ^ j",
					ByArith(
						b.Have(
							"its exponent is |I ∖ {j}| + j",
							"card(I) - 1 + j = card(I ∖ {j}) + j",
							ByArith(removedI[1])),
						int_pow.PowAdd.At(minusOne, b.TermAs[Nat]("card(I ∖ {j})"), j)))
				square := b.Have(
					"(−1)^k squares to one",
					"(-int_of_num(1)) ^ k * (-int_of_num(1)) ^ k = &1",
					ByArith(int_pow.NegOnePowValues.At(k)))
				reflected := b.Have(
					"the backward convolution's sign, after the sign of k, is −(−1)^j",
					"(-int_of_num(1)) ^ k * (-int_of_num(1)) ^ (j + k + 1) = -((-int_of_num(1)) ^ j)",
					ByArith(
						Scaled(
							b.TermAs[Int]("(-int_of_num(1)) ^ k"),
							int_pow.PowAdd.At(minusOne, b.TermAs[Nat]("j + k"), b.TermAs[Nat]("1"))),
						Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ k"), int_pow.PowAdd.At(minusOne, j, k)),
						Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ j"), square)))
				sign := b.Have(
					"so the second order carries the opposite of the first "+
						"order's sign, times the exchange sign of I ∖ {j} and J ∖ {k}",
					"(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J)) * "+
						"((-int_of_num(1)) ^ k * (-int_of_num(1)) ^ (j + k + 1)) = "+
						"-((-int_of_num(1)) ^ (card(I) - 1 + j) * (-int_of_num(1)) ^ (card(I ∖ {j}) * card(J ∖ {k})))",
					ByArith(
						Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J))"), reflected),
						Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ j"), exchangeSplit),
						Scaled(b.TermAs[Int]("(-int_of_num(1)) ^ (card(I ∖ {j}) * card(J ∖ {k}))"), positionSplit)))
				b.Do(forward.Rw(), backward.Rw(), split.Rw())
				b.Show(
					"the two convolutions combine into the contracted supercommutator",
					ByArith(
						Scaled(b.TermAs[Int]("&binomial(j + k, j) * "+
							"Σ_{a<M - j - k} (-&1) ^ a * "+
							"&binomial(M - j - k - 1, a) * "+
							"«second»(k, int_of_num(a) + int_of_num(1) + int_of_num(k))"), sign)))
			}))
		signI := a.TermAs[Int]("(-&1) ^ (card(I) - 1 + j)")
		exchanged := a.TermAs[Int]("(-&1) ^ (card(I ∖ {j}) * card(J))")
		summed := a.Have(
			"summed over the modes of J",
			"(-&1) ^ (card(I) - 1 + j) * Σ_{k∈J} fock_sign(k, J) * «forward»(k) + "+
				"(-&1) ^ (card(I ∖ {j}) * card(J)) * Σ_{k∈J} fock_sign(k, J) * (-&1) ^ k * «backward»(k) = "+
				"(-&1) ^ (card(I) - 1 + j) * Σ_{k∈J} fock_sign(k, J) * &binomial(j + k, j) * «contracted»(k)",
			CalcEq(
				Leg(
					a.TermAs[Int]("Σ_{k∈J} fock_sign(k, J) * "+
						"((-&1) ^ (card(I) - 1 + j) * «forward»(k) + "+
						"    (-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ k * «backward»(k)))"),
					"one sum over the modes",
					ByArith(
						finJ,
						At(int_sum.Combine, J,
							a.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * «forward»(k)"),
							a.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * (-&1) ^ k * «backward»(k)"),
							signI, exchanged))),
				Leg(
					a.TermAs[Int](
						"Σ_{k∈J} fock_sign(k, J) * ((-&1) ^ (card(I) - 1 + j) * (&binomial(j + k, j) * «contracted»(k)))"),
					"mode by mode",
					By(
						a.Have(
							"each mode's sign times its contraction",
							Statement{
								Binders:    "∀k:num.",
								Hypotheses: []string{"k ∈ J"},
								Conclusion: "fock_sign(k, J) * " +
									"((-&1) ^ (card(I) - 1 + j) * «forward»(k) + " +
									"    (-&1) ^ (card(I ∖ {j}) * card(J)) * ((-&1) ^ k * «backward»(k))) = " +
									"fock_sign(k, J) * ((-&1) ^ (card(I) - 1 + j) * (&binomial(j + k, j) * «contracted»(k)))",
							},
							Derive(func(b *Argument) {
								k := b.FixAs[Nat]("k")
								kIn := b.Assume()
								b.Show(
									"scale by the sign of k",
									ByArith(Scaled(b.TermAs[Int]("fock_sign(k, J)"), GroupPremises(kIn, contraction.At(k)))))
							})),
						int_sum.Congruence)),
				FinalLeg(
					"the sign of j comes out",
					ByArith(
						finJ,
						int_sum.ScalarLeft.At(
							signI,
							J,
							a.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, J) * (&binomial(j + k, j) * «contracted»(k))"))))))
		expanded := a.Have(
			"expand along the least mode j",
			"fock_weighted_supercommutator(Y, n, I, J, M, x, y, U, V) = "+
				"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x + &r - &j, y, U ∖ {r}, V) + "+
				"(-&1) ^ (card(I) - 1 + j) * "+
				"((-&1) ^ card(J) * "+
				"    Σ_{r∈V} &binomial(r + j, j) * "+
				"    fock_sign(r, V) * "+
				"    fock_weighted_supercommutator(Y, n, I ∖ {j}, J, M, x - &(r + 1 + j), y, U, V ∖ {r}) + "+
				"    Σ_{k∈J} fock_sign(k, J) * «forward»(k)) + "+
				"(-&1) ^ (card(I ∖ {j}) * card(J)) * Σ_{k∈J} fock_sign(k, J) * (-&1) ^ k * «backward»(k)",
			By(GroupPremises(
				modes, finI, finJ, belowU, belowV, jIn, least, At(fockWickExpand, Y, I, J, U, V, x, y, M, n, j))))
		a.Do(expanded.Rw())
		a.Show(
			"the contractions with the modes of J are the contracted supercommutators",
			ByArith(summed))
	}),
})}

// fockProdEmpty — with no modes the first factor is the identity at shift 0, so a product
// over the states below a cutoff whose first factor has no modes is the second factor
// at the output state, when the shift is 0, and vanishes otherwise; and likewise with
// the second factor empty. Only the intermediate state equal to the output (or input)
// state contributes.
var fockProdEmpty = fockProdEmptyThm{family.Add(registry.ProofEntry{
	Name: "fockProdEmpty",
	Key:  "prop_ecf5d7b4712b4ea0",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀B S T:set(num). ∀b c:int. ∀n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"S ∈ fock_cut(n)",
			"T ∈ fock_cut(n)",
		},
		Conclusion: "fock_product(Y, n, ∅, b, S, B, c, T) = COND(b = &0, Y(B, c, S, T), &0) ∧ " +
			"fock_product(Y, n, B, c, S, ∅, b, T) = COND(b = &0, Y(B, c, S, T), &0)",
	}, func(
		a *Argument,
		Y Term,
		B, S, T *Expr[Set[Nat]],
		b, c *Expr[Int],
		n *Expr[Nat],
		modes, belowS, belowT Fact,
	) {
		states := a.TermAs[Set[Set[Nat]]]("fock_cut(n)")
		front := a.Have(
			"with the first factor empty only the intermediate state S contributes",
			"∀Z:set(num). Y(∅, b, S, Z) * Y(B, c, Z, T) = COND(Z = S, COND(b = &0, Y(B, c, Z, T), &0), &0)",
			Derive(func(d *Argument) {
				Z := d.FixAs[Set[Nat]]("Z")
				law := FockModesEmpty.Read(modes).At(b, S, Z)
				d.Cases(d.Term("b = &0"))
				d.When(
					"at shift 0 the empty factor is the identity",
					func(e *Argument, zero Fact) {
						e.Cases(e.Term("S = Z"))
						e.When(
							"the two states agree",
							func(g *Argument, same Fact) {
								g.Show(
									"the empty factor is 1",
									ByArith(zero, same, law))
							})
						e.Otherwise(
							"the two states differ",
							func(g *Argument, other Fact) {
								g.Show(
									"the empty factor is 0",
									ByArith(
										zero,
										other,
										g.Have(
											"the states differ either way round",
											"¬(Z = S)",
											By(other)),
										law))
							})
					})
				d.Otherwise(
					"at any other shift it vanishes",
					func(e *Argument, nonzero Fact) {
						e.Show(
							"both sides vanish",
							ByArith(nonzero, law))
					})
			}))
		back := a.Have(
			"with the second factor empty only the intermediate state T contributes",
			"∀Z:set(num). Y(B, c, S, Z) * Y(∅, b, Z, T) = COND(Z = T, COND(b = &0, Y(B, c, S, Z), &0), &0)",
			Derive(func(d *Argument) {
				Z := d.FixAs[Set[Nat]]("Z")
				law := FockModesEmpty.Read(modes).At(b, Z, T)
				d.Cases(d.Term("b = &0"))
				d.When(
					"at shift 0 the empty factor is the identity",
					func(e *Argument, zero Fact) {
						e.Cases(e.Term("Z = T"))
						e.When(
							"the two states agree",
							func(g *Argument, same Fact) {
								g.Show(
									"the empty factor is 1",
									ByArith(zero, same, law))
							})
						e.Otherwise(
							"the two states differ",
							func(g *Argument, other Fact) {
								g.Show(
									"the empty factor is 0",
									ByArith(zero, other, law))
							})
					})
				d.Otherwise(
					"at any other shift it vanishes",
					func(e *Argument, nonzero Fact) {
						e.Show(
							"both sides vanish",
							ByArith(nonzero, law))
					})
			}))
		a.Show(
			"a sum with one contributing term",
			Simp(Fwd(FockProductDef)),
			ByArith(
				belowS,
				belowT,
				front,
				back,
				int_sum.Congruence.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(∅, b, S, Z) * Y(B, c, Z, T)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(Z = S, COND(b = &0, Y(B, c, Z, T), &0), &0)")),
				int_sum.Congruence.At(
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). Y(B, c, S, Z) * Y(∅, b, Z, T)"),
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(Z = T, COND(b = &0, Y(B, c, S, Z), &0), &0)")),
				At(
					int_sum.Delta,
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(b = &0, Y(B, c, Z, T), &0)"),
					S),
				At(
					int_sum.Delta,
					states,
					a.TermAs[Fun[Set[Nat], Int]]("λZ:set(num). COND(b = &0, Y(B, c, S, Z), &0)"),
					T)))
	}),
})}

// fockWickEmpty — with no modes in the first factor the weighted supercommutator
// vanishes: the empty factor is the identity at shift 0 on either side, so the two orders
// of the product agree, and the exchange sign is 1.
var fockWickEmpty = fockWickEmptyThm{family.Add(registry.ProofEntry{
	Name: "fockWickEmpty",
	Key:  "prop_4aea50b313a52960",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀J U V:set(num). ∀x y:int. ∀M n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
		},
		Conclusion: "fock_weighted_supercommutator(Y, n, ∅, J, M, x, y, U, V) = &0",
	}, func(
		a *Argument,
		Y Term,
		J, U, V *Expr[Set[Nat]],
		x, y *Expr[Int],
		M, n *Expr[Nat],
		modes, belowU, belowV Fact,
	) {
		unsigned := a.Have(
			"the exchange sign with no modes is 1",
			"(-int_of_num(1)) ^ (card(∅⟨A:num⟩) * card(J)) = &1",
			ByArith(cardinality.CardClauses.Inst[Nat]()))
		termwise := a.Have(
			"at every weight the two orders of the product agree",
			Statement{
				Binders:    "∀a:num.",
				Hypotheses: []string{"a ∈ {a:num | a < M + 1}"},
				Conclusion: "(-&1) ^ a * " +
					"&binomial(M, a) * " +
					"fock_supercommutator(Y, n, ∅, J, &a - x - &(M + 1), y - &a, U, V) = " +
					"&0",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("a")
				b.Show(
					"the empty factor is the identity on either side",
					Simp(Fwd(FockSupercommutatorDef)),
					ByArith(
						unsigned,
						GroupPremises(modes, belowU, belowV,
							At(fockProdEmpty, Y, J, U, V, b.TermAs[Int]("&a - x - &(M + 1)"), b.TermAs[Int]("y - &a"), n))))
			}))
		a.Show(
			"a sum of vanishing terms",
			Simp(Fwd(FockWeightedSupercommutatorDef)),
			By(
				termwise,
				At(int_sum.Vanish, a.TermAs[Set[Nat]]("{a:num | a < M + 1}"),
					a.TermAs[Fun[Nat, Int]](
						"λa:num. "+
							"    (-&1) ^ a * "+
							"    &binomial(M, a) * "+
							"    fock_supercommutator(Y, n, ∅, J, &a - x - &(M + 1), y - &a, U, V)"))))
	}),
})}

// fockWickEdge — the weighted supercommutator of two single modes j and k at the order
// M = j + k, the edge where fockWickRecursion stops: it is (−1)^j C(j + k, j) where x = y
// and U = V, and 0 otherwise. Expand along j (fockWickExpand): the creations and
// contractions of j leave supercommutators with no modes, which vanish
// (fockWickEmpty), and with j and k both gone each product of the two contractions is
// the identity at a single weight. So the first order is the differences of a step
// that stops at x + k, the second the differences of a step that starts past y + 1 + k,
// and the edge convolutions (BinomialConvolutionForwardEdge and Backward) read each
// step at one point: the first order counts x ≥ 0, the second y < 0, and together, once
// x = y, every case once.
var fockWickEdge = fockWickEdgeThm{family.Add(registry.ProofEntry{
	Name: "fockWickEdge",
	Key:  "prop_219250376311e474",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). ∀U V:set(num). ∀x y:int. ∀j k n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
			"&fock_weight(U) + &2 * &(j + k) + &2 * x + &2 < &n",
			"&fock_weight(U) + &2 * &(j + k) - &2 * y < &n",
		},
		Conclusion: "fock_weighted_supercommutator(Y, n, {j}, {k}, j + k, x, y, U, V) = " +
			"COND(x = y ∧ U = V, (-int_of_num(1)) ^ j * int_of_num(binomial(j + k, j)), int_of_num(0))",
		Abbrev: Abbrev{
			{Name: "forward", Text: "λi:num. " +
				"    Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r + j, j) * &binomial(r, i) * fock_product(Y, n, {j} ∖ {j}, &(a + r) + &j - x - &(j + k), U, {k} ∖ {i}, y - &(a + r) + &i, V))"},
			{Name: "backward", Text: "λi:num. " +
				"    Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r, j) * &binomial(r + i, i) * fock_product(Y, n, {k} ∖ {i}, y - (&a - &r) + &1 + &i, U, {j} ∖ {j}, &a - &r - x - &(j + k + 1) + &j, V))"},
			{Name: "above", Text: "λt:num. COND(&t ≤ x + &k, Y(∅, y - x, U, V), &0)"},
			{Name: "below", Text: "λt:int. COND(y + &1 + &k < t, -Y(∅, y - x, U, V), &0)"},
		},
	}, func(a *Argument, Y Term, U, V *Expr[Set[Nat]], x, y *Expr[Int], j, k, n *Expr[Nat],
		modes, belowU, belowV, boundX, boundY Fact) {
		single := a.TermAs[Set[Nat]]("{j}")
		other := a.TermAs[Set[Nat]]("{k}")
		none := a.TermAs[Set[Nat]]("∅")
		expanded := a.Have(
			"expand along j",
			"fock_weighted_supercommutator(Y, n, {j}, {k}, j + k, x, y, U, V) = "+
				"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_weighted_supercommutator(Y, n, {j} ∖ {j}, {k}, j + k, x + &r - &j, y, U ∖ {r}, V) + "+
				"(-&1) ^ (card({j}) - 1 + j) * "+
				"((-&1) ^ card({k}) * "+
				"    Σ_{r∈V} &binomial(r + j, j) * "+
				"    fock_sign(r, V) * "+
				"    fock_weighted_supercommutator(Y, "+
				"        n, "+
				"        {j} ∖ {j}, "+
				"        {k}, "+
				"        j + k, "+
				"        x - &(r + 1 + j), "+
				"        y, "+
				"        U, "+
				"        V ∖ {r}) + "+
				"    Σ_{i∈{k}} fock_sign(i, {k}) * «forward»(i)) + "+
				"(-&1) ^ (card({j} ∖ {j}) * card({k})) * Σ_{i∈{k}} fock_sign(i, {k}) * (-&1) ^ i * «backward»(i)",
			By(GroupPremises(
				modes,
				finite_set.FiniteSing.At(j),
				finite_set.FiniteSing.At(k),
				belowU,
				belowV,
				a.Have(
					"j is its own mode",
					"j ∈ {j}",
					BySets()),
				a.Have(
					"and the least",
					"∀i:num. i ∈ {j} ⇒ j ≤ i",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						in := b.Assume()
						b.Show(
							"the only mode is j",
							ByArith(b.Have(
								"i is j",
								"i = j",
								BySets(in))))
					})),
				At(fockWickExpand, Y, single, other, U, V, x, y, a.TermAs[Nat]("j + k"), n, j))))
		gone := a.Have(
			"j removed from {j} leaves no modes",
			"{j} ∖ {j} = ∅⟨A:num⟩",
			BySets())
		goneK := a.Have(
			"k removed from {k} leaves no modes",
			"{k} ∖ {k} = ∅⟨A:num⟩",
			BySets())
		created := a.Have(
			"the creations of j leave supercommutators with no modes",
			"Σ_{r∈U} &binomial(r, j) * "+
				"fock_sign(r, U) * "+
				"fock_weighted_supercommutator(Y, n, {j} ∖ {j}, {k}, j + k, x + &r - &j, y, U ∖ {r}, V) = "+
				"&0",
			Derive(func(b *Argument) {
				b.Do(gone.Rw())
				each := b.Have(
					"each vanishes",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ U"},
						Conclusion: "&binomial(r, j) * " +
							"fock_sign(r, U) * " +
							"fock_weighted_supercommutator(Y, n, ∅, {k}, j + k, x + &r - &j, y, U ∖ {r}, V) = " +
							"&0",
					},
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						e.Assume()

						e.Show(
							"no modes",
							ByArith(GroupPremises(modes,
								GroupPremises(belowU, At(fockCutRemove, U, r, n)),
								belowV,
								At(fockWickEmpty, Y, other, e.TermAs[Set[Nat]]("U ∖ {r}"), V,
									e.TermAs[Int]("x + &r - &j"), y, e.TermAs[Nat]("j + k"), n))))
					}))
				b.Show(
					"a sum of vanishing terms",
					By(
						each,
						At(int_sum.Vanish, U, b.TermAs[Fun[Nat, Int]]("λr:num. "+
							"    &binomial(r, j) * "+
							"    fock_sign(r, U) * "+
							"    fock_weighted_supercommutator(Y, n, ∅, {k}, j + k, x + &r - &j, y, U ∖ {r}, V)"))))
			}))
		contracted := a.Have(
			"and so do its contractions at the sites of V",
			"Σ_{r∈V} &binomial(r + j, j) * "+
				"fock_sign(r, V) * "+
				"fock_weighted_supercommutator(Y, n, {j} ∖ {j}, {k}, j + k, x - &(r + 1 + j), y, U, V ∖ {r}) = "+
				"&0",
			Derive(func(b *Argument) {
				b.Do(gone.Rw())
				each := b.Have(
					"each vanishes",
					Statement{
						Binders:    "∀r:num.",
						Hypotheses: []string{"r ∈ V"},
						Conclusion: "&binomial(r + j, j) * " +
							"fock_sign(r, V) * " +
							"fock_weighted_supercommutator(Y, n, ∅, {k}, j + k, x - &(r + 1 + j), y, U, V ∖ {r}) = " +
							"&0",
					},
					Derive(func(e *Argument) {
						r := e.FixAs[Nat]("r")
						e.Assume()
						e.Show(
							"no modes",
							ByArith(GroupPremises(modes,
								belowU,
								GroupPremises(belowV, At(fockCutRemove, V, r, n)),
								At(fockWickEmpty, Y, other, U, e.TermAs[Set[Nat]]("V ∖ {r}"),
									e.TermAs[Int]("x - &(r + 1 + j)"), y, e.TermAs[Nat]("j + k"), n))))
					}))
				b.Show(
					"a sum of vanishing terms",
					By(
						each,
						At(int_sum.Vanish, V, b.TermAs[Fun[Nat, Int]]("λr:num. "+
							"    &binomial(r + j, j) * "+
							"    fock_sign(r, V) * "+
							"    fock_weighted_supercommutator(Y, n, ∅, {k}, j + k, x - &(r + 1 + j), y, U, V ∖ {r})"))))
			}))
		signK := a.Have(
			"k is the least mode of {k}",
			"fock_sign(k, {k}) = &1",
			ByArith(
				At(FockSignDef, k, other),
				a.Have(
					"no mode of {k} lies below k",
					"{i:num | i ∈ {k} ∧ i < k} = ∅⟨A:num⟩",
					BySets(nat_order.LessThanIrrefl)),
				cardinality.CardClauses.Inst[Nat]()))

		forward := a.Have(
			"the first order: the differences of a step stopping at x + k, read at k",
			"Σ_{i∈{k}} fock_sign(i, {k}) * «forward»(i) = &binomial(j + k, j) * «above»(k)",
			Derive(func(b *Argument) {
				sing := b.Have(
					"the one mode k",
					"Σ_{i∈{k}} fock_sign(i, {k}) * «forward»(i) = fock_sign(k, {k}) * «forward»(k)",
					By(At(int_sum.Sing, b.TermAs[Fun[Nat, Int]]("λi:num. fock_sign(i, {k}) * «forward»(i)"), k)))
				b.Do(sing.Rw(), gone.Rw(), goneK.Rw())
				step := b.Have(
					"each product of the two contractions is the difference of the step at t and at t + 1",
					"∀t:num. "+
						"    fock_product(Y, n, ∅, &t + &j - x - &(j + k), U, ∅, y - &t + &k, V) = "+
						"    «above»(t) - «above»(t + 1)",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("t")
						empty := e.Conjuncts(
							GroupPremises(modes, belowU, belowV,
								At(
									fockProdEmpty,
									Y,
									none,
									U,
									V,
									e.TermAs[Int]("&t + &j - x - &(j + k)"),
									e.TermAs[Int]("y - &t + &k"),
									n)),
							"the first factor empty",
							"the second factor empty")[0]
						e.Cases(e.Term("&t = x + &k"))
						e.When(
							"at the step t = x + k",
							func(g *Argument, at Fact) {
								g.Show(
									"the product is the pairing and the step falls by it",
									ByArith(
										empty,
										g.Have(
											"the first shift vanishes",
											"&t + &j - x - &(j + k) = &0",
											ByArith(at)),
										g.Have(
											"t is at the step",
											"&t ≤ x + &k",
											ByArith(at)),
										g.Have(
											"t + 1 is past it",
											"¬(&(t + 1) ≤ x + &k)",
											ByArith(at)),
										g.Have(
											"and the pairing is read at y − x",
											"Y(∅, y - &t + &k, U, V) = Y(∅, y - x, U, V)",
											ByArith(at))))
							})
						e.Otherwise(
							"away from the step",
							func(g *Argument, away Fact) {
								nonzero := g.Have(
									"the first shift does not vanish",
									"¬(&t + &j - x - &(j + k) = &0)",
									ByArith(away))
								g.Cases(g.Term("&t ≤ x + &k"))
								g.When(
									"before the step",
									func(h *Argument, before Fact) {
										h.Show(
											"both steps are the pairing",
											ByArith(
												empty,
												nonzero,
												before,
												h.Have(
													"t + 1 is still before it",
													"&(t + 1) ≤ x + &k",
													ByArith(before, away))))
									})
								g.Otherwise(
									"past the step",
									func(h *Argument, past Fact) {
										h.Show(
											"both steps vanish",
											ByArith(
												empty,
												nonzero,
												past,
												h.Have(
													"t + 1 is past it too",
													"¬(&(t + 1) ≤ x + &k)",
													ByArith(past))))
									})
							})
					}))
				stops := b.Have(
					"the step vanishes from n on",
					"∀t:num. n ≤ t ⇒ «above»(t) = &0",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("t")
						late := e.Assume()
						e.Show(
							"t is past x + k",
							ByArith(e.Have(
								"t is past the step",
								"¬(&t ≤ x + &k)",
								ByArith(late, boundX))))
					}))
				inner := b.Have(
					"weight by weight, the products are the differences of the step",
					"∀a:num. "+
						"    Σ_{r<n} (-&1) ^ a * "+
						"    &binomial(j + k, a) * "+
						"    &binomial(r + j, j) * "+
						"    &binomial(r, k) * "+
						"    fock_product(Y, n, ∅, &(a + r) + &j - x - &(j + k), U, ∅, y - &(a + r) + &k, V) = "+
						"    Σ_{r<n} (-&1) ^ a * "+
						"    &binomial(j + k, a) * "+
						"    &binomial(r + j, j) * "+
						"    &binomial(r, k) * "+
						"    («above»(a + r) - «above»(a + r + 1))",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("a")
						termwise := e.Have(
							"site by site",
							"∀r:num. "+
								"    (-&1) ^ a * "+
								"    &binomial(j + k, a) * "+
								"    &binomial(r + j, j) * "+
								"    &binomial(r, k) * "+
								"    fock_product(Y, n, ∅, &(a + r) + &j - x - &(j + k), U, ∅, y - &(a + r) + &k, V) = "+
								"    (-&1) ^ a * "+
								"    &binomial(j + k, a) * "+
								"    &binomial(r + j, j) * "+
								"    &binomial(r, k) * "+
								"    («above»(a + r) - «above»(a + r + 1))",
							Derive(func(g *Argument) {
								g.FixAs[Nat]("r")
								g.Show(
									"the step at a + r",
									ByArith(
										Scaled(g.TermAs[Int]("(-&1) ^ a * &binomial(j + k, a) * &binomial(r + j, j) * &binomial(r, k)"),
											step.At(g.TermAs[Nat]("a + r")))))
							}))
						e.Show(
							"the column sum",
							By(termwise, int_sum.Congruence))
					}))
				columns := b.Have(
					"so the first order is the edge convolution of the step's differences",
					"Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r + j, j) * &binomial(r, k) * fock_product(Y, n, ∅, &(a + r) + &j - x - &(j + k), U, ∅, y - &(a + r) + &k, V)) = "+
						"Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r + j, j) * &binomial(r, k) * («above»(a + r) - «above»(a + r + 1)))",
					By(inner, int_sum.Congruence))
				b.Show(
					"the edge convolution reads the step at k",
					ByArith(
						signK,
						columns,
						GroupPremises(
							stops,
							At(
								binomial_convolution.BinomialConvolutionForwardEdge,
								j,
								k,
								n,
								b.TermAs[Fun[Nat, Int]]("λt:num. «above»(t)")))))
			}))
		backward := a.Have(
			"the second order: the differences of a step starting past y + 1 + k, read at 1 + k",
			"Σ_{i∈{k}} fock_sign(i, {k}) * (-&1) ^ i * «backward»(i) = "+
				"(-&1) ^ k * ((-&1) ^ (j + k + 1) * &binomial(j + k, j) * «below»(int_of_num(1) + int_of_num(k)))",
			Derive(func(b *Argument) {
				sing := b.Have(
					"the one mode k",
					"Σ_{i∈{k}} fock_sign(i, {k}) * (-&1) ^ i * «backward»(i) = "+
						"fock_sign(k, {k}) * (-&1) ^ k * «backward»(k)",
					By(At(
						int_sum.Sing, b.TermAs[Fun[Nat, Int]]("λi:num. fock_sign(i, {k}) * (-&1) ^ i * «backward»(i)"), k)))
				b.Do(sing.Rw(), gone.Rw(), goneK.Rw())
				step := b.Have(
					"each product of the two contractions is the difference of the step at t and at t + 1",
					"∀t:int. "+
						"    fock_product(Y, n, ∅, y - t + &1 + &k, U, ∅, t - x - &(j + k + 1) + &j, V) = "+
						"    «below»(t) - «below»(t + &1)",
					Derive(func(e *Argument) {
						e.FixAs[Int]("t")
						empty := e.Conjuncts(
							GroupPremises(modes, belowU, belowV,
								At(
									fockProdEmpty,
									Y,
									none,
									U,
									V,
									e.TermAs[Int]("y - t + &1 + &k"),
									e.TermAs[Int]("t - x - &(j + k + 1) + &j"),
									n)),
							"the first factor empty",
							"the second factor empty")[0]
						e.Cases(e.Term("t = y + &1 + &k"))
						e.When(
							"at the step t = y + 1 + k",
							func(g *Argument, at Fact) {
								g.Show(
									"the product is the pairing and the step rises by it",
									ByArith(
										empty,
										g.Have(
											"the first shift vanishes",
											"y - t + &1 + &k = &0",
											ByArith(at)),
										g.Have(
											"t is not past the step",
											"¬(y + &1 + &k < t)",
											ByArith(at)),
										g.Have(
											"t + 1 is past it",
											"y + &1 + &k < t + &1",
											ByArith(at)),
										g.Have(
											"and the pairing is read at y − x",
											"Y(∅, t - x - &(j + k + 1) + &j, U, V) = Y(∅, y - x, U, V)",
											ByArith(at))))
							})
						e.Otherwise(
							"away from the step",
							func(g *Argument, away Fact) {
								nonzero := g.Have(
									"the first shift does not vanish",
									"¬(y - t + &1 + &k = &0)",
									ByArith(away))
								g.Cases(g.Term("y + &1 + &k < t"))
								g.When(
									"past the step",
									func(h *Argument, past Fact) {
										h.Show(
											"both steps are the negated pairing",
											ByArith(
												empty,
												nonzero,
												past,
												h.Have(
													"t + 1 is past it too",
													"y + &1 + &k < t + &1",
													ByArith(past))))
									})
								g.Otherwise(
									"before the step",
									func(h *Argument, before Fact) {
										h.Show(
											"both steps vanish",
											ByArith(
												empty,
												nonzero,
												before,
												h.Have(
													"t + 1 is not past it either",
													"¬(y + &1 + &k < t + &1)",
													ByArith(before, away))))
									})
							})
					}))
				starts := b.Have(
					"the step vanishes up to j + k + 1 − n",
					"∀t:int. t + &n ≤ &(j + k + 1) ⇒ «below»(t) = &0",
					Derive(func(e *Argument) {
						e.FixAs[Int]("t")
						early := e.Assume()
						e.Show(
							"t is not past y + 1 + k",
							ByArith(e.Have(
								"t is before the step",
								"¬(y + &1 + &k < t)",
								ByArith(early, boundY))))
					}))
				inner := b.Have(
					"weight by weight, the products are the differences of the step",
					"∀a:num. "+
						"    Σ_{r<n} (-&1) ^ a * "+
						"    &binomial(j + k, a) * "+
						"    &binomial(r, j) * "+
						"    &binomial(r + k, k) * "+
						"    fock_product(Y, n, ∅, y - (&a - &r) + &1 + &k, U, ∅, &a - &r - x - &(j + k + 1) + &j, V) = "+
						"    Σ_{r<n} (-&1) ^ a * "+
						"    &binomial(j + k, a) * "+
						"    &binomial(r, j) * "+
						"    &binomial(r + k, k) * "+
						"    («below»(int_of_num(a) - int_of_num(r)) - "+
						"        «below»(int_of_num(a) - int_of_num(r) + int_of_num(1)))",
					Derive(func(e *Argument) {
						e.FixAs[Nat]("a")
						termwise := e.Have(
							"site by site",
							"∀r:num. "+
								"    (-&1) ^ a * "+
								"    &binomial(j + k, a) * "+
								"    &binomial(r, j) * "+
								"    &binomial(r + k, k) * "+
								"    fock_product(Y, n, ∅, y - (&a - &r) + &1 + &k, U, ∅, &a - &r - x - &(j + k + 1) + &j, V) = "+
								"    (-&1) ^ a * "+
								"    &binomial(j + k, a) * "+
								"    &binomial(r, j) * "+
								"    &binomial(r + k, k) * "+
								"    («below»(int_of_num(a) - int_of_num(r)) - "+
								"        «below»(int_of_num(a) - int_of_num(r) + int_of_num(1)))",
							Derive(func(g *Argument) {
								g.FixAs[Nat]("r")
								g.Show(
									"the step at a − r",
									ByArith(
										Scaled(g.TermAs[Int]("(-&1) ^ a * &binomial(j + k, a) * &binomial(r, j) * &binomial(r + k, k)"),
											step.At(g.TermAs[Int]("&a - &r")))))
							}))
						e.Show(
							"the column sum",
							By(termwise, int_sum.Congruence))
					}))
				columns := b.Have(
					"so the second order is the edge convolution of the step's differences",
					"Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r, j) * &binomial(r + k, k) * fock_product(Y, n, ∅, y - (&a - &r) + &1 + &k, U, ∅, &a - &r - x - &(j + k + 1) + &j, V)) = "+
						"Σ_{a<j + k + 1} (Σ_{r<n} (-&1) ^ a * &binomial(j + k, a) * &binomial(r, j) * &binomial(r + k, k) * («below»(int_of_num(a) - int_of_num(r)) - «below»(int_of_num(a) - int_of_num(r) + int_of_num(1))))",
					By(inner, int_sum.Congruence))
				b.Show(
					"the edge convolution reads the step at 1 + k",
					ByArith(
						signK,
						columns,
						GroupPremises(
							starts,
							At(
								binomial_convolution.BinomialConvolutionBackwardEdge,
								j,
								k,
								n,
								b.TermAs[Fun[Int, Int]]("λt:int. «below»(t)")))))
			}))
		minusOne := a.TermAs[Int]("-int_of_num(1)")
		square := a.Have(
			"(−1)^k squares to one",
			"(-int_of_num(1)) ^ k * (-int_of_num(1)) ^ k = &1",
			ByArith(int_pow.NegOnePowValues.At(k)))
		reflected := a.Have(
			"the second order's sign, after the sign of k, is −(−1)^j",
			"(-int_of_num(1)) ^ k * (-int_of_num(1)) ^ (j + k + 1) = -((-int_of_num(1)) ^ j)",
			ByArith(
				Scaled(
					a.TermAs[Int]("(-int_of_num(1)) ^ k"),
					int_pow.PowAdd.At(minusOne, a.TermAs[Nat]("j + k"), a.TermAs[Nat]("1"))),
				Scaled(a.TermAs[Int]("(-int_of_num(1)) ^ k"), int_pow.PowAdd.At(minusOne, j, k)),
				Scaled(a.TermAs[Int]("(-int_of_num(1)) ^ j"), square)))
		position := a.Have(
			"the sign of j in {j} is (−1)^j",
			"(-int_of_num(1)) ^ (card({j}) - 1 + j) = (-int_of_num(1)) ^ j",
			ByArith(cardinality.CardSing.At(j)))
		unsigned := a.Have(
			"with j gone the exchange sign is 1",
			"(-int_of_num(1)) ^ (card({j} ∖ {j}) * card({k})) = &1",
			ByArith(gone, cardinality.CardClauses.Inst[Nat]()))
		pairing := FockModesEmpty.Read(modes).At(a.TermAs[Int]("y - x"), U, V)
		a.Do(expanded.Rw(), created.Rw(), contracted.Rw(), forward.Rw(), backward.Rw())
		a.Cases(a.Term("x = y ∧ U = V"))
		a.When(
			"x = y and U = V: the pairing is 1",
			func(b *Argument, paired Fact) {
				one := b.Have(
					"the pairing is 1",
					"Y(∅, y - x, U, V) = &1",
					ByArith(
						paired,
						pairing,
						b.Have(
							"the shift of the pairing is 0",
							"y - x = &0",
							ByArith(paired))))
				signed := Scaled(b.TermAs[Int]("&binomial(j + k, j)"), reflected)
				b.Cases(b.Term("&0 ≤ x"))
				b.When(
					"x ≥ 0: the first order counts it",
					func(e *Argument, nonneg Fact) {
						e.Show(
							"(−1)^j C(j + k, j)",
							ByArith(
								paired,
								nonneg,
								one,
								position,
								unsigned,
								signed,
								e.Have(
									"k is before the first step",
									"&k ≤ x + &k",
									ByArith(nonneg)),
								e.Have(
									"and 1 + k is not past the second",
									"¬(y + &1 + &k < &1 + &k)",
									ByArith(paired, nonneg))))
					})
				b.Otherwise(
					"x < 0: the second order counts it",
					func(e *Argument, negative Fact) {
						e.Show(
							"(−1)^j C(j + k, j)",
							ByArith(
								paired,
								negative,
								one,
								position,
								unsigned,
								signed,
								e.Have(
									"k is past the first step",
									"¬(&k ≤ x + &k)",
									ByArith(negative)),
								e.Have(
									"and 1 + k is past the start of the second",
									"y + &1 + &k < &1 + &k",
									ByArith(paired, negative))))
					})
			})
		a.Otherwise(
			"otherwise the pairing vanishes",
			func(b *Argument, unpaired Fact) {
				zero := b.Have(
					"the pairing is 0",
					"Y(∅, y - x, U, V) = &0",
					ByArith(
						pairing,
						b.Have(
							"the pairing's condition fails",
							"¬(y - x = &0 ∧ U = V)",
							ByArith(unpaired))))
				b.Show(
					"both orders vanish",
					ByArith(unpaired, zero))
			})
	}),
})}

// fockCutRemove — removing a site from a state below the cutoff leaves a state below it.
var fockCutRemove = fockCutRemoveThm{family.Add(registry.ProofEntry{
	Name: "fockCutRemove",
	Key:  "prop_95fe73d8e262382d",
	Build: family.Theorem(Statement{
		Binders:    "∀U:set(num). ∀r n:num.",
		Hypotheses: []string{"U ∈ fock_cut(n)"},
		Conclusion: "U ∖ {r} ∈ fock_cut(n)",
	}, func(a *Argument, U *Expr[Set[Nat]], r, n *Expr[Nat], below Fact) {
		finU := a.Have(
			"U is finite",
			"finite(U)",
			BySets(below, FockCutDef))
		a.Show(
			"a finite set of sites below n, with fewer sites",
			BySets(
				below,
				FockCutDef,
				GroupPremises(finU, At(finite_set.FiniteDiff, U, a.TermAs[Set[Nat]]("{r}")))))
	}),
})}

// fockMinorSingle — the binomial minor of one row j and one column k is C(j + k, j): the
// Laplace expansion along j has the single term at k, of sign one, times the empty minor.
var fockMinorSingle = fockMinorSingleThm{family.Add(registry.ProofEntry{
	Name: "fockMinorSingle",
	Key:  "prop_b3a43e0f7e224064",
	Build: family.Theorem(Statement{
		Binders:    "∀P:(set(num) → set(num) → int). ∀j k:num.",
		Hypotheses: []string{"fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P)"},
		Conclusion: "P({j}, {k}) = &binomial(j + k, j)",
	}, func(a *Argument, P Term, j, k *Expr[Nat], minor Fact) {
		single := a.TermAs[Set[Nat]]("{j}")
		other := a.TermAs[Set[Nat]]("{k}")
		expanded := a.Have(
			"expand along the row j",
			"P({j}, {k}) = Σ_{i∈{k}} fock_sign(i, {k}) * &binomial(j + i, j) * P({j} ∖ {j}, {k} ∖ {i})",
			By(GroupPremises(
				finite_set.FiniteSing.At(j),
				finite_set.FiniteSing.At(k),
				a.Have(
					"one row and one column",
					"card({j}) = card({k})",
					ByArith(cardinality.CardSing.At(j), cardinality.CardSing.At(k))),
				a.Have(
					"j is its own row",
					"j ∈ {j}",
					BySets()),
				a.Have(
					"and the least",
					"∀i:num. i ∈ {j} ⇒ j ≤ i",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						in := b.Assume()
						b.Show(
							"the only row is j",
							ByArith(b.Have(
								"i is j",
								"i = j",
								BySets(in))))
					})),
				FockMinorExpand.Read(minor).At(single, other, j))))
		a.Show(
			"the one term at k",
			ByArith(
				expanded,
				At(
					int_sum.Sing,
					a.TermAs[Fun[Nat, Int]](
						"λi:num. fock_sign(i, {k}) * &binomial(j + i, j) * P({j} ∖ {j}, {k} ∖ {i})"),
					k),
				a.Have(
					"j removed from {j} leaves no rows",
					"{j} ∖ {j} = ∅⟨A:num⟩",
					BySets()),
				a.Have(
					"k removed from {k} leaves no columns",
					"{k} ∖ {k} = ∅⟨A:num⟩",
					BySets()),
				FockMinorEmpty.Read(minor),
				a.Have(
					"k is the least column of {k}",
					"fock_sign(k, {k}) = &1",
					ByArith(
						At(FockSignDef, k, other),
						a.Have(
							"no column of {k} lies below k",
							"{i:num | i ∈ {k} ∧ i < k} = ∅⟨A:num⟩",
							BySets(nat_order.LessThanIrrefl)),
						cardinality.CardClauses.Inst[Nat]()))))
	}),
})}

// fockWick — Wick's identity for the Fock mode coefficients: for M at least the order
// ΣI + ΣJ + max(|I|, |J|) − 1 the weighted supercommutator Q(I, J, M, x, y) vanishes, except
// at the exact order M + 1 = ΣI + ΣJ + |I| with |I| = |J|, x = y and U = V, where it is the
// signed binomial minor (−1)^(C(|I|, 2) + ΣI)·P(I, J). By induction on the number of
// modes of I. With none it vanishes (fockWickEmpty), and the exact order would be −1.
// Otherwise let j be the least mode of I. When j + k < M for every mode k of J, recur
// along j (fockWickRecursion): the creations and contractions of j at sites give
// supercommutators past their exact order, which vanish, and the contraction with each k
// gives C(j + k, j) times the case of I ∖ {j} and J ∖ {k} at the exact order of I and J
// together; summed over k that is the Laplace expansion of the minor along j. Otherwise
// the order bound leaves one mode j in I, one mode k in J and M = j + k: the edge
// (fockWickEdge), where the minor is C(j + k, j).
var fockWick = fockWickThm{family.Add(registry.ProofEntry{
	Name: "fockWick",
	Key:  "prop_101a3832e3956e9b",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀P:(set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀x y:int. " +
			"∀M n:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P)",
			"finite(I)",
			"finite(J)",
			"U ∈ fock_cut(n)",
			"V ∈ fock_cut(n)",
			"&fock_weight(U) + &2 * &M + &2 * x + &2 < &n",
			"&fock_weight(U) + &2 * &M - &2 * y < &n",
			"Σ_{i∈I} i + Σ_{i∈J} i + card(I) ≤ M + 1",
			"Σ_{i∈I} i + Σ_{i∈J} i + card(J) ≤ M + 1",
		},
		Conclusion: "fock_weighted_supercommutator(Y, n, I, J, M, x, y, U, V) = " +
			"COND(card(I) = card(J) ∧ Σ_{i∈I} i + Σ_{i∈J} i + card(I) = M + 1 ∧ x = y ∧ U = V, " +
			"    (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * P(I, J), " +
			"    int_of_num(0))",
		Abbrev: Abbrev{
			{Name: "wick", Text: "λK:set(num). " +
				"λL:set(num). " +
				"λN:num. " +
				"λs:int. " +
				"λt:int. " +
				"λW:set(num). " +
				"λX:set(num). " +
				"    COND(card(K) = card(L) ∧ Σ_{i∈K} i + Σ_{i∈L} i + card(K) = N + 1 ∧ s = t ∧ W = X, " +
				"        (-int_of_num(1)) ^ (binomial(card(K), 2) + Σ_{i∈K} i) * P(K, L), " +
				"        int_of_num(0))"},
		},
	}, func(a *Argument, Y, P Term, I, J, U, V *Expr[Set[Nat]], x, y *Expr[Int], M, n *Expr[Nat],
		modes, minor, finI, finJ, belowU, belowV, boundX, boundY, orderI, orderJ Fact) {
		byCount := a.Have(
			"Wick's identity holds at every number of modes of the first factor",
			Statement{
				Binders: "∀m:num. ∀K L W X:set(num). ∀s t:int. ∀N:num.",
				Hypotheses: []string{
					"card(K) = m",
					"finite(K)",
					"finite(L)",
					"W ∈ fock_cut(n)",
					"X ∈ fock_cut(n)",
					"&fock_weight(W) + &2 * &N + &2 * s + &2 < &n",
					"&fock_weight(W) + &2 * &N - &2 * t < &n",
					"Σ_{i∈K} i + Σ_{i∈L} i + card(K) ≤ N + 1",
					"Σ_{i∈K} i + Σ_{i∈L} i + card(L) ≤ N + 1",
				},
				Conclusion: "fock_weighted_supercommutator(Y, n, K, L, N, s, t, W, X) = " +
					"«wick»(K, L, N, s, t, W, X)",
			},
			Derive(func(d *Argument) {
				d.Induct("m")
				d.Base(
					"with no modes the supercommutator vanishes, and the exact order would be below 0",
					func(e *Argument) {
						K := e.FixAs[Set[Nat]]("K")
						L := e.FixAs[Set[Nat]]("L")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						s := e.FixAs[Int]("s")
						t := e.FixAs[Int]("t")
						N := e.FixAs[Nat]("N")
						parts := e.Conjuncts(
							e.Assume(),
							"K has no modes",
							"K is finite",
							"L is finite",
							"W lies below n",
							"X lies below n",
							"the first weight bound",
							"the second weight bound",
							"the order bound with |K|",
							"the order bound with |L|")
						empty := e.Have(
							"K is empty",
							"K = ∅",
							By(parts[1], parts[0], At(cardinality.CardEqZero, K)))
						noSites := e.Have(
							"K has no sites to sum",
							"Σ_{i∈K} i = 0",
							By(empty, nat_sum.Clauses))
						wickEmpty := GroupPremises(modes, parts[3], parts[4], At(fockWickEmpty, Y, L, W, X, s, t, N, n))
						e.Cases(e.Term("card(L) = 0"))
						e.When(
							"L has no modes either: the exact order would be below 0",
							func(g *Argument, none Fact) {
								emptyL := g.Have(
									"so L is empty",
									"L = ∅",
									By(parts[2], none, At(cardinality.CardEqZero, L)))
								g.Show(
									"the supercommutator with no modes",
									ByArith(
										empty,
										noSites,
										g.Have(
											"L has no sites to sum",
											"Σ_{i∈L} i = 0",
											By(emptyL, nat_sum.Clauses)),
										parts[0],
										none,
										wickEmpty))
							})
						e.Otherwise(
							"L has modes: K and L differ in number",
							func(g *Argument, some Fact) {
								g.Show(
									"the supercommutator with no modes",
									ByArith(empty, parts[0], some, wickEmpty))
							})
					})
				d.Step(
					"recur along the least mode",
					func(e *Argument, ih Fact) {
						K := e.FixAs[Set[Nat]]("K")
						L := e.FixAs[Set[Nat]]("L")
						W := e.FixAs[Set[Nat]]("W")
						X := e.FixAs[Set[Nat]]("X")
						s := e.FixAs[Int]("s")
						t := e.FixAs[Int]("t")
						N := e.FixAs[Nat]("N")
						parts := e.Conjuncts(
							e.Assume(),
							"K has one mode more than m",
							"K is finite",
							"L is finite",
							"W lies below n",
							"X lies below n",
							"the first weight bound",
							"the second weight bound",
							"the order bound with |K|",
							"the order bound with |L|")
						occupied := e.Have(
							"K has a mode",
							"∃i:num. i ∈ K",
							By(
								// Normalized: card = n + 1 reads through CardEqZero and MemberNotEmpty as the claim.
								Normalized,
								parts[1],
								parts[0],
								At(cardinality.CardEqZero, K),
								peano.SucNotZero,
								set_basic.MemberNotEmpty))
						j, least := e.ObtainAs[Nat](
							"so K has a least mode j",
							"∃j:num. j ∈ K ∧ (∀i:num. i ∈ K ⇒ j ≤ i)",
							By(occupied, At(nat_order.WellOrdering, e.Term("λi:num. i ∈ K")), nat_order.NotLessThan),
							Named("j"))
						lowest := e.Conjuncts(
							least,
							"j is a mode of K",
							"no mode of K lies below j")
						rest := e.Conjuncts(
							GroupPremises(parts[1], lowest[0], At(FockRemoveSite, K, j)),
							"K ∖ {j} is finite",
							"K has one mode more than K ∖ {j}",
							"and the weight of j more",
							"and its sites sum to j more")
						sitesK := rest[3]
						fewer := e.Have(
							"K ∖ {j} has m modes",
							"card(K ∖ {j}) = m",
							ByArith(parts[0], rest[1]))
						withoutJ := e.TermAs[Set[Nat]]("K ∖ {j}")
						finW := e.Have(
							"W is finite",
							"finite(W)",
							BySets(parts[3], FockCutDef))
						e.Cases(e.Term("∀k:num. k ∈ L ⇒ j + k < N"))
						e.When(
							"every contraction of j stays below the order",
							func(g *Argument, fits Fact) {
								recursion := g.Have(
									"recur along j",
									"fock_weighted_supercommutator(Y, n, K, L, N, s, t, W, X) = "+
										"Σ_{r∈W} &binomial(r, j) * "+
										"fock_sign(r, W) * "+
										"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s + &r - &j, t, W ∖ {r}, X) + "+
										"(-&1) ^ (card(K) - 1 + j) * "+
										"((-&1) ^ card(L) * "+
										"    Σ_{r∈X} &binomial(r + j, j) * "+
										"    fock_sign(r, X) * "+
										"    fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s - &(r + 1 + j), t, W, X ∖ {r}) + "+
										"    Σ_{k∈L} fock_sign(k, L) * "+
										"    &binomial(j + k, j) * "+
										"    fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X))",
									By(GroupPremises(
										modes,
										parts[1],
										parts[2],
										parts[3],
										parts[4],
										lowest[0],
										lowest[1],
										fits,
										parts[5],
										parts[6],
										At(fockWickRecursion, Y, K, L, W, X, s, t, N, n, j))))
								created := g.Have(
									"the creations of j give supercommutators past their exact order",
									"Σ_{r∈W} &binomial(r, j) * "+
										"fock_sign(r, W) * "+
										"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s + &r - &j, t, W ∖ {r}, X) = "+
										"&0",
									Derive(func(h *Argument) {
										each := h.Have(
											"each vanishes",
											Statement{
												Binders:    "∀r:num.",
												Hypotheses: []string{"r ∈ W"},
												Conclusion: "&binomial(r, j) * " +
													"fock_sign(r, W) * " +
													"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s + &r - &j, t, W ∖ {r}, X) = " +
													"&0",
											},
											Derive(func(q *Argument) {
												r := q.FixAs[Nat]("r")
												rIn := q.Assume()
												lighter := q.Conjuncts(
													GroupPremises(finW, rIn, At(FockRemoveSite, W, r)),
													"W ∖ {r} is finite",
													"W has one site more than W ∖ {r}",
													"and the weight of r more",
													"and its sites sum to r more")
												q.Show(
													"past the exact order",
													ByArith(q.Have(
														"so the supercommutator without j vanishes",
														"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s + &r - &j, t, W ∖ {r}, X) = &0",
														ByArith(
															q.Have(
																"the order of K ∖ {j} and L is not reached",
																"¬(card(K ∖ {j}) = card(L) ∧ "+
																	"    Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(K ∖ {j}) = N + 1 ∧ "+
																	"    s + &r - &j = t ∧ "+
																	"    W ∖ {r} = X)",
																ByArith(parts[7], sitesK, rest[1])),
															GroupPremises(
																fewer,
																rest[0],
																parts[2],
																GroupPremises(parts[3], At(fockCutRemove, W, r, n)),
																parts[4],
																q.Have(
																	"the first weight bound",
																	"&fock_weight(W ∖ {r}) + &2 * &N + &2 * (s + &r - &j) + &2 < &n",
																	ByArith(parts[5], lighter[2])),
																q.Have(
																	"the second weight bound",
																	"&fock_weight(W ∖ {r}) + &2 * &N - &2 * t < &n",
																	ByArith(parts[6], lighter[2])),
																q.Have(
																	"the order bound with |K ∖ {j}|",
																	"Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(K ∖ {j}) ≤ N + 1",
																	ByArith(parts[7], sitesK, rest[1])),
																q.Have(
																	"the order bound with |L|",
																	"Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(L) ≤ N + 1",
																	ByArith(parts[8], sitesK)),
																ih.At(withoutJ, L, q.TermAs[Set[Nat]]("W ∖ {r}"), X, q.TermAs[Int]("s + &r - &j"), t, N))))))
											}))
										h.Show(
											"a sum of vanishing terms",
											By(
												each,
												At(int_sum.Vanish, W, h.TermAs[Fun[Nat, Int]]("λr:num. "+
													"    &binomial(r, j) * "+
													"    fock_sign(r, W) * "+
													"    fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s + &r - &j, t, W ∖ {r}, X)"))))
									}))
								contracted := g.Have(
									"and so do its contractions at the sites of X",
									"Σ_{r∈X} &binomial(r + j, j) * "+
										"fock_sign(r, X) * "+
										"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s - &(r + 1 + j), t, W, X ∖ {r}) = "+
										"&0",
									Derive(func(h *Argument) {
										each := h.Have(
											"each vanishes",
											Statement{
												Binders:    "∀r:num.",
												Hypotheses: []string{"r ∈ X"},
												Conclusion: "&binomial(r + j, j) * " +
													"fock_sign(r, X) * " +
													"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s - &(r + 1 + j), t, W, X ∖ {r}) = " +
													"&0",
											},
											Derive(func(q *Argument) {
												r := q.FixAs[Nat]("r")
												q.Assume()
												q.Show(
													"past the exact order",
													ByArith(q.Have(
														"so the supercommutator without j vanishes",
														"fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s - &(r + 1 + j), t, W, X ∖ {r}) = &0",
														ByArith(
															q.Have(
																"the order of K ∖ {j} and L is not reached",
																"¬(card(K ∖ {j}) = card(L) ∧ "+
																	"    Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(K ∖ {j}) = N + 1 ∧ "+
																	"    s - &(r + 1 + j) = t ∧ "+
																	"    W = X ∖ {r})",
																ByArith(parts[7], sitesK, rest[1])),
															GroupPremises(
																fewer,
																rest[0],
																parts[2],
																parts[3],
																GroupPremises(parts[4], At(fockCutRemove, X, r, n)),
																q.Have(
																	"the first weight bound",
																	"&fock_weight(W) + &2 * &N + &2 * (s - &(r + 1 + j)) + &2 < &n",
																	ByArith(parts[5])),
																parts[6],
																q.Have(
																	"the order bound with |K ∖ {j}|",
																	"Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(K ∖ {j}) ≤ N + 1",
																	ByArith(parts[7], sitesK, rest[1])),
																q.Have(
																	"the order bound with |L|",
																	"Σ_{i∈K ∖ {j}} i + Σ_{i∈L} i + card(L) ≤ N + 1",
																	ByArith(parts[8], sitesK)),
																ih.At(withoutJ, L, W, q.TermAs[Set[Nat]]("X ∖ {r}"), q.TermAs[Int]("s - &(r + 1 + j)"), t, N))))))
											}))
										h.Show(
											"a sum of vanishing terms",
											By(
												each,
												At(int_sum.Vanish, X, h.TermAs[Fun[Nat, Int]]("λr:num. "+
													"    &binomial(r + j, j) * "+
													"    fock_sign(r, X) * "+
													"    fock_weighted_supercommutator(Y, n, K ∖ {j}, L, N, s - &(r + 1 + j), t, W, X ∖ {r})"))))
									}))
								// The contraction of j with a mode k of L is the case of K ∖ {j} and L ∖ {k} at the order
								// N − j − k − 1, whose exact order is that of K and L.
								contraction := func(q *Argument, k *Expr[Nat], kIn Fact) (Fact, Fact) {
									short := q.Have(
										"j + k is below the order",
										"j + k < N",
										By(kIn, fits))
									lessL := q.Conjuncts(
										GroupPremises(parts[2], kIn, At(FockRemoveSite, L, k)),
										"L ∖ {k} is finite",
										"L has one mode more than L ∖ {k}",
										"and the weight of k more",
										"and its sites sum to k more")
									sitesL := lessL[3]
									lower := q.Have(
										"the lower order, cast",
										"int_of_num(N - j - k - 1) = int_of_num(N) - int_of_num(j) - int_of_num(k) - int_of_num(1)",
										ByArith(
											GroupPremises(q.Have(
												"j is at most N",
												"j ≤ N",
												ByArith(short)), int_embed.OfNumSub.At(j, N)),
											GroupPremises(q.Have(
												"k is at most N − j",
												"k ≤ N - j",
												ByArith(short)),
												int_embed.OfNumSub.At(k, q.TermAs[Nat]("N - j"))),
											GroupPremises(q.Have(
												"1 is at most N − j − k",
												"1 ≤ N - j - k",
												ByArith(short)),
												int_embed.OfNumSub.At(q.TermAs[Nat]("1"), q.TermAs[Nat]("N - j - k")))))
									value := q.Have(
										"the contraction is the case of K ∖ {j} and L ∖ {k}",
										"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = "+
											"COND(card(K ∖ {j}) = card(L ∖ {k}) ∧ "+
											"    Σ_{i∈K ∖ {j}} i + Σ_{i∈L ∖ {k}} i + card(K ∖ {j}) = N - j - k - 1 + 1 ∧ "+
											"    s = t ∧ "+
											"    W = X, "+
											"    (-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) * P(K ∖ {j}, L ∖ {k}), "+
											"    &0)",
										By(GroupPremises(
											fewer,
											rest[0],
											lessL[0],
											parts[3],
											parts[4],
											q.Have(
												"the first weight bound",
												"&fock_weight(W) + &2 * &(N - j - k - 1) + &2 * s + &2 < &n",
												ByArith(parts[5], lower)),
											q.Have(
												"the second weight bound",
												"&fock_weight(W) + &2 * &(N - j - k - 1) - &2 * t < &n",
												ByArith(parts[6], lower)),
											q.Have(
												"the order bound with |K ∖ {j}|",
												"Σ_{i∈K ∖ {j}} i + Σ_{i∈L ∖ {k}} i + card(K ∖ {j}) ≤ N - j - k - 1 + 1",
												ByArith(parts[7], sitesK, sitesL, rest[1], short)),
											q.Have(
												"the order bound with |L ∖ {k}|",
												"Σ_{i∈K ∖ {j}} i + Σ_{i∈L ∖ {k}} i + card(L ∖ {k}) ≤ N - j - k - 1 + 1",
												ByArith(parts[8], sitesK, sitesL, lessL[1], short)),
											ih.At(withoutJ, q.TermAs[Set[Nat]]("L ∖ {k}"), W, X, s, t, q.TermAs[Nat]("N - j - k - 1")))))
									same := q.Have(
										"its exact order is that of K and L",
										"card(K ∖ {j}) = card(L ∖ {k}) ∧ "+
											"Σ_{i∈K ∖ {j}} i + Σ_{i∈L ∖ {k}} i + card(K ∖ {j}) = N - j - k - 1 + 1 ∧ "+
											"s = t ∧ "+
											"W = X ⇔ "+
											"card(K) = card(L) ∧ Σ_{i∈K} i + Σ_{i∈L} i + card(K) = N + 1 ∧ s = t ∧ W = X",
										ByArith(sitesK, sitesL, rest[1], lessL[1], short))
									return value, same
								}
								cond := g.Term("card(K) = card(L) ∧ Σ_{i∈K} i + Σ_{i∈L} i + card(K) = N + 1 ∧ s = t ∧ W = X")
								g.Cases(cond)
								g.When(
									"at the exact order of K and L",
									func(h *Argument, exact Fact) {
										termwise := h.Have(
											"each contraction is the minor of K ∖ {j} and L ∖ {k}, signed",
											Statement{
												Binders:    "∀k:num.",
												Hypotheses: []string{"k ∈ L"},
												Conclusion: "fock_sign(k, L) * " +
													"&binomial(j + k, j) * " +
													"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = " +
													"(-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) * " +
													"(fock_sign(k, L) * &binomial(j + k, j) * P(K ∖ {j}, L ∖ {k}))",
											},
											Derive(func(q *Argument) {
												k := q.FixAs[Nat]("k")
												kIn := q.Assume()
												value, same := contraction(q, k, kIn)
												q.Show(
													"the case of fewer modes",
													ByArith(Scaled(q.TermAs[Int]("fock_sign(k, L) * &binomial(j + k, j)"), q.Have(
														"at the exact order the contraction is the signed minor",
														"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = "+
															"(-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) * P(K ∖ {j}, L ∖ {k})",
														By(value, same, exact)))))
											}))
										minorSum := h.Have(
											"so the contractions sum to the signed Laplace expansion along j",
											"Σ_{k∈L} fock_sign(k, L) * "+
												"&binomial(j + k, j) * "+
												"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = "+
												"(-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) * "+
												"Σ_{k∈L} fock_sign(k, L) * "+
												"&binomial(j + k, j) * "+
												"P(K ∖ {j}, L ∖ {k})",
											CalcEq(
												Leg(
													h.TermAs[Int]("Σ_{k∈L} (-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) * "+
														"(fock_sign(k, L) * &binomial(j + k, j) * P(K ∖ {j}, L ∖ {k}))"),
													"mode by mode",
													By(termwise, int_sum.Congruence)),
												FinalLeg(
													"the sign comes out",
													ByArith(
														parts[2],
														int_sum.ScalarLeft.At(
															h.TermAs[Int]("(-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i)"),
															L,
															h.TermAs[Fun[Nat, Int]]("λk:num. fock_sign(k, L) * &binomial(j + k, j) * P(K ∖ {j}, L ∖ {k})"))))))
										exactParts := h.Conjuncts(
											exact,
											"as many modes in L as in K",
											"at the exact order",
											"x = y",
											"W = X")
										expansion := FockMinorExpand.Read(minor).At(K, L, j)
										exponent := h.Have(
											"the sign of j and the sign of the minor without j make the sign of the minor",
											"card(K) - 1 + j + (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) = "+
												"binomial(card(K), 2) + Σ_{i∈K} i",
											ByArith(
												rest[1],
												sitesK,
												Scaled(h.TermAs[Nat]("card(K)"), rest[1]),
												Scaled(h.TermAs[Nat]("card(K ∖ {j})"), rest[1]),
												binomial.ColumnTwo.At(h.TermAs[Nat]("card(K ∖ {j})")),
												binomial.ColumnTwo.At(h.TermAs[Nat]("card(K)"))))
										sign := h.Have(
											"so the signs multiply to the sign of the minor of K and L",
											"(-int_of_num(1)) ^ (card(K) - 1 + j) * "+
												"(-int_of_num(1)) ^ (binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i) = "+
												"(-int_of_num(1)) ^ (binomial(card(K), 2) + Σ_{i∈K} i)",
											ByArith(
												exponent,
												int_pow.PowAdd.At(h.TermAs[Int]("-int_of_num(1)"), h.TermAs[Nat]("card(K) - 1 + j"),
													h.TermAs[Nat]("binomial(card(K ∖ {j}), 2) + Σ_{i∈K ∖ {j}} i"))))
										h.Do(recursion.Rw())
										h.Show(
											"the Laplace expansion of the minor along j",
											ByArith(
												exact,
												created,
												contracted,
												minorSum,
												GroupPremises(parts[1], parts[2], exactParts[0], lowest[0], lowest[1], expansion),
												Scaled(h.TermAs[Int]("Σ_{k∈L} fock_sign(k, L) * &binomial(j + k, j) * P(K ∖ {j}, L ∖ {k})"), sign)))
									})
								g.Otherwise(
									"away from the exact order",
									func(h *Argument, inexact Fact) {
										termwise := h.Have(
											"each contraction is away from its exact order too",
											Statement{
												Binders:    "∀k:num.",
												Hypotheses: []string{"k ∈ L"},
												Conclusion: "fock_sign(k, L) * " +
													"&binomial(j + k, j) * " +
													"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = " +
													"&0",
											},
											Derive(func(q *Argument) {
												k := q.FixAs[Nat]("k")
												kIn := q.Assume()
												value, same := contraction(q, k, kIn)
												q.Show(
													"the case of fewer modes",
													ByArith(Scaled(q.TermAs[Int]("fock_sign(k, L) * &binomial(j + k, j)"), q.Have(
														"away from the exact order the contraction vanishes",
														"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = &0",
														By(value, same, inexact)))))
											}))
										h.Do(recursion.Rw())
										h.Show(
											"every part vanishes",
											ByArith(
												inexact,
												created,
												contracted,
												h.Have(
													"so do the contractions with the modes of L",
													"Σ_{k∈L} fock_sign(k, L) * "+
														"&binomial(j + k, j) * "+
														"fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X) = "+
														"&0",
													By(
														termwise,
														At(int_sum.Vanish, L, h.TermAs[Fun[Nat, Int]]("λk:num. "+
															"    fock_sign(k, L) * "+
															"    &binomial(j + k, j) * "+
															"    fock_weighted_supercommutator(Y, n, K ∖ {j}, L ∖ {k}, N - j - k - 1, s, t, W, X)"))))))
									})
							})
						e.Otherwise(
							"some contraction of j reaches the order: one mode on each side, at the edge",
							func(g *Argument, reaches Fact) {
								k, reaching := g.ObtainAs[Nat](
									"a mode k of L with j + k at least the order",
									"∃k:num. k ∈ L ∧ ¬(j + k < N)",
									By(reaches),
									Named("k"))
								kParts := g.Conjuncts(
									reaching,
									"k is a mode of L",
									"j + k reaches the order")
								jSum := GroupPremises(
									parts[1], lowest[0], nat_sum.TermLeSum.At(g.TermAs[Fun[Nat, Nat]]("λi:num. i"), K, j))
								kSum := GroupPremises(
									parts[2], kParts[0], nat_sum.TermLeSum.At(g.TermAs[Fun[Nat, Nat]]("λi:num. i"), L, k))
								filled := g.Have(
									"L has a mode",
									"1 ≤ card(L)",
									ByArith(
										g.Have(
											"L is not empty",
											"¬(L = ∅)",
											BySets(kParts[0])),
										GroupPremises(parts[2], At(cardinality.CardEqZero, L))))
								counts := g.Have(
									"so K and L have one mode each, of sums j and k, and the order is j + k",
									"card(K) = 1 ∧ card(L) = 1 ∧ Σ_{i∈K} i = j ∧ Σ_{i∈L} i = k ∧ N = j + k",
									ByArith(parts[0], parts[7], parts[8], jSum, kSum, kParts[1], filled))
								countParts := g.Conjuncts(
									counts,
									"K has one mode",
									"L has one mode",
									"of sum j",
									"of sum k",
									"the order is j + k")
								isJ := g.Have(
									"K is {j}",
									"K = {j}",
									By(GroupPremises(parts[1], lowest[0], countParts[0], At(cardinality.CardOneSingleton, K, j))))
								isK := g.Have(
									"L is {k}",
									"L = {k}",
									By(GroupPremises(parts[2], kParts[0], countParts[1], At(cardinality.CardOneSingleton, L, k))))
								g.Do(isJ.Rw(), isK.Rw(), countParts[4].Rw())
								edge := GroupPremises(
									modes, parts[3], parts[4], parts[5], parts[6], At(fockWickEdge, Y, W, X, s, t, j, k, n))
								single := GroupPremises(minor, At(fockMinorSingle, P, j, k))
								g.Cases(g.Term("s = t ∧ W = X"))
								g.When(
									"x = y and W = X",
									func(h *Argument, paired Fact) {
										h.Show(
											"both are (−1)^j C(j + k, j)",
											ByArith(
												paired,
												edge,
												single,
												countParts[0],
												countParts[1],
												countParts[2],
												countParts[3],
												binomial.EqZero.At(h.TermAs[Nat]("1"), h.TermAs[Nat]("2"))))
									})
								g.Otherwise(
									"otherwise",
									func(h *Argument, unpaired Fact) {
										h.Show(
											"both vanish",
											ByArith(unpaired, edge))
									})
							})

					})
			}))
		a.Show(
			"at the number of modes of I",
			By(GroupPremises(
				finI, finJ, belowU, belowV, boundX, boundY, orderI, orderJ,
				byCount.At(a.TermAs[Nat]("card(I)"), I, J, U, V, x, y, M))))
	}),
})}

// FockSupercommutator — Wick's identity at a fixed exponent, the first identity of
// wire_geometry.FermionFactors: for modes I and J with as many modes in each and
// 2L + 2 = w(I) + w(J), once the cutoff n is large against U, V, L and s₁, the binomially weighted
// supercommutator of the coefficients of I and J between U and V, summed over the states
// below n, is the signed binomial minor where U = V and 0 elsewhere. The weight
// condition puts L at the exact order ΣI + ΣJ + |I| − 1, and the cutoff makes the weight
// bounds of fockWick hold, which then reads the minor off.
var FockSupercommutator = fockSupercommutatorThm{family.Add(registry.ProofEntry{
	Name: "FockSupercommutator",
	Key:  "prop_cd92a391fc682df",
	Build: family.Theorem(Statement{
		Binders: "∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀P:(set(num) → set(num) → int). " +
			"∀I J U V:set(num). " +
			"∀s₁:int. " +
			"∀L:num.",
		Hypotheses: []string{
			"fock_modes(Y)",
			"fock_minor(λi k:num. int_of_num(binomial(i + k, i)), P)",
			"finite(I)",
			"finite(J)",
			"finite(U)",
			"finite(V)",
			"card(I) = card(J)",
			"2 * L + 2 = fock_weight(I) + fock_weight(J)",
		},
		Conclusion: "∃N:num. ∀n:num. " +
			"    N ≤ n ⇒ " +
			"    U ∈ fock_cut(n) ∧ " +
			"    V ∈ fock_cut(n) ∧ " +
			"    (-int_of_num(1)) ^ (binomial(card(I), 2) + Σ_{i∈I} i) * " +
			"    P(I, J) * " +
			"    COND(U = V, int_of_num(1), int_of_num(0)) = " +
			"    fock_weighted_supercommutator(Y, n, I, J, L, s₁, s₁, U, V)",
	}, func(a *Argument, Y, P Term, I, J, U, V *Expr[Set[Nat]], s1 *Expr[Int], L *Expr[Nat],
		modes, minor, finI, finJ, finU, finV, balanced, weights Fact) {
		exact := a.Have(
			"so L is the exact order of I and J",
			"Σ_{i∈I} i + Σ_{i∈J} i + card(I) = L + 1",
			ByArith(balanced, weights, finI, finJ, At(FockWeightSites, I), At(FockWeightSites, J)))
		size := a.Have(
			"the size of s₁ as a natural",
			"&num_of_int(int_abs(s₁)) = int_abs(s₁) ∧ s₁ ≤ int_abs(s₁) ∧ -int_abs(s₁) ≤ s₁",
			ByArith(At(int_construction.IntAbsDef, s1), At(int_embed.NumOfInt, a.TermAs[Int]("int_abs(s₁)"))))
		a.Take(a.Term("fock_weight(U) + fock_weight(V) + 2 * L + 2 * num_of_int(int_abs(s₁)) + 3"))
		n := a.FixAs[Nat]("n")
		large := a.Assume()
		cutU := a.Have(
			"U lies below n, its weight being below n",
			"U ∈ fock_cut(n)",
			By(
				finU,
				At(FockCutWeight, U, n),
				a.Have(
					"U weighs at most 2n",
					"fock_weight(U) ≤ 2 * n",
					ByArith(large))))
		cutV := a.Have(
			"V lies below n, its weight being below n",
			"V ∈ fock_cut(n)",
			By(
				finV,
				At(FockCutWeight, V, n),
				a.Have(
					"V weighs at most 2n",
					"fock_weight(V) ≤ 2 * n",
					ByArith(large))))
		wick := GroupPremises(
			modes,
			minor,
			finI,
			finJ,
			cutU,
			cutV,
			a.Have(
				"the first weight bound",
				"&fock_weight(U) + &2 * &L + &2 * s₁ + &2 < &n",
				ByArith(large, size)),
			a.Have(
				"the second weight bound",
				"&fock_weight(U) + &2 * &L - &2 * s₁ < &n",
				ByArith(large, size)),
			a.Have(
				"the order bound with |I|",
				"Σ_{i∈I} i + Σ_{i∈J} i + card(I) ≤ L + 1",
				ByArith(exact)),
			a.Have(
				"the order bound with |J|",
				"Σ_{i∈I} i + Σ_{i∈J} i + card(J) ≤ L + 1",
				ByArith(exact, balanced)),
			At(fockWick, Y, P, I, J, U, V, s1, s1, L, n))
		a.Cases(a.Term("U = V"))
		a.When(
			"U = V: the minor",
			func(b *Argument, same Fact) {
				b.Show(
					"Wick's identity at the exact order",
					ByArith(same, cutU, cutV, balanced, exact, wick))
			})
		a.Otherwise(
			"U ≠ V: nothing",
			func(b *Argument, other Fact) {
				b.Show(
					"Wick's identity away from the diagonal",
					ByArith(other, cutU, cutV, wick))
			})
	}),
})}
