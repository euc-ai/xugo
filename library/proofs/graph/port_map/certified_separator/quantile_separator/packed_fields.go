package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PackedFields — fields F(0), …, F(c − 1), each below 2^w, packed as
// Σ_{j<c} 2^(wj)·F(j): the packing is below 2^(wc) and its w-bit field j is
// F(j). By induction on c: the packing of c + 1 fields puts F(c) above the
// packing of c, and a number z below 2^(wk) with R placed above it reads back z
// below field k and R from field k on — division by 2^(wk) leaves R, and below
// k the multiple of 2^(wk) is a multiple of 2^(wj) whose quotient is a multiple
// of 2^w.
var PackedFields = packedFieldsThm{family.Add(registry.ProofEntry{
	Name: "PackedFields",
	Key:  "prop_1bff41a81002595a",
	Build: family.Sections(Statement{
		Binders:    "∀w:num. ∀F:(num → num). ∀c:num.",
		Hypotheses: []string{"∀j:num. j < c ⇒ F(j) < 2 ^ w"},
		Conclusion: "«word»(c) < 2 ^ (w * c) ∧ (∀j:num. j < c ⇒ «entry»(«word»(c), j) = F(j))",
		Abbrev: Abbrev{
			{Name: "word", Text: "λc:num. sum({j:num | j < c}, λj:num. 2 ^ (w * j) * F(j))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		shifted := ctx.Lemma(Statement{
			Binders:    "∀w k j z R:num.",
			Hypotheses: []string{"z < 2 ^ (w * k)"},
			Conclusion: "rem(z + 2 ^ (w * k) * R, 2 ^ (w * k)) = z ∧ " +
				"«entry»(z + 2 ^ (w * k) * R, k + j) = «entry»(R, j) ∧ " +
				"(j < k ⇒ «entry»(z + 2 ^ (w * k) * R, j) = «entry»(z, j))",
		}, func(a *Argument, w, k, j, z, R *Expr[Nat], below Fact) {
			word := a.TermAs[Nat]("z + 2 ^ (w * k) * R")
			unit := a.TermAs[Nat]("2 ^ (w * k)")
			low := a.Have(
				"the remainder by 2^(wk) is z",
				"rem(z + 2 ^ (w * k) * R, 2 ^ (w * k)) = z",
				By(below, nat_div_mod.ModMultAdd, nat_div_mod.ModLessThan))
			quotient := a.Have(
				"the quotient by 2^(wk) is R",
				"div(z + 2 ^ (w * k) * R, 2 ^ (w * k)) = R",
				ByArith(below, nat_div_mod.DivUniq.At(word, unit, R, z)))
			power := a.TermAs[Nat]("2 ^ w")
			residue := a.Have(
				"2^(wk) is (2^w)^k",
				"2 ^ (w * k) = (2 ^ w) ^ k",
				By(nat_arith.PowPow.At(a.TermAs[Nat]("2"), w, k)))
			high := a.Have(
				"entry k + j is entry j of the quotient by 2^(wk), which is R",
				"«entry»(z + 2 ^ (w * k) * R, k + j) = «entry»(R, j)",
				ByArith(quotient, residue, nat_div_mod.DigitShift.At(power, k, word, j)))
			lower := a.Have(
				"below k an entry is an entry of the remainder by 2^(wk), which is z",
				"j < k ⇒ «entry»(z + 2 ^ (w * k) * R, j) = «entry»(z, j)",
				Derive(func(b *Argument) {
					smaller := b.Assume()
					b.Show(
						"reducing mod (2^w)^k keeps entry j",
						ByArith(smaller, low, residue, nat_div_mod.DigitMod.At(power, k, word, j)))
				}))
			a.Show(
				"the three readings",
				By(low, high, lower))
		})
		return ctx.Theorem(headline, func(a *Argument, w *Expr[Nat], F *Arrow[Nat, Nat]) {
			a.Induct("c")
			a.Base(
				"no fields pack to 0, which is below 2^0",
				Simp(Fwd(nat_sum.BelowClauses)),
				ByArith(nat_arith.MulZero))
			a.Step(
				"the packing of c + 1 fields is that of c with F(c) placed above it",
				func(b *Argument, previous Fact) {
					c := b.TermAs[Nat]("c")
					bounded := b.Assume()
					fields := b.Have(
						"the first c fields pack as claimed",
						"«word»(c) < 2 ^ (w * c) ∧ (∀j:num. j < c ⇒ «entry»(«word»(c), j) = F(j))",
						ByArith(bounded, previous))
					parts := b.Conjuncts(
						fields,
						"the packing of c is below 2^(wc)",
						"it reads back its fields")
					top := b.Have(
						"F(c) is below 2^w",
						"F(c) < 2 ^ w",
						ByArith(bounded.At(c)))
					shift := At(shifted, w, c, b.TermAs[Nat]("0"), b.TermAs[Nat]("«word»(c)"), F.Apply(c))
					b.Show(
						"the packing of c + 1 is the packing of c plus 2^(wc)·F(c)",
						Simp(Fwd(nat_sum.BelowClauses)),
						SplitConj(
							Case(
								"F(c)·2^(wc) + 2^(wc) is at most 2^(w(c + 1))",
								Derive(func(d *Argument) {
									power := d.Have(
										"2^(w(c + 1)) is 2^(wc)·2^w",
										"2 ^ (w * suc(c)) = 2 ^ (w * c) * 2 ^ w",
										Simp(Fwd(nat_arith.MulSuc), Fwd(nat_arith.PowAdd)),
										ByArith())
									scaled := d.Have(
										"F(c) + 1 ≤ 2^w, scaled by 2^(wc)",
										"2 ^ (w * c) * F(c) + 2 ^ (w * c) ≤ 2 ^ (w * c) * 2 ^ w",
										ByArith(
											top,
											nat_order.LessEqMulMono.At(
												d.TermAs[Nat]("2 ^ (w * c)"),
												d.TermAs[Nat]("F(c) + 1"),
												d.TermAs[Nat]("2 ^ w"))))
									d.Show(
										"the packing of c is below 2^(wc)",
										ByArith(parts[0], scaled, power))
								})),
							Case(
								"each field of c + 1 reads back",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									inRange := d.Assume()
									d.Cases(d.TermAs[Bool]("j < c"))
									d.When(
										"a field below c is a field of the packing of c",
										func(e *Argument, lower Fact) {
											e.Show(
												"PackedFieldsShift below c",
												By(lower, parts[1].At(j), At(shifted, w, c, j, e.TermAs[Nat]("«word»(c)"), F.Apply(c)), parts[0]))
										})
									d.Otherwise(
										"field c is F(c)",
										func(e *Argument, notLower Fact) {
											same := e.Have(
												"j is c",
												"j = c",
												ByArith(notLower, inRange))
											alone := e.Have(
												"F(c) is its own field 0",
												"«entry»(F(c), 0) = F(c)",
												ByArith(
													top,
													nat_div_mod.DigitZero.At(e.TermAs[Nat]("2 ^ w"), F.Apply(c)),
													nat_div_mod.ModLessThan.At(F.Apply(c), e.TermAs[Nat]("2 ^ w"))))
											e.Show(
												"PackedFieldsShift at c + 0",
												same.Rw(),
												By(parts[0], alone, shift, nat_arith.AddZero))
										})
								})),
						))
				})
		})
	}),
})}
