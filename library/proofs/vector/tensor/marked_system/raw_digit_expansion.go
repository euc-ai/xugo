package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitExpansion gives the unique string of L residue digits of a batch
// vector. The remainder determines the next digit. Conversely, adding its
// lift back to the longer remainder recovers an expansion one digit shorter.
var BatchDigitExpansion = batchDigitExpansionThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitExpansion",
	Key:  "prop_b2f061577b61a745",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀R:set(complex). " +
			"∀v:(num → complex). " +
			"∀L:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"∀c:complex. c ∈ nf_integers(E).carrier ⇒ ∃!z:complex. «digit»(z) ∧ c - z ∈ P",
			"v ∈ batch_vectors(E, N)",
		},
		Conclusion: "∃d:(num → complex). " +
			"    «expands»(L, d) ∧ (∀e:(num → complex). «expands»(L, e) ⇒ «agree»(L, e, d))",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "terms", Text: "λd:(num → complex). λi j:num. «lift»(j, d(j), i)"},
			{Name: "sum", Text: "λk:num. λd:(num → complex). λi:num. " +
				"    module_sum(complex_add, &0, {j:num | j < k}, «terms»(d, i))"},
			{Name: "rest", Text: "λk:num. λd:(num → complex). λi:num. v(i) - «sum»(k, d, i)"},
			{Name: "ideal", Text: "λk:num. batch_digit_ideal(E, P, N, k)"},
			{Name: "digit", Text: "λz:complex. z ∈ R ∧ z ∈ nf_integers(E).carrier"},
			{Name: "prefix", Text: "λk:num. λd:(num → complex). ∀j:num. j < k ⇒ «digit»(d(j))"},
			{Name: "expands", Text: "λk:num. λd:(num → complex). «prefix»(k, d) ∧ «rest»(k, d) ∈ «ideal»(k)"},
			{Name: "agree", Text: "λk:num. λd e:(num → complex). ∀j:num. j < k ⇒ d(j) = e(j)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N *Expr[Nat],
			δ *Expr[Complex],
			R *Expr[Set[Complex]],
			v *Arrow[Nat, Complex],
			L *Expr[Nat],
			host, prime, width, integral, nonzero, order, residues, vector Fact,
		) {
			clauses := finite_sum.ModuleSumBelowClauses.Read(
				comm_ring.AddMonoidOn.Read(complex_field.CommRingOn))
			a.Induct(L)
			a.Base(
				"At length zero every sequence has the same empty prefix",
				func(b *Argument) {
					b.Take(v)
					empty := b.Have(
						"Each coordinate has an empty sum",
						"∀i:num. «sum»(0, v, i) = &0",
						Derive(func(a *Argument) {
							a.FixAs[Nat]("i")
							a.Show(
								"The initial value is zero",
								By(clauses.At(a.TermAs[Fun[Nat, Complex]]("«terms»(v, i)"))))
						}))
					unchanged := b.Have(
						"The entire vector remains",
						"«rest»(0, v) = v",
						Funext(),
						StripQuant(),
						ByArith(empty))
					b.Show(
						"The zeroth ideal contains every batch vector",
						ByArith(Normalized, host, vector, unchanged, BatchDigitIdealZero.At(E, P, N)))
				})
			a.Step(
				"Extend the unique prefix by the digit of its remainder",
				func(b *Argument, ih Fact) {
					_, expansion := b.UnpackAs[Fun[Nat, Complex]](ih, "d")
					prefix := b.Conjuncts(
						expansion,
						"The first L digits are integral representatives",
						"The remainder lies at level L",
						"Any other expansion has these first L digits")
					t := b.TermAs[Nat]("div(L, N)")
					s := b.TermAs[Nat]("rem(L, N)")
					position := b.Have(
						"Division locates the next digit within its block",
						"L = div(L, N) * N + rem(L, N) ∧ rem(L, N) < N",
						By(width, nat_div_mod.Division.At(L, N)))
					next := b.Have(
						"Exactly one digit moves the remainder to the next ideal",
						"∃!c:complex. «digit»(c) ∧ (λi:num. «rest»(L, d, i) - «lift»(L, c, i)) ∈ «ideal»(suc(L))",
						ByArith(
							host,
							prime,
							position,
							integral,
							nonzero,
							order,
							prefix[1],
							residues,
							BatchDigitUniqueLayer.At(E, P, N, t, s, L, δ, b.TermAs[Fun[Nat, Complex]]("«rest»(L, d)"), R)))
					_, only := b.UnpackAs[Complex](next, "c")
					addLast := b.Have(
						"The longer sum adds the lift of the last digit",
						"∀e:(num → complex). ∀i:num. «sum»(suc(L), e, i) = «sum»(L, e, i) + «lift»(L, e(L), i)",
						Derive(func(a *Argument) {
							a.FixAs[Fun[Nat, Complex]]("e")
							a.FixAs[Nat]("i")
							a.Show(
								"Split the sum at L in this coordinate",
								By(clauses.At(a.TermAs[Fun[Nat, Complex]]("«terms»(e, i)")), set_basic.InUniv.Inst[Complex]()))
						}))
					restrict := b.Have(
						"Every longer expansion begins with the prescribed prefix",
						"∀e:(num → complex). «expands»(suc(L), e) ⇒ «agree»(L, e, d)",
						Derive(func(a *Argument) {
							e := a.FixAs[Fun[Nat, Complex]]("e")
							longer := a.Assume()
							digits := a.Have(
								"Separate the final representative from the earlier ones",
								"«prefix»(L, e) ∧ «digit»(e(L))",
								ByArith(longer))
							lift := a.TermAs[Fun[Nat, Complex]]("«lift»(L, e(L))")
							last := a.Have(
								"The final lift already lies at level L",
								"«lift»(L, e(L)) ∈ «ideal»(L)",
								By(
									host,
									prime,
									position,
									integral,
									nonzero,
									order,
									digits,
									BatchDigitLift.At(E, P, N, t, s, L, δ, a.TermAs[Complex]("e(L)"))))
							rest := a.TermAs[Fun[Nat, Complex]]("«rest»(suc(L), e)")
							weakened := a.Have(
								"The longer remainder belongs to the smaller level as well",
								"«rest»(suc(L), e) ∈ «ideal»(L)",
								ByArith(longer, BatchDigitIdealAntitone.At(E, P, N, L, a.TermAs[Nat]("suc(L)"), rest)))
							restore := a.Have(
								"Add back the last lift to recover the shorter remainder",
								"∀i:num. «rest»(L, e, i) = «rest»(suc(L), e, i) + «lift»(L, e(L), i)",
								Derive(func(b *Argument) {
									i := b.FixAs[Nat]("i")
									b.Show(
										"Cancel the last term",
										ByArith(addLast.At(e, i)))
								}))
							shorter := a.Have(
								"The sum of the two vectors stays in the ideal",
								"«rest»(L, e) ∈ «ideal»(L)",
								By(host, restore, weakened, last, BatchDigitIdealAdditive.At(E, P, N, L, rest, lift)))
							a.Show(
								"Uniqueness at length L identifies the prefix",
								By(shorter, digits, prefix[2].At(e)))
						}))
					extend := b.Have(
						"Among extensions of the prefix the last digit is necessary and sufficient",
						"∀e:(num → complex). «agree»(L, e, d) ⇒ («expands»(suc(L), e) ⇔ c = e(L))",
						Derive(func(a *Argument) {
							e := a.FixAs[Fun[Nat, Complex]]("e")
							same := a.Assume()
							difference := a.Have(
								"The only change to the common remainder is the final lift",
								"∀i:num. «rest»(suc(L), e, i) = «rest»(L, d, i) - «lift»(L, e(L), i)",
								Derive(func(b *Argument) {
									i := b.FixAs[Nat]("i")
									terms := b.Have(
										"Equal digits give equal lifts throughout the prefix",
										"«agree»(L, «terms»(e, i), «terms»(d, i))",
										By(same))
									equal := b.Have(
										"The prefix sums therefore agree",
										"«sum»(L, e, i) = «sum»(L, d, i)",
										ByModuleSum(terms))
									b.Show(
										"Subtract the longer sum",
										ByArith(addLast.At(e, i), equal))
								}))
							valid := a.Have(
								"Only the final representative remains to be checked",
								"«prefix»(suc(L), e) ⇔ «digit»(e(L))",
								Simp(Fwd(nat_order.LessThanSucClause)),
								By(same, prefix[0]))
							a.Show(
								"Apply the unique digit criterion to the last entry",
								By(valid, difference, only.At(a.TermAs[Complex]("e(L)"))))
						}))
					f, update := b.LetAs[Fun[Nat, Complex]]("f", "λj:num. COND(j = L, c, d(j))")
					b.Take(f)
					appended := b.Have(
						"The update preserves the old digits and places c at L",
						"«agree»(L, f, d) ∧ c = f(L)",
						ByArith(update))
					b.Do(SplitConj(
						Case(
							"The updated sequence gives the desired expansion",
							By(appended, extend.At(f))),
						Case(
							"Every expansion agrees on the prefix and the new digit",
							Derive(func(a *Argument) {
								e := a.FixAs[Fun[Nat, Complex]]("e")
								other := a.Assume()
								forced := a.Have(
									"The prefix forces the same final representative",
									"«agree»(L, e, d) ∧ c = e(L)",
									By(other, restrict.At(e), extend.At(e)))
								a.Show(
									"The prefix and its last entry exhaust the longer range",
									Simp(Fwd(nat_order.LessThanSucClause)),
									By(appended, forced))
							}))))
				})
		}),
})}

// BatchDigitSynthesis forms a batch vector from any finite string of
// integral digits. Each new lift belongs to the zeroth ideal along with
// the partial sum, so the sum stays integral and zero outside the batch.
var BatchDigitSynthesis = batchDigitSynthesisThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitSynthesis",
	Key:  "prop_c2bb900716c923c2",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N:num. " +
			"∀δ:complex. " +
			"∀d:(num → complex). " +
			"∀L:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"N ≠ 0",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"∀j:num. j < L ⇒ d(j) ∈ nf_integers(E).carrier",
		},
		Conclusion: "«sum»(L, d) ∈ batch_vectors(E, N)",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λj:num. λz:complex. λi:num. " +
				"    COND(i = rem(j, N), z * monoid_pow(complex_mul, &1, δ, div(j, N)), &0)"},
			{Name: "terms", Text: "λd:(num → complex). λi j:num. «lift»(j, d(j), i)"},
			{Name: "sum", Text: "λk:num. λd:(num → complex). λi:num. " +
				"    module_sum(complex_add, &0, {j:num | j < k}, «terms»(d, i))"},
			{Name: "ideal", Text: "λk:num. batch_digit_ideal(E, P, N, k)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N *Expr[Nat],
			δ *Expr[Complex],
			d *Arrow[Nat, Complex],
			host, prime, width, integral, nonzero, order Fact,
		) {
			clauses := finite_sum.ModuleSumBelowClauses.Read(
				comm_ring.AddMonoidOn.Read(complex_field.CommRingOn))
			a.Induct("L")
			a.Base(
				"The empty sum is the zero vector",
				func(b *Argument) {
					b.Assume()
					empty := b.Have(
						"Every coordinate of the empty sum vanishes",
						"∀i:num. «sum»(0, d, i) = &0",
						Derive(func(a *Argument) {
							a.FixAs[Nat]("i")
							a.Show(
								"The fold starts at zero",
								By(clauses.At(a.TermAs[Fun[Nat, Complex]]("«terms»(d, i)"))))
						}))
					zero := b.Have(
						"Zero belongs to the integer ring",
						"complex_of_real(&0) ∈ nf_integers(E).carrier",
						By(
							Normalized,
							host,
							number_field_places.HostComplexArithmetic.At(E),
							number_field_places.IntegersCommRing.At(E),
							comm_ring.ZeroIn.At(b.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"))))
					b.Show(
						"All entries are integral and the tail vanishes",
						Simp(Fwd(BatchVectorsDef)),
						BySets(empty, zero))
				})
			a.Step(
				"Add the last digit in the zeroth ideal",
				func(b *Argument, ih Fact) {
					L := b.TermAs[Nat]("L")
					longer := b.Assume()
					digits := b.Have(
						"The prefix and the last digit are integral",
						"(∀j:num. j < L ⇒ d(j) ∈ nf_integers(E).carrier) ∧ d(L) ∈ nf_integers(E).carrier",
						ByArith(longer))
					zero := b.TermAs[Nat]("0")
					vectors := BatchDigitIdealZero.At(E, P, N)
					previous := b.Have(
						"The prefix sum lies in the zeroth ideal",
						"«sum»(L, d) ∈ «ideal»(0)",
						By(host, ih, digits, vectors))
					position := b.Have(
						"The quotient counts complete blocks and the remainder locates the slot",
						"L = div(L, N) * N + rem(L, N) ∧ rem(L, N) < N",
						By(width, nat_div_mod.Division.At(L, N)))
					lift := b.TermAs[Fun[Nat, Complex]]("«lift»(L, d(L))")
					last := b.Have(
						"The final lift has weight at least L",
						"«lift»(L, d(L)) ∈ «ideal»(L)",
						By(
							host,
							prime,
							position,
							integral,
							nonzero,
							order,
							digits,
							BatchDigitLift.At(
								E, P, N, b.TermAs[Nat]("div(L, N)"), b.TermAs[Nat]("rem(L, N)"), L, δ, d.Apply(L))))
					inside := b.Have(
						"Forgetting the weight bound places the lift in the zeroth ideal",
						"«lift»(L, d(L)) ∈ «ideal»(0)",
						ByArith(last, BatchDigitIdealAntitone.At(E, P, N, zero, L, lift)))
					add := b.Have(
						"Split the sum at its final term",
						"∀i:num. «sum»(suc(L), d, i) = «sum»(L, d, i) + «lift»(L, d(L), i)",
						Derive(func(a *Argument) {
							a.FixAs[Nat]("i")
							a.Show(
								"Append the lift in this coordinate",
								By(clauses.At(a.TermAs[Fun[Nat, Complex]]("«terms»(d, i)")), set_basic.InUniv.Inst[Complex]()))
						}))
					b.Show(
						"The zeroth ideal is closed under this sum",
						By(
							host,
							add,
							inside,
							previous,
							BatchDigitIdealAdditive.At(E, P, N, zero, b.TermAs[Fun[Nat, Complex]]("«sum»(L, d)"), lift),
							vectors))
				})
		}),
})}
