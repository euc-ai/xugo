// anticommutator.go — the matrices of the wedge with a generator and of the
// contraction with a dual generator in the binary basis: their entries, the
// degree a nonzero wedge entry raises, their columns, and their
// anticommutator.

package exterior_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CreateContractIn — the entries of the wedge and contraction matrices lie in
// the ring: each is a sign or 0.
var CreateContractIn = createContractInThm{family.Add(registry.ProofEntry{
	Name: "CreateContractIn",
	Key:  "prop_69ee52a5baaf1950",
	Build: family.Theorem(
		"∀R:comm_ring_on(A). ∀r i a b:num. "+
			"    exterior_create(R, r, i, a, b) ∈ R.carrier ∧ exterior_contract(R, r, i, a, b) ∈ R.carrier",
		func(arg *Argument, R comm_ring.CommRingFact[on.R], r, i, a, b *Expr[Nat]) {
			sign := comm_ring.AlternatingSignIn.Read(R)
			zero := comm_ring.ZeroIn.Read(R)
			arg.Do(SplitConj(
				Case(
					"a wedge entry is a sign on the rows the wedge reaches and 0 elsewhere",
					Derive(func(c *Argument) {
						c.Cases(c.Term(
							"i ∉ exterior_mask(r, b) ∧ exterior_mask(r, a) = insert(i, exterior_mask(r, b))"))
						c.When(
							"where the wedge reaches row a it is a sign",
							Simp(Fwd(CreateDef)),
							Cite(sign))
						c.Otherwise(
							"elsewhere it is 0",
							Simp(Fwd(CreateDef)),
							Cite(zero))
					})),
				Case(
					"and so is a contraction entry",
					Derive(func(c *Argument) {
						c.Cases(
							c.Term("i ∈ exterior_mask(r, b) ∧ exterior_mask(r, a) = delete(exterior_mask(r, b), i)"))
						c.When(
							"where the contraction reaches row a it is a sign",
							Simp(Fwd(ContractDef)),
							Cite(sign))
						c.Otherwise(
							"elsewhere it is 0",
							Simp(Fwd(ContractDef)),
							Cite(zero))
					}))))
		}),
})}

// CreateRaisesDegree — a nonzero entry of the wedge with a generator lies
// at a row of degree one more than its column: the entry at (a, b) is 0
// unless the digits of a are those of b with a digit i added that b lacks,
// and the finitely many digits of b gain one element.
var CreateRaisesDegree = createRaisesDegreeThm{family.Add(registry.ProofEntry{
	Name: "CreateRaisesDegree",
	Key:  "prop_895689c0b36b398",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀r i a b:num.",
		Hypotheses: []string{"exterior_create(R, r, i, a, b) ≠ R.zero"},
		Conclusion: "card(exterior_mask(r, a)) = card(exterior_mask(r, b)) + 1",
	}, func(arg *Argument, R *Expr[RingOps[A]], r, i, a, b *Expr[Nat], nonzero Fact) {
		arg.Show(
			"the entry is nonzero only where the digits of a are those of b with i, which b lacks, added",
			By(
				nonzero,
				CreateDef.At(R, r, i, a, b),
				MaskFinite.At(r, b),
				cardinality.InsertCountsOneMore.At(arg.TermAs[Set[Nat]]("exterior_mask(r, b)"), i),
				nat_arith.Add1.At(arg.TermAs[Nat]("card(exterior_mask(r, b))"))))
	}),
})}

// createColumn — a row vector times column b of the matrix of the wedge with
// i: the column has a single nonzero entry, at row b + 2ⁱ, the one number
// below 2ʳ whose digits are those of b with i added (MaskInsert,
// MaskInjective), and none when b already has the digit i.
var createColumn = createColumnThm{family.Add(registry.ProofEntry{
	Name: "createColumn",
	Key:  "prop_2de51a34908d69e7",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀r i b:num. ∀F:(num → A).",
		Hypotheses: []string{
			"i < r",
			"b < nat_pow(2, r)",
			"∀c:num. c < nat_pow(2, r) ⇒ F(c) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    {c:num | c < nat_pow(2, r)}, " +
			"    λc:num. F(c) * exterior_create(R, r, i, c, b)) = " +
			"COND(i ∉ exterior_mask(r, b), " +
			"    F(b + nat_pow(2, i)) * alternating_sign(exterior_below(r, b, i)), " +
			"    R.zero)",
	}, func(arg *Argument, R comm_ring.CommRingFact[on.R], r, i, b *Expr[Nat], F *Arrow[Nat, A],
		below, bounded, valuesIn Fact) {
		indices := arg.TermAs[Set[Nat]]("{c:num | c < nat_pow(2, r)}")
		summand := arg.TermAs[Fun[Nat, A]]("λc:num. F(c) * exterior_create(R, r, i, c, b)")
		finite := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, r)"))
		arg.Cases(arg.Term("i ∈ exterior_mask(r, b)"))
		arg.When(
			"when i is a digit of b, the wedge kills the column b",
			func(d *Argument, digit Fact) {
				vanish := d.Have(
					"every term is 0",
					"∀c:num. c < nat_pow(2, r) ⇒ F(c) * exterior_create(R, r, i, c, b) = R.zero",
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						row := e.Assume()
						e.Show(
							"the wedge entry is 0, as b already has the digit i",
							By(digit, row, valuesIn.At(c), CreateDef, comm_ring.MulRightZeroOn.Read(R).AsFact().At(F.Apply(c))))
					}))
				d.Show(
					"so the sum is 0",
					By(
						digit,
						vanish,
						finite,
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(indices, summand)))
			})
		arg.Otherwise(
			"when i is no digit of b, the column b has its one entry at row b + 2ⁱ",
			func(d *Argument, absent Fact) {
				column := d.TermAs[Nat]("b + nat_pow(2, i)")
				shifted := d.Have(
					"the digits of b + 2ⁱ are those of b with i added, and b + 2ⁱ < 2ʳ",
					"exterior_mask(r, b + nat_pow(2, i)) = insert(i, exterior_mask(r, b)) ∧ "+
						"b + nat_pow(2, i) < nat_pow(2, r)",
					By(below, absent, bounded, MaskInsert.At(r, b, i)))
				others := d.Have(
					"every other row of the column is 0",
					Statement{
						Binders:    "∀c:num.",
						Hypotheses: []string{"c < nat_pow(2, r)", "c ≠ b + nat_pow(2, i)"},
						Conclusion: "F(c) * exterior_create(R, r, i, c, b) = R.zero",
					},
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						other := e.Assume()
						differs := e.Have(
							"the digits of c are not those of b with i added",
							"exterior_mask(r, c) ≠ insert(i, exterior_mask(r, b))",
							By(other, shifted, MaskInjective.At(r, c, column)))
						e.Show(
							"so the wedge entry at row c is 0",
							Simp(Fwd(CreateDef), Fwd(differs)),
							By(other, valuesIn.At(c), comm_ring.MulRightZeroOn.Read(R).AsFact().At(F.Apply(c))))
					}))
				entry := d.Have(
					"the wedge entry at row b + 2ⁱ is the sign of the digits of b below i",
					"exterior_create(R, r, i, b + nat_pow(2, i), b) = alternating_sign(exterior_below(r, b, i))",
					By(below, absent, shifted, CreateDef))
				termsIn := d.Have(
					"every term lies in the ring",
					"∀c:num. c < nat_pow(2, r) ⇒ F(c) * exterior_create(R, r, i, c, b) ∈ R.carrier",
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						row := e.Assume()
						e.Show(
							"a ring element times a wedge entry",
							By(
								row,
								valuesIn.At(c),
								Read(CreateContractIn, R).At(r, i, c, b),
								comm_ring.MulIn.Read(R).AsFact().At(F.Apply(c),
									e.TermAs[A]("exterior_create(R, r, i, c, b)"))))
					}))
				d.Show(
					"so the sum is its one term at row b + 2ⁱ",
					By(
						absent,
						termsIn,
						others,
						shifted,
						entry,
						finite,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(indices, column, summand)))
			})
	}),
})}

// contractColumn — a row vector times column b of the matrix of the
// contraction with j: the column has a single nonzero entry, at row b − 2ʲ,
// the one number below 2ʳ whose digits are those of b without j (MaskDelete,
// MaskInjective), and none when j is no digit of b.
var contractColumn = contractColumnThm{family.Add(registry.ProofEntry{
	Name: "contractColumn",
	Key:  "prop_b85d158b7ce61dc8",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀r j b:num. ∀F:(num → A).",
		Hypotheses: []string{
			"b < nat_pow(2, r)",
			"∀c:num. c < nat_pow(2, r) ⇒ F(c) ∈ R.carrier",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    {c:num | c < nat_pow(2, r)}, " +
			"    λc:num. F(c) * exterior_contract(R, r, j, c, b)) = " +
			"COND(j ∈ exterior_mask(r, b), " +
			"    F(b - nat_pow(2, j)) * alternating_sign(exterior_below(r, b, j)), " +
			"    R.zero)",
	}, func(arg *Argument, R comm_ring.CommRingFact[on.R], r, j, b *Expr[Nat], F *Arrow[Nat, A],
		bounded, valuesIn Fact) {
		indices := arg.TermAs[Set[Nat]]("{c:num | c < nat_pow(2, r)}")
		summand := arg.TermAs[Fun[Nat, A]]("λc:num. F(c) * exterior_contract(R, r, j, c, b)")
		finite := num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, r)"))
		arg.Cases(arg.Term("j ∈ exterior_mask(r, b)"))
		arg.Otherwise(
			"when j is no digit of b, the contraction kills the column b",
			func(d *Argument, absent Fact) {
				vanish := d.Have(
					"every term is 0",
					"∀c:num. c < nat_pow(2, r) ⇒ F(c) * exterior_contract(R, r, j, c, b) = R.zero",
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						row := e.Assume()
						e.Show(
							"the contraction entry is 0, as b has no digit j",
							By(
								absent,
								row,
								valuesIn.At(c),
								ContractDef,
								comm_ring.MulRightZeroOn.Read(R).AsFact().At(F.Apply(c))))
					}))
				d.Show(
					"so the sum is 0",
					By(
						absent,
						vanish,
						finite,
						finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(indices, summand)))
			})
		arg.When(
			"when j is a digit of b, the column b has its one entry at row b − 2ʲ",
			func(d *Argument, digit Fact) {
				column := d.TermAs[Nat]("b - nat_pow(2, j)")
				removed := d.Have(
					"2ʲ ≤ b, and the digits of b − 2ʲ are those of b without j",
					"nat_pow(2, j) ≤ b ∧ exterior_mask(r, b - nat_pow(2, j)) = delete(exterior_mask(r, b), j)",
					By(digit, MaskDelete.At(r, b, j)))
				lower := d.Have(
					"b − 2ʲ lies below 2ʳ",
					"b - nat_pow(2, j) < nat_pow(2, r)",
					ByArith(bounded))
				others := d.Have(
					"every other row of the column is 0",
					Statement{
						Binders:    "∀c:num.",
						Hypotheses: []string{"c < nat_pow(2, r)", "c ≠ b - nat_pow(2, j)"},
						Conclusion: "F(c) * exterior_contract(R, r, j, c, b) = R.zero",
					},
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						other := e.Assume()
						differs := e.Have(
							"the digits of c are not those of b without j",
							"exterior_mask(r, c) ≠ delete(exterior_mask(r, b), j)",
							By(other, removed, lower, MaskInjective.At(r, c, column)))
						e.Show(
							"so the contraction entry at row c is 0",
							Simp(Fwd(ContractDef), Fwd(differs)),
							By(other, valuesIn.At(c), comm_ring.MulRightZeroOn.Read(R).AsFact().At(F.Apply(c))))
					}))
				entry := d.Have(
					"the contraction entry at row b − 2ʲ is the sign of the digits of b below j",
					"exterior_contract(R, r, j, b - nat_pow(2, j), b) = alternating_sign(exterior_below(r, b, j))",
					By(digit, removed, ContractDef))
				termsIn := d.Have(
					"every term lies in the ring",
					"∀c:num. c < nat_pow(2, r) ⇒ F(c) * exterior_contract(R, r, j, c, b) ∈ R.carrier",
					Derive(func(e *Argument) {
						c := e.FixAs[Nat]("c")
						row := e.Assume()
						e.Show(
							"a ring element times a contraction entry",
							By(
								row,
								valuesIn.At(c),
								Read(CreateContractIn, R).At(r, j, c, b),
								comm_ring.MulIn.Read(R).AsFact().At(F.Apply(c),
									e.TermAs[A]("exterior_contract(R, r, j, c, b)"))))
					}))
				d.Show(
					"so the sum is its one term at row b − 2ʲ",
					By(
						digit,
						termsIn,
						others,
						lower,
						entry,
						finite,
						finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)).At(indices, column, summand)))
			})
	}),
})}

// ExteriorAnticommutator — the canonical anticommutation relation of the
// exterior algebra over a commutative ring: contraction with the dual of
// generator j and wedge with generator i satisfy D_j L_i + L_i D_j = δ_ij I
// in the binary basis below 2ʳ. A column of either matrix has at most one
// nonzero entry, so the entry at (a, b) is the sum of two paths from b to a,
// through b + 2ⁱ (createColumn) and through b − 2ʲ (contractColumn). For
// i = j exactly one path exists, it returns to b, and its two signs are
// equal; for i ≠ j the two paths reach the same row, b with j swapped for i,
// and pass over digit counts of opposite parity (SignToggle).
var ExteriorAnticommutator = exteriorAnticommutatorThm{family.Add(registry.ProofEntry{
	Name: "ExteriorAnticommutator",
	Key:  "prop_ef541a51d329a71c",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀r i j a b:num.",
		Hypotheses: []string{
			"i < r",
			"j < r",
			"a < nat_pow(2, r)",
			"b < nat_pow(2, r)",
		},
		Conclusion: "module_sum(R.add, " +
			"    R.zero, " +
			"    {c:num | c < nat_pow(2, r)}, " +
			"    λc:num. " +
			"        exterior_contract(R, r, j, a, c) * exterior_create(R, r, i, c, b) + " +
			"        exterior_create(R, r, i, a, c) * exterior_contract(R, r, j, c, b)) = " +
			"COND(i = j ∧ a = b, R.one, R.zero)",
		Abbrev: Abbrev{
			{Name: "contractAfterWedge", Text: "module_sum(R.add, " +
				"    R.zero, " +
				"    {c:num | c < nat_pow(2, r)}, " +
				"    λc:num. exterior_contract(R, r, j, a, c) * exterior_create(R, r, i, c, b))"},
			{Name: "wedgeAfterContract", Text: "module_sum(R.add, " +
				"    R.zero, " +
				"    {c:num | c < nat_pow(2, r)}, " +
				"    λc:num. exterior_create(R, r, i, a, c) * exterior_contract(R, r, j, c, b))"},
		},
	}, func(arg *Argument, R comm_ring.CommRingFact[on.R], r, i, j, a, b *Expr[Nat],
		iBelow, jBelow, aBelow, bBelow Fact) {
		entries := Read(CreateContractIn, R)
		signs := comm_ring.AlternatingSignIn.Read(R)
		indices := arg.TermAs[Set[Nat]]("{c:num | c < nat_pow(2, r)}")
		termsIn := arg.Have(
			"both products lie in the ring",
			"∀c:num. "+
				"    exterior_contract(R, r, j, a, c) * exterior_create(R, r, i, c, b) ∈ R.carrier ∧ "+
				"    exterior_create(R, r, i, a, c) * exterior_contract(R, r, j, c, b) ∈ R.carrier",
			arg.ForEach(func(c *Expr[Nat]) Action {
				return By(
					entries.At(r, j, a, c),
					entries.At(r, i, c, b),
					entries.At(r, i, a, c),
					entries.At(r, j, c, b),
					comm_ring.MulIn.Read(R))
			}))
		split := arg.Have(
			"the entry of the anticommutator is the sum of the entries of the two products",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    {c:num | c < nat_pow(2, r)}, "+
				"    λc:num. "+
				"        exterior_contract(R, r, j, a, c) * exterior_create(R, r, i, c, b) + "+
				"        exterior_create(R, r, i, a, c) * exterior_contract(R, r, j, c, b)) = "+
				"«contractAfterWedge» + «wedgeAfterContract»",
			By(
				termsIn,
				num_segment.FiniteBelowStrict.At(arg.TermAs[Nat]("nat_pow(2, r)")),
				finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(R)).At(
					indices,
					arg.TermAs[Fun[Nat, A]](
						"λc:num. exterior_contract(R, r, j, a, c) * exterior_create(R, r, i, c, b)"),
					arg.TermAs[Fun[Nat, A]](
						"λc:num. exterior_create(R, r, i, a, c) * exterior_contract(R, r, j, c, b)"))))
		up := arg.Have(
			"wedge then contract: the one path goes up through b + 2ⁱ",
			"«contractAfterWedge» = "+
				"COND(i ∉ exterior_mask(r, b), "+
				"    exterior_contract(R, r, j, a, b + nat_pow(2, i)) * "+
				"    alternating_sign(exterior_below(r, b, i)), "+
				"    R.zero)",
			By(
				iBelow,
				bBelow,
				entries,
				Read(createColumn, R).At(
					r, i, b, arg.TermAs[Fun[Nat, A]]("λc:num. exterior_contract(R, r, j, a, c)"))))
		down := arg.Have(
			"contract then wedge: the one path goes down through b − 2ʲ",
			"«wedgeAfterContract» = "+
				"COND(j ∈ exterior_mask(r, b), "+
				"    exterior_create(R, r, i, a, b - nat_pow(2, j)) * alternating_sign(exterior_below(r, b, j)), "+
				"    R.zero)",
			By(
				bBelow,
				entries,
				Read(contractColumn, R).At(
					r, j, b, arg.TermAs[Fun[Nat, A]]("λc:num. exterior_create(R, r, i, a, c)"))))
		arg.Do(split.Rw(), up.Rw(), down.Rw())
		arg.Cases(arg.Term("i = j"))
		arg.When(
			"for one generator the path returns to b, its two signs equal",
			func(c *Argument, same Fact) {
				c.Do(same.RwRev())
				c.Cases(c.Term("i ∈ exterior_mask(r, b)"))
				c.When(
					"when b has the digit i, the path goes down to b − 2ⁱ and back up",
					func(d *Argument, digit Fact) {
						removed := d.Have(
							"2ⁱ ≤ b, and the digits of b − 2ⁱ are those of b without i",
							"nat_pow(2, i) ≤ b ∧ exterior_mask(r, b - nat_pow(2, i)) = delete(exterior_mask(r, b), i)",
							By(digit, MaskDelete.At(r, b, i)))
						restored := d.Have(
							"b − 2ⁱ lacks the digit i, and adding it back gives b",
							"i ∉ exterior_mask(r, b - nat_pow(2, i)) ∧ "+
								"exterior_mask(r, b) = insert(i, exterior_mask(r, b - nat_pow(2, i)))",
							BySets(removed, digit))
						count := d.TermAs[Nat]("exterior_below(r, b - nat_pow(2, i), i)")
						sameSign := d.Have(
							"b and b − 2ⁱ have the same digits below i",
							"exterior_below(r, b, i) = exterior_below(r, b - nat_pow(2, i), i)",
							ByArith(iBelow, removed, restored, SignToggle.At(r, d.TermAs[Nat]("b - nat_pow(2, i)"), i, i)))
						d.Cases(d.Term("a = b"))
						d.When(
							"at a = b the wedge returns the sign it was contracted with, which squares to one",
							func(e *Argument, equal Fact) {
								e.Do(equal.Rw())
								e.Show(
									"the two signs are one sign, squared",
									Simp(Fwd(CreateDef)),
									ByArith(R, sameSign, comm_ring.AlternatingSignSquare.Read(R).At(count), signs.At(count)))
							})
						d.Otherwise(
							"for a ≠ b the wedge does not reach row a from b − 2ⁱ",
							func(e *Argument, differ Fact) {
								mismatch := e.Have(
									"the digits of a are not those of b − 2ⁱ with i added",
									"exterior_mask(r, a) ≠ insert(i, exterior_mask(r, b - nat_pow(2, i)))",
									By(differ, aBelow, bBelow, restored, MaskInjective.At(r, a, b)))
								e.Show(
									"so the entry is 0",
									Simp(Fwd(CreateDef), Fwd(mismatch)),
									ByArith(R, signs.At(e.TermAs[Nat]("exterior_below(r, b, i)"))))
							})
					})
				c.Otherwise(
					"when b lacks the digit i, the path goes up to b + 2ⁱ and back down",
					func(d *Argument, absent Fact) {
						shifted := d.Have(
							"the digits of b + 2ⁱ are those of b with i added",
							"exterior_mask(r, b + nat_pow(2, i)) = insert(i, exterior_mask(r, b)) ∧ "+
								"b + nat_pow(2, i) < nat_pow(2, r)",
							By(iBelow, absent, bBelow, MaskInsert.At(r, b, i)))
						restored := d.Have(
							"b + 2ⁱ has the digit i, and removing it gives b",
							"i ∈ exterior_mask(r, b + nat_pow(2, i)) ∧ "+
								"exterior_mask(r, b) = delete(exterior_mask(r, b + nat_pow(2, i)), i)",
							BySets(absent, shifted))
						count := d.TermAs[Nat]("exterior_below(r, b, i)")
						sameSign := d.Have(
							"b and b + 2ⁱ have the same digits below i",
							"exterior_below(r, b + nat_pow(2, i), i) = exterior_below(r, b, i)",
							ByArith(absent, iBelow, SignToggle.At(r, b, i, i)))
						d.Cases(d.Term("a = b"))
						d.When(
							"at a = b the contraction returns the sign it was wedged with, which squares to one",
							func(e *Argument, equal Fact) {
								e.Do(equal.Rw())
								e.Show(
									"the two signs are one sign, squared",
									Simp(Fwd(ContractDef)),
									ByArith(R, sameSign, comm_ring.AlternatingSignSquare.Read(R).At(count), signs.At(count)))
							})
						d.Otherwise(
							"for a ≠ b the contraction does not reach row a from b + 2ⁱ",
							func(e *Argument, differ Fact) {
								mismatch := e.Have(
									"the digits of a are not those of b + 2ⁱ without i",
									"exterior_mask(r, a) ≠ delete(exterior_mask(r, b + nat_pow(2, i)), i)",
									By(differ, aBelow, bBelow, restored, MaskInjective.At(r, a, b)))
								e.Show(
									"so the entry is 0",
									Simp(Fwd(ContractDef), Fwd(mismatch)),
									ByArith(R, signs.At(count)))
							})
					})
			})
		arg.Otherwise(
			"for two generators the two paths from b to a cancel",
			func(c *Argument, distinct Fact) {
				c.Cases(c.Term("i ∈ exterior_mask(r, b)"))
				c.When(
					"when b has the digit i, the wedge kills b and, j ≠ i, b − 2ʲ too",
					func(d *Argument, digit Fact) {
						d.Cases(d.Term("j ∈ exterior_mask(r, b)"))
						d.When(
							"the path down through b − 2ʲ meets a column that still has the digit i",
							func(e *Argument, present Fact) {
								stays := e.Have(
									"i is still a digit of b − 2ʲ",
									"i ∈ exterior_mask(r, b - nat_pow(2, j))",
									BySets(distinct, digit, present, MaskDelete.At(r, b, j)))
								killed := e.Have(
									"so the wedge entry at (a, b − 2ʲ) is 0",
									"exterior_create(R, r, i, a, b - nat_pow(2, j)) = R.zero",
									By(stays, CreateDef))
								e.Show(
									"neither path survives",
									ByArith(R, distinct, digit, present, killed, signs.At(e.TermAs[Nat]("exterior_below(r, b, j)"))))
							})
						d.Otherwise(
							"with j no digit of b neither path exists",
							func(e *Argument, missing Fact) {
								e.Show(
									"both terms are 0",
									ByArith(R, distinct, digit, missing))
							})
					})
				c.Otherwise(
					"when b lacks the digit i, the path up goes through b + 2ⁱ",
					func(d *Argument, absent Fact) {
						shifted := d.Have(
							"the digits of b + 2ⁱ are those of b with i added",
							"exterior_mask(r, b + nat_pow(2, i)) = insert(i, exterior_mask(r, b)) ∧ "+
								"b + nat_pow(2, i) < nat_pow(2, r)",
							By(iBelow, absent, bBelow, MaskInsert.At(r, b, i)))
						d.Cases(d.Term("j ∈ exterior_mask(r, b)"))
						d.Otherwise(
							"with j no digit of b, the contraction kills b + 2ⁱ as well",
							func(e *Argument, missing Fact) {
								gone := e.Have(
									"j is no digit of b + 2ⁱ either",
									"j ∉ exterior_mask(r, b + nat_pow(2, i))",
									BySets(distinct, missing, shifted))
								killed := e.Have(
									"so the contraction entry at (a, b + 2ⁱ) is 0",
									"exterior_contract(R, r, j, a, b + nat_pow(2, i)) = R.zero",
									By(gone, ContractDef))
								e.Show(
									"neither path survives",
									ByArith(R, distinct, absent, missing, killed, signs.At(e.TermAs[Nat]("exterior_below(r, b, i)"))))
							})
						d.When(
							"with j a digit of b both paths exist, and they meet at b with j swapped for i",
							func(e *Argument, present Fact) {
								removed := e.Have(
									"2ʲ ≤ b, and the digits of b − 2ʲ are those of b without j",
									"nat_pow(2, j) ≤ b ∧ exterior_mask(r, b - nat_pow(2, j)) = delete(exterior_mask(r, b), j)",
									By(present, MaskDelete.At(r, b, j)))
								swapped := e.Have(
									"j is a digit of b + 2ⁱ, neither i nor j is one of b − 2ʲ, and b + 2ⁱ without j is b − 2ʲ with i",
									"j ∈ exterior_mask(r, b + nat_pow(2, i)) ∧ "+
										"j ∉ exterior_mask(r, b - nat_pow(2, j)) ∧ "+
										"i ∉ exterior_mask(r, b - nat_pow(2, j)) ∧ "+
										"delete(exterior_mask(r, b + nat_pow(2, i)), j) = insert(i, exterior_mask(r, b - nat_pow(2, j)))",
									BySets(distinct, absent, present, shifted, removed))
								e.Cases(e.Term("exterior_mask(r, a) = insert(i, exterior_mask(r, b - nat_pow(2, j)))"))
								e.When(
									"when a is b with j swapped for i, the two signs are opposite",
									func(f *Argument, row Fact) {
										viaUp := f.Have(
											"the contraction entry on the path up",
											"exterior_contract(R, r, j, a, b + nat_pow(2, i)) = "+
												"alternating_sign(exterior_below(r, b + nat_pow(2, i), j))",
											By(swapped, row, ContractDef))
										viaDown := f.Have(
											"the wedge entry on the path down",
											"exterior_create(R, r, i, a, b - nat_pow(2, j)) = "+
												"alternating_sign(exterior_below(r, b - nat_pow(2, j), i))",
											By(swapped, row, CreateDef))
										lower := f.Have(
											"removing j changes the digits of b below i by [j < i]",
											"exterior_below(r, b, i) = exterior_below(r, b - nat_pow(2, j), i) + COND(j < i, 1, 0)",
											ByArith(removed, jBelow, swapped, SignToggle.At(r, f.TermAs[Nat]("b - nat_pow(2, j)"), j, i)))
										parity := f.Have(
											"the path up passes one digit more than the path down, [i < j] + [j < i] being 1",
											"exterior_below(r, b + nat_pow(2, i), j) + exterior_below(r, b, i) = "+
												"exterior_below(r, b, j) + exterior_below(r, b - nat_pow(2, j), i) + 1",
											ByArith(distinct, absent, iBelow, lower, SignToggle.At(r, b, i, j)))
										belowI := f.TermAs[Nat]("exterior_below(r, b, i)")
										belowJ := f.TermAs[Nat]("exterior_below(r, b, j)")
										upBelowJ := f.TermAs[Nat]("exterior_below(r, b + nat_pow(2, i), j)")
										downBelowI := f.TermAs[Nat]("exterior_below(r, b - nat_pow(2, j), i)")
										f.Show(
											"so the path up and the path down carry opposite signs",
											ByArith(
												R,
												distinct,
												absent,
												present,
												viaUp,
												viaDown,
												parity,
												comm_ring.AlternatingSignAdd.Read(R).At(upBelowJ, belowI),
												comm_ring.AlternatingSignAdd.Read(R).At(belowJ, downBelowI),
												comm_ring.AlternatingSignSuc.Read(R).At(
													f.TermAs[Nat]("exterior_below(r, b, j) + exterior_below(r, b - nat_pow(2, j), i)")),
												signs))
									})
								e.Otherwise(
									"otherwise neither path reaches row a",
									func(f *Argument, mismatch Fact) {
										upKilled := f.Have(
											"the contraction entry on the path up is 0",
											"exterior_contract(R, r, j, a, b + nat_pow(2, i)) = R.zero",
											By(mismatch, swapped, ContractDef))
										downKilled := f.Have(
											"the wedge entry on the path down is 0",
											"exterior_create(R, r, i, a, b - nat_pow(2, j)) = R.zero",
											Simp(Fwd(CreateDef), Fwd(mismatch)),
											Basic())
										f.Show(
											"both terms are 0",
											ByArith(
												R,
												distinct,
												absent,
												present,
												upKilled,
												downKilled,
												signs.At(f.TermAs[Nat]("exterior_below(r, b, i)")),
												signs.At(f.TermAs[Nat]("exterior_below(r, b, j)"))))
									})
							})
					})
			})
	}),
})}
