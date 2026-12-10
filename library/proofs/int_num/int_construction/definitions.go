// definitions.go — the chapter's definitional layer: what an integer
// IS, the type made of them, and every operation on it.
//
// An integer is a formal difference of naturals. The pair (a, b)
// stands for a − b, and two pairs stand for the same integer exactly
// when their cross-sums agree, a + d = c + b: that is nat_diff_eq, and
// `int` is the quotient of prod(num, num) by it, with int_of_diff —
// written ⁅p⁆, the class of the pair p — its class map.
//
// The ring operations and the two orders are defined AT CLASSES, by what
// they do to representatives: negation swaps the pair, addition and
// subtraction combine the components, multiplication multiplies out
// (a − b)(c − d), and the orders compare cross-sums. Each one's Respects
// is the arithmetic in ℕ showing that the answer does not depend on the
// representatives chosen — for the product, MulWellDef. The numerals are the differences n − 0, and
// everything else — the flipped orders, the absolute value, the sign,
// max and min — is defined in ℤ's own vocabulary, in the same shape ℝ
// defines its own.

package int_construction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

// NatDiffEqDef — two pairs of naturals stand for the same difference
// when their cross-sums agree.
var NatDiffEqDef = natDiffEqDefThm{family.Define(registry.DefEntry{
	Name:      "NatDiffEqDef",
	Key:       "prop_5c32af7af64b788",
	Const:     "nat_diff_eq",
	Type:      "prod(num, num) → prod(num, num) → bool",
	Equations: []string{"∀p q:prod(num, num). nat_diff_eq(p, q) ⇔ fst(p) + snd(q) = fst(q) + snd(p)"},
})}

// NatDiffEqEquivalence — agreeing cross-sums is an equivalence: each
// of the three laws, written out over the components, is a linear fact
// about naturals.
var NatDiffEqEquivalence = natDiffEqEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "NatDiffEqEquivalence",
	Key:  "prop_dca74bfaf5f13024",
	Build: family.Instance(equivalence.Equivalence, "equivalence(nat_diff_eq)",
		Case(
			"reflexive: a pair's cross-sums with itself are one sum",
			Unfold(equivalence.ReflexiveDef),
			Unfold(NatDiffEqDef)),
		Case(
			"symmetric: the cross-sum equation read the other way round",
			Unfold(equivalence.SymmetricDef),
			Unfold(NatDiffEqDef),
			ByArith()),
		Case(
			"transitive: adding the two cross-sum equations and cancelling the middle pair",
			Unfold(equivalence.TransitiveDef),
			Unfold(NatDiffEqDef),
			ByArith())),
})}

// IntDef — the type ℤ: the nat_diff_eq-classes, made a type, with
// `int_of_diff` the class map (⁅p⁆) and mk_int / dest_int the
// bijection underneath. Its seven facts (IntDef.Surjectivity, .Induct,
// .Sound, .Exact, .Eq, .ForallOnImage, .ExistsOnImage) are how every
// law of ℤ reaches its representatives.
var IntDef = family.DefineQuotient(registry.QuotientEntry{
	Name:        "Int",
	Type:        "int",
	Mk:          "int_of_diff",
	Abs:         "mk_int",
	Rep:         "dest_int",
	Relation:    "nat_diff_eq",
	Equivalence: NatDiffEqEquivalence,
	Deps:        []registry.EntryLike{NatDiffEqDef},
})

// atRepresentatives is the Respects of each operation below: the
// relation written out over the components, the components of the pairs
// the operation builds read off, and then the argument in ℕ. The two
// orders build no pair, and their Respects is the first and last step.
func atRepresentatives(argument Action) []Action {
	return []Action{
		Unfold(NatDiffEqDef),
		Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
		argument,
	}
}

// IntNegDef — the negative of a − b is b − a.
var IntNegDef = intNegDefThm{family.Define(registry.DefEntry{
	Name:      "IntNegDef",
	Key:       "prop_9ecb830eeab55feb",
	Const:     "int_neg",
	Type:      "int → int",
	Equations: []string{"∀p:prod(num, num). int_neg(⁅p⁆) = ⁅(snd(p), fst(p))⁆"},
	Respects:  atRepresentatives(ByArith()),
	Deps:      []registry.EntryLike{NatDiffEqDef, pairs.Fst, pairs.Snd},
})}

// IntAddDef — differences add componentwise.
var IntAddDef = intAddDefThm{family.Define(registry.DefEntry{
	Name:  "IntAddDef",
	Key:   "prop_c88fcb62f92c337b",
	Const: "int_add",
	Type:  "int → int → int",
	Equations: []string{
		"∀p q:prod(num, num). int_add(⁅p⁆, ⁅q⁆) = ⁅(fst(p) + fst(q), snd(p) + snd(q))⁆",
	},
	Respects: atRepresentatives(ByArith()),
	Deps:     []registry.EntryLike{NatDiffEqDef, pairs.Fst, pairs.Snd},
})}

// MulWellDef — the product of differences does not depend on the pairs
// chosen: if p, p′ agree in cross-sums and so do q, q′, the multiplied-out
// pairs agree too. It is the one respectfulness that is not linear: each
// cross-sum hypothesis is multiplied by the components of the other
// side's pair, and the four products, added and cancelled, are the
// claim.
var MulWellDef = mulWellDefThm{family.Add(registry.ProofEntry{
	Name: "MulWellDef",
	Key:  "prop_b62b789b6bf2cd49",
	Build: family.Theorem(Statement{
		Binders: "∀p₁ p₂ q₁ q₂:prod(num, num).",
		Hypotheses: []string{
			"nat_diff_eq(p₁, p₂)",
			"nat_diff_eq(q₁, q₂)",
		},
		Conclusion: "nat_diff_eq( " +
			"    (fst(p₁) * fst(q₁) + snd(p₁) * snd(q₁), fst(p₁) * snd(q₁) + snd(p₁) * fst(q₁)), " +
			"    (fst(p₂) * fst(q₂) + snd(p₂) * snd(q₂), fst(p₂) * snd(q₂) + snd(p₂) * fst(q₂)))",
	}, func(a *Argument, p1, p2, q1, q2 Term, pAgree, qAgree Fact) {
		pSums := a.Unfolded(pAgree, NatDiffEqDef)
		qSums := a.Unfolded(qAgree, NatDiffEqDef)
		a.Do(Unfold(NatDiffEqDef), Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)))
		a.Show(
			"the four products, added, are the claim",
			ByArith(
				a.Have(
					"p's agreement times fst(q₁)",
					"fst(q₁) * (fst(p₁) + snd(p₂)) = fst(q₁) * (fst(p₂) + snd(p₁))",
					By(pSums)),
				a.Have(
					"p's agreement times snd(q₁)",
					"snd(q₁) * (fst(p₁) + snd(p₂)) = snd(q₁) * (fst(p₂) + snd(p₁))",
					By(pSums)),
				a.Have(
					"q's agreement times fst(p₂)",
					"fst(p₂) * (fst(q₁) + snd(q₂)) = fst(p₂) * (fst(q₂) + snd(q₁))",
					By(qSums)),
				a.Have(
					"q's agreement times snd(p₂)",
					"snd(p₂) * (fst(q₁) + snd(q₂)) = snd(p₂) * (fst(q₂) + snd(q₁))",
					By(qSums))))
	}),
})}

// IntMulDef — (a − b)(c − d) multiplied out: ac + bd less ad + bc;
// MulWellDef is the respectfulness.
var IntMulDef = intMulDefThm{family.Define(registry.DefEntry{
	Name:  "IntMulDef",
	Key:   "prop_392a2bdb10e3e49",
	Const: "int_mul",
	Type:  "int → int → int",
	Equations: []string{
		"∀p q:prod(num, num). " +
			"    int_mul(⁅p⁆, ⁅q⁆) = ⁅(fst(p) * fst(q) + snd(p) * snd(q), fst(p) * snd(q) + snd(p) * fst(q))⁆",
	},
	Respects: []Action{Cite(MulWellDef)},
	Deps:     []registry.EntryLike{NatDiffEqDef, MulWellDef},
})}

// IntLeDef — a − b ≤ c − d when a + d ≤ c + b.
var IntLeDef = intLeDefThm{family.Define(registry.DefEntry{
	Name:  "IntLeDef",
	Key:   "prop_cb3804b2fc110ac9",
	Const: "int_le",
	Type:  "int → int → bool",
	Equations: []string{
		"∀p q:prod(num, num). int_le(⁅p⁆, ⁅q⁆) ⇔ fst(p) + snd(q) ≤ fst(q) + snd(p)",
	},
	Respects: []Action{Unfold(NatDiffEqDef), ByArith()},
	Deps:     []registry.EntryLike{NatDiffEqDef},
})}

// IntOfNumDef — a natural as an integer: the difference n − 0.
// Spelled by a stand-in because the DSL keeps `int_of_num` for its own
// integer-literal surface.
var IntOfNumDef = intOfNumDefThm{family.Define(registry.DefEntry{
	Name:      "IntOfNumDef",
	Key:       "prop_d4726f5d91fbfac3",
	Const:     "int_of_num",
	Spelled:   "intOfNum",
	Type:      "num → int",
	Equations: []string{"∀n:num. intOfNum(n) = ⁅(n, 0)⁆"},
})}

// NumOfIntDef — and back: the natural this integer is the image of,
// chosen. It says nothing about a negative integer, which is why every
// law about it carries a nonnegativity hypothesis.
var NumOfIntDef = numOfIntDefThm{family.Define(registry.DefEntry{
	Name:      "NumOfIntDef",
	Key:       "prop_1777922cbdaa03b4",
	Const:     "num_of_int",
	Type:      "int → num",
	Equations: []string{"∀x:int. num_of_int(x) = εn:num. n = x"},
	Deps:      []registry.EntryLike{IntOfNumDef},
})}

// IntLtDef — a − b < c − d when a + d < c + b.
var IntLtDef = intLtDefThm{family.Define(registry.DefEntry{
	Name:  "IntLtDef",
	Key:   "prop_f40e81f566ee7cc6",
	Const: "int_lt",
	Type:  "int → int → bool",
	Equations: []string{
		"∀p q:prod(num, num). int_lt(⁅p⁆, ⁅q⁆) ⇔ fst(p) + snd(q) < fst(q) + snd(p)",
	},
	Respects: []Action{Unfold(NatDiffEqDef), ByArith()},
	Deps:     []registry.EntryLike{NatDiffEqDef},
})}

// The flipped orders are the order read backwards.

var IntGeDef = intGeDefThm{family.Define(registry.DefEntry{
	Name:      "IntGeDef",
	Key:       "prop_8c7b3b1fffdbf754",
	Const:     "int_ge",
	Type:      "int → int → bool",
	Equations: []string{"∀x y:int. int_ge(x, y) ⇔ y ≤ x"},
	Deps:      []registry.EntryLike{IntLeDef},
})}

var IntGtDef = intGtDefThm{family.Define(registry.DefEntry{
	Name:      "IntGtDef",
	Key:       "prop_d6e853921662c36d",
	Const:     "int_gt",
	Type:      "int → int → bool",
	Equations: []string{"∀x y:int. int_gt(x, y) ⇔ y < x"},
	Deps:      []registry.EntryLike{IntLtDef},
})}

// IntSubDef — differences subtract crosswise: (a − b) − (c − d) is
// (a + d) − (b + c).
var IntSubDef = intSubDefThm{family.Define(registry.DefEntry{
	Name:  "IntSubDef",
	Key:   "prop_6dc9dd2c7da4061a",
	Const: "int_sub",
	Type:  "int → int → int",
	Equations: []string{
		"∀p q:prod(num, num). int_sub(⁅p⁆, ⁅q⁆) = ⁅(fst(p) + snd(q), snd(p) + fst(q))⁆",
	},
	Respects: atRepresentatives(ByArith()),
	Deps:     []registry.EntryLike{NatDiffEqDef, pairs.Fst, pairs.Snd},
})}

// The absolute value, the sign, max and min, in ℤ's own vocabulary.

var IntAbsDef = intAbsDefThm{family.Define(registry.DefEntry{
	Name:      "IntAbsDef",
	Key:       "prop_2c8bf2ad4e7654e5",
	Const:     "int_abs",
	Type:      "int → int",
	Notation:  "|x|",
	Overload:  "abs",
	Equations: []string{"∀x:int. int_abs(x) = COND(&0 ≤ x, x, -x)"},
	Deps:      []registry.EntryLike{IntLeDef, IntNegDef, IntOfNumDef},
})}

var IntSgnDef = intSgnDefThm{family.Define(registry.DefEntry{
	Name:      "IntSgnDef",
	Key:       "prop_9cc2fb23f486f9f3",
	Const:     "int_sgn",
	Type:      "int → int",
	Overload:  "sgn",
	Equations: []string{"∀x:int. int_sgn(x) = COND(&0 < x, &1, COND(x < &0, -&1, &0))"},
	Deps:      []registry.EntryLike{IntLtDef, IntNegDef, IntOfNumDef},
})}

var IntMaxDef = intMaxDefThm{family.Define(registry.DefEntry{
	Name:      "IntMaxDef",
	Key:       "prop_2dc3b3396d421674",
	Const:     "int_max",
	Type:      "int → int → int",
	Overload:  "max",
	Equations: []string{"∀x y:int. int_max(x, y) = COND(x ≤ y, y, x)"},
	Deps:      []registry.EntryLike{IntLeDef},
})}

var IntMinDef = intMinDefThm{family.Define(registry.DefEntry{
	Name:      "IntMinDef",
	Key:       "prop_9de734d897f2e1aa",
	Const:     "int_min",
	Type:      "int → int → int",
	Overload:  "min",
	Equations: []string{"∀x y:int. int_min(x, y) = COND(x ≤ y, x, y)"},
	Deps:      []registry.EntryLike{IntLeDef},
})}
