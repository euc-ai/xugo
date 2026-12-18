package strassen_preorder

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's
// derivations read, and the pair rows its multi-part payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// StrassenOpsData — the record `strassen_ops(A)`: `mk_strassen(c, add, mul,
// zero, one, le)` packs a semiring's carrier, its addition and
// multiplication, their identities and a preorder on it. Under a binder S
// of the type, `x + y` is `strassen_add(S)(x, y)`, `x * y` is
// `strassen_mul(S)(x, y)` and `x ≤ y` is `strassen_le(S)(x, y)`.
var StrassenOpsData = family.DefineData(registry.DataEntry{
	Name:   "StrassenOps",
	Type:   "strassen_ops",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "mk_strassen", Args: []string{"set(A)", "A → A → A", "A → A → A", "A", "A", "A → A → bool"}},
	},
	Fields: []registry.DataField{
		{Name: "StrassenCarrierDef", Const: "strassen_carrier", Field: "carrier"},
		{Name: "StrassenAddDef", Const: "strassen_add", Field: "add", Symbol: "+"},
		{Name: "StrassenMulDef", Const: "strassen_mul", Field: "mul", Symbol: "*"},
		{Name: "StrassenZeroDef", Const: "strassen_zero", Field: "zero"},
		{Name: "StrassenOneDef", Const: "strassen_one", Field: "one"},
		{Name: "StrassenLeDef", Const: "strassen_le", Field: "le", Symbol: "≤"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "StrassenOpsInduction",
		Recursion:      "StrassenOpsRecursion",
		Injective:      "MkStrassenInjective",
		Extensionality: "StrassenOpsEq",
	},
	Deps: recordRows,
})

// StrassenOrderOn — a Strassen preorder: S's carrier is a commutative
// monoid under the addition and under the multiplication, zero absorbs
// products, the multiplication distributes over the addition, and the
// preorder is reflexive and transitive, lies above the summands of a sum,
// is kept by adding and multiplying the same element, puts the unit below
// every nonzero element and every element below some number of copies of
// the unit, and compares copies of the unit exactly as their counts.
var StrassenOrderOn = strassenOrderOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "StrassenOrderOn",
	Key:     "prop_e52dce04213b0b3f",
	Const:   "strassen_order_on",
	Subject: "S",
	Type:    "strassen_ops(A) → bool",
	Equations: []string{
		"∀S:strassen_ops(A). " +
			"    strassen_order_on(S) ⇔ " +
			"    comm_monoid_on(S.carrier, S.add, S.zero) ∧ " +
			"    comm_monoid_on(S.carrier, S.mul, S.one) ∧ " +
			"    (∀x:A. " +
			"        x ∈ S.carrier ⇒ " +
			"        x * S.zero = S.zero ∧ " +
			"        x ≤ x ∧ " +
			"        (x ≠ S.zero ⇒ S.one ≤ x) ∧ " +
			"        (∃n:num. x ≤ monoid_pow(S.add, S.zero, S.one, n))) ∧ " +
			"    (∀x y t:A. " +
			"        x ∈ S.carrier ∧ y ∈ S.carrier ∧ t ∈ S.carrier ⇒ " +
			"        x * (y + t) = x * y + x * t ∧ " +
			"        x ≤ x + y ∧ " +
			"        (x ≤ y ∧ y ≤ t ⇒ x ≤ t) ∧ " +
			"        (x ≤ y ⇒ x + t ≤ y + t ∧ x * t ≤ y * t)) ∧ " +
			"    (∀i j:num. monoid_pow(S.add, S.zero, S.one, i) ≤ monoid_pow(S.add, S.zero, S.one, j) ⇔ i ≤ j)",
	},
	Deps: []registry.EntryLike{
		StrassenOpsData.Fields[0],
		StrassenOpsData.Fields[1],
		StrassenOpsData.Fields[2],
		StrassenOpsData.Fields[3],
		StrassenOpsData.Fields[4],
		StrassenOpsData.Fields[5],
	},
})}

// StrassenCharacterDef — a Strassen character of S: a real function
// vanishing at zero, one at the unit, nonnegative, additive, multiplicative
// and monotone for the preorder on the carrier.
var StrassenCharacterDef = strassenCharacterDefThm{family.Define(registry.DefEntry{
	Name:  "StrassenCharacterDef",
	Key:   "prop_423d6b315ca4c2d4",
	Const: "strassen_character",
	Type:  "strassen_ops(A) → (A → real) → bool",
	Equations: []string{
		"∀S:strassen_ops(A). ∀f:(A → real). " +
			"    strassen_character(S, f) ⇔ " +
			"    f(S.zero) = &0 ∧ " +
			"    f(S.one) = &1 ∧ " +
			"    (∀x y:A. " +
			"        x ∈ S.carrier ∧ y ∈ S.carrier ⇒ " +
			"        &0 ≤ f(x) ∧ f(x + y) = f(x) + f(y) ∧ f(x * y) = f(x) * f(y) ∧ (x ≤ y ⇒ f(x) ≤ f(y)))",
	},
	Deps: []registry.EntryLike{
		StrassenOpsData.Fields[0],
		StrassenOpsData.Fields[1],
		StrassenOpsData.Fields[2],
		StrassenOpsData.Fields[3],
		StrassenOpsData.Fields[4],
		StrassenOpsData.Fields[5],
	},
})}

// SubexpCopiesDef — the asymptotic order of S: x lies below y when, at
// every positive rate e and every large n, xⁿ lies below k copies of yⁿ
// for some positive k with log k ≤ e·n.
var SubexpCopiesDef = subexpCopiesDefThm{family.Define(registry.DefEntry{
	Name:  "SubexpCopiesDef",
	Key:   "prop_6214dff4707b6e01",
	Const: "subexp_copies",
	Type:  "strassen_ops(A) → A → A → bool",
	Equations: []string{
		"∀S:strassen_ops(A). ∀x y:A. " +
			"    subexp_copies(S, x, y) ⇔ " +
			"    ∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            ∃k:num. " +
			"                0 < k ∧ " +
			"                log(&k) ≤ e * &n ∧ " +
			"                monoid_pow(S.mul, S.one, x, n) ≤ " +
			"                monoid_pow(S.add, S.zero, S.one, k) * monoid_pow(S.mul, S.one, y, n)",
	},
	Deps: []registry.EntryLike{
		StrassenOpsData.Fields[1],
		StrassenOpsData.Fields[2],
		StrassenOpsData.Fields[3],
		StrassenOpsData.Fields[4],
		StrassenOpsData.Fields[5],
	},
})}

// StrassenAsymptoticDef — the asymptotic preorder of S as a record: S's
// carrier, operations and identities, with subexp_copies as the order.
var StrassenAsymptoticDef = strassenAsymptoticDefThm{family.Define(registry.DefEntry{
	Name:  "StrassenAsymptoticDef",
	Key:   "prop_f0e0ac3ffe5c49df",
	Const: "strassen_asymptotic",
	Type:  "strassen_ops(A) → strassen_ops(A)",
	Equations: []string{
		"∀S:strassen_ops(A). " +
			"    strassen_asymptotic(S) = " +
			"    mk_strassen(S.carrier, S.add, S.mul, S.zero, S.one, subexp_copies(S))",
	},
	Deps: []registry.EntryLike{
		StrassenOpsData.Fields[0],
		StrassenOpsData.Fields[1],
		StrassenOpsData.Fields[2],
		StrassenOpsData.Fields[3],
		StrassenOpsData.Fields[4],
		SubexpCopiesDef,
	},
})}

// StrassenStatesDef — the states of a preordered monoid for a relation r:
// the real functions vanishing at zero and off the carrier, nonnegative on
// the carrier, additive over its sums and monotone for r on it, each law
// cutting out one set.
var StrassenStatesDef = strassenStatesDefThm{family.Define(registry.DefEntry{
	Name:  "StrassenStatesDef",
	Key:   "prop_16a71abcbc96d300",
	Const: "strassen_states",
	Type:  "set(A) → (A → A → A) → A → (A → A → bool) → set(A → real)",
	Equations: []string{
		"∀M:set(A). ∀a:(A → A → A). ∀z:A. ∀r:(A → A → bool). " +
			"    strassen_states(M, a, z, r) = " +
			"    {f:(A → real) | f(z) = &0} ∩ " +
			"    {f:(A → real) | ∀x:A. x ∈ (𝕌 ∖ M) ⇒ f(x) = &0} ∩ " +
			"    {f:(A → real) | ∀x:A. x ∈ M ⇒ &0 ≤ f(x)} ∩ " +
			"    {f:(A → real) | " +
			"        ∀p:prod(A, A). " +
			"            p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ a(fst(p), snd(p)) ∈ M} ⇒ " +
			"            f(a(fst(p), snd(p))) = f(fst(p)) + f(snd(p))} ∩ " +
			"    {f:(A → real) | " +
			"        ∀p:prod(A, A). " +
			"            p ∈ {p:prod(A, A) | fst(p) ∈ M ∧ snd(p) ∈ M ∧ r(fst(p), snd(p))} ⇒ " +
			"            f(fst(p)) ≤ f(snd(p))}",
	},
})}
