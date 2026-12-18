package fock_space

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

var FockWeightDef = fockWeightDefThm{family.Define(registry.DefEntry{
	Name:  "FockWeightDef",
	Key:   "prop_7e2edc4a7f2f5739",
	Deps:  []registry.EntryLike{},
	Const: "fock_weight",
	Type:  "set(num) → num",
	Equations: []string{
		"∀I:set(num). fock_weight(I) = Σ_{i∈I} (2 * i + 1)",
	},
})}

var FockSignDef = fockSignDefThm{family.Define(registry.DefEntry{
	Name:  "FockSignDef",
	Key:   "prop_d557985c57e06a4c",
	Deps:  []registry.EntryLike{},
	Const: "fock_sign",
	Type:  "num → set(num) → int",
	Equations: []string{
		"∀i:num. ∀I:set(num). fock_sign(i, I) = (-int_of_num(1)) ^ card({j:num | j ∈ I ∧ j < i})",
	},
})}

var FockCutDef = fockCutDefThm{family.Define(registry.DefEntry{
	Name:  "FockCutDef",
	Key:   "prop_d855fc60c2f01faf",
	Deps:  []registry.EntryLike{},
	Const: "fock_cut",
	Type:  "num → set(set(num))",
	Equations: []string{
		"∀N:num. fock_cut(N) = {U:set(num) | finite(U) ∧ (∀i:num. i ∈ U ⇒ i < N)}",
	},
})}

// OccupationStatesDef — `occupation_states(x)`: the finite sets of occupied levels of
// energy at most x, each level i carrying i + 1/2. The closers read S ∈
// occupation_states(x) as the finiteness of S and the bound on its energy.
var OccupationStatesDef = occupationStatesDefThm{family.Define(registry.DefEntry{
	Name:  "OccupationStatesDef",
	Key:   "prop_fceab2de1c8b9cb6",
	Const: "occupation_states",
	Type:  "real → set(set(num))",
	Equations: []string{
		"∀x:real. occupation_states(x) = {S:set(num) | finite(S) ∧ Σ_{i∈S} (&i + &1 / &2) ≤ x}",
	},
	MembershipRead: true,
})}

var FockEvalDef = fockEvalDefThm{family.Define(registry.DefEntry{
	Name: "FockEvalDef",
	Key:  "prop_c4cb6f2be65223c0",
	Deps: []registry.EntryLike{
		FockWeightDef,
	},
	Const: "fock_eval",
	Type:  "(set(num) → int → set(num) → set(num) → int) → set(num) → set(num) → set(num) → int",
	Equations: []string{
		"∀Y:(set(num) → int → set(num) → set(num) → int). ∀I:set(num). ∀U:set(num). ∀V:set(num). " +
			"    fock_eval(Y, I, U, V) = " +
			"    Y(I, " +
			"        div(int_of_num(fock_weight(U)) - " +
			"            int_of_num(fock_weight(V)) - " +
			"            int_of_num(fock_weight(I)), " +
			"            int_of_num(2)), " +
			"        U, " +
			"        V)",
	},
})}

// FockProductDef — `fock_product(Y, n, A, x, S, B, y, T)`: the product of the mode
// coefficients Y(A, x, S, ·) and Y(B, y, ·, T), summed over the intermediate states below
// the cutoff n.
var FockProductDef = fockProductDefThm{family.Define(registry.DefEntry{
	Name:  "FockProductDef",
	Key:   "prop_134612848eb59bf0",
	Const: "fock_product",
	Type: "(set(num) → int → set(num) → set(num) → int) → " +
		"num → " +
		"set(num) → " +
		"int → " +
		"set(num) → " +
		"set(num) → " +
		"int → " +
		"set(num) → " +
		"int",
	Equations: []string{
		"∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀n:num. " +
			"∀A:set(num). " +
			"∀x:int. " +
			"∀S B:set(num). " +
			"∀y:int. " +
			"∀T:set(num). " +
			"    fock_product(Y, n, A, x, S, B, y, T) = Σ_{Z∈fock_cut(n)} Y(A, x, S, Z) * Y(B, y, Z, T)",
	},
	Deps: []registry.EntryLike{FockCutDef},
})}

// FockSupercommutatorDef — `fock_supercommutator(Y, n, A, B, x, y, S, T)`: the
// supercommutator of the mode coefficients of A and B between S and T below the cutoff n,
// the product in the order A, B less the product in the order B, A signed by the
// exchange of A with B.
var FockSupercommutatorDef = fockSupercommutatorDefThm{family.Define(registry.DefEntry{
	Name:  "FockSupercommutatorDef",
	Key:   "prop_87818706904881db",
	Const: "fock_supercommutator",
	Type: "(set(num) → int → set(num) → set(num) → int) → " +
		"num → " +
		"set(num) → " +
		"set(num) → " +
		"int → " +
		"int → " +
		"set(num) → " +
		"set(num) → " +
		"int",
	Equations: []string{
		"∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀n:num. " +
			"∀A B:set(num). " +
			"∀x y:int. " +
			"∀S T:set(num). " +
			"    fock_supercommutator(Y, n, A, B, x, y, S, T) = " +
			"    fock_product(Y, n, A, x, S, B, y, T) - " +
			"    (-int_of_num(1)) ^ (card(A) * card(B)) * fock_product(Y, n, B, y, S, A, x, T)",
	},
	Deps: []registry.EntryLike{FockProductDef},
})}

// FockWeightedSupercommutatorDef — `fock_weighted_supercommutator(Y, n, A, B, m, x, y, S,
// T)`: the binomially weighted supercommutator, the alternating sum over a ≤ m of C(m, a)
// times the supercommutator at the shifts a − x − (m + 1) of A and y − a of B.
var FockWeightedSupercommutatorDef = fockWeightedSupercommutatorDefThm{family.Define(registry.DefEntry{
	Name:  "FockWeightedSupercommutatorDef",
	Key:   "prop_ffce4b5b5335a11e",
	Const: "fock_weighted_supercommutator",
	Type: "(set(num) → int → set(num) → set(num) → int) → " +
		"num → " +
		"set(num) → " +
		"set(num) → " +
		"num → " +
		"int → " +
		"int → " +
		"set(num) → " +
		"set(num) → " +
		"int",
	Equations: []string{
		"∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"∀n:num. " +
			"∀A B:set(num). " +
			"∀m:num. " +
			"∀x y:int. " +
			"∀S T:set(num). " +
			"    fock_weighted_supercommutator(Y, n, A, B, m, x, y, S, T) = " +
			"    Σ_{a<m + 1} (-int_of_num(1)) ^ a * " +
			"    int_of_num(binomial(m, a)) * " +
			"    fock_supercommutator(Y, " +
			"        n, " +
			"        A, " +
			"        B, " +
			"        int_of_num(a) - x - int_of_num(m + 1), " +
			"        y - int_of_num(a), " +
			"        S, " +
			"        T)",
	},
	Deps: []registry.EntryLike{FockSupercommutatorDef},
})}

// FockModes — `fock_modes(Y)`: Y is a table of Fock mode coefficients Y(I, b, U, V),
// defined by recursion along the least mode of I. With no modes it is the identity at
// shift 0; otherwise it expands along the least mode j into the creations of j at the
// sites r of U and its contractions at the sites r of V.
var FockModes = fockModesThm{family.DefineStructure(registry.DefEntry{
	Name:  "FockModes",
	Key:   "prop_696bae5a9f6ddf1c",
	Const: "fock_modes",
	Type:  "(set(num) → int → set(num) → set(num) → int) → bool",
	Equations: []string{
		"∀Y:(set(num) → int → set(num) → set(num) → int). " +
			"    fock_modes(Y) ⇔ " +
			"    (∀b:int. ∀U V:set(num). " +
			"        Y(∅, b, U, V) = COND(b = int_of_num(0) ∧ U = V, int_of_num(1), int_of_num(0))) ∧ " +
			"    (∀I U V:set(num). ∀j:num. ∀b:int. " +
			"        finite(I) ∧ finite(U) ∧ finite(V) ∧ j ∈ I ∧ (∀i:num. i ∈ I ⇒ j ≤ i) ⇒ " +
			"        Y(I, b, U, V) = " +
			"        (Σ_{r∈U} int_of_num(binomial(r, j)) * " +
			"            fock_sign(r, U) * " +
			"            Y(I ∖ {j}, b - int_of_num(r) + int_of_num(j), U ∖ {r}, V)) + " +
			"        (-int_of_num(1)) ^ (card(I) - 1 + j) * " +
			"        (Σ_{r∈V} int_of_num(binomial(r + j, j)) * " +
			"            fock_sign(r, V) * " +
			"            Y(I ∖ {j}, b + int_of_num(r + 1 + j), U, V ∖ {r})))",
	},
	Deps: []registry.EntryLike{FockSignDef},
})}

// FockMinor — `fock_minor(X, D)`: D is the table of signed minors of the integer matrix X
// on finite sets of rows and columns, by the Laplace expansion along the least row. With
// no rows it is 1 on no columns and 0 on any other set; otherwise it is the alternating
// sum over the columns k of X at the least row and k times the minor with that row and
// column struck out. The binomial minors are the minors of the matrix C(i + k, i).
var FockMinor = fockMinorThm{family.DefineStructure(registry.DefEntry{
	Name:  "FockMinor",
	Key:   "prop_7675017451ba3d3c",
	Const: "fock_minor",
	Type:  "(num → num → int) → (set(num) → set(num) → int) → bool",
	Equations: []string{
		"∀X:(num → num → int). ∀D:(set(num) → set(num) → int). " +
			"    fock_minor(X, D) ⇔ " +
			"    (∀V:set(num). D(∅, V) = COND(V = ∅, int_of_num(1), int_of_num(0))) ∧ " +
			"    (∀U V:set(num). ∀u:num. " +
			"        finite(U) ∧ finite(V) ∧ u ∈ U ∧ (∀w:num. w ∈ U ⇒ u ≤ w) ⇒ " +
			"        D(U, V) = Σ_{k∈V} fock_sign(k, V) * X(u, k) * D(U ∖ {u}, V ∖ {k}))",
	},
	Deps: []registry.EntryLike{FockSignDef},
})}

// FockModesEmpty — with no modes a table of mode coefficients is the identity at shift 0.
var FockModesEmpty = fockModesEmptyThm{family.Add(registry.ProofEntry{
	Name: "FockModesEmpty",
	Key:  "prop_75b19d2287fb8502",
	Build: FockModes.Axiom(
		"∀b:int. ∀U V:set(num). " +
			"    Y(∅, b, U, V) = COND(b = int_of_num(0) ∧ U = V, int_of_num(1), int_of_num(0))"),
})}

// FockModesExpand — a mode coefficient expands along the least mode j: the creations of j
// at the sites of U and its contractions at the sites of V.
var FockModesExpand = fockModesExpandThm{family.Add(registry.ProofEntry{
	Name: "FockModesExpand",
	Key:  "prop_814eba50f4273433",
	Build: FockModes.Axiom(Statement{
		Binders: "∀I U V:set(num). ∀j:num. ∀b:int.",
		Hypotheses: []string{
			"finite(I)",
			"finite(U)",
			"finite(V)",
			"j ∈ I",
			"∀i:num. i ∈ I ⇒ j ≤ i",
		},
		Conclusion: "Y(I, b, U, V) = " +
			"(Σ_{r∈U} int_of_num(binomial(r, j)) * " +
			"    fock_sign(r, U) * " +
			"    Y(I ∖ {j}, b - int_of_num(r) + int_of_num(j), U ∖ {r}, V)) + " +
			"(-int_of_num(1)) ^ (card(I) - 1 + j) * " +
			"(Σ_{r∈V} int_of_num(binomial(r + j, j)) * " +
			"    fock_sign(r, V) * " +
			"    Y(I ∖ {j}, b + int_of_num(r + 1 + j), U, V ∖ {r}))",
	}),
})}

// FockMinorEmpty — with no rows a minor is 1 on no columns and 0 on any other set.
var FockMinorEmpty = fockMinorEmptyThm{family.Add(registry.ProofEntry{
	Name:  "FockMinorEmpty",
	Key:   "prop_33979ba65d353db4",
	Build: FockMinor.Axiom("∀V:set(num). D(∅, V) = COND(V = ∅, int_of_num(1), int_of_num(0))"),
})}

// FockMinorExpand — a minor expands along its least row u.
var FockMinorExpand = fockMinorExpandThm{family.Add(registry.ProofEntry{
	Name: "FockMinorExpand",
	Key:  "prop_5eefcc6785aefc19",
	Build: FockMinor.Axiom(Statement{
		Binders: "∀U V:set(num). ∀u:num.",
		Hypotheses: []string{
			"finite(U)",
			"finite(V)",
			"u ∈ U",
			"∀w:num. w ∈ U ⇒ u ≤ w",
		},
		Conclusion: "D(U, V) = Σ_{k∈V} fock_sign(k, V) * X(u, k) * D(U ∖ {u}, V ∖ {k})",
	}),
})}
