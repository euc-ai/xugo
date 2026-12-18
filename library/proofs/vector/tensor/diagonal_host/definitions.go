package diagonal_host

import (
	"github.com/euc-ai/xugo/library/registry"
)

var CableFlipDef = cableFlipDefThm{family.Define(registry.DefEntry{
	Name:  "CableFlipDef",
	Key:   "prop_de0679a379b73b39",
	Deps:  []registry.EntryLike{},
	Const: "cable_flip",
	Type:  "num → num → num → num",
	Equations: []string{
		"∀b:num. ∀i:num. ∀x:num. cable_flip(b, i, x) = word_xor(x, COND(i < b, 2 ^ i, 0))",
	},
})}

var CableStageDef = cableStageDefThm{family.Define(registry.DefEntry{
	Name: "CableStageDef",
	Key:  "prop_ec6d77c9cd9d16aa",
	Deps: []registry.EntryLike{
		CableFlipDef,
	},
	Const: "cable_stage",
	Type:  "num → num → (num → bool) → (num → num) → num → num",
	Equations: []string{
		"∀b:num. ∀i:num. ∀s:(num → bool). ∀x:(num → num). ∀j:num. " +
			"    cable_stage(b, i, s, x, j) = " +
			"    COND(s(j), min(x(j), x(cable_flip(b, i, j))), max(x(j), x(cable_flip(b, i, j))))",
	},
})}

// CableVoteDef — the vote of a comparator stage on a 0–1 signal q: the address j keeps
// the conjunction of its value and its partner's when s(j) assigns it the minimum, and the
// disjunction otherwise. It is the shadow of cable_stage on every threshold set.
var CableVoteDef = cableVoteDefThm{family.Define(registry.DefEntry{
	Name: "CableVoteDef",
	Key:  "prop_301703e3039343f6",
	Deps: []registry.EntryLike{
		CableFlipDef,
	},
	Const: "cable_vote",
	Type:  "num → num → (num → bool) → (num → bool) → num → bool",
	Equations: []string{
		"∀b i:num. ∀s q:(num → bool). ∀j:num. " +
			"    cable_vote(b, i, s, q, j) ⇔ " +
			"    COND(s(j), q(j) ∧ q(cable_flip(b, i, j)), q(j) ∨ q(cable_flip(b, i, j)))",
	},
})}

// BitonicDef — a 0–1 signal q is bitonic below n when its set of ones, or its set of
// zeros, is an interval [a, e) of the addresses below n.
var BitonicDef = bitonicDefThm{family.Define(registry.DefEntry{
	Name:  "BitonicDef",
	Key:   "prop_455a9225f428d698",
	Const: "bitonic",
	Type:  "num → (num → bool) → bool",
	Equations: []string{
		"∀n:num. ∀q:(num → bool). " +
			"    bitonic(n, q) ⇔ " +
			"    (∃a e:num. ∀i:num. i < n ⇒ (q(i) ⇔ a ≤ i ∧ i < e)) ∨ " +
			"    (∃a e:num. ∀i:num. i < n ⇒ (q(i) ⇔ ¬(a ≤ i ∧ i < e)))",
	},
})}

// CableSortedDef — a 0–1 signal q is sorted below n when its ones below n are upward
// closed: a one at i is a one at every later address below n.
var CableSortedDef = cableSortedDefThm{family.Define(registry.DefEntry{
	Name:  "CableSortedDef",
	Key:   "prop_4bb294515f07a577",
	Const: "cable_sorted",
	Type:  "num → (num → bool) → bool",
	Equations: []string{
		"∀n:num. ∀q:(num → bool). cable_sorted(n, q) ⇔ ∀i j:num. i ≤ j ∧ j < n ∧ q(i) ⇒ q(j)",
	},
})}

// CableAscendingDef — the first n comparator stages on k-bit addresses, stage t along
// the cable w(t) with directions s(t), are ascending: each address takes the minimum of
// its pair exactly when it is the lower address of the pair.
var CableAscendingDef = cableAscendingDefThm{family.Define(registry.DefEntry{
	Name: "CableAscendingDef",
	Key:  "prop_d4ffd298f56bd7c3",
	Deps: []registry.EntryLike{
		CableFlipDef,
	},
	Const: "cable_ascending",
	Type:  "num → num → (num → num) → (num → num → bool) → bool",
	Equations: []string{
		"∀k n:num. ∀w:(num → num). ∀s:(num → num → bool). " +
			"    cable_ascending(k, n, w, s) ⇔ " +
			"    ∀t j:num. t < n ∧ j < 2 ^ k ⇒ (s(t, j) ⇔ j < cable_flip(k, w(t), j))",
	},
})}

// CableVoteRunDef — the 0–1 signals p(0), p(1), … run the first n comparator stages on
// k-bit addresses: p(t + 1) is the vote of stage t, along the cable w(t) with directions
// s(t), on p(t).
var CableVoteRunDef = cableVoteRunDefThm{family.Define(registry.DefEntry{
	Name: "CableVoteRunDef",
	Key:  "prop_255cc527fe091b5d",
	Deps: []registry.EntryLike{
		CableVoteDef,
	},
	Const: "cable_vote_run",
	Type:  "num → num → (num → num) → (num → num → bool) → (num → num → bool) → bool",
	Equations: []string{
		"∀k n:num. ∀w:(num → num). ∀s p:(num → num → bool). " +
			"    cable_vote_run(k, n, w, s, p) ⇔ " +
			"    ∀t j:num. t < n ∧ j < 2 ^ k ⇒ (p(t + 1, j) ⇔ cable_vote(k, w(t), s(t), p(t), j))",
	},
})}

var DiagSignalDef = diagSignalDefThm{family.Define(registry.DefEntry{
	Name:  "DiagSignalDef",
	Key:   "prop_ff24481bee6ba9cd",
	Deps:  []registry.EntryLike{},
	Const: "diag_signal",
	Type:  "num → num → (num → bool) → (num → bool) → bool",
	Equations: []string{
		"∀w:num. ∀k:num. ∀X:set(num). ∀f:(num → bool). " +
			"    diag_signal(w, k, X, f) ⇔ " +
			"    ∃s:(num → num → bool). ∃A:(num → set(num → bool)). " +
			"        (∀i:num. " +
			"            i < k ⇒ " +
			"            finite(A(i)) ∧ " +
			"            card(A(i)) ≤ max(4, w) ∧ " +
			"            (∀a:set(num). a ∈ A(i) ⇒ (∃j:num. j < i ∧ a = s(j)) ∨ (∃j:num. a = word_bit(j))) ∧ " +
			"            (∀x y:num. " +
			"                x ∈ X ∧ y ∈ X ∧ (∀a:(num → bool). a ∈ A(i) ⇒ (a(x) ⇔ a(y))) ⇒ " +
			"                (s(i, x) ⇔ s(i, y)))) ∧ " +
			"        (∀x:num. x ∈ X ⇒ (s(k - 1, x) ⇔ f(x)))",
	},
})}

var DiagDigitsDef = diagDigitsDefThm{family.Define(registry.DefEntry{
	Name: "DiagDigitsDef",
	Key:  "prop_a765575aa6e10a45",
	Deps: []registry.EntryLike{
		DiagSignalDef,
	},
	Const: "diag_digits",
	Type:  "num → num → (num → bool) → (num → int) → bool",
	Equations: []string{
		"∀w:num. ∀k:num. ∀X:(num → bool). ∀f:(num → int). " +
			"    diag_digits(w, k, X, f) ⇔ " +
			"    ∀j:num. diag_signal(w, k, X, λx:num. word_bit(j, word_of_int(j + 1, f(x))))",
	},
})}

var DiagAlphabetDef = diagAlphabetDefThm{family.Define(registry.DefEntry{
	Name: "DiagAlphabetDef",
	Key:  "prop_2120d4892f908a45",
	Deps: []registry.EntryLike{
		DiagSignalDef,
	},
	Const: "diag_alphabet",
	Type:  "num → num → (num → bool) → bool",
	Equations: []string{
		"∀w:num. ∀k:num. ∀X:set(num). " +
			"    diag_alphabet(w, k, X) ⇔ X ⊆ {i:num | i < 2 ^ k} ∧ diag_signal(w, k, {i:num | i < 2 ^ k}, X)",
	},
})}

var DiagEmitsDef = diagEmitsDefThm{family.Define(registry.DefEntry{
	Name: "DiagEmitsDef",
	Key:  "prop_d00df306b3c33fa7",
	Deps: []registry.EntryLike{
		DiagDigitsDef,
		DiagSignalDef,
	},
	Const: "diag_emits",
	Type:  "num → num → (num → bool) → (num → bool) → (num → num → int) → bool",
	Equations: []string{
		"∀w:num. ∀k:num. ∀X:set(num). ∀C:set(num). ∀c:(num → num → int). " +
			"    diag_emits(w, k, X, C, c) ⇔ " +
			"    ∃m:num. ∃u:(num → num → num). ∃v:(num → num → int). " +
			"        m ≤ k ∧ " +
			"        (∀i:num. " +
			"            i < m ⇒ " +
			"            diag_digits(w, k, X, v(i)) ∧ " +
			"            (∀j:num. diag_signal(w, k, X, λx:num. word_bit(j, u(i, x)))) ∧ " +
			"            (∀x:num. x ∈ X ⇒ u(i, x) ∈ C ∧ |v(i, x)| ≤ int_of_num(2 ^ k))) ∧ " +
			"        (∀x y:num. " +
			"            x ∈ X ∧ y ∈ C ⇒ c(x, y) = int_sum({i:num | i < m ∧ u(i, x) = y}, λi:num. v(i, x)))",
	},
})}

var DiagConfigDef = diagConfigDefThm{family.Define(registry.DefEntry{
	Name:  "DiagConfigDef",
	Key:   "prop_b584bc704b53b9d7",
	Deps:  []registry.EntryLike{},
	Const: "diag_config",
	Type: "num → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀N:num. " +
			"∀R:set(num). " +
			"∀C:set(num). " +
			"∀l:(num → bool). " +
			"∀c:(num → num → int). " +
			"∀d:(num → num → int). " +
			"∀e:(num → int). " +
			"∀g:(num → int). " +
			"∀a:num. " +
			"∀x:num. " +
			"∀m:(num → num). " +
			"    diag_config(N, R, C, l, c, d, e, g, a, x, m) ⇔ " +
			"    m ∈ indexed_functions(R, λi:num. 0, λi:num. {j:num | j ≤ a}) ∧ " +
			"    nat_sum(R, m) ≤ a ∧ " +
			"    -int_of_num(N ^ 2) ≤ int_sum(R, λi:num. int_of_num(m(i)) * e(i)) ∧ " +
			"    int_sum(R, λi:num. int_of_num(m(i)) * e(i)) ≤ int_of_num(0) ∧ " +
			"    (∀u:num. " +
			"        u ∈ C ⇒ " +
			"        int_sum(R, λi:num. int_of_num(m(i)) * c(i, u)) + " +
			"        int_sum({p:num | p < N}, λp:num. d(2 * p + bit_value(word_bit(p, x)), u)) ≤ " +
			"        int_of_num(bit_value(l(u)))) ∧ " +
			"    (∀i:num. i ∈ R ⇒ |g(i)| ≤ int_of_num(1))",
	},
})}

var DiagRowValueDef = diagRowValueDefThm{family.Define(registry.DefEntry{
	Name: "DiagRowValueDef",
	Key:  "prop_ee7bbc85a25ed55c",
	Deps: []registry.EntryLike{
		DiagConfigDef,
	},
	Const: "diag_row_value",
	Type: "num → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"num → " +
		"num → " +
		"real",
	Equations: []string{
		"∀N:num. " +
			"∀R:(num → bool). " +
			"∀C:(num → bool). " +
			"∀l:(num → bool). " +
			"∀c:(num → num → int). " +
			"∀d:(num → num → int). " +
			"∀e:(num → int). " +
			"∀g:(num → int). " +
			"∀a:num. " +
			"∀x:num. " +
			"    diag_row_value(N, R, C, l, c, d, e, g, a, x) = " +
			"    real_sum({m:num → num | diag_config(N, R, C, l, c, d, e, g, a, x, m)}, " +
			"        λm:(num → num). " +
			"            real_zpow(real_of_num(2), int_sum(R, λi:num. int_of_num(m(i)) * e(i))) * " +
			"            real_of_int(int_product(R, λi:num. g(i) ^ m(i))))",
	},
})}

var DiagRowSpeedDef = diagRowSpeedDefThm{family.Define(registry.DefEntry{
	Name: "DiagRowSpeedDef",
	Key:  "prop_ebf2e3772ec7b083",
	Deps: []registry.EntryLike{
		DiagAlphabetDef,
		DiagDigitsDef,
		DiagEmitsDef,
		DiagSignalDef,
	},
	Const: "diag_row_speed",
	Type: "num → " +
		"num → " +
		"num → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀N:num. " +
			"∀w:num. " +
			"∀k:num. " +
			"∀R:set(num). " +
			"∀C:set(num). " +
			"∀l:(num → bool). " +
			"∀c:(num → num → int). " +
			"∀d:(num → num → int). " +
			"∀e:(num → int). " +
			"∀g:(num → int). " +
			"∀p:(num → num). " +
			"    diag_row_speed(N, w, k, R, C, l, c, d, e, g, p) ⇔ " +
			"    diag_alphabet(w, k, R) ∧ " +
			"    diag_alphabet(w, k, C) ∧ " +
			"    C ≠ ∅ ∧ " +
			"    diag_alphabet(w, k, image(p, R)) ∧ " +
			"    (∀j:num. diag_signal(w, k, R, λx:num. word_bit(j, p(x)))) ∧ " +
			"    diag_signal(w, k, C, l) ∧ " +
			"    diag_digits(w, k, R, g) ∧ " +
			"    diag_digits(w, k, R, e) ∧ " +
			"    diag_emits(w, k, R, C, c) ∧ " +
			"    diag_emits(w, k, {i:num | i < 2 * N}, C, d) ∧ " +
			"    (∀i:num. i ∈ R ⇒ |e(i)| ≤ int_of_num(2 ^ k) ∧ |g(i)| ≤ int_of_num(1))",
	},
})}

var DiagSparseRowsDef = diagSparseRowsDefThm{family.Define(registry.DefEntry{
	Name: "DiagSparseRowsDef",
	Key:  "prop_8236d73d2bf747f9",
	Deps: []registry.EntryLike{
		DiagConfigDef,
	},
	Const: "diag_sparse_rows",
	Type: "num → " +
		"num → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → bool) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀T:num. " +
			"∀N:num. " +
			"∀R:set(num). " +
			"∀C:set(num). " +
			"∀l:(num → bool). " +
			"∀c:(num → num → int). " +
			"∀d:(num → num → int). " +
			"∀e:(num → int). " +
			"∀g:(num → int). " +
			"∀a:num. " +
			"∀p:(num → num). " +
			"    diag_sparse_rows(T, N, R, C, l, c, d, e, g, a, p) ⇔ " +
			"    ∀x:num. ∀m:(num → num). " +
			"        x < 2 ^ N ∧ diag_config(N, R, C, l, c, d, e, g, a, x, m) ⇒ " +
			"        (∀j:num. nat_sum(({i:num | i ∈ R ∧ p(i) = j}), m) ≤ diag_budget(T, 10 ^ 950)) ∧ " +
			"        nat_sum(image(p, R), " +
			"            λj:num. " +
			"                bit_value(0 < nat_sum(({i:num | i ∈ R ∧ p(i) = j}), m)) + " +
			"                card({u:num | " +
			"                        u ∈ C ∧ " +
			"                        int_sum(({i:num | i ∈ R ∧ p(i) = j}), " +
			"                            λi:num. int_of_num(m(i)) * c(i, u)) ≠ " +
			"                        int_of_num(0)})) ≤ " +
			"        N * diag_budget(T, 10 ^ 1000 - 10 ^ 900)",
	},
})}

var DiagFirstDef = diagFirstDefThm{family.Define(registry.DefEntry{
	Name: "DiagFirstDef",
	Key:  "prop_ffe79fb3daa8e8bd",
	Deps: []registry.EntryLike{
		DiagRowSpeedDef,
		DiagRowValueDef,
		DiagSparseRowsDef,
	},
	Const: "diag_first",
	Type:  "num → num → (num → real) → bool",
	Equations: []string{
		"∀T:num. ∀N:num. ∀f:(num → real). " +
			"    diag_first(T, N, f) ⇔ " +
			"    ∃R:(num → bool). " +
			"    ∃C:(num → bool). " +
			"    ∃l:(num → bool). " +
			"    ∃c:(num → num → int). " +
			"    ∃d:(num → num → int). " +
			"    ∃e:(num → int). " +
			"    ∃g:(num → int). " +
			"    ∃a:num. " +
			"    ∃p:(num → num). " +
			"        a ≤ N * diag_budget(T, 10 ^ 1000 + 10 ^ 20) ∧ " +
			"        diag_row_speed(N, " +
			"            diag_budget(T, 1000), " +
			"            diag_budget(T, 10 ^ 200), " +
			"            R, " +
			"            C, " +
			"            l, " +
			"            c, " +
			"            d, " +
			"            e, " +
			"            g, " +
			"            p) ∧ " +
			"        diag_sparse_rows(T, N, R, C, l, c, d, e, g, a, p) ∧ " +
			"        (∀x:num. x < 2 ^ N ⇒ f(x) = diag_row_value(N, R, C, l, c, d, e, g, a, x))",
	},
})}

var DiagShortDef = diagShortDefThm{family.Define(registry.DefEntry{
	Name: "DiagShortDef",
	Key:  "prop_f6061a11335cf70f",
	Deps: []registry.EntryLike{
		DiagRowSpeedDef,
		DiagRowValueDef,
	},
	Const: "diag_short",
	Type:  "num → num → (num → real) → bool",
	Equations: []string{
		"∀T:num. ∀N:num. ∀f:(num → real). " +
			"    diag_short(T, N, f) ⇔ " +
			"    ∃R:(num → bool). " +
			"    ∃C:(num → bool). " +
			"    ∃l:(num → bool). " +
			"    ∃c:(num → num → int). " +
			"    ∃d:(num → num → int). " +
			"    ∃e:(num → int). " +
			"    ∃g:(num → int). " +
			"    ∃a:num. " +
			"    ∃p:(num → num). " +
			"        a ≤ N * diag_budget(T, 10 ^ 1000 - 10 ^ 899) ∧ " +
			"        diag_row_speed(N, " +
			"            diag_budget(T, 30000), " +
			"            diag_budget(T, 10 ^ 600), " +
			"            R, " +
			"            C, " +
			"            l, " +
			"            c, " +
			"            d, " +
			"            e, " +
			"            g, " +
			"            p) ∧ " +
			"        (∀x:num. x < 2 ^ N ⇒ f(x) = diag_row_value(N, R, C, l, c, d, e, g, a, x))",
	},
})}

var DiagCablingDef = diagCablingDefThm{family.Define(registry.DefEntry{
	Name: "DiagCablingDef",
	Key:  "prop_9b9e4128cf2f4ea4",
	Deps: []registry.EntryLike{
		CableFlipDef,
	},
	Const: "diag_cabling",
	Type:  "num → num → num → set(num → num)",
	Equations: []string{
		"∀n:num. ∀L:num. ∀N:num. " +
			"    diag_cabling(n, L, N) = " +
			"    {c:num → num | " +
			"        c ∈ indexed_functions({p:num | p < N}, λp:num. 0, λp:num. {m:num | m < 2 ^ (L * n)}) ∧ " +
			"        (∀p i j:num. " +
			"            p < N ∧ i < L ∧ j < n ⇒ " +
			"            (word_bit(i * n + j, c(p)) ⇔ word_bit(i * n + (n - 1 - j), c(cable_flip(L, i, p)))))}",
	},
})}

var DiagHeaderDef = diagHeaderDefThm{family.Define(registry.DefEntry{
	Name:  "DiagHeaderDef",
	Key:   "prop_41eb6fab025450b1",
	Deps:  []registry.EntryLike{},
	Const: "diag_header",
	Type:  "num → num → bool → num → num → num",
	Equations: []string{
		"∀L:num. ∀p:num. ∀b:bool. ∀i:num. ∀c:num. " +
			"    diag_header(L, p, b, i, c) = p + 2 ^ L * (bit_value(b) + 2 * (i + 2 ^ (2 * L + 1) * c))",
	},
})}

var DiagHostDef = diagHostDefThm{family.Define(registry.DefEntry{
	Name: "DiagHostDef",
	Key:  "prop_4a9f79c9d17c0cf4",
	Deps: []registry.EntryLike{
		DiagCablingDef,
		DiagDigitsDef,
		DiagHeaderDef,
	},
	Const: "diag_host",
	Type:  "num → num → num → num → (num → real) → bool",
	Equations: []string{
		"∀T:num. ∀n:num. ∀L:num. ∀N:num. ∀f:(num → real). " +
			"    diag_host(T, n, L, N, f) ⇔ " +
			"    ∃g:(num → int). " +
			"        (∀x:num. |g(x)| ≤ int_of_num(1)) ∧ " +
			"        diag_digits(diag_budget(T, 50), " +
			"            diag_budget(T, 10 ^ 1200), " +
			"            {x:num | " +
			"                ∃p i c:num. ∃b:bool. " +
			"                    p < N ∧ i ≤ N ^ 2 ∧ c < 2 ^ (L * n) ∧ x = diag_header(L, p, b, i, c)}, " +
			"            g) ∧ " +
			"        (∀x:num. " +
			"            x < 2 ^ N ⇒ " +
			"            f(x) = " +
			"            real_sum({i:num | i ≤ N ^ 2}, " +
			"                λi:num. " +
			"                    real_of_int(int_sum(diag_cabling(n, L, N), " +
			"                            λc:(num → num). " +
			"                                int_product({p:num | p < N}, " +
			"                                    λp:num. g(diag_header(L, p, word_bit(p, x), i, c(p)))))) / " +
			"                    &2 ^ i))",
	},
})}

var HostSlotsDef = hostSlotsDefThm{family.Define(registry.DefEntry{
	Name:  "HostSlotsDef",
	Key:   "prop_a7d570ab65bae237",
	Deps:  []registry.EntryLike{},
	Const: "host_slots",
	Type:  "num → num → (num → bool) → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀N:num. ∀h:num. ∀R:set(num). ∀m:(num → num). ∀z:(num → num). " +
			"    host_slots(N, h, R, m, z) ⇔ " +
			"    z ∈ " +
			"    indexed_functions({i:num | i < N * h}, " +
			"        λi:num. 0, " +
			"        λi:num. {a:num | a = 0 ∨ (∃u:num. u ∈ R ∧ a = u + 1)}) ∧ " +
			"    (∀i j:num. i ≤ j ∧ j < N * h ⇒ z(i) ≤ z(j)) ∧ " +
			"    (∀u:num. m(u) = card({i:num | i < N * h ∧ z(i) = u + 1}))",
	},
})}

var HostDecodingDef = hostDecodingDefThm{family.Define(registry.DefEntry{
	Name: "HostDecodingDef",
	Key:  "prop_14d1a66fb8da77a0",
	Deps: []registry.EntryLike{
		DiagRowSpeedDef,
	},
	Const: "host_decoding",
	Type: "num → " +
		"num → " +
		"(num → (num → bool)) → " +
		"(num → (num → bool)) → " +
		"(num → (num → bool)) → " +
		"(num → (num → num → int)) → " +
		"(num → (num → num → int)) → " +
		"(num → (num → int)) → " +
		"(num → (num → int)) → " +
		"(num → num) → " +
		"(num → (num → num)) → " +
		"bool",
	Equations: []string{
		"∀T:num. " +
			"∀N:num. " +
			"∀Rd:(num → (num → bool)). " +
			"∀Cd:(num → (num → bool)). " +
			"∀Ld:(num → (num → bool)). " +
			"∀CdTable:(num → (num → num → int)). " +
			"∀Dd:(num → (num → num → int)). " +
			"∀Ed:(num → (num → int)). " +
			"∀Gd:(num → (num → int)). " +
			"∀Bd:(num → num). " +
			"∀Pd:(num → (num → num)). " +
			"    host_decoding(T, N, Rd, Cd, Ld, CdTable, Dd, Ed, Gd, Bd, Pd) ⇔ " +
			"    ∀R:set(num). " +
			"    ∀C:set(num). " +
			"    ∀l:(num → bool). " +
			"    ∀c:(num → num → int). " +
			"    ∀d:(num → num → int). " +
			"    ∀e:(num → int). " +
			"    ∀g:(num → int). " +
			"    ∀b:num. " +
			"    ∀p:(num → num). " +
			"        b ≤ N * diag_budget(T, 10 ^ 1000 - 10 ^ 899) ∧ " +
			"        diag_row_speed(N, " +
			"            diag_budget(T, 30000), " +
			"            diag_budget(T, 10 ^ 600), " +
			"            R, " +
			"            C, " +
			"            l, " +
			"            c, " +
			"            d, " +
			"            e, " +
			"            g, " +
			"            p) ⇒ " +
			"        ∃x:num. " +
			"            x < 2 ^ N ∧ " +
			"            Rd(x) = R ∧ " +
			"            Cd(x) = C ∧ " +
			"            Bd(x) = b ∧ " +
			"            (∀u:num. u ∈ C ⇒ (Ld(x, u) ⇔ l(u)) ∧ (∀i:num. i < 2 * N ⇒ Dd(x, i, u) = d(i, u))) ∧ " +
			"            (∀j:num. " +
			"                j ∈ R ⇒ " +
			"                Ed(x, j) = e(j) ∧ " +
			"                Gd(x, j) = g(j) ∧ " +
			"                Pd(x, j) = p(j) ∧ " +
			"                (∀u:num. u ∈ C ⇒ CdTable(x, j, u) = c(j, u)))",
	},
})}

var HostPassedDef = hostPassedDefThm{family.Define(registry.DefEntry{
	Name: "HostPassedDef",
	Key:  "prop_a264756829953460",
	Deps: []registry.EntryLike{
		DiagCablingDef,
		DiagHeaderDef,
	},
	Const: "host_passed",
	Type:  "num → num → num → (num → bool) → num → num → set(num → num)",
	Equations: []string{
		"∀n:num. ∀L:num. ∀N:num. ∀B:(num → bool). ∀x:num. ∀i:num. " +
			"    host_passed(n, L, N, B, x, i) = " +
			"    {y:num → num | " +
			"        y ∈ diag_cabling(n, L, N) ∧ " +
			"        (∀j:num. j < N ⇒ B(diag_header(L, j, word_bit(j, x), i, y(j))))}",
	},
})}

var HostTermDef = hostTermDefThm{family.Define(registry.DefEntry{
	Name: "HostTermDef",
	Key:  "prop_5e95bafbf2337e10",
	Deps: []registry.EntryLike{
		DiagHeaderDef,
	},
	Const: "host_term",
	Type:  "num → num → (num → int) → num → num → (num → num) → int",
	Equations: []string{
		"∀L:num. ∀N:num. ∀G:(num → int). ∀x:num. ∀i:num. ∀y:(num → num). " +
			"    host_term(L, N, G, x, i, y) = " +
			"    int_product({j:num | j < N}, λj:num. G(diag_header(L, j, word_bit(j, x), i, y(j))))",
	},
})}
