package diagonal_host

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/hypercube"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/diagonal_scale"
	"github.com/euc-ai/xugo/library/registry"
)

var BitonicNetwork = bitonicNetworkThm{family.Add(registry.ProofEntry{
	Name: "BitonicNetwork",
	Key:  "prop_92da8061696818f4",
	Reading: "A bitonic sorting network on b-bit addresses orders the records " +
		"in depth at most b² while preserving the multiset and all additive weights.",
	Deps: []registry.EntryLike{
		hypercube.CubeAdjacentDef,
		hypercube.AdjacentSlices,
	},
	Build: family.Card(
		"∀b:num. ∃w:(num → num). ∃s:(num → num → bool). "+
			"    (∀t j:num. t < b ^ 2 ∧ j < 2 ^ b ⇒ w(t) < b ∧ (s(t, j) ⇔ ¬s(t, cable_flip(b, w(t), j)))) ∧ "+
			"    (∀x:(num → num). ∃r:(num → num → num). "+
			"        r(0) = x ∧ "+
			"        (∀t:num. t < b ^ 2 ⇒ r(t + 1) = cable_stage(b, w(t), s(t), r(t))) ∧ "+
			"        (∀i j:num. i ≤ j ∧ j < 2 ^ b ⇒ r(b ^ 2, i) ≤ r(b ^ 2, j)) ∧ "+
			"        (∀a:num. "+
			"            card({i:num | i < 2 ^ b ∧ r(b ^ 2, i) = a}) = card({i:num | i < 2 ^ b ∧ x(i) = a})))",
		"A76 · §4 · Shared/Batcher. Use bit slices for comparator pairs. Prove merging by binary "+
			"threshold induction, then sort recursively in opposite directions. Apply a fixed tie "+
			"rule and exchange complete records. Verify the sorting invariant at each layer."),
})}

var CubeCables = cubeCablesThm{family.Add(registry.ProofEntry{
	Name: "CubeCables",
	Key:  "prop_e81bad723bb112ad",
	Reading: "Each L-bit processor address has L neighbouring cables. " +
		"Bit toggles and the pairing of opposite cable slots are involutions.",
	Deps: []registry.EntryLike{
		diagonal_scale.DiagonalScale,
		hypercube.CubeAdjacentDef,
		hypercube.SimpleGraph,
		simple_graph.Handshake,
		hypercube.AdjacentSlices,
	},
	Build: family.Card(Statement{
		Binders: "∀L n i j:num. ∀X:set(num).",
		Hypotheses: []string{
			"X ⊆ {a:num | a < L}",
			"i < L",
			"j < n",
		},
		Conclusion: "graph_degree({A:set(num) | A ⊆ {a:num | a < L}}, " +
			"    cube_adjacent({a:num | a < L}), " +
			"    X) = " +
			"L ∧ " +
			"set_toggle(i, set_toggle(i, X)) = X ∧ " +
			"n - 1 - (n - 1 - j) = j",
	},
		"A61 · §4 · Tensor/Diagonal/Soup. Identify addresses with subsets. Each cable carries n shared "+
			"bits with opposite slot n−1−j. Count 2^L L directed ends by the handshake identity. Split on "+
			"one address bit and use AdjacentSlices for the internal edges and the matching between slices."),
})}

var MessageCodec = messageCodecThm{family.Add(registry.ProofEntry{
	Name: "MessageCodec",
	Key:  "prop_216a18057d312b9b",
	Reading: "One address space recovers every short row system, including " +
		"permissions, charges, exponents and signs. Its configurations admit " +
		"unique padded encodings with two processor blocks fitting in one cable.",
	Deps: []registry.EntryLike{
		diagonal_scale.DiagonalScale,
		CubeCables,
	},
	Build: family.Card(Statement{
		Binders: "∀a T n L N D:num.",
		Hypotheses: []string{
			"diagonal_scale_at(a, T, n, L, N, D)",
		},
		Conclusion: "∃Rd Cd Ld:(num → num → bool). " +
			"∃CdTable Dd:(num → num → num → int). " +
			"∃Ed Gd:(num → num → int). " +
			"∃Bd:(num → num). " +
			"∃Pd:(num → num → num). " +
			"∃h w:num. " +
			"∃E U:((num → num) → num → num). " +
			"    host_decoding(T, N, Rd, Cd, Ld, CdTable, Dd, Ed, Gd, Bd, Pd) ∧ " +
			"    h = diag_budget(T, 10 ^ 1000 - 10 ^ 899) ∧ " +
			"    w = diag_budget(T, 10 ^ 600) + 1 ∧ " +
			"    2 * h * w < n ∧ " +
			"    (∀R C l:(num → bool). " +
			"    ∀c d:(num → num → int). " +
			"    ∀e g:(num → int). " +
			"    ∀b:num. " +
			"    ∀p:(num → num). " +
			"    ∀x:num. " +
			"    ∀m:(num → num). " +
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
			"            p) ∧ " +
			"        x < 2 ^ N ∧ " +
			"        diag_config(N, R, C, l, c, d, e, g, b, x, m) ⇒ " +
			"        ∃z:(num → num). " +
			"            host_slots(N, h, R, m, z) ∧ " +
			"            (∀y:(num → num). host_slots(N, h, R, m, y) ⇒ y = z) ∧ " +
			"            (∀j:num. " +
			"                j < N ⇒ ∀i:num. i < h ⇒ rem(div(E(z, j), 2 ^ (i * w)), 2 ^ w) = z(j * h + i)) ∧ " +
			"            (∀j:num. j < N ⇒ E(z, j) < 2 ^ (h * w)) ∧ " +
			"            U(E(z)) = z ∧ " +
			"            E(U(E(z))) = E(z))",
	},
		"A62 · §4 · Tensor/Diagonal/HostCodec. Tabulate the bounded Boolean programs and their sparse "+
			"emissions with fixed field widths. Count descriptions on their valid domains, including the cap "+
			"and the external charges. Allocate one input address per distinct table. Sort the row names "+
			"with multiplicities, reserve zero for padding and pack successive fields into the low bits of "+
			"each processor word. Division with remainder recovers each slot and hence every multiplicity."),
})}

var HypercubeTrace = hypercubeTraceThm{family.Add(registry.ProofEntry{
	Name: "HypercubeTrace",
	Key:  "prop_ec8fb2746eea8c30",
	Reading: "Sorting and cyclic predecessor shifts on b = L+h bits " +
		"decompose into local operations and neighbour exchanges. The shift " +
		"uses at most b layers and the checked trace is unique for fixed input.",
	Deps: []registry.EntryLike{
		CubeCables,
		BitonicNetwork,
		diagonal_scale.DiagonalScale,
		diagonal_scale.BitwiseArithmeticGates,
	},
	Build: family.Card(
		"∀b:num. ∃s:(num → num → bool). ∀i:num. "+
			"    i < 2 ^ b ⇒ "+
			"    ∃r:(num → num). "+
			"        r(0) = i ∧ "+
			"        (∀t:num. t < b ⇒ r(t + 1) = COND(s(t, r(t)), cable_flip(b, t, r(t)), r(t))) ∧ "+
			"        r(b) = rem(i + 2 ^ b - 1, 2 ^ b) ∧ "+
			"        (∀t:num. t < b ⇒ (s(t, r(t)) ⇔ s(t, cable_flip(b, t, r(t)))))",
		"A77 · §4 · Tensor/Diagonal/HostNetwork. Operate on the low h bits locally "+
			"and flip high bits along the corresponding cables. Check reversed slot "+
			"indices, disjoint pairs and transfer directions at each layer. Induct on "+
			"depth for uniqueness and apply A59 for storage and checking costs."),
})}

var CargoBalance = cargoBalanceThm{family.Add(registry.ProofEntry{
	Name: "CargoBalance",
	Key:  "prop_93825f110e457cc5",
	Reading: "Sorted local records check signed balances, messages and " +
		"permissions. Valid lists extend uniquely to their check fields.",
	Deps: []registry.EntryLike{
		MessageCodec,
		HypercubeTrace,
		diagonal_scale.BitwiseArithmeticGates,
		diagonal_scale.RecordArithmetic,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀a:(num → num). ∀w:(num → int).",
		Hypotheses: []string{
			"∀i j:num. i ≤ j ∧ j < n ⇒ a(i) ≤ a(j)",
		},
		Conclusion: "(∀u:num. int_sum({i:num | i < n ∧ a(i) = u}, w) = int_of_num(0)) ⇔ " +
			"∃r:(num → int). " +
			"    r(0) = int_of_num(0) ∧ " +
			"    r(n) = int_of_num(0) ∧ " +
			"    (∀i:num. i < n ⇒ r(i + 1) = r(i) + w(i) ∧ (0 < i ∧ a(i - 1) ≠ a(i) ⇒ r(i) = int_of_num(0)))",
	},
		"A78 · §4 · Tensor/Diagonal/HostCargo. Sort by the full key. Reset each running sum at its "+
			"address boundary and check the target, cancellations and permission at the end. Use the "+
			"predecessor shift across processors and treat the first slot separately. Bound all "+
			"accumulators. A90 folds complete records and canonical multiplicities avoid permutation factors."),
})}

var HostVerification = hostVerificationThm{family.Add(registry.ProofEntry{
	Name: "HostVerification",
	Key:  "prop_eea23b027d8e569d",
	Reading: "A single bounded local checker and sign table realize every " +
		"decoded system at its address. At each exponent, accepted cable assignments " +
		"correspond bijectively to configurations and preserve their signed weights.",
	Deps: []registry.EntryLike{
		CubeCables,
		MessageCodec,
		BitonicNetwork,
		HypercubeTrace,
		CargoBalance,
	},
	Build: family.Card(Statement{
		Binders: "∀a T n L N D:num.",
		Hypotheses: []string{
			"diagonal_scale_at(a, T, n, L, N, D)",
		},
		Conclusion: "∃Rd Cd Ld:(num → num → bool). " +
			"∃CdTable Dd:(num → num → num → int). " +
			"∃Ed Gd:(num → num → int). " +
			"∃Bd:(num → num). " +
			"∃Pd:(num → num → num). " +
			"∃G:(num → int). " +
			"∃B:(num → bool). " +
			"    host_decoding(T, N, Rd, Cd, Ld, CdTable, Dd, Ed, Gd, Bd, Pd) ∧ " +
			"    (∀u:num. |G(u)| ≤ int_of_num(1)) ∧ " +
			"    diag_digits(diag_budget(T, 50), " +
			"        diag_budget(T, 10 ^ 1200), " +
			"        {u:num | " +
			"            ∃j i c:num. ∃v:bool. " +
			"                j < N ∧ i ≤ N ^ 2 ∧ c < 2 ^ (L * n) ∧ u = diag_header(L, j, v, i, c)}, " +
			"        G) ∧ " +
			"    diag_signal(diag_budget(T, 50), " +
			"        diag_budget(T, 10 ^ 1200), " +
			"        {u:num | " +
			"            ∃j i c:num. ∃v:bool. " +
			"                j < N ∧ i ≤ N ^ 2 ∧ c < 2 ^ (L * n) ∧ u = diag_header(L, j, v, i, c)}, " +
			"        B) ∧ " +
			"    (∀R C l:(num → bool). " +
			"    ∀c d:(num → num → int). " +
			"    ∀e g:(num → int). " +
			"    ∀b:num. " +
			"    ∀p:(num → num). " +
			"    ∀x:num. " +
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
			"            p) ∧ " +
			"        x < 2 ^ N ∧ " +
			"        Rd(x) = R ∧ " +
			"        Cd(x) = C ∧ " +
			"        Bd(x) = b ∧ " +
			"        (∀u:num. u ∈ C ⇒ (Ld(x, u) ⇔ l(u)) ∧ (∀i:num. i < 2 * N ⇒ Dd(x, i, u) = d(i, u))) ∧ " +
			"        (∀j:num. " +
			"            j ∈ R ⇒ " +
			"            Ed(x, j) = e(j) ∧ " +
			"            Gd(x, j) = g(j) ∧ " +
			"            Pd(x, j) = p(j) ∧ " +
			"            (∀u:num. u ∈ C ⇒ CdTable(x, j, u) = c(j, u))) ⇒ " +
			"        (∀i:num. " +
			"            i ≤ N ^ 2 ⇒ " +
			"            (∃u:((num → num) → num → num). " +
			"                injective_on({m:num → num | " +
			"                        diag_config(N, R, C, l, c, d, e, g, b, x, m) ∧ " +
			"                        int_sum(R, λj:num. int_of_num(m(j)) * e(j)) = -int_of_num(i)}, " +
			"                    u) ∧ " +
			"                image(u, " +
			"                    {m:num → num | " +
			"                        diag_config(N, R, C, l, c, d, e, g, b, x, m) ∧ " +
			"                        int_sum(R, λj:num. int_of_num(m(j)) * e(j)) = -int_of_num(i)}) = " +
			"                host_passed(n, L, N, B, x, i) ∧ " +
			"                (∀m:(num → num). " +
			"                    m ∈ " +
			"                    {m:num → num | " +
			"                        diag_config(N, R, C, l, c, d, e, g, b, x, m) ∧ " +
			"                        int_sum(R, λj:num. int_of_num(m(j)) * e(j)) = -int_of_num(i)} ⇒ " +
			"                    host_term(L, N, G, x, i)(u(m)) = int_product(R, λj:num. g(j) ^ m(j)))) ∧ " +
			"            (∀y:(num → num). " +
			"                y ∈ diag_cabling(n, L, N) ∖ host_passed(n, L, N, B, x, i) ⇒ " +
			"                host_term(L, N, G, x, i)(y) = int_of_num(0)) ∧ " +
			"            int_sum(diag_cabling(n, L, N), host_term(L, N, G, x, i)) = " +
			"            int_sum({m:num → num | " +
			"                    diag_config(N, R, C, l, c, d, e, g, b, x, m) ∧ " +
			"                    int_sum(R, λj:num. int_of_num(m(j)) * e(j)) = -int_of_num(i)}, " +
			"                λm:(num → num). int_product(R, λj:num. g(j) ^ m(j)))) ∧ " +
			"        diag_row_value(N, R, C, l, c, d, e, g, b, x) = " +
			"        real_sum({i:num | i ≤ N ^ 2}, " +
			"            λi:num. " +
			"                real_of_int(int_sum(diag_cabling(n, L, N), host_term(L, N, G, x, i))) / &2 ^ i))",
	},
		"A63 · §4 · Tensor/Diagonal/HostVerify. Route the padded row list through the comparator "+
			"network. Sort the emitted charges by coordinate, pass the running sum to the cyclic "+
			"successor and check the permission at each final entry. The header supplies the input "+
			"bit and exponent. Deterministic routing and padding fix one trace per multiset, even "+
			"when the weight vanishes. Pair each state with the reverse of its neighbour on every "+
			"cable. Sum the local products by exponent, assigning zero to every failed check."),
})}

var UniversalHost = universalHostThm{family.Add(registry.ProofEntry{
	Name: "UniversalHost",
	Key:  "prop_29e947aa9f8f42b8",
	Reading: "At each permitted scale there is one fast host F such that " +
		"every short, fast description S has an input x with F(x) = 1 + S(x).",
	Deps: []registry.EntryLike{
		diagonal_scale.DiagonalScale,
		CubeCables,
		MessageCodec,
		HostVerification,
	},
	Build: family.Card(Statement{
		Binders: "∀a T n L N D:num.",
		Hypotheses: []string{
			"diagonal_scale_at(a, T, n, L, N, D)",
		},
		Conclusion: "∃f:(num → real). " +
			"    diag_host(T, n, L, N, f) ∧ " +
			"    (∀g:(num → real). diag_short(T, N, g) ⇒ ∃x:num. x < 2 ^ N ∧ f(x) = &1 + g(x))",
	},
		"A32 · §4 · Tensor/Diagonal/HostSimulate. Fix the host first. Use A63 to simulate "+
			"the description at its permission input and add one. Check that local outputs have "+
			"absolute value at most one and the encoding fits. Use the common A59 parameters."),
})}
