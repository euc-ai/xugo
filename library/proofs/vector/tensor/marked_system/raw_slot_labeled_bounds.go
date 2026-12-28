package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotLabeledBounds compares the singleton and product readings when
// every prime has its own refined tree. Invert the joint leaf addresses
// to build one input table. Relabeling pulls realizations back to each
// physical tree, where the leaf projections and slot supplies apply.
var RawSlotLabeledBounds = rawSlotLabeledBoundsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotLabeledBounds",
	Key:  "prop_efcc938b11a236fe",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀O:set(P). " +
			"∀r n m:num. " +
			"∀I:prod(real, real). " +
			"∀Q:group_ops(num). " +
			"∀q M h e:real. " +
			"∀B:(num → set(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀d:(num → real). " +
			"∀S₀:(num → prod(real, real)). " +
			"∀l₀:(num → D → (num → num) → num). " +
			"∀t₀:gate_term(D). " +
			"∀Z₁:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l₁:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t₁:(P → gate_term(D)). " +
			"∀σ:(P → num → num). " +
			"∀ρ:(P → gate_term(D) → gate_term(D)). " +
			"∀a:(num → P). " +
			"∀j:(num → num). " +
			"∀L:(P → num). " +
			"∀D₂:(P → num → num). " +
			"∀V R X:(P → group_ops(num)). " +
			"∀Y:(P → num → group_ops(num)). " +
			"∀τ ι κ:(P → num → num → num). " +
			"∀V₁ G:(P → num → group_ops(num)). " +
			"∀l:(P → num → D → (num → num) → num). " +
			"∀T:(P → gate_term(D)). " +
			"∀b:(P → num → prod(num, num) → num → num). " +
			"∀ψ χ:(P → num → num → num). " +
			"∀u:(P → prod(num, num) → num → num). " +
			"∀ω φ:(P → num → num).",
		Hypotheses: []string{"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"abelian_group_on(Q)",
			"finite(Q.carrier)",
			"&0 ≤ h",
			"&0 ≤ e",
			"∀a₃:num. a₃ < m ⇒ B(a₃) ≠ ∅ ∧ finite(B(a₃)) ∧ fst(J(a₃)) < snd(J(a₃))",
			"term_list_on(U, K, ν, p, «fresh», «constantQ», S₀, l₀, «leaves», «single», «one», 1)",
			"term_list_on(U, K, ν, p, «fresh», Z₁, S, l₁, N, «targets», «pull», n)",
			"term_formed(U, «constantQ», S₀, «leaves», t₀)",
			"term_group(«constantQ», t₀) = (λi:D. Q)",
			"term_sector(S₀, t₀) = I",
			"∀a₃:num. " +
				"    a₃ ∈ «leaves» ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh», " +
				"        λi:D. probe_tap(K(i), Q, S₀(a₃), depth_site(&0)), " +
				"        l₀(a₃))",
			"∀i:num. i ∈ N ⇒ ∃w:P. ∃k:num. w ∈ O ∧ k < r ∧ σ(w, k) = i",
			"∀k:num. k < n ⇒ a(k) ∈ O ∧ j(k) < L(a(k))",
			"∀w:P. " +
				"    w ∈ O ⇒ " +
				"    «relabel»(w) ∧ " +
				"    abelian_group_on(R(w)) ∧ " +
				"    finite(R(w).carrier) ∧ " +
				"    abelian_group_on(V(w)) ∧ " +
				"    finite(V(w).carrier) ∧ " +
				"    abelian_group_on(X(w)) ∧ " +
				"    finite(X(w).carrier) ∧ " +
				"    group_homomorphism(X(w), Q, ω(w)) ∧ " +
				"    group_homomorphism(X(w), V(w), φ(w)) ∧ " +
				"    0 < L(w) ∧ " +
				"    &L(w) ≤ q * M ∧ " +
				"    term_formed(U, «refined»(w), S₀, «leaves», T(w)) ∧ " +
				"    term_group(«refined»(w), T(w)) = (λi:D. X(w)) ∧ " +
				"    term_sector(S₀, T(w)) = I ∧ " +
				"    term_formed(U, «field»(w), S₀, «leaves», t₁(w)) ∧ " +
				"    term_group(«field»(w), t₁(w)) = (λi:D. V(w)) ∧ " +
				"    term_sector(S₀, t₁(w)) = I ∧ " +
				"    (∀k:num. k < r ⇒ «leafData»(w, k)) ∧ " +
				"    (∀c:num. c < L(w) ⇒ «coordinate»(w, c)) ∧ " +
				"    «lift»(w)"},
		Conclusion: "∃F D₁:(real → D → real). " +
			"    ultra_below(U, " +
			"        F(&0), " +
			"        term_list_cost(U, K, ν, p, «fresh», «constantQ», S₀, l₀, «single», «one», 1)) ∧ " +
			"    ultra_below(U, " +
			"        term_list_cost(U, K, ν, p, «fresh», Z₁, S, l₁, «targets», «pull», n), " +
			"        D₁(&0)) ∧ " +
			"    «convex»(F) ∧ " +
			"    «convex»(D₁) ∧ " +
			"    (∀z:real. " +
			"        ultra_below(U, λi:D. &0, D₁(z)) ∧ " +
			"        ultra_below(U, " +
			"            D₁(z), " +
			"            λi:D. " +
			"                (h + e * |z|) * " +
			"                sector_width(I, {depth_site(&1)}) * " +
			"                (Σ_{k<n} log(&card(R(a(k)).carrier))))) ∧ " +
			"    (∀z:real. " +
			"        &0 ≤ z ∧ &2 * (q * M) * h ≤ z ∧ &2 * e * (q * M) ≤ &1 ⇒ ultra_equal(U, F(z), D₁(z)))",
		Abbrev: Abbrev{{Name: "fresh", Text: "λi:D. fresh_context(K(i), m, B, J)"},
			{Name: "id", Text: "λi:D. λx:num. x"},
			{Name: "carry", Text: "λs:(D → (num → num) → num). probe_limit_carry(«fresh», «id», s)"},
			{Name: "base", Text: "λz:real. λi:D. cone_place(«fresh»(i), λa₃:num. depth_site(-d(a₃) * z))"},
			{Name: "leaves", Text: "{k:num | k < r}"},
			{Name: "constantQ", Text: "λa₃:num. λi:D. Q"},
			{Name: "single", Text: "λk:num. t₀"},
			{Name: "one", Text: "λi:D. λk:num. probe_tap(K(i), Q, I, depth_site(h))"},
			{Name: "pull", Text: "λi:D. λk:num. " +
				"    probe_pull(K(i), " +
				"        κ(a(k), j(k)), " +
				"        V(a(k)), " +
				"        depth_site(&0), " +
				"        probe_tap(K(i), R(a(k)), I, depth_site(h)))"},
			{Name: "refined", Text: "λw:P. λk:num. λi:D. G(w, k)"},
			{Name: "field", Text: "λw:P. λk:num. λi:D. V₁(w, k)"},
			{Name: "product", Text: "λw:P. λk:num. l₁(σ(w, k))"},
			{Name: "root", Text: "λw:P. ρ(w, T(w))"},
			{Name: "target", Text: "λw:P. ρ(w, t₁(w))"},
			{Name: "targets", Text: "λk:num. «target»(a(k))"},
			{Name: "carried", Text: "λC:(D → cone_context(A)). λs:(num → D → (num → num) → num). λk:num. " +
				"    probe_limit_carry(C, «id», s(k))"},
			{Name: "localize", Text: "λw:P. λf:(gate_term(D) → D → (num → num) → num). λt:gate_term(D). " +
				"    f(ρ(w, t))"},
			{Name: "depth", Text: "λc e z:real. λh:num. λv:prod(num, num). " +
				"    (COND(snd(v) = 0, &0, COND(z < &0, &1, &1 / c)) - &fst(v) / &h) * z - e * |z|"},
			{Name: "leafTap", Text: "λw:P. λk:num. λz:real. λv:prod(num, num). λi:D. " +
				"    probe_tap(K(i), Q, S₀(k), depth_site(«depth»(M, &0, z, D₂(w, k), v)))"},
			{Name: "slotTap", Text: "λw:P. λz:real. λv:prod(num, num). λi:D. " +
				"    probe_tap(K(i), Q, I, depth_site(«depth»(q * M, e, z, L(w), v)))"},
			{Name: "read", Text: "λg:(num → num). λs:(D → (num → num) → num). λi:D. λx:(num → num). " +
				"    g(s(i, x))"},
			{Name: "agree", Text: "λC:(D → cone_context(A)). " +
				"λg:(num → num → num). " +
				"λs t:(num → D → (num → num) → num). " +
				"∀k:num. " +
				"    k < r ⇒ " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(k, s(k, i, x)) = t(k, i, x)} ∈ U"},
			{Name: "match", Text: "λC:(D → cone_context(A)). " +
				"λH:group_ops(num). " +
				"λs t:(D → (num → num) → num). " +
				"    probe_limit_argument(U, C, λi:D. H, λi:D. I, s) ∧ " +
				"    probe_limit_congruent(U, K, ν, p, C, λi:D. H, I, s, t, h)"},
			{Name: "leafSupply", Text: "λw:P. " +
				"λC:(D → cone_context(A)). " +
				"λs:(num → D → (num → num) → num). " +
				"λz:real. " +
				"∀k:num. " +
				"    k < r ⇒ " +
				"    ∀v:prod(num, num). " +
				"        v ∈ slot_positions(D₂(w, k)) ⇒ " +
				"        probe_limit_supplied(U, K, ν, p, C, «leafTap»(w, k, z, v), «read»(b(w, k, v), s(k)))"},
			{Name: "slotSupply", Text: "λw:P. " +
				"λC:(D → cone_context(A)). " +
				"λs:(D → (num → num) → num). " +
				"λz:real. " +
				"∀v:prod(num, num). " +
				"    v ∈ slot_positions(L(w)) ⇒ " +
				"    probe_limit_argument(U, C, λi:D. Q, λi:D. I, «read»(u(w, v), s)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, «slotTap»(w, z, v), «read»(u(w, v), s))"},
			{Name: "values", Text: "λw:P. λc:num. ∀x:num. " +
				"    x ∈ X(w).carrier ⇒ " +
				"    ω(w, x) = module_sum(Q.mul, Q.one, slot_positions(L(w)), λv:prod(num, num). u(w, v, x)) ∧ " +
				"    κ(w, c, φ(w, x)) ∈ R(w).carrier ∧ " +
				"    τ(w, c, u(w, (c, 0), x)) = ι(w, c, κ(w, c, φ(w, x))) ∧ " +
				"    (∀v:prod(num, num). " +
				"        v ∈ slot_positions(L(w)) ⇒ " +
				"        u(w, v, x) ∈ Q.carrier ∧ (c < fst(v) ⇒ τ(w, c, u(w, v, x)) = Y(w, c).one))"},
			{Name: "realized", Text: "λC:(D → cone_context(A)). " +
				"λZ:(num → D → group_ops(num)). " +
				"λs:(num → D → (num → num) → num). " +
				"λf:(gate_term(D) → D → (num → num) → num). " +
				"λt:gate_term(D). " +
				"    term_realized(U, K, ν, p, C, Z, S₀, s, f, t)"},
			{Name: "global", Text: "λC E:(D → cone_context(A)). " +
				"λZ:(num → D → group_ops(num)). " +
				"λs:(num → D → (num → num) → num). " +
				"λf:(gate_term(D) → D → (num → num) → num). " +
				"λt:gate_term(D). " +
				"    term_realized(U, K, ν, p, E, Z, S, «carried»(C, s), f, t)"},
			{Name: "convex", Text: "λW:(real → D → real). ∀u₃ v a₃:real. " +
				"    &0 ≤ a₃ ∧ a₃ ≤ &1 ⇒ " +
				"    ultra_below(U, W((&1 - a₃) * u₃ + a₃ * v), λi:D. (&1 - a₃) * W(u₃, i) + a₃ * W(v, i))"},
			{Name: "leafData", Text: "λw:P. λk:num. " +
				"    σ(w, k) ∈ N ∧ " +
				"    Z₁(σ(w, k)) = (λi:D. V₁(w, k)) ∧ " +
				"    S(σ(w, k)) = S₀(k) ∧ " +
				"    (∀w₁:P. ∀c:num. w₁ ∈ O ∧ c < r ∧ σ(w, k) = σ(w₁, c) ⇒ w = w₁ ∧ k = c) ∧ " +
				"    (∀i:D. ∀x:(num → num). " +
				"        x ∈ indexed_functions({c:num | c < m}, λc:num. 0, B) ⇒ " +
				"        ψ(w, k, l(w, k, i, x)) = l₀(k, i, x) ∧ " +
				"        χ(w, k, l(w, k, i, x)) = «product»(w, k, i, x)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh», " +
				"        λi:D. probe_tap(K(i), V₁(w, k), S₀(k), depth_site(&0)), " +
				"        «product»(w, k)) ∧ " +
				"    (∀z:real. " +
				"        probe_limit_tempered(U, K, ν, p, «base»(z), λi:D. G(w, k), S₀(k), l(w, k)) ∧ " +
				"        probe_limit_supplied(U, " +
				"            K, " +
				"            ν, " +
				"            p, " +
				"            «base»(z), " +
				"            λi:D. probe_tap(K(i), G(w, k), S₀(k), depth_site(-|z|)), " +
				"            l(w, k)) ∧ " +
				"        (∀v:prod(num, num). " +
				"            v ∈ slot_positions(D₂(w, k)) ⇒ " +
				"            probe_limit_supplied(U, " +
				"                K, " +
				"                ν, " +
				"                p, " +
				"                «base»(z), " +
				"                «leafTap»(w, k, z, v), " +
				"                «read»(b(w, k, v), l(w, k)))))"},
			{Name: "relabel", Text: "λw:P. " +
				"    (∀m₃:num. ρ(w, term_leaf(m₃)) = term_leaf(σ(w, m₃))) ∧ " +
				"    (∀α:(D → num → num). ∀X₃:(D → group_ops(num)). ∀I₃:prod(real, real). ∀v:gate_term(D). " +
				"        ρ(w, term_map(α, X₃, I₃, v)) = term_map(α, X₃, I₃, ρ(w, v))) ∧ " +
				"    (∀v w₂:gate_term(D). ρ(w, term_sum(v, w₂)) = term_sum(ρ(w, v), ρ(w, w₂))) ∧ " +
				"    (∀β:(D → num → num → num). " +
				"    ∀X₃:(D → group_ops(num)). " +
				"    ∀I₃:prod(real, real). " +
				"    ∀v w₂:gate_term(D). " +
				"        ρ(w, term_gate(β, X₃, I₃, v, w₂)) = term_gate(β, X₃, I₃, ρ(w, v), ρ(w, w₂)))"},
			{Name: "coordinate", Text: "λw:P. λc:num. " +
				"    abelian_group_on(Y(w, c)) ∧ " +
				"    finite(Y(w, c).carrier) ∧ " +
				"    group_homomorphism(Q, Y(w, c), τ(w, c)) ∧ " +
				"    group_homomorphism(V(w), R(w), κ(w, c)) ∧ " +
				"    injective_on(R(w).carrier, ι(w, c)) ∧ " +
				"    «values»(w, c)"},
			{Name: "lift", Text: "λw:P. " +
				"∀C:(D → cone_context(A)). " +
				"∀s:(num → D → (num → num) → num). " +
				"∀f:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_context(U, K, ν, C) ∧ «realized»(C, «refined»(w), s, f, T(w)) ⇒ " +
				"    (∀s₁:(num → D → (num → num) → num). ∀f₁:(gate_term(D) → D → (num → num) → num). " +
				"        «realized»(C, «constantQ», s₁, f₁, t₀) ∧ «agree»(C, ψ(w), s, s₁) ⇒ " +
				"        «match»(C, Q, «read»(ω(w), f(T(w))), f₁(t₀))) ∧ " +
				"    (∀s₁:(num → D → (num → num) → num). ∀f₁:(gate_term(D) → D → (num → num) → num). " +
				"        «realized»(C, «field»(w), s₁, f₁, t₁(w)) ∧ «agree»(C, χ(w), s, s₁) ⇒ " +
				"        «match»(C, V(w), «read»(φ(w), f(T(w))), f₁(t₁(w)))) ∧ " +
				"    (∀z:real. «leafSupply»(w, C, s, z) ⇒ «slotSupply»(w, C, f(T(w)), z))"},
			{Name: "fieldSupply", Text: "λi:num. " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «fresh», " +
				"        λx:D. probe_tap(K(x), Z₁(i, x), S(i), depth_site(&0)), " +
				"        l₁(i))"},
			{Name: "refinedSupply", Text: "λZ:(num → D → group_ops(num)). " +
				"λg:(num → D → (num → num) → num). " +
				"λz:real. " +
				"λi:num. " +
				"    probe_limit_tempered(U, K, ν, p, «base»(z), Z(i), S(i), g(i)) ∧ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «base»(z), " +
				"        λx:D. probe_tap(K(x), Z(i, x), S(i), depth_site(-|z|)), " +
				"        g(i))"},
			{Name: "slotData", Text: "λZ:(num → D → group_ops(num)). λw:P. λc:num. " +
				"    0 < L(w) ∧ " +
				"    &L(w) ≤ q * M ∧ " +
				"    c < L(w) ∧ " +
				"    abelian_group_on(Y(w, c)) ∧ " +
				"    finite(Y(w, c).carrier) ∧ " +
				"    abelian_group_on(R(w)) ∧ " +
				"    finite(R(w).carrier) ∧ " +
				"    group_homomorphism(Q, Y(w, c), τ(w, c)) ∧ " +
				"    injective_on(R(w).carrier, ι(w, c)) ∧ " +
				"    term_group(Z, «root»(w)) = (λi:D. X(w)) ∧ " +
				"    term_sector(S, «root»(w)) = I ∧ " +
				"    abelian_group_on(X(w)) ∧ " +
				"    finite(X(w).carrier) ∧ " +
				"    abelian_group_on(V(w)) ∧ " +
				"    finite(V(w).carrier) ∧ " +
				"    term_formed(U, Z, S, N, «root»(w)) ∧ " +
				"    term_group(Z₁, «target»(w)) = (λi:D. V(w)) ∧ " +
				"    term_sector(S, «target»(w)) = I ∧ " +
				"    group_homomorphism(X(w), Q, ω(w)) ∧ " +
				"    group_homomorphism(X(w), V(w), φ(w)) ∧ " +
				"    group_homomorphism(V(w), R(w), κ(w, c)) ∧ " +
				"    «values»(w, c)"},
			{Name: "temperature", Text: "λZ:(num → D → group_ops(num)). " +
				"λg:(num → D → (num → num) → num). " +
				"λw:P. " +
				"∀z:real. " +
				"∀E:(D → cone_context(A)). " +
				"∀f:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «base»(z), E, «id») ∧ " +
				"    «global»(«base»(z), E, Z, g, f, «root»(w)) ⇒ " +
				"    «slotSupply»(w, E, f(«root»(w)), z)"},
			{Name: "totalMatch", Text: "λZ:(num → D → group_ops(num)). " +
				"λg:(num → D → (num → num) → num). " +
				"λw:P. " +
				"∀E:(D → cone_context(A)). " +
				"∀f f₁:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «fresh», E, «id») ∧ " +
				"    «global»(«fresh», E, Z, g, f, «root»(w)) ∧ " +
				"    «realized»(E, «constantQ», «carried»(«fresh», l₀), f₁, t₀) ⇒ " +
				"    «match»(E, Q, «read»(ω(w), f(«root»(w))), f₁(t₀))"},
			{Name: "productMatch", Text: "λZ:(num → D → group_ops(num)). " +
				"λg:(num → D → (num → num) → num). " +
				"λw:P. " +
				"∀E:(D → cone_context(A)). " +
				"∀f f₁:(gate_term(D) → D → (num → num) → num). " +
				"    probe_limit_extension(U, K, ν, «fresh», E, «id») ∧ " +
				"    «global»(«fresh», E, Z, g, f, «root»(w)) ∧ " +
				"    «global»(«fresh», E, Z₁, l₁, f₁, «target»(w)) ⇒ " +
				"    «match»(E, V(w), «read»(φ(w), f(«root»(w))), f₁(«target»(w)))"}},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type signal = Fun2[D, Fun[Nat, Nat], Nat]
			type input = Fun[Nat, signal]
			type evaluation = Fun[GateTerm[D], signal]
			type context = Fun[D, ConeContext[A]]
			type groups = Fun2[Nat, D, GroupOps[Nat]]
			type slots = Fun2[Prod[Nat, Nat], Nat, Nat]
			type price = SiteTensor[A, Fun[Nat, Real]]
			project := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀m:num. " +
					"∀B:(num → set(num)). " +
					"∀J:(num → prod(real, real)). " +
					"∀E:(D → cone_context(A)). " +
					"∀ψ:(num → num). " +
					"∀s t:(D → (num → num) → num).",
				Hypotheses: []string{"∀A B:set(D). A ∈ U ∧ A ⊆ B ⇒ B ∈ U",
					"probe_limit_extension(U, K, ν, «fresh», E, «id»)",
					"∀i:D. ∀x:(num → num). " +
						"    x ∈ indexed_functions({c:num | c < m}, λc:num. 0, B) ⇒ ψ(s(i, x)) = t(i, x)"},
				Conclusion: "«projected» ∈ U",
				Abbrev: Abbrev{
					{Name: "extensions", Text: "{i:D | cone_extension(K(i), ν(i), «fresh»(i), E(i), λx:num. x)}"},
					{Name: "projected", Text: "{i:D | " +
						"    ∀x:(num → num). x ∈ cone_assignments(E(i)) ⇒ ψ(«carry»(s, i, x)) = «carry»(t, i, x)}"},
				},
			}, func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				m *Expr[Nat],
				B *Arrow2[Nat, Nat, Bool],
				J *Arrow[Nat, Prod[Real, Real]],
				E *Arrow[D, ConeContext[A]],
				ψ *Arrow[Nat, Nat],
				s, t *Expr[signal],
				upward, extension, projection Fact,
			) {
				assignments := arg.Have(
					"The fresh assignments are exactly the input words",
					"∀i:D. cone_assignments(«fresh»(i)) = indexed_functions({c:num | c < m}, λc:num. 0, B)",
					Simp(
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(convolution_window.FreshContextDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeAlphabetDef)),
					Basic())
				compatible := arg.Have(
					"Pulling back an assignment to the original inputs preserves the projection",
					Statement{
						Binders: "∀i:D. ∀x:(num → num).",
						Hypotheses: []string{
							"cone_extension(K(i), ν(i), «fresh»(i), E(i), λy:num. y)",
							"x ∈ cone_assignments(E(i))",
						},
						Conclusion: "ψ(«carry»(s, i, x)) = «carry»(t, i, x)"},
					Derive(func(point *Argument) {
						i := point.FixAs[D]("i")
						x := point.FixAs[Fun[Nat, Nat]]("x")
						valid := point.Assume()
						point.Do(Simp(Fwd(probe_limit.ProbeLimitCarryDef)))
						point.Show(
							"The restricted word belongs to the original alphabet",
							By(
								projection.At(i, point.TermAs[Fun[Nat, Nat]]("cone_assignment_pull(m, λy:num. y, x)")),
								assignments.At(i),
								valid,
								cone_context.ConeExtensionPull.At(
									K.Apply(i),
									point.TermAs[Fun[A, Real]]("ν(i)"),
									point.TermAs[ConeContext[A]]("«fresh»(i)"),
									E.Apply(i),
									point.TermAs[Fun[Nat, Nat]]("λy:num. y"),
									x)))
					}))
				large := arg.Have(
					"Agreement holds on the entire set of valid extensions",
					"«extensions» ⊆ «projected»",
					BySets(compatible))
				arg.Show(
					"The agreement set belongs to the ultrafilter",
					By(
						upward.At(arg.TermAs[Set[D]]("«extensions»"), arg.TermAs[Set[D]]("«projected»")),
						large,
						extension,
						probe_limit.ProbeLimitExtensionDef.At(
							U, K, ν, arg.TermAs[context]("«fresh»"), E, arg.TermAs[Fun2[D, Nat, Nat]]("«id»"))))
			})
			transport := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C E:(D → cone_context(A)). " +
					"∀g:(num → num). " +
					"∀F:(D → cone_probe(A)). " +
					"∀s:(D → (num → num) → num).",
				Hypotheses: []string{"probe_limit_system(U, K, ν, p)",
					"probe_limit_extension(U, K, ν, C, E, «id»)",
					"probe_limit_supplied(U, K, ν, p, C, F, «read»(g, s))"},
				Conclusion: "probe_limit_supplied(U, K, ν, p, E, F, «read»(g, probe_limit_carry(C, «id», s)))",
			}, func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, price, Real],
				C, E *Expr[context],
				g *Arrow[Nat, Nat],
				F *Arrow[D, ConeProbe[A]],
				s *Expr[signal],
				system, extension, supplied Fact,
			) {
				arg.Have(
					"Carry the supplied reading along the extension",
					"probe_limit_supplied(U, K, ν, p, E, F, probe_limit_carry(C, «id», «read»(g, s)))",
					By(system, extension, supplied, probe_limit.ProbeLimitSupplyExtension))
				arg.Show(
					"Reading the carried argument gives the same function",
					Unfold(probe_limit.ProbeLimitCarryDef))
			})
			inverse := ctx.Lemma(Statement{
				Binders: "∀O:set(P). ∀r:num. ∀N:set(num). ∀σ:(P → num → num).",
				Hypotheses: []string{"∀i:num. i ∈ N ⇒ ∃w:P. ∃k:num. w ∈ O ∧ k < r ∧ σ(w, k) = i",
					"∀w:P. " +
						"    w ∈ O ⇒ " +
						"    ∀k:num. " +
						"        k < r ⇒ σ(w, k) ∈ N ∧ (∀v:P. ∀c:num. v ∈ O ∧ c < r ∧ σ(w, k) = σ(v, c) ⇒ w = v ∧ k = c)"},
				Conclusion: "∃A:(num → P). ∃H:(num → num). " +
					"    (∀i:num. i ∈ N ⇒ A(i) ∈ O ∧ H(i) < r ∧ σ(A(i), H(i)) = i) ∧ " +
					"    (∀w:P. w ∈ O ⇒ ∀k:num. k < r ⇒ A(σ(w, k)) = w ∧ H(σ(w, k)) = k)",
			}, func(
				arg *Argument,
				O *Expr[Set[P]],
				r *Expr[Nat],
				N *Expr[Set[Nat]],
				σ *Arrow2[P, Nat, Nat],
				cover, unique Fact,
			) {
				A, prime := arg.ObtainAs[Fun[Nat, P]](
					"Choose a prime over each used address",
					"∃A:(num → P). ∀i:num. i ∈ N ⇒ ∃k:num. A(i) ∈ O ∧ k < r ∧ σ(A(i), k) = i",
					By(cover))
				H, right := arg.ObtainAs[Fun[Nat, Nat]](
					"Choose the physical position in that prime",
					"∃H:(num → num). ∀i:num. i ∈ N ⇒ A(i) ∈ O ∧ H(i) < r ∧ σ(A(i), H(i)) = i",
					By(prime))
				arg.Take(A)
				arg.Take(H)
				arg.Show(
					"The choices give inverse coordinates",
					SplitConj(
						Case(
							"Every used address is recovered",
							By(right)),
						Case(
							"Joint injectivity recovers both local coordinates",
							Derive(func(pair *Argument) {
								w := pair.FixAs[P]("w")
								inO := pair.Assume()
								k := pair.FixAs[Nat]("k")
								active := pair.Assume()
								pair.Show(
									"Compare with the chosen pair at this address",
									By(unique.At(w, k), right.At(σ.Apply(w, k)), active, inO))
							}))))
			})

			return ctx.Theorem(headline, func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, price, Real],
				O *Expr[Set[P]],
				r, n, m *Expr[Nat],
				I *Expr[Prod[Real, Real]],
				Q *Expr[GroupOps[Nat]],
				q, M, h, e *Expr[Real],
				B *Arrow2[Nat, Nat, Bool],
				J *Arrow[Nat, Prod[Real, Real]],
				d *Arrow[Nat, Real],
				S0 *Arrow[Nat, Prod[Real, Real]],
				l0 *Expr[input],
				t0 *Expr[GateTerm[D]],
				Z1 *Expr[groups],
				S *Arrow[Nat, Prod[Real, Real]],
				l1 *Expr[input],
				N *Expr[Set[Nat]],
				t1 *Arrow[P, GateTerm[D]],
				σ *Arrow2[P, Nat, Nat],
				ρ *Arrow2[P, GateTerm[D], GateTerm[D]],
				a *Arrow[Nat, P],
				j *Arrow[Nat, Nat],
				L *Arrow[P, Nat],
				D2 *Arrow2[P, Nat, Nat],
				V, R, X *Arrow[P, GroupOps[Nat]],
				Y *Arrow2[P, Nat, GroupOps[Nat]],
				τ, ι, κ *Expr[Fun3[P, Nat, Nat, Nat]],
				V1, G *Arrow2[P, Nat, GroupOps[Nat]],
				l *Arrow[P, input],
				T *Arrow[P, GateTerm[D]],
				b *Arrow2[P, Nat, slots],
				ψ, χ *Expr[Fun3[P, Nat, Nat, Nat]],
				u *Arrow[P, slots],
				ω, φ *Arrow2[P, Nat, Nat],
				system, interval, group, finite, height, loss, alphabet, single, product, formed, singleGroup, singleSector, floor, cover, output, primes Fact,
			) {
				const leafConditions = 20
				readPrime := func(at *Argument, w *Expr[P], inO Fact) []Fact {
					return at.Conjuncts(
						GroupPremises(inO, primes.At(w)),
						"Relabel each leaf by its address",
						"Relabel the child of a map",
						"Relabel both summands",
						"Relabel both inputs to a gate",
						"The field reading is abelian",
						"The field reading is finite",
						"The product group is abelian",
						"The product group is finite",
						"The refined group is abelian",
						"The refined group is finite",
						"The total projects to the common group",
						"The field projection lands in the product group",
						"There is a principal slot",
						"The root length respects the scale",
						"The local refinement is formed",
						"The refined root has its prescribed group",
						"The refined root has the output sector",
						"The local product tree is formed",
						"The product root has its prescribed group",
						"The product root has the output sector",
						"Every physical leaf has a unique address and the specified readings",
						"Every marked position reads the slot sum",
						"Projections and supplies propagate from the leaves to the root")
				}

				unique := arg.Have(
					"Only one prime and position can supply an address",
					Statement{
						Binders:    "∀w:P.",
						Hypotheses: []string{"w ∈ O"},
						Conclusion: "∀k:num. " +
							"    k < r ⇒ σ(w, k) ∈ N ∧ (∀v:P. ∀c:num. v ∈ O ∧ c < r ∧ σ(w, k) = σ(v, c) ⇒ w = v ∧ k = c)"},
					Derive(func(at *Argument) {
						w := at.FixAs[P]("w")
						inO := at.Assume()
						leaves := readPrime(at, w, inO)[leafConditions]
						k := at.FixAs[Nat]("k")
						active := at.Assume()
						at.Show(
							"Use joint injectivity on the active leaves",
							By(active, leaves.At(k)))
					}))
				_, _, chosen := arg.Obtain2As[Fun[Nat, P], Fun[Nat, Nat]](
					"Decode each global address into its prime and physical leaf",
					"∃A:(num → P). ∃H:(num → num). "+
						"    (∀i:num. i ∈ N ⇒ A(i) ∈ O ∧ H(i) < r ∧ σ(A(i), H(i)) = i) ∧ "+
						"    (∀w:P. w ∈ O ⇒ ∀k:num. k < r ⇒ A(σ(w, k)) = w ∧ H(σ(w, k)) = k)",
					By(cover, unique, inverse))
				decoded := arg.Conjuncts(
					chosen,
					"Every used address has a preimage",
					"The coordinates return the original leaf")
				Z, groupTable := arg.LetAs[groups]("Z", "λi:num. λx:D. G(A(i), H(i))")
				g, inputTable := arg.LetAs[input]("g", "λi:num. l(A(i), H(i))")
				supplied := arg.Have(
					"Read both global tables at the same physical leaf",
					"∀i:num. i ∈ N ⇒ «fieldSupply»(i) ∧ (∀z:real. «refinedSupply»(Z, g, z, i))",
					Derive(func(at *Argument) {
						i := at.FixAs[Nat]("i")
						used := at.Assume()
						preimage := at.Conjuncts(
							GroupPremises(used, decoded[0].At(i)),
							"The address comes from an allowed prime",
							"The position is active",
							"Its global address is the given one")
						leaves := readPrime(at, at.TermAs[P]("A(i)"), preimage[0])[leafConditions]
						at.Show(
							"Substitute the address and its group and sector",
							By(used, decoded[0].At(i), leaves.At(at.TermAs[Nat]("H(i)")), inputTable, groupTable))
					}))
				fieldFloor := arg.Have(
					"All global product inputs are supplied at the origin",
					"∀i:num. i ∈ N ⇒ «fieldSupply»(i)",
					By(supplied))
				temper := arg.Have(
					"All refined inputs are tempered and supplied along the gradient",
					"∀z:real. ∀i:num. i ∈ N ⇒ «refinedSupply»(Z, g, z, i)",
					By(supplied))
				ultra := arg.Have(
					"The limit is taken along an ultrafilter",
					"ultra_on(U)",
					By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
				upward := arg.Have(
					"A set containing an ultrafilter member belongs to the ultrafilter",
					"∀A B:set(D). A ∈ U ∧ A ⊆ B ⇒ B ∈ U",
					By(ultra, ultrafilter.UltraOnDef.At(U)))

				rows := arg.Have(
					"Each output reads its marked position after relabeling the leaves",
					Statement{
						Binders:    "∀o:num.",
						Hypotheses: []string{"o < n"},
						Conclusion: "«slotData»(Z, a(o), j(o)) ∧ " +
							"«temperature»(Z, g, a(o)) ∧ " +
							"«totalMatch»(Z, g, a(o)) ∧ " +
							"«productMatch»(Z, g, a(o))",
					},
					Derive(func(row *Argument) {
						o := row.FixAs[Nat]("o")
						selected := row.Assume()
						w, prime := row.LetAs[P]("w", "a(o)")
						location := row.Have(
							"The chosen position belongs to this prime",
							"w ∈ O ∧ j(o) < L(w)",
							By(Normalized, prime, output.At(o), selected))
						position := row.Conjuncts(
							location,
							"The prime is present",
							"The marked position is active")
						inO, marked := position[0], position[1]
						data := readPrime(row, w, inO)
						leaf, mapNode, sum, gate := data[0], data[1], data[2], data[3]
						abelianR, finiteR := data[4], data[5]
						abelianV, finiteV := data[6], data[7]
						abelianX, finiteX := data[8], data[9]
						totalHom, fieldHom := data[10], data[11]
						lengthPositive, lengthBound := data[12], data[13]
						localFormed, localGroup, localSector := data[14], data[15], data[16]
						productFormed, productGroup, productSector := data[17], data[18], data[19]
						leaves, coordinates, propagation := data[leafConditions], data[21], data[22]
						refinedTable := row.Have(
							"The refined table agrees with the physical groups and sectors",
							"∀k:num. k ∈ «leaves» ⇒ σ(w, k) ∈ N ∧ Z(σ(w, k)) = (λi:D. G(w, k)) ∧ S(σ(w, k)) = S₀(k)",
							Derive(func(at *Argument) {
								k := at.FixAs[Nat]("k")
								active := at.Assume()
								at.Show(
									"Decode the address to read the refined group",
									BySets(inO, decoded[1].At(w, k), leaves.At(k), groupTable, active))
							}))
						productTable := row.Have(
							"The product table agrees on the same addresses",
							"∀k:num. k ∈ «leaves» ⇒ σ(w, k) ∈ N ∧ Z₁(σ(w, k)) = (λi:D. V₁(w, k)) ∧ S(σ(w, k)) = S₀(k)",
							Derive(func(at *Argument) {
								k := at.FixAs[Nat]("k")
								active := at.Assume()
								at.Show(
									"Read the group and sector at the product address",
									BySets(leaves.At(k), active))
							}))
						address := row.TermAs[Fun[Nat, Nat]]("σ(w)")
						rename := row.TermAs[Fun[GateTerm[D], GateTerm[D]]]("ρ(w)")
						physical := row.TermAs[Set[Nat]]("«leaves»")
						refined := row.TermAs[groups]("«refined»(w)")
						field := row.TermAs[groups]("«field»(w)")
						root := row.Have(
							"The relabeled refinement has the prescribed root group and sector",
							"term_formed(U, Z, S, N, «root»(w)) ∧ "+
								"term_group(Z, «root»(w)) = (λi:D. X(w)) ∧ "+
								"term_sector(S, «root»(w)) = I",
							By(
								leaf,
								mapNode,
								sum,
								gate,
								refinedTable,
								localFormed,
								localGroup,
								localSector,
								term_circuit.TermRelabelFormed.At(address, rename, U, refined, Z, S0, S, physical, N, T.Apply(w))))
						target := row.Have(
							"The relabeled product has the same sector",
							"term_group(Z₁, «target»(w)) = (λi:D. V(w)) ∧ term_sector(S, «target»(w)) = I",
							By(
								leaf,
								mapNode,
								sum,
								gate,
								productTable,
								productFormed,
								productGroup,
								productSector,
								term_circuit.TermRelabelFormed.At(address, rename, U, field, Z1, S0, S, physical, N, t1.Apply(w))))

						refinedRealization := row.Have(
							"Pull the refined realization back to the physical tree",
							Statement{
								Binders:    "∀C E:(D → cone_context(A)). ∀f:(gate_term(D) → D → (num → num) → num).",
								Hypotheses: []string{"«global»(C, E, Z, g, f, «root»(w))"},
								Conclusion: "«realized»(E, «refined»(w), «carried»(C, l(w)), «localize»(w, f), T(w))"},
							Derive(func(at *Argument) {
								at.FixAs[context]("C")
								E := at.FixAs[context]("E")
								f := at.FixAs[evaluation]("f")
								realized := at.Assume()
								aligned := at.Have(
									"The decoded leaf supplies the same carried input",
									Statement{
										Binders:    "∀k:num.",
										Hypotheses: []string{"k ∈ «leaves»"},
										Conclusion: "probe_limit_carry(C, «id», g(σ(w, k))) = probe_limit_carry(C, «id», l(w, k))"},
									Derive(func(pos *Argument) {
										k := pos.FixAs[Nat]("k")
										active := pos.Assume()
										pos.Show(
											"The inverse selects this prime and position",
											BySets(decoded[1].At(w, k), inO, inputTable, active))
									}))
								at.Show(
									"Read every node through the relabeling",
									By(
										leaf,
										mapNode,
										sum,
										gate,
										refinedTable,
										localFormed,
										aligned,
										realized,
										term_circuit.TermRelabelRealization.At(
											address,
											rename,
											U,
											K,
											ν,
											p,
											E,
											refined,
											Z,
											S0,
											S,
											physical,
											N,
											at.TermAs[input]("«carried»(C, l(w))"),
											at.TermAs[input]("«carried»(C, g)"),
											f,
											T.Apply(w))))
							}))
						productRealization := row.Have(
							"Pull the product realization back to the physical tree",
							Statement{
								Binders:    "∀C E:(D → cone_context(A)). ∀f:(gate_term(D) → D → (num → num) → num).",
								Hypotheses: []string{"«global»(C, E, Z₁, l₁, f, «target»(w))"},
								Conclusion: "«realized»(E, «field»(w), «carried»(C, «product»(w)), «localize»(w, f), t₁(w))"},
							Derive(func(at *Argument) {
								at.FixAs[context]("C")
								E := at.FixAs[context]("E")
								f := at.FixAs[evaluation]("f")
								realized := at.Assume()
								aligned := at.Have(
									"The product input is read at the global address",
									Statement{
										Binders:    "∀k:num.",
										Hypotheses: []string{"k ∈ «leaves»"},
										Conclusion: "probe_limit_carry(C, «id», l₁(σ(w, k))) = probe_limit_carry(C, «id», l₁(σ(w, k)))"},
									Basic())
								at.Show(
									"Read every node through the relabeling",
									By(
										leaf,
										mapNode,
										sum,
										gate,
										productTable,
										productFormed,
										aligned,
										realized,
										term_circuit.TermRelabelRealization.At(
											address,
											rename,
											U,
											K,
											ν,
											p,
											E,
											field,
											Z1,
											S0,
											S,
											physical,
											N,
											at.TermAs[input]("«carried»(C, «product»(w))"),
											at.TermAs[input]("«carried»(C, l₁)"),
											f,
											t1.Apply(w))))
							}))

						fresh := row.TermAs[context]("«fresh»")
						identity := row.TermAs[Fun2[D, Nat, Nat]]("«id»")
						propagate := func(at *Argument, C, E *Expr[context], s *Expr[input], extension, local Fact) []Fact {
							valid := at.Have(
								"The target of the extension is a limit context",
								"probe_limit_context(U, K, ν, E)",
								By(ultra, extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, identity)))
							return at.Conjuncts(
								GroupPremises(valid, local, propagation.At(E, s, at.TermAs[evaluation]("«localize»(w, f)"))),
								"The total projects to the singleton",
								"The field reading projects to the local product tree",
								"The leaf slot bounds give the root slot bounds")
						}
						static := Case(
							"The groups, slot sum and marked reading are preserved",
							By(
								abelianR,
								abelianV,
								abelianX,
								finiteR,
								finiteV,
								finiteX,
								lengthPositive,
								marked,
								coordinates.At(j.Apply(o)),
								lengthBound,
								target,
								root,
								totalHom,
								fieldHom))
						temperature := Case(
							"Transport every physical slot supply along the extension",
							Derive(func(at *Argument) {
								z := at.FixAs[Real]("z")
								E := at.FixAs[context]("E")
								f := at.FixAs[evaluation]("f")
								laws := at.Conjuncts(
									at.Assume(),
									"The gradient context extends",
									"The relabeled refinement is realized")
								base := at.TermAs[context]("«base»(z)")
								provided := at.Have(
									"Each carried leaf keeps its input slots",
									"«leafSupply»(w, E, «carried»(«base»(z), l(w)), z)",
									Derive(func(pos *Argument) {
										k := pos.FixAs[Nat]("k")
										active := pos.Assume()
										pos.FixAs[Prod[Nat, Nat]]("v")
										slot := pos.Assume()
										pos.Show(
											"Carry the supplied slot at this leaf",
											By(
												system,
												laws[0],
												active,
												slot,
												leaves.At(k),
												At(
													transport,
													U,
													K,
													ν,
													p,
													base,
													E,
													pos.TermAs[Fun[Nat, Nat]]("b(w, k, v)"),
													pos.TermAs[Fun[D, ConeProbe[A]]]("«leafTap»(w, k, z, v)"),
													pos.TermAs[signal]("l(w, k)"))))
									}))
								local := at.Have(
									"The carried refinement realizes the physical tree",
									"«realized»(E, «refined»(w), «carried»(«base»(z), l(w)), «localize»(w, f), T(w))",
									By(laws[1], refinedRealization.At(base, E, f)))
								implications := propagate(
									at, base, E, at.TermAs[input]("«carried»(«base»(z), l(w))"), laws[0], local)
								at.Show(
									"Apply the root bound at this displacement",
									By(provided, implications[2].At(z)))
							}))

						totalMatch := Case(
							"Project the total at the origin",
							Derive(func(at *Argument) {
								E := at.FixAs[context]("E")
								f := at.FixAs[evaluation]("f")
								f1 := at.FixAs[evaluation]("f₁")
								laws := at.Conjuncts(
									at.Assume(),
									"The fresh context extends",
									"The refined tree is realized",
									"The singleton tree is realized")
								local := at.Have(
									"Read the refinement on physical leaves",
									"«realized»(E, «refined»(w), «carried»(«fresh», l(w)), «localize»(w, f), T(w))",
									By(laws[1], refinedRealization.At(fresh, E, f)))
								agreement := at.Have(
									"The total agrees leaf by leaf in the extension",
									"«agree»(E, ψ(w), «carried»(«fresh», l(w)), «carried»(«fresh», l₀))",
									Derive(func(pos *Argument) {
										k := pos.FixAs[Nat]("k")
										active := pos.Assume()
										baseCase := pos.Have(
											"Check the total on every original assignment",
											Statement{
												Binders:    "∀i:D. ∀x:(num → num).",
												Hypotheses: []string{"x ∈ indexed_functions({c:num | c < m}, λc:num. 0, B)"},
												Conclusion: "ψ(w, k, l(w, k, i, x)) = l₀(k, i, x)"},
											Derive(func(word *Argument) {
												word.FixAs[D]("i")
												word.FixAs[Fun[Nat, Nat]]("x")
												valid := word.Assume()
												word.Show(
													"Use the given projection at this leaf",
													By(active, leaves.At(k), valid))
											}))
										pos.Show(
											"Restrict assignments along the extension",
											By(
												upward,
												laws[0],
												baseCase,
												At(project, U, K, ν, m, B, J, E,
													pos.TermAs[Fun[Nat, Nat]]("ψ(w, k)"), pos.TermAs[signal]("l(w, k)"), pos.TermAs[signal]("l₀(k)"))))
									}))

								implications := propagate(
									at, fresh, E, at.TermAs[input]("«carried»(«fresh», l(w))"), laws[0], local)
								at.Show(
									"Propagate agreement to the total at height h",
									By(laws[2], agreement, implications[0].At(at.TermAs[input]("«carried»(«fresh», l₀)"), f1)))
							}))
						fieldMatch := Case(
							"Project the field reading at the origin",
							Derive(func(at *Argument) {
								E := at.FixAs[context]("E")
								f := at.FixAs[evaluation]("f")
								f1 := at.FixAs[evaluation]("f₁")
								laws := at.Conjuncts(
									at.Assume(),
									"The fresh context extends",
									"The refined tree is realized",
									"The product tree is realized")
								local := at.Have(
									"Read the refinement on physical leaves",
									"«realized»(E, «refined»(w), «carried»(«fresh», l(w)), «localize»(w, f), T(w))",
									By(laws[1], refinedRealization.At(fresh, E, f)))
								agreement := at.Have(
									"The field reading agrees leaf by leaf in the extension",
									"«agree»(E, χ(w), «carried»(«fresh», l(w)), «carried»(«fresh», «product»(w)))",
									Derive(func(pos *Argument) {
										k := pos.FixAs[Nat]("k")
										active := pos.Assume()
										baseCase := pos.Have(
											"Check the field reading on every original assignment",
											Statement{
												Binders:    "∀i:D. ∀x:(num → num).",
												Hypotheses: []string{"x ∈ indexed_functions({c:num | c < m}, λc:num. 0, B)"},
												Conclusion: "χ(w, k, l(w, k, i, x)) = «product»(w, k, i, x)"},
											Derive(func(word *Argument) {
												word.FixAs[D]("i")
												word.FixAs[Fun[Nat, Nat]]("x")
												valid := word.Assume()
												word.Show(
													"Use the given projection at this leaf",
													By(active, leaves.At(k), valid))
											}))
										pos.Show(
											"Restrict assignments along the extension",
											By(
												upward,
												laws[0],
												baseCase,
												At(
													project,
													U,
													K,
													ν,
													m,
													B,
													J,
													E,
													pos.TermAs[Fun[Nat, Nat]]("χ(w, k)"),
													pos.TermAs[signal]("l(w, k)"),
													pos.TermAs[signal]("«product»(w, k)"))))
									}))
								productLocal := at.Have(
									"Read the product tree on the same physical leaves",
									"«realized»(E, «field»(w), «carried»(«fresh», «product»(w)), «localize»(w, f₁), t₁(w))",
									By(laws[2], productRealization.At(fresh, E, f1)))
								implications := propagate(
									at, fresh, E, at.TermAs[input]("«carried»(«fresh», l(w))"), laws[0], local)
								at.Show(
									"Propagate agreement to the field reading at height h",
									By(
										productLocal,
										agreement,
										implications[1].At(
											at.TermAs[input]("«carried»(«fresh», «product»(w))"), at.TermAs[evaluation]("«localize»(w, f₁)"))))
							}))

						row.Show(
							"Check the slot laws and both root comparisons",
							SplitConj(
								Case(
									"The slot bounds and the singleton comparison hold",
									SplitConj(
										Case(
											"The marked tree has the required format and supply",
											SplitConj(static, temperature)),
										totalMatch)),
								fieldMatch))
					}))
				curves := RawSlotCurveBounds.At(
					U,
					K,
					ν,
					p,
					Z,
					S,
					g,
					N,
					arg.TermAs[Fun[Nat, GateTerm[D]]]("λk:num. «root»(a(k))"),
					n,
					I,
					Q,
					arg.TermAs[Fun[Nat, Nat]]("λk:num. L(a(k))"),
					j,
					arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. X(a(k))"),
					arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. Y(a(k), j(k))"),
					arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. R(a(k))"),
					arg.TermAs[Op[Nat]]("λk:num. ω(a(k))"),
					arg.TermAs[Op[Nat]]("λk:num. φ(a(k))"),
					arg.TermAs[Op[Nat]]("λk:num. κ(a(k), j(k))"),
					arg.TermAs[Op[Nat]]("λk:num. τ(a(k), j(k))"),
					arg.TermAs[Op[Nat]]("λk:num. ι(a(k), j(k))"),
					arg.TermAs[Fun[Nat, slots]]("λk:num. u(a(k))"),
					q,
					M,
					h,
					e,
					m,
					B,
					J,
					d,
					arg.TermAs[Fun[Nat, GroupOps[Nat]]]("λk:num. V(a(k))"),
					Z1,
					l1,
					arg.TermAs[Fun[Nat, GateTerm[D]]]("«targets»"),
					S0,
					l0,
					arg.TermAs[Set[Nat]]("«leaves»"),
					t0)
				arg.Show(
					"Apply the curve bounds to the common table and the chosen positions",
					By(
						system,
						interval,
						group,
						finite,
						height,
						loss,
						alphabet,
						temper,
						single,
						product,
						floor,
						fieldFloor,
						singleGroup,
						singleSector,
						rows,
						curves))
			})
		}),
})}
