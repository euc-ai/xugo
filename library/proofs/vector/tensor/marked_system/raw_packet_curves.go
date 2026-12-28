package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketCurves compares the literal quotient of a raw packet with all its
// residue digits. At a pitch below the threshold of the prime windows, the
// quotient tree of a zero-scale realization of the label and the convolution
// trees of the active primes are read on one numbering of the digits, and
// the two readings give convex cost curves in the gradient: the quotient
// curve starts below the realization's budget, the field curve above the
// packet weight less the loss of the shares, and the two agree beyond a
// gradient threshold.
var RawPacketCurves = rawPacketCurvesThm{family.Add(registry.ProofEntry{
	Name: "RawPacketCurves",
	Key:  "prop_cb550cea8b0762a8",
	Build: family.Sections(Statement{
		Binders: "∀x:real.",
		Conclusion: "∃c e:real. " +
			"    &0 < c ∧ " +
			"    &0 < e ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀K:field_ops(complex). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀t:(num → real). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀G p d a₁ a₂ u:num. " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀B:tree_packet. " +
			"    ∀T:set(num). " +
			"    ∀M:num. " +
			"    ∀O:set(set(complex)). " +
			"    ∀L:window_test. " +
			"    ∀X:group_ops(num). " +
			"    ∀φ:((num → int) → num). " +
			"    ∀β:(num → num → num). " +
			"    ∀f:((num → complex) → num). " +
			"    ∀Y:(prod(num, num) → real). " +
			"    ∀h ε R:real. " +
			"        raw_prime_frame(K, Θ, x, G, δ, μ, B, p, d, T, a₁, a₂, u, M, O) ∧ " +
			"        &0 < calibration_pitch(G) ∧ " +
			"        calibration_pitch(G) ≤ e ∧ " +
			"        window_zero_cost(H, K, Θ, V, C) ∧ " +
			"        zero_scale_realization(H, K, Θ, V, C, x, G, δ, μ, B, t, Z, L, X, φ, β, f, h, Y) ∧ " +
			"        &0 ≤ h ∧ " +
			"        &0 ≤ «probeWidth»(G) ∧ " +
			"        (∀v w:(num → complex). " +
			"            v ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
			"            w ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
			"            f(v) = f(w) ⇒ " +
			"            (λi:num. v(i) - w(i)) ∈ " +
			"            digit_lattice(K, calibration_batch(G), raw_digits(K, G, p, d, M))) ∧ " +
			"        &1 ≤ R ∧ " +
			"        (∀q:set(complex). q ∈ O ⇒ &raw_digits(K, G, p, d, M, q) ≤ R) ∧ " +
			"        tree_shares(calibration_pitch(G), ε, window_tree_depth(x)) ⇒ " +
			"        ∃F D₁:(real → prod(num, num) → real). " +
			"            ultra_below(«commonFilter»(V, Z), F(&0), Y) ∧ " +
			"            ultra_below(«commonFilter»(V, Z), " +
			"                λi:prod(num, num). " +
			"                    (&calibration_batch(G) * «probeWidth»(G)) * " +
			"                    («packetWidth»(K, G, p, d, M) * h - " +
			"                        «packetWidth»(K, G, p, d, M) * " +
			"                        h * " +
			"                        (c * (&8 * &nf_degree(K))) * " +
			"                        (&1 / real_sqrt(&calibration_batch(G)) + calibration_pitch(G))), " +
			"                D₁(&0)) ∧ " +
			"            (∀s v a:real. " +
			"                &0 ≤ a ∧ a ≤ &1 ⇒ " +
			"                ultra_below(«commonFilter»(V, Z), " +
			"                    F((&1 - a) * s + a * v), " +
			"                    λi:prod(num, num). (&1 - a) * F(s, i) + a * F(v, i))) ∧ " +
			"            (∀s v a:real. " +
			"                &0 ≤ a ∧ a ≤ &1 ⇒ " +
			"                ultra_below(«commonFilter»(V, Z), " +
			"                    D₁((&1 - a) * s + a * v), " +
			"                    λi:prod(num, num). (&1 - a) * D₁(s, i) + a * D₁(v, i))) ∧ " +
			"            (∀z:real. " +
			"                ultra_below(«commonFilter»(V, Z), λi:prod(num, num). &0, D₁(z)) ∧ " +
			"                ultra_below(«commonFilter»(V, Z), " +
			"                    D₁(z), " +
			"                    λi:prod(num, num). " +
			"                        (h + «lossRate»(ε) * |z|) * " +
			"                        «probeWidth»(G) * " +
			"                        (&calibration_batch(G) * «packetWidth»(K, G, p, d, M)))) ∧ " +
			"            (∀z:real. " +
			"                &0 ≤ z ∧ " +
			"                &2 * (&(2 ^ (window_tree_depth(x) + 1)) * R) * h ≤ z ∧ " +
			"                &2 * «lossRate»(ε) * (&(2 ^ (window_tree_depth(x) + 1)) * R) ≤ &1 ⇒ " +
			"                ultra_equal(«commonFilter»(V, Z), F(z), D₁(z))))",
		Abbrev: Abbrev{
			{Name: "lossRate", Text: "λε:real. (&2 * &(window_tree_depth(x) + 1)) * ε"},
			{Name: "packetWidth", Text: "λK:field_ops(complex). λG p d M:num. " +
				"    &nf_degree(K) * raw_width(G, p, d, M)"},
			{Name: "probeWidth", Text: "λG:num. " +
				"    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "commonFilter", Text: "λV:set(set(num)). λZ:(num → window_system(num)). " +
				"    rescaled_system(V, Z).filter"},
			{Name: "digits", Text: "raw_digits(K, G, p, d, M)"},
			{Name: "integers", Text: "nf_integers(K).carrier"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "ideal", Text: "λq:set(complex). λk:num. batch_digit_ideal(K, q, calibration_batch(G), k)"},
			{Name: "lift", Text: "λj:num. λc:complex. λi:num. " +
				"    COND(i = rem(j, calibration_batch(G)), " +
				"        c * monoid_pow(complex_mul, &1, δ, div(j, calibration_batch(G))), " +
				"        &0)"},
			{Name: "letters", Text: "λD:field_ops(num). additive_group(field_ring(D))"},
			{Name: "slots", Text: "λq:set(complex). " +
				"λF:field_ops(num). " +
				"λθ:(complex → num). " +
				"λA Y:(num → group_ops(num)). " +
				"λπ τ ι₁:(num → num → num). " +
				"λV:(num → group_ops(num)). " +
				"λψ γ:(num → num → num → num). " +
				"    field_on(F) ∧ " +
				"    finite(F.carrier) ∧ " +
				"    card(F.carrier) = number_ideal_norm(field_ring(K), q) ∧ " +
				"    image(θ, «integers») = F.carrier ∧ " +
				"    (∀c d:complex. c ∈ «integers» ∧ d ∈ «integers» ⇒ (θ(c) = θ(d) ⇔ c - d ∈ q)) ∧ " +
				"    digit_grades(«digits»(q), K, q, calibration_batch(G), f, X, β, A, F, π) ∧ " +
				"    digit_truncations(«digits»(q), K, calibration_batch(G), δ, f, X, F, θ, A, Y, π, τ, ι₁) ∧ " +
				"    residue_codes(F, V, ψ, γ)"},
			{Name: "arity", Text: "2 ^ window_tree_depth(x) + 1"},
			{Name: "sectors", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "level", Text: "λq:set(complex). λa:num. div(«digits»(q), 2 ^ (a + 1))"},
			{Name: "length", Text: "λq:set(complex). λl:num. " +
				"    COND(l = 0, «level»(q, 0), «level»(q, window_tree_depth(x)))"},
			{Name: "rows", Text: "λi:num. «letters»(F(b(i)))"},
			{Name: "sets", Text: "λi:num. «rows»(i).carrier"},
			{Name: "choices", Text: "indexed_functions({i:num | i < m}, λi:num. 0, «sets»)"},
			{Name: "sector", Text: "λi:num. «sectors»(r(i))"},
			{Name: "gradient", Text: "λi:num. &j(i) / &«length»(b(i), r(i))"},
			{Name: "positions", Text: "∀i:num. " +
				"    i < m ⇒ b(i) ∈ O ∧ r(i) < «arity» ∧ j(i) < «length»(b(i), r(i)) ∧ ι(b(i), r(i), j(i)) = i"},
			{Name: "inverse", Text: "∀q:set(complex). ∀l z:num. " +
				"    q ∈ O ∧ l < «arity» ∧ z < «length»(q, l) ⇒ " +
				"    ι(q, l, z) < m ∧ b(ι(q, l, z)) = q ∧ r(ι(q, l, z)) = l ∧ j(ι(q, l, z)) = z"},
			{Name: "order", Text: "∀l:num. " +
				"    l ≤ 2 ^ window_tree_depth(x) ⇒ fst(«sectors»(l)) < snd(«sectors»(l))"},
			{Name: "slopes", Text: "∀i:num. " +
				"    i < m ⇒ " +
				"    abelian_group_on(«rows»(i)) ∧ " +
				"    finite(«sets»(i)) ∧ " +
				"    fst(«sector»(i)) < snd(«sector»(i)) ∧ " +
				"    &0 ≤ «gradient»(i) ∧ " +
				"    «gradient»(i) ≤ &1 - &1 / R"},
			{Name: "addresses", Text: "λq:set(complex). λl:num. ∀z:num. " +
				"    z < «length»(q, l) ⇒ " +
				"    ι(q, l, z) < m ∧ " +
				"    «sector»(ι(q, l, z)) = «sectors»(l) ∧ " +
				"    «gradient»(ι(q, l, z)) = &z / &«length»(q, l)"},
			{Name: "divisors", Text: "∀q:set(complex). ∀l:num. " +
				"    q ∈ O ∧ l ≤ window_far_leaves(x) ⇒ " +
				"    «length»(q, l) = div(«digits»(q), COND(l = 0, 2, 2 * window_far_leaves(x)))"},
			{Name: "batch", Text: "λk b:num. batch_apply(calibration_batch(G), μ(k), B.decode(k, b))"},
			{Name: "value", Text: "λk b:num. φ(batch_coordinates(K, «batch»(k, b)))"},
			{Name: "entry", Text: "λq:set(complex). λl t z:num. v(ι(q, l, z), t)"},
			{Name: "coeff", Text: "λq:set(complex). λl t z:num. η(q, «entry»(q, l, t, z))"},
			{Name: "residual", Text: "λq:set(complex). λl t i:num. " +
				"    «batch»(l, t, i) - " +
				"    module_sum(complex_add, " +
				"        &0, " +
				"        {z:num | z < «length»(q, l)}, " +
				"        λz:num. «lift»(z, «coeff»(q, l, t, z), i))"},
			{Name: "matched", Text: "λq:set(complex). λl t:num. " +
				"    (λi:num. «residual»(q, l, t, i)) ∈ «ideal»(q, «length»(q, l))"},
			{Name: "reps", Text: "∀q:set(complex). ∀t:num. " +
				"    q ∈ O ∧ t ∈ F(q).carrier ⇒ η(q, t) ∈ «integers» ∧ θ(q, η(q, t)) = t"},
			{Name: "alphabet", Text: "∀i t:num. i < m ∧ t ∈ B.letters(r(i)) ⇒ v(i, t) ∈ F(b(i)).carrier"},
			{Name: "expansion", Text: "∀q:set(complex). ∀l t:num. " +
				"    q ∈ O ∧ l < «arity» ∧ t ∈ B.letters(l) ⇒ «matched»(q, l, t)"},
			{Name: "decoding", Text: "∀u:(num → num). " +
				"    u ∈ «choices» ⇒ " +
				"    (∀l:num. " +
				"        l < «arity» ⇒ a(u, l) ∈ B.letters(l) ∧ «value»(l, a(u, l)) = f(«batch»(l, a(u, l)))) ∧ " +
				"    (∀i:num. i < m ⇒ v(i, a(u, r(i))) = u(i))"},
			{Name: "locality", Text: "∀l:num. ∀u w:(num → num). " +
				"    l < «arity» ∧ " +
				"    u ∈ «choices» ∧ " +
				"    w ∈ «choices» ∧ " +
				"    (∀i:num. i < m ∧ «sector»(i) = «sectors»(l) ⇒ u(i) = w(i)) ⇒ " +
				"    a(u, l) = a(w, l)"},
			{Name: "coding", Text: "λq:set(complex). λl:num. ∀i:prod(num, num). ∀u:(num → num). " +
				"    u ∈ «choices» ⇒ " +
				"    y(σ(q, l), i, u) ∈ W(q, «length»(q, l)).carrier ∧ " +
				"    (∀z:num. z < «length»(q, l) ⇒ ψ(q, «length»(q, l), y(σ(q, l), i, u), z) = u(ι(q, l, z)))"},
			{Name: "integralWord", Text: "λq:set(complex). λl:num. ∀t:num. " +
				"    t ∈ B.letters(l) ⇒ " +
				"    «batch»(l, t) ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
				"    (∀z:num. " +
				"        z < «length»(q, l) ⇒ " +
				"        «coeff»(q, l, t, z) ∈ «integers» ∧ θ(q, «coeff»(q, l, t, z)) = «entry»(q, l, t, z)) ∧ " +
				"    «matched»(q, l, t)"},
			{Name: "recovers", Text: "λq:set(complex). λl:num. ∀u:(num → num). " +
				"    u ∈ «choices» ⇒ " +
				"    a(u, l) ∈ B.letters(l) ∧ " +
				"    (∀z:num. z < «length»(q, l) ⇒ «entry»(q, l, a(u, l), z) = u(ι(q, l, z)))"},
			{Name: "leafData", Text: "λq:set(complex). λk:num. " +
				"    leaf_letters(«length»(q, k), " +
				"        m, " +
				"        «rows», " +
				"        «sector», " +
				"        «gradient», " +
				"        «sectors»(k), " +
				"        ι(q, k), " +
				"        B.letters(k), " +
				"        «entry»(q, k), " +
				"        λx:(num → num). a(x, k), " +
				"        W(q, «length»(q, k)), " +
				"        ψ(q, «length»(q, k)), " +
				"        y(σ(q, k))) ∧ " +
				"    letter_digits(«length»(q, k), " +
				"        K, " +
				"        q, " +
				"        calibration_batch(G), " +
				"        δ, " +
				"        θ(q), " +
				"        B.letters(k), " +
				"        «batch»(k), " +
				"        η(q), " +
				"        «entry»(q, k))"},
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "groups", Text: "λi:prod(num, num). X"},
			{Name: "family", Text: "λk:num. «groups»"},
			{Name: "leaves", Text: "{k:num | k < «arity»}"},
			{Name: "tree", Text: "tree_gate(calibration_pitch(G), " +
				"    window_tree_depth(x), " +
				"    β, " +
				"    X, " +
				"    λs k:num. β, " +
				"    λs k:num. X)"},
			{Name: "packed", Text: "λa:((num → num) → num → num). λk:num. λi:prod(num, num). λy:(num → num). " +
				"    «value»(k, a(y, k))"},
			{Name: "fresh", Text: "λi:prod(num, num). fresh_context(«field»(i), m, «sets», «sector»)"},
			{Name: "base", Text: "λz:real. λi:prod(num, num). " +
				"    cone_place(«fresh»(i), λt:num. depth_site(-«gradient»(t) * z))"},
			{Name: "factor", Text: "&(2 ^ (window_tree_depth(x) + 1))"},
			{Name: "loss", Text: "&2 * &(window_tree_depth(x) + 1) * ε"},
			{Name: "circuit", Text: "λq:set(complex). λn:num. " +
				"    tree_gate(calibration_pitch(G), " +
				"        window_tree_depth(x), " +
				"        γ(q, «level»(q, 0)), " +
				"        W(q, n), " +
				"        λs k:num. γ(q, «level»(q, suc(s))), " +
				"        λs k:num. W(q, «level»(q, s)))"},
			{Name: "vectorLeaves", Text: "λq:set(complex). λk:num. λi:prod(num, num). W(q, «length»(q, k))"},
			{Name: "residue", Text: "λq:set(complex). «letters»(F(q))"},
			{Name: "project", Text: "λq:set(complex). λn c b:num. ψ(q, n, b, c)"},
			{Name: "placedInput", Text: "λH:group_ops(num). λl:num. λz:real. λi:prod(num, num). " +
				"    probe_tap(«field»(i), H, «sectors»(l), depth_site(z))"},
			{Name: "slotDepth", Text: "λz:real. λn:num. λc e:real. λq:prod(num, num). " +
				"    (COND(snd(q) = 0, &0, COND(z < &0, &1, c)) - &fst(q) / &n) * z - e * |z|"},
			{Name: "read", Text: "λs:(prod(num, num) → num → num). " +
				"λq:prod(num, num). " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"λi:prod(num, num). " +
				"λx:(num → num). " +
				"    s(q, g(i, x))"},
			{Name: "supplied", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λI:prod(real, real). " +
				"λe:real. " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"    probe_limit_supplied(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        C, " +
				"        λi:prod(num, num). probe_tap(«field»(i), X, I, depth_site(e)), " +
				"        g)"},
			{Name: "heat", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:real. " +
				"λl n:num. " +
				"λs:(prod(num, num) → num → num). " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"∀t:prod(num, num). " +
				"    t ∈ slot_positions(n) ⇒ " +
				"    «supplied»(C, «sectors»(l), «slotDepth»(z, n, &1 / R, &0, t), «read»(s, t, g))"},
			{Name: "outHeat", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:real. " +
				"λn:num. " +
				"λu:(prod(num, num) → num → num). " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"∀t:prod(num, num). " +
				"    t ∈ slot_positions(n) ⇒ " +
				"    probe_limit_argument(«U», C, «groups», λi:prod(num, num). «root», «read»(u, t, g)) ∧ " +
				"    «supplied»(C, «root», «slotDepth»(z, n, &1 / («factor» * R), «loss», t), «read»(u, t, g))"},
			{Name: "realized", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λJ:(num → prod(num, num) → group_ops(num)). " +
				"λl:(num → prod(num, num) → (num → num) → num). " +
				"λw:(gate_term(prod(num, num)) → prod(num, num) → (num → num) → num). " +
				"λt:gate_term(prod(num, num)). " +
				"    term_realized(«U», «field», «valuation», «price», C, J, «sectors», l, w, t)"},
			{Name: "equalLabels", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λs:(num → num → num). " +
				"λl o:(num → prod(num, num) → (num → num) → num). " +
				"∀k:num. " +
				"    k < «arity» ⇒ " +
				"    {i:prod(num, num) | " +
				"        ∀w:(num → num). w ∈ cone_assignments(C(i)) ⇒ s(k, l(k, i, w)) = o(k, i, w)} ∈ " +
				"    «U»"},
			{Name: "image", Text: "λω:(num → num). " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"λi:prod(num, num). " +
				"λw:(num → num). " +
				"    ω(g(i, w))"},
			{Name: "congruent", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λH:group_ops(num). " +
				"λg v:(prod(num, num) → (num → num) → num). " +
				"λz:real. " +
				"    probe_limit_congruent(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        C, " +
				"        λi:prod(num, num). H, " +
				"        «root», " +
				"        g, " +
				"        v, " +
				"        z)"},
			{Name: "comparison", Text: "λC:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λl:(num → prod(num, num) → (num → num) → num). " +
				"λg:(prod(num, num) → (num → num) → num). " +
				"λJ:(num → prod(num, num) → group_ops(num)). " +
				"λt:gate_term(prod(num, num)). " +
				"λs:(num → num → num). " +
				"λH:group_ops(num). " +
				"λω:(num → num). " +
				"λP:((real → bool) → bool). " +
				"∀o:(num → prod(num, num) → (num → num) → num). " +
				"∀w:(gate_term(prod(num, num)) → prod(num, num) → (num → num) → num). " +
				"    «realized»(C, J, o, w, t) ∧ «equalLabels»(C, s, l, o) ⇒ " +
				"    probe_limit_argument(«U», " +
				"        C, " +
				"        λi:prod(num, num). H, " +
				"        λi:prod(num, num). «root», " +
				"        «image»(ω, g)) ∧ " +
				"    P(«congruent»(C, H, «image»(ω, g), w(t)))"},
			{Name: "relabeled", Text: "λr:(num → num). " +
				"λg:(gate_term(prod(num, num)) → gate_term(prod(num, num))). " +
				"    (∀n:num. g(term_leaf(n)) = term_leaf(r(n))) ∧ " +
				"    (∀α:(prod(num, num) → num → num). " +
				"    ∀Γ:(prod(num, num) → group_ops(num)). " +
				"    ∀I:prod(real, real). " +
				"    ∀e:gate_term(prod(num, num)). " +
				"        g(term_map(α, Γ, I, e)) = term_map(α, Γ, I, g(e))) ∧ " +
				"    (∀e e₁:gate_term(prod(num, num)). g(term_sum(e, e₁)) = term_sum(g(e), g(e₁))) ∧ " +
				"    (∀κ:(prod(num, num) → num → num → num). " +
				"    ∀Γ:(prod(num, num) → group_ops(num)). " +
				"    ∀I:prod(real, real). " +
				"    ∀e e₁:gate_term(prod(num, num)). " +
				"        g(term_gate(κ, Γ, I, e, e₁)) = term_gate(κ, Γ, I, g(e), g(e₁)))"},
			{Name: "letterValue", Text: "λl:num. λw:(num → num). f(«batch»(l, a(w, l)))"},
			{Name: "pairing", Text: "λq:set(complex). " +
				"λl:num. " +
				"λα χ:(num → num). " +
				"λo:(prod(num, num) → (num → num) → num). " +
				"λg:((num → num) → num). " +
				"∀i:prod(num, num). " +
				"∀w:(num → num). " +
				"    w ∈ «choices» ⇒ α(o(i, w)) = g(w) ∧ χ(o(i, w)) = y(σ(q, l), i, w)"},
			{Name: "temperatures", Text: "λq:set(complex). " +
				"λl:num. " +
				"λJ:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λo:(prod(num, num) → (num → num) → num). " +
				"∀z:real. " +
				"    probe_limit_tempered(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        «base»(z), " +
				"        λi:prod(num, num). J, " +
				"        «sectors»(l), " +
				"        o) ∧ " +
				"    probe_limit_supplied(«U», " +
				"        «field», " +
				"        «valuation», " +
				"        «price», " +
				"        «base»(z), " +
				"        «placedInput»(J, l, -|z|), " +
				"        o) ∧ " +
				"    «heat»(«base»(z), z, l, «length»(q, l), s, o)"},
			{Name: "address", Text: "λq:set(complex). λl:num. " +
				"    σ(q, l) ∈ N ∧ " +
				"    Ω(σ(q, l)) = (λi:prod(num, num). W(q, «length»(q, l))) ∧ " +
				"    S(σ(q, l)) = «sectors»(l) ∧ " +
				"    (∀w:set(complex). ∀z:num. w ∈ O ∧ z < «arity» ∧ σ(q, l) = σ(w, z) ⇒ q = w ∧ l = z)"},
			{Name: "slotValues", Text: "λq:set(complex). " +
				"λn c:num. " +
				"λH:group_ops(num). " +
				"λu:(prod(num, num) → num → num). " +
				"λω ζ:(num → num). " +
				"    group_homomorphism(W(q, n), «residue»(q), «project»(q, n, c)) ∧ " +
				"    (∀w:num. " +
				"        w ∈ H.carrier ⇒ " +
				"        ω(w) = module_sum(X.mul, X.one, slot_positions(n), λv:prod(num, num). u(v, w)) ∧ " +
				"        «project»(q, n, c, ζ(w)) ∈ «residue»(q).carrier ∧ " +
				"        τ(q, c, u((c, 0), w)) = ξ(q, c, «project»(q, n, c, ζ(w))) ∧ " +
				"        (∀v:prod(num, num). " +
				"            v ∈ slot_positions(n) ⇒ " +
				"            u(v, w) ∈ X.carrier ∧ (c < fst(v) ⇒ τ(q, c, u(v, w)) = Ξ(q, c).one)))"},
			{Name: "formed", Text: "λJ:(num → prod(num, num) → group_ops(num)). " +
				"λt:gate_term(prod(num, num)). " +
				"    term_formed(«U», J, «sectors», «leaves», t)"},
			{Name: "refined", Text: "λq:set(complex). " +
				"λn:num. " +
				"λΓ:(num → group_ops(num)). " +
				"λt:gate_term(prod(num, num)). " +
				"λH:group_ops(num). " +
				"λω ζ:(num → num). " +
				"    abelian_group_on(H) ∧ " +
				"    finite(H.carrier) ∧ " +
				"    group_homomorphism(H, X, ω) ∧ " +
				"    group_homomorphism(H, W(q, n), ζ) ∧ " +
				"    «formed»(λk:num. λi:prod(num, num). Γ(k), t) ∧ " +
				"    term_group(λk:num. λi:prod(num, num). Γ(k), t) = (λi:prod(num, num). H) ∧ " +
				"    term_sector(«sectors», t) = «root»"},
			{Name: "intertwines", Text: "λq:set(complex). " +
				"λn:num. " +
				"λΓ:(num → group_ops(num)). " +
				"λs:(num → prod(num, num) → num → num). " +
				"λα χ:(num → num → num). " +
				"λt:gate_term(prod(num, num)). " +
				"λu:(prod(num, num) → num → num). " +
				"λω ζ:(num → num). " +
				"λP:((real → bool) → bool). " +
				"∀C:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"∀l:(num → prod(num, num) → (num → num) → num). " +
				"∀w:(gate_term(prod(num, num)) → prod(num, num) → (num → num) → num). " +
				"    probe_limit_context(«U», «field», «valuation», C) ∧ " +
				"    «realized»(C, λk:num. λi:prod(num, num). Γ(k), l, w, t) ⇒ " +
				"    «comparison»(C, l, w(t), «family», «tree», α, X, ω, P) ∧ " +
				"    «comparison»(C, l, w(t), «vectorLeaves»(q), «circuit»(q, n), χ, W(q, n), ζ, P) ∧ " +
				"    (∀z:real. " +
				"        (∀k:num. k < «arity» ⇒ «heat»(C, z, k, «length»(q, k), s(k), l(k))) ⇒ " +
				"        «outHeat»(C, z, n, u, w(t)))"},
			{Name: "readings", Text: "λq:set(complex). " +
				"λn:num. " +
				"λΓ:(num → group_ops(num)). " +
				"λs:(num → prod(num, num) → num → num). " +
				"λα χ:(num → num → num). " +
				"λt:gate_term(prod(num, num)). " +
				"λH:group_ops(num). " +
				"λu:(prod(num, num) → num → num). " +
				"λω ζ:(num → num). " +
				"λo:(num → prod(num, num) → (num → num) → num). " +
				"    «refined»(q, n, Γ, t, H, ω, ζ) ∧ " +
				"    «formed»(«family», «tree») ∧ " +
				"    «formed»(«vectorLeaves»(q), «circuit»(q, n)) ∧ " +
				"    (∀l:num. " +
				"        l < «arity» ⇒ " +
				"        «pairing»(q, l, α(l), χ(l), o(l), «letterValue»(l)) ∧ " +
				"        «supplied»(«fresh», «sectors»(l), &0, λi:prod(num, num). «letterValue»(l)) ∧ " +
				"        probe_limit_supplied(«U», " +
				"            «field», " +
				"            «valuation», " +
				"            «price», " +
				"            «fresh», " +
				"            «placedInput»(W(q, «length»(q, l)), l, &0), " +
				"            y(σ(q, l))) ∧ " +
				"        «temperatures»(q, l, Γ(l), s(l), o(l))) ∧ " +
				"    (∀c:num. c < n ⇒ «slotValues»(q, n, c, H, u, ω, ζ)) ∧ " +
				"    «intertwines»(q, n, Γ, s, α, χ, t, u, ω, ζ, λP:(real → bool). ∀z:real. P(z))"},
			{Name: "ready", Text: "λq:set(complex). " +
				"λn:num. " +
				"λΓ:(num → group_ops(num)). " +
				"λs:(num → prod(num, num) → num → num). " +
				"λα χ:(num → num → num). " +
				"λt:gate_term(prod(num, num)). " +
				"λH:group_ops(num). " +
				"λu:(prod(num, num) → num → num). " +
				"λω ζ:(num → num). " +
				"λo:(num → prod(num, num) → (num → num) → num). " +
				"    «relabeled»(σ(q), ρ(q)) ∧ " +
				"    abelian_group_on(«residue»(q)) ∧ " +
				"    finite(«residue»(q).carrier) ∧ " +
				"    abelian_group_on(W(q, n)) ∧ " +
				"    finite(W(q, n).carrier) ∧ " +
				"    abelian_group_on(H) ∧ " +
				"    finite(H.carrier) ∧ " +
				"    group_homomorphism(H, X, ω) ∧ " +
				"    group_homomorphism(H, W(q, n), ζ) ∧ " +
				"    0 < n ∧ " +
				"    &n ≤ «factor» * R ∧ " +
				"    «formed»(λk:num. λi:prod(num, num). Γ(k), t) ∧ " +
				"    term_group(λk:num. λi:prod(num, num). Γ(k), t) = (λi:prod(num, num). H) ∧ " +
				"    term_sector(«sectors», t) = «root» ∧ " +
				"    «formed»(«vectorLeaves»(q), «circuit»(q, n)) ∧ " +
				"    term_group(«vectorLeaves»(q), «circuit»(q, n)) = (λi:prod(num, num). W(q, n)) ∧ " +
				"    term_sector⟨D:prod(num, num)⟩(«sectors», «circuit»(q, n)) = «root» ∧ " +
				"    (∀l:num. " +
				"        l < «arity» ⇒ " +
				"        «address»(q, l) ∧ " +
				"        «pairing»(q, l, α(l), χ(l), o(l), λw:(num → num). «value»(l, a(w, l))) ∧ " +
				"        probe_limit_supplied(«U», " +
				"            «field», " +
				"            «valuation», " +
				"            «price», " +
				"            «fresh», " +
				"            «placedInput»(W(q, «length»(q, l)), l, &0), " +
				"            y(σ(q, l))) ∧ " +
				"        «temperatures»(q, l, Γ(l), s(l), o(l))) ∧ " +
				"    (∀c:num. " +
				"        c < n ⇒ " +
				"        abelian_group_on(Ξ(q, c)) ∧ " +
				"        finite(Ξ(q, c).carrier) ∧ " +
				"        group_homomorphism(X, Ξ(q, c), τ(q, c)) ∧ " +
				"        group_homomorphism(W(q, n), «residue»(q), «project»(q, n, c)) ∧ " +
				"        injective_on(«residue»(q).carrier, ξ(q, c)) ∧ " +
				"        (∀w:num. " +
				"            w ∈ H.carrier ⇒ " +
				"            ω(w) = module_sum(X.mul, X.one, slot_positions(n), λv:prod(num, num). u(v, w)) ∧ " +
				"            «project»(q, n, c, ζ(w)) ∈ «residue»(q).carrier ∧ " +
				"            τ(q, c, u((c, 0), w)) = ξ(q, c, «project»(q, n, c, ζ(w))) ∧ " +
				"            (∀v:prod(num, num). " +
				"                v ∈ slot_positions(n) ⇒ " +
				"                u(v, w) ∈ X.carrier ∧ (c < fst(v) ⇒ τ(q, c, u(v, w)) = Ξ(q, c).one)))) ∧ " +
				"    «intertwines»(q, n, Γ, s, α, χ, t, u, ω, ζ, λP:(real → bool). P(h))"},
			{Name: "target", Text: "λq:set(complex). «circuit»(q, «digits»(q))"},
			{Name: "vectors", Text: "λq:set(complex). W(q, «digits»(q))"},
			{Name: "space", Text: "λq:set(complex). λl:num. W(q, «length»(q, l))"},
			{Name: "readout", Text: "λq:set(complex). λc:num. «project»(q, «digits»(q), c)"},
			{Name: "outputPrime", Text: "λi:num. fst(g(i))"},
			{Name: "outputDigit", Text: "λi:num. snd(g(i))"},
		}}, func(ctx *Script, headline string) *GoalStackNode {
		slotData := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀G p d M:num. " +
				"∀O:set(set(complex)). " +
				"∀δ:complex. " +
				"∀X:group_ops(num). " +
				"∀β:(num → num → num). " +
				"∀f:((num → complex) → num).",
			Hypotheses: []string{
				"∀q:set(complex). q ∈ O ⇒ digit_quotient(K, q, calibration_batch(G), δ, X, f)",
				"∀v w:(num → complex). " +
					"    v ∈ batch_vectors(K, calibration_batch(G)) ∧ w ∈ batch_vectors(K, calibration_batch(G)) ⇒ " +
					"    f(batch_product(calibration_batch(G), δ, v, w)) = β(f(v), f(w))",
				"∀v w:(num → complex). " +
					"    v ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
					"    w ∈ batch_vectors(K, calibration_batch(G)) ∧ " +
					"    f(v) = f(w) ⇒ " +
					"    «diff»(v, w) ∈ digit_lattice(K, calibration_batch(G), «digits»)",
			},
			Conclusion: "∃F:(set(complex) → field_ops(num)). " +
				"∃θ:(set(complex) → complex → num). " +
				"∃A Y₁:(set(complex) → num → group_ops(num)). " +
				"∃π τ ι₁:(set(complex) → num → num → num). " +
				"∃W:(set(complex) → num → group_ops(num)). " +
				"∃ψ γ:(set(complex) → num → num → num → num). " +
				"∀q:set(complex). " +
				"    q ∈ O ⇒ «slots»(q, F(q), θ(q), A(q), Y₁(q), π(q), τ(q), ι₁(q), W(q), ψ(q), γ(q))",
		}, func(a *Argument,
			K *Expr[FieldOps[Complex]],
			G, p, d, M *Expr[Nat],
			O *Expr[Set[Set[Complex]]],
			δ *Expr[Complex],
			X *Expr[GroupOps[Nat]],
			β *Expr[Fun2[Nat, Nat, Nat]],
			f *Expr[Fun[Fun[Nat, Complex], Nat]],
			quotients, product, kernel Fact) {
			each := a.Have(
				"Choose compatible quotient maps, residue fields and vector codes at each active prime",
				Statement{
					Binders:    "∀q:set(complex).",
					Hypotheses: []string{"q ∈ O"},
					Conclusion: "∃F:field_ops(num). " +
						"∃θ:(complex → num). " +
						"∃A Y:(num → group_ops(num)). " +
						"∃π τ ι₁:(num → num → num). " +
						"∃V:(num → group_ops(num)). " +
						"∃ψ γ:(num → num → num → num). " +
						"    «slots»(q, F, θ, A, Y, π, τ, ι₁, V, ψ, γ)",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Set[Complex]]("q")
					inside := b.Assume()
					quotient := b.Unfolded(GroupPremises(inside, quotients.At(q)), DigitQuotientDef)
					place := b.Conjuncts(
						quotient,
						"The ground field is a number field",
						"The place is a prime of it",
						"The batch is nonzero",
						"The shift is integral",
						"The shift is nonzero",
						"The shift has order one at the prime",
						"The quotient is abelian",
						"The quotient is finite",
						"The quotient is the image of the batch vectors",
						"The quotient map is additive")
					separates := b.Have(
						"The lattice inequality restricts to the coordinates at q",
						Statement{
							Binders: "∀v w:(num → complex).",
							Hypotheses: []string{
								"v ∈ batch_vectors(K, calibration_batch(G))",
								"w ∈ batch_vectors(K, calibration_batch(G))",
								"f(v) = f(w)",
							},
							Conclusion: "«diff»(v, w) ∈ «ideal»(q, «digits»(q))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Fun[Nat, Complex]]("v")
							w := c.FixAs[Fun[Nat, Complex]]("w")
							same := c.Assume()
							lattice := c.Simplified(kernel, Fwd(DigitLatticeDef))
							c.Show(
								"Read the common lattice bound at q",
								Simp(Fwd(BatchDigitIdealDef)),
								BySets(same, place[1], lattice.At(v, w)))
						}))
					b.Show(
						"Construct the residue field, filtration and convolution codes",
						By(
							place[0],
							place[1],
							place[2],
							place[3],
							place[4],
							place[5],
							place[6],
							place[7],
							place[8],
							place[9],
							separates,
							product,
							RawPrimeSlotData.At(
								K, q, b.TermAs[Nat]("calibration_batch(G)"), b.TermAs[Nat]("«digits»(q)"), δ, X, f, β)))
				}))
			a.Show(
				"Choose these data simultaneously, keeping the quotient fixed",
				By(each))
		})
		gradients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀x:real. " +
				"∀G p d M:num. " +
				"∀O:set(set(complex)). " +
				"∀F:(set(complex) → field_ops(num)). " +
				"∀m:num. " +
				"∀b:(num → set(complex)). " +
				"∀r j:(num → num). " +
				"∀ι:(set(complex) → num → num → num). " +
				"∀R:real.",
			Hypotheses: []string{
				"«order»",
				"&1 ≤ R",
				"∀q:set(complex). q ∈ O ⇒ field_on(F(q)) ∧ finite(F(q).carrier) ∧ &«digits»(q) ≤ R",
				"«positions»",
				"«inverse»",
			},
			Conclusion: "fresh_inputs(m, «rows», «sector», «gradient», R) ∧ " +
				"(∀q:set(complex). ∀l:num. q ∈ O ∧ l < «arity» ⇒ «addresses»(q, l)) ∧ " +
				"«divisors»",
		}, func(a *Argument,
			K *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G, p, d, M *Expr[Nat],
			O *Expr[Set[Set[Complex]]],
			F *Expr[Fun[Set[Complex], FieldOps[Nat]]],
			m *Expr[Nat],
			b *Expr[Fun[Nat, Set[Complex]]],
			r, j *Expr[Fun[Nat, Nat]],
			ι *Expr[Fun3[Set[Complex], Nat, Nat, Nat]],
			R *Expr[Real],
			ordered, scale, fields, positions, inverse Fact) {
			rows := a.Have(
				"Each numbered digit lies in a finite additive "+
					"alphabet on a strict sector, at a rate below the cutoff",
				"«slopes»",
				Derive(func(d *Argument) {
					i := d.FixAs[Nat]("i")
					inside := d.Assume()
					prime := d.TermAs[Set[Complex]]("b(i)")
					place := d.TermAs[Nat]("r(i)")
					data := d.Have(
						"The digit belongs to a finite field with bounded length",
						"field_on(F(b(i))) ∧ finite(F(b(i)).carrier) ∧ &«digits»(b(i)) ≤ R",
						By(inside, positions.At(i), fields.At(prime)))
					shorter := d.Have(
						"Either child uses at most the full length",
						"«length»(b(i), r(i)) ≤ «digits»(b(i))",
						CondRewrite(),
						By(nat_div_mod.DivLessEq))
					bound := d.Have(
						"The same bound holds on the leaf",
						"&«length»(b(i), r(i)) ≤ R",
						ByArith(shorter, data))
					row := d.Have(
						"The digit index lies inside its leaf",
						"j(i) < «length»(b(i), r(i)) ∧ r(i) < «arity»",
						By(inside, positions.At(i)))
					d.Show(
						"The additive alphabet and sector admit this normalized position",
						SplitConjAll(
							Case(
								"The additive group is abelian",
								By(data, field.RingOn, comm_ring.AddGroupOn)),
							Case(
								"Its carrier is finite",
								By(data)),
							Case(
								"The leaf is a strict interval",
								ByArith(row, ordered.At(place))),
							Case(
								"The position is nonnegative",
								ByArith(row)),
							Case(
								"At least one digit remains before the endpoint",
								Derive(func(e *Argument) {
									gap := e.Have(
										"There is room for one more digit before the end of the leaf",
										"&j(i) + &1 ≤ &«length»(b(i), r(i)) ∧ &0 < &«length»(b(i), r(i)) ∧ &0 < R",
										ByArith(row, bound))
									e.Show(
										"The remaining fraction of the leaf is at least the reciprocal of the bound",
										ByArith(gap, bound))
								}))))
				}))
			a.Show(
				"The numbered digits have the prescribed sectors, gradients and lengths",
				SplitConjAll(
					Case(
						"The numbered digits are fresh inputs under the common bound",
						Simp(Fwd(FreshInputsDef)),
						By(scale, rows)),
					Case(
						"Numbering sends each leaf position to its own sector and normalized depth",
						Derive(func(d *Argument) {
							q := d.FixAs[Set[Complex]]("q")
							l := d.FixAs[Nat]("l")
							leaf := d.Assume()
							z := d.FixAs[Nat]("z")
							digit := d.Assume()
							d.Show(
								"Read all three coordinates of the inverse",
								By(leaf, digit, inverse.At(q, l, z)))
						})),
					Case(
						"The near and far divisors agree with the packet lengths",
						Derive(func(d *Argument) {
							d.FixAs[Set[Complex]]("q")
							d.FixAs[Nat]("l")
							d.Assume()
							d.Show(
								"Count the root factor and the far levels",
								CondRewrite(),
								ByArith(double_window.WindowFarLeavesDef))
						}))))
		})
		pairedLeaves := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). " +
				"∀x:real. " +
				"∀G p d M:num. " +
				"∀O:set(set(complex)). " +
				"∀F:(set(complex) → field_ops(num)). " +
				"∀m:num. " +
				"∀b:(num → set(complex)). " +
				"∀r j:(num → num). " +
				"∀ι:(set(complex) → num → num → num). " +
				"∀Θ:set(real). " +
				"∀δ:complex. " +
				"∀μ:(num → num → num → complex). " +
				"∀B:tree_packet. " +
				"∀θ:(set(complex) → complex → num). " +
				"∀η:(set(complex) → num → complex). " +
				"∀v:(num → num → num). " +
				"∀φ:((num → int) → num). " +
				"∀f:((num → complex) → num). " +
				"∀a:((num → num) → num → num). " +
				"∀W:(set(complex) → num → group_ops(num)). " +
				"∀ψ:(set(complex) → num → num → num → num). " +
				"∀σ:(set(complex) → num → num). " +
				"∀y:(num → prod(num, num) → (num → num) → num).",
			Hypotheses: []string{
				"batch_ring_on(K, Θ, x, G, δ, μ)",
				"tree_packet_on(K, x, G, B)",
				"«inverse»",
				"«reps»",
				"«alphabet»",
				"«expansion»",
				"«decoding»",
				"«locality»",
				"∀q:set(complex). ∀l:num. q ∈ O ∧ l < «arity» ⇒ «addresses»(q, l)",
				"∀q:set(complex). ∀l:num. q ∈ O ∧ l < «arity» ⇒ «coding»(q, l)",
			},
			Conclusion: "∀q:set(complex). q ∈ O ⇒ ∀k:num. k < «arity» ⇒ «leafData»(q, k)",
		}, func(arg *Argument,
			K *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G, p, d, M *Expr[Nat],
			O *Expr[Set[Set[Complex]]],
			F *Expr[Fun[Set[Complex], FieldOps[Nat]]],
			m *Expr[Nat],
			b *Expr[Fun[Nat, Set[Complex]]],
			r, j *Expr[Fun[Nat, Nat]],
			ι *Expr[Fun3[Set[Complex], Nat, Nat, Nat]],
			Θ *Expr[Set[Real]],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			θ *Expr[Fun2[Set[Complex], Complex, Nat]],
			η *Expr[Fun2[Set[Complex], Nat, Complex]],
			v *Expr[Fun2[Nat, Nat, Nat]],
			φ *Expr[Fun[Fun[Nat, Int], Nat]],
			f *Expr[Fun[Fun[Nat, Complex], Nat]],
			a *Expr[Fun2[Fun[Nat, Nat], Nat, Nat]],
			W *Expr[Fun2[Set[Complex], Nat, GroupOps[Nat]]],
			ψ *Expr[Fun[Set[Complex], Fun3[Nat, Nat, Nat, Nat]]],
			σ *Expr[Fun2[Set[Complex], Nat, Nat]],
			y *Expr[Fun3[Nat, Prod[Nat, Nat], Fun[Nat, Nat], Nat]],
			ring, packet, inverse, lifts, alphabet, expansion, decoding, locality, addresses, coding Fact) {
			q := arg.FixAs[Set[Complex]]("q")
			active := arg.Assume()
			k := arg.FixAs[Nat]("k")
			leaf := arg.Assume()
			words := arg.Have(
				"Every letter of the leaf is an integral batch with the expansion its digits prescribe",
				"«integralWord»(q, k)",
				Derive(func(d *Argument) {
					t := d.FixAs[Nat]("t")
					letter := d.Assume()
					d.Show(
						"Use the packet expansion at this prime",
						SplitConjAll(
							Case(
								"The decoded batch is integral",
								Derive(func(c *Argument) {
									index := c.Have(
										"The letter belongs to one of the packet leaves",
										"k ≤ window_far_leaves(x)",
										ByArith(leaf, double_window.WindowFarLeavesDef))
									c.Show(
										"Apply integrality on that leaf",
										By(ring, packet, index, letter, RawLeafIntegral.At(K, Θ, x, G, δ, μ, B, k, t)))
								})),
							Case(
								"Every indexed digit lifts to an integer with that residue",
								Derive(func(c *Argument) {
									z := c.FixAs[Nat]("z")
									digit := c.Assume()
									c.Show(
										"Read the digit at the inverse address",
										By(
											active,
											leaf,
											digit,
											inverse.At(q, k, z),
											letter,
											alphabet.At(c.TermAs[Nat]("ι(q, k, z)"), t),
											lifts.At(q, c.TermAs[Nat]("«entry»(q, k, t, z)"))))
								})),
							Case(
								"The remainder is in the leaf ideal",
								By(active, leaf, letter, expansion.At(q, k, t)))))
				}))
			recovers := arg.Have(
				"The recovered letter reads back every assigned digit",
				"«recovers»(q, k)",
				Derive(func(d *Argument) {
					u := d.FixAs[Fun[Nat, Nat]]("u")
					word := d.Assume()
					d.Show(
						"Use the inverse only on admissible assignments",
						SplitConj(
							Case(
								"The recovered value is a letter",
								By(word, decoding.At(u), leaf)),
							Case(
								"Its digits agree at every position",
								Derive(func(c *Argument) {
									z := c.FixAs[Nat]("z")
									digit := c.Assume()
									c.Show(
										"The numbered position lies on this leaf",
										By(active, leaf, digit, inverse.At(q, k, z), word, decoding.At(u)))
								}))))
				}))
			arg.Show(
				"The leaf reads its letters off the inputs of its sector, and they carry the digits of the prime",
				SplitConj(
					Case(
						"The letters and labels are read off the inputs",
						Simp(Fwd(LeafLettersDef)),
						By(active, leaf, addresses.At(q, k), recovers, locality.At(k), coding.At(q, k))),
					Case(
						"The letters carry batches with the prescribed digits",
						Simp(Fwd(LetterDigitsDef)),
						By(words))))
		})
		return ctx.Theorem(headline, func(a *Argument, x *Expr[Real]) {
			c, e, estimate := a.Unpack2As[Real, Real](RawPrimeWindows.At(x))
			constants := a.Conjuncts(
				estimate,
				"The loss coefficient is positive",
				"The admissible pitch is positive",
				"One numbering realizes the digit bound")
			a.Take(c)
			a.Take(e)
			a.Show(
				"Use the constants from the prime windows",
				SplitConj(
					Case(
						"Both constants are positive",
						By(constants[0], constants[1])),
					Case(
						"With these constants each raw packet admits a pair of curves",
						Derive(func(arg *Argument) {
							type index = Prod[Nat, Nat]
							type prime = Set[Complex]
							type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
							type vector = Fun[prime, Fun3[Nat, Nat, Nat, Nat]]
							type curve = Fun2[Real, index, Real]
							H := arg.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
							K := arg.FixAs[FieldOps[Complex]]("K")
							Θ := arg.FixAs[Set[Real]]("Θ")
							V := arg.FixAs[Set[Set[Nat]]]("V")
							C := arg.FixAs[Fun[WindowTest, Real]]("C")
							t := arg.FixAs[Fun[Nat, Real]]("t")
							Z := arg.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
							G, p, d := arg.FixAs[Nat]("G"), arg.FixAs[Nat]("p"), arg.FixAs[Nat]("d")
							a1, a2, u := arg.FixAs[Nat]("a₁"), arg.FixAs[Nat]("a₂"), arg.FixAs[Nat]("u")
							δ := arg.FixAs[Complex]("δ")
							μ := arg.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
							B := arg.FixAs[TreePacket]("B")
							T := arg.FixAs[Set[Nat]]("T")
							M := arg.FixAs[Nat]("M")
							O := arg.FixAs[Set[prime]]("O")
							L := arg.FixAs[WindowTest]("L")
							X := arg.FixAs[GroupOps[Nat]]("X")
							φ := arg.FixAs[Fun[Fun[Nat, Int], Nat]]("φ")
							β := arg.FixAs[Op[Nat]]("β")
							f := arg.FixAs[Fun[Fun[Nat, Complex], Nat]]("f")
							Y := arg.FixAs[Fun[index, Real]]("Y")
							h, ε, R := arg.FixAs[Real]("h"), arg.FixAs[Real]("ε"), arg.FixAs[Real]("R")
							given := arg.Conjuncts(
								arg.Assume(),
								"The packet with its digit frame and its active primes is a raw prime frame",
								"The pitch is positive",
								"The pitch is admissible",
								"The cost functional is realized at scale zero",
								"The quotient of the label is realized at scale zero within the budget",
								"Nonnegative output depth",
								"Nonnegative root width",
								"The kernel of the label lies in the digit lattice",
								"The common digit bound is at least one",
								"Each active prime has at most this many digits",
								"The gates of the tree share their sectors within the error")
							primeFrame, positive, small, cost, realization := given[0], given[1], given[2], given[3], given[4]
							height, width, kernel, scale, bounded, shares :=
								given[5], given[6], given[7], given[8], given[9], given[10]
							frame := arg.Conjuncts(
								arg.Unfolded(primeFrame, RawPrimeFrameDef),
								"The ground field is a number field",
								"The batch ring is defined",
								"The packet is defined",
								"Its digits are raw",
								"The batch is nonempty",
								"The frame fixes the shift and the multiplicities",
								"The chosen modulus",
								"The active prime set")
							host, ring, tree, raw, nonempty, digitFrame, modulus, support :=
								frame[0], frame[1], frame[2], frame[3], frame[4], frame[5], frame[6], frame[7]
							realized := arg.Conjuncts(
								arg.Unfolded(realization, ZeroScaleRealizationDef),
								"The rescaled limit system",
								"Its initial scale",
								"The test values converge",
								"The probe limit system",
								"The packet has its prescribed shadow",
								"The test has one input per leaf",
								"The alphabets match",
								"The sectors match",
								"The legs match",
								"Each leg reads its own coordinate",
								"All inputs have depth zero",
								"The test is admissible",
								"The test defines a limit context",
								"The literal quotient",
								"Reduction is onto",
								"Reduction preserves sums",
								"Reduction preserves products",
								"The literal map agrees with reduction",
								"The reduced term is formed",
								"Its group is fixed",
								"Its sector is the root",
								"The test budget bounds the reduced cost")
							system, shadow, literal := realized[3], realized[4], realized[13]
							onto, addition, product := realized[14], realized[15], realized[16]
							geometry := arg.Conjuncts(
								arg.Unfolded(shares, TreeSharesDef),
								"Nonnegative share error",
								"The near interval is ordered",
								"The first far interval is ordered",
								"The root separates its two children",
								"The near share is almost half",
								"The far share is almost half",
								"Each internal far gate satisfies the same inequalities")
							loss, between, branches := geometry[0], geometry[3], geometry[6]
							shift := arg.Have(
								"The frame uses a nonzero integral shift",
								"δ ∈ «integers» ∧ δ ≠ &0",
								By(ring, digitFrame, BatchRingOnDef, DigitFrameDef))
							delta := arg.Conjuncts(
								shift,
								"The shift is integral",
								"The shift is nonzero")
							quotient := arg.Have(
								"The quotient is finite abelian with a biadditive product",
								"abelian_group_on(X) ∧ finite(X.carrier) ∧ gate_biadditive(X, X, X, β)",
								By(arg.Simplified(
									arg.Unfolded(literal, term_circuit.LiteralQuotientDef),
									Fwd(term_circuit.LiteralAdditiveDef))))
							algebra := arg.Conjuncts(
								quotient,
								"The quotient is abelian",
								"Its carrier is finite",
								"The product is biadditive")
							active := arg.Have(
								"Only finitely many primes occur and each sees order one",
								"finite(O) ∧ (∀q:set(complex). q ∈ O ⇒ nf_order(K, q, δ) = 1)",
								support.Rw(),
								modulus.Rw(),
								By(host, digitFrame, RawActivePrimes.At(K, x, G, T, p, d, a1, a2, u, δ)))
							primes := arg.Have(
								"Record the primality and order for each place",
								"∀q:set(complex). q ∈ O ⇒ nf_prime(K, q) ∧ nf_order(K, q, δ) = 1",
								BySets(support, active))
							quotients := arg.Have(
								"At each active prime the label reduces the batch "+
									"vectors to a digit quotient with the uniformizer δ",
								"∀q:set(complex). q ∈ O ⇒ digit_quotient(K, q, calibration_batch(G), δ, X, f)",
								Derive(func(at *Argument) {
									q := at.FixAs[prime]("q")
									inside := at.Assume()
									at.Show(
										"The quotient is the finite abelian image of the batch vectors under the additive label",
										Simp(Fwd(DigitQuotientDef)),
										By(
											host,
											inside,
											primes.At(q),
											nonempty,
											delta[0],
											delta[1],
											algebra[0],
											algebra[1],
											onto,
											addition))
								}))
							F, θ, _, Ξ, _, more := arg.Unpack5As[Fun[prime, FieldOps[Nat]], Fun2[prime, Complex, Nat], Fun2[prime, Nat, GroupOps[Nat]], Fun2[prime, Nat, GroupOps[Nat]], Fun3[prime, Nat, Nat, Nat]](
								GroupPremises(quotients, product, kernel, At(slotData, K, G, p, d, M, O, δ, X, β, f)),
								"F",
								"θ",
								"A",
								"Ξ",
								"π")
							τ, ξ, W, ψ, γ, slots := arg.Unpack5As[Fun3[prime, Nat, Nat, Nat], Fun3[prime, Nat, Nat, Nat], Fun2[prime, Nat, GroupOps[Nat]], vector, vector](
								more, "τ", "ξ", "W", "ψ", "γ")
							order := arg.Have(
								"Each leaf sector of the tree is a strict interval",
								"«order»",
								By(
									shadow,
									At(
										PacketLeafSectorsOrdered,
										K, Θ, x, G, δ, μ, B,
										arg.TermAs[WindowTest]("«frame»"),
										arg.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«output»"))))
							codes := arg.Have(
								"The numbered windows use the residue fields and their convolution codes",
								"∀q:set(complex). q ∈ O ⇒ residue_convolution_codes(K, q, F(q), W(q), ψ(q), γ(q))",
								Derive(func(at *Argument) {
									q := at.FixAs[prime]("q")
									inside := at.Assume()
									data := at.Conjuncts(
										GroupPremises(inside, slots.At(q)),
										"The residue field is a field",
										"It is finite",
										"Its size is the norm of the prime",
										"The residue map is onto",
										"It separates the classes modulo the prime",
										"The digit ideals grade the quotient",
										"Every truncation factors on its leading layer",
										"The residue codes")
									at.Show(
										"The residue field has the size of the norm and its codes convolve at every length",
										Simp(Fwd(ResidueConvolutionCodesDef)),
										By(data[0], data[1], data[2], at.Unfolded(data[7], ResidueCodesDef)))
								}))
							joins := arg.Have(
								"At the first gate the far sector is the right child",
								"sector_between(gate_child(calibration_pitch(G), «root», 0), "+
									"    «root», "+
									"    gate_child(calibration_pitch(G), «root», 1))",
								By(between, FarSectorDef))
							branchOrder := arg.Have(
								"Every internal far gate separates the two children",
								Statement{
									Binders: "∀a i:num.",
									Hypotheses: []string{
										"a < window_tree_depth(x)",
										"i < 2 ^ a",
									},
									Conclusion: "sector_between(far_sector(calibration_pitch(G), suc(a), 2 * i), " +
										"    far_sector(calibration_pitch(G), a, i), " +
										"    far_sector(calibration_pitch(G), suc(a), 2 * i + 1))",
								},
								By(branches))
							limitSystem := arg.Have(
								"The rescaled limit system with the ordered sectors of the tree is a calibrated window system",
								"calibrated_window_system(H, K, Θ, V, C, 2, t, Z, G, x)",
								Simp(Fwd(CalibratedWindowSystemDef)),
								By(cost, realized[0], realized[1], realized[2], system, width, order, joins, branchOrder))
							numbered := constants[2].At(
								H, K, Θ, V, C, t, Z, G, p, d, a1, a2, u, δ, μ, B, T, M, O, F, W, ψ, γ, h)
							m, k, b, r, j, functions := arg.Unpack5As[Nat, Nat, Fun[Nat, prime], Fun[Nat, Nat], Fun[Nat, Nat]](
								GroupPremises(primeFrame, positive, small, limitSystem, height, codes, numbered),
								"m",
								"k",
								"b",
								"r",
								"j")
							ι, σ, ρ, Ω, S, joint := arg.Unpack5As[Fun3[prime, Nat, Nat, Nat], Fun2[prime, Nat, Nat], Fun2[prime, GateTerm[index], GateTerm[index]], Fun2[Nat, index, GroupOps[Nat]], Fun[Nat, Prod[Real, Real]]](
								functions, "ι", "σ", "ρ", "Ω", "S")
							y, N, _, numbering := arg.Unpack3As[Fun3[Nat, index, Fun[Nat, Nat], Nat], Set[Nat], Fun[Nat, Prod[prime, Nat]]](
								joint, "y", "N", "g")
							table := arg.Conjuncts(
								numbering,
								"The levels halve exactly",
								"The input coordinates have prime, leaf and row",
								"The position map is inverse to these coordinates",
								"The supplied vectors recover the assigned digits",
								"Term relabeling preserves the constructors",
								"Each addressed leaf has its group and sector",
								"Every used address comes from a leaf",
								"Every output is a valid digit",
								"The logarithmic weights sum to the packet weight",
								"The field term list is formed",
								"Its cost dominates the window estimate")
							levels, positions, inverse, coded := table[0], table[1], table[2], table[3]
							relabels, addressed, used, outputs := table[4], table[5], table[6], table[7]
							weight, fieldList, fieldLower := table[8], table[9], table[10]
							fields := arg.Have(
								"Use the same bound at every active prime",
								"∀q:set(complex). q ∈ O ⇒ field_on(F(q)) ∧ finite(F(q).carrier) ∧ &«digits»(q) ≤ R",
								By(slots, bounded))
							locations := arg.Conjuncts(
								GroupPremises(
									order, scale, fields, positions, inverse, At(gradients, K, x, G, p, d, M, O, F, m, b, r, j, ι, R)),
								"The numbered digits are fresh inputs under the common bound",
								"The inverse coordinates carry the leaf sectors and rates",
								"Both leaf lengths agree with the raw divisors")
							freshInputs, leafAddresses, divisors := locations[0], locations[1], locations[2]
							inputData := arg.Conjuncts(
								arg.Unfolded(freshInputs, FreshInputsDef),
								"The rate bound is at least one",
								"Every input has a finite abelian group on a strict sector",
								"Every rate lies between zero and one less the reciprocal of the bound")
							alphabets := inputData[1]
							reduces := arg.Have(
								"At an active place the chosen map identifies the residue classes",
								Statement{
									Binders:    "∀q:set(complex).",
									Hypotheses: []string{"q ∈ O"},
									Conclusion: "nf_prime(K, q) ∧ " +
										"nf_order(K, q, δ) = 1 ∧ " +
										"(image(θ(q), «integers») = F(q).carrier ∧ " +
										"    (∀u v:complex. u ∈ «integers» ∧ v ∈ «integers» ⇒ (θ(q, u) = θ(q, v) ⇔ u - v ∈ q)))",
								},
								By(primes, slots))
							off := arg.Have(
								"Outside the support the raw exponent vanishes",
								"∀q:set(complex). nf_prime(K, q) ∧ q ∉ O ⇒ «digits»(q) = 0",
								Derive(func(at *Argument) {
									at.FixAs[prime]("q")
									outside := at.Assume()
									notPositive := at.Have(
										"A positive exponent would place this prime in the support",
										"¬(0 < «digits»(q))",
										BySets(support, outside))
									at.Show(
										"A natural exponent cannot be negative",
										ByArith(notPositive))
								}))
							leafCount := double_window.WindowFarLeavesDef
							positionLeaves := arg.Simplified(positions, Rev(leafCount))
							inverseLeaves := arg.Simplified(inverse, Rev(leafCount))
							enumeration := RawPacketLetterDigits.At(
								K, Θ, x, G, p, d, M, δ, μ, B, O, F, θ, arg.TermAs[Fun2[prime, Nat, Nat]]("«length»"), m, b, r, j, ι)
							η, v, words := arg.Unpack2As[Fun2[prime, Nat, Complex], Op[Nat]](
								GroupPremises(
									ring,
									tree,
									raw,
									delta[1],
									nonempty,
									active,
									reduces,
									off,
									divisors,
									positionLeaves,
									inverseLeaves,
									enumeration),
								"η",
								"v")
							digits := arg.Conjuncts(
								arg.Simplified(words, Fwd(leafCount)),
								"The representatives are integral and lift the residue classes",
								"Each digit is a field element",
								"Every row assignment determines one letter",
								"Every packet letter has the indicated expansion")
							positionRows := arg.Simplified(positionLeaves, Fwd(leafCount))
							inverseRows := arg.Simplified(inverseLeaves, Fwd(leafCount))
							rows := arg.Have(
								"The numbered rows are finite digit alphabets in the sectors of their leaves",
								Statement{
									Binders:    "∀i:num.",
									Hypotheses: []string{"i < m"},
									Conclusion: "«sector»(i) = «sectors»(r(i)) ∧ " +
										"r(i) < «arity» ∧ " +
										"abelian_group_on(«rows»(i)) ∧ " +
										"finite(«sets»(i)) ∧ " +
										"(∀t:num. t ∈ B.letters(r(i)) ⇒ v(i, t) ∈ «sets»(i))",
								},
								Derive(func(at *Argument) {
									i := at.FixAs[Nat]("i")
									inside := at.Assume()
									at.Show(
										"Read the sector and additive carrier at the numbered coordinate",
										By(inside, positionRows.At(i), alphabets.At(i), digits[1].At(i)))
								}))
							unique := arg.Have(
								"In these additive alphabets the word determines exactly one letter",
								"∀l:num. "+
									"    l < «arity» ⇒ "+
									"    ∀w:(num → num). "+
									"        (∀i:num. i < m ∧ r(i) = l ⇒ w(i) ∈ «sets»(i)) ⇒ "+
									"        ∃!t:num. t ∈ B.letters(l) ∧ (∀i:num. i < m ∧ r(i) = l ⇒ v(i, t) = w(i))",
								By(digits[2]))
							testCost := RawPacketDigitCost.At(
								H, K, Θ, x, G, δ, μ, B, h, f, V, t, Z, L, X, φ, β, Y, m,
								arg.TermAs[Fun[Nat, GroupOps[Nat]]]("«rows»"),
								arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«sector»"),
								r,
								v)
							a, priced := arg.UnpackAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
								GroupPremises(
									ring,
									tree,
									shadow,
									realized[0],
									realized[5],
									realized[6],
									realized[7],
									realized[8],
									realized[9],
									realized[10],
									realized[11],
									system,
									realized[12],
									literal,
									realized[17],
									realized[18],
									realized[19],
									realized[20],
									realized[21],
									rows,
									unique,
									testCost),
								"a")
							costs := arg.Conjuncts(
								priced,
								"An assigned word gives the letter and its literal value",
								"The letter depends only on the assigned sector",
								"The quotient tree is formed",
								"Its root has the quotient group",
								"Its sector is the root",
								"Its list has one output",
								"The assigned letters give supplied inputs",
								"The original test bounds the quotient cost")
							decoding, locality := costs[0], costs[1]
							coding := arg.Have(
								"The supplied vectors read the digits of the words, "+
									"whose letters are the elements of the residue fields",
								"∀q:set(complex). ∀l:num. q ∈ O ∧ l < «arity» ⇒ «coding»(q, l)",
								By(coded))
							leaves := GroupPremises(
								ring,
								tree,
								inverseRows,
								digits[0],
								digits[1],
								digits[3],
								decoding,
								locality,
								leafAddresses,
								coding,
								At(pairedLeaves, K, x, G, p, d, M, O, F, m, b, r, j, ι, Θ, δ, μ, B, θ, η, v, φ, f, a, W, ψ, σ, y))
							slotTrees := arg.Have(
								"At each active prime the lengths of the levels and the shares of the gates form a slot tree",
								"∀q:set(complex). q ∈ O ⇒ slot_tree(calibration_pitch(G), ε, window_tree_depth(x), «level»(q))",
								Derive(func(at *Argument) {
									q := at.FixAs[prime]("q")
									inside := at.Assume()
									at.Show(
										"The lengths halve and stay positive, the leaves are strict and the gates share their sectors",
										Unfold(SlotTreeDef),
										SplitConjAll(
											Case(
												"The share error is nonnegative",
												By(geometry[0])),
											Case(
												"The lengths halve at each level",
												By(inside, levels.At(q))),
											Case(
												"They remain positive",
												By(inside, levels.At(q))),
											Case(
												"Every leaf sector is strict",
												By(order)),
											Case(
												"The near sector is ordered",
												By(geometry[1])),
											Case(
												"The first far sector is ordered",
												By(geometry[2])),
											Case(
												"The root lies between its children",
												By(geometry[3])),
											Case(
												"The near share is within the error",
												By(geometry[4])),
											Case(
												"The far share is within the error",
												By(geometry[5])),
											Case(
												"The internal far gates obey the same estimates",
												By(geometry[6]))))
								}))
							each := arg.Have(
								"Refine the two trees over each active prime",
								Statement{
									Binders:    "∀q:set(complex).",
									Hypotheses: []string{"q ∈ O"},
									Conclusion: "∃Γ:(num → group_ops(num)). " +
										"∃s:(num → prod(num, num) → num → num). " +
										"∃α χ:(num → num → num). " +
										"∃t:gate_term(prod(num, num)). " +
										"∃H:group_ops(num). " +
										"∃u:(prod(num, num) → num → num). " +
										"∃ω ζ:(num → num). " +
										"∃o:(num → prod(num, num) → (num → num) → num). " +
										"    «readings»(q, «digits»(q), Γ, s, α, χ, t, H, u, ω, ζ, o)",
								},
								Derive(func(at *Argument) {
									q := at.FixAs[prime]("q")
									inside := at.Assume()
									length := at.Have(
										"The vector length at the root counts every digit",
										"«digits»(q) = 2 * «level»(q, 0)",
										By(inside, levels.At(q)))
									quotientAt := at.Simplified(GroupPremises(inside, quotients.At(q)))
									slotsAt := at.Conjuncts(
										GroupPremises(inside, slots.At(q)),
										"The residue field is a field",
										"It is finite",
										"Its size is the norm of the prime",
										"The residue map is onto",
										"It separates the classes modulo the prime",
										"The digit ideals grade the quotient through the digit count",
										"Every truncation factors on its leading layer through the digit count",
										"The residue codes")
									grades := at.Have(
										"The digit ideals grade the quotient product through twice the root length",
										"digit_grades(2 * «level»(q, 0), K, q, calibration_batch(G), f, X, β, A(q), F(q), π(q))",
										Simp(Rev(length)),
										By(slotsAt[5]))
									truncations := at.Have(
										"Every truncation factors on its leading layer through twice the root length",
										"digit_truncations(2 * «level»(q, 0), "+
											"    K, "+
											"    calibration_batch(G), "+
											"    δ, "+
											"    f, "+
											"    X, "+
											"    F(q), "+
											"    θ(q), "+
											"    A(q), "+
											"    Ξ(q), "+
											"    π(q), "+
											"    τ(q), "+
											"    ξ(q))",
										Simp(Rev(length)),
										By(slotsAt[6]))
									slotTreeAt := at.Simplified(GroupPremises(inside, slotTrees.At(q)))
									leavesAt := at.Simplified(GroupPremises(inside, leaves.At(q)))
									reading := RawPrimeReadings.At(
										at.TermAs[Set[Set[index]]]("«U»"),
										at.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
										at.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
										at.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"),
										at.TermAs[Real]("calibration_pitch(G)"), ε, R, at.TermAs[Nat]("window_tree_depth(x)"),
										at.TermAs[Fun[Nat, Nat]]("«level»(q)"), X,
										at.TermAs[Fun[Nat, GroupOps[Nat]]]("A(q)"),
										at.TermAs[FieldOps[Nat]]("F(q)"), β,
										at.TermAs[Op[Nat]]("π(q)"),
										at.TermAs[Fun[Nat, GroupOps[Nat]]]("W(q)"),
										at.TermAs[Fun3[Nat, Nat, Nat, Nat]]("ψ(q)"),
										at.TermAs[Fun3[Nat, Nat, Nat, Nat]]("γ(q)"),
										K, q, at.TermAs[Nat]("calibration_batch(G)"), δ, f,
										at.TermAs[Fun[Complex, Nat]]("θ(q)"),
										at.TermAs[Fun[Nat, GroupOps[Nat]]]("Ξ(q)"),
										at.TermAs[Op[Nat]]("τ(q)"),
										at.TermAs[Op[Nat]]("ξ(q)"), m,
										at.TermAs[Fun[Nat, GroupOps[Nat]]]("«rows»"),
										at.TermAs[Fun[Nat, Prod[Real, Real]]]("«sector»"),
										at.TermAs[Fun[Nat, Real]]("«gradient»"),
										at.TermAs[Fun[Nat, Set[Nat]]]("B.letters"),
										at.TermAs[Fun3[Nat, Nat, Nat, Complex]]("«batch»"),
										at.TermAs[Fun[Nat, Complex]]("η(q)"),
										at.TermAs[Fun3[Nat, Nat, Nat, Nat]]("«entry»(q)"), a,
										at.TermAs[Op[Nat]]("ι(q)"),
										at.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("λl:num. y(σ(q, l))"))
									at.Show(
										"Use the paired leaf readings in a common refinement",
										By(at.Simplified(
											GroupPremises(
												quotientAt,
												slotsAt[0],
												slotsAt[1],
												grades,
												truncations,
												slotsAt[7],
												system,
												slotTreeAt,
												algebra[2],
												freshInputs,
												leavesAt,
												reading),
											Rev(length))))
								}))
							chosen := arg.Have(
								"Choose the refinements simultaneously",
								"∃Γ:(set(complex) → num → group_ops(num)). "+
									"∃s:(set(complex) → num → prod(num, num) → num → num). "+
									"∃α χ:(set(complex) → num → num → num). "+
									"∃t:(set(complex) → gate_term(prod(num, num))). "+
									"∃H:(set(complex) → group_ops(num)). "+
									"∃u:(set(complex) → prod(num, num) → num → num). "+
									"∃ω ζ:(set(complex) → num → num). "+
									"∃o:(set(complex) → num → prod(num, num) → (num → num) → num). "+
									"∀q:set(complex). "+
									"    q ∈ O ⇒ "+
									"    «readings»(q, «digits»(q), Γ(q), s(q), α(q), χ(q), t(q), H(q), u(q), ω(q), ζ(q), o(q))",
								By(each))
							Γ, s, α, χ, P, selected := arg.Unpack5As[Fun2[prime, Nat, GroupOps[Nat]], Fun[prime, Fun3[Nat, index, Nat, Nat]], Fun3[prime, Nat, Nat, Nat], Fun3[prime, Nat, Nat, Nat], Fun[prime, GateTerm[index]]](
								chosen, "Γ", "s", "α", "χ", "P")
							D, κ, ω, ζ, o, local := arg.Unpack5As[Fun[prime, GroupOps[Nat]], Fun3[prime, index, Nat, Nat], Fun2[prime, Nat, Nat], Fun2[prime, Nat, Nat], Fun[prime, Fun3[Nat, index, Fun[Nat, Nat], Nat]]](
								selected, "D", "κ", "ω", "ζ", "o")
							bounds := arg.Have(
								"At each active place the digit count is positive and bounded",
								"∀q:set(complex). q ∈ O ⇒ 0 < «digits»(q) ∧ &«digits»(q) ≤ R",
								BySets(support, bounded))
							labeled := arg.Have(
								"At each active prime the refined trees carry the labeled comparison of the two readings",
								Statement{
									Binders:    "∀q:set(complex).",
									Hypotheses: []string{"q ∈ O"},
									Conclusion: "«ready»(q, «digits»(q), Γ(q), s(q), α(q), χ(q), P(q), D(q), κ(q), ω(q), ζ(q), o(q))",
								},
								Derive(func(at *Argument) {
									q := at.FixAs[prime]("q")
									inside := at.Assume()
									residue := at.Conjuncts(
										GroupPremises(inside, slots.At(q)),
										"The residue field is a field",
										"It is finite",
										"Its size is the norm of the prime",
										"The residue map is onto",
										"It separates the classes modulo the prime",
										"The digit ideals grade the quotient",
										"Every truncation factors on its leading layer",
										"The residue codes")
									truncations := at.Unfolded(residue[6], DigitTruncationsDef)
									codesAt := at.Unfolded(residue[7], ResidueCodesDef)
									laws := at.Conjuncts(
										GroupPremises(inside, local.At(q)),
										"The refined group is abelian",
										"Its carrier is finite",
										"Projection to the quotient is additive",
										"Projection to the root vector is additive",
										"The refinement is formed",
										"Its output group is the refinement",
										"Its root sector is fixed",
										"The quotient tree is formed",
										"The vector tree is formed",
										"The leaves have paired supplies",
										"Projection reads every slot",
										"Realizations intertwine in either direction")
									code := VectorCodingProjections.At(
										at.TermAs[FieldOps[Nat]]("F(q)"),
										at.TermAs[Nat]("«digits»(q)"),
										at.TermAs[GroupOps[Nat]]("W(q, «digits»(q))"),
										at.TermAs[Op[Nat]]("ψ(q, «digits»(q))"))
									at.Show(
										"Assemble the labeled comparison at this prime",
										SplitConjAll(
											Case(
												"Relabel leaves by their joint addresses",
												By(inside, relabels.At(q))),
											Case(
												"Relabeling preserves maps",
												By(inside, relabels.At(q))),
											Case(
												"Relabeling preserves sums",
												By(inside, relabels.At(q))),
											Case(
												"Relabeling preserves gates",
												By(inside, relabels.At(q))),
											Case(
												"The residue group is abelian",
												By(residue[0], residue[1], codesAt, code)),
											Case(
												"It has finite carrier",
												By(residue[0], residue[1], codesAt, code)),
											Case(
												"The full vector group is abelian",
												By(residue[0], residue[1], codesAt, code)),
											Case(
												"It has finite carrier",
												By(residue[0], residue[1], codesAt, code)),
											Case(
												"The refinement is abelian",
												By(laws[0])),
											Case(
												"It has finite carrier",
												By(laws[1])),
											Case(
												"Projection to the quotient is additive",
												By(laws[2])),
											Case(
												"Projection to the field vector is additive",
												By(laws[3])),
											Case(
												"Active primes have positive length",
												By(inside, bounds.At(q))),
											Case(
												"Multiplying by two to the power of the branch length preserves the upper bound",
												Derive(func(on *Argument) {
													factor := on.Have(
														"The scale factor is at least one",
														"&1 ≤ «factor»",
														ByArith(nat_order.PowPositive.At(on.TermAs[Nat]("2"), on.TermAs[Nat]("window_tree_depth(x) + 1"))))
													on.Show(
														"Use the common bound",
														ByArith(inside, bounds.At(q), factor))
												})),
											Case(
												"The refined term is formed",
												By(laws[4])),
											Case(
												"Its output group is prescribed",
												By(laws[5])),
											Case(
												"Its root sector is prescribed",
												By(laws[6])),
											Case(
												"The field term is formed",
												By(laws[8])),
											Case(
												"The outer gate outputs the full vector group",
												Simp(Fwd(TreeGateDef), Fwd(term_circuit.TermGroupDef)),
												Basic()),
											Case(
												"Its sector is the root",
												Simp(Fwd(TreeGateDef), Fwd(term_circuit.TermSectorDef)),
												Basic()),
											Case(
												"Each leaf has the assigned address, paired labels and heat supply",
												Derive(func(on *Argument) {
													l := on.FixAs[Nat]("l")
													leaf := on.Assume()
													data := on.Conjuncts(
														GroupPremises(leaf, laws[9].At(l)),
														"The paired labels project to both readings",
														"The quotient labels are supplied",
														"The field labels are supplied",
														"The pair has every temperature")
													on.Show(
														"Read the two labels at this address",
														SplitConjAll(
															Case(
																"The address belongs to the joint set",
																By(inside, leaf, addressed.At(q, l))),
															Case(
																"It has the group of the leaf",
																By(inside, leaf, addressed.At(q, l))),
															Case(
																"It has that sector",
																By(inside, leaf, addressed.At(q, l))),
															Case(
																"It determines both prime and leaf",
																By(inside, leaf, addressed.At(q, l))),
															Case(
																"An admissible word reads back its literal quotient",
																Derive(func(in *Argument) {
																	i := in.FixAs[index]("i")
																	w := in.FixAs[Fun[Nat, Nat]]("w")
																	word := in.Assume()
																	in.Show(
																		"Use the decoding equality on this leaf",
																		By(leaf, word, data[0].At(i, w), decoding.At(w)))
																})),
															Case(
																"The field label is supplied",
																By(data[2])),
															Case(
																"The common label is tempered and heated",
																By(data[3]))))
												})),
											Case(
												"The quotient truncations separate the leading residues",
												Derive(func(on *Argument) {
													c := on.FixAs[Nat]("c₁")
													below := on.Assume()
													on.Show(
														"Combine the layer map with the slot decomposition",
														By(inside, below, truncations, laws[10].At(c)))
												})),
											Case(
												"Every realization agrees at the requested output depth",
												Derive(func(on *Argument) {
													C := on.FixAs[Fun[index, ConeContext[scalar]]]("C₁")
													l := on.FixAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("l")
													w := on.FixAs[Fun3[GateTerm[index], index, Fun[Nat, Nat], Nat]]("w")
													realizes := on.Assume()
													compare := on.Conjuncts(
														GroupPremises(realizes, laws[11].At(C, l, w)),
														"Comparison on the quotient",
														"Comparison on the vector field",
														"Propagation of heat")
													on.Show(
														"Restrict the two universal comparisons to this depth",
														SplitConjAll(
															Case(
																"The quotient output agrees",
																By(compare[0])),
															Case(
																"The vector output agrees",
																By(compare[1])),
															Case(
																"Every output slot obeys the temperature estimate",
																By(compare[2]))))
												}))))
								}))
							root := arg.Have(
								"The root is a strict interval",
								"fst(«root») < snd(«root»)",
								By(between, term_circuit.SectorBetweenDef))
							errorBound := arg.Have(
								"The accumulated error is nonnegative",
								"&0 ≤ «loss»",
								ByArith(loss))
							inhabited := arg.Have(
								"Each row has a nonempty finite alphabet in a strict sector",
								"∀i:num. i < m ⇒ «sets»(i) ≠ ∅ ∧ finite(«sets»(i)) ∧ fst(«sector»(i)) < snd(«sector»(i))",
								Derive(func(at *Argument) {
									i := at.FixAs[Nat]("i")
									inside := at.Assume()
									row := at.TermAs[GroupOps[Nat]]("«rows»(i)")
									at.Show(
										"The identity belongs to the additive group of the row",
										By(
											Normalized,
											inside,
											alphabets.At(i),
											abelian_group.GroupOn.At(row),
											group.OneIn.At(row),
											set_basic.MemberNotEmpty.At(at.TermAs[Set[Nat]]("«sets»(i)"))))
								}))
							filter := arg.TermAs[Set[Set[index]]]("«U»")
							field := arg.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
							value := arg.TermAs[Fun2[index, scalar, Real]]("«valuation»")
							price := arg.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
							comparison := RawSlotLabeledBounds.At(
								filter, field, value, price, O,
								arg.TermAs[Nat]("«arity»"), k, m, arg.TermAs[Prod[Real, Real]]("«root»"), X,
								arg.TermAs[Real]("«factor»"), R, h, arg.TermAs[Real]("«loss»"),
								arg.TermAs[Fun[Nat, Set[Nat]]]("«sets»"),
								arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«sector»"),
								arg.TermAs[Fun[Nat, Real]]("«gradient»"),
								arg.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»"),
								arg.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("«packed»(a)"),
								arg.TermAs[GateTerm[index]]("«tree»"),
								Ω, S, y, N, arg.TermAs[Fun[prime, GateTerm[index]]]("«target»"), σ, ρ,
								arg.TermAs[Fun[Nat, prime]]("«outputPrime»"),
								arg.TermAs[Fun[Nat, Nat]]("«outputDigit»"),
								arg.TermAs[Fun[prime, Nat]]("«digits»"),
								arg.TermAs[Fun2[prime, Nat, Nat]]("«length»"),
								arg.TermAs[Fun[prime, GroupOps[Nat]]]("«vectors»"),
								arg.TermAs[Fun[prime, GroupOps[Nat]]]("«residue»"),
								D, Ξ, τ, ξ, arg.TermAs[Fun3[prime, Nat, Nat, Nat]]("«readout»"),
								arg.TermAs[Fun2[prime, Nat, GroupOps[Nat]]]("«space»"),
								Γ, o, P, s, α, χ, κ, ω, ζ)
							compared, lowered, result := arg.Unpack2As[curve, curve](
								GroupPremises(
									system,
									root,
									algebra[0],
									algebra[1],
									height,
									errorBound,
									inhabited,
									costs[5],
									fieldList,
									costs[2],
									costs[3],
									costs[4],
									costs[6],
									used,
									outputs,
									labeled,
									comparison),
								"F₁",
								"D₁")
							laws := arg.Conjuncts(
								result,
								"The quotient cost bounds the first endpoint",
								"The second endpoint bounds the field cost",
								"The quotient curve is convex",
								"The field curve is convex",
								"The field curve obeys the total weight bound",
								"Under the gap condition the curves agree for all gradients above the threshold")
							ultra := arg.Have(
								"The common filter is an ultrafilter",
								"ultra_on(«U»)",
								By(system, probe_limit.ProbeLimitSystemDef.At(filter, field, value, price)))
							arg.Take(compared)
							arg.Take(lowered)
							arg.Show(
								"Carry the endpoint estimates and the exact weight to the two curves",
								SplitConjAll(
									Case(
										"The quotient curve at zero is bounded by the original test budget",
										By(ultra, laws[0], costs[7], probe_limit.UltraBelowTransitive)),
									Case(
										"The field curve at zero dominates the independent field bound",
										By(ultra, fieldLower, laws[1], probe_limit.UltraBelowTransitive)),
									Case(
										"The quotient curve is convex",
										By(laws[2])),
									Case(
										"The field curve is convex",
										By(laws[3])),
									Case(
										"Sum the logarithmic weights of the field outputs",
										By(laws[4], weight)),
									Case(
										"The gap condition and gradient bound give equality along the filter",
										By(laws[5]))))
						}))))
		})
	}),
})}
