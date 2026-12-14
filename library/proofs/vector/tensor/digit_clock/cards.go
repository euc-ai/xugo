package digit_clock

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ordered_windows"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/integer_split"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/pulse_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_read"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_reveal"
	"github.com/euc-ai/xugo/library/registry"
)

var ClockSetup = clockSetupThm{family.Add(registry.ProofEntry{
	Name: "ClockSetup",
	Key:  "prop_815cdba70431d650",
	Reading: "For a high seed, refine each shared first factor once per lane, construct " +
		"the timed cells and signed bits, and add independent pads. The low signals satisfy " +
		"the covering and budget conditions with total initial error at most n/m^200.",
	Deps: []registry.EntryLike{
		pulse_circuit.PulseParameters,
		number_field_places.Places,
		integer_split.FanSplit,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"1 ≤ C",
			"1000000 ≤ q",
		},
		Conclusion: "∃B₀:num. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"    B₀ ≤ B ∧ " +
			"    high_seed(K, " +
			"        q, " +
			"        red, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu) ∧ " +
			"    aperture_profile(F) ∧ " +
			"    clock_parameters(q, m, B, k, D, a, c) ∧ " +
			"    B ^ 500 ≤ b ∧ " +
			"    b ≤ m ∧ " +
			"    &m ^ C ≤ exp(&B) ∧ " +
			"    w ≤ &B ∧ " +
			"    &1 / &B ≤ digit_cost(K, q) ∧ " +
			"    digit_cost(K, q) ≤ &B ^ 2 ∧ " +
			"    &q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B ∧ " +
			"    B ^ 400 * D ≤ d ⇒ " +
			"    ∃L:set(num). " +
			"    ∃W:((num → real) → num → num → num). " +
			"    ∃p:(num → num). " +
			"    ∃z:real. " +
			"    ∃U:(num → set(num → real)). " +
			"    ∃N:(num → num). " +
			"    ∃θ t:(num → num → real). " +
			"    ∃G:(num → set(num)). " +
			"    ∃α:(num → complex). " +
			"    ∃bit:(num → num → num → num → complex). " +
			"    ∃I:set(num). " +
			"    ∃pad low:(num → num → complex). " +
			"    ∃h τ:(num → real). " +
			"    ∃Y:(num → set(num → real)). " +
			"    ∃A:(num → set(prod(real, real))). " +
			"    ∃Z:((num → real) → num → num → num). " +
			"        clock_setup(K, " +
			"            q, " +
			"            P, " +
			"            β, " +
			"            red, " +
			"            rep, " +
			"            w, " +
			"            b, " +
			"            m, " +
			"            d, " +
			"            F, " +
			"            H, " +
			"            J, " +
			"            C, " +
			"            n, " +
			"            E, " +
			"            V, " +
			"            o, " +
			"            M, " +
			"            X, " +
			"            T, " +
			"            idx, " +
			"            sgn, " +
			"            perm, " +
			"            x, " +
			"            y, " +
			"            u, " +
			"            Ix, " +
			"            Iy, " +
			"            Iu, " +
			"            B, " +
			"            k, " +
			"            D, " +
			"            a, " +
			"            c, " +
			"            L, " +
			"            W, " +
			"            p, " +
			"            z, " +
			"            U, " +
			"            N, " +
			"            θ, " +
			"            t, " +
			"            G, " +
			"            α, " +
			"            bit, " +
			"            I, " +
			"            pad, " +
			"            low, " +
			"            h, " +
			"            τ, " +
			"            Y, " +
			"            A, " +
			"            Z)",
	},
		"C09 · §20 · Clock/Geometry/Theorem. Split along the two boundary rays and an antipodal "+
			"cut. Raise the outside wall to (mM)^60 and retain the discarded pieces with their "+
			"all-direction walls. Expand the retained integral coordinates into signed binary digits "+
			"and share each pad across packets. Cover each test scale by a single chunk, check the "+
			"overlap bound and compare both the initial prices and the prices after the aperture "+
			"read. Stamp positive transverse coordinates by the clipped horizontal-to-transverse "+
			"ratio with sampling error at most one hundredth of the fast threshold."),
})}

var FormulaRun = formulaRunThm{family.Add(registry.ProofEntry{
	Name: "FormulaRun",
	Key:  "prop_b6c4ea8eaa22b700",
	Reading: "Realize an integral correction program on its anchor in a label " +
		"refinement. Retain every input, output and sibling of every split, with " +
		"the prescribed job width and total birth error at most exp(−B^40).",
	Deps: []registry.EntryLike{
		ClockSetup,
		ordered_windows.CorrectionFormula,
		ordered_windows.ForcedExpression,
		integer_split.FanSplit,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃B₀:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀B k D m N:num. " +
			"∀θ t:(num → real). " +
			"∀G:set(num). " +
			"∀a M η:real. " +
			"∀y:(num → complex). " +
			"∀T:(num → num → complex). " +
			"∀f:(num → num → num). " +
			"∀r q:num. " +
			"∀c:real. " +
			"    B₀ ≤ B ∧ " +
			"    clock_parameters(q, m, B, k, D, a, c) ∧ " +
			"    centered_labels(E, V) ∧ " +
			"    &1000 * &q ≤ M ∧ " +
			"    M ≤ exp(&B) ∧ " +
			"    angular_cuts(N, θ) ∧ " +
			"    G ⊆ {ν:num | ν < N} ∧ " +
			"    &N ≤ exp(&B ^ 4) ∧ " +
			"    &0 ≤ η ∧ " +
			"    η ≤ &B ^ 402 ∧ " +
			"    (∀e:num. " +
			"        e ∈ E ⇒ " +
			"        integral_width(K, y(e), &B) ∧ " +
			"        (∀i:num. " +
			"            i ≤ 2 * B ⇒ integral_width(K, T(i, e), &B ^ 3 + COND(0 < i ∧ i ≤ B, η, &0)))) ∧ " +
			"    clock_program(N, B, k, D, m, t, a, f, r) ⇒ " +
			"    ∃L:set(num). " +
			"    ∃W:((num → real) → num → num → num). " +
			"    ∃p:(num → num). " +
			"    ∃b:real. " +
			"    ∃X:(num → num → num → num → complex). " +
			"    ∃z:(num → complex). " +
			"        split_birth(E, V, L, W, p, b, exp(-&B ^ 40)) ∧ " +
			"        clock_trace(K, " +
			"            L, " +
			"            W, " +
			"            B, " +
			"            k, " +
			"            D, " +
			"            m, " +
			"            N, " +
			"            θ, " +
			"            t, " +
			"            G, " +
			"            a, " +
			"            M, " +
			"            η, " +
			"            λe:num. y(p(e)), " +
			"            λi:num. λe:num. T(i, p(e)), " +
			"            f, " +
			"            r, " +
			"            X, " +
			"            z)",
	},
		"C17 · §20 · Clock/Integer/Realization. Unfold each occurrence separately. "+
			"Split the anchor and split again after each multiplication, keeping the sum of "+
			"all siblings equal to the parent product. Run the right child first at "+
			"composition. Charge exp(−B^50) per split and at most 10000 B^100 in width. Use "+
			"the degree, mass and leaf bounds to absorb all charges in (D−m)η + m B^200."),
})}

var IntegralCorrection = integralCorrectionThm{family.Add(registry.ProofEntry{
	Name: "IntegralCorrection",
	Key:  "prop_658a9ecc7e3cb4d3",
	Reading: "Run all packet, lane and bit jobs in one refinement. The common trace has integral " +
		"scaled corrections of width at most the digit cost times its index. The nominal charge is " +
		"the low bill and each comparison loses at most n/m^200 plus n divided by the precision.",
	Deps: []registry.EntryLike{
		ClockSetup,
		ordered_windows.CorrectionFormula,
		ordered_windows.ForcedExpression,
		FormulaRun,
		number_field_places.Places,
		tensor_reveal.CenteredCopies,
		tensor_read.FreshRead,
		tensor_mean_width.FlatLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"1 ≤ C",
			"1000000 ≤ q",
		},
		Conclusion: "∃B₀:num. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"    B₀ ≤ B ∧ " +
			"    high_seed(K, " +
			"        q, " +
			"        red, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu) ∧ " +
			"    aperture_profile(F) ∧ " +
			"    clock_parameters(q, m, B, k, D, a, c) ∧ " +
			"    B ^ 500 ≤ b ∧ " +
			"    b ≤ m ∧ " +
			"    &m ^ C ≤ exp(&B) ∧ " +
			"    w ≤ &B ∧ " +
			"    &1 / &B ≤ digit_cost(K, q) ∧ " +
			"    digit_cost(K, q) ≤ &B ^ 2 ∧ " +
			"    &q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B ∧ " +
			"    B ^ 400 * D ≤ d ⇒ " +
			"    ∀L:set(num). " +
			"    ∀W:((num → real) → num → num → num). " +
			"    ∀p:(num → num). " +
			"    ∀z:real. " +
			"    ∀U:(num → set(num → real)). " +
			"    ∀N:(num → num). " +
			"    ∀θ t:(num → num → real). " +
			"    ∀G:(num → set(num)). " +
			"    ∀α:(num → complex). " +
			"    ∀bit:(num → num → num → num → complex). " +
			"    ∀I:set(num). " +
			"    ∀pad low:(num → num → complex). " +
			"    ∀h τ:(num → real). " +
			"    ∀Y:(num → set(num → real)). " +
			"    ∀A:(num → set(prod(real, real))). " +
			"    ∀Z:((num → real) → num → num → num). " +
			"        clock_setup(K, " +
			"            q, " +
			"            P, " +
			"            β, " +
			"            red, " +
			"            rep, " +
			"            w, " +
			"            b, " +
			"            m, " +
			"            d, " +
			"            F, " +
			"            H, " +
			"            J, " +
			"            C, " +
			"            n, " +
			"            E, " +
			"            V, " +
			"            o, " +
			"            M, " +
			"            X, " +
			"            T, " +
			"            idx, " +
			"            sgn, " +
			"            perm, " +
			"            x, " +
			"            y, " +
			"            u, " +
			"            Ix, " +
			"            Iy, " +
			"            Iu, " +
			"            B, " +
			"            k, " +
			"            D, " +
			"            a, " +
			"            c, " +
			"            L, " +
			"            W, " +
			"            p, " +
			"            z, " +
			"            U, " +
			"            N, " +
			"            θ, " +
			"            t, " +
			"            G, " +
			"            α, " +
			"            bit, " +
			"            I, " +
			"            pad, " +
			"            low, " +
			"            h, " +
			"            τ, " +
			"            Y, " +
			"            A, " +
			"            Z) ⇒ " +
			"        ∃L₁:set(num). " +
			"        ∃W₁ Z₁:((num → real) → num → num → num). " +
			"        ∃p₁:(num → num). " +
			"        ∃z₁:real. " +
			"        ∃f:(num → num → num → num). " +
			"        ∃r:(num → num). " +
			"        ∃R:(num → num → num → num → num → complex). " +
			"        ∃w₁ corr:(num → num → complex). " +
			"            integral_correction(K, " +
			"                q, " +
			"                P, " +
			"                β, " +
			"                red, " +
			"                rep, " +
			"                w, " +
			"                b, " +
			"                m, " +
			"                d, " +
			"                F, " +
			"                H, " +
			"                J, " +
			"                C, " +
			"                n, " +
			"                E, " +
			"                V, " +
			"                o, " +
			"                M, " +
			"                X, " +
			"                T, " +
			"                idx, " +
			"                sgn, " +
			"                perm, " +
			"                x, " +
			"                y, " +
			"                u, " +
			"                Ix, " +
			"                Iy, " +
			"                Iu, " +
			"                B, " +
			"                k, " +
			"                D, " +
			"                a, " +
			"                c, " +
			"                L, " +
			"                W, " +
			"                p, " +
			"                z, " +
			"                U, " +
			"                N, " +
			"                θ, " +
			"                t, " +
			"                G, " +
			"                α, " +
			"                bit, " +
			"                I, " +
			"                pad, " +
			"                low, " +
			"                h, " +
			"                τ, " +
			"                Y, " +
			"                A, " +
			"                Z, " +
			"                L₁, " +
			"                W₁, " +
			"                Z₁, " +
			"                p₁, " +
			"                z₁, " +
			"                f, " +
			"                r, " +
			"                R, " +
			"                w₁, " +
			"                corr)",
	},
		"C10 · §20 · Clock/Integer/Realization. Choose the universal expression by C04 and "+
			"unfold its occurrences. Apply C17 to the jobs and pull every trace through subsequent "+
			"projections. Their errors sum to at most n divided by the precision. The ratio of the "+
			"digit generator to the D-th power of the masking generator is integral. Homogeneity "+
			"clears its denominator and the missing m low factors absorb the mass cost. Recover "+
			"independent pads from the low residues to identify the nominal charge. Apply C04 to "+
			"the product of the endomorphism rings. Lift a test at one coordinate by projection "+
			"and project the resulting criterion back to obtain one expression for every test."),
})}

var IntegerComparison = integerComparisonThm{family.Add(registry.ProofEntry{
	Name: "IntegerComparison",
	Key:  "prop_531b3df74e1962f5",
	Reading: "After division by the masking generator to the homogeneous degree, each realized " +
		"integral job agrees on the target sector with the same expression on the split spectral anchor.",
	Deps: []registry.EntryLike{
		ClockSetup,
		IntegralCorrection,
		ordered_windows.BlockOperators,
		ordered_windows.BitIdentity,
		ordered_windows.CorrectionFormula,
		integer_split.FanSplit,
		momentum_compact.MomentumClosure,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad low:(num → num → complex). " +
			"∀h τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁ Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → num → num → num → num → complex). " +
			"∀w₁ corr:(num → num → complex). " +
			"∀O:set(prod(real, real)). " +
			"∀κ:field_ops(num → real). " +
			"∀Ab:ring_ops(num → real). " +
			"∀ι:((num → real) → num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀ρ:(complex → num → real). " +
			"∀φ:((num → num → real) → num → real). " +
			"∀ξ:real. " +
			"∀s i j:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"high_seed(K, " +
				"    q, " +
				"    red, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu)",
			"aperture_profile(F)",
			"clock_parameters(q, m, B, k, D, a, c)",
			"B ^ 500 ≤ b",
			"b ≤ m",
			"&m ^ C ≤ exp(&B)",
			"w ≤ &B",
			"&1 / &B ≤ digit_cost(K, q)",
			"digit_cost(K, q) ≤ &B ^ 2",
			"&q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B",
			"B ^ 400 * D ≤ d",
			"integral_correction(K, " +
				"    q, " +
				"    P, " +
				"    β, " +
				"    red, " +
				"    rep, " +
				"    w, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu, " +
				"    B, " +
				"    k, " +
				"    D, " +
				"    a, " +
				"    c, " +
				"    L, " +
				"    W, " +
				"    p, " +
				"    z, " +
				"    U, " +
				"    N, " +
				"    θ, " +
				"    t, " +
				"    G, " +
				"    α, " +
				"    bit, " +
				"    I, " +
				"    pad, " +
				"    low, " +
				"    h, " +
				"    τ, " +
				"    Y, " +
				"    A, " +
				"    Z, " +
				"    L₁, " +
				"    W₁, " +
				"    Z₁, " +
				"    p₁, " +
				"    z₁, " +
				"    f, " +
				"    r, " +
				"    R, " +
				"    w₁, " +
				"    corr)",
			"∀l:real. l ∈ band_points(O) ⇒ &1 / &b ≤ l ∧ l ≤ &b",
			"tag_test(K, " +
				"    q, " +
				"    m, " +
				"    O, " +
				"    L₁, " +
				"    W₁, " +
				"    I, " +
				"    λj:num. λe:num. low(j, p₁(e)), " +
				"    λj:num. (&m * M) ^ 40, " +
				"    A, " +
				"    κ, " +
				"    Ab, " +
				"    ι, " +
				"    S, " +
				"    ρ, " +
				"    φ, " +
				"    ξ)",
			"s ∈ T",
			"i < n",
			"j < B ^ 3",
		},
		Conclusion: "∃Δ:(num → (num → real) → num → real). " +
			"∃Y₀:(num → num → num → (num → real) → num → real). " +
			"    clock_comparison(K, " +
			"        q, " +
			"        P, " +
			"        β, " +
			"        red, " +
			"        rep, " +
			"        w, " +
			"        b, " +
			"        m, " +
			"        d, " +
			"        F, " +
			"        H, " +
			"        J, " +
			"        C, " +
			"        n, " +
			"        E, " +
			"        V, " +
			"        o, " +
			"        M, " +
			"        X, " +
			"        T, " +
			"        idx, " +
			"        sgn, " +
			"        perm, " +
			"        x, " +
			"        y, " +
			"        u, " +
			"        Ix, " +
			"        Iy, " +
			"        Iu, " +
			"        B, " +
			"        k, " +
			"        D, " +
			"        a, " +
			"        c, " +
			"        L, " +
			"        W, " +
			"        p, " +
			"        z, " +
			"        U, " +
			"        N, " +
			"        θ, " +
			"        t, " +
			"        G, " +
			"        α, " +
			"        bit, " +
			"        I, " +
			"        pad, " +
			"        low, " +
			"        h, " +
			"        τ, " +
			"        Y, " +
			"        A, " +
			"        Z, " +
			"        L₁, " +
			"        W₁, " +
			"        Z₁, " +
			"        p₁, " +
			"        z₁, " +
			"        f, " +
			"        r, " +
			"        R, " +
			"        w₁, " +
			"        corr, " +
			"        O, " +
			"        κ, " +
			"        Ab, " +
			"        ι, " +
			"        S, " +
			"        ρ, " +
			"        φ, " +
			"        ξ, " +
			"        s, " +
			"        i, " +
			"        j, " +
			"        Δ, " +
			"        Y₀)",
	},
		"C05 · Lemma 20.2 · Clock/Tag/Compare. Choose ordered cuts giving a column whose sum is "+
			"the identity. A full letter is the cut column times multiplication times summation, so "+
			"products telescope in order. The unit letter need not be the identity on the direct "+
			"sum. Compare each actual split using its sibling walls, keeping the same-side and "+
			"infinite-direction estimates of P04. Apply homogeneous rescaling before summing the "+
			"terminal coordinates. Keep the entire output cone for horizontal frequencies from 0.9 "+
			"to 1.1 so that the subsequent controlled permutation preserves the comparison."),
})}

var FastPadRead = fastPadReadThm{family.Add(registry.ProofEntry{
	Name: "FastPadRead",
	Key:  "prop_3dcd71073a22b0a",
	Reading: "In an actual block split the destination piece is known " +
		"on the peel profile whenever the input already is, or the selected " +
		"block is a pad with displacement at least the fast threshold.",
	Deps: []registry.EntryLike{
		ClockSetup,
		IntegralCorrection,
		tensor_read.Knowledge,
		finite_polyhedra.PolygonSupport,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad low:(num → num → complex). " +
			"∀h τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁ Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → num → num → num → num → complex). " +
			"∀w₁ corr:(num → num → complex). " +
			"∀s i j l:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"high_seed(K, " +
				"    q, " +
				"    red, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu)",
			"aperture_profile(F)",
			"clock_parameters(q, m, B, k, D, a, c)",
			"B ^ 500 ≤ b",
			"b ≤ m",
			"&m ^ C ≤ exp(&B)",
			"w ≤ &B",
			"&1 / &B ≤ digit_cost(K, q)",
			"digit_cost(K, q) ≤ &B ^ 2",
			"&q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B",
			"B ^ 400 * D ≤ d",
			"integral_correction(K, " +
				"    q, " +
				"    P, " +
				"    β, " +
				"    red, " +
				"    rep, " +
				"    w, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu, " +
				"    B, " +
				"    k, " +
				"    D, " +
				"    a, " +
				"    c, " +
				"    L, " +
				"    W, " +
				"    p, " +
				"    z, " +
				"    U, " +
				"    N, " +
				"    θ, " +
				"    t, " +
				"    G, " +
				"    α, " +
				"    bit, " +
				"    I, " +
				"    pad, " +
				"    low, " +
				"    h, " +
				"    τ, " +
				"    Y, " +
				"    A, " +
				"    Z, " +
				"    L₁, " +
				"    W₁, " +
				"    Z₁, " +
				"    p₁, " +
				"    z₁, " +
				"    f, " +
				"    r, " +
				"    R, " +
				"    w₁, " +
				"    corr)",
			"s ∈ T",
			"i < n",
			"j < B ^ 3",
			"l ≤ r(s)",
			"f(s, l, 0) = 1",
			"read_provable(q, " +
				"    L₁, " +
				"    Z₁, " +
				"    additive_group(digit_ring(q ^ (m * b ^ 2))), " +
				"    λe:num. red(m * b ^ 2, R(num_pair(s, num_pair(i, j)), l, 0, f(s, l, 2), e)), " +
				"    peel_profile(Ix(idx(s)), Iy(s))) ∨ " +
				"(B < f(s, l, 3) ∧ a ≤ t(s, f(s, l, 1)) - t(s, f(s, l, 2)))",
		},
		Conclusion: "read_provable(q, " +
			"    L₁, " +
			"    Z₁, " +
			"    additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"    λe:num. red(m * b ^ 2, R(num_pair(s, num_pair(i, j)), l, 2, f(s, l, 1), e)), " +
			"    peel_profile(Ix(idx(s)), Iy(s)))",
	},
		"C15 · §20.7 · Clock/Peel/Propagate. Use ten times the positive part of the transverse "+
			"coordinate. Inside the source and destination cells, fast displacement bounds the output "+
			"profile by the larger of the holding support and the pad site. Outside the source use its "+
			"wall. Apply R07 to the product, subtract siblings in the destination cell and use the selected "+
			"wall outside. Ordinary letters preserve the profile by idempotence of infimal convolution."),
})}

var KeepTags = keepTagsThm{family.Add(registry.ProofEntry{
	Name: "KeepTags",
	Key:  "prop_8bca95d38d7e9017",
	Reading: "Subtracting the integral correction from each original lane scaled by " +
		"its digit generator passes every multiplicity test throughout the target sector.",
	Deps: []registry.EntryLike{
		ordered_windows.SlotCancellation,
		IntegerComparison,
		momentum_compact.MomentumClosure,
		ClockSetup,
		ordered_windows.CorrectionFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad low:(num → num → complex). " +
			"∀h τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁ Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → num → num → num → num → complex). " +
			"∀w₁ corr:(num → num → complex). " +
			"∀O:set(prod(real, real)). " +
			"∀i:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"high_seed(K, " +
				"    q, " +
				"    red, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu)",
			"aperture_profile(F)",
			"clock_parameters(q, m, B, k, D, a, c)",
			"B ^ 500 ≤ b",
			"b ≤ m",
			"&m ^ C ≤ exp(&B)",
			"w ≤ &B",
			"&1 / &B ≤ digit_cost(K, q)",
			"digit_cost(K, q) ≤ &B ^ 2",
			"&q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B",
			"B ^ 400 * D ≤ d",
			"integral_correction(K, " +
				"    q, " +
				"    P, " +
				"    β, " +
				"    red, " +
				"    rep, " +
				"    w, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu, " +
				"    B, " +
				"    k, " +
				"    D, " +
				"    a, " +
				"    c, " +
				"    L, " +
				"    W, " +
				"    p, " +
				"    z, " +
				"    U, " +
				"    N, " +
				"    θ, " +
				"    t, " +
				"    G, " +
				"    α, " +
				"    bit, " +
				"    I, " +
				"    pad, " +
				"    low, " +
				"    h, " +
				"    τ, " +
				"    Y, " +
				"    A, " +
				"    Z, " +
				"    L₁, " +
				"    W₁, " +
				"    Z₁, " +
				"    p₁, " +
				"    z₁, " +
				"    f, " +
				"    r, " +
				"    R, " +
				"    w₁, " +
				"    corr)",
			"∀l:real. l ∈ band_points(O) ⇒ &1 / &b ≤ l ∧ l ≤ &b",
			"i < n",
		},
		Conclusion: "digit_tag(K, " +
			"    q, " +
			"    m, " +
			"    O, " +
			"    L₁, " +
			"    W₁, " +
			"    I, " +
			"    λj:num. λe:num. low(j, p₁(e)), " +
			"    λj:num. (&m * M) ^ 40, " +
			"    A, " +
			"    λe:num. β(d) * o(i, p(p₁(e))) - corr(i, e))",
	},
		"C06 · Lemma 20.3 · Clock/Tag/Speed. Use the discarded walls and the separated "+
			"endpoints to replace each first factor by its localized part. At the given test scale "+
			"choose a common covered chunk. Feed the normalized comparison from C05 into the "+
			"graded window criterion from C04. Slow paths cannot reach the terminal cells, and the "+
			"remaining paths have full multiplicity. Pull the signed lane permutations back to the "+
			"original test. Retain the spectral inclusion of every actual cut at infinite "+
			"directions before restricting intermediate frequencies to finite coordinates."),
})}

var FreeCorrection = freeCorrectionThm{family.Add(registry.ProofEntry{
	Name: "FreeCorrection",
	Key:  "prop_919005f5d9a1a9a1",
	Reading: "On the common realization every forced subexpression has known outputs. Each job and " +
		"the complete signed correction are free on the aperture profile modulo the full precision ideal.",
	Deps: []registry.EntryLike{
		ordered_windows.CorrectionFormula,
		ordered_windows.ForcedExpression,
		FastPadRead,
		IntegralCorrection,
		tensor_read.Knowledge,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀b m d:num. " +
			"∀F:((num → real) → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C n:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀o:(num → num → complex). " +
			"∀M:real. " +
			"∀X T:set(num). " +
			"∀idx:(num → num). " +
			"∀sgn:(num → bool). " +
			"∀perm:(num → num → num → num). " +
			"∀x y u:(num → num → num → complex). " +
			"∀Ix Iy Iu:(num → prod(real, real)). " +
			"∀B k D:num. " +
			"∀a c:real. " +
			"∀L:set(num). " +
			"∀W:((num → real) → num → num → num). " +
			"∀p:(num → num). " +
			"∀z:real. " +
			"∀U:(num → set(num → real)). " +
			"∀N:(num → num). " +
			"∀θ t:(num → num → real). " +
			"∀G:(num → set(num)). " +
			"∀α:(num → complex). " +
			"∀bit:(num → num → num → num → complex). " +
			"∀I:set(num). " +
			"∀pad low:(num → num → complex). " +
			"∀h τ:(num → real). " +
			"∀Y:(num → set(num → real)). " +
			"∀A:(num → set(prod(real, real))). " +
			"∀Z:((num → real) → num → num → num). " +
			"∀L₁:set(num). " +
			"∀W₁ Z₁:((num → real) → num → num → num). " +
			"∀p₁:(num → num). " +
			"∀z₁:real. " +
			"∀f:(num → num → num → num). " +
			"∀r:(num → num). " +
			"∀R:(num → num → num → num → num → complex). " +
			"∀w₁ corr:(num → num → complex).",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"geom_price_pair(K, q, H, J)",
			"high_seed(K, " +
				"    q, " +
				"    red, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu)",
			"aperture_profile(F)",
			"clock_parameters(q, m, B, k, D, a, c)",
			"B ^ 500 ≤ b",
			"b ≤ m",
			"&m ^ C ≤ exp(&B)",
			"w ≤ &B",
			"&1 / &B ≤ digit_cost(K, q)",
			"digit_cost(K, q) ≤ &B ^ 2",
			"&q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 ≤ &B",
			"B ^ 400 * D ≤ d",
			"integral_correction(K, " +
				"    q, " +
				"    P, " +
				"    β, " +
				"    red, " +
				"    rep, " +
				"    w, " +
				"    b, " +
				"    m, " +
				"    d, " +
				"    F, " +
				"    H, " +
				"    J, " +
				"    C, " +
				"    n, " +
				"    E, " +
				"    V, " +
				"    o, " +
				"    M, " +
				"    X, " +
				"    T, " +
				"    idx, " +
				"    sgn, " +
				"    perm, " +
				"    x, " +
				"    y, " +
				"    u, " +
				"    Ix, " +
				"    Iy, " +
				"    Iu, " +
				"    B, " +
				"    k, " +
				"    D, " +
				"    a, " +
				"    c, " +
				"    L, " +
				"    W, " +
				"    p, " +
				"    z, " +
				"    U, " +
				"    N, " +
				"    θ, " +
				"    t, " +
				"    G, " +
				"    α, " +
				"    bit, " +
				"    I, " +
				"    pad, " +
				"    low, " +
				"    h, " +
				"    τ, " +
				"    Y, " +
				"    A, " +
				"    Z, " +
				"    L₁, " +
				"    W₁, " +
				"    Z₁, " +
				"    p₁, " +
				"    z₁, " +
				"    f, " +
				"    r, " +
				"    R, " +
				"    w₁, " +
				"    corr)",
		},
		Conclusion: "(∀s i j:num. " +
			"    s ∈ T ∧ i < n ∧ j < B ^ 3 ⇒ " +
			"    read_provable(q, " +
			"        L₁, " +
			"        Z₁, " +
			"        additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"        λe:num. red(m * b ^ 2, w₁(num_pair(s, num_pair(i, j)), e)), " +
			"        F) ∧ " +
			"    (∀l:num. ∀ll ww dd cc:(num → num). ∀Q:set(num). " +
			"        l ≤ r(s) ∧ " +
			"        clock_metrics(B, t(s), a, f(s), r(s), ll, ww, dd, cc, Q) ∧ " +
			"        (l ∈ Q ∨ " +
			"            (∀o₀:num. " +
			"                o₀ < N(s) ⇒ " +
			"                read_provable(q, " +
			"                    L₁, " +
			"                    Z₁, " +
			"                    additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"                    λe:num. red(m * b ^ 2, R(num_pair(s, num_pair(i, j)), l, 0, o₀, e)), " +
			"                    peel_profile(Ix(idx(s)), Iy(s))))) ⇒ " +
			"        ∀o₀:num. " +
			"            o₀ < N(s) ⇒ " +
			"            read_provable(q, " +
			"                L₁, " +
			"                Z₁, " +
			"                additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"                λe:num. red(m * b ^ 2, R(num_pair(s, num_pair(i, j)), l, 1, o₀, e)), " +
			"                peel_profile(Ix(idx(s)), Iy(s))))) ∧ " +
			"(∀i:num. " +
			"    i < n ⇒ " +
			"    knowledge(digit_ring(q), " +
			"        J, " +
			"        additive_group(digit_ring(q ^ (m * b ^ 2))), " +
			"        L₁, " +
			"        Z₁, " +
			"        λe:num. red(m * b ^ 2, corr(i, e)), " +
			"        F))",
	},
		"C07 · Lemma 20.4 · Clock/Peel/Propagate. Induct on the recorded subexpressions. Require known "+
			"inputs or a syntactic fast-pad witness. At a sum both branches qualify, and at a product run "+
			"the right branch before the left. Use C15 on blocks. On terminal cells the peel profile "+
			"dominates the positive horizontal coordinate, elsewhere use the wall. Combine the integer "+
			"coefficients and the controlled lane permutations using R07. Carry finite read derivations "+
			"through the induction and apply the zero-cost conclusion only after assembling the final signal."),
})}

var HighDigit = highDigitThm{family.Add(registry.ProofEntry{
	Name: "HighDigit",
	Key:  "prop_af21ff7d27eb6a86",

	Reading: "For each seed exponent choose a uniform bound for upgrading every high " +
		"seed. Preserve the lane count and pull the observable back along a central " +
		"projection. The resulting full digit retains the explicit correction width bound.",
	Deps: []registry.EntryLike{
		ClockSetup,
		IntegerComparison,
		KeepTags,
		FreeCorrection,
		IntegralCorrection,
		number_field_places.Places,
		integer_split.ExactSplit,
		tensor_read.FiniteRead,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀q:num. " +
			"∀P:set(complex). " +
			"∀β:(num → complex). " +
			"∀red:(num → complex → num). " +
			"∀rep:(num → num → complex). " +
			"∀w:real. " +
			"∀j:num. " +
			"∀c:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀J:(site_tensor(num, num → real) → real). " +
			"∀C:num.",
		Hypotheses: []string{
			"digit_data(K, q, P, β, red, rep, w)",
			"1000000 ≤ q",
			"100000 ≤ j",
			"&0 < c",
			"geom_price_pair(K, q, H, J)",
			"1 ≤ C",
		},
		Conclusion: "∃C₁:num. " +
			"    C ≤ C₁ ∧ " +
			"    eventually_scale(q, " +
			"        j, " +
			"        c, " +
			"        λb:num. " +
			"        λm:num. " +
			"        λL:set(prod(real, real)). " +
			"        λI:set(prod(real, real)). " +
			"        λW:set(prod(real, real)). " +
			"        ∀d:num. " +
			"        ∀F:((num → real) → real). " +
			"            m ≤ d ∧ d < m * b ^ 2 ∧ m * b ^ 2 ≤ 2 * d ∧ aperture_profile(F) ⇒ " +
			"            ∀n:num. " +
			"            ∀E:set(num). " +
			"            ∀V:((num → real) → num → num → num). " +
			"            ∀o:(num → num → complex). " +
			"            ∀M:real. " +
			"            ∀X:set(num). " +
			"            ∀T:set(num). " +
			"            ∀idx:(num → num). " +
			"            ∀sgn:(num → bool). " +
			"            ∀perm:(num → num → num → num). " +
			"            ∀x:(num → num → num → complex). " +
			"            ∀y:(num → num → num → complex). " +
			"            ∀u:(num → num → num → complex). " +
			"            ∀Ix:(num → prod(real, real)). " +
			"            ∀Iy:(num → prod(real, real)). " +
			"            ∀Iu:(num → prod(real, real)). " +
			"                high_seed(K, " +
			"                    q, " +
			"                    red, " +
			"                    b, " +
			"                    m, " +
			"                    d, " +
			"                    F, " +
			"                    H, " +
			"                    J, " +
			"                    C, " +
			"                    n, " +
			"                    E, " +
			"                    V, " +
			"                    o, " +
			"                    M, " +
			"                    X, " +
			"                    T, " +
			"                    idx, " +
			"                    sgn, " +
			"                    perm, " +
			"                    x, " +
			"                    y, " +
			"                    u, " +
			"                    Ix, " +
			"                    Iy, " +
			"                    Iu) ⇒ " +
			"                ∃E₁:set(num). " +
			"                ∃V₁:((num → real) → num → num → num). " +
			"                ∃p:(num → num). " +
			"                ∃D:set(num). " +
			"                ∃x₁:(num → num → complex). " +
			"                ∃h:(num → real). " +
			"                ∃t:(num → real). " +
			"                ∃v:(num → real). " +
			"                ∃U:(num → set(num → real)). " +
			"                ∃B:(num → set(prod(real, real))). " +
			"                ∃Z:((num → real) → num → num → num). " +
			"                ∃z:(num → num → complex). " +
			"                    split_projection(E, V, E₁, V₁, p) ∧ " +
			"                    full_digit(K, " +
			"                        q, " +
			"                        β, " +
			"                        red, " +
			"                        b, " +
			"                        m, " +
			"                        I, " +
			"                        d, " +
			"                        F, " +
			"                        H, " +
			"                        J, " +
			"                        C₁, " +
			"                        n, " +
			"                        E₁, " +
			"                        V₁, " +
			"                        D, " +
			"                        x₁, " +
			"                        h, " +
			"                        t, " +
			"                        v, " +
			"                        U, " +
			"                        B, " +
			"                        Z, " +
			"                        λi:num. λe:num. o(i, p(e)), " +
			"                        z) ∧ " +
			"                    (∀i e:num. " +
			"                        i < n ∧ e ∈ E₁ ⇒ " +
			"                        integral_width(K, " +
			"                            z(i, e), " +
			"                            &d * digit_cost(K, q) + " +
			"                            w + " +
			"                            &q * &C ^ 4 * log(digit_precision(m, b, d)) ^ 4 + " +
			"                            log(&2))))",
	},
		"C08 · Theorem 20.1 · Clock/Upgrade/Finish. Fix the seed exponent C. Write R for the "+
			"precision. Choose the clock size above the setup and correction thresholds and the bounds C "+
			"log m and qC⁴ log⁴ R. A sufficiently large fixed power of log m works uniformly since R ≤ "+
			"m¹⁰⁰. Then B⁵⁰⁰ ≤ b and 2mB⁴⁰¹ ≤ d throughout the high range. Apply the clock construction "+
			"to the supplied seed, compose the two projections and keep all n lanes. Subtract the "+
			"integral correction of width d times the digit cost from β(d) times the pulled-back "+
			"observable. The seed height and the triangle inequality contribute qC⁴ log⁴ R and log 2 in "+
			"addition to w. Apply C06 to the tag and C07 to the free residual. Cancel the nominal "+
			"increments in the two prices and transfer the joint read at 1/√R. Absorb the loss n/m²⁰⁰ + "+
			"n/R and the low-label bounds in one exponent chosen before the scale, profile and seed."),
})}
