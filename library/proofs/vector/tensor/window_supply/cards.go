package window_supply

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/bose_measure"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/power_query"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

var ProfileScaledMeet = profileScaledMeetThm{family.Add(registry.ProofEntry{
	Name: "ProfileScaledMeet",
	Key:  "prop_3f7edafd1ee565be",
	Reading: "In a local limit system let f and g be profiles at one floor on one sector and c a " +
		"scalar of the system of valuation k. The transfer of the probe of g under multiplication by c, " +
		"with the probe of f for upper bound, is the probe of the lesser of f and g + k / r: asking for " +
		"a witness w read by g with the value less c · w read by f imposes that minimum on the value.",
	Deps: []registry.EntryLike{
		momentum_profile.ProfileTheorem,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowSystemLimit,
		probe_lattice.ProbeTransferGreatest,
		probe_limit.ProbeLimitTransferGreatest,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f g:((num → real) → real). " +
			"∀c:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∀k:real.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"fst(I) < snd(I)",
			"momentum_profile(I, a, f)",
			"momentum_profile(I, a, g)",
			"window_scalar(S, c, k)",
		},
		Conclusion: "window_equal(S, " +
			"    λz:D. " +
			"        probe_transfer(window_field(S, z), " +
			"            window_scalar_map(S, c, z), " +
			"            profile_probe(S, I, a, g, z), " +
			"            profile_probe(S, I, a, f, z)), " +
			"    profile_probe(S, I, a, λξ:(num → real). min(f(ξ), g(ξ) + k / ξ(1))))",
	},
		"The minimum is a profile at the floor, below f, whose pull by c is the greater of the "+
			"floor and the minimum less k / r, which is below g; so its probe is below the transfer, "+
			"the greatest probe below that of f whose pull is below that of g. The length of the "+
			"transfer is the length of the probe of f less the directed defect of its pull given the "+
			"probe of g, the integral of f less the floor less the positive part of f − k / r − g, "+
			"which is the capacity of the minimum. Comparable probes of one finite length are one class."),
})}

var MomentumCellDecomposition = momentumCellDecompositionThm{family.Add(registry.ProofEntry{
	Name: "MomentumCellDecomposition",
	Key:  "prop_bd5d566c4579359d",
	Reading: "In a local limit system let a profile f at the floor a be supplied on a value x " +
		"of type I with values in the rings. Cut the cone of the sector into finitely many cells, " +
		"the first holding the momenta of small radius, and give on each cell finitely many pairs " +
		"of a point B and a real s with ξ · B − s below the energy of f at every momentum ξ of the " +
		"cell. Then there are scalars c(j) of the system of valuations k(j), with s + k(j) positive " +
		"for the pairs of the cell j, and for every floor b low enough a probe supplied on x such " +
		"that, with its reading attached, x is the sum of the c(j) · w(j) for values w(j) of type I " +
		"tapped at b, each w(j) supplying on the whole sector the queries from b to the points of " +
		"its cell at the scores s + k(j), with whatever multipliers of those valuations.",
	Deps: []registry.EntryLike{
		ProfileScaledMeet,
		momentum_profile.ProfileTheorem,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowResidueRing,
		tensor_window.LocalSystemPlace,
		probe_lattice.ProbeTransferOn,
		probe_lattice.ProbeTransferAttached,
		probe_limit.ProbeLimitOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀x:(D → (num → num) → num). " +
			"∀n:num. " +
			"∀E:(num → set(num → real)). " +
			"∀q:(num → num). " +
			"∀B:(num → num → num → real). " +
			"∀s:(num → num → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"window_context(S, C)",
			"fst(I) < snd(I)",
			"window_value(S, C, I, x)",
			"momentum_profile(I, a, f)",
			"window_supplied(S, C, profile_probe(S, I, a, f), x)",
			"0 < n",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ⇔ (∃j:num. j < n ∧ ξ ∈ E(j))",
			"∀i j:num. i < j ∧ j < n ⇒ E(i) ∩ E(j) = ∅",
			"∃δ:real. &0 < δ ∧ (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ ξ(1) < δ ⇒ ξ ∈ E(0))",
			"∀j e:num. " +
				"    j < n ∧ e < q(j) ⇒ " +
				"    B(j, e) ∈ vec_plane ∧ " +
				"    (∀ξ:(num → real). " +
				"        ξ ∈ E(j) ⇒ dot⟨2⟩(real_add, real_mul, ξ, B(j, e)) - s(j, e) < profile_energy(f, ξ))",
		},
		Conclusion: "∃c:(num → D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"∃k:(num → real). " +
			"∃b₀:real. " +
			"    b₀ ≤ a ∧ " +
			"    (∀j:num. j < n ⇒ window_scalar(S, c(j), k(j)) ∧ (∀e:num. e < q(j) ⇒ &0 < s(j, e) + k(j))) ∧ " +
			"    (∀b:real. " +
			"        b ≤ b₀ ⇒ " +
			"        ∃P:(D → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"        ∃w:(num → D → (num → num) → num). " +
			"            window_probe_on(S, I, P) ∧ " +
			"            window_supplied(S, C, P, x) ∧ " +
			"            (∀j:num. " +
			"                j < n ⇒ " +
			"                window_value(S, " +
			"                    λz:D. probe_attach(window_field(S, z), C(z), P(z), x(z)), " +
			"                    I, " +
			"                    w(j)) ∧ " +
			"                window_supplied(S, " +
			"                    λz:D. probe_attach(window_field(S, z), C(z), P(z), x(z)), " +
			"                    window_tap(S, I, depth_site(b)), " +
			"                    w(j)) ∧ " +
			"                (∀e:num. ∀u:(D → set(prod((num → num) → complex, (num → num) → complex))). " +
			"                    e < q(j) ∧ window_multiplier(S, u, s(j, e) + k(j)) ⇒ " +
			"                    window_supplied(S, " +
			"                        λz:D. probe_attach(window_field(S, z), C(z), P(z), x(z)), " +
			"                        window_query(S, I, u, depth_site(b), B(j, e)), " +
			"                        w(j)))) ∧ " +
			"            {z:D | " +
			"                ∀y:(num → num). " +
			"                    y ∈ cone_assignments(probe_attach(window_field(S, z), C(z), P(z), x(z))) ⇒ " +
			"                    probe_limit_carry(C, λi:D. λo:num. o, x, z, y) = " +
			"                    module_sum(S.ring(z).add, " +
			"                        S.ring(z).zero, " +
			"                        {j:num | j < n}, " +
			"                        λj:num. window_scalar_map(S, c(j), z, w(j, z, y)))} ∈ " +
			"            S.filter)",
	},
		"Take c(0) = 1: the demand at the zero momentum makes the scores of the first cell positive. "+
			"The radius is bounded below off the first cell, so a high power of p for c(j) makes every s "+
			"+ k(j) positive, and b is taken so low that b + k(j) / r ≤ a on the cell j. Let F(j) be the "+
			"probe of the greatest of b and the profiles of the queries of the cell j at the scores s + "+
			"k(j); by the demands F(j) + k(j) / r ≤ f on the cell j. The probe with witnesses w(j), j ≥ "+
			"1, reading F(j) on w(j) and F(0) on x less the sum of the c(j) · w(j), is the iterated "+
			"transfer, whose profile is the least of the F(j) + k(j) / r by ProfileScaledMeet; at each "+
			"momentum the term of its own cell is at most f, so after the join with the tap at a it is "+
			"below the probe of f and is supplied on x. Its occurrence gives the readings on the "+
			"witnesses and on the residual w(0), and each query is below the F(j) of its cell."),
})}

var MonomialProfileSupply = monomialProfileSupplyThm{family.Add(registry.ProofEntry{
	Name: "MonomialProfileSupply",
	Key:  "prop_d0847543a7a025e0",
	Reading: "In a local limit system at p with the scale t let l ≥ 1 values x(i) of types J(i) " +
		"with values in the rings supply profiles f(i) at one floor a, and let g be a profile at that " +
		"floor on a sector I containing the J(i). Fix exponents m(i) ≥ 1. Suppose that for every way " +
		"of writing each m(i) as a sum of positive parts d(i, j) and all momenta ξ(i, j) of the cone " +
		"of J(i), the zero momentum included, the energy of g at the sum of the d(i, j) · ξ(i, j) is " +
		"at most the sum of the d(i, j) times the energies of the f(i) at the ξ(i, j) plus the " +
		"valuation of the product of the multinomial coefficients of the m(i) over their parts. Then " +
		"the product of the powers of the x(i) with the exponents m(i) is a value of type I that " +
		"supplies g. The valuation of an integer N is t · log p times the exponent of p in N.",
	Deps: []registry.EntryLike{
		MomentumCellDecomposition,
		momentum_profile.ProfileTheorem,
		momentum_profile.QueryProduct,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowResidueRing,
		tensor_window.LocalSystemPlace,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeLimitSuppliedShift,
		probe_limit.ProbeLimitClosed,
		probe_limit.ProbeLimitDefectBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀l:num. " +
			"∀J:(num → prod(real, real)). " +
			"∀f:(num → (num → real) → real). " +
			"∀g:((num → real) → real). " +
			"∀x:(num → D → (num → num) → num). " +
			"∀m:(num → num).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"window_context(S, C)",
			"0 < l",
			"∀i:num. " +
				"    i < l ⇒ " +
				"    fst(J(i)) < snd(J(i)) ∧ " +
				"    sector_within(J(i), I) ∧ " +
				"    0 < m(i) ∧ " +
				"    window_value(S, C, J(i), x(i)) ∧ " +
				"    momentum_profile(J(i), a, f(i)) ∧ " +
				"    window_supplied(S, C, profile_probe(S, J(i), a, f(i)), x(i))",
			"momentum_profile(I, a, g)",
			"∀k:(num → num). ∀d:(num → num → num). ∀ξ:(num → num → num → real). " +
				"    (∀i:num. " +
				"        i < l ⇒ " +
				"        Σ_{j<k(i)} d(i, j) = m(i) ∧ " +
				"        (∀j:num. j < k(i) ⇒ 0 < d(i, j) ∧ ξ(i, j) ∈ momentum_cone(J(i)))) ⇒ " +
				"    profile_energy(g, λn:num. Σ_{i<l} (Σ_{j<k(i)} &d(i, j) * ξ(i, j, n))) ≤ " +
				"    t * " +
				"    log(&p) * " +
				"    (Σ_{i<l} (&nat_multiplicity(p, factorial(m(i))) - (Σ_{j<k(i)} &nat_multiplicity(p, factorial(d(i, j)))))) + " +
				"    (Σ_{i<l} (Σ_{j<k(i)} &d(i, j) * profile_energy(f(i), ξ(i, j))))",
		},
		Conclusion: "window_value(S, C, I, «monomial») ∧ " +
			"window_supplied(S, C, profile_probe(S, I, a, g), «monomial»)",
		Abbrev: Abbrev{
			{Name: "monomial", Text: "λz:D. λy:(num → num). " +
				"    module_sum(S.ring(z).mul, " +
				"        S.ring(z).one, " +
				"        {i:num | i < l}, " +
				"        λi:num. monoid_pow(S.ring(z).mul, S.ring(z).one, x(i, z, y), m(i)))"},
		},
	},
		"First let the f(i) be lower semicontinuous. For a momentum ξ₀ of positive radius and a height "+
			"h between the floor and g(ξ₀), each splitting of the exponents and each tuple of momenta has "+
			"a point B and scores with ξ(i, j) · B − s(i, j) below the input energies near the tuple and "+
			"val + ξ₀ · B − Σ d · s above r · h: a large multiple of the defect of the sum for B when the "+
			"weighted sum is not ξ₀, the hypothesis otherwise, and the point (a − 1) · e with one negative "+
			"score when some radius is large. Compactness gives one finite partition of each cone serving "+
			"all splittings; MomentumCellDecomposition writes each x(i) as a sum over its cells, and in "+
			"the multinomial expansion each term is a scalar times a product of witnesses on which the "+
			"product rule for queries at one point gives a query that dominates the pull of the profile "+
			"equal to h near ξ₀. Addition and the cut rule give that profile on the monomial; countably "+
			"many of them increase to g, and supply is closed in the distance of probes. Measurable inputs "+
			"are replaced by lower semicontinuous majorants at a defect below any tolerance."),
})}

var MonomialTestPrimePowers = monomialTestPrimePowersThm{family.Add(registry.ProofEntry{
	Name: "MonomialTestPrimePowers",
	Key:  "prop_4923b2f8ddb07e52",
	Reading: "The test of energies for a monomial need only be made on parts that are " +
		"powers of p, one included: if it holds for every way of writing the exponents as " +
		"sums of powers of the prime p, with all momenta of the cones, then it holds for " +
		"every way of writing them as sums of positive parts. Here β is the valuation of p.",
	Deps: []registry.EntryLike{
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. " +
			"∀β:real. " +
			"∀l:num. " +
			"∀J:(num → prod(real, real)). " +
			"∀f:(num → (num → real) → real). " +
			"∀g:((num → real) → real). " +
			"∀m:(num → num). " +
			"∀k:(num → num). " +
			"∀d:(num → num → num). " +
			"∀ξ:(num → num → num → real).",
		Hypotheses: []string{
			"nat_prime(p)",
			"∀r:(num → num). ∀q:(num → num → num). ∀ζ:(num → num → num → real). " +
				"    (∀i:num. " +
				"        i < l ⇒ " +
				"        Σ_{j<r(i)} q(i, j) = m(i) ∧ " +
				"        (∀j:num. j < r(i) ⇒ (∃e:num. q(i, j) = p ^ e) ∧ ζ(i, j) ∈ momentum_cone(J(i)))) ⇒ " +
				"    profile_energy(g, λn:num. Σ_{i<l} (Σ_{j<r(i)} &q(i, j) * ζ(i, j, n))) ≤ " +
				"    β * " +
				"    (Σ_{i<l} (&nat_multiplicity(p, factorial(m(i))) - (Σ_{j<r(i)} &nat_multiplicity(p, factorial(q(i, j)))))) + " +
				"    (Σ_{i<l} (Σ_{j<r(i)} &q(i, j) * profile_energy(f(i), ζ(i, j))))",
			"∀i:num. " +
				"    i < l ⇒ " +
				"    Σ_{j<k(i)} d(i, j) = m(i) ∧ (∀j:num. j < k(i) ⇒ 0 < d(i, j) ∧ ξ(i, j) ∈ momentum_cone(J(i)))",
		},
		Conclusion: "profile_energy(g, λn:num. Σ_{i<l} (Σ_{j<k(i)} &d(i, j) * ξ(i, j, n))) ≤ " +
			"β * " +
			"(Σ_{i<l} (&nat_multiplicity(p, factorial(m(i))) - (Σ_{j<k(i)} &nat_multiplicity(p, factorial(d(i, j)))))) + " +
			"(Σ_{i<l} (Σ_{j<k(i)} &d(i, j) * profile_energy(f(i), ξ(i, j))))",
	},
		"Split each part according to its digits in base p, repeating its momentum on the new "+
			"parts: the weighted sum of the momenta and the weighted sum of the input energies do "+
			"not change. By Legendre's formula the exponent of p in the factorial of d is (d − s) "+
			"/ (p − 1) with s the sum of the digits of d, and the exponent of p in the factorial "+
			"of p^e is (p^e − 1) / (p − 1), so the sum of the exponents over the new parts is the "+
			"exponent for the old part and the valuation term does not change either."),
})}

var ProductProfileSupply = productProfileSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProductProfileSupply",
	Key:  "prop_52973bc90ba4a531",
	Reading: "In a local limit system let l ≥ 1 values x(i) of types J(i) with values " +
		"in the rings supply profiles f(i) at one floor, and let g be a profile at that " +
		"floor on a sector containing the J(i). If the energy of g at every sum of " +
		"momenta ξ(i) of the cones of the J(i), zero momenta included, is at most the sum " +
		"of the energies of the f(i) at the ξ(i), then the product of the x(i) supplies g.",
	Deps: []registry.EntryLike{
		MonomialProfileSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀l:num. " +
			"∀J:(num → prod(real, real)). " +
			"∀f:(num → (num → real) → real). " +
			"∀g:((num → real) → real). " +
			"∀x:(num → D → (num → num) → num).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"window_context(S, C)",
			"0 < l",
			"∀i:num. " +
				"    i < l ⇒ " +
				"    fst(J(i)) < snd(J(i)) ∧ " +
				"    sector_within(J(i), I) ∧ " +
				"    window_value(S, C, J(i), x(i)) ∧ " +
				"    momentum_profile(J(i), a, f(i)) ∧ " +
				"    window_supplied(S, C, profile_probe(S, J(i), a, f(i)), x(i))",
			"momentum_profile(I, a, g)",
			"∀ξ:(num → num → real). " +
				"    (∀i:num. i < l ⇒ ξ(i) ∈ momentum_cone(J(i))) ⇒ " +
				"    profile_energy(g, λn:num. Σ_{i<l} ξ(i, n)) ≤ Σ_{i<l} profile_energy(f(i), ξ(i))",
		},
		Conclusion: "window_supplied(S, " +
			"    C, " +
			"    profile_probe(S, I, a, g), " +
			"    λz:D. λy:(num → num). " +
			"        module_sum(S.ring(z).mul, S.ring(z).one, {i:num | i < l}, λi:num. x(i, z, y)))",
	},
		"This is MonomialProfileSupply with every exponent one: the only way of writing "+
			"one as a sum of positive parts has one part, its multinomial coefficient is "+
			"one, of valuation zero, and the first power of a residue is the residue."),
})}

var FrobeniusProfileSupply = frobeniusProfileSupplyThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusProfileSupply",
	Key:  "prop_fcda630ffa3f3490",
	Reading: "In a local limit system at p with the scale t let q = p^v, v ≥ 1, and let g " +
		"be a profile at the floor a on a sector whose excess energy r · (g − a) is at most " +
		"the valuation t · log p of p at every momentum. If a value x of the type of the " +
		"sector with values in the rings supplies the profile ξ ↦ g(q · ξ), then its q-th " +
		"power supplies g: raising to the power q multiplies the radius of a reading by q.",
	Deps: []registry.EntryLike{
		MonomialProfileSupply,
		nat_multiplicity.Legendre,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀g:((num → real) → real). " +
			"∀x:(D → (num → num) → num). " +
			"∀v:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"window_context(S, C)",
			"fst(I) < snd(I)",
			"0 < v",
			"window_value(S, C, I, x)",
			"momentum_profile(I, a, g)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (g(ξ) - a) ≤ t * log(&p)",
			"window_supplied(S, C, profile_probe(S, I, a, λξ:(num → real). g(λk:num. &p ^ v * ξ(k))), x)",
		},
		Conclusion: "window_supplied(S, " +
			"    C, " +
			"    profile_probe(S, I, a, g), " +
			"    λz:D. λy:(num → num). monoid_pow(S.ring(z).mul, S.ring(z).one, x(z, y), p ^ v))",
	},
		"Use MonomialProfileSupply with one input and the exponent q. For a single part "+
			"the output momentum is q · ξ and the test is an equality. For two or more parts "+
			"the multinomial coefficient is divisible by p, so the valuation term is at least "+
			"t · log p, while the input energies with their multiplicities are at least a "+
			"times the output radius; together they cover the energy the hypothesis allows."),
})}

var GateProfileSupply = gateProfileSupplyThm{family.Add(registry.ProofEntry{
	Name: "GateProfileSupply",
	Key:  "prop_10dc92c4450b533a",
	Reading: "In a local limit system take a gate that multiplies, in the rings, two terms " +
		"whose sectors lie on the two sides of the output sector J, and let the terms supply " +
		"profiles f₁ and f₂ at one floor. A profile g on J at that floor is supplied on the " +
		"output of the gate if, at every equilibrium of the gate with shares l₁ and l₂ and " +
		"every radius r, g at the momentum of radius r and the slope of J is at most l₁ · f₁ + " +
		"l₂ · f₂ at the momenta of radii l₁ · r and l₂ · r and the slopes of the inputs: each " +
		"share gives both the radius at which its input is read and the weight of that reading.",
	Deps: []registry.EntryLike{
		ProductProfileSupply,
		momentum_profile.ProfileTheorem,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowSystemLimit,
		term_circuit.ProbeLimitFragmentReading,
		term_circuit.TermSupplyPresent,
		probe_limit.ProbeLimitAcrossExists,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀Y:(num → D → group_ops(num)). " +
			"∀Q:(num → prod(real, real)). " +
			"∀y:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀u₁ u₂:gate_term(D). " +
			"∀J:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂ g:((num → real) → real).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"window_context(S, C)",
			"term_formed(S.filter, Y, Q, N, term_gate(λz:D. S.ring(z).mul, window_group(S), J, u₁, u₂))",
			"{z:D | term_group(Y, u₁, z) = window_group(S, z) ∧ term_group(Y, u₂, z) = window_group(S, z)} ∈ " +
				"S.filter",
			"momentum_profile(term_sector(Q, u₁), a, f₁)",
			"momentum_profile(term_sector(Q, u₂), a, f₂)",
			"momentum_profile(J, a, g)",
			"term_supplied(S.filter, " +
				"    window_field(S), " +
				"    window_valuation(S), " +
				"    window_price(S), " +
				"    C, " +
				"    Y, " +
				"    Q, " +
				"    y, " +
				"    u₁, " +
				"    profile_probe(S, term_sector(Q, u₁), a, f₁))",
			"term_supplied(S.filter, " +
				"    window_field(S), " +
				"    window_valuation(S), " +
				"    window_price(S), " +
				"    C, " +
				"    Y, " +
				"    Q, " +
				"    y, " +
				"    u₂, " +
				"    profile_probe(S, term_sector(Q, u₂), a, f₂))",
			"∀s₁ s₂ s l₁ l₂ r:real. " +
				"    gate_equilibrium(term_sector(Q, u₁), term_sector(Q, u₂), J, s₁, s₂, s, l₁, l₂) ∧ &0 < r ⇒ " +
				"    g(λk:num. r * slope_direction(s, k)) ≤ " +
				"    l₁ * f₁(λk:num. l₁ * r * slope_direction(s₁, k)) + " +
				"    l₂ * f₂(λk:num. l₂ * r * slope_direction(s₂, k))",
		},
		Conclusion: "term_supplied(S.filter, " +
			"    window_field(S), " +
			"    window_valuation(S), " +
			"    window_price(S), " +
			"    C, " +
			"    Y, " +
			"    Q, " +
			"    y, " +
			"    term_gate(λz:D. S.ring(z).mul, window_group(S), J, u₁, u₂), " +
			"    profile_probe(S, J, a, g))",
	},
		"In an extension with a realization of the gate the input profiles are supplied on the "+
			"realized inputs. Extend g by the floor to the least sector containing the input "+
			"sectors. A sum of an input momentum of each cone that lies in the cone of J has both "+
			"radii positive, and divided by its radius is an equilibrium, where the test of energies "+
			"of ProductProfileSupply is the hypothesis; off the cone of J the extended energy is the "+
			"floor times the radius, which the input energies dominate. So the extended profile is "+
			"supplied on the raw product. Its probe is the probe of g across J with the floor tap on "+
			"the rest, and it is bounded, so the reading of g on the output fragment is supplied."),
})}

var WindowProductSupply = windowProductSupplyThm{family.Add(registry.ProofEntry{
	Name: "WindowProductSupply",
	Key:  "prop_a5ebd807c44158f2",
	Reading: "The product rule holds for windows: in a rescaled limit system let l ≥ 1 " +
		"values x(i) of types J(i) with values in the rings supply windows f(i) at one floor, " +
		"and let g be a window at that floor on a sector containing the J(i). If the energy " +
		"of g at every sum of momenta of the cones of the J(i), zero momenta included, is at " +
		"most the sum of the energies of the f(i), then the product of the x(i) supplies g.",
	Deps: []registry.EntryLike{
		ProductProfileSupply,
		momentum_profile.WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_lattice.ProbeOccurrenceSupplied,
		probe_limit.ProbeLimitIterateSupply,
		probe_limit.ProbeLimitCutRule,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀l:num. " +
			"∀J:(num → prod(real, real)). " +
			"∀f:(num → (num → real) → real). " +
			"∀g:((num → real) → real). " +
			"∀x:(num → prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"0 < l",
			"∀i:num. " +
				"    i < l ⇒ " +
				"    fst(J(i)) < snd(J(i)) ∧ " +
				"    sector_within(J(i), I) ∧ " +
				"    window_value(rescaled_system(V, Z), C, J(i), x(i)) ∧ " +
				"    momentum_window(J(i), a, f(i)) ∧ " +
				"    window_supplied(rescaled_system(V, Z), C, window_probe(Z, J(i), a, f(i)), x(i))",
			"momentum_window(I, a, g)",
			"∀ξ:(num → num → real). " +
				"    (∀i:num. i < l ⇒ ξ(i) ∈ momentum_cone(J(i))) ⇒ " +
				"    profile_energy(g, λn:num. Σ_{i<l} ξ(i, n)) ≤ Σ_{i<l} profile_energy(f(i), ξ(i))",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_probe(Z, I, a, g), " +
			"    λz:prod(num, D). λy:(num → num). " +
			"        module_sum(rescaled_system(V, Z).ring(z).mul, " +
			"            rescaled_system(V, Z).ring(z).one, " +
			"            {i:num | i < l}, " +
			"            λi:num. x(i, z, y)))",
	},
		"A sum of rescaled momenta is the sum of the inner momenta, and every energy of a window read "+
			"in the rescaled coordinates at the index b is the energy of the window divided by b, so the "+
			"inner profiles satisfy the test of ProductProfileSupply. Attach the input readings: they occur "+
			"in the contexts reached, so they are supplied in each inner system, where the product then "+
			"supplies the inner profile of g in every sequence of inner extensions. Supply on a large set "+
			"of rescaling indices passes to the iterated limit, and the cut rule removes the attachments."),
})}

var WindowGateSupply = windowGateSupplyThm{family.Add(registry.ProofEntry{
	Name: "WindowGateSupply",
	Key:  "prop_ded9f6284ed10057",
	Reading: "The gate rule holds for windows: in a rescaled limit system take a " +
		"gate that multiplies, in the rings, two terms whose sectors lie on the two " +
		"sides of the output sector J, and let the terms supply windows f₁ and f₂ at " +
		"one floor. A window g on J at that floor is supplied on the output of the gate " +
		"if at every equilibrium with shares l₁ and l₂ and every frequency r, g at the " +
		"frequency r is at most l₁ · f₁ + l₂ · f₂ at the frequencies l₁ · r and l₂ · r.",
	Deps: []registry.EntryLike{
		WindowProductSupply,
		momentum_profile.WindowSectorRestriction,
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowProbeOn,
		term_circuit.ProbeLimitFragmentReading,
		term_circuit.TermSupplyPresent,
		probe_limit.ProbeLimitAcrossExists,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀Y:(num → prod(num, D) → group_ops(num)). " +
			"∀Q:(num → prod(real, real)). " +
			"∀y:(num → prod(num, D) → (num → num) → num). " +
			"∀N:set(num). " +
			"∀u₁ u₂:gate_term(prod(num, D)). " +
			"∀J:prod(real, real). " +
			"∀a:real. " +
			"∀f₁ f₂ g:((num → real) → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"term_formed(rescaled_system(V, Z).filter, " +
				"    Y, " +
				"    Q, " +
				"    N, " +
				"    term_gate(λz:prod(num, D). rescaled_system(V, Z).ring(z).mul, " +
				"        window_group(rescaled_system(V, Z)), " +
				"        J, " +
				"        u₁, " +
				"        u₂))",
			"{z:prod(num, D) | " +
				"    term_group(Y, u₁, z) = window_group(rescaled_system(V, Z), z) ∧ " +
				"    term_group(Y, u₂, z) = window_group(rescaled_system(V, Z), z)} ∈ " +
				"rescaled_system(V, Z).filter",
			"momentum_window(term_sector(Q, u₁), a, f₁)",
			"momentum_window(term_sector(Q, u₂), a, f₂)",
			"momentum_window(J, a, g)",
			"term_supplied(rescaled_system(V, Z).filter, " +
				"    window_field(rescaled_system(V, Z)), " +
				"    window_valuation(rescaled_system(V, Z)), " +
				"    window_price(rescaled_system(V, Z)), " +
				"    C, " +
				"    Y, " +
				"    Q, " +
				"    y, " +
				"    u₁, " +
				"    window_probe(Z, term_sector(Q, u₁), a, f₁))",
			"term_supplied(rescaled_system(V, Z).filter, " +
				"    window_field(rescaled_system(V, Z)), " +
				"    window_valuation(rescaled_system(V, Z)), " +
				"    window_price(rescaled_system(V, Z)), " +
				"    C, " +
				"    Y, " +
				"    Q, " +
				"    y, " +
				"    u₂, " +
				"    window_probe(Z, term_sector(Q, u₂), a, f₂))",
			"∀s₁ s₂ s l₁ l₂ r:real. " +
				"    gate_equilibrium(term_sector(Q, u₁), term_sector(Q, u₂), J, s₁, s₂, s, l₁, l₂) ∧ &0 < r ⇒ " +
				"    g(λk:num. r * slope_direction(s, k)) ≤ " +
				"    l₁ * f₁(λk:num. l₁ * r * slope_direction(s₁, k)) + " +
				"    l₂ * f₂(λk:num. l₂ * r * slope_direction(s₂, k))",
		},
		Conclusion: "term_supplied(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    window_price(rescaled_system(V, Z)), " +
			"    C, " +
			"    Y, " +
			"    Q, " +
			"    y, " +
			"    term_gate(λz:prod(num, D). rescaled_system(V, Z).ring(z).mul, " +
			"        window_group(rescaled_system(V, Z)), " +
			"        J, " +
			"        u₁, " +
			"        u₂), " +
			"    window_probe(Z, J, a, g))",
	},
		"As for profiles: in an extension with a realization of the gate the input windows "+
			"are supplied on the realized inputs; g extended by the floor to the least sector "+
			"containing the input sectors is a window that satisfies the test of "+
			"WindowProductSupply, by the hypothesis on the cone of J and because the input "+
			"energies dominate the floor off it; and the probe of the extended window is the "+
			"probe of g across J with the floor tap on the rest, by WindowSectorRestriction, "+
			"bounded by WindowFloorRule, so the reading of g on the output fragment is supplied."),
})}

var WindowFrobeniusSupply = windowFrobeniusSupplyThm{family.Add(registry.ProofEntry{
	Name: "WindowFrobeniusSupply",
	Key:  "prop_ecc5eee48337a1cb",
	Reading: "The Frobenius rule holds for windows at a positive scale κ, with κ · log p in " +
		"place of the valuation of p: for q = p^v, v ≥ 1, and a window g at the floor a with r · (g " +
		"− a) ≤ κ · log p everywhere, a value x that supplies the window ξ ↦ g(q · ξ) has a q-th " +
		"power that supplies g. Raising to the power q multiplies the frequency of a reading by q.",
	Deps: []registry.EntryLike{
		FrobeniusProfileSupply,
		momentum_profile.WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_lattice.ProbeOccurrenceSupplied,
		probe_limit.ProbeLimitIterateSupply,
		probe_limit.ProbeLimitCutRule,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀g:((num → real) → real). " +
			"∀x:(prod(num, D) → (num → num) → num). " +
			"∀v:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"0 < v",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"momentum_window(I, a, g)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (g(ξ) - a) ≤ κ * log(&p)",
			"window_supplied(rescaled_system(V, Z), " +
				"    C, " +
				"    window_probe(Z, I, a, λξ:(num → real). g(λk:num. &p ^ v * ξ(k))), " +
				"    x)",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_probe(Z, I, a, g), " +
			"    λz:prod(num, D). λy:(num → num). " +
			"        monoid_pow(rescaled_system(V, Z).ring(z).mul, " +
			"            rescaled_system(V, Z).ring(z).one, " +
			"            x(z, y), " +
			"            p ^ v))",
	},
		"At the rescaling index b the inner radius is r / b and the valuation of p is t(b) · "+
			"log p = κ · log p / b, so the inner profile of g satisfies the energy bound of "+
			"FrobeniusProfileSupply, and the inner profile of ξ ↦ g(q · ξ) is the inner profile "+
			"of g read at q · ξ. Attach the input reading, apply the inner rule in every sequence "+
			"of inner extensions for a large set of indices, pass to the iterated limit and cut."),
})}

var WindowDescent = windowDescentThm{family.Add(registry.ProofEntry{
	Name: "WindowDescent",
	Key:  "prop_632b1d26ae079f11",
	Reading: "In a rescaled limit system of a positive scale κ a window f at the floor a " +
		"whose excess energy r · (f − a) is at most L · κ · log p everywhere, L ≥ 1, descends " +
		"to the quotients of the rings by the multiples of p^L: the chosen descent is a probe " +
		"on the quotients, above their floor tap, whose pull along the projections is the " +
		"probe of the window. It is below the tap at every height that bounds the window.",
	Deps: []registry.EntryLike{
		probe_limit.ProbeLimitDescentCriterion,
		momentum_profile.WindowScalarPull,
		momentum_profile.RescaledConstantValuation,
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowProbeOn,
		tensor_window.WindowQuotientGroup,
		tensor_window.WindowResidueRing,
		tensor_window.RescaledSystemOn,
		tensor_window.WindowSystemLimit,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀L:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"0 < L",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &L * κ * log(&p)",
		},
		Conclusion: "probe_limit_descent(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    window_price(rescaled_system(V, Z)), " +
			"    window_group(rescaled_system(V, Z)), " +
			"    window_quotient(rescaled_system(V, Z), p, L), " +
			"    window_quotient_map(rescaled_system(V, Z), p, L), " +
			"    I, " +
			"    a, " +
			"    window_probe(Z, I, a, f), " +
			"    «down») ∧ " +
			"(∀h:real. " +
			"    (∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ f(ξ) ≤ h) ⇒ " +
			"    window_below(rescaled_system(V, Z), " +
			"        «down», " +
			"        λz:prod(num, D). " +
			"            probe_tap(window_field(rescaled_system(V, Z), z), " +
			"                window_quotient(rescaled_system(V, Z), p, L, z), " +
			"                I, " +
			"                depth_site(h))))",
		Abbrev: Abbrev{
			{Name: "down", Text: "window_descended(rescaled_system(V, Z), " +
				"    p, " +
				"    L, " +
				"    I, " +
				"    a, " +
				"    window_probe(Z, I, a, f))"},
		},
	},
		"The projections are homomorphisms of the additive groups of the rings onto the quotients, "+
			"with kernel the multiples of p^L. A kernel value tapped at the floor is p^L times a value "+
			"tapped at the floor, a preimage chosen as a function of the value, so reading the window on "+
			"it is reading its pull by p^L on that value. The rescaled valuation of p^L is L · κ · log p "+
			"by RescaledConstantValuation, so by WindowScalarPull and the energy bound the pull is the "+
			"floor. The window is bounded, so its probe is below a tap, and ProbeLimitDescentCriterion "+
			"gives a descent, which the choice names, below every tap that bounds the window."),
})}

var WindowDescentRestriction = windowDescentRestrictionThm{family.Add(registry.ProofEntry{
	Name: "WindowDescentRestriction",
	Key:  "prop_a61f15b641515ee3",
	Reading: "Descent commutes with restriction to sectors: under the energy " +
		"bound of descent modulo p^L, the restriction to a subsector J of the descent " +
		"of the probe of a window on I is the descent of the probe of the window on J.",
	Deps: []registry.EntryLike{
		WindowDescent,
		momentum_profile.WindowSectorRestriction,
		probe_limit.ProbeLimitDescentCriterion,
		probe_limit.ProbeRestrictOn,
		probe_limit.ProbeRestrictDefect,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀L:num. " +
			"∀J:prod(real, real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"0 < L",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &L * κ * log(&p)",
			"fst(J) < snd(J)",
			"sector_within(J, I)",
		},
		Conclusion: "window_equal(rescaled_system(V, Z), " +
			"    λz:prod(num, D). " +
			"        probe_restrict( " +
			"            window_descended(rescaled_system(V, Z), p, L, I, a, window_probe(Z, I, a, f), z), " +
			"            J), " +
			"    window_descended(rescaled_system(V, Z), p, L, J, a, window_probe(Z, J, a, f)))",
	},
		"Restriction changes the port sector only, so it commutes with pull along the projections "+
			"and keeps the order of the limit; the restriction of the descent on I is therefore a probe "+
			"on the quotients above the floor tap whose pull is the restriction of the probe of the "+
			"window, which is the probe of the window on J by WindowSectorRestriction. The window on J "+
			"descends by WindowDescent, and two probes through which one probe descends are one class."),
})}

var WindowDescentRepresentative = windowDescentRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "WindowDescentRepresentative",
	Key:  "prop_52f042fa670458c4",
	Reading: "Under the energy bound of descent modulo p^L the reading of a window " +
		"does not depend on the representative: on two values of the rings of one type, " +
		"both tapped at the floor, that have one class modulo p^L at every assignment, " +
		"the readings of the window have costs of one class and are supplied together.",
	Deps: []registry.EntryLike{
		WindowDescent,
		tensor_window.WindowQuotientGroup,
		tensor_window.WindowSystemLimit,
		tensor_window.RescaledSystemOn,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitDefectBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀L:num. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"0 < L",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ &L * κ * log(&p)",
			"window_context(rescaled_system(V, Z), C)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_value(rescaled_system(V, Z), C, I, y)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(a)), x)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(a)), y)",
			"{z:prod(num, D) | " +
				"    ∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ " +
				"        window_quotient_map(rescaled_system(V, Z), p, L, z, x(z, w)) = " +
				"        window_quotient_map(rescaled_system(V, Z), p, L, z, y(z, w))} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_cost(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x), " +
			"    window_cost(rescaled_system(V, Z), C, window_probe(Z, I, a, f), y)) ∧ " +
			"(window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x) ⇔ " +
			"    window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), y))",
	},
		"By WindowDescent the probe of the window is, both ways in the order of the limit, "+
			"the pull of its descent along the projections, so its cost on a value has the class "+
			"of the cost of that pull; on a value tapped at the floor the pull costs what the "+
			"descent costs on the image of the value, and the two values have one image. The same "+
			"holds in every sequence of extensions, which gives the equivalence of the supplies."),
})}

var WindowResidueFieldProduct = windowResidueFieldProductThm{family.Add(registry.ProofEntry{
	Name: "WindowResidueFieldProduct",
	Key:  "prop_ee0e98fb9ef3b3fb",
	Reading: "In a local limit system, for m a positive power of p, on a large set of " +
		"indices the classes modulo p of the Teichmüller lifts are closed under the product of " +
		"the ring: the class of the product of two of them is the class of the product of " +
		"their lifts, the lift of a product being the product of the lifts; the class of one " +
		"is among them; and each is fixed by the m-th power. With the sums of the quotient " +
		"they are the field of m elements inside the quotient of the ring by the multiples of p.",
	Deps: []registry.EntryLike{
		tensor_window.WindowResidueField,
		tensor_window.WindowResidueRing,
		tensor_window.WindowQuotientGroup,
		tensor_window.TeichmullerResidueLabels,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀v:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < v",
		},
		Conclusion: "{i:D | " +
			"    (∀y z:num. " +
			"        y ∈ «field»(i).carrier ∧ z ∈ «field»(i).carrier ⇒ " +
			"        window_quotient_map(S, p, 1, i, S.ring(i).mul(y, z)) ∈ «field»(i).carrier ∧ " +
			"        teichmuller_lift(S, " +
			"            p, " +
			"            p ^ v, " +
			"            i, " +
			"            window_quotient_map(S, p, 1, i, S.ring(i).mul(y, z))) = " +
			"        teichmuller_lift(S, p, p ^ v, i, y) * teichmuller_lift(S, p, p ^ v, i, z)) ∧ " +
			"    window_quotient_map(S, p, 1, i, S.ring(i).one) ∈ «field»(i).carrier ∧ " +
			"    (∀y:num. " +
			"        y ∈ «field»(i).carrier ⇒ " +
			"        window_quotient_map(S, p, 1, i, monoid_pow(S.ring(i).mul, S.ring(i).one, y, p ^ v)) = " +
			"        y)} ∈ " +
			"S.filter",
		Abbrev: Abbrev{
			{Name: "field", Text: "window_residue_field(S, p, p ^ v)"},
		},
	},
		"The Teichmüller lifts are the roots of X^m − X, closed under products, and on a large "+
			"set of indices they lie in the number field of the index and reduce into its ring. An "+
			"element of the field is the class of the residue of its lift, by WindowResidueField, and "+
			"the residue is a homomorphism of rings, so the product of two elements is congruent "+
			"modulo p to the residue of the product of their lifts, a lift again; the m classes being "+
			"distinct, that lift is the lift of the class. The m-th power of a lift is the lift."),
})}

var FieldProbeOn = fieldProbeOnThm{family.Add(registry.ProofEntry{
	Name: "FieldProbeOn",
	Key:  "prop_6f6e0bdcd70ec115",
	Reading: "In a rescaled limit system of a positive scale κ, for a window f " +
		"at the floor a with r · (f − a) ≤ κ · log p everywhere and m = p^v, v ≥ 1, " +
		"the probe of the window on the field of m elements is a probe of the system " +
		"on the fields with the port sector of the window, above their floor tap.",
	Deps: []registry.EntryLike{
		WindowDescent,
		tensor_window.WindowResidueField,
		tensor_window.RescaledSystemOn,
		probe_lattice.ProbePullOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀v:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"0 < v",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ κ * log(&p)",
		},
		Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
			"    window_field(rescaled_system(V, Z)), " +
			"    window_valuation(rescaled_system(V, Z)), " +
			"    window_residue_field(rescaled_system(V, Z), p, p ^ v), " +
			"    λz:prod(num, D). I, " +
			"    «reading») ∧ " +
			"window_below(rescaled_system(V, Z), " +
			"    λz:prod(num, D). " +
			"        probe_tap(window_field(rescaled_system(V, Z), z), " +
			"            window_residue_field(rescaled_system(V, Z), p, p ^ v, z), " +
			"            I, " +
			"            depth_site(a)), " +
			"    «reading»)",
		Abbrev: Abbrev{
			{Name: "reading", Text: "field_probe(rescaled_system(V, Z), " +
				"    p, " +
				"    p ^ v, " +
				"    I, " +
				"    a, " +
				"    window_probe(Z, I, a, f))"},
		},
	},
		"By WindowDescent with L = 1 the descent is, on a large set of indices, a probe on the "+
			"quotient of the ring by the multiples of p with the port sector of the window. By "+
			"WindowResidueField the field is there a finite subgroup of that quotient, so the inclusion "+
			"is a homomorphism and the pull along it is a probe on the field above the floor tap."),
})}

var TeichmullerLiftTapped = teichmullerLiftTappedThm{family.Add(registry.ProofEntry{
	Name: "TeichmullerLiftTapped",
	Key:  "prop_1d91593139c9d454",
	Reading: "In a rescaled limit system let y be a value of type I in the field of m " +
		"elements, m = p^v, tapped at a floor. The residue of its Teichmüller lift is a value " +
		"of type I with values in the rings, tapped at the same floor, whose class modulo p is y.",
	Deps: []registry.EntryLike{
		tensor_window.WindowResidueField,
		tensor_window.WindowResidueRing,
		tensor_window.WindowSystemLimit,
		tensor_window.RescaledSystemOn,
		probe_lattice.ProbeExplicitTapSupplied,
		probe_limit.ProbeLimitCutRule,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀v:num. " +
			"∀y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"0 < v",
			"fst(I) < snd(I)",
			"window_context(rescaled_system(V, Z), C)",
			"probe_limit_argument(rescaled_system(V, Z).filter, " +
				"    C, " +
				"    window_residue_field(rescaled_system(V, Z), p, p ^ v), " +
				"    λz:prod(num, D). I, " +
				"    y)",
			"window_supplied(rescaled_system(V, Z), " +
				"    C, " +
				"    λz:prod(num, D). " +
				"        probe_tap(window_field(rescaled_system(V, Z), z), " +
				"            window_residue_field(rescaled_system(V, Z), p, p ^ v, z), " +
				"            I, " +
				"            depth_site(a)), " +
				"    y)",
		},
		Conclusion: "window_value(rescaled_system(V, Z), C, I, «lift») ∧ " +
			"window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_tap(rescaled_system(V, Z), I, depth_site(a)), " +
			"    «lift») ∧ " +
			"{z:prod(num, D) | " +
			"    ∀w:(num → num). " +
			"        w ∈ cone_assignments(C(z)) ⇒ " +
			"        window_quotient_map(rescaled_system(V, Z), p, 1, z, «lift»(z, w)) = y(z, w)} ∈ " +
			"rescaled_system(V, Z).filter",
		Abbrev: Abbrev{
			{Name: "lift", Text: "λz:prod(num, D). λw:(num → num). " +
				"    window_residue(rescaled_system(V, Z), " +
				"        z, " +
				"        window_constant(rescaled_system(V, Z), " +
				"            z, " +
				"            teichmuller_lift(rescaled_system(V, Z), p, p ^ v, z, y(z, w))))"},
		},
	},
		"On a large set of indices every element of the field is the class of the residue of its "+
			"Teichmüller lift, by WindowResidueField in the inner systems. The residue of the lift "+
			"is a function of y, so it has the type of y; and with the tap of y attached, an "+
			"explicit tap, a map at its site computes the tap of a function of y, which is therefore "+
			"supplied at no cost in every extension, and the cut rule removes the attachment."),
})}

var FieldProbeReading = fieldProbeReadingThm{family.Add(registry.ProofEntry{
	Name: "FieldProbeReading",
	Key:  "prop_bd67410e69d1a705",
	Reading: "In a rescaled limit system of a positive scale κ let f be a window at the " +
		"floor a with r · (f − a) ≤ κ · log p everywhere. On a value y of the field of m " +
		"elements tapped at the floor, the reading of the probe of the window on the field " +
		"has the cost, as a class, of the reading of the window on any value x of the rings " +
		"of the same type that is tapped at the floor and has y for class modulo p, and the " +
		"two are supplied together: the reading does not depend on the representative. By " +
		"TeichmullerLiftTapped the residue of the Teichmüller lift of y is such a value.",
	Deps: []registry.EntryLike{
		WindowDescent,
		FieldProbeOn,
		tensor_window.WindowQuotientGroup,
		tensor_window.WindowResidueField,
		probe_limit.ProbeLimitPullReading,
		probe_limit.ProbeLimitDefectBound,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀v:num. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"0 < v",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ κ * log(&p)",
			"window_context(rescaled_system(V, Z), C)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(a)), x)",
			"probe_limit_argument(rescaled_system(V, Z).filter, " +
				"    C, " +
				"    window_residue_field(rescaled_system(V, Z), p, p ^ v), " +
				"    λz:prod(num, D). I, " +
				"    y)",
			"window_supplied(rescaled_system(V, Z), " +
				"    C, " +
				"    λz:prod(num, D). " +
				"        probe_tap(window_field(rescaled_system(V, Z), z), " +
				"            window_residue_field(rescaled_system(V, Z), p, p ^ v, z), " +
				"            I, " +
				"            depth_site(a)), " +
				"    y)",
			"{z:prod(num, D) | " +
				"    ∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ " +
				"        window_quotient_map(rescaled_system(V, Z), p, 1, z, x(z, w)) = y(z, w)} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_cost(rescaled_system(V, Z), C, «reading», y), " +
			"    window_cost(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x)) ∧ " +
			"(window_supplied(rescaled_system(V, Z), C, «reading», y) ⇔ " +
			"    window_supplied(rescaled_system(V, Z), C, window_probe(Z, I, a, f), x))",
		Abbrev: Abbrev{
			{Name: "reading", Text: "field_probe(rescaled_system(V, Z), " +
				"    p, " +
				"    p ^ v, " +
				"    I, " +
				"    a, " +
				"    window_probe(Z, I, a, f))"},
		},
	},
		"The probe of the window is, both ways in the order of the limit, the pull of its "+
			"descent along the projections, so on x its cost has the class of the cost of that pull, "+
			"which on a value tapped at the floor is the cost of the descent on the image of x, that "+
			"is on y. The probe on the field is the pull of the descent along the inclusion, and y "+
			"is tapped at the floor as a value of the field, so its cost on y has the same class."),
})}

var MomentumBandSection = momentumBandSectionThm{family.Add(registry.ProofEntry{
	Name: "MomentumBandSection",
	Key:  "prop_e7feddb64acf34d1",
	Reading: "A band of a sector from a radius A to m times A, m ≥ 2, is a section of the dilation " +
		"by m: it meets the orbit of every momentum of positive radius of the cone exactly once.",
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀A:real. ∀m:num.",
		Hypotheses: []string{
			"&0 < A",
			"2 ≤ m",
		},
		Conclusion: "dilation_section(I, m, momentum_band(I, A, m))",
	},
		"The band is the cone cut by two conditions on the radius, a Borel set with radii "+
			"between A and m · A. For a momentum of positive radius r exactly one integer j has "+
			"m^j · r in the half-open range from A to m · A, the dilate by m^j lies in the cone, "+
			"and it is the only point of the orbit in the band; so the exceptional sets are empty."),
})}

var DilationSectionMeasure = dilationSectionMeasureThm{family.Add(registry.ProofEntry{
	Name: "DilationSectionMeasure",
	Key:  "prop_8a49aa73bd71691d",
	Reading: "A section of the dilation by m on the cone of a sector has the measure of " +
		"one period under the measure of windows: the angular mass of the sector times log m.",
	Deps: []registry.EntryLike{
		MomentumBandSection,
		momentum_profile.WindowMeasureBand,
		momentum_profile.WindowIntegralDilation,
	},
	Build: family.Card(Statement{
		Binders: "∀I:prod(real, real). ∀m:num. ∀E:set(num → real).",
		Hypotheses: []string{
			"fst(I) ≤ snd(I)",
			"2 ≤ m",
			"dilation_section(I, m, E)",
		},
		Conclusion: "window_measure(E) = extended_of_real(sector_width(I, {depth_site(&1)}) * log(&m))",
	},
		"Cut the section by the dilates of one band and move each piece into the band by a dilation, "+
			"which preserves the measure. Almost every momentum of the band has exactly one point of the "+
			"section on its orbit, so the moved pieces are disjoint up to a null set and cover the band up "+
			"to a null set; the measure of the band is that of its closure, which WindowMeasureBand gives."),
})}

var ResidueLabelLetters = residueLabelLettersThm{family.Add(registry.ProofEntry{
	Name: "ResidueLabelLetters",
	Key:  "prop_8bd503bcc7fd9778",
	Reading: "In a local limit system a set of residue labels for the field of q = p^v elements " +
		"has, on a large set of indices, q distinct letters in the ring of the index: the labels " +
		"lie in the number field of the index, reduce into its ring, and have pairwise distinct " +
		"residues. A fresh variable ranging over the labels has these q letters for alphabet.",
	Deps: []registry.EntryLike{
		tensor_window.LocalSystemPlace,
		tensor_window.WindowResidueRing,
		tensor_window.WindowSystemLimit,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀v:num. " +
			"∀L:set(complex).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < v",
			"{i:D | residue_labels(p, window_place(p, S.point(i)), p ^ v, L)} ∈ S.filter",
		},
		Conclusion: "{i:D | " +
			"    L ⊆ S.base(i).carrier ∧ " +
			"    window_letters(S, i, L) ⊆ S.ring(i).carrier ∧ " +
			"    finite(window_letters(S, i, L)) ∧ " +
			"    card(window_letters(S, i, L)) = p ^ v ∧ " +
			"    (∀x y:complex. " +
			"        x ∈ L ∧ " +
			"        y ∈ L ∧ " +
			"        window_residue(S, i, window_constant(S, i, x)) = " +
			"        window_residue(S, i, window_constant(S, i, y)) ⇒ " +
			"        x = y)} ∈ " +
			"S.filter",
	},
		"The labels are finitely many algebraic numbers, so they lie in the number field of the "+
			"index on a large set, and they are integral at the place, so by LocalSystemPlace their "+
			"constants are integral scalars, which reduce into the ring. The difference of two labels "+
			"is a unit of the valuation ring, of valuation zero, while the precision tends to "+
			"infinity; so their constants are not congruent at the precision and their residues differ."),
})}

var ResidueSaturationStep = residueSaturationStepThm{family.Add(registry.ProofEntry{
	Name: "ResidueSaturationStep",
	Key:  "prop_7a4e604375538916",
	Reading: "One rise of the temperature in the inner system of a rescaling index b. Fix a local " +
		"limit system at p, a set L of residue labels for the field of q = p^v elements, a sector, " +
		"heights a ≤ h, a section E of the dilation by q whose radii are below q · A, and a number d " +
		"≥ 1 of periods. Then there is a positive step η₀, depending on these data only, such that " +
		"for every context, every value x with values in the labels on which the rectangle of height " +
		"h on E, read in the rescaled coordinates, is supplied, and every tap of x at a height s " +
		"between a and h, the tap at s + η with η ≤ η₀ and s + η ≤ h costs at most η times the sum of " +
		"the capacity measure of the momenta of rescaled radius at least q^d · A and of (q − 1) · A / " +
		"b. The step is chosen after b and d and before the height s, the context and the value.",
	Deps: []registry.EntryLike{
		ResidueLabelLetters,
		FrobeniusProfileSupply,
		tensor_window.LocalSystemPlace,
		tensor_window.WindowResidueRing,
		momentum_profile.ProfileTheorem,
		momentum_profile.QueryTapRecovery,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowQueryProbe,
		power_query.PowerSendRecovery,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitSuppliedShift,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀v b:num. " +
			"∀L:set(complex). " +
			"∀I:prod(real, real). " +
			"∀a h A:real. " +
			"∀E:set(num → real). " +
			"∀d:num.",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < v",
			"0 < b",
			"{i:D | residue_labels(p, window_place(p, S.point(i)), p ^ v, L)} ∈ S.filter",
			"fst(I) < snd(I)",
			"a ≤ h",
			"dilation_section(I, p ^ v, E)",
			"&0 < A",
			"∀ξ:(num → real). ξ ∈ E ⇒ ξ(1) < &p ^ v * A",
			"0 < d",
		},
		Conclusion: "∃η₀:real. " +
			"    &0 < η₀ ∧ " +
			"    (∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"    ∀x:(D → (num → num) → num). " +
			"    ∀s η:real. " +
			"        window_context(S, C) ∧ " +
			"        window_value(S, C, I, x) ∧ " +
			"        {i:D | " +
			"            ∀y:(num → num). y ∈ cone_assignments(C(i)) ⇒ x(i, y) ∈ window_letters(S, i, L)} ∈ " +
			"        S.filter ∧ " +
			"        window_supplied(S, " +
			"            C, " +
			"            profile_probe(S, " +
			"                I, " +
			"                a, " +
			"                λξ:(num → real). window_rectangle(a, h, E, λk:num. &b * ξ(k))), " +
			"            x) ∧ " +
			"        window_supplied(S, C, window_tap(S, I, depth_site(s)), x) ∧ " +
			"        a ≤ s ∧ " +
			"        &0 < η ∧ " +
			"        η ≤ η₀ ∧ " +
			"        s + η ≤ h ⇒ " +
			"        ultra_below(S.filter, " +
			"            window_cost(S, C, window_tap(S, I, depth_site(s + η)), x), " +
			"            λi:D. " +
			"                η * " +
			"                (capacity_integral(I, " +
			"                        λξ:(num → real). COND(&p ^ (v * d) * A ≤ &b * ξ(1), &1, &0)) + " +
			"                    (&p ^ v - &1) * A / &b)))",
	},
		"Each label x has x^q − x in the maximal ideal of the place, so a root of p of high order, a "+
			"scalar τ of positive valuation, divides all the x^(q^j) − x in the valuation ring; take η₀ with "+
			"q^d · A · η₀ at most b times the valuations of p and of τ. Joining the rectangle with the tap "+
			"at s and lowering it gives the rectangle of height s + η on E at the floor s. For the part of a "+
			"dilate q^j · E, j ≥ 0, between the radii A and q^d · A, the rectangle g of that height has "+
			"g(q^j · ξ) above the floor only in E, so it is supplied on x; its excess energy at the inner "+
			"radius is at most q^d · A · η / b, so FrobeniusProfileSupply gives g on the q^j-th power of x, "+
			"and the same bound makes the pull of g by τ the floor, so g is supplied on x. These parts cover "+
			"the radii from A to q^d · A up to a null set, the radii of E being below q · A. The query from "+
			"s to the depth s + η at the inner score η · A / b, or at available scores decreasing to it, "+
			"exceeds the supplied profile by at most η on the radii from q^d · A on and nowhere else, so it "+
			"costs at most η times the capacity measure of that tail; with it attached, the recovery of a "+
			"tap of a value with q distinct residues from its powers costs at most q − 1 times the score."),
})}

var ResidueSaturationInner = residueSaturationInnerThm{family.Add(registry.ProofEntry{
	Name: "ResidueSaturationInner",
	Key:  "prop_7b1a063cad928469",
	Reading: "The bound at a fixed rescaling index. With the data of one rise, in every context " +
		"in which the rectangle of height h on E, read in the rescaled coordinates of the index b, is " +
		"supplied on a value x with values in the labels, the tap of x at h costs at most h − a times " +
		"the sum of the capacity measure of the momenta of rescaled radius at least q^d · A and of (q " +
		"− 1) · A / b, for every number d of periods; and so at most (h − a) · (q − 1) · A / b, the " +
		"tail vanishing as d grows at the fixed index. The number of steps of the rise has dropped out.",
	Deps: []registry.EntryLike{
		ResidueSaturationStep,
		momentum_profile.CapacityMeasureDensity,
		momentum_profile.ProfileProbeOn,
		tensor_window.WindowReadingBound,
		probe_lattice.ProbeListCostOrder,
		probe_lattice.ProbeCostNonneg,
		bose_measure.BoseMeasure,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:real. " +
			"∀S:window_system(D). " +
			"∀v b:num. " +
			"∀L:set(complex). " +
			"∀I:prod(real, real). " +
			"∀a h A:real. " +
			"∀E:set(num → real). " +
			"∀C:(D → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x:(D → (num → num) → num).",
		Hypotheses: []string{
			"local_limit_system(H, p, t, S)",
			"0 < v",
			"0 < b",
			"{i:D | residue_labels(p, window_place(p, S.point(i)), p ^ v, L)} ∈ S.filter",
			"fst(I) < snd(I)",
			"a ≤ h",
			"dilation_section(I, p ^ v, E)",
			"&0 < A",
			"∀ξ:(num → real). ξ ∈ E ⇒ ξ(1) < &p ^ v * A",
			"window_context(S, C)",
			"window_value(S, C, I, x)",
			"{i:D | ∀y:(num → num). y ∈ cone_assignments(C(i)) ⇒ x(i, y) ∈ window_letters(S, i, L)} ∈ S.filter",
			"window_supplied(S, " +
				"    C, " +
				"    profile_probe(S, I, a, λξ:(num → real). window_rectangle(a, h, E, λk:num. &b * ξ(k))), " +
				"    x)",
		},
		Conclusion: "(∀d:num. " +
			"    0 < d ⇒ " +
			"    ultra_below(S.filter, " +
			"        window_cost(S, C, window_tap(S, I, depth_site(h)), x), " +
			"        λi:D. " +
			"            (h - a) * " +
			"            (capacity_integral(I, " +
			"                    λξ:(num → real). COND(&p ^ (v * d) * A ≤ &b * ξ(1), &1, &0)) + " +
			"                (&p ^ v - &1) * A / &b))) ∧ " +
			"ultra_below(S.filter, " +
			"    window_cost(S, C, window_tap(S, I, depth_site(h)), x), " +
			"    λi:D. (h - a) * (&p ^ v - &1) * A / &b)",
	},
		"The rectangle supplies the tap at a. Divide the rise from a to h into equal steps below the "+
			"step of ResidueSaturationStep for the given d and attach the taps in turn: each context "+
			"reached supplies the rectangle and the tap before, so the bounds of the steps, linear in "+
			"the step, add up to the bound with h − a, and the last tap alone costs at most the joint "+
			"cost. The capacity measure of the momenta of radius at least a positive number is finite "+
			"and tends to zero as the number grows, which gives the second bound from the first."),
})}

var ResidueSaturation = residueSaturationThm{family.Add(registry.ProofEntry{
	Name: "ResidueSaturation",
	Key:  "prop_bd0604872f8e0617",
	Reading: "In a rescaled limit system, at any scale, let residue labels for the field " +
		"of q = p^v elements be chosen at each rescaling index and kept fixed during the " +
		"inner limit, and let E be a section of the dilation by q on the cone of a sector I: " +
		"a band from a radius to q times it, or any Borel set in a compact range of positive " +
		"radii that meets almost every orbit exactly once. On a value of type I with values " +
		"in the labels, reading the rectangle of height h ≥ a on E is equivalent to tapping " +
		"the value at h: a whole period of frequencies recovers an ordinary tap.",
	Deps: []registry.EntryLike{
		ResidueSaturationInner,
		momentum_profile.WindowFloorRule,
		momentum_profile.WindowProbeOn,
		tensor_window.RescaledSystemOn,
		probe_lattice.ProbeOccurrenceSupplied,
		probe_limit.ProbeLimitIterateSupply,
		probe_limit.ProbeLimitCutRule,
		probe_limit.ProbeLimitOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:num. " +
			"∀L:(num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀E:set(num → real). " +
			"∀x:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"0 < v",
			"{z:prod(num, D) | " +
				"    residue_labels(p, window_place(p, rescaled_system(V, Z).point(z)), p ^ v, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"dilation_section(I, p ^ v, E)",
			"window_value(rescaled_system(V, Z), C, I, x)",
			"{z:prod(num, D) | " +
				"    ∀y:(num → num). " +
				"        y ∈ cone_assignments(C(z)) ⇒ " +
				"        x(z, y) ∈ window_letters(rescaled_system(V, Z), z, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
		},
		Conclusion: "window_supplied(rescaled_system(V, Z), " +
			"    C, " +
			"    window_probe(Z, I, a, window_rectangle(a, h, E)), " +
			"    x) ⇔ " +
			"window_supplied(rescaled_system(V, Z), C, window_tap(rescaled_system(V, Z), I, depth_site(h)), x)",
	},
		"The tap at h supplies the rectangle by WindowFloorRule. Conversely attach the rectangle. At a "+
			"rescaling index b the contexts reached supply it in the inner system, where it occurs, so by "+
			"ResidueSaturationInner, with A above the radii of E divided by q, the tap at h costs at most (h "+
			"− a) · (q − 1) · A / b in every sequence of inner extensions: first the number of periods tends "+
			"to infinity at the fixed index, which removes the tail, and only then does the index grow, "+
			"which removes the error of the lifts. A cost below every tolerance on a large set of rescaling "+
			"indices is supply in the iterated limit, and the cut rule removes the attached rectangle."),
})}

var ResidueLabelCapacity = residueLabelCapacityThm{family.Add(registry.ProofEntry{
	Name: "ResidueLabelCapacity",
	Key:  "prop_e6d156ae16a349a3",
	Reading: "In a rescaled limit system adjoin to a context a fresh variable of the sector I " +
		"ranging over the residue labels of the field of q = p^v elements, with only its tap at the " +
		"floor a. A window at that floor that rises above it only on a set meeting almost every " +
		"orbit of the dilation by q at most once costs, on the fresh variable, its whole capacity, " +
		"the integral of f − a against the measure of windows; and it costs the same on the sum of " +
		"the fresh variable and any value of type I of the old context that is tapped at the floor.",
	Deps: []registry.EntryLike{
		ResidueSaturation,
		ResidueLabelLetters,
		DilationSectionMeasure,
		momentum_profile.WindowCapacityRule,
		momentum_profile.WindowRectangleMeet,
		tensor_window.WindowReadingBound,
		momentum_profile.WindowProbeOn,
		cone_value.ConeFreshTapRaise,
		probe_lattice.ProbeCapacityFresh,
		probe_lattice.ProbeListDeficit,
		probe_lattice.ProbeDecoupling,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:num. " +
			"∀L:(num → set(complex)). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀E:set(num → real).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"0 < v",
			"{z:prod(num, D) | " +
				"    residue_labels(p, window_place(p, rescaled_system(V, Z).point(z)), p ^ v, L(fst(z)))} ∈ " +
				"rescaled_system(V, Z).filter",
			"window_context(rescaled_system(V, Z), C)",
			"fst(I) < snd(I)",
			"momentum_window(I, a, f)",
			"dilation_sparse(I, p ^ v, E)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ∧ ξ ∉ E ⇒ f(ξ) = a",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_cost(rescaled_system(V, Z), " +
			"        «fresh», " +
			"        window_probe(Z, I, a, f), " +
			"        λz:prod(num, D). λw:(num → num). w(C(z).arity)), " +
			"    λz:prod(num, D). window_integral(I, λξ:(num → real). f(ξ) - a)) ∧ " +
			"(∀y:(prod(num, D) → (num → num) → num). " +
			"    window_value(rescaled_system(V, Z), C, I, y) ∧ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        C, " +
			"        window_tap(rescaled_system(V, Z), I, depth_site(a)), " +
			"        y) ⇒ " +
			"    ultra_equal(rescaled_system(V, Z).filter, " +
			"        window_cost(rescaled_system(V, Z), " +
			"            «fresh», " +
			"            window_probe(Z, I, a, f), " +
			"            λz:prod(num, D). λw:(num → num). " +
			"                rescaled_system(V, Z).ring(z).add(w(C(z).arity), " +
			"                    y(z, λi:num. COND(i < C(z).arity, w(i), 0)))), " +
			"        λz:prod(num, D). window_integral(I, λξ:(num → real). f(ξ) - a)))",
		Abbrev: Abbrev{
			{Name: "fresh", Text: "λz:prod(num, D). " +
				"    cone_product(window_field(rescaled_system(V, Z), z), " +
				"        C(z), " +
				"        cone_label(window_field(rescaled_system(V, Z), z), " +
				"            window_letters(rescaled_system(V, Z), z, L(fst(z))), " +
				"            I, " +
				"            1, " +
				"            λj:num. depth_site(a)))"},
		},
	},
		"Adjoin to E the part of a band whose orbits miss it: a section of the dilation "+
			"containing the set where the window is above its floor. Its measure is ω · log q by "+
			"DilationSectionMeasure, so the rectangle of a height h on it has capacity (h − a) · ω · "+
			"log q, which is the cost of raising the tap of a fresh variable with q letters from a to "+
			"h, the labels having distinct residues; by ResidueSaturation the rectangle is equivalent "+
			"to that tap on the variable, so its deficit there is zero. The window lies below such a "+
			"rectangle at the same floor, and the deficit of a probe is at most that of a probe above "+
			"it. For the sum with an old value decoupling bounds the cost below by the cost on the "+
			"fresh variable alone, and the floor tap of the sum bounds it above by the capacity."),
})}

var FiniteFieldProfiles = finiteFieldProfilesThm{family.Add(registry.ProofEntry{
	Name: "FiniteFieldProfiles",
	Key:  "prop_c850658d68338990",
	Reading: "In a rescaled limit system of a positive scale κ let f and g be windows at " +
		"one floor a on one sector with excess energies at most κ · log p, and q = p^v, v ≥ 1. " +
		"The capacity of the probe of f on the field of q elements is the integral over any " +
		"one band of the dilation by q of the periodic maximum of f less the floor, and the " +
		"directed defect of the probe of g given that of f is the integral over the band of " +
		"the positive part of the difference of the periodic maxima. So on the field a window " +
		"is read through its periodic maximum only: two consecutive periods of one height have " +
		"twice the capacity of one on the rings and the capacity of one on the field.",
	Deps: []registry.EntryLike{
		ResidueLabelCapacity,
		WindowFrobeniusSupply,
		FieldProbeReading,
		FieldProbeOn,
		TeichmullerLiftTapped,
		WindowResidueFieldProduct,
		probe_limit.ProbeLimitPullSurjective,
		momentum_profile.WindowLatticeRule,
		momentum_profile.WindowIntegralDilation,
		tensor_window.TeichmullerResidueLabels,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀κ:real. " +
			"∀I:prod(real, real). " +
			"∀a A:real. " +
			"∀f g:((num → real) → real). " +
			"∀v:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀b:num. 0 < b ⇒ &b * t(b) = κ",
			"fst(I) < snd(I)",
			"0 < v",
			"&0 < A",
			"momentum_window(I, a, f)",
			"momentum_window(I, a, g)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (f(ξ) - a) ≤ κ * log(&p)",
			"∀ξ:(num → real). ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ ξ(1) * (g(ξ) - a) ≤ κ * log(&p)",
		},
		Conclusion: "ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_capacity(rescaled_system(V, Z), " +
			"        field_probe(rescaled_system(V, Z), p, p ^ v, I, a, window_probe(Z, I, a, f)), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        window_integral(I, " +
			"            λξ:(num → real). " +
			"                COND(ξ ∈ momentum_band(I, A, p ^ v), periodic_maximum(p ^ v, f, ξ) - a, &0))) ∧ " +
			"ultra_equal(rescaled_system(V, Z).filter, " +
			"    window_defect(rescaled_system(V, Z), " +
			"        field_probe(rescaled_system(V, Z), p, p ^ v, I, a, window_probe(Z, I, a, g)), " +
			"        field_probe(rescaled_system(V, Z), p, p ^ v, I, a, window_probe(Z, I, a, f))), " +
			"    λz:prod(num, D). " +
			"        window_integral(I, " +
			"            λξ:(num → real). " +
			"                COND(ξ ∈ momentum_band(I, A, p ^ v), " +
			"                    max(periodic_maximum(p ^ v, g, ξ) - periodic_maximum(p ^ v, f, ξ), &0), " +
			"                    &0)))",
	},
		"Both integrals are the same for every band, by WindowIntegralDilation. Take the band below the "+
			"ranges of the windows and write f as the maximum of the windows f_j that keep it on the j-th "+
			"dilate of the band; descent and the pull to the field preserve joins, by "+
			"ProbeLimitPullSurjective, so the probe of f on the field is the join of those of the f_j. The "+
			"window u_j(ξ) = f_j(q^j · ξ) lives on the band with an excess energy q^(−j) times that of f_j. "+
			"A field value that supplies the probe of u_j is tapped at the floor, and so is the residue of "+
			"its Teichmüller lift, on which u_j is then supplied by FieldProbeReading; "+
			"WindowFrobeniusSupply gives f_j on its q^j-th power, which has the same class modulo p by "+
			"WindowResidueFieldProduct; so the probe of f_j is below that of u_j. On a fresh field variable "+
			"both cost the capacities of their windows, by ResidueLabelCapacity for the Teichmüller lifts, "+
			"and these agree by dilation; comparable probes of one capacity are one class. The join is the "+
			"probe of a window on the band with the periodic maximum for profile there, whose capacity is "+
			"its integral; the defect is the capacity for the maximum of f and g less that for f."),
})}
