// definitions.go — the chapter's definitional layer: biadditive maps and
// the sectors of a gate with its equilibria and shares; chains of
// attachments, their cost and their repetition over an extension; tempered
// values, congruence at a depth and across a sector, fragments and bounded
// probes; the terms over numbered inputs with their groups, sectors, path
// factors and realizations; evaluations, the supply of a term reading and
// the joint cost, value and deficit of a list of term readings; and literal
// values in a ring of finite rank with the literal terms over them, their
// reductions, sizes and shadows.

package term_circuit

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// datatypeRows are the recursive-type universe's rows a datatype's
// derivations read, with the rows that tell its constructors apart.
var datatypeRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	peano.SucNotZero,
	peano.SucInjective,
	pairs.Fst,
	pairs.Snd,
	pairs.PairEq,
}

// GateBiadditiveDef — β is a biadditive map from the groups X₁ and X₂ to
// the group Y: it carries pairs of their elements into Y and is a
// homomorphism in each argument.
var GateBiadditiveDef = gateBiadditiveDefThm{family.Define(registry.DefEntry{
	Name:  "GateBiadditiveDef",
	Key:   "prop_439ed9b664a10724",
	Const: "gate_biadditive",
	Type:  "group_ops(num) → group_ops(num) → group_ops(num) → (num → num → num) → bool",
	Equations: []string{
		"∀X₁ X₂ Y:group_ops(num). ∀β:(num → num → num). " +
			"    gate_biadditive(X₁, X₂, Y, β) ⇔ " +
			"    (∀x y:num. x ∈ X₁.carrier ∧ y ∈ X₂.carrier ⇒ β(x, y) ∈ Y.carrier) ∧ " +
			"    (∀x z y:num. " +
			"        x ∈ X₁.carrier ∧ z ∈ X₁.carrier ∧ y ∈ X₂.carrier ⇒ " +
			"        β(X₁.mul(x, z), y) = Y.mul(β(x, y), β(z, y))) ∧ " +
			"    (∀x y z:num. " +
			"        x ∈ X₁.carrier ∧ y ∈ X₂.carrier ∧ z ∈ X₂.carrier ⇒ " +
			"        β(x, X₂.mul(y, z)) = Y.mul(β(x, y), β(x, z)))",
	},
	Reading: "The groups are written multiplicatively, so the sum of " +
		"two letters is `mul`. Nothing is asked of β off the carriers, and " +
		"the groups themselves are not asked to be abelian or finite here.",
})}

// SectorBetweenDef — the sector J has positive length and lies strictly
// between the sectors I₁ and I₂: every slope of one of them is below every
// slope of J and every slope of the other above.
var SectorBetweenDef = sectorBetweenDefThm{family.Define(registry.DefEntry{
	Name:  "SectorBetweenDef",
	Key:   "prop_5a58312b667d602b",
	Const: "sector_between",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real) → bool",
	Equations: []string{
		"∀I₁ J I₂:prod(real, real). " +
			"    sector_between(I₁, J, I₂) ⇔ " +
			"    fst(J) < snd(J) ∧ " +
			"    ((snd(I₁) < fst(J) ∧ snd(J) < fst(I₂)) ∨ (snd(I₂) < fst(J) ∧ snd(J) < fst(I₁)))",
	},
})}

// SectorHullDef — the least sector containing two sectors.
var SectorHullDef = sectorHullDefThm{family.Define(registry.DefEntry{
	Name:  "SectorHullDef",
	Key:   "prop_622f076361033324",
	Const: "sector_hull",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real)",
	Equations: []string{
		"∀I₁ I₂:prod(real, real). sector_hull(I₁, I₂) = (min(fst(I₁), fst(I₂)), max(snd(I₁), snd(I₂)))",
	},
})}

// GateEquilibriumDef — the slopes s₁ of the sector I₁, s₂ of I₂ and s of J
// with the shares l₁ and l₂ are an equilibrium: the shares are at least
// zero, their sum is one, and s is the combination l₁ s₁ + l₂ s₂.
var GateEquilibriumDef = gateEquilibriumDefThm{family.Define(registry.DefEntry{
	Name:  "GateEquilibriumDef",
	Key:   "prop_9c3000fedba89210",
	Const: "gate_equilibrium",
	Type: "prod(real, real) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀I₁ I₂ J:prod(real, real). ∀s₁ s₂ s l₁ l₂:real. " +
			"    gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂) ⇔ " +
			"    fst(I₁) ≤ s₁ ∧ " +
			"    s₁ ≤ snd(I₁) ∧ " +
			"    fst(I₂) ≤ s₂ ∧ " +
			"    s₂ ≤ snd(I₂) ∧ " +
			"    fst(J) ≤ s ∧ " +
			"    s ≤ snd(J) ∧ " +
			"    &0 ≤ l₁ ∧ " +
			"    &0 ≤ l₂ ∧ " +
			"    l₁ + l₂ = &1 ∧ " +
			"    s = l₁ * s₁ + l₂ * s₂",
	},
	Reading: "A slope s is the direction (s, 1), so an equilibrium writes a direction of J " +
		"as a convex combination of a direction of I₁ and one of I₂. Where J lies strictly " +
		"between I₁ and I₂ the three slopes determine the two shares, and both shares are positive.",
})}

// GateEquilibriumDepthDef — the depth a gate with the input sectors I₁, I₂
// and the output sector J passes on from inputs tapped at the depths h₁
// and h₂: the least value, over the equilibria, of the two depths combined
// by the shares.
var GateEquilibriumDepthDef = gateEquilibriumDepthDefThm{family.Define(registry.DefEntry{
	Name:  "GateEquilibriumDepthDef",
	Key:   "prop_9d0acd23790f6781",
	Const: "gate_equilibrium_depth",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real) → real → real → real",
	Equations: []string{
		"∀I₁ I₂ J:prod(real, real). ∀h₁ h₂:real. " +
			"    gate_equilibrium_depth(I₁, I₂, J, h₁, h₂) = " +
			"    inf({t:real | " +
			"            ∃l₁ l₂ s₁ s₂ s:real. " +
			"                gate_equilibrium(I₁, I₂, J, s₁, s₂, s, l₁, l₂) ∧ t = l₁ * h₁ + l₂ * h₂})",
	},
	Deps:    []registry.EntryLike{GateEquilibriumDef},
	Reading: "For a gate the set of equilibria is compact and nonempty and the infimum is attained.",
})}

// GateShareDef — the least share of the input with the sector I₁ over the
// equilibria of a gate with the other input sector I₂ and the output
// sector J.
var GateShareDef = gateShareDefThm{family.Define(registry.DefEntry{
	Name:  "GateShareDef",
	Key:   "prop_28a2ed02a2b718d7",
	Const: "gate_share",
	Type:  "prod(real, real) → prod(real, real) → prod(real, real) → real",
	Equations: []string{
		"∀I₁ I₂ J:prod(real, real). gate_share(I₁, I₂, J) = gate_equilibrium_depth(I₁, I₂, J, &1, &0)",
	},
	Deps: []registry.EntryLike{GateEquilibriumDepthDef},
})}

// ProbeChainDef — the context C after n attachments in turn: the reading
// P(j)(g(j)) for each j < n, where g(j) is a value of the context reached
// after the first j attachments and may read their fresh seeds.
var ProbeChainDef = probeChainDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeChainDef",
	Key:   "prop_c0df4aacd211a2a0",
	Const: "probe_chain",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀P:(num → cone_probe(A)). ∀g:(num → (num → num) → num). " +
			"    probe_chain(K, C, P, g, 0) = C",
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀P:(num → cone_probe(A)). " +
			"∀g:(num → (num → num) → num). " +
			"∀n:num. " +
			"    probe_chain(K, C, P, g, suc(n)) = probe_attach(K, probe_chain(K, C, P, g, n), P(n), g(n))",
	},
	Reading: "A list of readings on values of C is the chain whose step j reads its value at " +
		"the old part of the assignment. The old variables stay the first ones, so a value f of C " +
		"is the value λx. f(cone_assignment_pull(C.arity, λv. v, x)) of every context of the chain.",
})}

// ProbeChainCostDef — the cost of the first n attachments of a chain: the
// cone value of the context they reach, less the cone value of C and the
// seed values of their probes. It is the sum of the successive costs.
var ProbeChainCostDef = probeChainCostDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeChainCostDef",
	Key:   "prop_ff13989ee2c53c35",
	Const: "probe_chain_cost",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀P:(num → cone_probe(A)). " +
			"∀g:(num → (num → num) → num). " +
			"∀n:num. " +
			"    probe_chain_cost(K, p, C, P, g, n) = " +
			"    cone_value(K, p, probe_chain(K, C, P, g, n)) - " +
			"    cone_value(K, p, C) - " +
			"    Σ_{j<n} probe_seed_value(K, p, P(j))",
	},
	Deps: []registry.EntryLike{ProbeChainDef},
})}

// ProbeChainCarryDef — the values of a chain on C read for the same chain
// on an extension E of C along the renumbering u: the step s reads its
// value at the old variables of C, found in E along u, and at the fresh
// seeds of the earlier steps, which follow the variables of E as they
// followed those of C.
var ProbeChainCarryDef = probeChainCarryDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeChainCarryDef",
	Key:   "prop_256af5ba4622054d",
	Const: "probe_chain_carry",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"cone_context(A) → " +
		"(num → num) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"(num → num) → " +
		"num",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C E:cone_context(A). " +
			"∀u:(num → num). " +
			"∀P:(num → cone_probe(A)). " +
			"∀g:(num → (num → num) → num). " +
			"    probe_chain_carry(K, C, E, u, P, g) = " +
			"    λs:num. λx:(num → num). " +
			"        g(s, " +
			"            cone_assignment_pull(probe_chain(K, C, P, g, s).arity, " +
			"                λv:num. COND(v < C.arity, u(v), E.arity + (v - C.arity)), " +
			"                x))",
	},
	Deps: []registry.EntryLike{ProbeChainDef},
	Reading: "probe_chain(K, E, P, probe_chain_carry(K, C, E, u, P, g), n) is the construction " +
		"P, g made over E with fresh names: the same probes and the same functions of the original " +
		"and fresh variables. For E the context C and u the identity it is the chain on C.",
})}

// ProbeLimitChainDef — the first n attachments of the chain P, g on the
// contexts C(i) are attachments of readings: for each j < n the probes
// P(i, j) are probes of the limit system, and the values g(i, j)
// admissible arguments of them in the contexts reached after the first j
// attachments.
var ProbeLimitChainDef = probeLimitChainDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitChainDef",
	Key:   "prop_8eae90ce58687ab1",
	Const: "probe_limit_chain",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → cone_context(A)) → " +
		"(D → num → cone_probe(A)) → " +
		"(D → num → (num → num) → num) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"    probe_limit_chain(U, K, ν, C, P, g, n) ⇔ " +
			"    ∀j:num. " +
			"        j < n ⇒ " +
			"        ∃Y:(D → group_ops(num)). ∃J:(D → prod(real, real)). " +
			"            probe_limit_on(U, K, ν, Y, J, λi:D. P(i, j)) ∧ " +
			"            probe_limit_argument(U, " +
			"                λi:D. probe_chain(K(i), C(i), P(i), g(i), j), " +
			"                Y, " +
			"                J, " +
			"                λi:D. g(i, j))",
	},
	Deps: []registry.EntryLike{ProbeChainDef},
})}

// ProbeLimitEvaluationDef — the first n attachments of the chain P, g on
// the contexts C(i) are supplied attachments: each attaches a reading that
// the contexts reached before it supply in the limit.
var ProbeLimitEvaluationDef = probeLimitEvaluationDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitEvaluationDef",
	Key:   "prop_3f16ae1212c45a2f",
	Const: "probe_limit_evaluation",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → num → cone_probe(A)) → " +
		"(D → num → (num → num) → num) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ⇔ " +
			"    probe_limit_chain(U, K, ν, C, P, g, n) ∧ " +
			"    (∀j:num. " +
			"        j < n ⇒ " +
			"        probe_limit_supplied(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            λi:D. probe_chain(K(i), C(i), P(i), g(i), j), " +
			"            λi:D. P(i, j), " +
			"            λi:D. g(i, j)))",
	},
	Deps: []registry.EntryLike{ProbeChainDef, ProbeLimitChainDef},
	Reading: "The cost of such a chain tends to zero along the " +
		"ultrafilter, its length being fixed, though the cone value may " +
		"grow without bound and each step may cost something at every index.",
})}

// ProbeLimitChainWithinDef — the cost of the chain P, g of n attachments
// lies in the interval from lo to lo + δ of the ordered space wherever it
// is made: for every sequence of extensions of the contexts C(i), the cost
// of the same chain over the extensions is at least the class of lo and at
// most that of lo + δ.
var ProbeLimitChainWithinDef = probeLimitChainWithinDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitChainWithinDef",
	Key:   "prop_1c414710bc77c391",
	Const: "probe_limit_chain_within",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → num → cone_probe(A)) → " +
		"(D → num → (num → num) → num) → " +
		"num → " +
		"(D → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀lo:(D → real). " +
			"∀δ:real. " +
			"    probe_limit_chain_within(U, K, ν, p, C, P, g, n, lo, δ) ⇔ " +
			"    ∀E:(D → cone_context(A)). ∀u:(D → num → num). " +
			"        probe_limit_extension(U, K, ν, C, E, u) ⇒ " +
			"        ultra_below(U, " +
			"            lo, " +
			"            λi:D. " +
			"                probe_chain_cost(K(i), " +
			"                    p(i), " +
			"                    E(i), " +
			"                    P(i), " +
			"                    probe_chain_carry(K(i), C(i), E(i), u(i), P(i), g(i)), " +
			"                    n)) ∧ " +
			"        ultra_below(U, " +
			"            λi:D. " +
			"                probe_chain_cost(K(i), " +
			"                    p(i), " +
			"                    E(i), " +
			"                    P(i), " +
			"                    probe_chain_carry(K(i), C(i), E(i), u(i), P(i), g(i)), " +
			"                    n), " +
			"            λi:D. lo(i) + δ)",
	},
	Deps: []registry.EntryLike{ProbeChainCostDef, ProbeChainCarryDef},
	Reading: "The contexts themselves are among their extensions, along the " +
		"identity. The bound is uniform over the extensions only in the sense of " +
		"the ordered space: each sequence of extensions has its own large sets.",
})}

// ProbeLimitQuotientDef — the quotient of two sequences of values in the
// groups X(i): at each index and assignment the product of the first value
// with the inverse of the second. In additive words it is their difference.
var ProbeLimitQuotientDef = probeLimitQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitQuotientDef",
	Key:   "prop_765356651f303a43",
	Const: "probe_limit_quotient",
	Type: "(D → group_ops(num)) → " +
		"(D → (num → num) → num) → " +
		"(D → (num → num) → num) → " +
		"D → " +
		"(num → num) → " +
		"num",
	Equations: []string{
		"∀X:(D → group_ops(num)). ∀f g:(D → (num → num) → num). " +
			"    probe_limit_quotient(X, f, g) = λi:D. λx:(num → num). X(i).mul(f(i, x), X(i).inv(g(i, x)))",
	},
})}

// ProbeLimitTemperedDef — the sequence f is a tempered value of the fixed
// type I in the groups X(i): the sector I has positive length, the groups
// are finite abelian groups and f an admissible argument on a large set of
// indices, and f is tapped in the limit at some fixed real depth.
var ProbeLimitTemperedDef = probeLimitTemperedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitTemperedDef",
	Key:   "prop_81605d6d7768973a",
	Const: "probe_limit_tempered",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀f:(D → (num → num) → num). " +
			"    probe_limit_tempered(U, K, ν, p, C, X, I, f) ⇔ " +
			"    fst(I) < snd(I) ∧ " +
			"    {i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ∈ U ∧ " +
			"    probe_limit_argument(U, C, X, λi:D. I, f) ∧ " +
			"    (∃h:real. " +
			"        probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I, depth_site(h)), f))",
	},
	Reading: "At each index every value is tapped low enough, but the " +
		"depths may tend to −∞ along the ultrafilter; a tempered value has one " +
		"real depth for all indices, and is then tapped at every lower real depth.",
})}

// ProbeLimitCongruentDef — two sequences of values of one type I in the
// groups X(i) are congruent at the depth h: the tap at h is supplied in the
// limit on their quotient.
var ProbeLimitCongruentDef = probeLimitCongruentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitCongruentDef",
	Key:   "prop_78267ff9275dc6c2",
	Const: "probe_limit_congruent",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"(D → (num → num) → num) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀f g:(D → (num → num) → num). " +
			"∀h:real. " +
			"    probe_limit_congruent(U, K, ν, p, C, X, I, f, g, h) ⇔ " +
			"    probe_limit_supplied(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        λi:D. probe_tap(K(i), X(i), I, depth_site(h)), " +
			"        probe_limit_quotient(X, f, g))",
	},
	Deps: []registry.EntryLike{ProbeLimitQuotientDef},
	Reading: "Two values agree when they are congruent at every real " +
		"depth, and a value that agrees with the constant identity is transparent.",
})}

// ProbeLimitCongruentAcrossDef — two sequences of values in the groups
// X(i), of types within the ambient sector I, are congruent at the height h
// across the sector J: the mask of temperature h across J and of some real
// floor elsewhere in I is supplied in the limit on their quotient.
var ProbeLimitCongruentAcrossDef = probeLimitCongruentAcrossDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitCongruentAcrossDef",
	Key:   "prop_5465e72b80b2d985",
	Const: "probe_limit_congruent_across",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"(D → (num → num) → num) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f g:(D → (num → num) → num). " +
			"∀h:real. " +
			"    probe_limit_congruent_across(U, K, ν, p, C, X, I, J, f, g, h) ⇔ " +
			"    ∃a:real. ∃M:(D → cone_probe(A)). " +
			"        probe_limit_across(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            X, " +
			"            I, " +
			"            J, " +
			"            depth_site(a), " +
			"            λi:D. probe_tap(K(i), X(i), J, depth_site(h)), " +
			"            M) ∧ " +
			"        probe_limit_supplied(U, K, ν, p, C, M, probe_limit_quotient(X, f, g))",
	},
	Deps: []registry.EntryLike{ProbeLimitQuotientDef},
	Reading: "The two values may have different types. Any two probes that read the tap " +
		"at h across J with one floor are below each other in the limit, so the choice of M is " +
		"immaterial, and for values tapped at a common floor that floor serves. Enlarging the " +
		"ambient sector changes nothing, and on two values of type J this is congruence at h.",
})}

// ProbeLimitAgreeAcrossDef — two sequences of values agree across the
// sector J: they are congruent across J at every real height.
var ProbeLimitAgreeAcrossDef = probeLimitAgreeAcrossDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitAgreeAcrossDef",
	Key:   "prop_cf2f19a908a1e1fe",
	Const: "probe_limit_agree_across",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f g:(D → (num → num) → num). " +
			"    probe_limit_agree_across(U, K, ν, p, C, X, I, J, f, g) ⇔ " +
			"    ∀h:real. probe_limit_congruent_across(U, K, ν, p, C, X, I, J, f, g, h)",
	},
	Deps: []registry.EntryLike{ProbeLimitCongruentAcrossDef},
	Reading: "The floor may depend on the height. A value that " +
		"agrees across J with the constant identity is transparent across J.",
})}

// ProbeLimitFragmentDef — y is a fragment on the sector J of the value f,
// of a type within I: a tempered value of type J that agrees with f across
// J.
var ProbeLimitFragmentDef = probeLimitFragmentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitFragmentDef",
	Key:   "prop_b8fe29970bd2a908",
	Const: "probe_limit_fragment",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"prod(real, real) → " +
		"(D → (num → num) → num) → " +
		"(D → (num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I J:prod(real, real). " +
			"∀f y:(D → (num → num) → num). " +
			"    probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y) ⇔ " +
			"    probe_limit_tempered(U, K, ν, p, C, X, J, y) ∧ " +
			"    probe_limit_agree_across(U, K, ν, p, C, X, I, J, f, y)",
	},
	Deps: []registry.EntryLike{ProbeLimitTemperedDef, ProbeLimitAgreeAcrossDef},
	Reading: "A fragment depends only on the variables whose sectors lie within J, " +
		"while f may depend on variables on both sides. It may be independent of f under " +
		"the uniform law on the assignments: agreement speaks of what the context supplies.",
})}

// ProbeLimitBoundedDef — F is a bounded probe of the limit system on the
// groups X(i) with the fixed port sector I: a probe that lies, in the
// order of the limit, between the taps at two fixed real depths.
var ProbeLimitBoundedDef = probeLimitBoundedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLimitBoundedDef",
	Key:   "prop_9a7c03a0f93259dd",
	Const: "probe_limit_bounded",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → group_ops(num)) → " +
		"prod(real, real) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀F:(D → cone_probe(A)). " +
			"    probe_limit_bounded(U, K, ν, p, X, I, F) ⇔ " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, F) ∧ " +
			"    (∃a b:real. " +
			"        probe_limit_below(U, K, p, λi:D. probe_tap(K(i), X(i), I, depth_site(a)), F) ∧ " +
			"        probe_limit_below(U, K, p, F, λi:D. probe_tap(K(i), X(i), I, depth_site(b))))",
	},
	Reading: "At each index a probe lies between two taps, but their depths may depend on the " +
		"index; a bounded probe has two real depths for all indices. A tap at a real depth is bounded.",
})}

// GateTermData — the datatype `gate_term(D)` of terms over numbered inputs,
// for a limit system on the index type D: `term_leaf(m)` is the input m;
// `term_map(α, X, I, t)` is the image of t under the homomorphisms α(i)
// into the groups X(i), with the sector I; `term_sum(t, u)` is the product
// in their common groups of two terms of one sector; and `term_gate(β, X,
// J, t, u)` is the output in the sector J of the gate with the biadditive
// maps β(i) into the groups X(i) on the inputs t and u.
var GateTermData = family.DefineData(registry.DataEntry{
	Name:   "GateTerm",
	Type:   "gate_term",
	Params: []string{"D"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "term_leaf", Args: []string{"num"}},
		{
			Name: "term_map",
			Args: []string{"D → num → num", "D → group_ops(num)", "prod(real, real)", "gate_term(D)"},
		},
		{Name: "term_sum", Args: []string{"gate_term(D)", "gate_term(D)"}},
		{
			Name: "term_gate",
			Args: []string{
				"D → num → num → num",
				"D → group_ops(num)",
				"prod(real, real)",
				"gate_term(D)",
				"gate_term(D)",
			},
		},
	},
	Principles: registry.DataPrinciples{
		Induction: "GateTermInduction",
		Recursion: "GateTermRecursion",
		Injective: "GateTermInjective",
		Distinct:  "GateTermDistinct",
	},
	Deps: datatypeRows,
})

// TermGroupDef — the groups of a term, the inputs having the groups Z(m).
var TermGroupDef = termGroupDefThm{family.Define(registry.DefEntry{
	Name:  "TermGroupDef",
	Key:   "prop_7ebe793156494df5",
	Const: "term_group",
	Type:  "(num → D → group_ops(num)) → gate_term(D) → D → group_ops(num)",
	Equations: []string{
		"∀Z:(num → D → group_ops(num)). ∀m:num. term_group(Z, term_leaf(m)) = Z(m)",
		"∀Z:(num → D → group_ops(num)). " +
			"∀α:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀t:gate_term(D). " +
			"    term_group(Z, term_map(α, X, I, t)) = X",
		"∀Z:(num → D → group_ops(num)). ∀t u:gate_term(D). " +
			"    term_group(Z, term_sum(t, u)) = term_group(Z, t)",
		"∀Z:(num → D → group_ops(num)). " +
			"∀β:(D → num → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀t u:gate_term(D). " +
			"    term_group(Z, term_gate(β, X, J, t, u)) = X",
	},
	Deps: []registry.EntryLike{GateTermData.Recursion},
})}

// TermSectorDef — the sector of a term, the inputs having the sectors S(m).
var TermSectorDef = termSectorDefThm{family.Define(registry.DefEntry{
	Name:  "TermSectorDef",
	Key:   "prop_fd7ad3300d52ae7e",
	Const: "term_sector",
	Type:  "(num → prod(real, real)) → gate_term(D) → prod(real, real)",
	Equations: []string{
		"∀S:(num → prod(real, real)). ∀m:num. term_sector(S, term_leaf⟨D:D⟩(m)) = S(m)",
		"∀S:(num → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀t:gate_term(D). " +
			"    term_sector(S, term_map(α, X, I, t)) = I",
		"∀S:(num → prod(real, real)). ∀t u:gate_term(D). " +
			"    term_sector(S, term_sum(t, u)) = term_sector(S, t)",
		"∀S:(num → prod(real, real)). " +
			"∀β:(D → num → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀t u:gate_term(D). " +
			"    term_sector(S, term_gate(β, X, J, t, u)) = J",
	},
	Deps: []registry.EntryLike{GateTermData.Recursion},
})}

// TermFormedDef — the term t is formed over the inputs of the set N with
// the groups Z(m) and the sectors S(m): an input belongs to N, has a sector
// of positive length and, on a large set of indices, a finite abelian
// group; a map is a homomorphism into a finite abelian group and its sector
// contains that of its argument; the two terms of a sum have one sector
// and, on a large set, one group; and a gate has a biadditive map into a
// finite abelian group and an output sector strictly between the sectors of
// its inputs.
var TermFormedDef = termFormedDefThm{family.Define(registry.DefEntry{
	Name:  "TermFormedDef",
	Key:   "prop_372a1e8425bc2ae8",
	Const: "term_formed",
	Type: "set(set(D)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"set(num) → " +
		"gate_term(D) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀N:set(num). " +
			"∀m:num. " +
			"    term_formed(U, Z, S, N, term_leaf(m)) ⇔ " +
			"    m ∈ N ∧ " +
			"    fst(S(m)) < snd(S(m)) ∧ " +
			"    {i:D | abelian_group_on(Z(m, i)) ∧ finite(Z(m, i).carrier)} ∈ U",
		"∀U:set(set(D)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀N:set(num). " +
			"∀α:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀t:gate_term(D). " +
			"    term_formed(U, Z, S, N, term_map(α, X, I, t)) ⇔ " +
			"    term_formed(U, Z, S, N, t) ∧ " +
			"    sector_within(term_sector(S, t), I) ∧ " +
			"    {i:D | " +
			"        abelian_group_on(X(i)) ∧ " +
			"        finite(X(i).carrier) ∧ " +
			"        group_homomorphism(term_group(Z, t, i), X(i), α(i))} ∈ " +
			"    U",
		"∀U:set(set(D)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀N:set(num). " +
			"∀t u:gate_term(D). " +
			"    term_formed(U, Z, S, N, term_sum(t, u)) ⇔ " +
			"    term_formed(U, Z, S, N, t) ∧ " +
			"    term_formed(U, Z, S, N, u) ∧ " +
			"    term_sector(S, t) = term_sector(S, u) ∧ " +
			"    {i:D | term_group(Z, t, i) = term_group(Z, u, i)} ∈ U",
		"∀U:set(set(D)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀N:set(num). " +
			"∀β:(D → num → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀t u:gate_term(D). " +
			"    term_formed(U, Z, S, N, term_gate(β, X, J, t, u)) ⇔ " +
			"    term_formed(U, Z, S, N, t) ∧ " +
			"    term_formed(U, Z, S, N, u) ∧ " +
			"    sector_between(term_sector(S, t), J, term_sector(S, u)) ∧ " +
			"    {i:D | " +
			"        abelian_group_on(X(i)) ∧ " +
			"        finite(X(i).carrier) ∧ " +
			"        gate_biadditive(term_group(Z, t, i), term_group(Z, u, i), X(i), β(i))} ∈ " +
			"    U",
	},
	Deps: []registry.EntryLike{
		GateTermData.Recursion,
		TermGroupDef,
		TermSectorDef,
		SectorBetweenDef,
		GateBiadditiveDef,
	},
	Reading: "A homomorphism on the product of the groups of several terms of one sector is " +
		"a sum of maps, and a map along the identity enlarges the sector. The groups and the maps " +
		"are sequences, the sectors are fixed, and the same input may be used in several places.",
})}

// TermPathFactorDef — the least path factor of a term: over the paths from
// an input to the term, the least product of the least shares of the
// inputs used at the gates on the path, the empty product being one.
var TermPathFactorDef = termPathFactorDefThm{family.Define(registry.DefEntry{
	Name:  "TermPathFactorDef",
	Key:   "prop_3da7336b559204c5",
	Const: "term_path_factor",
	Type:  "(num → prod(real, real)) → gate_term(D) → real",
	Equations: []string{
		"∀S:(num → prod(real, real)). ∀m:num. term_path_factor(S, term_leaf⟨D:D⟩(m)) = &1",
		"∀S:(num → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀t:gate_term(D). " +
			"    term_path_factor(S, term_map(α, X, I, t)) = term_path_factor(S, t)",
		"∀S:(num → prod(real, real)). ∀t u:gate_term(D). " +
			"    term_path_factor(S, term_sum(t, u)) = min(term_path_factor(S, t), term_path_factor(S, u))",
		"∀S:(num → prod(real, real)). " +
			"∀β:(D → num → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀t u:gate_term(D). " +
			"    term_path_factor(S, term_gate(β, X, J, t, u)) = " +
			"    min(gate_share(term_sector(S, t), term_sector(S, u), J) * term_path_factor(S, t), " +
			"        gate_share(term_sector(S, u), term_sector(S, t), J) * term_path_factor(S, u))",
	},
	Deps: []registry.EntryLike{GateTermData.Recursion, TermSectorDef, GateShareDef},
	Reading: "For a formed term it is positive and at most one. Every path that ends " +
		"at the term, from an input or from a gate inside it, has a factor at least this one.",
})}

// TermRealizedDef — r realizes the term t in the contexts C(i) on the
// input values l(m): r assigns a sequence of values to t and to each term
// t is built from; an input is a tempered value of its group and sector
// and has its own value; a map has the image of its argument's value, a
// sum the product of the two values, at each index of a large set; and a
// gate has a fragment, on its output sector, of the raw product of the
// values of its inputs, taken in the hull of their sectors.
var TermRealizedDef = termRealizedDefThm{family.Define(registry.DefEntry{
	Name:  "TermRealizedDef",
	Key:   "prop_ac9de9ae6df01265",
	Const: "term_realized",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"(gate_term(D) → D → (num → num) → num) → " +
		"gate_term(D) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀m:num. " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_leaf(m)) ⇔ " +
			"    probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m)) ∧ " +
			"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ r(term_leaf(m), i, x) = l(m, i, x)} ∈ U",
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀α:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀t:gate_term(D). " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_map(α, X, I, t)) ⇔ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, t) ∧ " +
			"    {i:D | " +
			"        ∀x:(num → num). " +
			"            x ∈ cone_assignments(C(i)) ⇒ r(term_map(α, X, I, t), i, x) = α(i, r(t, i, x))} ∈ " +
			"    U",
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀t u:gate_term(D). " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_sum(t, u)) ⇔ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, t) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, u) ∧ " +
			"    {i:D | " +
			"        ∀x:(num → num). " +
			"            x ∈ cone_assignments(C(i)) ⇒ " +
			"            r(term_sum(t, u), i, x) = term_group(Z, t, i).mul(r(t, i, x), r(u, i, x))} ∈ " +
			"    U",
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀β:(D → num → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀t u:gate_term(D). " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, term_gate(β, X, J, t, u)) ⇔ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, t) ∧ " +
			"    term_realized(U, K, ν, p, C, Z, S, l, r, u) ∧ " +
			"    probe_limit_fragment(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        X, " +
			"        sector_hull(term_sector(S, t), term_sector(S, u)), " +
			"        J, " +
			"        λi:D. λx:(num → num). β(i, r(t, i, x), r(u, i, x)), " +
			"        r(term_gate(β, X, J, t, u)))",
	},
	Deps: []registry.EntryLike{
		GateTermData.Recursion,
		TermGroupDef,
		TermSectorDef,
		SectorHullDef,
		ProbeLimitTemperedDef,
		ProbeLimitFragmentDef,
	},
	Reading: "One assignment r serves a list of terms: a term that occurs in several of " +
		"them, or several times in one, has one value, so results are reused as in a circuit. " +
		"The values of r are read at assignments only. For a formed term every value r " +
		"assigns is tempered, and is tapped at every real depth at which all the inputs are.",
})}

// TermSuppliedDef — the contexts C(i) supply the reading of the term t by
// the probes F(i): in every sequence of extensions with a realization of
// t, the reading of the realized value is supplied in the limit.
var TermSuppliedDef = termSuppliedDefThm{family.Define(registry.DefEntry{
	Name:  "TermSuppliedDef",
	Key:   "prop_1b9502727aaf0937",
	Const: "term_supplied",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"gate_term(D) → " +
		"(D → cone_probe(A)) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:gate_term(D). " +
			"∀F:(D → cone_probe(A)). " +
			"    term_supplied(U, K, ν, p, C, Z, S, l, t, F) ⇔ " +
			"    ∀E:(D → cone_context(A)). ∀u:(D → num → num). ∀r:(gate_term(D) → D → (num → num) → num). " +
			"        probe_limit_extension(U, K, ν, C, E, u) ∧ " +
			"        term_realized(U, K, ν, p, E, Z, S, λm:num. probe_limit_carry(C, u, l(m)), r, t) ⇒ " +
			"        probe_limit_supplied(U, K, ν, p, E, F, r(t))",
	},
	Deps: []registry.EntryLike{TermRealizedDef},
	Reading: "The term t is tapped at a real depth h when the reading of t by the taps " +
		"at h is supplied, and two terms are congruent at h when their quotient is tapped at " +
		"h. Where the inputs are not tempered no extension realizes the term and every reading " +
		"is supplied, so the statements about supply carry the hypothesis on the inputs.",
})}

// TermListOnDef — a list of k term readings over the contexts C(i): the
// inputs of the set N are tempered values of C of their groups and sectors,
// and for each j < k the term t(j) is formed over them and the probes
// F(i, j) are a bounded probe of its group and sector.
var TermListOnDef = termListOnDefThm{family.Define(registry.DefEntry{
	Name:  "TermListOnDef",
	Key:   "prop_610ff42da955e0d1",
	Const: "term_list_on",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"set(num) → " +
		"(num → gate_term(D)) → " +
		"(D → num → cone_probe(A)) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"    term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, k) ⇔ " +
			"    (∀m:num. m ∈ N ⇒ probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m))) ∧ " +
			"    (∀j:num. " +
			"        j < k ⇒ " +
			"        term_formed(U, Z, S, N, t(j)) ∧ " +
			"        probe_limit_bounded(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            term_group(Z, t(j)), " +
			"            term_sector(S, t(j)), " +
			"            λi:D. F(i, j)))",
	},
	Deps: []registry.EntryLike{
		ProbeLimitTemperedDef,
		ProbeLimitBoundedDef,
		TermGroupDef,
		TermSectorDef,
		TermFormedDef,
	},
	Reading: "An ordinary reading on a tempered value by a bounded probe is the " +
		"reading of an input. A reading whose probe is not bounded, or whose sector varies " +
		"with the index, is attached to the contexts before the list is read over them.",
})}

// TermListCostDef — the joint cost of the readings of the terms t(j) by
// the probes F(i, j), j < k, over the contexts C(i): a sequence that is,
// for some chain of supplied attachments realizing all the terms, the joint
// cost of the ordinary readings of the realized values in the contexts the
// chain reaches.
var TermListCostDef = termListCostDefThm{family.Define(registry.DefEntry{
	Name:  "TermListCostDef",
	Key:   "prop_3fb79c158be76fdc",
	Const: "term_list_cost",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"(num → gate_term(D)) → " +
		"(D → num → cone_probe(A)) → " +
		"num → " +
		"D → " +
		"real",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"    term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k) = " +
			"    εc:(D → real). " +
			"    ∃P:(D → num → cone_probe(A)). " +
			"    ∃g:(D → num → (num → num) → num). " +
			"    ∃n:num. " +
			"    ∃r:(gate_term(D) → D → (num → num) → num). " +
			"        probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            term_realized(U, " +
			"                K, " +
			"                ν, " +
			"                p, " +
			"                λi:D. probe_chain(K(i), C(i), P(i), g(i), n), " +
			"                Z, " +
			"                S, " +
			"                λm:num. probe_limit_carry(C, λi:D. λv:num. v, l(m)), " +
			"                r, " +
			"                t(j))) ∧ " +
			"        c = " +
			"        (λi:D. " +
			"            probe_list_cost(K(i), " +
			"                p(i), " +
			"                probe_chain(K(i), C(i), P(i), g(i), n), " +
			"                F(i), " +
			"                λj:num. r(t(j), i), " +
			"                k))",
	},
	Deps: []registry.EntryLike{ProbeChainDef, ProbeLimitEvaluationDef, TermRealizedDef},
	Reading: "The seed values of the chain are not in the cost: supplied attachments " +
		"cost nothing in the limit. For a list of term readings the choice of the chain " +
		"and of the realization changes the sequence by one that tends to zero, so the " +
		"cost is a class of the ordered space and only statements about its class are meant.",
})}

// TermListValueDef — the value with readings of a list of term readings
// over the contexts C(i): the cone value of the context plus the joint cost
// of the list.
var TermListValueDef = termListValueDefThm{family.Define(registry.DefEntry{
	Name:  "TermListValueDef",
	Key:   "prop_a571dbf1d6152217",
	Const: "term_list_value",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"(num → gate_term(D)) → " +
		"(D → num → cone_probe(A)) → " +
		"num → " +
		"D → " +
		"real",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"    term_list_value(U, K, ν, p, C, Z, S, l, t, F, k) = " +
			"    λi:D. cone_value(K(i), p(i), C(i)) + term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k, i)",
	},
	Deps: []registry.EntryLike{TermListCostDef},
})}

// TermListDeficitDef — the deficit of a list of k term readings with the
// real floors a(j): the sum of the capacities of the probes at their
// floors, less the joint cost of the list.
var TermListDeficitDef = termListDeficitDefThm{family.Define(registry.DefEntry{
	Name:  "TermListDeficitDef",
	Key:   "prop_1cafbe1f303ba01",
	Const: "term_list_deficit",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"(num → gate_term(D)) → " +
		"(D → num → cone_probe(A)) → " +
		"(num → real) → " +
		"num → " +
		"D → " +
		"real",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀a:(num → real). " +
			"∀k:num. " +
			"    term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, k) = " +
			"    λi:D. " +
			"        Σ_{j<k} probe_capacity(K(i), p(i), F(i, j), depth_site(a(j))) - " +
			"        term_list_cost(U, K, ν, p, C, Z, S, l, t, F, k, i)",
	},
	Deps: []registry.EntryLike{TermListCostDef},
	Reading: "It is read where each probe is above the tap at its floor and each term " +
		"is tapped there. The capacity of a probe is attained on a fresh variable tapped at " +
		"the floor, so the deficit is the shortfall of the list from independent inputs.",
})}

// TermConditionalDeficitDef — the conditional deficit of the reading
// number k of a list given the first k readings: the deficit of the first
// k + 1 readings less the deficit of the first k, which is the capacity of
// the reading at its floor less the cost it adds to theirs.
var TermConditionalDeficitDef = termConditionalDeficitDefThm{family.Define(registry.DefEntry{
	Name:  "TermConditionalDeficitDef",
	Key:   "prop_6444b22896b791f0",
	Const: "term_conditional_deficit",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → D → group_ops(num)) → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num) → " +
		"(num → gate_term(D)) → " +
		"(D → num → cone_probe(A)) → " +
		"(num → real) → " +
		"num → " +
		"D → " +
		"real",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀a:(num → real). " +
			"∀k:num. " +
			"    term_conditional_deficit(U, K, ν, p, C, Z, S, l, t, F, a, k) = " +
			"    λi:D. " +
			"        term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, suc(k), i) - " +
			"        term_list_deficit(U, K, ν, p, C, Z, S, l, t, F, a, k, i)",
	},
	Deps: []registry.EntryLike{TermListDeficitDef},
	Reading: "The floors of the first k readings cancel. The deficit of a list is " +
		"the sum of the conditional deficits of its readings, each given those before it.",
})}

// LiteralProductDef — the product of two vectors of d integer coordinates
// in the ring with the structure constants γ: the coordinate c of the
// product of the basis vectors a and b is γ(a, b, c).
var LiteralProductDef = literalProductDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralProductDef",
	Key:   "prop_1d483a962a177feb",
	Const: "literal_product",
	Type:  "(num → num → num → int) → num → (num → int) → (num → int) → num → int",
	Equations: []string{
		"∀γ:(num → num → num → int). ∀d:num. ∀x y:(num → int). " +
			"    literal_product(γ, d, x, y) = " +
			"    λc:num. " +
			"        int_sum({a:num | a < d}, " +
			"            λa:num. int_sum({b:num | b < d}, λb:num. x(a) * y(b) * γ(a, b, c)))",
	},
	Reading: "A ring that is free of rank d over the integers is the " +
		"vectors of d integer coordinates in a basis, with this product. " +
		"Nothing here asks the product to be associative or commutative.",
})}

// LiteralAdditiveDef — φ is an additive map from the vectors of d integer
// coordinates to the finite abelian group X: it reads the first d
// coordinates only and carries sums to products in X.
var LiteralAdditiveDef = literalAdditiveDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralAdditiveDef",
	Key:   "prop_c8cfe0fa1074b93d",
	Const: "literal_additive",
	Type:  "num → group_ops(num) → ((num → int) → num) → bool",
	Equations: []string{
		"∀d:num. ∀X:group_ops(num). ∀φ:((num → int) → num). " +
			"    literal_additive(d, X, φ) ⇔ " +
			"    abelian_group_on(X) ∧ " +
			"    finite(X.carrier) ∧ " +
			"    (∀x:(num → int). φ(x) ∈ X.carrier) ∧ " +
			"    (∀x y:(num → int). φ(λc:num. x(c) + y(c)) = X.mul(φ(x), φ(y))) ∧ " +
			"    (∀x y:(num → int). (∀c:num. c < d ⇒ x(c) = y(c)) ⇒ φ(x) = φ(y))",
	},
})}

// LiteralQuotientDef — X with the reduction φ and the product μ is a
// finite quotient of the ring of rank d with the structure constants γ: φ
// is additive and onto X, and μ is biadditive and is the product of the
// ring read through φ.
var LiteralQuotientDef = literalQuotientDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralQuotientDef",
	Key:   "prop_e8c8c21703cc3ad3",
	Const: "literal_quotient",
	Type: "(num → num → num → int) → " +
		"num → " +
		"group_ops(num) → " +
		"((num → int) → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀μ:(num → num → num). " +
			"    literal_quotient(γ, d, X, φ, μ) ⇔ " +
			"    literal_additive(d, X, φ) ∧ " +
			"    (∀z:num. z ∈ X.carrier ⇒ ∃x:(num → int). φ(x) = z) ∧ " +
			"    gate_biadditive(X, X, X, μ) ∧ " +
			"    (∀x y:(num → int). φ(literal_product(γ, d, x, y)) = μ(φ(x), φ(y)))",
	},
	Deps: []registry.EntryLike{GateBiadditiveDef, LiteralProductDef, LiteralAdditiveDef},
	Reading: "The kernel of φ is then a two-sided ideal of finite " +
		"index, and every quotient of the ring by such an ideal arises so.",
})}

// LiteralImageDef — the image of a sequence of literal values, functions
// of the assignments with vectors of integer coordinates for values, under
// the maps φ(i).
var LiteralImageDef = literalImageDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralImageDef",
	Key:   "prop_e4b34ec27b93192f",
	Const: "literal_image",
	Type:  "(D → (num → int) → num) → (D → (num → num) → num → int) → D → (num → num) → num",
	Equations: []string{
		"∀φ:(D → (num → int) → num). ∀v:(D → (num → num) → num → int). " +
			"    literal_image(φ, v) = λi:D. λx:(num → num). φ(i, v(i, x))",
	},
})}

// LiteralCarryDef — a sequence v of literal values of the contexts C(i)
// read in extensions along the renumberings u(i): at each index the value
// v(i) at the old part of the assignment.
var LiteralCarryDef = literalCarryDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralCarryDef",
	Key:   "prop_7cb8d25c84e27261",
	Const: "literal_carry",
	Type: "(D → cone_context(A)) → " +
		"(D → num → num) → " +
		"(D → (num → num) → num → int) → " +
		"D → " +
		"(num → num) → " +
		"num → " +
		"int",
	Equations: []string{
		"∀C:(D → cone_context(A)). ∀u:(D → num → num). ∀v:(D → (num → num) → num → int). " +
			"    literal_carry(C, u, v) = " +
			"    λi:D. λx:(num → num). v(i, cone_assignment_pull(C(i).arity, u(i), x))",
	},
})}

// LiteralSizedDef — the literal value v has d coordinates and the log size
// bound G in the contexts C(i): at each index of a large set and each
// assignment, every coordinate has absolute value at most exp(G) and the
// coordinates from d on are zero.
var LiteralSizedDef = literalSizedDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralSizedDef",
	Key:   "prop_c6399f7205ed2b3",
	Const: "literal_sized",
	Type: "set(set(D)) → " +
		"(D → cone_context(A)) → " +
		"num → " +
		"(D → (num → num) → num → int) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). ∀C:(D → cone_context(A)). ∀d:num. ∀v:(D → (num → num) → num → int). ∀G:real. " +
			"    literal_sized(U, C, d, v, G) ⇔ " +
			"    {i:D | " +
			"        ∀x:(num → num). ∀c:num. " +
			"            x ∈ cone_assignments(C(i)) ⇒ " +
			"            |real_of_int(v(i, x, c))| ≤ exp(G) ∧ (d ≤ c ⇒ v(i, x, c) = &0)} ∈ " +
			"    U",
	},
})}

// LiteralTappedDef — the literal value v, of the type I, is tapped at the
// depth a: the sector I has positive length, and the image of v under every
// sequence of additive maps to finite abelian groups is an admissible
// argument of type I that is tapped at a in the limit.
var LiteralTappedDef = literalTappedDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralTappedDef",
	Key:   "prop_bfbc25f2631dd42a",
	Const: "literal_tapped",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"num → " +
		"prod(real, real) → " +
		"(D → (num → num) → num → int) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀d:num. " +
			"∀I:prod(real, real). " +
			"∀v:(D → (num → num) → num → int). " +
			"∀a:real. " +
			"    literal_tapped(U, K, ν, p, C, d, I, v, a) ⇔ " +
			"    fst(I) < snd(I) ∧ " +
			"    (∀X:(D → group_ops(num)). ∀φ:(D → (num → int) → num). " +
			"        {i:D | literal_additive(d, X(i), φ(i))} ∈ U ⇒ " +
			"        probe_limit_argument(U, C, X, λi:D. I, literal_image(φ, v)) ∧ " +
			"        probe_limit_supplied(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            λi:D. probe_tap(K(i), X(i), I, depth_site(a)), " +
			"            literal_image(φ, v)))",
	},
	Deps: []registry.EntryLike{LiteralAdditiveDef, LiteralImageDef},
	Reading: "A literal value of a context has finitely many values at each index, and " +
		"an additive map that is injective on them recovers it by a map at the site, so this " +
		"is a tap of the value itself and the image under one such map decides it; it is said " +
		"through all the images so that no encoding of integer vectors as letters is chosen.",
})}

// LiteralTermData — the datatype `literal_term(D)` of terms over literal
// inputs with values in a ring of finite rank: `literal_leaf(m)` is the
// input m; `literal_scale(s, G, t)` is t times the scalars s(i), of log
// size bound G; `literal_wide(I, t)` is t with its sector enlarged to I;
// `literal_sum(t, u)` is a sum; and `literal_gate(J, L, t, u)` is the
// output in the sector J of the multiplication gate with the slack L.
var LiteralTermData = family.DefineData(registry.DataEntry{
	Name:   "LiteralTerm",
	Type:   "literal_term",
	Params: []string{"D"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "literal_leaf", Args: []string{"num"}},
		{Name: "literal_scale", Args: []string{"D → num → int", "real", "literal_term(D)"}},
		{Name: "literal_wide", Args: []string{"prod(real, real)", "literal_term(D)"}},
		{Name: "literal_sum", Args: []string{"literal_term(D)", "literal_term(D)"}},
		{
			Name: "literal_gate",
			Args: []string{"prod(real, real)", "real", "literal_term(D)", "literal_term(D)"},
		},
	},
	Principles: registry.DataPrinciples{
		Induction: "LiteralTermInduction",
		Recursion: "LiteralTermRecursion",
		Injective: "LiteralTermInjective",
		Distinct:  "LiteralTermDistinct",
	},
	Deps: datatypeRows,
})

// LiteralSectorDef — the sector of a literal term, the inputs having the
// sectors S(m).
var LiteralSectorDef = literalSectorDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralSectorDef",
	Key:   "prop_62b689af0ba027d1",
	Const: "literal_sector",
	Type:  "(num → prod(real, real)) → literal_term(D) → prod(real, real)",
	Equations: []string{
		"∀S:(num → prod(real, real)). ∀m:num. literal_sector(S, literal_leaf⟨D:D⟩(m)) = S(m)",
		"∀S:(num → prod(real, real)). ∀s:(D → num → int). ∀G:real. ∀t:literal_term(D). " +
			"    literal_sector(S, literal_scale(s, G, t)) = literal_sector(S, t)",
		"∀S:(num → prod(real, real)). ∀I:prod(real, real). ∀t:literal_term(D). " +
			"    literal_sector(S, literal_wide(I, t)) = I",
		"∀S:(num → prod(real, real)). ∀t u:literal_term(D). " +
			"    literal_sector(S, literal_sum(t, u)) = literal_sector(S, t)",
		"∀S:(num → prod(real, real)). ∀J:prod(real, real). ∀L:real. ∀t u:literal_term(D). " +
			"    literal_sector(S, literal_gate(J, L, t, u)) = J",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion},
})}

// LiteralFormedDef — the literal term t is formed over the inputs of the
// set N, with sectors S(m) of positive length, all sectors within I: a
// scalar has d coordinates within its log size bound, an enlarged sector
// contains the old one, the two terms of a sum have one sector, and a gate
// has a slack of at least two and an output sector strictly between the
// sectors of its inputs.
var LiteralFormedDef = literalFormedDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralFormedDef",
	Key:   "prop_bd241066d934f96a",
	Const: "literal_formed",
	Type: "set(set(D)) → " +
		"(num → prod(real, real)) → " +
		"prod(real, real) → " +
		"num → " +
		"set(num) → " +
		"literal_term(D) → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). ∀S:(num → prod(real, real)). ∀I:prod(real, real). ∀d:num. ∀N:set(num). ∀m:num. " +
			"    literal_formed(U, S, I, d, N, literal_leaf(m)) ⇔ " +
			"    m ∈ N ∧ fst(S(m)) < snd(S(m)) ∧ sector_within(S(m), I)",
		"∀U:set(set(D)). " +
			"∀S:(num → prod(real, real)). " +
			"∀I:prod(real, real). " +
			"∀d:num. " +
			"∀N:set(num). " +
			"∀s:(D → num → int). " +
			"∀G:real. " +
			"∀t:literal_term(D). " +
			"    literal_formed(U, S, I, d, N, literal_scale(s, G, t)) ⇔ " +
			"    literal_formed(U, S, I, d, N, t) ∧ " +
			"    &0 ≤ G ∧ " +
			"    {i:D | ∀c:num. |real_of_int(s(i, c))| ≤ exp(G) ∧ (d ≤ c ⇒ s(i, c) = &0)} ∈ U",
		"∀U:set(set(D)). " +
			"∀S:(num → prod(real, real)). " +
			"∀I:prod(real, real). " +
			"∀d:num. " +
			"∀N:set(num). " +
			"∀J:prod(real, real). " +
			"∀t:literal_term(D). " +
			"    literal_formed(U, S, I, d, N, literal_wide(J, t)) ⇔ " +
			"    literal_formed(U, S, I, d, N, t) ∧ " +
			"    sector_within(literal_sector(S, t), J) ∧ " +
			"    sector_within(J, I)",
		"∀U:set(set(D)). " +
			"∀S:(num → prod(real, real)). " +
			"∀I:prod(real, real). " +
			"∀d:num. " +
			"∀N:set(num). " +
			"∀t u:literal_term(D). " +
			"    literal_formed(U, S, I, d, N, literal_sum(t, u)) ⇔ " +
			"    literal_formed(U, S, I, d, N, t) ∧ " +
			"    literal_formed(U, S, I, d, N, u) ∧ " +
			"    literal_sector(S, t) = literal_sector(S, u)",
		"∀U:set(set(D)). " +
			"∀S:(num → prod(real, real)). " +
			"∀I:prod(real, real). " +
			"∀d:num. " +
			"∀N:set(num). " +
			"∀J:prod(real, real). " +
			"∀L:real. " +
			"∀t u:literal_term(D). " +
			"    literal_formed(U, S, I, d, N, literal_gate(J, L, t, u)) ⇔ " +
			"    literal_formed(U, S, I, d, N, t) ∧ " +
			"    literal_formed(U, S, I, d, N, u) ∧ " +
			"    sector_between(literal_sector(S, t), J, literal_sector(S, u)) ∧ " +
			"    &2 ≤ L",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion, LiteralSectorDef, SectorBetweenDef},
	Reading: "The scalars may vary with the index, within one log size bound. The " +
		"output sector of a gate lies in the hull of the sectors of its inputs, hence within I.",
})}

// LiteralReduceDef — the reduction of a literal term in the quotients X(i)
// with the reductions φ(i) and the products μ(i): the term over the reduced
// inputs with the reduced scalars, in which every gate multiplies in the
// quotient.
var LiteralReduceDef = literalReduceDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralReduceDef",
	Key:   "prop_e431629c2ad6adfc",
	Const: "literal_reduce",
	Type: "(num → prod(real, real)) → " +
		"(D → group_ops(num)) → " +
		"(D → (num → int) → num) → " +
		"(D → num → num → num) → " +
		"literal_term(D) → " +
		"gate_term(D)",
	Equations: []string{
		"∀S:(num → prod(real, real)). " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀m:num. " +
			"    literal_reduce(S, X, φ, μ, literal_leaf(m)) = term_leaf(m)",
		"∀S:(num → prod(real, real)). " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀s:(D → num → int). " +
			"∀G:real. " +
			"∀t:literal_term(D). " +
			"    literal_reduce(S, X, φ, μ, literal_scale(s, G, t)) = " +
			"    term_map(λi:D. λx:num. μ(i, φ(i, s(i)), x), " +
			"        X, " +
			"        literal_sector(S, t), " +
			"        literal_reduce(S, X, φ, μ, t))",
		"∀S:(num → prod(real, real)). " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀I:prod(real, real). " +
			"∀t:literal_term(D). " +
			"    literal_reduce(S, X, φ, μ, literal_wide(I, t)) = " +
			"    term_map(λi:D. λx:num. x, X, I, literal_reduce(S, X, φ, μ, t))",
		"∀S:(num → prod(real, real)). " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀t u:literal_term(D). " +
			"    literal_reduce(S, X, φ, μ, literal_sum(t, u)) = " +
			"    term_sum(literal_reduce(S, X, φ, μ, t), literal_reduce(S, X, φ, μ, u))",
		"∀S:(num → prod(real, real)). " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀μ:(D → num → num → num). " +
			"∀J:prod(real, real). " +
			"∀L:real. " +
			"∀t u:literal_term(D). " +
			"    literal_reduce(S, X, φ, μ, literal_gate(J, L, t, u)) = " +
			"    term_gate(μ, X, J, literal_reduce(S, X, φ, μ, t), literal_reduce(S, X, φ, μ, u))",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion, LiteralSectorDef, GateTermData.Recursion},
	Reading: "The inputs of the reduced term are the inputs m, with the quotient for the " +
		"group of each and, for values, the reductions literal_image(φ, v(m)) of the literal inputs.",
})}

// LiteralSizeDef — the syntactic size of a literal term, a bound for the
// log sizes of integral representatives: the log size G(m) at the input m;
// the size of the argument plus the scalar's log size and the ring's
// constant c at a scalar; the same size at an enlarged sector; the greater
// size plus log 2 at a sum; and the sum of the two sizes plus c and twice
// the slack at a gate.
var LiteralSizeDef = literalSizeDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralSizeDef",
	Key:   "prop_8fd84589a92f38fc",
	Const: "literal_size",
	Type:  "real → (num → real) → literal_term(D) → real",
	Equations: []string{
		"∀c:real. ∀G:(num → real). ∀m:num. literal_size(c, G, literal_leaf⟨D:D⟩(m)) = G(m)",
		"∀c:real. ∀G:(num → real). ∀s:(D → num → int). ∀H:real. ∀t:literal_term(D). " +
			"    literal_size(c, G, literal_scale(s, H, t)) = literal_size(c, G, t) + H + c",
		"∀c:real. ∀G:(num → real). ∀I:prod(real, real). ∀t:literal_term(D). " +
			"    literal_size(c, G, literal_wide(I, t)) = literal_size(c, G, t)",
		"∀c:real. ∀G:(num → real). ∀t u:literal_term(D). " +
			"    literal_size(c, G, literal_sum(t, u)) = " +
			"    max(literal_size(c, G, t), literal_size(c, G, u)) + log(&2)",
		"∀c:real. ∀G:(num → real). ∀J:prod(real, real). ∀L:real. ∀t u:literal_term(D). " +
			"    literal_size(c, G, literal_gate(J, L, t, u)) = " +
			"    literal_size(c, G, t) + literal_size(c, G, u) + c + &2 * L",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion},
})}

// LiteralSlackDef — the slack of a literal term that is a gate, and zero
// for every other term.
var LiteralSlackDef = literalSlackDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralSlackDef",
	Key:   "prop_532381871ae19310",
	Const: "literal_slack",
	Type:  "literal_term(D) → real",
	Equations: []string{
		"∀m:num. literal_slack(literal_leaf⟨D:D⟩(m)) = &0",
		"∀s:(D → num → int). ∀G:real. ∀t:literal_term(D). literal_slack(literal_scale(s, G, t)) = &0",
		"∀I:prod(real, real). ∀t:literal_term(D). literal_slack(literal_wide(I, t)) = &0",
		"∀t u:literal_term(D). literal_slack(literal_sum(t, u)) = &0",
		"∀J:prod(real, real). ∀L:real. ∀t u:literal_term(D). literal_slack(literal_gate(J, L, t, u)) = L",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion},
})}

// LiteralGatesDef — the gates of a literal term: the terms it is built
// from, itself included, that are gates. A gate that occurs several times
// is one element.
var LiteralGatesDef = literalGatesDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralGatesDef",
	Key:   "prop_71fe77e45c7d46cc",
	Const: "literal_gates",
	Type:  "literal_term(D) → set(literal_term(D))",
	Equations: []string{
		"∀m:num. literal_gates(literal_leaf⟨D:D⟩(m)) = ∅",
		"∀s:(D → num → int). ∀G:real. ∀t:literal_term(D). " +
			"    literal_gates(literal_scale(s, G, t)) = literal_gates(t)",
		"∀I:prod(real, real). ∀t:literal_term(D). literal_gates(literal_wide(I, t)) = literal_gates(t)",
		"∀t u:literal_term(D). literal_gates(literal_sum(t, u)) = literal_gates(t) ∪ literal_gates(u)",
		"∀J:prod(real, real). ∀L:real. ∀t u:literal_term(D). " +
			"    literal_gates(literal_gate(J, L, t, u)) = " +
			"    literal_gates(t) ∪ literal_gates(u) ∪ {literal_gate(J, L, t, u)}",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion},
})}

// LiteralPathFactorDef — the least path factor of a literal term, that of
// each of its reductions.
var LiteralPathFactorDef = literalPathFactorDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralPathFactorDef",
	Key:   "prop_585fefa6a02e1ffe",
	Const: "literal_path_factor",
	Type:  "(num → prod(real, real)) → literal_term(D) → real",
	Equations: []string{
		"∀S:(num → prod(real, real)). ∀m:num. literal_path_factor(S, literal_leaf⟨D:D⟩(m)) = &1",
		"∀S:(num → prod(real, real)). ∀s:(D → num → int). ∀G:real. ∀t:literal_term(D). " +
			"    literal_path_factor(S, literal_scale(s, G, t)) = literal_path_factor(S, t)",
		"∀S:(num → prod(real, real)). ∀I:prod(real, real). ∀t:literal_term(D). " +
			"    literal_path_factor(S, literal_wide(I, t)) = literal_path_factor(S, t)",
		"∀S:(num → prod(real, real)). ∀t u:literal_term(D). " +
			"    literal_path_factor(S, literal_sum(t, u)) = " +
			"    min(literal_path_factor(S, t), literal_path_factor(S, u))",
		"∀S:(num → prod(real, real)). ∀J:prod(real, real). ∀L:real. ∀t u:literal_term(D). " +
			"    literal_path_factor(S, literal_gate(J, L, t, u)) = " +
			"    min(gate_share(literal_sector(S, t), literal_sector(S, u), J) * literal_path_factor(S, t), " +
			"        gate_share(literal_sector(S, u), literal_sector(S, t), J) * literal_path_factor(S, u))",
	},
	Deps: []registry.EntryLike{LiteralTermData.Recursion, LiteralSectorDef, GateShareDef},
})}

// LiteralShadowDef — the literal value w of the contexts C(i) is a shadow
// at the precision h of the literal term t on the literal inputs v(m): in
// every sequence of finite quotients of the ring, and every sequence of
// extensions with a realization of the reduced term on the reduced inputs,
// the reduction of w is congruent at the depth h to the realized value.
var LiteralShadowDef = literalShadowDefThm{family.Define(registry.DefEntry{
	Name:  "LiteralShadowDef",
	Key:   "prop_f43792d8c372e4b5",
	Const: "literal_shadow",
	Type: "set(set(D)) → " +
		"(D → field_ops(A)) → " +
		"(D → A → real) → " +
		"(D → site_tensor(A, num → real) → real) → " +
		"(D → cone_context(A)) → " +
		"(num → num → num → int) → " +
		"num → " +
		"(num → prod(real, real)) → " +
		"(num → D → (num → num) → num → int) → " +
		"literal_term(D) → " +
		"(D → (num → num) → num → int) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀γ:(num → num → num → int). " +
			"∀d:num. " +
			"∀S:(num → prod(real, real)). " +
			"∀v:(num → D → (num → num) → num → int). " +
			"∀t:literal_term(D). " +
			"∀w:(D → (num → num) → num → int). " +
			"∀h:real. " +
			"    literal_shadow(U, K, ν, p, C, γ, d, S, v, t, w, h) ⇔ " +
			"    ∀X:(D → group_ops(num)). " +
			"    ∀φ:(D → (num → int) → num). " +
			"    ∀μ:(D → num → num → num). " +
			"    ∀E:(D → cone_context(A)). " +
			"    ∀u:(D → num → num). " +
			"    ∀r:(gate_term(D) → D → (num → num) → num). " +
			"        {i:D | literal_quotient(γ, d, X(i), φ(i), μ(i))} ∈ U ∧ " +
			"        probe_limit_extension(U, K, ν, C, E, u) ∧ " +
			"        term_realized(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            E, " +
			"            λm:num. X, " +
			"            S, " +
			"            λm:num. probe_limit_carry(C, u, literal_image(φ, v(m))), " +
			"            r, " +
			"            literal_reduce(S, X, φ, μ, t)) ⇒ " +
			"        probe_limit_congruent(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            E, " +
			"            X, " +
			"            literal_sector(S, t), " +
			"            probe_limit_carry(C, u, literal_image(φ, w)), " +
			"            r(literal_reduce(S, X, φ, μ, t)), " +
			"            h)",
	},
	Deps: []registry.EntryLike{
		LiteralQuotientDef,
		LiteralImageDef,
		LiteralSectorDef,
		LiteralReduceDef,
		TermRealizedDef,
		ProbeLimitCongruentDef,
	},
	Reading: "The literal inputs v(m) and the shadow w are values of the contexts C(i), read " +
		"in the extensions. One shadow serves every quotient, also quotients that vary with the " +
		"index. It says that the reduced term and the input w of the quotient are congruent at h.",
})}
