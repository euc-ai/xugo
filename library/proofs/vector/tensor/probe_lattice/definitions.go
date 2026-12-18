// definitions.go — the chapter's definitional layer: probes with their port
// and seeds, the attachment of a reading to a context, seed value, cost and
// supply, occurrences, the tap probe, length, join, directed defect and
// order, transfer along a homomorphism with the meet as its case at the
// identity, pull at a floor, capacity, and lists of readings with their
// joint cost and deficit.

package probe_lattice

import (
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/datatypes/datatype_universe"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// recordRows are the recursive-type universe's rows a record's derivations
// read, and the pair rows its payload needs.
var recordRows = []registry.EntryLike{
	datatype_universe.Recursion,
	datatype_universe.FamilyCons,
	datatype_universe.NodeInjective,
	pairs.PairEq,
	pairs.Fst,
	pairs.Snd,
}

// ConeProbeData — the record `cone_probe(A)`: `cone_probe_of(C, G)` is the
// context C read as a probe, its variable 0 the port and the others the
// seeds, with the group G(i) on the alphabet of the variable i. Under a
// binder F of the type, `F.context` and `F.group(i)`.
var ConeProbeData = family.DefineData(registry.DataEntry{
	Name:   "ConeProbe",
	Type:   "cone_probe",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{Name: "cone_probe_of", Args: []string{"cone_context(A)", "num → group_ops(num)"}},
	},
	Fields: []registry.DataField{
		{Name: "ProbeContextDef", Const: "probe_context", Field: "context"},
		{Name: "ProbeGroupDef", Const: "probe_group", Field: "group"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "ConeProbeInduction",
		Recursion:      "ConeProbeRecursion",
		Injective:      "ConeProbeOfInjective",
		Extensionality: "ConeProbeEq",
	},
	Deps: recordRows,
})

// ProbeAddDef — the sum of two assignments of a probe: at each variable
// the product, in that variable's group, of the two letters.
var ProbeAddDef = probeAddDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeAddDef",
	Key:   "prop_f15cf8462005f19d",
	Const: "probe_add",
	Type:  "cone_probe(A) → (num → num) → (num → num) → num → num",
	Equations: []string{
		"∀F:cone_probe(A). ∀z d:(num → num). " +
			"    probe_add(F, z, d) = λi:num. COND(i < F.context.arity, F.group(i).mul(z(i), d(i)), 0)",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0], ConeProbeData.Fields[1]},
})}

// ProbeNegDef — the opposite of an assignment of a probe: at each variable
// the inverse, in that variable's group, of the letter.
var ProbeNegDef = probeNegDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeNegDef",
	Key:   "prop_8be2bf41ccc58023",
	Const: "probe_neg",
	Type:  "cone_probe(A) → (num → num) → num → num",
	Equations: []string{
		"∀F:cone_probe(A). ∀z:(num → num). " +
			"    probe_neg(F, z) = λi:num. COND(i < F.context.arity, F.group(i).inv(z(i)), 0)",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0], ConeProbeData.Fields[1]},
})}

// ProbeOnDef — F is a probe on the group X with the port sector I, over
// the field K with the valuation -ν: its context is a context with at
// least one variable; the port has the group X and the sector I; every
// variable's group is abelian on that variable's alphabet; and integral
// maps at single sites, the same for all assignments, carry the term at z
// to the term at z + d for each fixed assignment d (shift), to the term at
// -z (sign), and the product of the terms at z and z' to the product of
// the terms at z and z' + z (shear). The terms are compared through their
// truncations, each target level fed by some source level, and the product
// of two terms is the two bodies side by side, each leg at its site.
var ProbeOnDef = probeOnDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeOnDef",
	Key:   "prop_ebaeab52a871b292",
	Const: "probe_on",
	Type:  "field_ops(A) → (A → real) → group_ops(num) → prod(real, real) → cone_probe(A) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀X:group_ops(num). ∀I:prod(real, real). ∀F:cone_probe(A). " +
			"    probe_on(K, ν, X, I, F) ⇔ " +
			"    cone_context_on(K, ν, F.context) ∧ " +
			"    0 < F.context.arity ∧ " +
			"    F.group(0) = X ∧ " +
			"    F.context.sector(0) = I ∧ " +
			"    (∀i:num. " +
			"        i < F.context.arity ⇒ " +
			"        abelian_group_on(F.group(i)) ∧ F.group(i).carrier = F.context.alphabet(i)) ∧ " +
			"    (∀d:(num → num). " +
			"        d ∈ cone_assignments(F.context) ⇒ " +
			"        ∃S:set(num → real). " +
			"            S ⊆ vec_plane ∧ " +
			"            truncation_restriction(K, " +
			"                ν, " +
			"                S, " +
			"                cone_assignments(F.context), " +
			"                λz:(num → num). F.context.body(probe_add(F, z, d)), " +
			"                F.context.site, " +
			"                λz:(num → num). F.context.body(z), " +
			"                F.context.site)) ∧ " +
			"    (∃S:set(num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        truncation_restriction(K, " +
			"            ν, " +
			"            S, " +
			"            cone_assignments(F.context), " +
			"            λz:(num → num). F.context.body(probe_neg(F, z)), " +
			"            F.context.site, " +
			"            λz:(num → num). F.context.body(z), " +
			"            F.context.site)) ∧ " +
			"    (∃S:set(num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        truncation_restriction(K, " +
			"            ν, " +
			"            S, " +
			"            {w:prod(num → num, num → num) | " +
			"                fst(w) ∈ cone_assignments(F.context) ∧ snd(w) ∈ cone_assignments(F.context)}, " +
			"            λw:prod(num → num, num → num). " +
			"                site_juxtapose(field_ring(K), " +
			"                    F.context.legs, " +
			"                    F.context.body(fst(w)), " +
			"                    F.context.body(probe_add(F, snd(w), fst(w)))), " +
			"            λj:num. " +
			"                COND(j < F.context.legs, " +
			"                    F.context.site(j), " +
			"                    F.context.site(j - F.context.legs)), " +
			"            λw:prod(num → num, num → num). " +
			"                site_juxtapose(field_ring(K), " +
			"                    F.context.legs, " +
			"                    F.context.body(fst(w)), " +
			"                    F.context.body(snd(w))), " +
			"            λj:num. " +
			"                COND(j < F.context.legs, F.context.site(j), F.context.site(j - F.context.legs))))",
	},
	Deps: []registry.EntryLike{ProbeAddDef, ProbeNegDef},
	Reading: "The groups are written multiplicatively, as every group of the corpus is: " +
		"the sum of two letters is `F.group(i).mul`, zero is `F.group(i).one`. Each of the three " +
		"operations has its own finite set S of sites, fixed before the levels of truncation, " +
		"and the shift's may depend on d. The sectors enter no symmetry. A probe may have legs " +
		"indexed by all natural numbers: a symmetry then need not carry a truncation to itself, " +
		"and the shear of two terms cut at one level may read the terms at a higher one.",
})}

// ProbeAttachDef — the context C with the reading F(f) attached: the
// variables of C followed by fresh copies of the seeds of F with their
// alphabets and sectors, the legs of C followed by those of F, and at an
// assignment the body of C at its old part beside the body of F with the
// value f of the old part at the port and the fresh letters at the seeds.
var ProbeAttachDef = probeAttachDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeAttachDef",
	Key:   "prop_c7afe10869396c98",
	Const: "probe_attach",
	Type:  "field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num). " +
			"    probe_attach(K, C, F, f) = " +
			"    cone_context_of(C.arity + (F.context.arity - 1), " +
			"        λi:num. COND(i < C.arity, C.alphabet(i), F.context.alphabet(i - C.arity + 1)), " +
			"        λi:num. COND(i < C.arity, C.sector(i), F.context.sector(i - C.arity + 1)), " +
			"        C.legs + F.context.legs, " +
			"        λj:num. COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), " +
			"        λx:(num → num). " +
			"            site_juxtapose(field_ring(K), " +
			"                C.legs, " +
			"                C.body(λi:num. COND(i < C.arity, x(i), 0)), " +
			"                F.context.body(λi:num. " +
			"                        COND(i = 0, f(λk:num. COND(k < C.arity, x(k), 0)), x(C.arity + i - 1)))))",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0]},
})}

// ProbeSeedsDef — the seeds of a probe as a context: the port fixed at the
// identity of its group and only the seeds left as variables.
var ProbeSeedsDef = probeSeedsDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSeedsDef",
	Key:   "prop_ec4699e6ed832fcb",
	Const: "probe_seeds",
	Type:  "cone_probe(A) → cone_context(A)",
	Equations: []string{
		"∀F:cone_probe(A). " +
			"    probe_seeds(F) = " +
			"    cone_context_of(F.context.arity - 1, " +
			"        λi:num. F.context.alphabet(i + 1), " +
			"        λi:num. F.context.sector(i + 1), " +
			"        F.context.legs, " +
			"        F.context.site, " +
			"        λy:(num → num). F.context.body(λi:num. COND(i = 0, F.group(0).one, y(i - 1))))",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0], ConeProbeData.Fields[1]},
})}

// ProbeSeedValueDef — the seed value of a probe: the cone value of its
// seeds.
var ProbeSeedValueDef = probeSeedValueDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSeedValueDef",
	Key:   "prop_4058ed9ff94d601c",
	Const: "probe_seed_value",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀F:cone_probe(A). " +
			"    probe_seed_value(K, p, F) = cone_value(K, p, probe_seeds(F))",
	},
	Deps: []registry.EntryLike{ProbeSeedsDef},
})}

// ProbeCostDef — the cost of the reading F(f) in the context C, its
// reading increment: the cone value with the reading attached, less the
// cone value of C and the seed value of F.
var ProbeCostDef = probeCostDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeCostDef",
	Key:   "prop_abac55660dd8f7fe",
	Const: "probe_cost",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"cone_probe(A) → " +
		"((num → num) → num) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"    probe_cost(K, p, C, F, f) = " +
			"    cone_value(K, p, probe_attach(K, C, F, f)) - cone_value(K, p, C) - probe_seed_value(K, p, F)",
	},
	Deps: []registry.EntryLike{ProbeAttachDef, ProbeSeedValueDef},
})}

// ProbeArgumentDef — f is an admissible argument, in the context C, of a
// probe on the group X with the port sector I: a value of type I taking
// its values in X.
var ProbeArgumentDef = probeArgumentDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeArgumentDef",
	Key:   "prop_8a7e455cedc52410",
	Const: "probe_argument",
	Type:  "cone_context(A) → group_ops(num) → prod(real, real) → ((num → num) → num) → bool",
	Equations: []string{
		"∀C:cone_context(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀f:((num → num) → num). " +
			"    probe_argument(C, X, I, f) ⇔ " +
			"    cone_type(C, I, f) ∧ (∀x:(num → num). x ∈ cone_assignments(C) ⇒ f(x) ∈ X.carrier)",
	},
})}

// ProbeSuppliedDef — the context C supplies the reading F(f), over the
// field K with the valuation -ν: its cost is zero in every extension of C
// over K and ν, the value f read at the old part of the assignment.
var ProbeSuppliedDef = probeSuppliedDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeSuppliedDef",
	Key:   "prop_b52f7f071a1dc380",
	Const: "probe_supplied",
	Type: "field_ops(A) → " +
		"(A → real) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"cone_probe(A) → " +
		"((num → num) → num) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"    probe_supplied(K, ν, p, C, F, f) ⇔ " +
			"    ∀E:cone_context(A). ∀u:(num → num). " +
			"        cone_extension(K, ν, C, E, u) ⇒ " +
			"        probe_cost(K, p, E, F, λx:(num → num). f(cone_assignment_pull(C.arity, u, x))) = &0",
	},
	Deps: []registry.EntryLike{ProbeCostDef},
	Reading: "A context extends itself along the identity, so a supplied reading costs " +
		"nothing in the context itself. A context that is no context has no extension and " +
		"supplies everything, so the statements about supply carry the context hypothesis. The " +
		"extensions may have legs indexed by all natural numbers, whose decay is read with ν.",
})}

// ProbeOccursDef — the reading F(f) occurs in the context C: some
// renumbering w sends the legs of F to distinct legs of C at the same
// sites with the same labels, and values h(i) of C, of the type and in the
// alphabet of the seed i of F, are such that the body of C is the body of
// F with f at the port and the h(i) at the seeds, read on those legs,
// times a factor g with values in K that depends on the labels of the
// other legs only.
var ProbeOccursDef = probeOccursDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeOccursDef",
	Key:   "prop_6f1b8f994ef73e51",
	Const: "probe_occurs",
	Type:  "field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num). " +
			"    probe_occurs(K, C, F, f) ⇔ " +
			"    ∃w:(num → num). ∃h:(num → (num → num) → num). ∃g:((num → num) → (num → num → num) → A). " +
			"        injective_on({j:num | j < F.context.legs}, w) ∧ " +
			"        (∀j:num. j < F.context.legs ⇒ w(j) < C.legs ∧ C.site(w(j)) = F.context.site(j)) ∧ " +
			"        (∀i:num. " +
			"            0 < i ∧ i < F.context.arity ⇒ " +
			"            cone_type(C, F.context.sector(i), h(i)) ∧ " +
			"            (∀x:(num → num). x ∈ cone_assignments(C) ⇒ h(i, x) ∈ F.context.alphabet(i))) ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). g(x, y) ∈ K.carrier) ∧ " +
			"        (∀x:(num → num). ∀y z:(num → num → num). " +
			"            (∀j:num. (∀k:num. k < F.context.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)) ⇒ " +
			"            g(x, y) = g(x, z)) ∧ " +
			"        (∀x:(num → num). ∀y:(num → num → num). " +
			"            x ∈ cone_assignments(C) ⇒ " +
			"            (∀j:num. " +
			"                j < F.context.legs ⇒ " +
			"                C.body(x).labels(w(j)) = " +
			"                F.context.body( " +
			"                    λi:num. COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))).labels( " +
			"                    j)) ∧ " +
			"            C.body(x).coeff(y) = " +
			"            F.context.body( " +
			"                λi:num. COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))).coeff( " +
			"                λj:num. COND(j < F.context.legs, y(w(j)), λk:num. 0)) * " +
			"            g(x, y))",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0]},
})}

// ProbeTapDef — the tap probe at the site a on the group X with the port
// sector I: no seed, and for body the one tap of the port at a.
var ProbeTapDef = probeTapDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeTapDef",
	Key:   "prop_7238eccfea57938e",
	Const: "probe_tap",
	Type:  "field_ops(A) → group_ops(num) → prod(real, real) → (num → real) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀X:group_ops(num). ∀I:prod(real, real). ∀a:(num → real). " +
			"    probe_tap(K, X, I, a) = cone_probe_of(cone_label(K, X.carrier, I, 1, λj:num. a), λi:num. X)",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0]},
})}

// ProbeTranslateDef — a probe with every leg translated by the vector v.
var ProbeTranslateDef = probeTranslateDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeTranslateDef",
	Key:   "prop_4a3af8989fc5df88",
	Const: "probe_translate",
	Type:  "cone_probe(A) → (num → real) → cone_probe(A)",
	Equations: []string{
		"∀F:cone_probe(A). ∀v:(num → real). " +
			"    probe_translate(F, v) = cone_probe_of(cone_translate(F.context, v), F.group)",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0], ConeProbeData.Fields[1]},
})}

// ProbeLengthDef — the length of a probe: the cone value of its context,
// the port ranging over its group, less its seed value.
var ProbeLengthDef = probeLengthDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeLengthDef",
	Key:   "prop_a2e86fa1c3b8a6cd",
	Const: "probe_length",
	Type:  "field_ops(A) → (site_tensor(A, num → real) → real) → cone_probe(A) → real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀F:cone_probe(A). " +
			"    probe_length(K, p, F) = cone_value(K, p, F.context) - probe_seed_value(K, p, F)",
	},
	Deps: []registry.EntryLike{ProbeSeedValueDef},
})}

// ProbeJoinDef — the join of two probes on one group and sector: both
// read on a common port with independent seeds, the reading of G attached
// to the context of F at its port.
var ProbeJoinDef = probeJoinDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeJoinDef",
	Key:   "prop_82c995017d6b2f83",
	Const: "probe_join",
	Type:  "field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀F G:cone_probe(A). " +
			"    probe_join(K, F, G) = " +
			"    cone_probe_of(probe_attach(K, F.context, G, λx:(num → num). x(0)), " +
			"        λi:num. COND(i < F.context.arity, F.group(i), G.group(i - F.context.arity + 1)))",
	},
	Deps: []registry.EntryLike{ProbeAttachDef},
})}

// ProbeDefectDef — the directed defect of G given F: the length of their
// join less the length of F.
var ProbeDefectDef = probeDefectDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeDefectDef",
	Key:   "prop_57f4bef6ef30d707",
	Const: "probe_defect",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀G F:cone_probe(A). " +
			"    probe_defect(K, p, G, F) = probe_length(K, p, probe_join(K, F, G)) - probe_length(K, p, F)",
	},
	Deps: []registry.EntryLike{ProbeLengthDef, ProbeJoinDef},
})}

// ProbeBelowDef — G is below F in the order of probes: the directed
// defect of G given F is zero.
var ProbeBelowDef = probeBelowDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeBelowDef",
	Key:   "prop_46d5e1887e8a62e7",
	Const: "probe_below",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀G F:cone_probe(A). " +
			"    probe_below(K, p, G, F) ⇔ probe_defect(K, p, G, F) = &0",
	},
	Deps: []registry.EntryLike{ProbeDefectDef},
})}

// ProbeTransferDef — the transfer of the probe B under the map α with the
// upper bound F: its port y has the group and sector of F's port; its
// seeds are a witness x, the port of B, then the seeds of B and those of
// F; and its body reads B at x and F at y - α(x).
var ProbeTransferDef = probeTransferDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeTransferDef",
	Key:   "prop_64321c933698eec3",
	Const: "probe_transfer",
	Type:  "field_ops(A) → (num → num) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀α:(num → num). ∀B F:cone_probe(A). " +
			"    probe_transfer(K, α, B, F) = " +
			"    cone_probe_of(cone_context_of(B.context.arity + F.context.arity, " +
			"            λi:num. " +
			"                COND(i = 0, " +
			"                    F.context.alphabet(0), " +
			"                    COND(i ≤ B.context.arity, " +
			"                        B.context.alphabet(i - 1), " +
			"                        F.context.alphabet(i - B.context.arity))), " +
			"            λi:num. " +
			"                COND(i = 0, " +
			"                    F.context.sector(0), " +
			"                    COND(i ≤ B.context.arity, " +
			"                        B.context.sector(i - 1), " +
			"                        F.context.sector(i - B.context.arity))), " +
			"            B.context.legs + F.context.legs, " +
			"            λj:num. " +
			"                COND(j < B.context.legs, " +
			"                    B.context.site(j), " +
			"                    F.context.site(j - B.context.legs)), " +
			"            λz:(num → num). " +
			"                site_juxtapose(field_ring(K), " +
			"                    B.context.legs, " +
			"                    B.context.body(λi:num. COND(i < B.context.arity, z(i + 1), 0)), " +
			"                    F.context.body(λi:num. " +
			"                            COND(i = 0, " +
			"                                F.group(0).mul(z(0), F.group(0).inv(α(z(1)))), " +
			"                                z(B.context.arity + i))))), " +
			"        λi:num. " +
			"            COND(i = 0, " +
			"                F.group(0), " +
			"                COND(i ≤ B.context.arity, B.group(i - 1), F.group(i - B.context.arity))))",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0], ConeProbeData.Fields[1]},
})}

// ProbeMeetDef — the meet of two probes on one group and sector: with a
// witness y of the port's group and sector, F read at y and G at x - y.
var ProbeMeetDef = probeMeetDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeMeetDef",
	Key:   "prop_39289fae9b4eaa2e",
	Const: "probe_meet",
	Type:  "field_ops(A) → cone_probe(A) → cone_probe(A) → cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀F G:cone_probe(A). probe_meet(K, F, G) = probe_transfer(K, λx:num. x, F, G)",
	},
	Deps: []registry.EntryLike{ProbeTransferDef},
})}

// ProbePullDef — the pull of the probe F along the map α at the floor a:
// on the port x in the group X, the tap of x at the site a and F read at
// α(x).
var ProbePullDef = probePullDefThm{family.Define(registry.DefEntry{
	Name:  "ProbePullDef",
	Key:   "prop_2c92813a00802be4",
	Const: "probe_pull",
	Type: "field_ops(A) → " +
		"(num → num) → " +
		"group_ops(num) → " +
		"(num → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀α:(num → num). ∀X:group_ops(num). ∀a:(num → real). ∀F:cone_probe(A). " +
			"    probe_pull(K, α, X, a, F) = " +
			"    cone_probe_of(probe_attach(K, " +
			"            cone_label(K, X.carrier, F.context.sector(0), 1, λj:num. a), " +
			"            F, " +
			"            λx:(num → num). α(x(0))), " +
			"        λi:num. COND(i = 0, X, F.group(i)))",
	},
	Deps: []registry.EntryLike{ProbeAttachDef},
})}

// ProbeCapacityDef — the capacity of a probe at the floor a: its length
// less the length of the tap at a on its group and sector.
var ProbeCapacityDef = probeCapacityDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeCapacityDef",
	Key:   "prop_61defa301d03dbf5",
	Const: "probe_capacity",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_probe(A) → " +
		"(num → real) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). ∀p:(site_tensor(A, num → real) → real). ∀F:cone_probe(A). ∀a:(num → real). " +
			"    probe_capacity(K, p, F, a) = " +
			"    probe_length(K, p, F) - probe_length(K, p, probe_tap(K, F.group(0), F.context.sector(0), a))",
	},
	Deps: []registry.EntryLike{ProbeLengthDef, ProbeTapDef},
})}

// ProbeListAttachDef — the context C with the first k readings of a
// list attached, the reading F(i)(f(i)) for each i < k in turn with fresh
// seeds, each f(i) a value of C read at the old part of the assignment.
var ProbeListAttachDef = probeListAttachDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListAttachDef",
	Key:   "prop_359a0ab3baab4d34",
	Const: "probe_list_attach",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"num → " +
		"cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:(num → cone_probe(A)). ∀f:(num → (num → num) → num). " +
			"    probe_list_attach(K, C, F, f, 0) = C",
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀k:num. " +
			"    probe_list_attach(K, C, F, f, suc(k)) = " +
			"    probe_attach(K, " +
			"        probe_list_attach(K, C, F, f, k), " +
			"        F(k), " +
			"        λx:(num → num). f(k, λi:num. COND(i < C.arity, x(i), 0)))",
	},
	Deps: []registry.EntryLike{ProbeAttachDef},
})}

// ProbeListCostDef — the joint cost of the first k readings of a list
// in the context C: the cone value with all of them attached, less the
// cone value of C and the seed values of their probes.
var ProbeListCostDef = probeListCostDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListCostDef",
	Key:   "prop_85e1e2d9b91307da",
	Const: "probe_list_cost",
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
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀k:num. " +
			"    probe_list_cost(K, p, C, F, f, k) = " +
			"    cone_value(K, p, probe_list_attach(K, C, F, f, k)) - " +
			"    cone_value(K, p, C) - " +
			"    Σ_{i<k} probe_seed_value(K, p, F(i))",
	},
	Deps: []registry.EntryLike{ProbeListAttachDef, ProbeSeedValueDef},
})}

// ProbeListDeficitDef — the deficit of the first k readings of a list
// with the floors a(i): the sum of the capacities of the probes at their
// floors, less the joint cost.
var ProbeListDeficitDef = probeListDeficitDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListDeficitDef",
	Key:   "prop_26693d9cae3aa5a7",
	Const: "probe_list_deficit",
	Type: "field_ops(A) → " +
		"(site_tensor(A, num → real) → real) → " +
		"cone_context(A) → " +
		"(num → cone_probe(A)) → " +
		"(num → (num → num) → num) → " +
		"(num → num → real) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀a:(num → num → real). " +
			"∀k:num. " +
			"    probe_list_deficit(K, p, C, F, f, a, k) = " +
			"    Σ_{i<k} probe_capacity(K, p, F(i), a(i)) - probe_list_cost(K, p, C, F, f, k)",
	},
	Deps: []registry.EntryLike{ProbeListCostDef, ProbeCapacityDef},
})}

// ProbeListJoinDef — the join of the probes F(0), …, F(k − 1) on the group X
// with the tap at the site a on the sector I.
var ProbeListJoinDef = probeListJoinDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeListJoinDef",
	Key:   "prop_9ecd0dedf59d1702",
	Const: "probe_list_join",
	Type: "field_ops(A) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"(num → cone_probe(A)) → " +
		"num → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:(num → cone_probe(A)). " +
			"    probe_list_join(K, X, I, a, F, 0) = probe_tap(K, X, I, a)",
		"∀K:field_ops(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:(num → cone_probe(A)). " +
			"∀k:num. " +
			"    probe_list_join(K, X, I, a, F, suc(k)) = " +
			"    probe_join(K, probe_list_join(K, X, I, a, F, k), F(k))",
	},
	Reading: "It is a probe on X with the port sector I when each F(j) with j < k is, " +
		"and it is supplied on a value exactly when the tap and every F(j) with j < k are.",
})}

// ProbeCorrectionDef — the probe F on a group X corrected along a map α from
// a group Z: the transfer, with the upper bound F, of the tap at the site a on
// Z. It reads F on the argument less the image of a witness tapped at a.
var ProbeCorrectionDef = probeCorrectionDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeCorrectionDef",
	Key:   "prop_78a0dd00b0a6c7d4",
	Const: "probe_correction",
	Type: "field_ops(A) → " +
		"(num → num) → " +
		"group_ops(num) → " +
		"prod(real, real) → " +
		"(num → real) → " +
		"cone_probe(A) → " +
		"cone_probe(A)",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀α:(num → num). " +
			"∀Z:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:(num → real). " +
			"∀F:cone_probe(A). " +
			"    probe_correction(K, α, Z, I, a, F) = probe_transfer(K, α, probe_tap(K, Z, I, a), F)",
	},
	Reading: "For a homomorphism α and a probe F above the tap at a it is the " +
		"greatest probe below F that α kills: whose pull along α is the tap at a on Z.",
})}
