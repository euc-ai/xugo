// definitions.go — the definitional layer of probes: the record `cone_probe(A)` with its context
// and groups, the sum and the opposite of probes, the structure `probe_on` with its eight axioms,
// attaching a reading to a context, the seeds and their value, the cost of a reading and its
// admissible arguments, where a reading occurs, the tap probe, the translated probe and the length
// of a probe.

package cone_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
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

// ProbeOn — F is a probe on the group X with the port sector I, over the
// field K with the valuation -ν: its context is a context with at least
// one variable; the port has the group X and the sector I; every
// variable's group is abelian on that variable's alphabet; the shift by
// each fixed assignment d, z ↦ z + d, and the sign, z ↦ -z, are symmetries
// of the context, each on sites of the plane of its own; and integral maps
// at single sites, the same for all pairs of assignments, carry the product
// of the terms at z and z' to the product of the terms at z and z' + z
// (shear), compared through their truncations as a symmetry is. The
// product of two terms is the two bodies side by side, each leg at its
// site. The structure's eight clauses are its axioms below.
var ProbeOn = probeOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "ProbeOn",
	Key:     "prop_172bdbc53bd94e42",
	Const:   "probe_on",
	Subject: "F",
	Type:    "field_ops(A) → (A → real) → group_ops(num) → prod(real, real) → cone_probe(A) → bool",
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
			"            cone_symmetry(K, ν, S, F.context, λz:(num → num). probe_add(F, z, d))) ∧ " +
			"    (∃S:set(num → real). " +
			"        S ⊆ vec_plane ∧ cone_symmetry(K, ν, S, F.context, λz:(num → num). probe_neg(F, z))) ∧ " +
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

// ProbeContextOn — the context of a probe is a context.
var ProbeContextOn = probeContextOnThm{family.Add(registry.ProofEntry{
	Name:  "ProbeContextOn",
	Key:   "prop_d14a12fe8b0236c4",
	Build: ProbeOn.Axiom("cone_context_on(K, ν, F.context)"),
})}

// ProbeHasPort — a probe has a port, the variable 0.
var ProbeHasPort = probeHasPortThm{family.Add(registry.ProofEntry{
	Name:  "ProbeHasPort",
	Key:   "prop_39d0a230643f1220",
	Build: ProbeOn.Axiom("0 < F.context.arity"),
})}

// ProbePortGroup — the group of the port is X.
var ProbePortGroup = probePortGroupThm{family.Add(registry.ProofEntry{
	Name:  "ProbePortGroup",
	Key:   "prop_df82a94e5721dc7",
	Build: ProbeOn.Axiom("F.group(0) = X"),
})}

// ProbePortSector — the sector of the port is I.
var ProbePortSector = probePortSectorThm{family.Add(registry.ProofEntry{
	Name:  "ProbePortSector",
	Key:   "prop_255e6a7ddda25b8a",
	Build: ProbeOn.Axiom("F.context.sector(0) = I"),
})}

// ProbeGroupsAbelian — the group of each variable is abelian on the
// variable's alphabet.
var ProbeGroupsAbelian = probeGroupsAbelianThm{family.Add(registry.ProofEntry{
	Name: "ProbeGroupsAbelian",
	Key:  "prop_4d341790d5f5b8e3",
	Build: ProbeOn.Axiom(Statement{
		Binders:    "∀i:num.",
		Hypotheses: []string{"i < F.context.arity"},
		Conclusion: "abelian_group_on(F.group(i)) ∧ F.group(i).carrier = F.context.alphabet(i)",
	}),
})}

// ProbeShift — the shift by an assignment d, z ↦ z + d, is a symmetry of
// the probe's context on some sites of the plane.
var ProbeShift = probeShiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeShift",
	Key:  "prop_ec18bce2bd9649f6",
	Build: ProbeOn.Axiom(Statement{
		Binders:    "∀d:(num → num).",
		Hypotheses: []string{"d ∈ cone_assignments(F.context)"},
		Conclusion: "∃S:set(num → real). " +
			"    S ⊆ vec_plane ∧ cone_symmetry(K, ν, S, F.context, λz:(num → num). probe_add(F, z, d))",
	}),
})}

// ProbeSign — the sign, z ↦ -z, is a symmetry of the probe's context on
// some sites of the plane.
var ProbeSign = probeSignThm{family.Add(registry.ProofEntry{
	Name: "ProbeSign",
	Key:  "prop_b4c841520afe16a",
	Build: ProbeOn.Axiom(
		"∃S:set(num → real). " +
			"    S ⊆ vec_plane ∧ cone_symmetry(K, ν, S, F.context, λz:(num → num). probe_neg(F, z))"),
})}

// ProbeShear — the shear: on some sites of the plane, the terms at z and
// z' + z side by side are a restriction through truncations of the terms
// at z and z' side by side, over the pairs of assignments (z, z').
var ProbeShear = probeShearThm{family.Add(registry.ProofEntry{
	Name: "ProbeShear",
	Key:  "prop_16d4add7d7b6561",
	Build: ProbeOn.Axiom("∃S:set(num → real). " +
		"    S ⊆ vec_plane ∧ " +
		"    truncation_restriction(K, " +
		"        ν, " +
		"        S, " +
		"        {w:prod(num → num, num → num) | " +
		"            fst(w) ∈ cone_assignments(F.context) ∧ snd(w) ∈ cone_assignments(F.context)}, " +
		"        λw:prod(num → num, num → num). " +
		"            site_juxtapose(field_ring(K), " +
		"                F.context.legs, " +
		"                F.context.body(fst(w)), " +
		"                F.context.body(probe_add(F, snd(w), fst(w)))), " +
		"        λj:num. " +
		"            COND(j < F.context.legs, F.context.site(j), F.context.site(j - F.context.legs)), " +
		"        λw:prod(num → num, num → num). " +
		"            site_juxtapose(field_ring(K), " +
		"                F.context.legs, " +
		"                F.context.body(fst(w)), " +
		"                F.context.body(snd(w))), " +
		"        λj:num. COND(j < F.context.legs, F.context.site(j), F.context.site(j - F.context.legs)))"),
})}

// ProbeAttachDef — the context C with the reading F(f) attached: the
// variables of C followed by fresh copies of the seeds of F with their
// alphabets and sectors, the legs of C followed by those of F, and at an
// assignment the body of C at its old part, the assignment read along the
// identity on the variables of C, beside the body of F with the value f of
// the old part at the port and the fresh letters at the seeds.
var ProbeAttachDef = probeAttachDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeAttachDef",
	Key:   "prop_e45a0ba4e69c37a1",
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
			"                C.body(cone_assignment_pull(C.arity, λi:num. i, x)), " +
			"                F.context.body(λi:num. " +
			"                        COND(i = 0, " +
			"                            f(cone_assignment_pull(C.arity, λi:num. i, x)), " +
			"                            x(C.arity + i - 1)))))",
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

// ProbeOccurrenceDef — the reading F(f) occurs in the context C on the legs
// w, with the seed values h and the factor e: the renumbering w sends the
// legs of F to distinct legs of C at the same sites with the same labels;
// each h(i) is a value of C of the type and in the alphabet of the seed i
// of F; and the body of C is the body of F with f at the port and the h(i)
// at the seeds, read on those legs, times the factor e, which has its
// values in K and depends on the labels of the other legs only.
var ProbeOccurrenceDef = probeOccurrenceDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeOccurrenceDef",
	Key:   "prop_51831126d1b32709",
	Const: "probe_occurrence",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"cone_probe(A) → " +
		"((num → num) → num) → " +
		"(num → num) → " +
		"(num → (num → num) → num) → " +
		"((num → num) → (num → num → num) → A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀w:(num → num). " +
			"∀h:(num → (num → num) → num). " +
			"∀e:((num → num) → (num → num → num) → A). " +
			"    probe_occurrence(K, C, F, f, w, h, e) ⇔ " +
			"    injective_on({j:num | j < F.context.legs}, w) ∧ " +
			"    (∀j:num. j < F.context.legs ⇒ w(j) < C.legs ∧ C.site(w(j)) = F.context.site(j)) ∧ " +
			"    (∀i:num. " +
			"        0 < i ∧ i < F.context.arity ⇒ " +
			"        cone_type(C, F.context.sector(i), h(i)) ∧ " +
			"        (∀x:(num → num). x ∈ cone_assignments(C) ⇒ h(i, x) ∈ F.context.alphabet(i))) ∧ " +
			"    (∀x:(num → num). ∀y:(num → num → num). e(x, y) ∈ K.carrier) ∧ " +
			"    (∀x:(num → num). ∀y z:(num → num → num). " +
			"        (∀j:num. (∀k:num. k < F.context.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)) ⇒ e(x, y) = e(x, z)) ∧ " +
			"    (∀x:(num → num). ∀y:(num → num → num). " +
			"        x ∈ cone_assignments(C) ⇒ " +
			"        (∀j:num. " +
			"            j < F.context.legs ⇒ " +
			"            C.body(x).labels(w(j)) = " +
			"            F.context.body( " +
			"                λi:num. COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))).labels(j)) ∧ " +
			"        C.body(x).coeff(y) = " +
			"        F.context.body(λi:num. COND(i = 0, f(x), COND(i < F.context.arity, h(i, x), 0))).coeff( " +
			"            λj:num. COND(j < F.context.legs, y(w(j)), λk:num. 0)) * " +
			"        e(x, y))",
	},
	Deps: []registry.EntryLike{ConeProbeData.Fields[0]},
})}

// ProbeOccursDef — the reading F(f) occurs in the context C: it occurs on
// some legs w, with some seed values h and some factor e.
var ProbeOccursDef = probeOccursDefThm{family.Define(registry.DefEntry{
	Name:  "ProbeOccursDef",
	Key:   "prop_4a05969da5afca84",
	Const: "probe_occurs",
	Type:  "field_ops(A) → cone_context(A) → cone_probe(A) → ((num → num) → num) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀F:cone_probe(A). ∀f:((num → num) → num). " +
			"    probe_occurs(K, C, F, f) ⇔ " +
			"    ∃w:(num → num). ∃h:(num → (num → num) → num). ∃e:((num → num) → (num → num → num) → A). " +
			"        probe_occurrence(K, C, F, f, w, h, e)",
	},
	Deps: []registry.EntryLike{ProbeOccurrenceDef},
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
