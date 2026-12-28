// definitions.go — the definitional layer of contexts: the record `cone_context(A)` and its fields;
// the assignments of a context, its truncation at a level and its levels; separating taps and the
// decay of the coefficients; the structure `cone_context_on` with its axioms; finite legs; the term
// at an assignment; the type of a value; the old part of an assignment along a renumbering; the legs
// of a context embedded in another, and the structure of an extension of a context with its axioms;
// the context with its legs placed at points of the plane; and a context read along a map of its
// assignments.

package cone_context

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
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

// ConeContextData — the record `cone_context(A)`: `cone_context_of(n, X,
// I, m, z, S)` is the context with the variables i < n, the alphabet X(i)
// and the sector I(i) of the variable i, a pair of slopes, the legs j < m,
// the site z(j) of the leg j, and the body S, the tensor S(x) on the legs
// at each assignment x of the variables. Under a binder C of the type,
// `C.arity`, `C.alphabet(i)`, `C.sector(i)`, `C.legs`, `C.site(j)` and
// `C.body(x)`.
var ConeContextData = family.DefineData(registry.DataEntry{
	Name:   "ConeContext",
	Type:   "cone_context",
	Params: []string{"A"},
	Constructors: []proof.DataConstructorSpec{
		{
			Name: "cone_context_of",
			Args: []string{
				"num",
				"num → set(num)",
				"num → prod(real, real)",
				"num",
				"num → num → real",
				"(num → num) → site_tensor(A, num)",
			},
		},
	},
	Fields: []registry.DataField{
		{Name: "ConeArityDef", Const: "cone_arity", Field: "arity"},
		{Name: "ConeAlphabetDef", Const: "cone_alphabet", Field: "alphabet"},
		{Name: "ConeSectorDef", Const: "cone_sector", Field: "sector"},
		{Name: "ConeLegsDef", Const: "cone_legs", Field: "legs"},
		{Name: "ConeSiteDef", Const: "cone_site", Field: "site"},
		{Name: "ConeBodyDef", Const: "cone_body", Field: "body"},
	},
	Principles: registry.DataPrinciples{
		Induction:      "ConeContextInduction",
		Recursion:      "ConeContextRecursion",
		Injective:      "ConeContextOfInjective",
		Extensionality: "ConeContextEq",
	},
	Deps: recordRows,
})

// ConeAssignmentsDef — the assignments of a context: a letter of its
// alphabet for each variable, and 0 at every number that is no variable.
// A context with no variable has the one assignment `λi. 0`.
var ConeAssignmentsDef = coneAssignmentsDefThm{family.Define(registry.DefEntry{
	Name:  "ConeAssignmentsDef",
	Key:   "prop_74250aad20e1f639",
	Const: "cone_assignments",
	Type:  "cone_context(A) → set(num → num)",
	Equations: []string{
		"∀C:cone_context(A). " +
			"    cone_assignments(C) = indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet)",
	},
	Deps: []registry.EntryLike{ConeContextData.Fields[0], ConeContextData.Fields[1]},
})}

// ConeTruncateDef — a context truncated at the level n: the same variables,
// alphabets, sectors, legs and sites, and the body truncated at n at every
// assignment.
var ConeTruncateDef = coneTruncateDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTruncateDef",
	Key:   "prop_b117de2db3394d68",
	Const: "cone_truncate",
	Type:  "field_ops(A) → num → cone_context(A) → cone_context(A)",
	Equations: []string{
		"∀K:field_ops(A). ∀n:num. ∀C:cone_context(A). " +
			"    cone_truncate(K, n, C) = " +
			"    cone_context_of(C.arity, " +
			"        C.alphabet, " +
			"        C.sector, " +
			"        C.legs, " +
			"        C.site, " +
			"        λx:(num → num). site_truncate(field_ring(K), n, C.body(x)))",
	},
	Deps: []registry.EntryLike{
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
	Reading: "The truncations have the assignments, the values and the types " +
		"of the context. Where the body of a context has finitely many labels on " +
		"every leg, the body of each truncation is the body of the context.",
})}

// ConeLevelDef — n is a level of the context C over the field K: at every
// assignment the body truncated at n is a nonzero tensor over K on the legs.
var ConeLevelDef = coneLevelDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLevelDef",
	Key:   "prop_a2959b7461f22c6",
	Const: "cone_level",
	Type:  "field_ops(A) → cone_context(A) → num → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀n:num. " +
			"    cone_level(K, C, n) ⇔ " +
			"    ∀x:(num → num). " +
			"        x ∈ cone_assignments(C) ⇒ " +
			"        site_tensor_on(field_ring(K), " +
			"            {j:num | j < C.legs}, " +
			"            site_truncate(field_ring(K), n, C.body(x))) ∧ " +
			"        site_nonzero(field_ring(K), site_truncate(field_ring(K), n, C.body(x)))",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeContextData.Fields[3],
		ConeContextData.Fields[5],
	},
})}

// ConeSeparatingDef — J and l are separating taps of the context C over K:
// the taps J are legs with finitely many labels, a nonzero coefficient of
// the body at an assignment x carries the one label l(j, x) on each tap j,
// and the labels on the taps tell the assignments apart.
var ConeSeparatingDef = coneSeparatingDefThm{family.Define(registry.DefEntry{
	Name:  "ConeSeparatingDef",
	Key:   "prop_2762cfa22892bfe6",
	Const: "cone_separating",
	Type:  "field_ops(A) → cone_context(A) → set(num) → (num → (num → num) → num → num) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀J:set(num). ∀l:(num → (num → num) → num → num). " +
			"    cone_separating(K, C, J, l) ⇔ " +
			"    (∀j:num. j ∈ J ⇒ j < C.legs) ∧ " +
			"    (∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))) ∧ " +
			"    (∀j:num. ∀x:(num → num). ∀y:(num → num → num). " +
			"        j ∈ J ∧ x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ y(j) = l(j, x)) ∧ " +
			"    (∀x y:(num → num). " +
			"        x ∈ cone_assignments(C) ∧ " +
			"        y ∈ cone_assignments(C) ∧ " +
			"        (∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)) ⇒ " +
			"        x = y)",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeContextData.Fields[3],
		ConeContextData.Fields[5],
	},
})}

// ConeSeparatingLegs — separating taps are legs.
var ConeSeparatingLegs = coneSeparatingLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeSeparatingLegs",
	Key:  "prop_23e8e98b3692109f",
	Build: ConeSeparatingDef.Entry().Conjunct(Statement{
		Binders:    "∀j:num.",
		Hypotheses: []string{"j ∈ J"},
		Conclusion: "j < C.legs",
	}),
})}

// ConeSeparatingFinite — a separating tap has finitely many labels at every
// assignment.
var ConeSeparatingFinite = coneSeparatingFiniteThm{family.Add(registry.ProofEntry{
	Name: "ConeSeparatingFinite",
	Key:  "prop_db3afb615950c1ec",
	Build: ConeSeparatingDef.Entry().Conjunct(Statement{
		Binders: "∀j:num. ∀x:(num → num).",
		Hypotheses: []string{
			"j ∈ J",
			"x ∈ cone_assignments(C)",
		},
		Conclusion: "finite(C.body(x).labels(j))",
	}),
})}

// ConeSeparatingLabel — a nonzero coefficient of the body at x carries the
// label l(j, x) on the tap j.
var ConeSeparatingLabel = coneSeparatingLabelThm{family.Add(registry.ProofEntry{
	Name: "ConeSeparatingLabel",
	Key:  "prop_796f252287b22516",
	Build: ConeSeparatingDef.Entry().Conjunct(Statement{
		Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
		Hypotheses: []string{
			"j ∈ J",
			"x ∈ cone_assignments(C)",
			"C.body(x).coeff(y) ≠ K.zero",
		},
		Conclusion: "y(j) = l(j, x)",
	}),
})}

// ConeSeparatingApart — two assignments with the same labels on the taps are
// equal.
var ConeSeparatingApart = coneSeparatingApartThm{family.Add(registry.ProofEntry{
	Name: "ConeSeparatingApart",
	Key:  "prop_4c5c962007a0be2d",
	Build: ConeSeparatingDef.Entry().Conjunct(Statement{
		Binders: "∀x y:(num → num).",
		Hypotheses: []string{
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
			"∀j:num. j ∈ J ⇒ l(j, x) = l(j, y)",
		},
		Conclusion: "x = y",
	}),
})}

// ConeDecaysDef — the coefficients of the context C decay along its
// infinite legs at the rate e > 0 from M: a nonzero coefficient of the body
// at an assignment sits on each infinite leg at the label of a number, the
// index, and its ν is at most M less e times the sum of the indices.
var ConeDecaysDef = coneDecaysDefThm{family.Define(registry.DefEntry{
	Name:  "ConeDecaysDef",
	Key:   "prop_eff8d166b29fb2eb",
	Const: "cone_decays",
	Type:  "field_ops(A) → (A → real) → cone_context(A) → real → real → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀e M:real. " +
			"    cone_decays(K, ν, C, e, M) ⇔ " +
			"    &0 < e ∧ " +
			"    (∀x:(num → num). ∀y:(num → num → num). " +
			"        x ∈ cone_assignments(C) ∧ C.body(x).coeff(y) ≠ K.zero ⇒ " +
			"        (∀j:num. ¬finite(C.body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
			"        ν(C.body(x).coeff(y)) ≤ " +
			"        M - e * (Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))))",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeContextData.Fields[3],
		ConeContextData.Fields[5],
	},
})}

// ConeDecaysRate — the rate of decay is positive.
var ConeDecaysRate = coneDecaysRateThm{family.Add(registry.ProofEntry{
	Name:  "ConeDecaysRate",
	Key:   "prop_f563392feaca77d2",
	Build: ConeDecaysDef.Entry().Conjunct("&0 < e"),
})}

// ConeDecaysBound — a nonzero coefficient sits on each infinite leg at the
// label of a number, and its ν is at most M less e times the sum of the
// indices.
var ConeDecaysBound = coneDecaysBoundThm{family.Add(registry.ProofEntry{
	Name: "ConeDecaysBound",
	Key:  "prop_f081f95312405629",
	Build: ConeDecaysDef.Entry().Conjunct(Statement{
		Binders: "∀x:(num → num). ∀y:(num → num → num).",
		Hypotheses: []string{
			"x ∈ cone_assignments(C)",
			"C.body(x).coeff(y) ≠ K.zero",
		},
		Conclusion: "(∀j:num. ¬finite(C.body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
			"ν(C.body(x).coeff(y)) ≤ M - e * (Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0)))",
	}),
})}

// ConeContextOn — C is a context over the field K with the valuation -ν:
// each variable has a finite nonempty alphabet and a sector of positive
// length; the legs stand in the plane; the body has one format for all
// assignments, in which some of the legs may have infinitely many labels;
// every level from some level on is a level of C, at which the body
// truncated at the level is at each assignment a nonzero tensor over K on
// the legs; some legs J with labels l are separating taps; and the
// coefficients decay along the infinite legs at some rate e > 0 from some M.
var ConeContextOn = coneContextOnThm{family.DefineStructure(registry.DefEntry{
	Name:    "ConeContextOn",
	Key:     "prop_1d52a328c12a1b56",
	Const:   "cone_context_on",
	Subject: "C",
	Type:    "field_ops(A) → (A → real) → cone_context(A) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). " +
			"    cone_context_on(K, ν, C) ⇔ " +
			"    (∀i:num. " +
			"        i < C.arity ⇒ " +
			"        finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅ ∧ fst(C.sector(i)) < snd(C.sector(i))) ∧ " +
			"    (∀j:num. j < C.legs ⇒ C.site(j) ∈ vec_plane) ∧ " +
			"    (∀x y:(num → num). " +
			"        x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ⇒ " +
			"        C.body(x).labels = C.body(y).labels) ∧ " +
			"    (∀x:(num → num). ∀j:num. " +
			"        x ∈ cone_assignments(C) ∧ ¬finite(C.body(x).labels(j)) ⇒ j < C.legs) ∧ " +
			"    (∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, C, n)) ∧ " +
			"    (∃J:set(num). ∃l:(num → (num → num) → num → num). cone_separating(K, C, J, l)) ∧ " +
			"    (∃e M:real. cone_decays(K, ν, C, e, M))",
	},
	Deps: []registry.EntryLike{
		ConeLevelDef,
		ConeSeparatingDef,
		ConeDecaysDef,
		ConeAssignmentsDef,
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
	Reading: "The body is read at assignments only. A leg with infinitely many labels is an " +
		"infinite leg, indexed by all natural numbers: the index i is the label number_label(i). ν is " +
		"the negative of the valuation, so the decay says that an entry at the indices i₁, …, i_r of " +
		"the infinite legs has valuation at least e·(i₁ + ⋯ + i_r) − M. Where every leg has finitely " +
		"many labels the truncations are the body itself and the decay holds for every ν: the predicate " +
		"is then the same for all ν. Every coefficient of the body lies in K and vanishes off the " +
		"format, as it does for a tensor on the legs: a nonzero one shows in the truncations from some " +
		"level on. A context with no variable has one assignment, which the empty set of legs separates.",
})}

// ConeAlphabets — each variable has a finite nonempty alphabet and a sector
// of positive length.
var ConeAlphabets = coneAlphabetsThm{family.Add(registry.ProofEntry{
	Name: "ConeAlphabets",
	Key:  "prop_26adc7f0050659b6",
	Build: ConeContextOn.Axiom(Statement{
		Binders:    "∀i:num.",
		Hypotheses: []string{"i < C.arity"},
		Conclusion: "finite(C.alphabet(i)) ∧ C.alphabet(i) ≠ ∅ ∧ fst(C.sector(i)) < snd(C.sector(i))",
	}),
})}

// ConeLegsInPlane — the legs stand in the plane.
var ConeLegsInPlane = coneLegsInPlaneThm{family.Add(registry.ProofEntry{
	Name: "ConeLegsInPlane",
	Key:  "prop_85632534006a3af5",
	Build: ConeContextOn.Axiom(Statement{
		Binders:    "∀j:num.",
		Hypotheses: []string{"j < C.legs"},
		Conclusion: "C.site(j) ∈ vec_plane",
	}),
})}

// ConeOneFormat — the body has one format for all assignments.
var ConeOneFormat = coneOneFormatThm{family.Add(registry.ProofEntry{
	Name: "ConeOneFormat",
	Key:  "prop_6c9815e9947b2c4c",
	Build: ConeContextOn.Axiom(Statement{
		Binders: "∀x y:(num → num).",
		Hypotheses: []string{
			"x ∈ cone_assignments(C)",
			"y ∈ cone_assignments(C)",
		},
		Conclusion: "C.body(x).labels = C.body(y).labels",
	}),
})}

// ConeInfiniteLegs — a leg with infinitely many labels is one of the legs.
var ConeInfiniteLegs = coneInfiniteLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeInfiniteLegs",
	Key:  "prop_46d2d7b24f09705",
	Build: ConeContextOn.Axiom(Statement{
		Binders: "∀x:(num → num). ∀j:num.",
		Hypotheses: []string{
			"x ∈ cone_assignments(C)",
			"¬finite(C.body(x).labels(j))",
		},
		Conclusion: "j < C.legs",
	}),
})}

// ConeEventualLevel — every level from some level on is a level of C.
var ConeEventualLevel = coneEventualLevelThm{family.Add(registry.ProofEntry{
	Name:  "ConeEventualLevel",
	Key:   "prop_f251622bc34a0a87",
	Build: ConeContextOn.Axiom("∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, C, n)"),
})}

// ConeSeparatingTaps — among the legs are separating taps: legs J with
// labels l(j, x), the label the body at x carries on the leg j, that tell the
// assignments apart.
var ConeSeparatingTaps = coneSeparatingTapsThm{family.Add(registry.ProofEntry{
	Name: "ConeSeparatingTaps",
	Key:  "prop_1cb7af4d006bd054",
	Build: ConeContextOn.Axiom(
		"∃J:set(num). ∃l:(num → (num → num) → num → num). cone_separating(K, C, J, l)"),
})}

// ConeDecay — the coefficients decay along the infinite legs at some rate
// e > 0 from some M.
var ConeDecay = coneDecayThm{family.Add(registry.ProofEntry{
	Name:  "ConeDecay",
	Key:   "prop_8312c6a6c2d78fc5",
	Build: ConeContextOn.Axiom("∃e M:real. cone_decays(K, ν, C, e, M)"),
})}

// ConeFiniteLegsDef — every leg of the body of the context C has finitely
// many labels: at every assignment, every index of the body carries a
// finite set of labels.
var ConeFiniteLegsDef = coneFiniteLegsDefThm{family.Define(registry.DefEntry{
	Name:  "ConeFiniteLegsDef",
	Key:   "prop_244c48f19ec5ceff",
	Const: "cone_finite_legs",
	Type:  "cone_context(A) → bool",
	Equations: []string{
		"∀C:cone_context(A). " +
			"    cone_finite_legs(C) ⇔ " +
			"    ∀x:(num → num). ∀j:num. x ∈ cone_assignments(C) ⇒ finite(C.body(x).labels(j))",
	},
	Deps: []registry.EntryLike{ConeAssignmentsDef, ConeContextData.Fields[5]},
	Reading: "The clause is asked of every index, but in a context an index with infinitely many " +
		"labels is one of the legs, so it says the context has no infinite leg. Then every truncation of " +
		"the body is the body itself, and every level gives the value of cone_backed_value at the context.",
})}

// ConeTermDef — the term of a context at the assignment x as a tensor in
// the plane: the body at x with each leg placed at its site, the legs at
// one site grouped into one local space. It is read where the legs have
// finitely many labels: for a context with an infinite leg, at a truncation.
var ConeTermDef = coneTermDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTermDef",
	Key:   "prop_1335de2b3ad8aaf1",
	Const: "cone_term",
	Type:  "field_ops(A) → cone_context(A) → (num → num) → site_tensor(A, num → real)",
	Equations: []string{
		"∀K:field_ops(A). ∀C:cone_context(A). ∀x:(num → num). " +
			"    cone_term(K, C, x) = site_group(field_ring(K), C.body(x), C.site)",
	},
	Deps: []registry.EntryLike{ConeContextData.Fields[4], ConeContextData.Fields[5]},
})}

// ConeTypeDef — the value f, a function of the assignment, has the type I
// in the context C: it depends only on the variables whose sector lies
// within I.
var ConeTypeDef = coneTypeDefThm{family.Define(registry.DefEntry{
	Name:  "ConeTypeDef",
	Key:   "prop_4799dcb9b2d26128",
	Const: "cone_type",
	Type:  "cone_context(A) → prod(real, real) → ((num → num) → num) → bool",
	Equations: []string{
		"∀C:cone_context(A). ∀I:prod(real, real). ∀f:((num → num) → num). " +
			"    cone_type(C, I, f) ⇔ " +
			"    ∀x y:(num → num). " +
			"        x ∈ cone_assignments(C) ∧ " +
			"        y ∈ cone_assignments(C) ∧ " +
			"        (∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)) ⇒ " +
			"        f(x) = f(y)",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[2],
	},
})}

// ConeAssignmentPullDef — an assignment read along a renumbering u of n
// variables: the variable i < n takes the letter x gives u(i).
var ConeAssignmentPullDef = coneAssignmentPullDefThm{family.Define(registry.DefEntry{
	Name:  "ConeAssignmentPullDef",
	Key:   "prop_f02361c712a556fe",
	Const: "cone_assignment_pull",
	Type:  "num → (num → num) → (num → num) → num → num",
	Equations: []string{
		"∀n:num. ∀u x:(num → num). cone_assignment_pull(n, u, x) = λi:num. COND(i < n, x(u(i)), 0)",
	},
})}

// ConeLegEmbeddingDef — the renumbering w and the factor g embed the legs of
// the context C in the context E along the renumbering u of the variables: w
// sends the legs of C to distinct legs of E at the same sites; g has its
// values in K and reads only the labels of the other legs of E; and the body
// of E at an assignment carries on the leg w(j) the labels C carries on j at
// the assignment's old part, its coefficients being those of C there, read
// on those legs, times g.
var ConeLegEmbeddingDef = coneLegEmbeddingDefThm{family.Define(registry.DefEntry{
	Name:  "ConeLegEmbeddingDef",
	Key:   "prop_becfe675fc2d67bf",
	Const: "cone_leg_embedding",
	Type: "field_ops(A) → " +
		"cone_context(A) → " +
		"cone_context(A) → " +
		"(num → num) → " +
		"(num → num) → " +
		"((num → num) → (num → num → num) → A) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(A). " +
			"∀C E:cone_context(A). " +
			"∀u w:(num → num). " +
			"∀g:((num → num) → (num → num → num) → A). " +
			"    cone_leg_embedding(K, C, E, u, w, g) ⇔ " +
			"    injective_on({j:num | j < C.legs}, w) ∧ " +
			"    (∀j:num. j < C.legs ⇒ w(j) < E.legs ∧ E.site(w(j)) = C.site(j)) ∧ " +
			"    (∀x:(num → num). ∀y:(num → num → num). g(x, y) ∈ K.carrier) ∧ " +
			"    (∀x:(num → num). ∀y z:(num → num → num). " +
			"        (∀j:num. (∀k:num. k < C.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)) ⇒ g(x, y) = g(x, z)) ∧ " +
			"    (∀x:(num → num). ∀y:(num → num → num). " +
			"        x ∈ cone_assignments(E) ⇒ " +
			"        (∀j:num. " +
			"            j < C.legs ⇒ " +
			"            E.body(x).labels(w(j)) = C.body(cone_assignment_pull(C.arity, u, x)).labels(j)) ∧ " +
			"        E.body(x).coeff(y) = " +
			"        C.body(cone_assignment_pull(C.arity, u, x)).coeff( " +
			"            λj:num. COND(j < C.legs, y(w(j)), λk:num. 0)) * " +
			"        g(x, y))",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeAssignmentPullDef,
		ConeContextData.Fields[0],
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
})}

// ConeLegEmbeddingOneToOne — the legs go to distinct legs.
var ConeLegEmbeddingOneToOne = coneLegEmbeddingOneToOneThm{family.Add(registry.ProofEntry{
	Name:  "ConeLegEmbeddingOneToOne",
	Key:   "prop_a801e197850b2fd6",
	Build: ConeLegEmbeddingDef.Entry().Conjunct("injective_on({j:num | j < C.legs}, w)"),
})}

// ConeLegEmbeddingSites — each leg of C goes to a leg of E at its site.
var ConeLegEmbeddingSites = coneLegEmbeddingSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeLegEmbeddingSites",
	Key:  "prop_290702fa30c79019",
	Build: ConeLegEmbeddingDef.Entry().Conjunct(Statement{
		Binders:    "∀j:num.",
		Hypotheses: []string{"j < C.legs"},
		Conclusion: "w(j) < E.legs ∧ E.site(w(j)) = C.site(j)",
	}),
})}

// ConeLegEmbeddingFactorIn — the factor takes its values in K.
var ConeLegEmbeddingFactorIn = coneLegEmbeddingFactorInThm{family.Add(registry.ProofEntry{
	Name: "ConeLegEmbeddingFactorIn",
	Key:  "prop_c0fde8ac88ad975c",
	Build: ConeLegEmbeddingDef.Entry().Conjunct(
		"∀x:(num → num). ∀y:(num → num → num). g(x, y) ∈ K.carrier"),
})}

// ConeLegEmbeddingFactorOutside — the factor reads only the legs of E outside
// the image of w.
var ConeLegEmbeddingFactorOutside = coneLegEmbeddingFactorOutsideThm{family.Add(registry.ProofEntry{
	Name: "ConeLegEmbeddingFactorOutside",
	Key:  "prop_3df3e70c89b9c58e",
	Build: ConeLegEmbeddingDef.Entry().Conjunct(Statement{
		Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
		Hypotheses: []string{"∀j:num. (∀k:num. k < C.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)"},
		Conclusion: "g(x, y) = g(x, z)",
	}),
})}

// ConeLegEmbeddingBody — the body of E at an assignment is the body of C at
// its old part, read on the legs w(j), times the factor.
var ConeLegEmbeddingBody = coneLegEmbeddingBodyThm{family.Add(registry.ProofEntry{
	Name: "ConeLegEmbeddingBody",
	Key:  "prop_479f4bf15b51d870",
	Build: ConeLegEmbeddingDef.Entry().Conjunct(Statement{
		Binders:    "∀x:(num → num). ∀y:(num → num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(E)"},
		Conclusion: "(∀j:num. " +
			"    j < C.legs ⇒ " +
			"    E.body(x).labels(w(j)) = C.body(cone_assignment_pull(C.arity, u, x)).labels(j)) ∧ " +
			"E.body(x).coeff(y) = " +
			"C.body(cone_assignment_pull(C.arity, u, x)).coeff( " +
			"    λj:num. COND(j < C.legs, y(w(j)), λk:num. 0)) * " +
			"g(x, y)",
	}),
})}

// ConeExtensionDef — E is an extension of the context C along the
// renumbering u of the variables, over the field K with the valuation -ν:
// both are contexts over K and ν; u sends the variables of C to distinct
// variables of E with the same alphabets and sectors; and some renumbering w
// of the legs and some factor g embed the legs of C in E along u.
var ConeExtensionDef = coneExtensionDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "ConeExtensionDef",
	Key:     "prop_23a5e9fea0c71c43",
	Const:   "cone_extension",
	Subject: "u",
	Type:    "field_ops(A) → (A → real) → cone_context(A) → cone_context(A) → (num → num) → bool",
	Equations: []string{
		"∀K:field_ops(A). ∀ν:(A → real). ∀C E:cone_context(A). ∀u:(num → num). " +
			"    cone_extension(K, ν, C, E, u) ⇔ " +
			"    cone_context_on(K, ν, C) ∧ " +
			"    cone_context_on(K, ν, E) ∧ " +
			"    injective_on({i:num | i < C.arity}, u) ∧ " +
			"    (∀i:num. " +
			"        i < C.arity ⇒ " +
			"        u(i) < E.arity ∧ E.alphabet(u(i)) = C.alphabet(i) ∧ E.sector(u(i)) = C.sector(i)) ∧ " +
			"    (∃w:(num → num). ∃g:((num → num) → (num → num → num) → A). " +
			"        cone_leg_embedding(K, C, E, u, w, g))",
	},
	Deps: []registry.EntryLike{ConeContextOn, ConeLegEmbeddingDef},
	Reading: "The old variables and the old factors are kept as they are, and the new factors, " +
		"whose product is g, may depend on every variable. The factor g is zero at a choice of labels " +
		"that is none of E's on the other legs. A value f of C is the value λx. " +
		"f(cone_assignment_pull(C.arity, u, x)) of E. Every context extends itself along the identity. " +
		"An infinite leg of C is an infinite leg of E, and the new factors may have infinite legs.",
})}

// ConeExtensionSource — the context extended is a context.
var ConeExtensionSource = coneExtensionSourceThm{family.Add(registry.ProofEntry{
	Name:  "ConeExtensionSource",
	Key:   "prop_364ba716add43850",
	Build: ConeExtensionDef.Axiom("cone_context_on(K, ν, C)"),
})}

// ConeExtensionContext — an extension is a context.
var ConeExtensionContext = coneExtensionContextThm{family.Add(registry.ProofEntry{
	Name:  "ConeExtensionContext",
	Key:   "prop_b592de144ae6fab1",
	Build: ConeExtensionDef.Axiom("cone_context_on(K, ν, E)"),
})}

// ConeExtensionOneToOne — the renumbering of the variables is one-to-one on
// the variables of C.
var ConeExtensionOneToOne = coneExtensionOneToOneThm{family.Add(registry.ProofEntry{
	Name:  "ConeExtensionOneToOne",
	Key:   "prop_5166ae81e45cc53a",
	Build: ConeExtensionDef.Axiom("injective_on({i:num | i < C.arity}, u)"),
})}

// ConeExtensionVariables — the renumbering sends each variable of C to a
// variable of E with its alphabet and sector.
var ConeExtensionVariables = coneExtensionVariablesThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionVariables",
	Key:  "prop_b0862f927537db",
	Build: ConeExtensionDef.Axiom(Statement{
		Binders:    "∀i:num.",
		Hypotheses: []string{"i < C.arity"},
		Conclusion: "u(i) < E.arity ∧ E.alphabet(u(i)) = C.alphabet(i) ∧ E.sector(u(i)) = C.sector(i)",
	}),
})}

// ConeExtensionLegs — some renumbering of the legs and some factor embed the
// legs of C in E along u.
var ConeExtensionLegs = coneExtensionLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeExtensionLegs",
	Key:  "prop_ec7c3dfb3dda2d06",
	Build: ConeExtensionDef.Axiom(
		"∃w:(num → num). ∃g:((num → num) → (num → num → num) → A). cone_leg_embedding(K, C, E, u, w, g)"),
})}

// ConePlaceDef — a context with its legs moved: the leg j at the site
// z(j), everything else kept.
var ConePlaceDef = conePlaceDefThm{family.Define(registry.DefEntry{
	Name:  "ConePlaceDef",
	Key:   "prop_c251d1cd96ece577",
	Const: "cone_place",
	Type:  "cone_context(A) → (num → num → real) → cone_context(A)",
	Equations: []string{
		"∀C:cone_context(A). ∀z:(num → num → real). " +
			"    cone_place(C, z) = cone_context_of(C.arity, C.alphabet, C.sector, C.legs, z, C.body)",
	},
	Deps: []registry.EntryLike{
		ConeContextData.Fields[0],
		ConeContextData.Fields[1],
		ConeContextData.Fields[2],
		ConeContextData.Fields[3],
		ConeContextData.Fields[5],
	},
})}

// ConeReadsAlongDef — the context D reads the context C along the map σ of
// its assignments: D has the legs of C at their sites, and its body at an
// assignment x is the body of C at σ(x).
var ConeReadsAlongDef = coneReadsAlongDefThm{family.Define(registry.DefEntry{
	Name:  "ConeReadsAlongDef",
	Key:   "prop_86e714c2c7d4f25e",
	Const: "cone_reads_along",
	Type:  "cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool",
	Equations: []string{
		"∀C D:cone_context(A). ∀σ:((num → num) → num → num). " +
			"    cone_reads_along(C, D, σ) ⇔ " +
			"    D.legs = C.legs ∧ " +
			"    (∀j:num. j < C.legs ⇒ D.site(j) = C.site(j)) ∧ " +
			"    (∀x:(num → num). x ∈ cone_assignments(D) ⇒ D.body(x) = C.body(σ(x)))",
	},
	Deps: []registry.EntryLike{
		ConeAssignmentsDef,
		ConeContextData.Fields[3],
		ConeContextData.Fields[4],
		ConeContextData.Fields[5],
	},
})}

// ConeReadsAlongLegs — D has the legs of C.
var ConeReadsAlongLegs = coneReadsAlongLegsThm{family.Add(registry.ProofEntry{
	Name:  "ConeReadsAlongLegs",
	Key:   "prop_bb4a234a251175ee",
	Build: ConeReadsAlongDef.Entry().Conjunct("D.legs = C.legs"),
})}

// ConeReadsAlongSites — at the sites of the legs of C.
var ConeReadsAlongSites = coneReadsAlongSitesThm{family.Add(registry.ProofEntry{
	Name: "ConeReadsAlongSites",
	Key:  "prop_e04885ad69dd0964",
	Build: ConeReadsAlongDef.Entry().Conjunct(Statement{
		Binders:    "∀j:num.",
		Hypotheses: []string{"j < C.legs"},
		Conclusion: "D.site(j) = C.site(j)",
	}),
})}

// ConeReadsAlongBodies — the body of D at an assignment x is the body of C at
// σ(x).
var ConeReadsAlongBodies = coneReadsAlongBodiesThm{family.Add(registry.ProofEntry{
	Name: "ConeReadsAlongBodies",
	Key:  "prop_446bd7ad9c91297e",
	Build: ConeReadsAlongDef.Entry().Conjunct(Statement{
		Binders:    "∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(D)"},
		Conclusion: "D.body(x) = C.body(σ(x))",
	}),
})}

// ConeSameVariablesDef — the context D has the variables of the context C:
// the same arity and, at each variable, the same alphabet and the same
// sector.
var ConeSameVariablesDef = coneSameVariablesDefThm{family.Define(registry.DefEntry{
	Name:  "ConeSameVariablesDef",
	Key:   "prop_ee123bb0f78dd8d1",
	Const: "cone_same_variables",
	Type:  "cone_context(A) → cone_context(B) → bool",
	Equations: []string{
		"∀C:cone_context(A). ∀D:cone_context(B). " +
			"    cone_same_variables(C, D) ⇔ " +
			"    D.arity = C.arity ∧ " +
			"    (∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i))",
	},
	Reading: "Two contexts with the same variables over one scalar type have the same " +
		"assignments, and a value is an argument of one exactly when it is an argument of " +
		"the other; their legs and their bodies are free to differ. The predicate lets the " +
		"scalars their bodies are written over differ too. The relation is symmetric.",
})}
