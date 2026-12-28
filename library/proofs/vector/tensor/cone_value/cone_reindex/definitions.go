// definitions.go — the triangular changes of variables, `cone_triangular(C, D, σ)`: σ carries an
// assignment of D to an assignment of C, each variable of C read off the variables of D whose
// sectors lie within its own. The relation is a structure on σ; its three clauses are its axioms.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTriangularDef — σ is a triangular change of variables from the
// assignments of D to those of C: it maps the assignments of D onto those
// of C, and for every sector J two assignments of D agree on the variables
// of D with sector within J exactly when their images agree on the
// variables of C with sector within J.
var ConeTriangularDef = coneTriangularDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "ConeTriangularDef",
	Key:     "prop_f6e12702ca6b9d15",
	Const:   "cone_triangular",
	Subject: "σ",
	Type:    "cone_context(A) → cone_context(A) → ((num → num) → num → num) → bool",
	Equations: []string{
		"∀C D:cone_context(A). ∀σ:((num → num) → num → num). " +
			"    cone_triangular(C, D, σ) ⇔ " +
			"    (∀x:(num → num). x ∈ cone_assignments(D) ⇒ σ(x) ∈ cone_assignments(C)) ∧ " +
			"    (∀y:(num → num). " +
			"        y ∈ cone_assignments(C) ⇒ ∃x:(num → num). x ∈ cone_assignments(D) ∧ σ(x) = y) ∧ " +
			"    (∀J:prod(real, real). ∀x y:(num → num). " +
			"        x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ " +
			"        ((∀i:num. i < D.arity ∧ sector_within(D.sector(i), J) ⇒ x(i) = y(i)) ⇔ " +
			"            (∀i:num. i < C.arity ∧ sector_within(C.sector(i), J) ⇒ σ(x)(i) = σ(y)(i))))",
	},
	Reading: "Taking J to contain every sector shows σ injective. For the variables " +
		"of one sector as a block: the old block is a function of the new block and of " +
		"the new variables of strictly smaller sectors, and a bijection of the blocks " +
		"when those are held fixed. A block of one letter may stand for no variable.",
})}

// ConeTriangularInto — a triangular change of variables sends the assignments of D to those of C.
var ConeTriangularInto = coneTriangularIntoThm{family.Add(registry.ProofEntry{
	Name: "ConeTriangularInto",
	Key:  "prop_1c121a467dc69dac",
	Build: ConeTriangularDef.Axiom(Statement{
		Binders:    "∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(D)"},
		Conclusion: "σ(x) ∈ cone_assignments(C)",
	}),
})}

// ConeTriangularOnto — every assignment of C is the image of an assignment of D.
var ConeTriangularOnto = coneTriangularOntoThm{family.Add(registry.ProofEntry{
	Name: "ConeTriangularOnto",
	Key:  "prop_b847ec3bb4a84dce",
	Build: ConeTriangularDef.Axiom(Statement{
		Binders:    "∀y:(num → num).",
		Hypotheses: []string{"y ∈ cone_assignments(C)"},
		Conclusion: "∃x:(num → num). x ∈ cone_assignments(D) ∧ σ(x) = y",
	}),
})}

// ConeTriangularAgreement — two assignments of D agree on the variables of D whose sector lies
// within J exactly when their images agree on the variables of C whose sector lies within J.
var ConeTriangularAgreement = coneTriangularAgreementThm{family.Add(registry.ProofEntry{
	Name: "ConeTriangularAgreement",
	Key:  "prop_3be834baa335474",
	Build: ConeTriangularDef.Axiom(Statement{
		Binders: "∀J:prod(real, real). ∀x y:(num → num).",
		Hypotheses: []string{
			"x ∈ cone_assignments(D)",
			"y ∈ cone_assignments(D)",
		},
		Conclusion: "(∀i:num. i < D.arity ∧ sector_within(D.sector(i), J) ⇒ x(i) = y(i)) ⇔ " +
			"∀i:num. i < C.arity ∧ sector_within(C.sector(i), J) ⇒ σ(x, i) = σ(y, i)",
	}),
})}
