package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/registry"
)

var UnitLog = unitLogThm{family.Add(registry.ProofEntry{
	Name: "UnitLog",
	Key:  "prop_1131047d21df38ec",
	Reading: "The logarithms of units form a discrete subgroup of the weighted " +
		"zero-sum hyperplane. Its kernel is the finite group of roots of unity.",
	Deps: []registry.EntryLike{
		number_field_places.ProductFormula,
		number_field_lattice.MinkowskiLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "finite(nf_roots(K)) ∧ " +
			"nf_roots(K) = " +
			"{x:complex | x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |u(x)| = &1)} ∧ " +
			"(∀x:complex. " +
			"    x ∈ nf_units(K) ⇒ " +
			"    real_sum(nf_arch(K), λu:(complex → complex). real_of_num(nf_mult(u)) * log(|u(x)|)) = &0) ∧ " +
			"(∀R:real. " +
			"    finite({x:complex | " +
			"            x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|)| ≤ R)}))",
	},
		"Z04 · §3 · Arith/SUnit. Apply the product formula. A bounded logarithmic "+
			"box contains only finitely many integral lattice points. Every power of "+
			"a kernel element stays in the same box, so the element is torsion."),
})}

var UnitLattice = unitLatticeThm{family.Add(registry.ProofEntry{
	Name: "UnitLattice",
	Key:  "prop_dd34a9e58031cd6b",
	Reading: "Unit logarithms form a full lattice of rank r₁ + r₂ − 1 in the weighted " +
		"zero-sum hyperplane and approximate every target there within a fixed radius.",
	Deps: []registry.EntryLike{
		number_field_lattice.ConvexBody,
		UnitLog,
		ideal_norm.BoundedNormIdealsFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "(∃R:real. nf_cover(K, R)) ∧ " +
			"(∃B:set(complex). " +
			"    finite(B) ∧ " +
			"    B ⊆ nf_units(K) ∧ " +
			"    suc(card(B)) = card(nf_arch(K)) ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_units(K) ⇒ " +
			"        ∃a:(complex → int). ∃w:complex. " +
			"            w ∈ nf_roots(K) ∧ " +
			"            x = w * complex_product(B, λb:complex. group_zpow(field_units(K), b, a(b))))) ∧ " +
			"(∃n:num. ∃u:(num → complex → complex). ∃B:set(num → real). " +
			"    nf_unit_strip(K, n, u, nf_units(K), B))",
	},
		"Z05 · §3 · Arith/SUnitDirichlet. Rescale the embedding box along the target while preserving "+
			"volume. Small elements generate ideals of bounded norm. Divide by finitely many "+
			"representatives to obtain units. Discreteness and relative density give full rank. Rounding in "+
			"a lattice basis gives half the sum of the sup norms as covering radius, including rank zero."),
})}
