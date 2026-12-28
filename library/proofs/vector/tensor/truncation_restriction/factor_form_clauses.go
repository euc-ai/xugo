// factor_form_clauses.go — the clauses of the factor form of one member of a family, read apart.

package truncation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
)

// factorForm holds the five clauses of the factor form of a tensor W over a tensor U, along ρ on m
// legs, with a factor G.
type factorForm struct {
	oneToOne    Fact // ρ is one-to-one on the legs below m
	pastLegs    Fact // U carries only the label λk. 0 from the leg m on
	legLabels   Fact // W carries on the leg ρ(j), j < m, the labels of U at j
	factorReads Fact // G reads a choice only at the legs that are no ρ(j)
	coefficient Fact // W's coefficient is U's at the labels of the legs ρ(j), times G
}

// factorFormClauses reads apart the clauses of the factor form at one member of a family: form is
// the family's hypothesis at the member, and member says that it is one.
func factorFormClauses(a *Argument, member, form Fact) factorForm {
	clauses := a.Conjuncts(
		a.Unfolded(GroupPremises(member, form), index_placement.SiteFactorFormDef),
		"ρ is one-to-one on the legs below m",
		"from the leg m on the tensor read carries only λk. 0",
		"on the leg ρ(j), j < m, the labels are those of the tensor read at j",
		"the factor reads a choice only at the legs that are no ρ(j)",
		"the coefficient is that of the tensor read, at the labels of the legs ρ(j), times the factor")
	return factorForm{
		oneToOne:    clauses[0],
		pastLegs:    clauses[1],
		legLabels:   clauses[2],
		factorReads: clauses[3],
		coefficient: clauses[4],
	}
}
