package engine

import (
	"testing"

	"github.com/euc-ai/xugo/library/registry"
)

func TestByArith_RestrictedFieldInverseAtom(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	const field = "restrict_field(M, T)"
	const inverse = field + ".inv(t)"
	const left = field + ".mul(t, " + inverse + ") = " + field + ".one"
	const right = field + ".mul(" + inverse + ", t) = " + field + ".one"
	const membership = "t ∈ L ∧ " + inverse + " ∈ B ∧ t ∈ " + field + ".carrier ∧ " + inverse + " ∈ " + field + ".carrier"
	const structure = "field_on(" + field + ") ∧ " + field + ".carrier = T"
	const statement = "∀M:field_ops(A). ∀T L B:set(A). ∀t:A. " + left + " ⇒ (" + membership + ") ⇒ (" + structure + ") ⇒ " + left + " ∧ " + right
	runByArithRowsIn(t, byArithEngine(t), registry.GetConstMetaManager(), []byArithRow{{
		name:   "inverse of a restricted field remains the ring atom as written",
		stmt:   statement,
		strips: []string{"strip_quant", "strip_imp", "strip_imp", "strip_imp"},
		hyps:   []int{1, 2, 0},
	}})
}
