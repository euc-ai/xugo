package local_fields

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed local_fields.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/local_fields", familyCNF)
