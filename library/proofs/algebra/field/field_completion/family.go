package field_completion

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed field_completion.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/field_completion", familyCNF)
