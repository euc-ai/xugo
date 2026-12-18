package strassen_preorder

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed strassen_preorder.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/strassen_preorder", familyCNF).WithCoerceDomain(
	RealDomain)
