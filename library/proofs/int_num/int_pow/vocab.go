// vocab.go — the chapter's statement vocabulary: ℤ's names, typed by
// the domain's one table (int_num/internal/intvocab).

package int_pow

import (
	"github.com/euc-ai/xugo/library/proofs/int_num/internal/intvocab"
	"github.com/euc-ai/xugo/library/registry"
)

var vocab = registry.NewVocabSpec(intvocab.Table()).
	OpsName("powOps").
	Term("int_of_num").
	Term("int_mul").
	Term("int_pow")
