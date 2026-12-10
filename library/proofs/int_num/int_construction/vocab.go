// vocab.go — the chapter's statement vocabulary.
//
// The ℤ names' types come from the domain's one NAME → type table
// (int_num/internal/intvocab); this chapter is where those names are
// minted, so a statement here reads them as the table types them. An
// `&` no operand anchors embeds into ℤ.

package int_construction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/internal/intvocab"
	"github.com/euc-ai/xugo/library/registry"
)

// vocab is the chapter alphabet as data — one row per name.
var vocab = registry.NewVocabSpec(intvocab.Table()).
	OpsName("consOps").
	CoerceDomain(IntDomain).
	Term("int_of_num").
	Term("int_neg").
	Term("int_add").
	Term("int_mul").
	Term("int_le")
