// vocab.go — the chapter's statement vocabulary.
//
// One alphabet spanning both sides of the embedding: ℝ's names come from
// the domain's table (real/internal/realvocab), and the ℤ names a
// statement here spells by name — the operators dispatch on operand type
// and need no row — are spelled with their types, ℤ's own table being
// internal to its domain. An `&` no operand anchors embeds into ℝ: the
// chapter's subject is reals.

package real_int

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/internal/realvocab"
	"github.com/euc-ai/xugo/library/registry"
)

// intType is ℤ, the type the Spelled rows' maps start or end at.
var intType = MakeType("int")

// realType is ℝ — the carrier the Spelled rows' types are written over.
func realType() HolType { return MakeType("real") }

func intUnOp() HolType  { return MakeFun(intType, intType) }
func intBinOp() HolType { return MakeFun(intType, MakeFun(intType, intType)) }

// vocab is the chapter alphabet as data — one row per name.
var vocab = registry.NewVocabSpec(realvocab.Table()).
	OpsName("embedOps").
	CoerceDomain(RealDomain).
	Term("int_of_num").
	Spelled("int_neg", intUnOp).
	Spelled("int_mul", intBinOp).
	Spelled("int_add", intBinOp).
	Spelled("int_sub", intBinOp).
	Spelled("int_pow", func() HolType { return MakeFun(intType, MakeFun(NumType, intType)) }).
	// The maps between ℤ and ℝ, and the predicate the image is.
	Spelled("real_of_int", func() HolType { return MakeFun(intType, realType()) }).
	Spelled("int_of_real", func() HolType { return MakeFun(realType(), intType) }).
	Spelled("integer", func() HolType { return MakeFun(realType(), TypeBool) }).
	// The ℝ operations the closure laws build their answers with.
	Term("real_of_num").
	Term("real_neg").
	Term("real_abs").
	Term("real_mul").
	Term("real_add").
	Term("real_sub").
	Term("real_pow")
