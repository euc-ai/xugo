package number_field_places

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/quotient_ring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	_ "github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_construction"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	_ "github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_int"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	_ "github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed number_field_places.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/number_field_places/number_field_places", familyCNF).WithAbbrev(Abbrev{
	// The image under u, as a map on the subsets of its domain.
	{Name: "imageOfSet", Text: "λJ:set(A). image(u, J)"},
	// The inverse of u on the carrier of F.
	{Name: "inverseMap", Text: "inverse_on(field_ring(F).carrier, u)"},
	// The ring of integers of the target field G.
	{Name: "targetIntegers", Text: "ring_of_integers(field_ring(G))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
