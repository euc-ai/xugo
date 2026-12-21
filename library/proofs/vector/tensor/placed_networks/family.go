// family.go — the placed_networks family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=placed_networks.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=vector/tensor/placed_networks go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package placed_networks

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed placed_networks.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// placed_networks/placed_networks.cnf.pb from the name's basename, and the registered entry
// prefix is `placed_networks.<Member>`.
var family = registry.NewFamily("vector/tensor/placed_networks", familyCNF).WithOuterAbbrev(
	index_placement.ChapterAbbrev).WithAbbrev(Abbrev{
	// The labels of the exterior algebra on Q generators at degree l: the
	// masks below 2^Q with l digits, each as a label.
	{Name: "level", Text: "λQ:num. λl:num. " +
		"    {number_label(e) | e:num | e < nat_pow(2, Q) ∧ card(exterior_mask(Q, e)) = l}"},
	// The tensor V on its indices with a wire adjoined: the fresh indices α
	// and β carry the labels L and agree, the other indices are V's.
	{Name: "wired", Text: "λV:site_tensor(A, num). λα:num. λβ:num. λL:set(num → num). " +
		"    site_tensor_of(λi:num. COND(i = α ∨ i = β, L, V.labels(i)), " +
		"        λy:(num → num → num). " +
		"            COND(y(α) ∈ L ∧ y(α) = y(β), " +
		"                V.coeff(λi:num. COND(i = α ∨ i = β, λk:num. 0, y(i))), " +
		"                R.zero))"},
	// A term of the exterior split in general: the tensor V with a wire of
	// labels L adjoined at α and β, whose coefficient sums, over the old
	// label j at m, the entry E(i, b, a, j) between the wire's ends (b at β,
	// a at α, i the new label at m) times V's coefficient with j put at m.
	{Name: "term", Text: "λV:site_tensor(A, num). " +
		"λm:num. " +
		"λα:num. " +
		"λβ:num. " +
		"λQ:num. " +
		"λL:set(num → num). " +
		"λE:(num → num → num → num → A). " +
		"    site_tensor_of((«wired»(V, α, β, L)).labels, " +
		"        λy:(num → num → num). " +
		"            COND(y(m) ∈ V.labels(m) ∧ y(α) ∈ L ∧ y(β) ∈ L, " +
		"                module_sum(R.add, " +
		"                    R.zero, " +
		"                    {j:num | j < Q}, " +
		"                    λj:num. " +
		"                        E(y(m, 0), y(β, 0), y(α, 0), j) * " +
		"                        V.coeff(λi:num. " +
		"                                COND(i = m, " +
		"                                    number_label(j), " +
		"                                    COND(i = α ∨ i = β, λk:num. 0, y(i))))), " +
		"                R.zero))"},
	// The first term of the exterior split of the index m: the old label j
	// summed against D_j L_i, the new label i at m, the wire's ends α and β.
	{Name: "first", Text: "λV:site_tensor(A, num). λm:num. λα:num. λβ:num. λQ:num. λl:num. " +
		"    «term»(V, " +
		"        m, " +
		"        α, " +
		"        β, " +
		"        Q, " +
		"        «level»(Q, l), " +
		"        λi:num. λb:num. λa:num. λj:num. " +
		"            module_sum(R.add, " +
		"                R.zero, " +
		"                {g:num | g < nat_pow(2, Q)}, " +
		"                λg:num. exterior_contract(R, Q, j, b, g) * exterior_create(R, Q, i, g, a)))"},
	// The second term: L_i D_j in place of D_j L_i.
	{Name: "second", Text: "λV:site_tensor(A, num). λm:num. λα:num. λβ:num. λQ:num. λl:num. " +
		"    «term»(V, " +
		"        m, " +
		"        α, " +
		"        β, " +
		"        Q, " +
		"        «level»(Q, l), " +
		"        λi:num. λb:num. λa:num. λj:num. " +
		"            module_sum(R.add, " +
		"                R.zero, " +
		"                {g:num | g < nat_pow(2, Q)}, " +
		"                λg:num. exterior_create(R, Q, i, b, g) * exterior_contract(R, Q, j, g, a)))"},
	// A choice t with the label of j put at the index m and the wire's ends
	// α and β cleared.
	{Name: "relabelled", Text: "λt:(num → num → num). λj:num. λi:num. " +
		"    COND(i = m, number_label(j), COND(i = α ∨ i = β, λk:num. 0, t(i)))"},
	// The n-th tensor power of T.
	{Name: "power", Text: "monoid_pow(site_product(R), site_unit(R), T, n)"},
})

// ChapterAbbrev is the chapter's table, which index_convexity and
// placement_convexity read under.
var ChapterAbbrev = family.ChapterAbbrev()
