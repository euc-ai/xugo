package disk_compression

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_compression.cnf.pb
var familyCNF []byte

// The chapter reads the schedule and the kit entries of disk_knit's table. Its own entries are
// the trim's: the socket of a copy, its record's socket beside the label; the sockets of the
// copies of a slab and their reverses; the records of a slab trimmed to copies, what TrimCopies
// gives; and a copy's letters and its charges, those of its record with its exponent appended.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_compression", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "socket", Text: "λκ:(num → num → prod(num, num)). " +
		"λπ:(num → num). " +
		"λℓ:(num → num → num). " +
		"λi:num. " +
		"λp:num. " +
		"    socket_label(κ(π(i), p), ℓ(i, p))"},
	{Name: "sockets", Text: "λκ:(num → num → prod(num, num)). " +
		"λπ:(num → num). " +
		"λℓ:(num → num → num). " +
		"λm:num. " +
		"    {«socket»(κ, π, ℓ, j, p) | j:num, p:num | j < m ∧ p < 4} ∪ " +
		"    {pair_swap(«socket»(κ, π, ℓ, j, p)) | j:num, p:num | j < m ∧ p < 4}"},
	{Name: "trimmed", Text: "λW:num. " +
		"λr:num. " +
		"λn:num. " +
		"λτ:(num → num). " +
		"λκ:(num → num → prod(num, num)). " +
		"λg:(num → int). " +
		"λm:num. " +
		"λπ:(num → num). " +
		"λγ:(num → int). " +
		"λℓ:(num → num → num). " +
		"λν:(prod(prod(num, num), prod(num, num)) → num). " +
		"    m ≤ 2 ^ W ∧ " +
		"    (∀i:num. i < m ⇒ π(i) < r ∧ |γ(i)| ≤ int_of_num(1)) ∧ " +
		"    (∀j:num. j < r ⇒ Σ_{i∈{i:num | i < m ∧ π(i) = j}} γ(i) = g(j)) ∧ " +
		"    (∀i p:num. injective_on({q:num | q < 4}, κ(π(i))) ⇒ ℓ(i, p) = 0) ∧ " +
		"    (∀i:num. injective_on({q:num | q < 4}, «socket»(κ, π, ℓ, i))) ∧ " +
		"    disk_knit({i:num | i < m}, n, λi:num. τ(π(i)), «socket»(κ, π, ℓ)) ∧ " +
		"    injective_on(«sockets»(κ, π, ℓ, m), ν) ∧ " +
		"    (∀k:prod(prod(num, num), prod(num, num)). k ∈ «sockets»(κ, π, ℓ, m) ⇒ ν(k) < 2 ^ W)"},
	{Name: "socket letters", Text: "λΦ:(num → disk_slab_kit). " +
		"λπ:(num → num → num). " +
		"λℓ:(num → num → num → num). " +
		"λν:(num → prod(prod(num, num), prod(num, num)) → num). " +
		"λq:num. " +
		"λj:num. " +
		"λk:num. " +
		"    socket_letter(«socket»(Φ(q).socket, π(q), ℓ(q)), ν(q), j, k)"},
	{Name: "terminal letters", Text: "λΦ:(num → disk_slab_kit). " +
		"λπ:(num → num → num). " +
		"λq:num. " +
		"λj:num. " +
		"λk:num. " +
		"    terminal_letter(λi:num. Φ(q).terminal(π(q, i)), λi:num. Φ(q).bit(π(q, i)), j, k)"},
	{Name: "copy charges", Text: "λΦ:(num → disk_slab_kit). " +
		"λπ:(num → num → num). " +
		"λd:num. " +
		"λq:num. " +
		"λj:num. " +
		"    disk_coordinate_append(d, Φ(q).charge(π(q, j)), Φ(q).exponent(π(q, j)))"},
})
