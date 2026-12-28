// family.go — the cone_reindex family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_reindex

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_reindex.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the pairs a
// lettered tensor lists, for a change of variables σ from a context D to a
// context C their placed lettered tensors, the listings of the two reading
// matching letters along σ, the assignment of D a label of the first chooses
// and the relabeling it gives.
var family = registry.NewFamily(
	"vector/tensor/cone_value/cone_reindex", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	// The pairs of a variable of X with a rear point, at the radius one, of its own sector.
	{Name: "pairs", Text: "λX:cone_context(A). " +
		"    {w:prod(num, num → real) | " +
		"        fst(w) < X.arity ∧ snd(w) ∈ sector_rear_points(X.sector(fst(w)), &1)}"},
	// The extended pairs of X for a set S of sectors: a variable with a rear point, at the radius
	// one, of a sector of S its own sector lies within.
	{Name: "extended", Text: "λX:cone_context(A). λS:set(prod(real, real)). " +
		"    {w:prod(num, num → real) | " +
		"        fst(w) < X.arity ∧ " +
		"        (∃J:prod(real, real). " +
		"            J ∈ S ∧ sector_within(X.sector(fst(w)), J) ∧ snd(w) ∈ sector_rear_points(J, &1))}"},
	// The lettered tensor of C with the pairs δ lists below N, placed: its legs at C's sites, its
	// rear indices at r times the points of their pairs.
	{Name: "placedC", Text: "site_group(field_ring(K), " +
		"    cone_lettered(K, C, δ, N), " +
		"    cone_rear_placement(C, δ, N, C.site, r))"},
	// The lettered tensor of D with the pairs γ lists below M, placed the same way.
	{Name: "placedD", Text: "site_group(field_ring(K), " +
		"    cone_lettered(K, D, γ, M), " +
		"    cone_rear_placement(D, γ, M, D.site, r))"},
	// The listings δ of C below N and γ of D below M read matching letters along σ: at every point e,
	// two assignments of D agree at the variables γ lists with the point e exactly when σ carries them
	// to assignments of C that agree at the variables δ lists with it.
	{Name: "matchedListings", Text: "∀e:(num → real). ∀x y:(num → num). " +
		"    x ∈ cone_assignments(D) ∧ y ∈ cone_assignments(D) ⇒ " +
		"    ((∀l:num. l < M ∧ snd(γ(l)) = e ⇒ x(fst(γ(l))) = y(fst(γ(l)))) ⇔ " +
		"        ∀l:num. l < N ∧ snd(δ(l)) = e ⇒ σ(x, fst(δ(l))) = σ(y, fst(δ(l))))"},
	// The assignment of D chosen for a label w at a site s of placed C: one that σ carries to the
	// letters w shows at the rear indices of C standing at s.
	{Name: "chosen", Text: "λs:(num → real). λw:(num → num). εβ:(num → num). " +
		"    β ∈ cone_assignments(D) ∧ " +
		"    (∀l:num. " +
		"        l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ " +
		"        number_label(σ(β, fst(δ(l)))) = (λk:num. w(num_pair(C.legs + l, k))))"},
	// The relabeling of a label w of placed C at the site s: at an index of D placed at s it keeps
	// the component of w on a leg and puts, at a rear index, the label of the letter the chosen
	// assignment of D has at that index's variable.
	{Name: "relabel", Text: "λs:(num → real). λw:(num → num). " +
		"    label_pack(λj:num. " +
		"            COND(cone_rear_placement(D, γ, M, D.site, r, j) = s ∧ j < D.legs + M, " +
		"                COND(j < D.legs, " +
		"                    λk:num. w(num_pair(j, k)), " +
		"                    number_label(«chosen»(s, w, fst(γ(j - D.legs))))), " +
		"                λk:num. 0))"},
})
