// family.go — the curve_point_formula family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_point_formula.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/curve_point_formula go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_point_formula

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_point_formula.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_point_formula/curve_point_formula.cnf.pb from the name's basename,
// and the registered entry prefix is `curve_point_formula.<Member>`.
//
// The chapter's table is written over the binders its statements share:
// the field L with its subfield k of constants, t, the two charts U and V of
// the curve over the line and their overlap W; the basis E of U with its slots
// slot; the labels I, the fixed labels Afix with their points fixed, the label
// o of the free point, the candidates X with the default p₀; the address map j
// onto the global slots S; the affine branch presentation's data D, M, N, H,
// G, c, d; and the constant candidates' polynomials Q₀, Q₁, q₀, q₁. A
// parameter tuple is a map from num to the field, a parameter polynomial one
// in variables indexed by num. The tag of a label is a value of prod(bool,
// prod(bool, prod(set(A), set(A)))): the first flag marks a constant
// candidate, the second picks the affine branch, and the point is the
// candidate.
var family = registry.NewFamily("scheme/curve_point_formula", familyCNF).WithOuterAbbrev(
	smooth_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	// The constants and the two charts as rings.
	{Name: "K", Text: "restrict_ring(field_ring(L), k)"},
	{Name: "C0", Text: "restrict_ring(field_ring(L), U)"},
	{Name: "C1", Text: "restrict_ring(field_ring(L), V)"},
	// A tuple of constants.
	{Name: "total", Text: "λu:(num → A). ∀l:num. u(l) ∈ k"},
	// The value of a parameter polynomial at a tuple, and the vanishing of a set of them.
	{Name: "val", Text: "λρ:(num → A). λp:((num → num) → A). polynomial_value(«K», p, ρ)"},
	{Name: "van", Text: "λX:set((num → num) → A). λρ:(num → A). ∀p:((num → num) → A). " +
		"    p ∈ X ⇒ polynomial_value(«K», p, ρ) = L.zero"},
	// The ideal of a ring the values at a tuple of a family of parameter polynomials span,
	// and the same for constant polynomials.
	{Name: "span", Text: "λZ:ring_ops(A). λf:(A → (num → num) → A). λY:set(A). λρ:(num → A). " +
		"    ideal_span(Z, image(λz:A. polynomial_value(Z, f(z), ρ), Y))"},
	{Name: "gen", Text: "λZ:ring_ops(A). λρ:(num → A). λA₀:set(A). " +
		"    ideal_span(Z, image(λz:A. polynomial_value(Z, polynomial_algebra_const(Z, z), ρ), A₀))"},
	// The value at a tuple of a constant polynomial.
	{Name: "read", Text: "λρ:(num → A). λz:A. " +
		"    polynomial_value(«K», polynomial_algebra_const(«K», z), ρ)"},
	// The tag of a label: the first flag marks a constant candidate, the second picks the affine
	// branch, and the point is the candidate. A signature tags the labels in I from the finite
	// tags, the default tag off I, a fixed label by its fixed point and the label o by an affine
	// branch.
	{Name: "constant", Text: "λa:prod(bool, prod(bool, prod(set(A), set(A)))). fst(a)"},
	{Name: "flag", Text: "λa:prod(bool, prod(bool, prod(set(A), set(A)))). fst(snd(a))"},
	{Name: "pt", Text: "λa:prod(bool, prod(bool, prod(set(A), set(A)))). snd(snd(a))"},
	{Name: "bools", Text: "𝕌⟨A:bool⟩"},
	{Name: "tagSet", Text: "set_cross(«bools», set_cross(«bools», X))"},
	{Name: "default", Text: "(⊥, ⊥, p₀)"},
	{Name: "permit", Text: "λb:B. λa:prod(bool, prod(bool, prod(set(A), set(A)))). " +
		"    (b ∈ Afix ⇒ «constant»(a) ∧ «pt»(a) = fixed(b)) ∧ (b = o ⇒ ¬«constant»(a))"},
	{Name: "sigs", Text: "{θ:B → prod(bool, prod(bool, prod(set(A), set(A)))) | " +
		"    θ ∈ " +
		"    {τ:B → prod(bool, prod(bool, prod(set(A), set(A)))) | " +
		"        (∀b:B. b ∈ I ⇒ τ(b) ∈ «tagSet») ∧ (∀b:B. b ∉ I ⇒ τ(b) = «default»)} ∧ " +
		"    (∀b:B. b ∈ I ⇒ «permit»(b, θ(b)))}"},
	// The row of a block of a global tuple, the blocks labelled in B or in C.
	{Name: "row", Text: "λρ:(num → A). λb:B. λm:num. ρ(j(b, m))"},
	{Name: "blockRow", Text: "λρ:(num → A). λb:C. λi:num. ρ(j(b, i))"},
	// The closed points of the curve, those in the first chart, and the points a label allows.
	{Name: "closed", Text: "λP:prod(set(A), set(A)). curve_closed_point(field_ring(L), U, V, W, P)"},
	{Name: "affine", Text: "λP:prod(set(A), set(A)). «closed»(P) ∧ fst(P) ≠ U"},
	{Name: "allow", Text: "λb:B. λP:prod(set(A), set(A)). " +
		"    «closed»(P) ∧ (b ∈ Afix ⇒ P = fixed(b)) ∧ (b = o ⇒ «affine»(P))"},
	// The residues of a point at t and at the basis E fill slot 0 and the slots of E of a tuple.
	{Name: "pin", Text: "λP:prod(set(A), set(A)). λu:(num → A). " +
		"    regular_point_evaluation(field_ring(L), k, U, V, P, t) = u(0) ∧ " +
		"    (∀z:A. z ∈ E ⇒ regular_point_evaluation(field_ring(L), k, U, V, P, z) = u(slot(z)))"},
	// A closed point holding t − u and t⁻¹ − v.
	{Name: "factors", Text: "λP:prod(set(A), set(A)). λu:A. λv:A. " +
		"    curve_closed_point(field_ring(L), U, V, W, P) ∧ " +
		"    L.sub(t, u) ∈ fst(P) ∧ " +
		"    L.sub(L.inv(t), v) ∈ snd(P)"},
	// The point of an affine branch at a tuple, the point a signature reads at a label, and the
	// tuples legal for a signature.
	{Name: "aff", Text: "λf:bool. λρ:(num → A). («span»(«C0», H, M, ρ), «span»(«C1», G(f), N(f), ρ))"},
	{Name: "labelPoint", Text: "λθ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
		"λρ:(num → A). " +
		"λb:B. " +
		"    COND(«constant»(θ(b)), «pt»(θ(b)), «aff»(«flag»(θ(b)), «row»(ρ, b)))"},
	{Name: "legal", Text: "λθ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
		"λρ:(num → A). " +
		"∀b:B. " +
		"    b ∈ I ⇒ COND(«constant»(θ(b)), ⊤, «van»(D(«flag»(θ(b))), «row»(ρ, b)))"},
	// A constant polynomial; a polynomial of a label moved onto the global slots; and the label
	// data of the signature θ, from the constant candidates' polynomials Q₀, Q₁, q₀, q₁ and the
	// affine branch presentation's: the generator sets and generators of the two chart ideals and
	// the two residues, local and moved.
	{Name: "con", Text: "λZ:ring_ops(A). λz:A. polynomial_algebra_const(Z, z)"},
	{Name: "mv", Text: "λZ:ring_ops(A). λb:B. λp:((num → num) → A). " +
		"    polynomial_algebra_eval(Z, " +
		"        polynomial_algebra_ring(Z, S), " +
		"        polynomial_algebra_const(Z), " +
		"        λm:num. polynomial_algebra_var(Z, j(b, m)), " +
		"        p)"},
	{Name: "J0", Text: "λb:B. COND(«constant»(θ(b)), Q₀(«pt»(θ(b))), M)"},
	{Name: "J1", Text: "λb:B. COND(«constant»(θ(b)), Q₁(«pt»(θ(b))), N(«flag»(θ(b))))"},
	{Name: "h0", Text: "λb:B. λg:A. COND(«constant»(θ(b)), «con»(«C0», g), H(g))"},
	{Name: "h1", Text: "λb:B. λg:A. COND(«constant»(θ(b)), «con»(«C1», g), G(«flag»(θ(b)), g))"},
	{Name: "cl", Text: "λb:B. COND(«constant»(θ(b)), «con»(«K», q₀(«pt»(θ(b)))), c)"},
	{Name: "dl", Text: "λb:B. COND(«constant»(θ(b)), «con»(«K», q₁(«pt»(θ(b)))), d(«flag»(θ(b))))"},
	{Name: "global0", Text: "λb:B. λz:A. «mv»(«C0», b, «h0»(b, z))"},
	{Name: "global1", Text: "λb:B. λz:A. «mv»(«C1», b, «h1»(b, z))"},
	{Name: "gc", Text: "λb:B. «mv»(«K», b, «cl»(b))"},
	{Name: "gd", Text: "λb:B. «mv»(«K», b, «dl»(b))"},
	// Two tuples agreeing on the global slots S, or below a bound; and the chart data of a
	// signature: the legality equations Z, the generators of the two chart ideals of each label,
	// and the two residues, all polynomial in the first n parameters.
	{Name: "agree", Text: "λρ:(num → A). λτ:(num → A). ∀m:num. m ∈ S ⇒ ρ(m) = τ(m)"},
	{Name: "agreeAt", Text: "λm:num. λu:(num → A). λv:(num → A). ∀l:num. l < m ⇒ u(l) = v(l)"},
	{Name: "chartsAt", Text: "λn:num. " +
		"λZ:set((num → num) → A). " +
		"λJ₀:(B → set(A)). " +
		"λJ₁:(B → set(A)). " +
		"λH₀:(B → A → (num → num) → A). " +
		"λH₁:(B → A → (num → num) → A). " +
		"λc₀:(B → (num → num) → A). " +
		"λc₁:(B → (num → num) → A). " +
		"λvalid:((num → A) → bool). " +
		"λNrow:((num → A) → B → prod(set(A), set(A))). " +
		"    finite(Z) ∧ " +
		"    Z ⊆ polynomial_algebra(«K», {l:num | l < n}) ∧ " +
		"    (∀b:B. b ∈ I ⇒ finite(J₀(b)) ∧ finite(J₁(b))) ∧ " +
		"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ J₀(b) ⇒ H₀(b, z) ∈ polynomial_algebra(«C0», {l:num | l < n})) ∧ " +
		"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ J₁(b) ⇒ H₁(b, z) ∈ polynomial_algebra(«C1», {l:num | l < n})) ∧ " +
		"    (∀b:B. " +
		"        b ∈ I ⇒ " +
		"        c₀(b) ∈ polynomial_algebra(«K», {l:num | l < n}) ∧ " +
		"        c₁(b) ∈ polynomial_algebra(«K», {l:num | l < n})) ∧ " +
		"    (∀u:(num → A). «total»(u) ⇒ («van»(Z, u) ⇔ valid(u))) ∧ " +
		"    (∀u:(num → A). ∀b:B. " +
		"        «total»(u) ∧ b ∈ I ⇒ " +
		"        Nrow(u, b) = («span»(«C0», H₀(b), J₀(b), u), «span»(«C1», H₁(b), J₁(b), u))) ∧ " +
		"    (∀u:(num → A). ∀b:B. " +
		"        «total»(u) ∧ valid(u) ∧ b ∈ I ⇒ " +
		"        «factors»(Nrow(u, b), «val»(u, c₀(b)), «val»(u, c₁(b)))) ∧ " +
		"    (∀u v:(num → A). «total»(u) ∧ «total»(v) ∧ «agreeAt»(n, u, v) ⇒ (valid(u) ⇔ valid(v))) ∧ " +
		"    (∀u v:(num → A). ∀b:B. " +
		"        «total»(u) ∧ «total»(v) ∧ «agreeAt»(n, u, v) ∧ b ∈ I ⇒ Nrow(u, b) = Nrow(v, b))"},
})

// pointParameterPolynomial is the Go type of a parameter polynomial: a
// polynomial over the field in variables indexed by num.
type pointParameterPolynomial = Fun[Fun[Nat, Nat], A]
