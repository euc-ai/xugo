package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowCharges — exponents and charges with prescribed sums over the windows of a catalog: when
// the window of every alternative is nonempty, the new records carry an exponent and charges whose
// sums over the window of an alternative are any prescribed values, each record carrying the whole
// value of its window or nothing. Choose a vertex of every window and let it carry the value of
// the window, the other vertices carrying 0: the sum over a window is a sum of one term.
var WindowCharges = windowChargesThm{family.Add(registry.ProofEntry{
	Name: "WindowCharges",
	Key:  "prop_e66ab8528886380e",
	Reading: "X₀ are the descriptors and Γ(x) the alternatives of x: Γ(x).window(j) is the " +
		"window of the alternative j of x, whose vertex u is the new record ((x, j), u). f(x, j) " +
		"and h(x, j, k) are the values asked of the exponents and of the charges k over that window.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). " +
			"∀Γ:(C → disk_alternatives(num)). " +
			"∀f:(C → num → int). " +
			"∀h:(C → num → num → int).",
		Hypotheses: []string{
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ Γ(x).window(j) ≠ ∅",
		},
		Conclusion: "∃e₁:(prod(prod(C, num), num) → int). ∃c₁:(prod(prod(C, num), num) → num → int). " +
			"    (∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ Σ_{u∈Γ(x).window(j)} e₁(((x, j), u)) = f(x, j)) ∧ " +
			"    (∀x:C. ∀j k:num. " +
			"        x ∈ X₀ ∧ j < Γ(x).count ⇒ Σ_{u∈Γ(x).window(j)} c₁(((x, j), u), k) = h(x, j, k)) ∧ " +
			"    (∀r:prod(prod(C, num), num). e₁(r) = 0 ∨ e₁(r) = f(fst(fst(r)), snd(fst(r)))) ∧ " +
			"    (∀r:prod(prod(C, num), num). ∀k:num. " +
			"        c₁(r, k) = 0 ∨ c₁(r, k) = h(fst(fst(r)), snd(fst(r)), k))",
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			Γ Term,
			f *Arrow2[C, Nat, Int],
			h *Expr[Fun3[C, Nat, Nat, Int]],
			nonempty Fact,
		) {
			_, inWindow := a.ObtainAs[Fun2[C, Nat, Nat]](
				"choose a vertex of every window",
				"∃ζ:(C → num → num). ∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ ζ(x, j) ∈ Γ(x).window(j)",
				BySets(nonempty))
			a.Take(a.TermAs[Fun[knit_catalog.CatalogRecord, Int]](
				"λr:prod(prod(C, num), num). " +
					"    COND(snd(r) = ζ(fst(fst(r)), snd(fst(r))), f(fst(fst(r)), snd(fst(r))), 0)"))
			a.Take(a.TermAs[Fun2[knit_catalog.CatalogRecord, Nat, Int]](
				"λr:prod(prod(C, num), num). λk:num. " +
					"    COND(snd(r) = ζ(fst(fst(r)), snd(fst(r))), h(fst(fst(r)), snd(fst(r)), k), 0)"))
			a.Show(
				"the chosen vertex carries the value of its window and the other vertices carry 0",
				SplitConjAll(
					Case(
						"the exponents over a window sum to the one term at its chosen vertex",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							alternative := p.Assume()
							p.Show(
								"a vertex u of the window carries f(x, j) when it is the chosen one and 0 otherwise",
								Simp(
									Fwd(pairs.Fst.Inst(TypeBinder.BindA[Prod[C, Nat]](), TypeBinder.BindB[Nat]())),
									Fwd(pairs.Fst.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[Nat]())),
									Fwd(pairs.Snd)),
								By(
									GroupPremises(alternative, inWindow.At(x, j)),
									At(
										int_sum.Delta.Inst[Nat](),
										p.TermAs[Set[Nat]]("Γ(x).window(j)"),
										p.TermAs[Fun[Nat, Int]]("λu:num. f(x, j)"),
										p.TermAs[Nat]("ζ(x, j)"))))
						})),
					Case(
						"and so do the charges, coordinate by coordinate",
						Derive(func(p *Argument) {
							x := p.FixAs[C]("x")
							j := p.FixAs[Nat]("j")
							p.FixAs[Nat]("k")
							alternative := p.Assume()
							p.Show(
								"a vertex u of the window carries h(x, j, k) when it is the chosen one and 0 otherwise",
								Simp(
									Fwd(pairs.Fst.Inst(TypeBinder.BindA[Prod[C, Nat]](), TypeBinder.BindB[Nat]())),
									Fwd(pairs.Fst.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[Nat]())),
									Fwd(pairs.Snd)),
								By(
									GroupPremises(alternative, inWindow.At(x, j)),
									At(
										int_sum.Delta.Inst[Nat](),
										p.TermAs[Set[Nat]]("Γ(x).window(j)"),
										p.TermAs[Fun[Nat, Int]]("λu:num. h(x, j, k)"),
										p.TermAs[Nat]("ζ(x, j)"))))
						})),
					Case(
						"a record carries the exponent of its window or nothing",
						ByArith()),
					Case(
						"and each charge of its window or nothing",
						ByArith())))
		}),
})}
