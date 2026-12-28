package knit_catalog

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogPlacementBalance — when the windows of a set W of tags place each old record of a set Q
// once and no other old record, the new records of the tags of W balance exactly when Q does, and
// have as many roots as Q. Taking each window of W once, the new records balance exactly when the
// old records the windows place do, with as many roots (CatalogTagsBalance); the windows place the
// old records by the indicator of Q, and a sum weighted by the indicator of a set is the sum over
// the set, a weighted count of roots their number.
var CatalogPlacementBalance = catalogPlacementBalanceThm{family.Add(registry.ProofEntry{
	Name: "CatalogPlacementBalance",
	Key:  "prop_1f650967ccccfa44",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀t:(A → num). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀W:set(prod(C, num)). " +
			"∀Q:set(A).",
		Hypotheses: []string{
			"finite(R)",
			"finite(X₀)",
			"∀x:C. x ∈ X₀ ⇒ port_window(U(x), τ(x), s(x), b(x)) ∧ image(ρ(x), U(x)) ⊆ R",
			"∀x:C. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
				"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ port_window(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j))",
			"∀x:C. ∀j:num. ∀d:prod(num, num). " +
				"    x ∈ X₀ ∧ " +
				"    j < Γ(x).count ∧ " +
				"    d ∈ port_darts(Γ(x).window(j)) ∧ " +
				"    d ∉ port_boundary(s(x), Γ(x).stub(j)) ⇒ " +
				"    Γ(x).socket(j, fst(Γ(x).map(j, d)), snd(Γ(x).map(j, d))) = " +
				"    pair_swap(Γ(x).socket(j, fst(d), snd(d)))",
			"∀x:C. ∀j i:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ∧ i < s(x) ⇒ " +
				"    Γ(x).socket(j, fst(Γ(x).stub(j, i)), snd(Γ(x).stub(j, i))) = " +
				"    κ(ρ(x, fst(b(x, i))), snd(b(x, i)))",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    card({u:num | u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) = 1}) = " +
				"    card({u:num | u ∈ U(x) ∧ t(ρ(x, u)) = 1})",
			"Q ⊆ R",
			"∀a:A. a ∈ R ⇒ «placed»(a) = COND(a ∈ Q, 1, 0)",
		},
		Conclusion: "(disk_balanced(«over», «new socket», λr:prod(prod(C, num), num). 1) ⇔ " +
			"    disk_balanced(Q, κ, λa:A. 1)) ∧ " +
			"card({r:prod(prod(C, num), num) | r ∈ «over» ∧ «new terminal»(r) = 1}) = " +
			"card({a:A | a ∈ Q ∧ t(a) = 1})",
		Abbrev: Abbrev{
			{Name: "over", Text: "{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ fst(r) ∈ W}"},
			{Name: "placed", Text: "λa:A. " +
				"    Σ_{w∈disk_catalog_tags(X₀, Γ)} COND(w ∈ W, 1, 0) * " +
				"    card({u:num | u ∈ U(fst(w)) ∧ ρ(fst(w), u) = a})"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			κ *Arrow2[A, Nat, Prod[B, B]],
			t *Arrow[A, Nat],
			X0 *Expr[Set[C]],
			U *Arrow[C, Set[Nat]],
			τ *Arrow2[C, CatalogDart, CatalogDart],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, CatalogDart],
			ρ *Arrow2[C, Nat, A],
			Γ *Arrow[C, DiskAlternatives[B]],
			W *Expr[Set[CatalogTag]],
			Q *Expr[Set[A]],
			finiteR, finiteX, layouts, oldInside, windows, joined, stubs, roots, inR, placement Fact,
		) {
			records := a.TermAs[Set[CatalogRecord]]("disk_catalog_records(X₀, Γ)")
			newRootSet := a.TermAs[Set[CatalogRecord]](
				"{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}")
			oldRootSet := a.TermAs[Set[A]]("{a:A | a ∈ R ∧ t(a) = 1}")
			finiteWindows := a.Have(
				"the window of each alternative is finite",
				"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ finite(Γ(x).window(j))",
				Derive(func(p *Argument) {
					x := p.FixAs[C]("x")
					j := p.FixAs[Nat]("j")
					given := p.Assume()
					p.Show(
						"a port map lives on a finite set",
						By(given, windows.At(x, j), port_map.PortWindowDef, port_map.PortMapFinite))
				}))
			finiteRecords := a.Conjuncts(
				GroupPremises(finiteX, finiteWindows, At(CatalogRecordsFinite, X0, Γ)),
				"there are finitely many tags",
				"and finitely many records")[1]
			balance := a.Conjuncts(
				GroupPremises(
					finiteR,
					finiteX,
					layouts,
					oldInside,
					windows,
					joined,
					stubs,
					roots,
					At(
						CatalogTagsBalance,
						R,
						κ,
						t,
						X0,
						U,
						τ,
						s,
						b,
						ρ,
						Γ,
						a.TermAs[Fun[CatalogTag, Nat]]("λw:prod(C, num). COND(w ∈ W, 1, 0)"))),
				"taking the windows of W once each, the new records "+
					"balance exactly when the old records they place do",
				"and they have as many roots")
			balances := a.Unfolded(balance[0], disk_knit.DiskBalancedDef)
			sameRoots := balance[1]
			// Weighted by an indicator, the sums are the sums over the set.
			newSums := a.Have(
				"summed with the windows of W, the records sum as the records of W do",
				"∀k:prod(B, B). "+
					"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ W, 1, 0) * "+
					"    card({p:num | p < 4 ∧ «new socket»(r, p) = k}) = "+
					"    Σ_{r∈«over»} card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					p.Show(
						"restrict the sum",
						ByArith(
							nat_sum.Restrict.At(
								records,
								p.TermAs[Fun[CatalogRecord, Bool]]("λr:prod(prod(C, num), num). fst(r) ∈ W"),
								p.TermAs[Fun[CatalogRecord, Nat]](
									"λr:prod(prod(C, num), num). card({p:num | p < 4 ∧ «new socket»(r, p) = k})")),
							nat_sum.Congruence.At(
								records,
								p.TermAs[Fun[CatalogRecord, Nat]](
									"λr:prod(prod(C, num), num). "+
										"    COND(fst(r) ∈ W, 1, 0) * card({p:num | p < 4 ∧ «new socket»(r, p) = k})"),
								p.TermAs[Fun[CatalogRecord, Nat]](
									"λr:prod(prod(C, num), num). "+
										"    COND(fst(r) ∈ W, card({p:num | p < 4 ∧ «new socket»(r, p) = k}), 0)"))))
				}))
			restricted := a.Have(
				"Q is the old records in Q",
				"{a:A | a ∈ R ∧ a ∈ Q} = Q",
				BySets(inR))
			indicatorSums := a.Have(
				"summed with the indicator of Q, the old records sum as Q does",
				"∀k:prod(B, B). "+
					"    Σ_{a∈R} COND(a ∈ Q, 1, 0) * card({p:num | p < 4 ∧ κ(a, p) = k}) = "+
					"    Σ_{a∈Q} card({p:num | p < 4 ∧ κ(a, p) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					p.Show(
						"restrict the sum to Q",
						ByArith(
							restricted,
							nat_sum.Restrict.At(
								R,
								p.TermAs[Fun[A, Bool]]("λa:A. a ∈ Q"),
								p.TermAs[Fun[A, Nat]]("λa:A. card({p:num | p < 4 ∧ κ(a, p) = k})")),
							nat_sum.Congruence.At(
								R,
								p.TermAs[Fun[A, Nat]]("λa:A. COND(a ∈ Q, 1, 0) * card({p:num | p < 4 ∧ κ(a, p) = k})"),
								p.TermAs[Fun[A, Nat]]("λa:A. COND(a ∈ Q, card({p:num | p < 4 ∧ κ(a, p) = k}), 0)"))))
				}))
			placedSums := a.Have(
				"and the windows of W place the old records by that indicator",
				"∀k:prod(B, B). "+
					"    Σ_{a∈R} «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = k}) = "+
					"    Σ_{a∈R} COND(a ∈ Q, 1, 0) * card({p:num | p < 4 ∧ κ(a, p) = k})",
				Derive(func(p *Argument) {
					p.FixAs[Prod[B, B]]("k")
					termwise := p.Have(
						"record by record",
						Statement{
							Binders: "∀a:A.",
							Hypotheses: []string{
								"a ∈ R",
							},
							Conclusion: "«placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = k}) = " +
								"COND(a ∈ Q, 1, 0) * card({p:num | p < 4 ∧ κ(a, p) = k})",
						},
						By(placement))
					p.Show(
						"summed over R",
						By(
							termwise,
							nat_sum.Congruence.At(
								R,
								p.TermAs[Fun[A, Nat]]("λa:A. «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = k})"),
								p.TermAs[Fun[A, Nat]]("λa:A. COND(a ∈ Q, 1, 0) * card({p:num | p < 4 ∧ κ(a, p) = k})"))))
				}))
			// The two balances.
			balanced := a.Have(
				"so the records of W balance exactly when Q does",
				"(∀k:prod(B, B). "+
					"    Σ_{r∈«over»} card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)}) = "+
					"    Σ_{r∈«over»} card({p:num | p < 4 ∧ «new socket»(r, p) = k})) ⇔ "+
					"(∀k:prod(B, B). "+
					"    Σ_{a∈Q} card({p:num | p < 4 ∧ κ(a, p) = pair_swap(k)}) = "+
					"    Σ_{a∈Q} card({p:num | p < 4 ∧ κ(a, p) = k}))",
				Derive(func(p *Argument) {
					p.Iff()
					p.Forward(
						"balanced records of W make Q balance",
						func(q *Argument, newBalanced Fact) {
							counted := q.Have(
								"the windows of W, taken once each, balance in the new sockets",
								"∀k:prod(B, B). "+
									"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ W, 1, 0) * "+
									"    card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)}) = "+
									"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ W, 1, 0) * "+
									"    card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
								Derive(func(e *Argument) {
									k := e.FixAs[Prod[B, B]]("k")
									e.Show(
										"as the records of W do",
										By(newSums.At(k), newSums.At(e.TermAs[Prod[B, B]]("pair_swap(k)")), newBalanced.At(k)))
								}))
							placedBalanced := q.Have(
								"so the old records they place balance",
								"∀k:prod(B, B). "+
									"    Σ_{a∈R} «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = pair_swap(k)}) = "+
									"    Σ_{a∈R} «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = k})",
								By(balances, counted))
							q.Show(
								"which is the balance of Q",
								Derive(func(e *Argument) {
									k := e.FixAs[Prod[B, B]]("k")
									reversed := e.TermAs[Prod[B, B]]("pair_swap(k)")
									e.Show(
										"through the indicator of Q",
										By(
											placedSums.At(k),
											placedSums.At(reversed),
											indicatorSums.At(k),
											indicatorSums.At(reversed),
											placedBalanced.At(k)))
								}))
						})
					p.Backward(
						"a balanced Q makes the records of W balance",
						func(q *Argument, oldBalanced Fact) {
							placedBalanced := q.Have(
								"the old records the windows of W place balance, as Q does",
								"∀k:prod(B, B). "+
									"    Σ_{a∈R} «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = pair_swap(k)}) = "+
									"    Σ_{a∈R} «placed»(a) * card({p:num | p < 4 ∧ κ(a, p) = k})",
								Derive(func(e *Argument) {
									k := e.FixAs[Prod[B, B]]("k")
									reversed := e.TermAs[Prod[B, B]]("pair_swap(k)")
									e.Show(
										"through the indicator of Q",
										By(
											placedSums.At(k),
											placedSums.At(reversed),
											indicatorSums.At(k),
											indicatorSums.At(reversed),
											oldBalanced.At(k)))
								}))
							counted := q.Have(
								"so the windows of W, taken once each, balance in the new sockets",
								"∀k:prod(B, B). "+
									"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ W, 1, 0) * "+
									"    card({p:num | p < 4 ∧ «new socket»(r, p) = pair_swap(k)}) = "+
									"    Σ_{r∈disk_catalog_records(X₀, Γ)} COND(fst(r) ∈ W, 1, 0) * "+
									"    card({p:num | p < 4 ∧ «new socket»(r, p) = k})",
								By(balances, placedBalanced))
							q.Show(
								"which is the balance of the records of W",
								Derive(func(e *Argument) {
									k := e.FixAs[Prod[B, B]]("k")
									e.Show(
										"as the windows of W do",
										By(newSums.At(k), newSums.At(e.TermAs[Prod[B, B]]("pair_swap(k)")), counted.At(k)))
								}))
						})
				}))
			// The roots.
			newRootCount := a.Have(
				"the roots of the windows of W, taken once each, are the roots among the records of W",
				"Σ_{r∈{r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1}} COND(fst(r) ∈ W, 1, 0) = "+
					"card({x:prod(prod(C, num), num) | "+
					"        x ∈ "+
					"        {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1} ∧ "+
					"        fst(x) ∈ W})",
				By(
					finiteRecords,
					finite_set.FiniteRestrict.At(
						records, a.TermAs[Fun[CatalogRecord, Bool]]("λr:prod(prod(C, num), num). «new terminal»(r) = 1")),
					nat_sum.CountByIndicator.At(
						newRootSet, a.TermAs[Fun[CatalogRecord, Bool]]("λr:prod(prod(C, num), num). fst(r) ∈ W"))))
			newRoots := a.Have(
				"those are the roots of the records of W",
				"{x:prod(prod(C, num), num) | "+
					"    x ∈ {r:prod(prod(C, num), num) | r ∈ disk_catalog_records(X₀, Γ) ∧ «new terminal»(r) = 1} ∧ "+
					"    fst(x) ∈ W} = "+
					"{r:prod(prod(C, num), num) | r ∈ «over» ∧ «new terminal»(r) = 1}",
				BySets())
			oldRootCount := a.Have(
				"the old roots the windows of W place are the roots in Q",
				"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} «placed»(a) = card({x:A | x ∈ {a:A | a ∈ R ∧ t(a) = 1} ∧ x ∈ Q})",
				By(
					finiteR,
					placement,
					finite_set.FiniteRestrict.At(R, a.TermAs[Fun[A, Bool]]("λa:A. t(a) = 1")),
					nat_sum.Congruence.At(
						oldRootSet, a.TermAs[Fun[A, Nat]]("«placed»"), a.TermAs[Fun[A, Nat]]("λa:A. COND(a ∈ Q, 1, 0)")),
					nat_sum.CountByIndicator.At(oldRootSet, a.TermAs[Fun[A, Bool]]("λa:A. a ∈ Q"))))
			oldRoots := a.Have(
				"those are the roots of Q",
				"{x:A | x ∈ {a:A | a ∈ R ∧ t(a) = 1} ∧ x ∈ Q} = {a:A | a ∈ Q ∧ t(a) = 1}",
				BySets(inR))
			rootsEqual := a.Have(
				"so the records of W have as many roots as Q",
				"card({r:prod(prod(C, num), num) | r ∈ «over» ∧ «new terminal»(r) = 1}) = "+
					"card({a:A | a ∈ Q ∧ t(a) = 1})",
				By(oldRoots, newRoots, oldRootCount, newRootCount, sameRoots))
			a.Show(
				"the records of W balance exactly when Q does, with as many roots",
				Simp(Fwd(disk_knit.DiskBalancedDef), Fwd(nat_arith.OneMul)),
				BySets(balanced, rootsEqual))
		}),
})}
