package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ListedPortMap — a finite set of records listed one-to-one by the vertices of a finite set V has
// balanced sockets, each socket carried as often as its reverse over the set, exactly when a port
// map on V joins every dart of the listing to one carrying the reversed socket. Every record of the
// set has one vertex, so the darts carrying a socket are counted record by record as the ports of
// the set that carry it (RecordDartCount), and balanced darts are what a port map realizes
// (SocketPortMap).
var ListedPortMap = listedPortMapThm{family.Add(registry.ProofEntry{
	Name: "ListedPortMap",
	Key:  "prop_89c8ef69b51d074c",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀f:(num → A). ∀κ:(A → num → prod(B, B)). ∀S:set(A).",
		Hypotheses: []string{
			"finite(V)",
			"bijective_on(V, S, f)",
		},
		Conclusion: "disk_balanced(S, κ, λj:A. 1) ⇔ " +
			"(∃σ:(prod(num, num) → prod(num, num)). port_map_on(V, σ) ∧ sockets_joined(V, σ, f, κ))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			κ *Arrow2[A, Nat, Prod[B, B]],
			S *Expr[Set[A]],
			finite, listing Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(listing, functions.BijectiveOnDef),
				"f is one-to-one on V",
				"and carries V onto S")
			oneToOne, listed := parts[0], parts[1]
			single := a.Have(
				"each record of S sits at exactly one vertex",
				"∀j:A. j ∈ S ⇒ card({v:num | v ∈ V ∧ f(v) = j}) = 1",
				Derive(func(b *Argument) {
					b.FixAs[A]("j")
					inS := b.Assume()
					_, vertex := b.ObtainAs[Nat](
						"j is listed at some vertex v",
						"∃v:num. v ∈ V ∧ f(v) = j",
						By(listed, inS, set_basic.InImage))
					fibre := b.Have(
						"and at no other, f being one-to-one on V",
						"{u:num | u ∈ V ∧ f(u) = j} = {v}",
						BySets(oneToOne, vertex, functions.InjectiveOnDef))
					b.Show(
						"so j has one vertex",
						By(fibre, cardinality.CardSing))
				}))
			inside := a.Have(
				"the vertices carry records of S",
				"image(f, V) ⊆ S",
				BySets(listed))
			darts := a.Have(
				"so the darts carrying a socket are the ports of S that carry it, each record once",
				"∀k:prod(B, B). "+
					"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ κ(f(fst(d)), snd(d)) = k}) = "+
					"    Σ_{j∈S} 1 * card({p:num | p < 4 ∧ κ(j, p) = k})",
				Derive(func(b *Argument) {
					b.FixAs[Prod[B, B]]("k")
					b.Show(
						"count the darts record by record, each record once",
						By(
							finite,
							single,
							inside,
							At(
								RecordDartCount,
								V,
								S,
								f,
								b.TermAs[Fun[A, Nat]]("λj:A. 1"),
								b.TermAs[Fun2[A, Nat, Bool]]("λi:A. λp:num. κ(i, p) = k"))))
				}))
			a.Show(
				"balanced darts are those a port map realizes",
				Unfold(DiskBalancedDef),
				Simp(Rev(darts)),
				By(
					finite,
					pairs.PairSwapSwap,
					At(
						SocketPortMap,
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("λd:prod(num, num). κ(f(fst(d)), snd(d))"),
						a.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). pair_swap(k)")),
					SocketsJoinedDef))
		}),
})}

// ListedCount — a finite set S listed one-to-one by the vertices of V has as many records with a
// property P as V has vertices whose record has P: the listing carries the one set onto the other,
// one-to-one.
var ListedCount = listedCountThm{family.Add(registry.ProofEntry{
	Name: "ListedCount",
	Key:  "prop_c3fdd1ea1e1f649a",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀f:(num → A). ∀S:set(A). ∀P:(A → bool).",
		Hypotheses: []string{
			"finite(V)",
			"bijective_on(V, S, f)",
		},
		Conclusion: "card({v:num | v ∈ V ∧ P(f(v))}) = card({j:A | j ∈ S ∧ P(j)})",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			S *Expr[Set[A]],
			P *Arrow[A, Bool],
			finite, listing Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(listing, functions.BijectiveOnDef),
				"f is one-to-one on V",
				"and carries V onto S")
			oneToOne, listed := parts[0], parts[1]
			marked := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ P(f(v))}")
			onto := a.Have(
				"f carries the vertices whose record has P onto the records of S with P",
				"image(f, {v:num | v ∈ V ∧ P(f(v))}) = {j:A | j ∈ S ∧ P(j)}",
				BySets(listed))
			apart := a.Have(
				"and tells them apart",
				"injective_on({v:num | v ∈ V ∧ P(f(v))}, f)",
				By(oneToOne, functions.InjectiveOnDef))
			a.Show(
				"so the two sets have one size",
				By(
					finite,
					onto,
					apart,
					finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. P(f(v))")),
					cardinality.CardImageInj.At(f, marked)))
		}),
})}

// ListedWindowsPortMap — N finite windows, each listing records one-to-one and no two a common
// record, copied apart, list their records one-to-one, and a port map joins the copies along
// reversed sockets once the records balance: vertex u of window j is copied as u·N + j, carrying the
// record ρ(j, u). A copy names its window and its vertex as its remainder and quotient by N
// (DivModMultAdd), so the copies are finitely many and carry the records one-to-one, the windows
// holding disjoint records, each one-to-one; balanced records listed one-to-one are joined by a port
// map (ListedPortMap).
var ListedWindowsPortMap = listedWindowsPortMapThm{family.Add(registry.ProofEntry{
	Name: "ListedWindowsPortMap",
	Key:  "prop_bbdc2d9bfbf09ab",
	Build: family.Theorem(Statement{
		Binders: "∀N:num. ∀U:(num → set(num)). ∀ρ:(num → num → A). ∀κ:(A → num → prod(B, B)).",
		Hypotheses: []string{
			"0 < N",
			"∀j:num. j < N ⇒ finite(U(j)) ∧ injective_on(U(j), ρ(j))",
			"∀j l:num. j < N ∧ l < N ∧ j ≠ l ⇒ disjoint(image(ρ(j), U(j)), image(ρ(l), U(l)))",
			"disk_balanced(«rows», κ, λa:A. 1)",
		},
		Conclusion: "finite(«copy»(N, U)) ∧ " +
			"bijective_on(«copy»(N, U), «rows», «record») ∧ " +
			"(∃σ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(«copy»(N, U), σ) ∧ sockets_joined(«copy»(N, U), σ, «record», κ))",
		Abbrev: Abbrev{
			{Name: "rows", Text: "⋃image(λj:num. image(ρ(j), U(j)), {j:num | j < N})"},
			{Name: "record", Text: "λv:num. ρ(rem(v, N), div(v, N))"},
		},
	},
		func(
			a *Argument,
			N *Expr[Nat],
			U *Arrow[Nat, Set[Nat]],
			ρ *Arrow2[Nat, Nat, A],
			κ *Arrow2[A, Nat, Prod[B, B]],
			positive, windows, apart, balanced Fact,
		) {
			copied := a.TermAs[Set[Nat]]("«copy»(N, U)")
			record := a.TermAs[Fun[Nat, A]]("«record»")
			rows := a.TermAs[Set[A]]("«rows»")
			decoded := a.Have(
				"a copy is the copy of vertex div(v, N) of window rem(v, N)",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ «copy»(N, U)",
					},
					Conclusion: "rem(v, N) < N ∧ div(v, N) ∈ U(rem(v, N)) ∧ v = div(v, N) * N + rem(v, N)",
				},
				Derive(func(p *Argument) {
					p.FixAs[Nat]("v")
					isCopy := p.Assume()
					p.Show(
						"read the window and the vertex off the copy (DivModMultAdd)",
						BySets(positive, At(nat_div_mod.DivModMultAdd, N), isCopy))
				}))
			encoded := a.Have(
				"each vertex of each window has its copy",
				"∀j u:num. j < N ∧ u ∈ U(j) ⇒ u * N + j ∈ «copy»(N, U)",
				Derive(func(p *Argument) {
					p.FixAs[Nat]("j")
					p.FixAs[Nat]("u")
					vertex := p.Assume()
					p.Show(
						"the copy of a vertex is a copy",
						BySets(vertex))
				}))
			oneToOne := a.Have(
				"distinct copies carry distinct records",
				"injective_on(«copy»(N, U), «record»)",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(p *Argument) {
					v := p.FixAs[Nat]("v")
					w := p.FixAs[Nat]("w")
					given := p.Conjuncts(
						p.Assume(),
						"v is a copy",
						"so is w",
						"and they carry one record")
					copyV, copyW, sameRecord := given[0], given[1], given[2]
					sameWindow := p.Have(
						"windows with disjoint records hold no common record, so v and w copy one window",
						"rem(v, N) = rem(w, N)",
						BySets(
							apart.At(p.TermAs[Nat]("rem(v, N)"), p.TermAs[Nat]("rem(w, N)")),
							decoded.At(v),
							decoded.At(w),
							sameRecord,
							copyV,
							copyW))
					window := p.TermAs[Nat]("rem(v, N)")
					sameVertex := p.Have(
						"a window holds a record at one vertex, so they copy one vertex",
						"div(v, N) = div(w, N)",
						By(
							windows.At(window),
							decoded.At(v),
							decoded.At(w),
							sameWindow,
							sameRecord,
							copyV,
							copyW,
							functions.InjectiveOnDef.At(U.Apply(window), p.TermAs[Fun[Nat, A]]("ρ(rem(v, N))"))))
					divided := p.Have(
						"each is the copy of its vertex in its window",
						"v = div(v, N) * N + rem(v, N) ∧ w = div(w, N) * N + rem(w, N)",
						By(decoded.At(v), decoded.At(w), copyV, copyW))
					p.Show(
						"so they are one copy",
						By(divided, sameWindow, sameVertex))
				}))
			carried := a.Have(
				"the copy of vertex u of window j carries the record ρ(j, u)",
				"∀j u:num. j < N ⇒ «record»(u * N + j) = ρ(j, u)",
				Derive(func(p *Argument) {
					j := p.FixAs[Nat]("j")
					u := p.FixAs[Nat]("u")
					below := p.Assume()
					p.Show(
						"its remainder and quotient are j and u (DivModMultAdd)",
						By(Normalized, below, nat_div_mod.DivModMultAdd.At(N, j, u)))
				}))
			listed := a.Have(
				"and the records they carry are the records of the windows",
				"image(«record», «copy»(N, U)) = «rows»",
				BySets(decoded, encoded, carried))
			listing := a.Have(
				"so the copies list the records of the windows one-to-one",
				"bijective_on(«copy»(N, U), «rows», «record»)",
				By(oneToOne, listed, functions.BijectiveOnDef))
			copyListed := a.Have(
				"the copies are the copies of the vertices of the windows below N",
				"«copy»(N, U) = {u * N + j | j:num, u:num | j ∈ {i:num | i < N} ∧ u ∈ U(j)}",
				BySets())
			finiteCopy := a.Have(
				"there are finitely many copies, each window being finite",
				"finite(«copy»(N, U))",
				By(
					copyListed,
					windows,
					num_segment.FiniteBelowStrict,
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. λu:num. u * N + j"),
						a.TermAs[Set[Nat]]("{i:num | i < N}"),
						U)))
			joined := a.Have(
				"the records balance, so a port map joins the copies along reversed sockets (ListedPortMap)",
				"∃σ:(prod(num, num) → prod(num, num)). "+
					"    port_map_on(«copy»(N, U), σ) ∧ sockets_joined(«copy»(N, U), σ, «record», κ)",
				By(finiteCopy, listing, balanced, At(ListedPortMap, copied, record, κ, rows)))
			a.Show(
				"the copies are finitely many, list the records one-to-one, and are joined",
				By(finiteCopy, listing, joined))
		}),
})}

// ListedWindowsDisk — N nonempty finite windows, each listing records of a knit one-to-one and no
// two a common record, copied apart, are a disk as the knit asks once their records balance with at
// most one root: vertex u of window j is copied as u·N + j, carrying the record ρ(j, u), and some
// port map joins the copies along reversed sockets, an assembly of the knit, which the knit makes a
// disk with one-to-one sockets. The copies list the records one-to-one, and a port map joins them
// (ListedWindowsPortMap); a copy names its window and its vertex as its remainder and quotient by N
// (DivModMultAdd), so the copies are nonempty and carry records of the knit, and they have at most
// one root as the records do (ListedCount).
var ListedWindowsDisk = listedWindowsDiskThm{family.Add(registry.ProofEntry{
	Name: "ListedWindowsDisk",
	Key:  "prop_f6bb64588aee49fc",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀N:num. " +
			"∀U:(num → set(num)). " +
			"∀ρ:(num → num → A).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"0 < N",
			"∀j:num. j < N ⇒ U(j) ≠ ∅ ∧ finite(U(j)) ∧ injective_on(U(j), ρ(j)) ∧ image(ρ(j), U(j)) ⊆ R",
			"∀j l:num. j < N ∧ l < N ∧ j ≠ l ⇒ disjoint(image(ρ(j), U(j)), image(ρ(l), U(l)))",
			"disk_balanced(«rows», κ, λa:A. 1)",
			"card({a:A | a ∈ «rows» ∧ t(a) = 1}) ≤ 1",
		},
		Conclusion: "∃σ:(prod(num, num) → prod(num, num)). " +
			"    port_map_on(«copy»(N, U), σ) ∧ " +
			"    sockets_joined(«copy»(N, U), σ, «record», κ) ∧ " +
			"    knit_disk(n, t, κ, «copy»(N, U), «record», σ)",
		Abbrev: Abbrev{
			{Name: "rows", Text: "⋃image(λj:num. image(ρ(j), U(j)), {j:num | j < N})"},
			{Name: "record", Text: "λv:num. ρ(rem(v, N), div(v, N))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			N *Expr[Nat],
			U *Arrow[Nat, Set[Nat]],
			ρ *Arrow2[Nat, Nat, A],
			knit, positive, windows, apart, balanced, fewRoots Fact,
		) {
			copied := a.TermAs[Set[Nat]]("«copy»(N, U)")
			record := a.TermAs[Fun[Nat, A]]("«record»")
			rows := a.TermAs[Set[A]]("«rows»")
			listedOnce := a.Have(
				"each window is finite and lists its records one-to-one",
				"∀j:num. j < N ⇒ finite(U(j)) ∧ injective_on(U(j), ρ(j))",
				By(windows))
			copies := a.Conjuncts(
				GroupPremises(positive, listedOnce, apart, balanced, At(ListedWindowsPortMap, N, U, ρ, κ)),
				"there are finitely many copies",
				"they list the records of the windows one-to-one",
				"and a port map joins them along reversed sockets")
			finiteCopy, listing, joins := copies[0], copies[1], copies[2]
			σ, joined := a.UnpackAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](joins, "σ")
			copyNonempty := a.Have(
				"there is a copy",
				"«copy»(N, U) ≠ ∅",
				Derive(func(p *Argument) {
					zero := p.TermAs[Nat]("0")
					_, inU := p.ObtainAs[Nat](
						"window 0 has a vertex u",
						"∃u:num. u ∈ U(0)",
						BySets(windows.At(zero), positive))
					copiedU := p.Have(
						"its copy u·N + 0 is a copy",
						"u * N + 0 ∈ «copy»(N, U)",
						BySets(positive, inU))
					p.Show(
						"so the copies are not empty",
						BySets(copiedU))
				}))
			onRecords := a.Have(
				"the copies carry records of the knit",
				"image(«record», «copy»(N, U)) ⊆ R",
				BySets(a.Unfolded(listing, functions.BijectiveOnDef), windows))
			oneRoot := a.Have(
				"the copies have at most one root, as the records do",
				"card({v:num | v ∈ «copy»(N, U) ∧ t(«record»(v)) = 1}) ≤ 1",
				ByArith(
					finiteCopy,
					listing,
					fewRoots,
					At(ListedCount, copied, record, rows, a.TermAs[Fun[A, Bool]]("λa:A. t(a) = 1"))))
			assembly := a.Have(
				"so they are an assembly of the knit",
				"knit_assembly(R, t, κ, «copy»(N, U), «record», σ)",
				Simp(Fwd(KnitAssemblyDef)),
				By(finiteCopy, copyNonempty, onRecords, joined, oneRoot))
			disk := a.Have(
				"which the knit makes a disk",
				"knit_disk(n, t, κ, «copy»(N, U), «record», σ)",
				By(GroupPremises(assembly, a.Unfolded(knit, DiskKnitDef).At(copied, record, σ))))
			a.Take(σ)
			a.Show(
				"σ serves",
				By(joined, disk))
		}),
})}
