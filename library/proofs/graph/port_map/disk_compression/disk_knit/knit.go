package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// KnitAssembly — in a knit, records placed on a finite nonempty set of vertices with balanced
// sockets and at most one root use no record twice, and exactly one port map joins their sockets.
// Balanced sockets are realized by a port map (SocketPortMap); the records on that port map are an
// assembly of the knit, which makes its sockets one-to-one on the darts; that pins the port map
// (SocketMatchUnique) and tells two vertices apart by the sockets at their ports 0 (SocketsApart).
var KnitAssembly = knitAssemblyThm{family.Add(registry.ProofEntry{
	Name: "KnitAssembly",
	Key:  "prop_f32083cb9d29cfab",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀V:set(num). " +
			"∀f:(num → A).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(V)",
			"V ≠ ∅",
			"image(f, V) ⊆ R",
			"∀k:prod(B, B). " +
				"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «socket»(d) = pair_swap(k)}) = " +
				"    card({d:prod(num, num) | d ∈ port_darts(V) ∧ «socket»(d) = k})",
			"card({v:num | v ∈ V ∧ t(f(v)) = 1}) ≤ 1",
		},
		Conclusion: "injective_on(V, f) ∧ " +
			"(∃!σ:(prod(num, num) → prod(num, num)). port_map_on(V, σ) ∧ sockets_joined(V, σ, f, κ))",
		Abbrev: Abbrev{
			{Name: "socket", Text: "λd:prod(num, num). κ(f(fst(d)), snd(d))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			V *Expr[Set[Nat]],
			f *Arrow[Nat, A],
			knit, finite, nonempty, records, balanced, rooted Fact,
		) {
			socket := a.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("«socket»")
			reverse := a.TermAs[Fun[Prod[B, B], Prod[B, B]]]("λk:prod(B, B). pair_swap(k)")
			σ, realized := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"the balanced sockets are realized by a port map σ",
				"∃σ:(prod(num, num) → prod(num, num)). port_map_on(V, σ) ∧ sockets_joined(V, σ, f, κ)",
				By(finite, balanced, pairs.PairSwapSwap, At(SocketPortMap, V, socket, reverse), SocketsJoinedDef))
			matched := a.Conjuncts(
				realized,
				"σ is a port map on V",
				"it joins the sockets")
			assembly := a.Have(
				"so the records on σ are an assembly of the knit",
				"knit_assembly(R, t, κ, V, f, σ)",
				By(finite, nonempty, records, matched[0], matched[1], rooted, KnitAssemblyDef))
			disk := a.Have(
				"which the knit makes a disk",
				"knit_disk(n, t, κ, V, f, σ)",
				By(a.Unfolded(knit, DiskKnitDef).At(V, f, σ), assembly))
			oneToOne := a.Have(
				"so its sockets are one-to-one on the darts",
				"injective_on(port_darts(V), «socket»)",
				By(disk, KnitDiskDef))
			distinct := a.Have(
				"no record is used twice: two vertices with one record carry one socket at port 0",
				"injective_on(V, f)",
				By(oneToOne, At(SocketsApart, κ, V, f)))
			unique := a.Have(
				"σ joins the sockets, and only σ does",
				"∃!σ:(prod(num, num) → prod(num, num)). port_map_on(V, σ) ∧ sockets_joined(V, σ, f, κ)",
				Derive(func(b *Argument) {
					b.Take(σ)
					only := b.Have(
						"a port map joining the sockets is σ, the sockets being one-to-one",
						"∀τ:(prod(num, num) → prod(num, num)). port_map_on(V, τ) ∧ sockets_joined(V, τ, f, κ) ⇒ τ = σ",
						Derive(func(c *Argument) {
							τ := c.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ")
							other := c.Conjuncts(
								c.Assume(),
								"τ is a port map on V",
								"it joins the sockets")
							c.Show(
								"the two port maps agree",
								By(
									At(SocketMatchUnique, V, socket, reverse, τ, σ),
									other[0],
									matched[0],
									oneToOne,
									c.Unfolded(other[1], SocketsJoinedDef),
									c.Unfolded(matched[1], SocketsJoinedDef)))
						}))
					b.Show(
						"so σ is the one port map joining the sockets",
						By(realized, only))
				}))
			a.Show(
				"both together",
				By(distinct, unique))
		}),
})}

// KnitNodup — in a knit, a multiplicity m on its finite set of records whose sockets balance,
// counted with multiplicity, and which has exactly one root uses no record twice. The multiplicity
// is the record count of a balanced assembly with one root (RecordCopiesBalanced), so the knit
// tells its vertices apart by their records (KnitAssembly), and the copies of one record are at
// most one.
var KnitNodup = knitNodupThm{family.Add(registry.ProofEntry{
	Name: "KnitNodup",
	Key:  "prop_f0f7f3378714195a",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀n:num. ∀t:(A → num). ∀κ:(A → num → prod(B, B)). ∀m:(A → num). ∀j:A.",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"disk_balanced(R, κ, m)",
			"Σ_{i∈{r:A | r ∈ R ∧ t(r) = 1}} m(i) = 1",
			"j ∈ R",
		},
		Conclusion: "m(j) ≤ 1",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			m *Arrow[A, Nat],
			j *Expr[A],
			knit, finite, balanced, rooted, inR Fact,
		) {
			V, f, assembled := a.Unpack2As[Set[Nat], Fun[Nat, A]](
				GroupPremises(finite, balanced, rooted, At(RecordCopiesBalanced, R, t, κ, m)), "V", "f")
			assembly := a.Conjuncts(
				assembled,
				"V is finite",
				"and not empty",
				"its vertices carry records of R",
				"each record has as many copies as m gives it",
				"its sockets balance at the darts",
				"and it has exactly one root")
			finiteV, nonempty, records, copies, balancedDarts, oneRoot :=
				assembly[0], assembly[1], assembly[2], assembly[3], assembly[4], assembly[5]
			atMostOne := a.Have(
				"in particular at most one root",
				"card({v:num | v ∈ V ∧ t(f(v)) = 1}) ≤ 1",
				ByArith(oneRoot))
			distinct := a.Have(
				"the knit tells the copies apart by their records",
				"injective_on(V, f)",
				By(knit, finiteV, nonempty, records, balancedDarts, atMostOne, At(KnitAssembly, R, n, t, κ, V, f)))
			fibre := a.TermAs[Set[Nat]]("{v:num | v ∈ V ∧ f(v) = j}")
			image := a.TermAs[Set[A]]("image(f, {v:num | v ∈ V ∧ f(v) = j})")
			onto := a.Have(
				"all the copies of j carry j",
				"image(f, {v:num | v ∈ V ∧ f(v) = j}) ⊆ {j}",
				BySets())
			apart := a.Have(
				"and f tells them apart",
				"injective_on({v:num | v ∈ V ∧ f(v) = j}, f)",
				By(distinct, functions.InjectiveOnDef))
			few := a.Have(
				"they are finitely many",
				"finite({v:num | v ∈ V ∧ f(v) = j})",
				By(finiteV, finite_set.FiniteRestrict.At(V, a.TermAs[Fun[Nat, Bool]]("λv:num. f(v) = j"))))
			a.Show(
				"so j has at most one copy",
				ByArith(
					copies.At(j),
					inR,
					onto,
					apart,
					few,
					cardinality.CardImageInj.At(f, fibre),
					finite_set.FiniteSing,
					cardinality.CardSubset.At(image, a.TermAs[Set[A]]("{j}")),
					cardinality.CardSing))
		}),
})}

// KnitCountHasRoot — in a knit, a balanced count of its finite set of records with at most one root
// that counts some record has exactly one root and counts each record at most once. Copies of the
// records, record a taken m(a) times (RecordCopies), balance and have at most one root, so a port
// map joins them (KnitAssembly) into an assembly of the knit, which has one root
// (KnitAssemblyHasRoot); balanced with one root, the count uses no record twice (KnitNodup).
var KnitCountHasRoot = knitCountHasRootThm{family.Add(registry.ProofEntry{
	Name: "KnitCountHasRoot",
	Key:  "prop_290220624cddfefe",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). ∀n:num. ∀t:(A → num). ∀κ:(A → num → prod(B, B)). ∀m:(A → num).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"disk_balanced(R, κ, m)",
			"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} m(a) ≤ 1",
			"∃a:A. a ∈ R ∧ 1 ≤ m(a)",
		},
		Conclusion: "Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} m(a) = 1 ∧ (∀a:A. a ∈ R ⇒ m(a) ≤ 1)",
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			n *Expr[Nat],
			t *Arrow[A, Nat],
			κ *Arrow2[A, Nat, Prod[B, B]],
			m *Arrow[A, Nat],
			knit, finiteR, balanced, fewRoots, counted Fact,
		) {
			sums := a.Unfolded(balanced, DiskBalancedDef)
			W, h, copied := a.Unpack2As[Set[Nat], Fun[Nat, A]](
				GroupPremises(finiteR, At(RecordCopies, R, m)), "W", "h")
			listedCopies := a.Conjuncts(
				copied,
				"W is finite",
				"its records are records of the knit",
				"and record a has m(a) copies")
			finiteW, onR, counts := listedCopies[0], listedCopies[1], listedCopies[2]
			copiesBalanced := a.Have(
				"the darts of the copies carry each socket as often as its reverse",
				"∀k:prod(B, B). "+
					"    card({d:prod(num, num) | d ∈ port_darts(W) ∧ κ(h(fst(d)), snd(d)) = pair_swap(k)}) = "+
					"    card({d:prod(num, num) | d ∈ port_darts(W) ∧ κ(h(fst(d)), snd(d)) = k})",
				Derive(func(p *Argument) {
					k := p.FixAs[Prod[B, B]]("k")
					p.Show(
						"counted record by record, as the counted records do",
						By(
							finiteW,
							onR,
							counts,
							sums.At(k),
							At(
								RecordDartCount,
								W,
								R,
								h,
								m,
								p.TermAs[Fun2[A, Nat, Bool]]("λa:A. λp:num. κ(a, p) = pair_swap(k)")),
							At(
								RecordDartCount,
								W,
								R,
								h,
								m,
								p.TermAs[Fun2[A, Nat, Bool]]("λa:A. λp:num. κ(a, p) = k"))))
				}))
			copiesRoots := a.Have(
				"the roots of the copies are the copies of the roots",
				"card({v:num | v ∈ W ∧ t(h(v)) = 1}) = Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} m(a)",
				By(
					finiteW,
					onR,
					counts,
					At(RecordVertexCount, W, R, h, m, a.TermAs[Fun[A, Bool]]("λa:A. t(a) = 1"))))
			copiesNonempty := a.Have(
				"W is not empty",
				"W ≠ ∅",
				Derive(func(p *Argument) {
					record, held := p.UnpackAs[A](counted, "a")
					fibre := p.TermAs[Set[Nat]]("{v:num | v ∈ W ∧ h(v) = a}")
					once := p.Have(
						"a has a copy",
						"1 ≤ card({v:num | v ∈ W ∧ h(v) = a})",
						ByArith(counts.At(record), held))
					inW := p.Have(
						"so some vertex of W carries a",
						"{v:num | v ∈ W ∧ h(v) = a} ≠ ∅",
						ByArith(
							finiteW,
							once,
							finite_set.FiniteRestrict.At(W, p.TermAs[Fun[Nat, Bool]]("λv:num. h(v) = a")),
							cardinality.CardEqZero.At(fibre)))
					p.Show(
						"and W has a vertex",
						BySets(inW))
				}))
			copiesFewRoots := a.Have(
				"the copies have at most one root",
				"card({v:num | v ∈ W ∧ t(h(v)) = 1}) ≤ 1",
				ByArith(copiesRoots, fewRoots))
			μ, copiesJoined := a.ObtainAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
				"in the knit a port map μ joins the copies along reversed sockets (KnitAssembly)",
				"∃μ:(prod(num, num) → prod(num, num)). port_map_on(W, μ) ∧ sockets_joined(W, μ, h, κ)",
				By(
					knit,
					finiteW,
					copiesNonempty,
					onR,
					copiesBalanced,
					copiesFewRoots,
					At(KnitAssembly, R, n, t, κ, W, h)))
			copiesAssembly := a.Have(
				"so the copies are an assembly of the knit",
				"knit_assembly(R, t, κ, W, h, μ)",
				Simp(Fwd(KnitAssemblyDef)),
				By(finiteW, copiesNonempty, onR, copiesJoined, copiesFewRoots))
			copiesRooted := a.Have(
				"which has exactly one root (KnitAssemblyHasRoot)",
				"card({v:num | v ∈ W ∧ t(h(v)) = 1}) = 1",
				By(knit, copiesAssembly, At(KnitAssemblyHasRoot, R, n, t, κ, W, h, μ)))
			oneRoot := a.Have(
				"so the count has one root",
				"Σ_{a∈{a:A | a ∈ R ∧ t(a) = 1}} m(a) = 1",
				ByArith(copiesRoots, copiesRooted))
			placedOnce := a.Have(
				"and, balanced with one root, takes no record twice",
				"∀a:A. a ∈ R ⇒ m(a) ≤ 1",
				Derive(func(p *Argument) {
					record := p.FixAs[A]("a")
					inR := p.Assume()
					p.Show(
						"balanced copies with one root use no record twice",
						By(knit, finiteR, balanced, oneRoot, inR, At(KnitNodup, R, n, t, κ, m, record)))
				}))
			a.Show(
				"the count has one root and takes each record at most once",
				By(oneRoot, placedOnce))
		}),
})}
