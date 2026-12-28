package initial_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PatchKnitSound — the dart knit of a disk patch is a knit. Its records lie over vertices of a disk
// patch U whose terminals are the ports 0 of the vertices T(i); a record carries a state at each
// port and is socketed at port p by the dart over it, the mate of that dart and the state, and its
// terminal label is i + 1 exactly when it lies over T(i). In an assembly of records whose darts
// carry reversed sockets, the vertices the records lie over follow the pairing of U, and at most
// one lies over T(0), so the assembly is a copy of U (PatchKnitCopy): its sockets are distinct,
// its terminals are the copies of the T(i), and it is a disk patch as U is (PortDiskIsomorphic).
var PatchKnitSound = patchKnitSoundThm{family.Add(registry.ProofEntry{
	Name: "PatchKnitSound",
	Key:  "prop_2fff69f4957969a2",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀T:(num → num). " +
			"∀R:set(A). " +
			"∀ρ:(A → num). " +
			"∀φ:(A → num → C). " +
			"∀t:(A → num).",
		Hypotheses: []string{
			"port_patch(U, τ, n, λi:num. (T(i), 0))",
			"port_disk(U, τ, n, λi:num. (T(i), 0))",
			"image(ρ, R) ⊆ U",
			"∀a:A. ∀i:num. a ∈ R ⇒ (t(a) = i + 1 ⇔ i < n ∧ ρ(a) = T(i))",
		},
		Conclusion: "disk_knit(R, n, t, «dart sockets»)",
		Abbrev: Abbrev{
			// Read by the proof alone, over an assembly (V, f).
			{Name: "copies", Text: "λi:num. (inverse_on(V, λv:num. ρ(f(v)), T(i)), 0)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Nat]],
		τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		n *Expr[Nat],
		T *Arrow[Nat, Nat],
		R *Expr[Set[A]],
		ρ *Arrow[A, Nat],
		φ *Arrow2[A, Nat, C],
		t *Arrow[A, Nat],
		patch, disk, lying, labels Fact,
	) {
		base := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"τ is a port map on U",
			"U is connected",
			"there is a terminal",
			"the terminals are distinct",
			"and open")
		terminalVertices := a.Have(
			"each T(i) is a vertex of U",
			"∀i:num. i < n ⇒ T(i) ∈ U",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				inRange := q.Assume()
				q.Show(
					"(T(i), 0) is an open dart of U, at the vertex T(i)",
					By(
						Normalized,
						inRange,
						base[4],
						pairs.Fst,
						At(
							port_map.PortBoundaryOpenStub,
							U,
							τ,
							n,
							i,
							q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (T(i), 0)"))))
			}))
		assemblies := a.Have(
			"an assembly of the records has distinct sockets "+
				"and is a disk patch on the copies of the terminals",
			Statement{
				Binders: "∀V:set(num). ∀f:(num → A). ∀μ:(prod(num, num) → prod(num, num)).",
				Hypotheses: []string{
					"knit_assembly(R, t, «dart sockets», V, f, μ)",
				},
				Conclusion: "knit_disk(n, t, «dart sockets», V, f, μ)",
			},
			Derive(func(b *Argument) {
				V := b.FixAs[Set[Nat]]("V")
				f := b.FixAs[Fun[Nat, A]]("f")
				μ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("μ")
				assembled := b.Assume()
				portMap := b.Have(
					"μ is a port map on V",
					"port_map_on(V, μ)",
					By(assembled, disk_knit.KnitAssemblyDef))
				records := b.Have(
					"its records lie in R",
					"image(f, V) ⊆ R",
					By(assembled, disk_knit.KnitAssemblyDef))
				π := b.TermAs[Fun[Nat, Nat]]("λv:num. ρ(f(v))")
				iso := b.Have(
					"the assembly is a copy of U (PatchKnitCopy)",
					"port_isomorphism(V, μ, U, τ, λv:num. ρ(f(v)))",
					By(patch, lying, labels, assembled, At(PatchKnitCopy, U, τ, n, T, R, ρ, φ, t, V, f, μ)))
				copy := b.Conjuncts(
					b.Unfolded(iso, port_map.PortIsomorphismDef),
					"the vertices of V lie over the vertices of U, one-to-one and onto",
					"following its pairing")
				lies := b.Conjuncts(
					b.Unfolded(copy[0], functions.BijectiveOnDef),
					"the vertices of V lie over distinct vertices of U",
					"and over all of them")
				oneToOne, onto := lies[0], lies[1]
				b.Show(
					"being a copy of U, it has distinct sockets and is a disk patch",
					Unfold(disk_knit.KnitDiskDef),
					SplitConj(
						Case(
							"its sockets are distinct, the vertex and the port of a dart being the first key",
							Derive(func(q *Argument) {
								q.Do(Simp(Fwd(functions.InjectiveOnDef)))
								x := q.FixAs[Prod[Nat, Nat]]("x")
								y := q.FixAs[Prod[Nat, Nat]]("y")
								same := q.Assume()
								pair := func(text string) *Expr[Prod[Nat, Nat]] { return q.TermAs[Prod[Nat, Nat]](text) }
								key := func(text string) *Expr[Prod[Prod[Nat, Nat], C]] {
									return q.TermAs[Prod[Prod[Nat, Nat], C]](
										text)
								}
								q.Show(
									"two darts with one socket lie over one dart of U, so are one",
									By(
										oneToOne,
										same,
										pairs.PairEq.At(
											key("((ρ(f(fst(x))), snd(x)), φ(f(fst(x)), snd(x)))"),
											key("(τ((ρ(f(fst(x))), snd(x))), φ(f(fst(x)), snd(x)))"),
											key("((ρ(f(fst(y))), snd(y)), φ(f(fst(y)), snd(y)))"),
											key("(τ((ρ(f(fst(y))), snd(y))), φ(f(fst(y)), snd(y)))")),
										pairs.PairEq.At(
											pair("(ρ(f(fst(x))), snd(x))"),
											q.TermAs[C]("φ(f(fst(x)), snd(x))"),
											pair("(ρ(f(fst(y))), snd(y))"),
											q.TermAs[C]("φ(f(fst(y)), snd(y))")),
										pairs.PairEq.At(
											q.TermAs[Nat]("ρ(f(fst(x)))"),
											q.TermAs[Nat]("snd(x)"),
											q.TermAs[Nat]("ρ(f(fst(y)))"),
											q.TermAs[Nat]("snd(y)")),
										functions.InjectiveOnDef.At(V, π),
										port_map.PortDartMember.At(V, x),
										port_map.PortDartMember.At(V, y),
										pairs.PairEta.At(x),
										pairs.PairEta.At(y)))
							})),
						Case(
							"its terminals are the copies of the T(i), and it is a disk patch",
							Unfold(panel_certificate.PortPanelDef),
							Derive(func(q *Argument) {
								copies := q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«copies»")
								q.Take(copies)
								inverse := q.Have(
									"the copy of T(i) is the vertex of V over it",
									Statement{
										Binders: "∀i:num.",
										Hypotheses: []string{
											"i < n",
										},
										Conclusion: "inverse_on(V, λv:num. ρ(f(v)), T(i)) ∈ V ∧ " +
											"ρ(f(inverse_on(V, λv:num. ρ(f(v)), T(i)))) = T(i)",
									},
									Derive(func(r *Argument) {
										i := r.FixAs[Nat]("i")
										inRange := r.Assume()
										r.Show(
											"T(i) is a value of π",
											By(
												terminalVertices.At(i),
												inRange,
												onto,
												functions.InverseOnIn.At(V, π, T.Apply(i)),
												functions.InverseOnRight.At(V, π, T.Apply(i))))
									}))
								copyAt := func(r *Argument) *Expr[Nat] {
									return r.TermAs[Nat]("inverse_on(V, λv:num. ρ(f(v)), T(i))")
								}
								labelled := q.Have(
									"the copy of T(i) carries terminal i at its port 0",
									"∀i:num. i < n ⇒ fst(«copies»(i)) ∈ V ∧ t(f(fst(«copies»(i)))) = i + 1 ∧ snd(«copies»(i)) = 0",
									Derive(func(r *Argument) {
										i := r.FixAs[Nat]("i")
										inRange := r.Assume()
										record := r.Have(
											"its record lies in R",
											"f(inverse_on(V, λv:num. ρ(f(v)), T(i))) ∈ R",
											BySets(inverse.At(i), inRange, records))
										r.Show(
											"its record lies over T(i)",
											By(
												labels.At(r.TermAs[A]("f(inverse_on(V, λv:num. ρ(f(v)), T(i)))"), i),
												inverse.At(i),
												inRange,
												record,
												pairs.Fst.At(copyAt(r), r.TermAs[Nat]("0")),
												pairs.Snd.At(copyAt(r), r.TermAs[Nat]("0"))))
									}))
								covered := q.Have(
									"a vertex with a terminal label is the copy of its terminal",
									"∀v:num. v ∈ V ∧ t(f(v)) ≠ 0 ⇒ ∃i:num. i < n ∧ «copies»(i) = (v, 0)",
									Derive(func(r *Argument) {
										v := r.FixAs[Nat]("v")
										given := r.Assume()
										r.Take(r.TermAs[Nat]("t(f(v)) - 1"))
										facts := r.Have(
											"its record lies in R and carries terminal t(f(v)) − 1",
											"f(v) ∈ R ∧ t(f(v)) = t(f(v)) - 1 + 1",
											SplitConj(
												Case(
													"the record lies in R",
													BySets(records, given)),
												Case(
													"and its label is not 0",
													ByArith(given))))
										r.Show(
											"v is the vertex of V over that terminal",
											By(
												labels.At(r.TermAs[A]("f(v)"), r.TermAs[Nat]("t(f(v)) - 1")),
												oneToOne,
												facts,
												given,
												functions.InverseOnLeft.At(V, π, v)))
									}))
								correspond := q.Have(
									"the copies lie over the terminals of U",
									"∀i:num. i < n ⇒ fst(«copies»(i)) ∈ V ∧ port_dart_map(λv:num. ρ(f(v)), «copies»(i)) = (T(i), 0)",
									Derive(func(r *Argument) {
										i := r.FixAs[Nat]("i")
										inRange := r.Assume()
										r.Show(
											"read off the copy",
											By(
												inverse.At(i),
												inRange,
												port_map.PortDartMapDef,
												pairs.Fst.At(copyAt(r), r.TermAs[Nat]("0")),
												pairs.Snd.At(copyAt(r), r.TermAs[Nat]("0"))))
									}))
								marked := q.Have(
									"so the copies mark the terminals of the assembly",
									"port_marked(V, n, λv:num. t(f(v)), «copies»)",
									By(labelled, covered, panel_certificate.PortMarkedDef))
								q.Show(
									"and the copy of the disk patch U is one",
									By(
										marked,
										GroupPremises(
											patch,
											disk,
											portMap,
											iso,
											correspond,
											At(
												port_map.PortDiskIsomorphic,
												U,
												V,
												τ,
												μ,
												π,
												n,
												q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (T(i), 0)"),
												copies))))
							}))))
			}))
		a.Show(
			"so the dart knit is a knit",
			By(assemblies, disk_knit.DiskKnitDef))
	}),
})}
