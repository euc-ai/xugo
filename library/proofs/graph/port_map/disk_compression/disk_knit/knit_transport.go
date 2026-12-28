package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// KnitTransport — a knit carried along a one-to-one map φ of records onto it, its sockets recoded
// by ψ, is a knit, and when the knit is finite φ carries its configurations one-to-one onto the old
// ones, provided ψ commutes with reversal on the sockets and is one-to-one on the sockets and
// their reverses. An assembly of the new records is one of the old through φ, since ψ reads a
// joined pair of sockets back as one; a set of new records balances its recoded sockets exactly
// when its image balances the old ones, a recoded socket being carried where its socket is and a
// pair that recodes no socket nowhere; and φ keeps roots and bits.
var KnitTransport = knitTransportThm{family.Add(registry.ProofEntry{
	Name: "KnitTransport",
	Key:  "prop_e0f6f173940e54a4",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(C). " +
			"∀Q:set(A). " +
			"∀n:num. " +
			"∀t β:(C → num). " +
			"∀κ:(C → num → prod(B, B)). " +
			"∀φ:(A → C). " +
			"∀ψ:(prod(B, B) → prod(D, D)).",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"bijective_on(Q, R, φ)",
			"∀j:C. ∀p:num. j ∈ R ∧ p < 4 ⇒ ψ(pair_swap(κ(j, p))) = pair_swap(ψ(κ(j, p)))",
			"injective_on(«sockets», ψ)",
		},
		Conclusion: "disk_knit(Q, n, λi:A. t(φ(i)), «recoded») ∧ " +
			"(finite(R) ⇒ " +
			"    ∀y:(num → num). " +
			"        bijective_on(disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y), " +
			"            disk_configurations(R, n, t, β, κ, y), " +
			"            λS:set(A). image(φ, S)))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "{κ(j, p) | j:C, p:num | j ∈ R ∧ p < 4} ∪ " +
				"{pair_swap(κ(j, p)) | j:C, p:num | j ∈ R ∧ p < 4}"},
			{Name: "recoded", Text: "λi:A. λp:num. ψ(κ(φ(i), p))"},
		},
	}, func(
		a *Argument,
		R *Expr[Set[C]],
		Q *Expr[Set[A]],
		n *Expr[Nat],
		t, β *Arrow[C, Nat],
		κ *Arrow2[C, Nat, Prod[B, B]],
		φ *Arrow[A, C],
		ψ *Arrow[Prod[B, B], Prod[D, D]],
		knit, onto, commutes, oneToOne Fact,
	) {
		sockets := a.TermAs[Set[Prod[B, B]]]("«sockets»")
		listing := a.Conjuncts(
			a.Unfolded(onto, functions.BijectiveOnDef),
			"φ is one-to-one on Q",
			"and carries Q onto R")
		apart, image := listing[0], listing[1]
		socketAt := a.Have(
			"a socket of a record of R and its reverse are sockets",
			"∀j:C. ∀p:num. j ∈ R ∧ p < 4 ⇒ κ(j, p) ∈ «sockets» ∧ pair_swap(κ(j, p)) ∈ «sockets»",
			BySets())
		tells := a.Have(
			"ψ tells the sockets apart",
			"∀k l:prod(B, B). k ∈ «sockets» ∧ l ∈ «sockets» ∧ ψ(k) = ψ(l) ⇒ k = l",
			By(oneToOne, functions.InjectiveOnDef.At(sockets, ψ)))
		swapped := a.Have(
			"the reverse of a socket is a socket, and ψ commutes with reversal on the sockets",
			"∀k:prod(B, B). k ∈ «sockets» ⇒ pair_swap(k) ∈ «sockets» ∧ ψ(pair_swap(k)) = pair_swap(ψ(k))",
			Derive(func(b *Argument) {
				b.FixAs[Prod[B, B]]("k")
				socket := b.Assume()
				b.Cases(b.TermAs[Bool]("∃j:C. ∃p:num. j ∈ R ∧ p < 4 ∧ k = κ(j, p)"))
				b.When(
					"k is the socket of a record of R at a port",
					func(c *Argument, isSocket Fact) {
						j, p, at := c.Unpack2(isSocket, "j", "p")
						c.Show(
							"its reverse is a socket, and ψ commutes with reversal there",
							By(at, socketAt.At(j, p), commutes.At(j, p)))
					})
				b.Otherwise(
					"k is the reverse of such a socket",
					func(c *Argument, notSocket Fact) {
						reverse := c.Have(
							"so k reverses the socket of a record of R at a port",
							"∃j:C. ∃p:num. j ∈ R ∧ p < 4 ∧ k = pair_swap(κ(j, p))",
							BySets(socket, notSocket))
						j, p, at := c.Unpack2(reverse, "j", "p")
						c.Show(
							"its reverse is that socket, and ψ commutes with reversal at it",
							By(
								at,
								socketAt.At(j, p),
								commutes.At(j, p),
								pairs.PairSwapSwap.At(c.TermAs[Prod[B, B]]("κ(j, p)")),
								pairs.PairSwapSwap.At(c.TermAs[Prod[D, D]]("ψ(κ(j, p))"))))
					})
			}))
		knitQ := a.Have(
			"the new records form a knit: an assembly of them is an assembly of R through φ",
			"disk_knit(Q, n, λi:A. t(φ(i)), «recoded»)",
			Simp(Fwd(DiskKnitDef)),
			Derive(func(b *Argument) {
				V := b.FixAs[Set[Nat]]("V")
				b.FixAs[Fun[Nat, A]]("f")
				σ := b.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
				given := b.Conjuncts(
					b.Unfolded(b.Assume(), KnitAssemblyDef),
					"V is finite",
					"and not empty",
					"its records are records of Q",
					"σ is a port map on V",
					"joining the recoded sockets",
					"with at most one root")
				finite, nonempty, inQ, portMap, joinedNew, fewRoots :=
					given[0], given[1], given[2], given[3], given[4], given[5]
				joinedAt := b.Unfolded(joinedNew, SocketsJoinedDef)
				inR := b.Have(
					"their images are records of R",
					"image(λv:num. φ(f(v)), V) ⊆ R",
					BySets(inQ, image))
				atDart := b.Have(
					"the old socket of an image at a dart and its reverse are sockets",
					Statement{
						Binders:    "∀d:prod(num, num).",
						Hypotheses: []string{"d ∈ port_darts(V)"},
						Conclusion: "κ(φ(f(fst(d))), snd(d)) ∈ «sockets» ∧ " +
							"pair_swap(κ(φ(f(fst(d))), snd(d))) ∈ «sockets» ∧ " +
							"ψ(pair_swap(κ(φ(f(fst(d))), snd(d)))) = pair_swap(ψ(κ(φ(f(fst(d))), snd(d))))",
					},
					Derive(func(c *Argument) {
						d := c.FixAs[Prod[Nat, Nat]]("d")
						dart := c.Assume()
						vertex := c.TermAs[Nat]("fst(d)")
						port := c.TermAs[Nat]("snd(d)")
						onVertex := c.Have(
							"the dart is a port of a vertex of V",
							"fst(d) ∈ V ∧ snd(d) < 4",
							By(Normalized, dart, port_map.PortDartAt.At(V, vertex, port), pairs.PairEta.At(d)))
						record := c.TermAs[C]("φ(f(fst(d)))")
						isRecord := c.Have(
							"whose image is a record of R",
							"φ(f(fst(d))) ∈ R",
							BySets(inR, onVertex))
						c.Show(
							"so its socket is a socket, reversed too, and ψ commutes with reversal there",
							By(isRecord, onVertex, socketAt.At(record, port), commutes.At(record, port)))
					}))
				joinedOld := b.Have(
					"σ joins the old sockets of the images",
					"sockets_joined(V, σ, λv:num. φ(f(v)), κ)",
					Simp(Fwd(SocketsJoinedDef)),
					Derive(func(c *Argument) {
						d := c.FixAs[Prod[Nat, Nat]]("d")
						dart := c.Assume()
						partner := c.TermAs[Prod[Nat, Nat]]("σ(d)")
						back := c.Have(
							"σ carries the dart to a dart of V",
							"σ(d) ∈ port_darts(V)",
							By(portMap, dart, port_map.PortMapOnDef.At(V, σ)))
						codes := c.Have(
							"the socket joined to d and the reverse of the socket at d recode alike",
							"ψ(κ(φ(f(fst(σ(d)))), snd(σ(d)))) = ψ(pair_swap(κ(φ(f(fst(d))), snd(d))))",
							By(dart, joinedAt.At(d), atDart.At(d)))
						c.Show(
							"both are sockets, which ψ tells apart",
							By(
								codes,
								back,
								dart,
								atDart.At(partner),
								atDart.At(d),
								tells.At(
									c.TermAs[Prod[B, B]]("κ(φ(f(fst(σ(d)))), snd(σ(d)))"),
									c.TermAs[Prod[B, B]]("pair_swap(κ(φ(f(fst(d))), snd(d)))"))))
					}))
				assembled := b.Have(
					"so the images form an assembly of R",
					"knit_assembly(R, t, κ, V, λv:num. φ(f(v)), σ)",
					Simp(Fwd(KnitAssemblyDef)),
					By(finite, nonempty, inR, portMap, joinedOld, fewRoots))
				disk := b.Conjuncts(
					b.Unfolded(
						b.Have(
							"which the knit makes its disk",
							"knit_disk(n, t, κ, V, λv:num. φ(f(v)), σ)",
							By(knit, assembled, DiskKnitDef.At(R, n, t, κ))),
						KnitDiskDef),
					"its old sockets are one-to-one on the darts",
					"and it is a panel with n terminals")
				oneToOneOld, panel := disk[0], disk[1]
				darts := b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
				oldSocket := b.TermAs[Fun[Prod[Nat, Nat], Prod[B, B]]]("λd:prod(num, num). κ(φ(f(fst(d))), snd(d))")
				recodedApart := b.Have(
					"the recoded sockets tell the darts apart",
					"injective_on(port_darts(V), λd:prod(num, num). ψ(κ(φ(f(fst(d))), snd(d))))",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[Prod[Nat, Nat]]("x")
						y := c.FixAs[Prod[Nat, Nat]]("y")
						same := c.Assume()
						agree := c.Have(
							"their old sockets agree, being sockets ψ tells apart",
							"κ(φ(f(fst(x))), snd(x)) = κ(φ(f(fst(y))), snd(y))",
							By(
								same,
								atDart.At(x),
								atDart.At(y),
								tells.At(
									c.TermAs[Prod[B, B]]("κ(φ(f(fst(x))), snd(x))"),
									c.TermAs[Prod[B, B]]("κ(φ(f(fst(y))), snd(y))"))))
						c.Show(
							"and the old sockets tell the darts apart",
							By(agree, same, oneToOneOld, functions.InjectiveOnDef.At(darts, oldSocket)))
					}))
				b.Show(
					"so the assembly of new records is a disk",
					Simp(Fwd(KnitDiskDef)),
					By(recodedApart, panel))
			}))
		balance := a.Have(
			"a set of new records balances its recoded sockets exactly when its image balances the old ones",
			Statement{
				Binders:    "∀S:set(A).",
				Hypotheses: []string{"S ⊆ Q"},
				Conclusion: "disk_balanced(S, «recoded», λj:A. 1) ⇔ disk_balanced(image(φ, S), κ, λj:C. 1)",
			},
			Derive(func(b *Argument) {
				S := b.FixAs[Set[A]]("S")
				inside := b.Assume()
				oneToOneS := b.Have(
					"φ is one-to-one on S",
					"injective_on(S, φ)",
					By(apart, inside, functions.InjectiveOnSubset.At(φ, S, Q)))
				reindexed := b.Have(
					"a count over the image of S is the count over S",
					"∀k:prod(B, B). "+
						"    Σ_{j∈image(φ, S)} 1 * card({p:num | p < 4 ∧ κ(j, p) = k}) = "+
						"    Σ_{i∈S} 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})",
					Derive(func(c *Argument) {
						c.FixAs[Prod[B, B]]("k")
						count := c.TermAs[Fun[C, Nat]]("λj:C. 1 * card({p:num | p < 4 ∧ κ(j, p) = k})")
						c.Show(
							"φ lists the image of S one-to-one",
							By(c.Simplified(
								GroupPremises(oneToOneS, nat_sum.Image.At(S, φ, count)),
								Fwd(functions.ComposeApply))))
					}))
				atRecord := b.Have(
					"a socket of a record of S, through φ, is a socket",
					"∀i:A. ∀p:num. i ∈ S ∧ p < 4 ⇒ κ(φ(i), p) ∈ «sockets»",
					Derive(func(c *Argument) {
						c.FixAs[A]("i")
						p := c.FixAs[Nat]("p")
						port := c.Assume()
						record := c.Have(
							"its image is a record of R",
							"φ(i) ∈ R",
							BySets(inside, image, port))
						c.Show(
							"so its socket is a socket",
							By(record, port, socketAt.At(c.TermAs[C]("φ(i)"), p)))
					}))
				counts := b.Have(
					"S carries the recoded form of a socket as often as it carries the socket",
					Statement{
						Binders:    "∀k:prod(B, B).",
						Hypotheses: []string{"k ∈ «sockets»"},
						Conclusion: "Σ_{i∈S} 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = ψ(k)}) = " +
							"Σ_{i∈S} 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[B, B]]("k")
						socket := c.Assume()
						termwise := c.Have(
							"a record of S carries the recoded form at the ports that carry k",
							Statement{
								Binders:    "∀i:A.",
								Hypotheses: []string{"i ∈ S"},
								Conclusion: "1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = ψ(k)}) = " +
									"1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})",
							},
							Derive(func(e *Argument) {
								e.FixAs[A]("i")
								inS := e.Assume()
								same := e.Have(
									"the ports are the same: ψ tells the sockets apart",
									"{p:num | p < 4 ∧ ψ(κ(φ(i), p)) = ψ(k)} = {p:num | p < 4 ∧ κ(φ(i), p) = k}",
									BySets(inS, socket, atRecord, tells))
								e.Show(
									"so they are as many",
									By(same))
							}))
						c.Show(
							"summed over the records of S",
							By(
								termwise,
								nat_sum.Congruence.At(
									S,
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = ψ(k)})"),
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})"))))
					}))
				nowhere := b.Have(
					"a pair that recodes no socket is carried at no port of S, nor is its reverse",
					Statement{
						Binders:    "∀h:prod(D, D).",
						Hypotheses: []string{"∀k:prod(B, B). k ∈ «sockets» ⇒ ψ(k) ≠ h"},
						Conclusion: "Σ_{i∈S} 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = pair_swap(h)}) = " +
							"Σ_{i∈S} 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = h})",
					},
					Derive(func(c *Argument) {
						h := c.FixAs[Prod[D, D]]("h")
						foreign := c.Assume()
						reversedForeign := c.Have(
							"no socket recodes to the reverse of h either",
							"∀k:prod(B, B). k ∈ «sockets» ⇒ ψ(k) ≠ pair_swap(h)",
							Derive(func(e *Argument) {
								k := e.FixAs[Prod[B, B]]("k")
								socket := e.Assume()
								e.Show(
									"or h would recode the reverse of k",
									By(
										socket,
										swapped.At(k),
										foreign.At(e.TermAs[Prod[B, B]]("pair_swap(k)")),
										pairs.PairSwapSwap.At(h),
										pairs.PairSwapSwap.At(e.TermAs[Prod[D, D]]("ψ(k)"))))
							}))
						termwise := c.Have(
							"no port of a record of S carries h or its reverse",
							Statement{
								Binders:    "∀i:A.",
								Hypotheses: []string{"i ∈ S"},
								Conclusion: "1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = pair_swap(h)}) = " +
									"1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = h})",
							},
							Derive(func(e *Argument) {
								e.FixAs[A]("i")
								inS := e.Assume()
								none := e.Have(
									"both sets of ports are empty",
									"{p:num | p < 4 ∧ ψ(κ(φ(i), p)) = pair_swap(h)} = ∅ ∧ {p:num | p < 4 ∧ ψ(κ(φ(i), p)) = h} = ∅",
									BySets(inS, atRecord, foreign, reversedForeign))
								e.Show(
									"so they are as many",
									By(none))
							}))
						c.Show(
							"summed over the records of S",
							By(
								termwise,
								nat_sum.Congruence.At(
									S,
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = pair_swap(h)})"),
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ ψ(κ(φ(i), p)) = h})"))))
					}))
				absent := b.Have(
					"a pair that is no socket is carried at no port of S, nor is its reverse",
					Statement{
						Binders:    "∀k:prod(B, B).",
						Hypotheses: []string{"k ∉ «sockets»"},
						Conclusion: "Σ_{i∈S} 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = pair_swap(k)}) = " +
							"Σ_{i∈S} 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[Prod[B, B]]("k")
						foreign := c.Assume()
						reversedForeign := c.Have(
							"its reverse is no socket either",
							"pair_swap(k) ∉ «sockets»",
							By(foreign, swapped.At(c.TermAs[Prod[B, B]]("pair_swap(k)")), pairs.PairSwapSwap.At(k)))
						termwise := c.Have(
							"no port of a record of S carries k or its reverse",
							Statement{
								Binders:    "∀i:A.",
								Hypotheses: []string{"i ∈ S"},
								Conclusion: "1 * card({p:num | p < 4 ∧ κ(φ(i), p) = pair_swap(k)}) = " +
									"1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})",
							},
							Derive(func(e *Argument) {
								e.FixAs[A]("i")
								inS := e.Assume()
								none := e.Have(
									"both sets of ports are empty",
									"{p:num | p < 4 ∧ κ(φ(i), p) = pair_swap(k)} = ∅ ∧ {p:num | p < 4 ∧ κ(φ(i), p) = k} = ∅",
									BySets(inS, atRecord, foreign, reversedForeign))
								e.Show(
									"so they are as many",
									By(none))
							}))
						c.Show(
							"summed over the records of S",
							By(
								termwise,
								nat_sum.Congruence.At(
									S,
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = pair_swap(k)})"),
									c.TermAs[Fun[A, Nat]]("λi:A. 1 * card({p:num | p < 4 ∧ κ(φ(i), p) = k})"))))
					}))
				b.Iff()
				b.Forward(
					"if the recoded sockets balance, the old sockets of the image balance",
					func(c *Argument, balancedNew Fact) {
						recodedCounts := c.Unfolded(balancedNew, DiskBalancedDef)
						c.Show(
							"at every pair of keys",
							Simp(Fwd(DiskBalancedDef), Fwd(reindexed)),
							Derive(func(e *Argument) {
								k := e.FixAs[Prod[B, B]]("k")
								e.Cases(e.TermAs[Bool]("k ∈ «sockets»"))
								e.When(
									"a socket and its reverse are carried as often as their recoded forms, which balance",
									func(g *Argument, socket Fact) {
										reversal := g.Conjuncts(
											GroupPremises(socket, swapped.At(k)),
											"the reverse of k is a socket",
											"and ψ commutes with reversal at k")
										reverseSocket, commutesAtK := reversal[0], reversal[1]
										atReverse := g.Simplified(
											GroupPremises(reverseSocket, counts.At(g.TermAs[Prod[B, B]]("pair_swap(k)"))),
											Fwd(commutesAtK))
										g.Show(
											"the counts of k and its reverse are those of ψ(k) and its reverse",
											By(GroupPremises(socket, counts.At(k)), atReverse, recodedCounts.At(g.TermAs[Prod[D, D]]("ψ(k)"))))
									})
								e.Otherwise(
									"a pair that is no socket is carried nowhere",
									func(g *Argument, foreign Fact) {
										g.Show(
											"either way round",
											By(foreign, absent.At(k)))
									})
							}))
					})
				b.Backward(
					"if the old sockets of the image balance, the recoded sockets balance",
					func(c *Argument, balancedOld Fact) {
						oldCounts := c.Simplified(balancedOld, Fwd(DiskBalancedDef), Fwd(reindexed))
						c.Show(
							"at every pair of codes",
							Simp(Fwd(DiskBalancedDef)),
							Derive(func(e *Argument) {
								h := e.FixAs[Prod[D, D]]("h")
								e.Cases(e.TermAs[Bool]("∃k:prod(B, B). k ∈ «sockets» ∧ ψ(k) = h"))
								e.When(
									"h recodes a socket k, and the reverse of h recodes the reverse of k",
									func(g *Argument, recodes Fact) {
										k, coded := g.UnpackAs[Prod[B, B]](recodes, "k")
										codes := g.Conjuncts(
											coded,
											"k is a socket",
											"recoded to h")
										socket, toH := codes[0], codes[1]
										reversal := g.Conjuncts(
											GroupPremises(socket, swapped.At(k)),
											"the reverse of k is a socket",
											"and ψ commutes with reversal at k")
										reverseSocket, commutesAtK := reversal[0], reversal[1]
										atReverse := g.Simplified(
											GroupPremises(reverseSocket, counts.At(g.TermAs[Prod[B, B]]("pair_swap(k)"))),
											Fwd(commutesAtK))
										g.Show(
											"so h and its reverse are carried as often as k and its reverse",
											Simp(Rev(toH)),
											By(GroupPremises(socket, counts.At(k)), atReverse, oldCounts.At(k)))
									})
								e.Otherwise(
									"a pair that recodes no socket is carried nowhere",
									func(g *Argument, foreign Fact) {
										g.Show(
											"either way round",
											By(foreign, nowhere.At(h)))
									})
							}))
					})
			}))
		a.Show(
			"the knit, and when it is finite its configurations at every input",
			SplitConj(
				Case(
					"the new records form a knit",
					By(knitQ)),
				Case(
					"φ carries the configurations of the new records one-to-one onto the old ones",
					Derive(func(b *Argument) {
						finiteR := b.Assume()
						finiteQ := b.Have(
							"Q is finite with R",
							"finite(Q)",
							By(Normalized, finiteR, image, apart, finite_set.FiniteImageInjEq.At(φ, Q)))
						b.FixAs[Fun[Nat, Nat]]("y")
						roots := b.Have(
							"a set of new records and its image have as many roots",
							"∀S:set(A). S ⊆ Q ⇒ card({j:C | j ∈ image(φ, S) ∧ t(j) = 1}) = card({i:A | i ∈ S ∧ t(φ(i)) = 1})",
							Derive(func(c *Argument) {
								c.FixAs[Set[A]]("S")
								inside := c.Assume()
								rootsOf := c.TermAs[Set[A]]("{i:A | i ∈ S ∧ t(φ(i)) = 1}")
								rooted := c.Have(
									"φ carries the roots of S onto the roots of its image",
									"image(φ, {i:A | i ∈ S ∧ t(φ(i)) = 1}) = {j:C | j ∈ image(φ, S) ∧ t(j) = 1}",
									BySets())
								within := c.Have(
									"the roots of S are new records",
									"{i:A | i ∈ S ∧ t(φ(i)) = 1} ⊆ Q",
									BySets(inside))
								c.Show(
									"φ is one-to-one on the finitely many roots of S",
									By(
										rooted,
										within,
										finiteQ,
										apart,
										finite_set.FiniteSubset.At(rootsOf, Q),
										functions.InjectiveOnSubset.At(φ, rootsOf, Q),
										cardinality.CardImageInj.At(φ, rootsOf)))
							}))
						transfer := b.Have(
							"a set of new records is a configuration exactly when its image is one",
							Statement{
								Binders:    "∀S:set(A).",
								Hypotheses: []string{"S ⊆ Q"},
								Conclusion: "S ∈ disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y) ⇔ " +
									"image(φ, S) ∈ disk_configurations(R, n, t, β, κ, y)",
							},
							Derive(func(c *Argument) {
								S := c.FixAs[Set[A]]("S")
								inside := c.Assume()
								records := c.Have(
									"its image is a set of records of R",
									"image(φ, S) ⊆ R",
									BySets(inside, image))
								bits := c.Have(
									"the terminals of S show the bits of the input exactly when those of its image do",
									"(∀i:A. ∀z:num. i ∈ S ∧ z < n ∧ t(φ(i)) = z + 1 ⇒ β(φ(i)) = y(z)) ⇔ "+
										"(∀j:C. ∀z:num. j ∈ image(φ, S) ∧ z < n ∧ t(j) = z + 1 ⇒ β(j) = y(z))",
									BySets())
								c.Show(
									"the balance, the roots and the bits are read through φ",
									By(inside, records, balance.At(S), roots.At(S), bits))
							}))
						upper := b.TermAs[Set[Set[A]]](
							"disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y)")
						lower := b.TermAs[Set[Set[C]]]("disk_configurations(R, n, t, β, κ, y)")
						images := b.TermAs[Fun[Set[A], Set[C]]]("λS:set(A). image(φ, S)")
						imagesApart := b.Have(
							"φ tells configurations of the new records apart by their images",
							"injective_on(disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y), "+
								"    λS:set(A). image(φ, S))",
							Simp(Fwd(functions.InjectiveOnDef)),
							Derive(func(c *Argument) {
								c.FixAs[Set[A]]("S")
								c.FixAs[Set[A]]("T")
								same := c.Assume()
								c.Show(
									"both lie in Q, where φ is one-to-one",
									BySets(same, apart, functions.InjectiveOnDef.At(Q, φ)))
							}))
						everyOld := b.Have(
							"every old configuration is the image of a configuration of the new records",
							"image(λS:set(A). image(φ, S), "+
								"    disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y)) = "+
								"disk_configurations(R, n, t, β, κ, y)",
							Simp(Fwd(set_basic.Extension)),
							Derive(func(c *Argument) {
								c.FixAs[Set[C]]("T")
								c.Iff()
								c.Forward(
									"the image of a configuration of the new records is a configuration",
									func(e *Argument, isImage Fact) {
										S, at := e.UnpackAs[Set[A]](
											e.Have(
												"T is the image of a configuration S",
												"∃S:set(A). "+
													"    S ∈ disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y) ∧ T = image(φ, S)",
												BySets(isImage)),
											"S")
										within := e.Have(
											"S is a set of new records",
											"S ⊆ Q",
											BySets(at))
										e.Show(
											"so its image is a configuration",
											By(at, within, transfer.At(S)))
									})
								c.Backward(
									"an old configuration is the image of its preimage, a configuration of the new records",
									func(e *Argument, isOld Fact) {
										preimage := e.TermAs[Set[A]]("{i:A | i ∈ Q ∧ φ(i) ∈ T}")
										within := e.Have(
											"the preimage is a set of new records",
											"{i:A | i ∈ Q ∧ φ(i) ∈ T} ⊆ Q",
											BySets())
										carried := e.Have(
											"whose image is T, a set of records of R",
											"image(φ, {i:A | i ∈ Q ∧ φ(i) ∈ T}) = T",
											BySets(isOld, image))
										configuration := e.Have(
											"so the preimage is a configuration",
											"{i:A | i ∈ Q ∧ φ(i) ∈ T} ∈ disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y)",
											By(isOld, within, carried, transfer.At(preimage)))
										imaged := e.Have(
											"so T is the image of a configuration of the new records",
											"∃S:set(A). "+
												"    S ∈ disk_configurations(Q, n, λi:A. t(φ(i)), λi:A. β(φ(i)), «recoded», y) ∧ T = image(φ, S)",
											Derive(func(g *Argument) {
												g.Take(preimage)
												g.Show(
													"its preimage",
													By(configuration, carried))
											}))
										e.Show(
											"and T lies among the images",
											BySets(imaged))
									})
							}))
						b.Show(
							"so φ lists the old configurations by the new ones",
							By(imagesApart, everyOld, functions.BijectiveOnDef.At(upper, lower, images)))
					}))))
	}),
})}
