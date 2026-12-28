package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_bundle_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TrimBundle — the bundle of the trimmed records is the kits' bundle sum: at the last round let
// the records of every slab of the batch form a knit with bits, replace them by the copies of
// TrimCopies with the letters of their coded sockets and of their terminals, and append to the
// gate a coordinate of slope 1 and limit 0 at which a copy is charged its exponent. Then the disk
// bundle of the copies at the budget N·B(z)·B(1) is the bundle sum of the kits at the gate. The
// bundle is the bundle sum over the tuples of configurations of copies that the extended gate
// accepts (BundleConfigurations), their sizes and exponents being bounded by TrimTupleBudget;
// these are the tuples the gate accepts (DiskAcceptedTuplesAppend), their exponent being at most
// 0 already; and the sum over them regroups along the projection onto the records
// (BundleDeckWeights), the copies above a configuration weighing together the product of its
// weights (CopyWeight).
var TrimBundle = trimBundleThm{family.Add(registry.ProofEntry{
	Name: "TrimBundle",
	Key:  "prop_40b5f9fa5ee106d8",
	Reading: "The slabs q ∈ I, their kits Φ(q) and the gate G are those of the stage of round T; m, " +
		"π, γ, ℓ, ν are the copies of TrimCopies at every slab, and the gate of the copies is G with one " +
		"more coordinate, of slope 1 and limit 0. J, a, x, b are a bundle. The copy j of the slab q has " +
		"the exponent Φ(q).exponent(π(q, j)), the weight γ(q, j), the socket letters «socket letters», " +
		"the terminal letters «terminal letters» and the charges «copy charges». B(i) = diag_budget(T, i).",
	Build: family.Theorem(Statement{
		Binders: "∀α K T N D z W:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀G:disk_gate. " +
			"∀Φ:(num → disk_slab_kit). " +
			"∀m:(num → num). " +
			"∀π:(num → num → num). " +
			"∀γ:(num → num → int). " +
			"∀ℓ:(num → num → num → num). " +
			"∀ν:(num → prod(prod(num, num), prod(num, num)) → num). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int.",
		Hypotheses: []string{
			"0 < α",
			"0 < T",
			"∀q:num. q ∈ I ⇒ 0 < s(q)",
			"∀q:num. q ∈ I ⇒ disk_knit({j:num | j < Φ(q).size}, s(q), Φ(q).terminal, Φ(q).socket)",
			"∀q j:num. q ∈ I ∧ j < Φ(q).size ⇒ Φ(q).bit(j) < 2",
			"∀q:num. " +
				"    q ∈ I ⇒ " +
				"    «trimmed»(W, " +
				"        Φ(q).size, " +
				"        s(q), " +
				"        Φ(q).terminal, " +
				"        Φ(q).socket, " +
				"        Φ(q).weight, " +
				"        m(q), " +
				"        π(q), " +
				"        γ(q), " +
				"        ℓ(q), " +
				"        ν(q))",
			"finite(J)",
			"image(a, J) ⊆ I",
			"∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2",
			"∀C:(num → set(num)). " +
				"    C ∈ «kit accepted»(s, G, Φ, J, a, x, b) ⇒ " +
				"    Σ_{i∈J} Σ_{j∈C(i)} «q»(α, K) ^ Φ(a(i)).heat(j) ≤ «quota»(α, T, N, z, T) ∧ " +
				"    (0 < T ⇒ -int_of_num(D) ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(j))",
		},
		Conclusion: "disk_bundle(W, " +
			"    N * diag_budget(T, z) * diag_budget(T, 1), " +
			"    D, " +
			"    G.size + 1, " +
			"    s, " +
			"    m, " +
			"    λq:num. λj:num. Φ(q).exponent(π(q, j)), " +
			"    γ, " +
			"    «socket letters»(Φ, π, ℓ, ν), " +
			"    «terminal letters»(Φ, π), " +
			"    «copy charges»(Φ, π, G.size), " +
			"    disk_gate_append(G, int_of_num(1), int_of_num(0)).slope, " +
			"    disk_gate_append(G, int_of_num(1), int_of_num(0)).limit, " +
			"    J, " +
			"    a, " +
			"    x, " +
			"    b) = " +
			"«kit bundle»(s, G, Φ, J, a, x, b)",
		Abbrev: Abbrev{
			{Name: "copy configurations", Text: "λi:num. " +
				"    disk_configurations({j:num | j < m(a(i))}, " +
				"        s(a(i)), " +
				"        λj:num. Φ(a(i)).terminal(π(a(i), j)), " +
				"        λj:num. Φ(a(i)).bit(π(a(i), j)), " +
				"        «socket»(Φ(a(i)).socket, π(a(i)), ℓ(a(i))), " +
				"        x(i))"},
			{Name: "accepted copies", Text: "disk_accepted_tuples(J, " +
				"    «copy configurations», " +
				"    λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j)), " +
				"    λi:num. λj:num. Φ(a(i)).charge(π(a(i), j)), " +
				"    G, " +
				"    b)"},
			{Name: "extended", Text: "disk_accepted_tuples(J, " +
				"    «copy configurations», " +
				"    λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j)), " +
				"    λi:num. λj:num. «copy charges»(Φ, π, G.size, a(i), j), " +
				"    disk_gate_append(G, int_of_num(1), int_of_num(0)), " +
				"    b)"},
		},
	},
		func(
			arg *Argument,
			α, K, T, N, D, z, W *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			G *Expr[disk_knit.DiskGate],
			Φ *Arrow[Nat, disk_knit.DiskSlabKit],
			m *Arrow[Nat, Nat],
			π *Arrow2[Nat, Nat, Nat],
			γ *Arrow2[Nat, Nat, Int],
			ℓ *Expr[Fun3[Nat, Nat, Nat, Nat]],
			ν *Arrow2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat],
			J *Expr[Set[Nat]],
			a *Arrow[Nat, Nat],
			x *Arrow2[Nat, Nat, Nat],
			b *Expr[Int],
			positive, started, terminal, knits, bitsBelow, slabs, finite, inside, inputs, budget Fact,
		) {
			occurs := arg.Have(
				"every occurrence reads a slab of the batch",
				"∀i:num. i ∈ J ⇒ a(i) ∈ I",
				BySets(inside))
			// The slab an occurrence reads, and what TrimCopies gives there.
			slabOf := func(p *Argument, i *Expr[Nat], occurrence Fact) Fact {
				return p.Have(
					"the occurrence reads a slab of the batch",
					"a(i) ∈ I",
					By(occurs.At(i), occurrence))
			}
			knitsBelow := arg.Have(
				"at an occurrence the records form a knit",
				"∀i:num. i ∈ J ⇒ disk_knit({j:num | j < Φ(a(i)).size}, s(a(i)), Φ(a(i)).terminal, Φ(a(i)).socket)",
				By(occurs, knits))
			terminals := arg.Have(
				"and the slab has a terminal",
				"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
				By(occurs, terminal))
			knitsAbove := arg.Have(
				"the copies form a knit with the terminal labels of their records",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "disk_knit({j:num | j < m(a(i))}, " +
						"    s(a(i)), " +
						"    λj:num. Φ(a(i)).terminal(π(a(i), j)), " +
						"    «socket»(Φ(a(i)).socket, π(a(i)), ℓ(a(i))))",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					slabIn := slabOf(p, i, p.Assume())
					p.Show(
						"the knit of the copies",
						By(GroupPremises(slabIn, slabs.At(a.Apply(i)))))
				}))
			recordsOver := arg.Have(
				"the copies are finitely many and lie over the records",
				Statement{
					Binders: "∀i:num.",
					Hypotheses: []string{
						"i ∈ J",
					},
					Conclusion: "finite({j:num | j < m(a(i))}) ∧ " +
						"image(π(a(i)), {j:num | j < m(a(i))}) ⊆ {j:num | j < Φ(a(i)).size}",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					slabIn := slabOf(p, i, p.Assume())
					slab := slabCopies(p, slabIn, slabs.At(a.Apply(i)))
					p.Show(
						"each copy lies over a record",
						BySets(slab.over, num_segment.FiniteBelowStrict.At(m.Apply(a.Apply(i)))))
				}))
			bits := arg.Have(
				"a copy has the bit of its record",
				"∀i j:num. i ∈ J ∧ j < m(a(i)) ⇒ Φ(a(i)).bit(π(a(i), j)) < 2",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					j := p.FixAs[Nat]("j")
					given := p.Conjuncts(
						p.Assume(),
						"i is an occurrence",
						"j is a copy of its slab")
					occurrence, below := given[0], given[1]
					slabIn := slabOf(p, i, occurrence)
					slab := slabCopies(p, slabIn, slabs.At(a.Apply(i)))
					lying := p.Conjuncts(
						GroupPremises(below, slab.over.At(j)),
						"the copy lies over a record",
						"and weighs at most 1")
					p.Show(
						"the bit of the record",
						By(GroupPremises(slabIn, lying[0], bitsBelow.At(a.Apply(i), π.Apply(a.Apply(i), j)))))
				}))
			oneToOne := arg.Have(
				"the sockets of the copies are coded one-to-one beside their reverses",
				"∀i:num. i ∈ J ⇒ injective_on(«sockets»(Φ(a(i)).socket, π(a(i)), ℓ(a(i)), m(a(i))), ν(a(i)))",
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					slabIn := slabOf(p, i, p.Assume())
					p.Show(
						"the code of the slab",
						By(GroupPremises(slabIn, slabs.At(a.Apply(i)))))
				}))
			coded := arg.Have(
				"by codes below 2^W",
				Statement{
					Binders: "∀i:num. ∀k:prod(prod(num, num), prod(num, num)).",
					Hypotheses: []string{
						"i ∈ J",
						"k ∈ «sockets»(Φ(a(i)).socket, π(a(i)), ℓ(a(i)), m(a(i)))",
					},
					Conclusion: "ν(a(i), k) < 2 ^ W",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					k := p.FixAs[Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]("k")
					given := p.Conjuncts(
						p.Assume(),
						"i is an occurrence",
						"k is a socket of a copy or its reverse")
					occurrence, socket := given[0], given[1]
					slab := slabCopies(p, slabOf(p, i, occurrence), slabs.At(a.Apply(i)))
					p.Show(
						"the code of a socket of the slab",
						By(GroupPremises(socket, slab.coded.At(k))))
				}))
			longer := arg.Have(
				"the extended gate has one more coordinate",
				"disk_gate_append(G, int_of_num(1), int_of_num(0)).size = G.size + 1",
				Simp(Fwd(disk_knit.DiskGateAppendDef), disk_knit.DiskGateData.Parts),
				ByArith())
			appended := arg.Have(
				"appending the exponent as a coordinate of slope 1 and limit 0 adds one test, on the exponent",
				"«extended» = "+
					"{C:num → set(num) | "+
					"    C ∈ «accepted copies» ∧ "+
					"    b * int_of_num(1) + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(π(a(i), j)) ≤ int_of_num(0)}",
				Cite(
					disk_knit.DiskAcceptedTuplesAppend,
					J,
					arg.Term("«copy configurations»"),
					arg.Term("λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j))"),
					arg.Term("λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j))"),
					arg.Term("λi:num. λj:num. Φ(a(i)).charge(π(a(i), j))"),
					G,
					arg.TermAs[Int]("int_of_num(1)"),
					arg.TermAs[Int]("int_of_num(0)"),
					b))
			sameTuples := arg.Have(
				"which every tuple the gate accepts passes, its exponent being at most 0 already",
				"«extended» = «accepted copies»",
				appended.Rw(),
				Simp(Fwd(set_basic.Extension)),
				Derive(func(p *Argument) {
					p.FixAs[Fun[Nat, Set[Nat]]]("C")
					p.Iff()
					p.Forward(
						"a tuple passing both tests passes the gate",
						func(q *Argument, both Fact) {
							q.Show(
								"the first test",
								By(both))
						})
					p.Backward(
						"a tuple the gate accepts has an exponent at most 0",
						func(q *Argument, accepted Fact) {
							exponent := q.Have(
								"its exponent with the exterior one is at most 0",
								"b + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(π(a(i), j)) ≤ int_of_num(0)",
								BySets(accepted))
							q.Show(
								"so it passes the appended test too, b · 1 being b",
								ByArith(accepted, exponent))
						})
				}))
			gated := arg.Have(
				"a tuple the extended gate accepts takes at most "+
					"N·B(z)·B(1) copies, and its exponent lies in [−D, 0]",
				Statement{
					Binders: "∀C:(num → set(num)).",
					Hypotheses: []string{
						"C ∈ «extended»",
					},
					Conclusion: "Σ_{i∈J} card(C(i)) ≤ N * diag_budget(T, z) * diag_budget(T, 1) ∧ " +
						"-int_of_num(D) ≤ b + Σ_{i∈J} Σ_{j∈C(i)} Φ(a(i)).exponent(π(a(i), j))",
				},
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[Nat]]]("C")
					passes := p.Assume()
					full := p.Have(
						"the gate accepts C",
						"C ∈ «accepted copies»",
						By(Normalized, sameTuples, passes))
					p.Show(
						"the budget of C (TrimTupleBudget)",
						By(
							GroupPremises(
								positive,
								started,
								knits,
								slabs,
								finite,
								inside,
								budget,
								full,
								At(TrimTupleBudget, α, K, T, N, D, z, W, I, s, G, Φ, m, π, γ, ℓ, ν, J, a, x, b, C))))
				}))
			bundle := arg.Have(
				"the bundle of the copies is the bundle sum over the tuples the extended gate accepts",
				"disk_bundle(W, "+
					"    N * diag_budget(T, z) * diag_budget(T, 1), "+
					"    D, "+
					"    G.size + 1, "+
					"    s, "+
					"    m, "+
					"    λq:num. λj:num. Φ(q).exponent(π(q, j)), "+
					"    γ, "+
					"    «socket letters»(Φ, π, ℓ, ν), "+
					"    «terminal letters»(Φ, π), "+
					"    «copy charges»(Φ, π, G.size), "+
					"    disk_gate_append(G, int_of_num(1), int_of_num(0)).slope, "+
					"    disk_gate_append(G, int_of_num(1), int_of_num(0)).limit, "+
					"    J, "+
					"    a, "+
					"    x, "+
					"    b) = "+
					"disk_bundle_sum(J, "+
					"    «copy configurations», "+
					"    λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j)), "+
					"    λi:num. λS:set(num). Π_{j∈S} γ(a(i), j), "+
					"    λi:num. λj:num. «copy charges»(Φ, π, G.size, a(i), j), "+
					"    disk_gate_append(G, int_of_num(1), int_of_num(0)), "+
					"    b)",
				By(
					longer,
					finite,
					knitsAbove,
					terminals,
					bits,
					inputs,
					oneToOne,
					coded,
					gated,
					At(
						disk_knit.BundleConfigurations,
						W,
						arg.TermAs[Nat]("N * diag_budget(T, z) * diag_budget(T, 1)"),
						D,
						s,
						m,
						arg.Term("λq:num. λj:num. Φ(q).exponent(π(q, j))"),
						γ,
						arg.Term("«copy charges»(Φ, π, G.size)"),
						arg.Term("disk_gate_append(G, int_of_num(1), int_of_num(0))"),
						J,
						a,
						x,
						arg.Term("λq:num. λj:num. Φ(q).terminal(π(q, j))"),
						arg.Term("λq:num. λj:num. Φ(q).bit(π(q, j))"),
						b,
						arg.Term("λq:num. «socket»(Φ(q).socket, π(q), ℓ(q))"),
						ν)))
			weights := arg.Have(
				"the copies above a configuration of records weigh together the product of its weights",
				Statement{
					Binders: "∀i:num. ∀U:set(num).",
					Hypotheses: []string{
						"i ∈ J",
						"U ∈ «kit configurations»(s(a(i)), Φ(a(i)), x(i))",
					},
					Conclusion: "Π_{q∈U} Φ(a(i)).weight(q) = " +
						"Σ_{S∈disk_lifts({j:num | j < m(a(i))}, π(a(i)), «socket»(Φ(a(i)).socket, π(a(i)), ℓ(a(i))), U)} Π_{j∈S} γ(a(i), j)",
				},
				Derive(func(p *Argument) {
					i := p.FixAs[Nat]("i")
					U := p.FixAs[Set[Nat]]("U")
					given := p.Conjuncts(
						p.Assume(),
						"i is an occurrence",
						"U is a configuration of records there")
					occurrence, configuration := given[0], given[1]
					slabIn := slabOf(p, i, occurrence)
					slab := slabCopies(p, slabIn, slabs.At(a.Apply(i)))
					configured := p.Conjuncts(
						p.Simplified(configuration, Fwd(disk_knit.DiskConfigurationsDef)),
						"U takes records of the slab",
						"its sockets balance",
						"it has one root",
						"and its terminals expose the input")
					within, balanced, oneRoot := configured[0], configured[1], configured[2]
					records := p.TermAs[Set[Nat]]("{j:num | j < Φ(a(i)).size}")
					copies := p.TermAs[Set[Nat]]("{j:num | j < m(a(i))}")
					finiteT := p.Have(
						"U is finite",
						"finite(U)",
						By(
							within,
							num_segment.FiniteBelowStrict.At(p.TermAs[Nat]("Φ(a(i)).size")),
							finite_set.FiniteSubset.At(U, records)))
					zero := p.Have(
						"a copy of a record with four distinct sockets carries the label 0",
						Statement{
							Binders: "∀j p:num.",
							Hypotheses: []string{
								"j ∈ {j:num | j < m(a(i))}",
								"p < 4",
								"injective_on({q:num | q < 4}, Φ(a(i)).socket(π(a(i), j)))",
							},
							Conclusion: "ℓ(a(i), j, p) = 0",
						},
						By(slab.plain))
					fibres := p.Have(
						"the weights of the copies over a record of U add up to its weight",
						Statement{
							Binders: "∀q:num.",
							Hypotheses: []string{
								"q ∈ U",
							},
							Conclusion: "Σ_{j∈{j:num | j ∈ {j:num | j < m(a(i))} ∧ π(a(i), j) = q}} γ(a(i), j) = " +
								"Φ(a(i)).weight(q)",
						},
						Derive(func(u *Argument) {
							q := u.FixAs[Nat]("q")
							taken := u.Assume()
							record := u.Have(
								"q is a record of the slab",
								"q < Φ(a(i)).size",
								BySets(within, taken))
							spelled := u.Have(
								"the copies over q, read at the numbers below m",
								"{j:num | j ∈ {j:num | j < m(a(i))} ∧ π(a(i), j) = q} = {j:num | j < m(a(i)) ∧ π(a(i), j) = q}",
								BySets())
							u.Show(
								"the weights of the copies over q",
								By(spelled, GroupPremises(record, slab.weights.At(q))))
						}))
					p.Show(
						"the weight of U through its copies (CopyWeight)",
						By(
							GroupPremises(slabIn, knits.At(a.Apply(i))),
							num_segment.FiniteBelowStrict.At(m.Apply(a.Apply(i))),
							zero,
							finiteT,
							within,
							balanced,
							oneRoot,
							fibres,
							At(
								CopyWeight,
								records,
								p.TermAs[Nat]("s(a(i))"),
								p.Term("Φ(a(i)).terminal"),
								p.Term("Φ(a(i)).socket"),
								copies,
								p.TermAs[Fun[Nat, Nat]]("π(a(i))"),
								p.TermAs[Fun2[Nat, Nat, Nat]]("ℓ(a(i))"),
								p.TermAs[Fun2[Nat, Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]]]](
									"«socket»(Φ(a(i)).socket, π(a(i)), ℓ(a(i)))"),
								p.TermAs[Fun[Nat, Int]]("γ(a(i))"),
								p.Term("Φ(a(i)).weight"),
								U)))
				}))
			regroup := arg.Have(
				"the bundle sum over the tuples of configurations of copies "+
					"regroups over the tuples of configurations of records",
				"disk_bundle_sum(J, "+
					"    «copy configurations», "+
					"    λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j)), "+
					"    λi:num. λS:set(num). Π_{j∈S} γ(a(i), j), "+
					"    λi:num. λj:num. Φ(a(i)).charge(π(a(i), j)), "+
					"    G, "+
					"    b) = "+
					"«kit bundle»(s, G, Φ, J, a, x, b)",
				By(
					finite,
					knitsBelow,
					recordsOver,
					weights,
					At(
						disk_bundle_round.BundleDeckWeights,
						J,
						arg.Term("λi:num. s(a(i))"),
						arg.Term("λi:num. {j:num | j < Φ(a(i)).size}"),
						arg.Term("λi:num. Φ(a(i)).terminal"),
						arg.Term("λi:num. Φ(a(i)).bit"),
						arg.Term("λi:num. Φ(a(i)).socket"),
						arg.Term("λi:num. Φ(a(i)).exponent"),
						arg.Term("λi:num. Φ(a(i)).charge"),
						arg.Term("λi:num. {j:num | j < m(a(i))}"),
						arg.Term("λi:num. π(a(i))"),
						arg.Term("λi:num. ℓ(a(i))"),
						arg.Term("λi:num. λj:num. Φ(a(i)).exponent(π(a(i), j))"),
						arg.Term("λi:num. γ(a(i))"),
						arg.Term("λi:num. λj:num. Φ(a(i)).charge(π(a(i), j))"),
						x,
						arg.Term("λi:num. λT:set(num). Π_{q∈T} Φ(a(i)).weight(q)"),
						G,
						b)))
			arg.Show(
				"the extended gate's bundle sum is the gate's, which regroups over the kits",
				By(bundle, sameTuples, regroup, disk_knit.DiskBundleSumDef))
		}),
})}
