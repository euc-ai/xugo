package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

// CompressionTrim — the trim at the last round: a gate and kits at the stage of round T give the
// disk records of the compression. Every slab's records are replaced by copies of weight ±1 or 0
// with their sockets beside a label, chosen for all slabs at once, a knit whose sockets are coded
// beside their reverses (TrimCopies); a copy has the exponent of its record and its charges, and
// its exponent as one more gate charge, of slope 1 and limit 0. The copies with the letters of
// their sockets and of their terminals are disk records (TrimRecords), the extended gate is
// bounded as the gate is, and the bundle of the copies is the kits' bundle sum (TrimBundle),
// which the stage holds near the product at the last quota N·B(z)·B(1).
var CompressionTrim = compressionTrimThm{family.Add(registry.ProofEntry{
	Name: "CompressionTrim",
	Key:  "prop_added8b06aa12ce8",
	Reading: "The stage is DiskStageDef's, here at the last round m = T. W is the width the " +
		"records and the socket letters are allowed and H the height: twice (K + 1) times the " +
		"last width, plus 3, fits W, the last cap fits 2^H, the last area fits 2^W and the gate's " +
		"1 + 4T charges fit H. The trimmed records keep the slabs' terminals s and have weights " +
		"±1 or 0; at most N·B(z)·B(1) of them are attached in a bundle, B(i) = diag_budget(T, i).",
	Build: family.Theorem(Statement{
		Binders: "∀α K T N D p z t W H:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀F:(num → (num → num) → int). " +
			"∀G:disk_gate. " +
			"∀Φ:(num → disk_slab_kit).",
		Hypotheses: []string{
			"0 < α",
			"2 ≤ T",
			"2 * ((K + 1) * «width»(T, t, T)) + 3 ≤ W",
			"«cap»(K, T, t, T) ≤ 2 ^ H",
			"«area»(T, p, T) ≤ 2 ^ W",
			"1 + 4 * T ≤ H",
			"disk_stage(α, K, T, N, D, p, z, t, I, s, F, T, G, Φ)",
		},
		Conclusion: "∃d':num. " +
			"∃r':(num → num). " +
			"∃e' g':(num → num → int). " +
			"∃u v c':(num → num → num → int). " +
			"∃l' h':(num → int). " +
			"    disk_records(W, H, d', I, s, r', e', g', u, v, c') ∧ " +
			"    (∀k:num. k < d' ⇒ |l'(k)| ≤ int_of_num(1) ∧ |h'(k)| ≤ int_of_num(D)) ∧ " +
			"    (∀J:set(num). ∀a:(num → num). ∀x:(num → num → num). ∀b:int. " +
			"        finite(J) ∧ " +
			"        image(a, J) ⊆ I ∧ " +
			"        nat_sum(J, λi:num. s(a(i))) ≤ N * diag_budget(T, z) ∧ " +
			"        (∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2) ∧ " +
			"        b ≤ int_of_num(0) ⇒ " +
			"        real_near(1, " +
			"            real_of_num(1) / &2 ^ (N * diag_budget(T, z) * diag_budget(T, 1)), " +
			"            real_zpow(real_of_num(2), b) * real_product(J, λi:num. real_of_int(F(a(i), x(i)))), " +
			"            disk_bundle(W, " +
			"                N * diag_budget(T, z) * diag_budget(T, 1), " +
			"                D, " +
			"                d', " +
			"                s, " +
			"                r', " +
			"                e', " +
			"                g', " +
			"                u, " +
			"                v, " +
			"                c', " +
			"                l', " +
			"                h', " +
			"                J, " +
			"                a, " +
			"                x, " +
			"                b)))",
	},
		func(
			arg *Argument,
			α, K, T, N, D, p, z, t, W, H *Expr[Nat],
			I *Expr[Set[Nat]],
			s *Arrow[Nat, Nat],
			F *Arrow2[Nat, Fun[Nat, Nat], Int],
			G *Expr[disk_knit.DiskGate],
			Φ *Arrow[Nat, disk_knit.DiskSlabKit],
			positive, rounds, fits, capFits, areaFits, dims, stage Fact,
		) {
			parts := arg.Conjuncts(
				arg.Unfolded(stage, DiskStageDef),
				"the gate has at most 4T coordinates",
				"it is bounded by D",
				"the kit of every slab is well",
				"and every bundle's bundle sum is near its product, within the budget")
			early, gate, wells, invariant := parts[0], parts[1], parts[2], parts[3]
			width := arg.TermAs[Nat]("«width»(T, t, T)")
			cap := arg.TermAs[Nat]("«cap»(K, T, t, T)")
			area := arg.TermAs[Nat]("«area»(T, p, T)")
			knits := arg.Have(
				"the records of every slab form a knit",
				"∀q:num. q ∈ I ⇒ disk_knit({j:num | j < Φ(q).size}, s(q), Φ(q).terminal, Φ(q).socket)",
				arg.ForEach(func(q *Expr[Nat]) Action {
					return By(
						wells.At(q),
						At(disk_knit.DiskSlabKitWellKnit, K, s.Apply(q), width, cap, area, Φ.Apply(q)))
				}))
			terminals := arg.Have(
				"every slab has a terminal, and its terminals fit the last area",
				"∀q:num. q ∈ I ⇒ 0 < s(q) ∧ s(q) ≤ «area»(T, p, T)",
				arg.ForEach(func(q *Expr[Nat]) Action {
					return By(
						wells.At(q),
						At(disk_knit.DiskSlabKitWellTerminals, K, s.Apply(q), width, cap, area, Φ.Apply(q)))
				}))
			bounded := arg.Have(
				"every record has a bit, a heat at most K, a weight within "+
					"its heat, and an exponent and charges within the last cap",
				Statement{
					Binders: "∀q j:num.",
					Hypotheses: []string{
						"q ∈ I",
						"j < Φ(q).size",
					},
					Conclusion: "Φ(q).bit(j) < 2 ∧ " +
						"Φ(q).heat(j) ≤ K ∧ " +
						"|Φ(q).weight(j)| ≤ int_of_num(2 ^ ((Φ(q).heat(j) + 1) * «width»(T, t, T))) ∧ " +
						"|Φ(q).exponent(j)| ≤ int_of_num(«cap»(K, T, t, T)) ∧ " +
						"(∀k:num. |Φ(q).charge(j, k)| ≤ int_of_num(«cap»(K, T, t, T)))",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					j := b.FixAs[Nat]("j")
					given := b.Conjuncts(
						b.Assume(),
						"q is a slab of the batch",
						"and j one of its records")
					b.Show(
						"the bounds of the record in the well kit of the slab",
						By(
							given[0],
							given[1],
							wells.At(q),
							At(disk_knit.DiskSlabKitWellBounds, K, s.Apply(q), width, cap, area, Φ.Apply(q), j)))
				}))
			perSlab := arg.Have(
				"every slab has copies of its records of weight ±1 or 0, a knit with coded sockets",
				Statement{
					Binders: "∀q:num.",
					Hypotheses: []string{
						"q ∈ I",
					},
					Conclusion: "∃m:num. " +
						"∃π:(num → num). " +
						"∃γ:(num → int). " +
						"∃ℓ:(num → num → num). " +
						"∃ν:(prod(prod(num, num), prod(num, num)) → num). " +
						"    «trimmed»(W, Φ(q).size, s(q), Φ(q).terminal, Φ(q).socket, Φ(q).weight, m, π, γ, ℓ, ν)",
				},
				Derive(func(b *Argument) {
					q := b.FixAs[Nat]("q")
					slabIn := b.Assume()
					heat := b.Have(
						"a record has heat at most K and a weight within its heat",
						Statement{
							Binders: "∀j:num.",
							Hypotheses: []string{
								"j < Φ(q).size",
							},
							Conclusion: "Φ(q).heat(j) ≤ K ∧ " +
								"|Φ(q).weight(j)| ≤ int_of_num(2 ^ ((Φ(q).heat(j) + 1) * «width»(T, t, T)))",
						},
						By(slabIn, bounded))
					counted := b.Have(
						"at most 2^((K + 1)·w) of its records have heat at most K",
						"card({j:num | j < Φ(q).size ∧ Φ(q).heat(j) ≤ K}) ≤ 2 ^ ((K + 1) * «width»(T, t, T))",
						By(
							slabIn,
							wells.At(q),
							At(disk_knit.DiskSlabKitWellCounted, K, s.Apply(q), width, cap, area, Φ.Apply(q))))
					b.Show(
						"the copies of the slab (TrimCopies)",
						By(
							fits,
							GroupPremises(slabIn, knits.At(q)),
							heat,
							counted,
							At(
								TrimCopies,
								K,
								width,
								W,
								b.TermAs[Nat]("Φ(q).size"),
								s.Apply(q),
								b.Term("Φ(q).terminal"),
								b.Term("Φ(q).heat"),
								b.Term("Φ(q).socket"),
								b.Term("Φ(q).weight"))))
				}))
			m, π, γ, ℓ, ν, slabs := arg.Obtain5As[
				Fun[Nat, Nat],
				Fun2[Nat, Nat, Nat],
				Fun2[Nat, Nat, Int],
				Fun3[Nat, Nat, Nat, Nat],
				Fun2[Nat, Prod[Prod[Nat, Nat], Prod[Nat, Nat]], Nat],
			](
				"choose the copies of every slab",
				"∃m:(num → num). "+
					"∃π:(num → num → num). "+
					"∃γ:(num → num → int). "+
					"∃ℓ:(num → num → num → num). "+
					"∃ν:(num → prod(prod(num, num), prod(num, num)) → num). "+
					"∀q:num. "+
					"    q ∈ I ⇒ "+
					"    «trimmed»(W, "+
					"        Φ(q).size, "+
					"        s(q), "+
					"        Φ(q).terminal, "+
					"        Φ(q).socket, "+
					"        Φ(q).weight, "+
					"        m(q), "+
					"        π(q), "+
					"        γ(q), "+
					"        ℓ(q), "+
					"        ν(q))",
				By(perSlab))
			height := arg.Have(
				"the height holds the gate with its appended coordinate, and is at least 9",
				"G.size + 1 ≤ H ∧ 9 ≤ H",
				ByArith(rounds, dims, early))
			started := arg.Have(
				"the last round is not round 0",
				"0 < T",
				ByArith(rounds))
			arg.Take(arg.TermAs[Nat]("G.size + 1"))
			arg.Take(m)
			arg.Take(arg.TermAs[Fun2[Nat, Nat, Int]]("λq:num. λj:num. Φ(q).exponent(π(q, j))"))
			arg.Take(γ)
			arg.Take(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("«socket letters»(Φ, π, ℓ, ν)"))
			arg.Take(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("«terminal letters»(Φ, π)"))
			arg.Take(arg.TermAs[Fun3[Nat, Nat, Nat, Int]]("«copy charges»(Φ, π, G.size)"))
			arg.Take(arg.TermAs[Fun[Nat, Int]]("disk_gate_append(G, int_of_num(1), int_of_num(0)).slope"))
			arg.Take(arg.TermAs[Fun[Nat, Int]]("disk_gate_append(G, int_of_num(1), int_of_num(0)).limit"))
			arg.Show(
				"the copies are disk records, their gate is bounded and their bundle is near the product",
				SplitConjAll(
					Case(
						"the copies with their letters are disk records (TrimRecords)",
						By(
							capFits,
							areaFits,
							height,
							terminals,
							bounded,
							slabs,
							At(
								TrimRecords,
								W,
								H,
								arg.TermAs[Nat]("«cap»(K, T, t, T)"),
								arg.TermAs[Nat]("«area»(T, p, T)"),
								I,
								s,
								arg.TermAs[Nat]("G.size"),
								Φ,
								m,
								π,
								γ,
								ℓ,
								ν))),
					Case(
						"the extended gate has slopes at most 1 and limits at most D in size",
						Derive(func(b *Argument) {
							k := b.FixAs[Nat]("k")
							within := b.Assume()
							b.Do(Simp(
								Fwd(disk_knit.DiskGateAppendDef),
								Fwd(disk_knit.DiskCoordinateAppendDef),
								disk_knit.DiskGateData.Parts))
							b.Cases(b.TermAs[Bool]("k < G.size"))
							b.When(
								"below G.size it is the gate",
								func(u *Argument, below Fact) {
									u.Show(
										"which is bounded",
										ByArith(below, GroupPremises(below, u.Unfolded(gate, disk_knit.DiskGateBoundedDef).At(k))))
								})
							b.Otherwise(
								"and the appended coordinate has slope 1 and limit 0",
								func(u *Argument, late Fact) {
									u.Show(
										"k is G.size",
										ByArith(late, within))
								})
						})),
					Case(
						"the bundle of the copies is near the product",
						Derive(func(b *Argument) {
							J := b.FixAs[Set[Nat]]("J")
							a := b.FixAs[Fun[Nat, Nat]]("a")
							x := b.FixAs[Fun2[Nat, Nat, Nat]]("x")
							exterior := b.FixAs[Int]("b")
							bundled := b.Assume()
							given := b.Conjuncts(
								bundled,
								"J is finite",
								"its occurrences read slabs of the batch",
								"exposing at most N·B(z) terminals",
								"at inputs that are bits",
								"and the exterior exponent is at most 0")
							finite, inside, inputs := given[0], given[1], given[3]
							summed := b.Conjuncts(
								GroupPremises(bundled, invariant.At(J, a, x, exterior)),
								"the kits' bundle sum is near the product",
								"and its accepted tuples are within the budget")
							near, budget := summed[0], summed[1]
							sum := b.Have(
								"the bundle of the copies is the kits' bundle sum (TrimBundle)",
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
									"«kit bundle»(s, G, Φ, J, a, x, b)",
								By(
									positive,
									started,
									terminals,
									knits,
									bounded,
									slabs,
									finite,
									inside,
									inputs,
									budget,
									At(TrimBundle, α, K, T, N, D, z, W, I, s, G, Φ, m, π, γ, ℓ, ν, J, a, x, exterior)))
							b.Show(
								"so the bundle is near the product within the last quota",
								By(near, sum, lastQuota(b, T)))
						}))))
		}),
})}
