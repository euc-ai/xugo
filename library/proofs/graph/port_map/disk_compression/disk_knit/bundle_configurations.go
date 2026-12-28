package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// BundleConfigurations — for a knit of every slab an occurrence reads, with its letters, and a
// gate G whose accepted tuples of configurations take at most M records and an exponent of at
// least −D, the disk bundle at the gate's coordinates is the bundle sum over the accepted tuples
// of configurations, one for each occurrence: two to the exterior exponent plus the exponents of
// their records times the product of their weights. The tuples of indicators of the configurations
// are exactly the attached rows (ConfigurationAttached, AttachedTuple), distinct tuples have
// distinct indicators, and on the indicators of a tuple the record sums and products are those of
// its sets (ConfigurationRows).
var BundleConfigurations = bundleConfigurationsThm{family.Add(registry.ProofEntry{
	Name: "BundleConfigurations",
	Key:  "prop_f205a47ba01a342d",
	Build: family.Theorem(Statement{
		Binders: "∀W M D:num. " +
			"∀s r:(num → num). " +
			"∀e g:(num → num → int). " +
			"∀c:(num → num → num → int). " +
			"∀G:disk_gate. " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x t β:(num → num → num). " +
			"∀b:int. " +
			"∀κ:(num → num → num → prod(B, B)). " +
			"∀ν:(num → prod(B, B) → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. i ∈ J ⇒ disk_knit({j:num | j < r(a(i))}, s(a(i)), t(a(i)), κ(a(i)))",
			"∀i:num. i ∈ J ⇒ 0 < s(a(i))",
			"∀i j:num. i ∈ J ∧ j < r(a(i)) ⇒ β(a(i), j) < 2",
			"∀i k:num. i ∈ J ∧ k < s(a(i)) ⇒ x(i, k) < 2",
			"∀i:num. i ∈ J ⇒ injective_on(«sockets»(a(i)), ν(a(i)))",
			"∀i:num. ∀k:prod(B, B). i ∈ J ∧ k ∈ «sockets»(a(i)) ⇒ ν(a(i), k) < 2 ^ W",
			"∀C:(num → set(num)). C ∈ «accepted» ⇒ Σ_{i∈J} card(C(i)) ≤ M ∧ -int_of_num(D) ≤ b + «exponent»(C)",
		},
		Conclusion: "disk_bundle(W, " +
			"    M, " +
			"    D, " +
			"    G.size, " +
			"    s, " +
			"    r, " +
			"    e, " +
			"    g, " +
			"    «socket letters», " +
			"    «terminal letters», " +
			"    c, " +
			"    G.slope, " +
			"    G.limit, " +
			"    J, " +
			"    a, " +
			"    x, " +
			"    b) = " +
			"disk_bundle_sum(J, " +
			"    «configuration», " +
			"    λi:num. λj:num. e(a(i), j), " +
			"    λi:num. λS:set(num). Π_{j∈S} g(a(i), j), " +
			"    λi:num. λj:num. λk:num. c(a(i), j, k), " +
			"    G, " +
			"    b)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λq:num. " +
				"    {κ(q, j, p) | j:num, p:num | j < r(q) ∧ p < 4} ∪ " +
				"    {pair_swap(κ(q, j, p)) | j:num, p:num | j < r(q) ∧ p < 4}"},
			{Name: "socket letters", Text: "λq:num. λj:num. λℓ:num. socket_letter(κ(q), ν(q), j, ℓ)"},
			{Name: "terminal letters", Text: "λq:num. λj:num. λk:num. terminal_letter(t(q), β(q), j, k)"},
			{Name: "configuration", Text: "λi:num. " +
				"    disk_configurations({j:num | j < r(a(i))}, s(a(i)), t(a(i)), β(a(i)), κ(a(i)), x(i))"},
			{Name: "exponent", Text: "λC:(num → set(num)). Σ_{i∈J} Σ_{j∈C(i)} e(a(i), j)"},
			{Name: "accepted", Text: "disk_accepted_tuples(J, " +
				"    «configuration», " +
				"    λi:num. λj:num. e(a(i), j), " +
				"    λi:num. λj:num. λk:num. c(a(i), j, k), " +
				"    G, " +
				"    b)"},
			// Read by the proof alone: the rows the disk bundle sums over, their indicators and values.
			{Name: "rows", Text: "{m:num → num → num | " +
				"    disk_attached(W, M, s, r, «socket letters», «terminal letters», J, a, x, m) ∧ " +
				"    -int_of_num(D) ≤ b + disk_record_sum(J, a, r, m, e) ∧ " +
				"    b + disk_record_sum(J, a, r, m, e) ≤ int_of_num(0) ∧ " +
				"    (∀k:num. " +
				"        k < G.size ⇒ " +
				"        b * G.slope(k) + disk_record_sum(J, a, r, m, λi:num. λj:num. c(i, j, k)) ≤ G.limit(k))}"},
			{Name: "indicators", Text: "λC:(num → set(num)). λi:num. λj:num. bit_value(j ∈ C(i))"},
			{Name: "value", Text: "λm:(num → num → num). " +
				"    real_zpow(real_of_num(2), b + disk_record_sum(J, a, r, m, e)) * " +
				"    real_of_int(Π_{i∈J} Π_{j<r(a(i))} g(a(i), j) ^ m(i, j))"},
		},
	},
		func(
			arg *Argument,
			W, M, D *Expr[Nat],
			s, r *Arrow[Nat, Nat],
			e, g *Arrow2[Nat, Nat, Int],
			c *Expr[Fun3[Nat, Nat, Nat, Int]],
			G *Expr[DiskGate],
			J *Expr[Set[Nat]],
			a *Arrow[Nat, Nat],
			x, t, β *Arrow2[Nat, Nat, Nat],
			b *Expr[Int],
			κ *Expr[Fun3[Nat, Nat, Nat, Prod[B, B]]],
			ν *Arrow2[Nat, Prod[B, B], Nat],
			finite, knits, positive, bits, inputs, oneToOne, coded, gated Fact,
		) {
			accepted := arg.TermAs[Set[Fun[Nat, Set[Nat]]]]("«accepted»")
			none := arg.TermAs[Fun[Nat, Set[Nat]]]("λi:num. ∅")
			configurations := arg.TermAs[Fun[Nat, Set[Set[Nat]]]]("«configuration»")
			indicators := arg.TermAs[Fun[Fun[Nat, Set[Nat]], Fun2[Nat, Nat, Nat]]]("«indicators»")
			value := arg.TermAs[Fun[Fun2[Nat, Nat, Nat], Real]]("«value»")
			// What a tuple of configurations reads as its rows of indicators.
			sums := func(p *Argument, C *Expr[Fun[Nat, Set[Nat]]], taken Fact) []Fact {
				inside := p.Have(
					"each set takes records of its slab",
					"∀i:num. i ∈ J ⇒ C(i) ⊆ {j:num | j < r(a(i))}",
					Derive(func(q *Argument) {
						i := q.FixAs[Nat]("i")
						occurs := q.Assume()
						q.Show(
							"the set of an occurrence is a configuration of its slab",
							BySets(GroupPremises(
								taken, occurs, indexed_functions.IndexedFunctionsCoordinate.At(J, none, configurations, i, C))))
					}))
				return p.Conjuncts(
					GroupPremises(inside, At(ConfigurationRows, J, r, a, C)),
					"the record sums of its rows are those of its sets",
					"so are their products of powers",
					"and the rows add up to the sizes of the sets")
			}
			// The gate charges of the rows of indicators are those of the sets, charge by charge.
			gateCharges := func(p *Argument, C *Expr[Fun[Nat, Set[Nat]]], rows []Fact) Fact {
				return p.Have(
					"the gate charges of the indicators are those of the sets",
					"∀k:num. "+
						"    disk_record_sum(J, a, r, «indicators»(C), λi:num. λj:num. c(i, j, k)) = "+
						"    Σ_{i∈J} Σ_{j∈C(i)} c(a(i), j, k)",
					Derive(func(q *Argument) {
						q.FixAs[Nat]("k")
						q.Show(
							"the indicator sum of the charge k",
							By(rows[0].At(q.TermAs[Fun2[Nat, Nat, Int]]("λi:num. λj:num. c(i, j, k)"))))
					}))
			}
			onAccepted := arg.Have(
				"the indicators of an accepted tuple are rows of the bundle, of the tuple's value",
				Statement{
					Binders: "∀C:(num → set(num)).",
					Hypotheses: []string{
						"C ∈ «accepted»",
					},
					Conclusion: "«indicators»(C) ∈ «rows» ∧ " +
						"«value»(«indicators»(C)) = " +
						"real_zpow(&2, b + «exponent»(C)) * real_of_int(Π_{i∈J} Π_{j∈C(i)} g(a(i), j))",
				},
				Derive(func(p *Argument) {
					C := p.FixAs[Fun[Nat, Set[Nat]]]("C")
					taken := p.Assume()
					tuple := p.Conjuncts(
						p.Unfolded(taken, DiskAcceptedTuplesDef),
						"C is a tuple of configurations",
						"its charges pass the gate",
						"and its exponent is at most 0")
					passes := p.Unfolded(tuple[1], DiskGatePassesDef)
					bounds := p.Conjuncts(
						GroupPremises(taken, gated.At(C)),
						"it takes at most M records",
						"and its exponent is at least −D")
					rows := sums(p, C, tuple[0])
					attached := p.Have(
						"its indicators are attached",
						"disk_attached(W, M, s, r, «socket letters», «terminal letters», J, a, x, «indicators»(C))",
						By(
							finite,
							knits,
							positive,
							bits,
							inputs,
							oneToOne,
							coded,
							tuple[0],
							bounds[0],
							At(ConfigurationAttached, W, M, s, r, J, a, x, t, β, κ, ν, C)))
					charges := gateCharges(p, C, rows)
					exponent := rows[0].At(e)
					weights := rows[1].At(g)
					p.Show(
						"the record sums of the indicators are those of the sets",
						SplitConj(
							Case(
								"its indicators are attached within the window and pass the gate",
								By(attached, bounds[1], tuple[2], passes, exponent, charges)),
							Case(
								"and have its value",
								By(exponent, weights))))
				}))
			fromRows := arg.Have(
				"every row of the bundle is the indicators of an accepted tuple",
				"∀m:(num → num → num). m ∈ «rows» ⇒ ∃C:(num → set(num)). C ∈ «accepted» ∧ m = «indicators»(C)",
				Derive(func(p *Argument) {
					m := p.FixAs[Fun2[Nat, Nat, Nat]]("m")
					row := p.Conjuncts(
						p.Assume(),
						"m is attached",
						"its exponent is at least −D",
						"and at most 0",
						"and its charges pass the gate")
					C, tuple := p.UnpackAs[Fun[Nat, Set[Nat]]](
						GroupPremises(
							knits,
							positive,
							bits,
							inputs,
							oneToOne,
							coded,
							row[0],
							At(AttachedTuple, W, M, s, r, J, a, x, t, β, κ, ν, m)),
						"C")
					parts := p.Conjuncts(
						tuple,
						"C is a tuple of configurations",
						"whose indicators are m")
					rows := sums(p, C, parts[0])
					p.Take(C)
					charges := gateCharges(p, C, rows)
					exponent := rows[0].At(e)
					p.Show(
						"C passes the gate, its charges and exponent being those of m",
						Simp(Fwd(DiskAcceptedTuplesDef), Fwd(DiskGatePassesDef)),
						By(parts[0], parts[1], row[2], row[3], exponent, charges))
				}))
			image := arg.Have(
				"the rows of the bundle are the indicators of the accepted tuples",
				"«rows» = image(«indicators», «accepted»)",
				Derive(func(p *Argument) {
					p.Do(Simp(Fwd(set_basic.Extension)))
					m := p.FixAs[Fun2[Nat, Nat, Nat]]("m")
					p.Iff()
					p.Forward(
						"a row of the bundle is the indicators of an accepted tuple",
						func(q *Argument, row Fact) {
							q.Show(
								"take the tuple it indicates",
								By(GroupPremises(row, fromRows.At(m)), set_basic.InImage.At(indicators, accepted, m)))
						})
					p.Backward(
						"the indicators of an accepted tuple are a row of the bundle",
						func(q *Argument, indicated Fact) {
							C, tuple := q.UnpackAs[Fun[Nat, Set[Nat]]](
								q.Simplified(indicated, Fwd(set_basic.InImage)),
								"C")
							parts := q.Conjuncts(
								tuple,
								"m is the indicators of C",
								"and C is accepted")
							q.Show(
								"which are a row of the bundle",
								By(parts[0], GroupPremises(parts[1], onAccepted.At(C))))
						})
				}))
			distinct := arg.Have(
				"distinct accepted tuples have distinct indicators",
				"injective_on(«accepted», «indicators»)",
				Derive(func(p *Argument) {
					p.Do(Simp(Fwd(functions.InjectiveOnDef)))
					C := p.FixAs[Fun[Nat, Set[Nat]]]("C")
					Cʹ := p.FixAs[Fun[Nat, Set[Nat]]]("C'")
					same := p.Assume()
					agree := p.Have(
						"the two tuples take the same records at every occurrence",
						"∀i j:num. j ∈ C(i) ⇔ j ∈ C'(i)",
						Derive(func(q *Argument) {
							q.FixAs[Nat]("i")
							q.FixAs[Nat]("j")
							values := q.Have(
								"their indicators agree at record j of occurrence i",
								"bit_value(j ∈ C(i)) = bit_value(j ∈ C'(i))",
								By(same))
							q.Iff()
							q.Forward(
								"a record the first takes has indicator 1 in the second",
								func(w *Argument, first Fact) {
									w.Show(
										"so the second takes it",
										ByArith(values, first, machine_word.BitValueDef))
								})
							q.Backward(
								"and conversely",
								func(w *Argument, second Fact) {
									w.Show(
										"so the first takes it",
										ByArith(values, second, machine_word.BitValueDef))
								})
						}))
					sameSets := p.Have(
						"so their sets are one at every occurrence",
						"∀i:num. i ∈ J ⇒ C(i) = C'(i)",
						p.ForEach(func(i *Expr[Nat]) Action { return BySets(agree) }))
					p.Show(
						"so the tuples are one",
						By(
							same,
							sameSets,
							indexed_functions.IndexedFunctionsExtensional.At(J, none, configurations, C, Cʹ)))
				}))
			arg.Do(Simp(Fwd(DiskBundleDef), Fwd(DiskBundleSumDef)))
			arg.Show(
				"sum over the accepted tuples through their indicators",
				CalcEq(
					Leg(
						arg.TermAs[Real]("Σ_{m∈image(«indicators», «accepted»)} «value»(m)"),
						"the rows are the indicators of the accepted tuples",
						By(image)),
					Leg(
						arg.TermAs[Real]("Σ_{C∈«accepted»} «value»(«indicators»(C))"),
						"distinct tuples have distinct indicators",
						By(distinct, real_sum.Image.At(accepted, indicators, value), functions.ComposeApply)),
					FinalLeg(
						"and the indicators of a tuple have its value",
						By(onAccepted, real_sum.Congruence))))
		}),
})}
