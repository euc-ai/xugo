package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparatorRound certifies the merge from distinct vertex names by a
// radius-one test. A label holds the chosen name and the crossing-port count.
var SeparatorRound = separatorRoundThm{family.Add(registry.ProofEntry{
	Name: "SeparatorRound",
	Key:  "prop_6edcbf7ec01934e6",
	Reading: "Some radius-one test over an alphabet of (M + 2)^4000 letters is passed by exactly " +
		"one labeling of every port map whose vertex names are distinct and below M, and one fixed " +
		"reader recovers from each passing label the key that a merge map gives the name of its vertex.",
	Build: family.Sections(Statement{
		Binders: "∀Q M:num.",
		Conclusion: "∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). " +
			"∃r:(num → num). " +
			"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"    port_map_on(V, σ) ∧ port_names(V, M, p) ⇒ " +
			"    (∃!z:(num → num). port_checks(V, σ, p, (M + 2) ^ 4000, t, z)) ∧ " +
			"    (∀z:(num → num). " +
			"        port_checks(V, σ, p, (M + 2) ^ 4000, t, z) ⇒ " +
			"        ∃f:(num → num). port_merge(V, σ, p, Q, f) ∧ (∀u:num. u ∈ V ⇒ r(z(u)) = f(p(u))))",
		Abbrev: Abbrev{
			{Name: "Neighbour name", Text: "λσ:(prod(num, num) → prod(num, num)). λp:(num → num). λu i:num. " +
				"    p(fst(σ((u, i))))"},
			{Name: "Port count", Text: "λN:(num → num). λj:num. card({i:num | i < 4 ∧ N(i) = j})"},
			{Name: "Crossing count", Text: "λa:num. λN:(num → num). card({i:num | i < 4 ∧ N(i) ≠ a})"},
			{Name: "Four ports", Text: "{i:num | i < 4}"},
			{Name: "Ports to", Text: "λN:(num → num). λj:num. {i:num | i < 4 ∧ N(i) = j}"},
			{Name: "Darts to", Text: "λV:set(num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"λp:(num → num). " +
				"λu j:num. " +
				"    {d:prod(num,num) | d ∈ port_darts(V) ∧ p(fst(d)) = p(u) ∧ p(fst(σ(d))) = j}"},
			{Name: "Crossing ports", Text: "λa:num. λN:(num → num). {i:num | i < 4 ∧ N(i) ≠ a}"},
			{Name: "Pad ports", Text: "λF:(num → num). λi:num. COND(i < 4, F(i), 0)"},
			{Name: "Far endpoint", Text: "λσ:(prod(num,num) → prod(num,num)). λu i:num. fst(σ((u,i)))"},
			{Name: "Read key", Text: "λx:num. div(x, 5)"},
			{Name: "Read count", Text: "λx:num. rem(x, 5)"},
			{Name: "Round label", Text: "λa d:num. a * 5 + d"},
			{Name: "Choose key", Text: "λa:num. λC:set(num). " +
				"    COND(C ≠ ∅, εj:num. j ∈ C ∧ (∀h:num. h ∈ C ⇒ j ≤ h), a)"},
			{Name: "Local load", Text: "λQ a:num. λN:(num → num). 1 + Q * «Crossing count»(a,N)"},
			{Name: "Round candidates", Text: "λQ a:num. λN Z:(num → num). " +
				"    {j:num | " +
				"        ∃i:num. " +
				"            i < 4 ∧ " +
				"            N(i) = j ∧ " +
				"            «Read key»(Z(i)) = j ∧ " +
				"            («Local load»(Q,a,N) < 1 + Q * «Read count»(Z(i)) ∨ " +
				"                («Local load»(Q,a,N) = 1 + Q * «Read count»(Z(i)) ∧ j < a)) ∧ " +
				"            «Local load»(Q,a,N) < 1024 * Q * «Port count»(N,j)}"},
			{Name: "Round test", Text: "λQ a x:num. λP N Z:(num → num). " +
				"    x = «Round label»(«Choose key»(a,«Round candidates»(Q,a,N,Z)), «Crossing count»(a,N))"},
			{Name: "Round labels", Text: "λV:set(num). " +
				"λσ:(prod(num,num) → prod(num,num)). " +
				"λp f:(num → num). " +
				"λu:num. " +
				"    COND(u ∈ V, «Round label»(f(p(u)), «Crossing count»(p(u), «Neighbour name»(σ,p,u))), 0)"},
			{Name: "Further fibre", Text: "λa:num. λN:(num → num). λj:num. " +
				"    {i:num | i ∈ «Crossing ports»(a, N) ∧ N(i) = j}"},
			{Name: "Local test at", Text: "λQ:num. " +
				"λσ:(prod(num,num) → prod(num,num)). " +
				"λp z:(num → num). " +
				"λu:num. " +
				"    «Round test»( " +
				"        Q,p(u),z(u),λi:num. 0,«Pad ports»(«Neighbour name»(σ,p,u)),«Pad ports»(λi:num. z(«Far endpoint»(σ,u,i))))"},
			{Name: "Chosen at", Text: "λV:set(num). " +
				"λσ:(prod(num,num) → prod(num,num)). " +
				"λp:(num → num). " +
				"λQ:num. " +
				"λf:(num → num). " +
				"λu:num. " +
				"    «Choose key»(p(u),port_candidates(V,σ,p,Q,f,p(u)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			multiplicity := ctx.Lemma(Statement{
				Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀u j:num.",
				Hypotheses: []string{"injective_on(V, p)", "u ∈ V"},
				Conclusion: "port_multiplicity(V, σ, p, p(u), j) = «Port count»(«Neighbour name»(σ, p, u), j)",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				u, j *Expr[Nat],
				injective, vertex Fact,
			) {
				ports := a.TermAs[Set[Nat]]("«Ports to»(«Neighbour name»(σ, p, u), j)")
				darts := a.TermAs[Set[Prod[Nat, Nat]]]("«Darts to»(V, σ, p, u, j)")
				count := a.TermAs[Nat]("«Port count»(«Neighbour name»(σ, p, u), j)")
				possible := a.TermAs[Set[Nat]]("«Four ports»")
				finitePorts := a.Have(
					"the ports to j lie among the four ports",
					"finite(«Ports to»(«Neighbour name»(σ, p, u), j))",
					By(
						finite_set.FiniteRestrict.At(
							possible, a.TermAs[Set[Nat]]("λi:num. «Neighbour name»(σ, p, u, i) = j")),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
				prefix := a.Have(
					"prefixing the source turns a port into a dart",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ «Ports to»(«Neighbour name»(σ, p, u), j)",
						},
						Conclusion: "(u, i) ∈ «Darts to»(V, σ, p, u, j) ∧ snd((u, i)) = i",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						port := b.Assume()
						b.Show(
							"the prefixed dart goes to j and its second coordinate is the port",
							BySets(
								port,
								vertex,
								port_map.PortDartsDef.At(V),
								set_product.InCrossProjections.At(V, possible, b.TermAs[Prod[Nat, Nat]]("(u, i)")),
								pairs.Fst.At(u, i),
								pairs.Snd.At(u, i)))
					}))
				recover := a.Have(
					"the port number recovers a dart from its source",
					Statement{
						Binders: "∀d:prod(num, num).",
						Hypotheses: []string{
							"d ∈ «Darts to»(V, σ, p, u, j)",
						},
						Conclusion: "snd(d) ∈ «Ports to»(«Neighbour name»(σ, p, u), j) ∧ (u, snd(d)) = d",
					},
					Derive(func(b *Argument) {
						d := b.FixAs[Prod[Nat, Nat]]("d")
						dart := b.Assume()
						coordinates := b.Have(
							"the unique vertex named p(u) is the source of the dart",
							"fst(d) = u ∧ snd(d) < 4",
							BySets(
								dart,
								injective,
								vertex,
								port_map.PortDartsDef.At(V),
								set_product.InCrossProjections.At(V, possible, d),
								functions.InjectiveOnDef.At(V, p)))
						b.Show(
							"the second coordinate is a port to j and reconstructs the dart",
							BySets(dart, coordinates, pairs.PairEta.At(d)))
					}))
				sameSize := a.Have(
					"the inverse maps preserve the number of ports",
					"has_size(«Darts to»(V, σ, p, u, j), «Port count»(«Neighbour name»(σ, p, u), j))",
					By(
						finitePorts,
						prefix,
						recover,
						cardinality.FiniteHasSize.At(ports),
						cardinality.MutualInversesHasSize.At(
							ports,
							darts,
							a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (u, i)"),
							a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). snd(d)"),
							count)))
				a.Show(
					"the multiplicity counts exactly those darts",
					By(
						sameSize,
						cardinality.HasSizeDef.At(darts, count),
						PortMultiplicityDef.At(V, σ, p, a.TermAs[Nat]("p(u)"), j)))
			})

			load := ctx.Lemma(Statement{
				Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q u:num.",
				Hypotheses: []string{"port_map_on(V, σ)", "injective_on(V, p)", "u ∈ V"},
				Conclusion: "port_load(V, σ, p, Q, p(u)) = «Local load»(Q, p(u), «Neighbour name»(σ, p, u))",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				Q, u *Expr[Nat],
				mapOn, injective, vertex Fact,
			) {
				name := a.TermAs[Nat]("p(u)")
				crossing := a.TermAs[Set[Nat]]("«Crossing ports»(p(u), «Neighbour name»(σ, p, u))")
				destinations := a.TermAs[Set[Nat]]("image(p, V) ∖ {p(u)}")
				finiteCrossing := a.Have(
					"the crossing ports form a subset of the four ports",
					"finite(«Crossing ports»(p(u), «Neighbour name»(σ, p, u)))",
					By(
						finite_set.FiniteRestrict.At(
							a.TermAs[Set[Nat]]("«Four ports»"),
							a.TermAs[Set[Nat]]("λi:num. «Neighbour name»(σ, p, u, i) ≠ p(u)")),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
				singleton := a.Have(
					"the cluster named p(u) consists of u",
					"{v:num | v ∈ V ∧ p(v) = p(u)} = {u}",
					BySets(injective, vertex, functions.InjectiveOnDef.At(V, p)))
				destination := a.Have(
					"each crossing port reaches one different name in the image",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i ∈ «Crossing ports»(p(u), «Neighbour name»(σ, p, u))",
						},
						Conclusion: "∃!j:num. j ∈ image(p, V) ∖ {p(u)} ∧ «Neighbour name»(σ, p, u, i) = j",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						port := b.Assume()
						b.Take(b.TermAs[Nat]("«Neighbour name»(σ, p, u, i)"))
						b.Show(
							"the paired dart supplies the destination vertex",
							BySets(
								port,
								mapOn,
								vertex,
								port_map.PortMapDart.At(V, σ, u, i),
								set_image.FunInImage.At(p, V, b.TermAs[Nat]("«Far endpoint»(σ, u, i)"))))
					}))
				fibres := a.Have(
					"each destination fibre has its port multiplicity",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j ∈ image(p, V) ∖ {p(u)}",
						},
						Conclusion: "has_size(«Further fibre»(p(u), «Neighbour name»(σ, p, u), j), " +
							"    port_multiplicity(V, σ, p, p(u), j))",
					},
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						otherName := b.Assume()
						fibre := b.TermAs[Set[Nat]]("«Further fibre»(p(u), «Neighbour name»(σ, p, u), j)")
						finiteFibre := b.Have(
							"the destination fibre is a finite restriction",
							"finite(«Further fibre»(p(u), «Neighbour name»(σ, p, u), j))",
							By(
								finiteCrossing,
								finite_set.FiniteRestrict.At(
									crossing, b.TermAs[Set[Nat]]("λi:num. «Neighbour name»(σ, p, u, i) = j"))))
						samePorts := b.Have(
							"all ports to j cross because j differs from p(u)",
							"«Further fibre»(p(u), «Neighbour name»(σ, p, u), j) = «Ports to»(«Neighbour name»(σ, p, u), j)",
							BySets(otherName))
						b.Show(
							"the fibre count is the multiplicity to j",
							By(
								finiteFibre,
								samePorts,
								injective,
								vertex,
								cardinality.HasSizeDef.At(fibre, b.TermAs[Nat]("port_multiplicity(V, σ, p, p(u), j)")),
								At(multiplicity, V, σ, p, u, j)))
					}))
				sum := a.Have(
					"group the crossing ports by their destination names",
					"«Crossing count»(p(u), «Neighbour name»(σ, p, u)) = "+
						"sum(image(p, V) ∖ {p(u)}, port_multiplicity(V, σ, p, p(u)))",
					By(
						finiteCrossing,
						destination,
						fibres,
						nat_sum.CardByFibres.At(
							crossing,
							destinations,
							a.TermAs[Fun2[Nat, Nat, Bool]]("λi j:num. «Neighbour name»(σ, p, u, i) = j"),
							a.TermAs[Fun[Nat, Nat]]("port_multiplicity(V, σ, p, p(u))"))))
				a.Show(
					"the load is one vertex plus Q times its crossing ports",
					By(sum, singleton, cardinality.CardSing.At(u), PortLoadDef.At(V, σ, p, Q, name)))
			})

			countBound := ctx.Lemma("∀a:num. ∀N:(num → num). «Crossing count»(a, N) < 5",
				func(arg *Argument, a *Expr[Nat], N *Arrow[Nat, Nat]) {
					ports := arg.TermAs[Set[Nat]]("«Four ports»")
					four := arg.TermAs[Nat]("4")
					subset := arg.Have(
						"only the four ports can cross",
						"«Crossing ports»(a, N) ⊆ «Four ports»",
						BySets())
					arg.Show(
						"a label needs only the digits zero through four for its count",
						ByArith(
							subset,
							cardinality.CardSubset.At(arg.TermAs[Set[Nat]]("«Crossing ports»(a, N)"), ports),
							num_segment.FiniteBelowStrict.At(four),
							num_segment.CardBelowStrict.At(four)))
				})

			digits := ctx.Lemma(Statement{
				Binders: "∀a d:num.", Hypotheses: []string{"d < 5"},
				Conclusion: "«Read key»(«Round label»(a, d)) = a ∧ «Read count»(«Round label»(a, d)) = d",
			}, func(arg *Argument, a, d *Expr[Nat], small Fact) {
				arg.Show(
					"division by five reads the key and its remainder reads the count",
					By(
						small,
						nat_div_mod.DivModUniq.At(arg.TermAs[Nat]("«Round label»(a, d)"),
							arg.TermAs[Nat]("5"), a, d)))
			})

			sameCounts := ctx.Lemma(Statement{
				Binders:    "∀N J:(num → num).",
				Hypotheses: []string{"∀i:num. i < 4 ⇒ N(i) = J(i)"},
				Conclusion: "(∀a:num. «Crossing count»(a, N) = «Crossing count»(a, J)) ∧ " +
					"(∀j:num. «Port count»(N, j) = «Port count»(J, j))",
			}, func(a *Argument, N, J *Arrow[Nat, Nat], agrees Fact) {
				a.Do(SplitConj(
					Case(
						"the four port names determine the crossing count",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("a")
							same := b.Have(
								"the same ports have names different from a",
								"«Crossing ports»(a, N) = «Crossing ports»(a, J)",
								BySets(agrees))
							b.Show(
								"the crossing counts are equal",
								By(same))
						})),
					Case(
						"the four port names determine the count to each destination",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							same := b.Have(
								"the same ports lead to j",
								"«Ports to»(N, j) = «Ports to»(J, j)",
								BySets(agrees))
							b.Show(
								"the destination counts are equal",
								By(same))
						}))))
			})

			paddedCount := ctx.Lemma("∀a:num. ∀N:(num → num). "+
				"    «Crossing count»(a, «Pad ports»(N)) = «Crossing count»(a, N)",
				func(arg *Argument, a *Expr[Nat], N *Arrow[Nat, Nat]) {
					padded := arg.TermAs[Fun[Nat, Nat]]("«Pad ports»(N)")
					agrees := arg.Have(
						"padding leaves the four port names unchanged",
						"∀i:num. i < 4 ⇒ «Pad ports»(N, i) = N(i)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							port := b.Assume()
							b.Show(
								"port i is one of the four entries the test reads",
								By(port))
						}))
					arg.Show(
						"the crossing count reads only the four ports",
						By(agrees, At(sameCounts, padded, N)))
				})

			positiveCount := ctx.Lemma(Statement{
				Binders: "∀N:(num → num). ∀j:num.", Hypotheses: []string{"0 < «Port count»(N, j)"},
				Conclusion: "∃i:num. i < 4 ∧ N(i) = j",
			}, func(a *Argument, N *Arrow[Nat, Nat], j *Expr[Nat], positive Fact) {
				ports := a.TermAs[Set[Nat]]("«Ports to»(N, j)")
				finite := a.Have(
					"only the four ports can lead to j",
					"finite(«Ports to»(N, j))",
					By(
						finite_set.FiniteRestrict.At(
							a.TermAs[Set[Nat]]("«Four ports»"), a.TermAs[Set[Nat]]("λi:num. N(i) = j")),
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
				nonempty := a.Have(
					"a positive count means at least one port leads to j",
					"«Ports to»(N, j) ≠ ∅",
					ByArith(finite, positive, cardinality.CardEqZero.At(ports)))
				a.Show(
					"choose a port leading to j",
					BySets(nonempty))
			})

			candidates := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀p:(num → num). " +
					"∀Q u:num. " +
					"∀f N Z:(num → num).",
				Hypotheses: []string{
					"port_map_on(V, σ)", "injective_on(V, p)", "u ∈ V",
					"∀i:num. " +
						"    i < 4 ⇒ " +
						"    N(i) = «Neighbour name»(σ, p, u, i) ∧ " +
						"    «Read key»(Z(i)) = f(N(i)) ∧ " +
						"    «Read count»(Z(i)) = «Crossing count»(N(i), «Neighbour name»(σ, p, «Far endpoint»(σ, u, i)))",
				},
				Conclusion: "port_candidates(V, σ, p, Q, f, p(u)) = «Round candidates»(Q, p(u), N, Z)",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				Q, u *Expr[Nat],
				f, N, Z *Arrow[Nat, Nat],
				mapOn, injective, vertex, decoded Fact,
			) {
				name := a.TermAs[Nat]("p(u)")
				actual := a.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")
				namesAgree := a.Have(
					"the test sees the actual four names",
					"∀i:num. i < 4 ⇒ N(i) = «Neighbour name»(σ, p, u, i)",
					By(decoded))
				statistics := a.Have(
					"port counts only depend on those four names",
					"(∀a:num. «Crossing count»(a, N) = «Crossing count»(a, «Neighbour name»(σ, p, u))) ∧ "+
						"(∀j:num. «Port count»(N, j) = «Port count»(«Neighbour name»(σ, p, u), j))",
					By(namesAgree, At(sameCounts, N, actual)))
				sourceCount := a.Have(
					"the crossing count computed by the test is the actual count",
					"«Crossing count»(p(u), N) = «Crossing count»(p(u), «Neighbour name»(σ, p, u))",
					By(statistics))
				sourceLoad := a.Have(
					"the locally computed load at u equals its global load",
					"port_load(V, σ, p, Q, p(u)) = «Local load»(Q, p(u), N)",
					By(sourceCount, mapOn, injective, vertex, At(load, V, σ, p, Q, u)))
				toName := a.Have(
					"the test can count the multiplicity to any proposed name",
					"∀j:num. port_multiplicity(V, σ, p, p(u), j) = «Port count»(N, j)",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						same := b.Have(
							"the observed ports to j are the actual ports to j",
							"«Port count»(N, j) = «Port count»(«Neighbour name»(σ, p, u), j)",
							By(statistics))
						b.Show(
							"the proposed destination fibre supplies the global multiplicity",
							By(same, injective, vertex, At(multiplicity, V, σ, p, u, j)))
					}))
				atPort := a.Have(
					"the neighbor label gives its global load and key",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "N(i) ∈ image(p, V) ∧ " +
							"port_load(V, σ, p, Q, N(i)) = 1 + Q * «Read count»(Z(i)) ∧ " +
							"«Read key»(Z(i)) = f(N(i))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						port := b.Assume()
						endpoint := b.TermAs[Nat]("«Far endpoint»(σ, u, i)")
						b.Show(
							"the paired port gives a vertex whose load and key are recorded",
							By(
								namesAgree.At(i),
								decoded.At(i),
								port,
								mapOn,
								injective,
								vertex,
								port_map.PortMapDart.At(V, σ, u, i),
								set_image.FunInImage.At(p, V, endpoint),
								At(load, V, σ, p, Q, endpoint)))
					}))

				a.Do(Simp(Fwd(set_basic.Extension)))
				j := a.FixAs[Nat]("j")
				global := PortCandidatesDef.At(V, σ, p, Q, f, name)
				a.Iff()
				a.Forward(
					"a global candidate can be identified at one of the ports",
					func(b *Argument, candidate Fact) {
						threshold := b.Have(
							"the multiplicity exceeds the threshold for a candidate",
							"port_load(V, σ, p, Q, p(u)) < 1024 * Q * port_multiplicity(V, σ, p, p(u), j)",
							BySets(candidate, global))
						weightedPositive := b.Have(
							"the weighted multiplicity is positive",
							"0 < 1024 * Q * port_multiplicity(V, σ, p, p(u), j)",
							ByArith(threshold))
						countPositive := b.Have(
							"at least one port of u goes to j",
							"0 < «Port count»(N, j)",
							By(
								toName.At(j),
								weightedPositive,
								nat_order.MulPositive.At(b.TermAs[Nat]("1024 * Q"),
									b.TermAs[Nat]("port_multiplicity(V, σ, p, p(u), j)"))))
						i, port := b.ObtainAs[Nat](
							"choose a port from u to the candidate",
							"∃i:num. i < 4 ∧ N(i) = j",
							By(countPositive, At(positiveCount, N, j)))
						priority := b.Have(
							"j fixes its own name and precedes p(u)",
							"f(j) = j ∧ "+
								"(port_load(V, σ, p, Q, p(u)) < port_load(V, σ, p, Q, j) ∨ "+
								"    (port_load(V, σ, p, Q, p(u)) = port_load(V, σ, p, Q, j) ∧ j < p(u)))",
							BySets(candidate, global))
						local := b.Have(
							"the chosen port satisfies each local candidate test",
							"∃i:num. "+
								"    i < 4 ∧ "+
								"    N(i) = j ∧ "+
								"    «Read key»(Z(i)) = j ∧ "+
								"    («Local load»(Q, p(u), N) < 1 + Q * «Read count»(Z(i)) ∨ "+
								"        («Local load»(Q, p(u), N) = 1 + Q * «Read count»(Z(i)) ∧ j < p(u))) ∧ "+
								"    «Local load»(Q, p(u), N) < 1024 * Q * «Port count»(N, j)",
							Witness(i),
							By(toName.At(j), atPort.At(i), sourceLoad, threshold, port, priority))
						b.Show(
							"j is among the candidates computed by the test",
							BySets(local))
					})
				a.Backward(
					"a local candidate meets the global merge criterion",
					func(b *Argument, candidate Fact) {
						i, reading := b.UnpackAs[Nat](candidate, "i")
						neighbor := b.Have(
							"a locally selected neighbor is a fixed key in the image",
							"j ∈ image(p, V) ∧ port_load(V, σ, p, Q, j) = 1 + Q * «Read count»(Z(i)) ∧ f(j) = j",
							By(atPort.At(i), reading))
						priority := b.Have(
							"the checked load and multiplicity comparisons are the global comparisons",
							"(port_load(V, σ, p, Q, p(u)) < port_load(V, σ, p, Q, j) ∨ "+
								"    (port_load(V, σ, p, Q, p(u)) = port_load(V, σ, p, Q, j) ∧ j < p(u))) ∧ "+
								"port_load(V, σ, p, Q, p(u)) < 1024 * Q * port_multiplicity(V, σ, p, p(u), j)",
							By(toName.At(j), sourceLoad, neighbor, reading))
						b.Show(
							"j is in the global candidate set",
							BySets(neighbor, priority, global))
					})
			})

			alphabet := ctx.Lemma(Statement{
				Binders: "∀M a d:num.", Hypotheses: []string{"a < M", "d < 5"},
				Conclusion: "«Round label»(a, d) < (M + 2) ^ 4000",
			}, func(arg *Argument, M, a, d *Expr[Nat], small Fact) {
				base := arg.TermAs[Nat]("M + 2")
				five := arg.Have(
					"the third power of the alphabet base is at least five",
					"5 ≤ (M + 2) ^ 3",
					ByArith(nat_order.PowBaseMonotone.At(arg.TermAs[Nat]("2"), base, arg.TermAs[Nat]("3"))))
				fourth := arg.Have(
					"factor the fourth power into the base and its third power",
					"(M + 2) ^ 4 = (M + 2) ^ 3 * (M + 2)",
					ByArith(
						nat_arith.PowAdd.At(base, arg.TermAs[Nat]("3"), arg.TermAs[Nat]("1")),
						nat_arith.PowOne.At(base)))
				inside := arg.Have(
					"the fourth power is bounded by the alphabet size",
					"(M + 2) ^ 4 ≤ (M + 2) ^ 4000",
					ByArith(nat_order.LessEqPow.At(base, arg.TermAs[Nat]("4"), arg.TermAs[Nat]("4000"))))
				arg.Show(
					"five times the key plus its count fits in the alphabet",
					ByArith(five, inside, fourth, small))
			})

			localRule := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀p:(num → num). " +
					"∀Q:num. " +
					"∀z f:(num → num). " +
					"∀u:num.",
				Hypotheses: []string{
					"port_map_on(V, σ)", "injective_on(V, p)",
					"∀v:num. " +
						"    v ∈ V ⇒ " +
						"    «Read key»(z(v)) = f(p(v)) ∧ " +
						"    «Read count»(z(v)) = «Crossing count»(p(v), «Neighbour name»(σ, p, v))",
					"u ∈ V",
				},
				Conclusion: "«Local test at»(Q, σ, p, z, u) ⇔ " +
					"z(u) = " +
					"«Round label»(«Chosen at»(V, σ, p, Q, f, u), «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				Q *Expr[Nat],
				z, f *Arrow[Nat, Nat],
				mapOn, injective, readout Fact,
				u *Expr[Nat],
				vertex Fact,
			) {
				neighbours := a.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")
				names := a.TermAs[Fun[Nat, Nat]]("«Pad ports»(«Neighbour name»(σ, p, u))")
				labels := a.TermAs[Fun[Nat, Nat]]("«Pad ports»(λi:num. z(«Far endpoint»(σ, u, i)))")
				readNeighbors := a.Have(
					"the four neighbor reads give their actual keys and counts",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "«Pad ports»(«Neighbour name»(σ, p, u), i) = «Neighbour name»(σ, p, u, i) ∧ " +
							"«Read key»(«Pad ports»(λj:num. z(«Far endpoint»(σ, u, j)), i)) = " +
							"f(«Pad ports»(«Neighbour name»(σ, p, u), i)) ∧ " +
							"«Read count»(«Pad ports»(λj:num. z(«Far endpoint»(σ, u, j)), i)) = " +
							"«Crossing count»(«Pad ports»(«Neighbour name»(σ, p, u), i), " +
							"    «Neighbour name»(σ, p, «Far endpoint»(σ, u, i)))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						port := b.Assume()
						b.Show(
							"the endpoint of a port is a vertex whose label can be read",
							By(
								readout.At(b.TermAs[Nat]("«Far endpoint»(σ, u, i)")),
								port,
								mapOn,
								vertex,
								port_map.PortMapDart.At(V, σ, u, i)))
					}))
				sameCandidates := a.Have(
					"the computed candidates equal the global candidates",
					"port_candidates(V, σ, p, Q, f, p(u)) = "+
						"«Round candidates»(Q, "+
						"    p(u), "+
						"    «Pad ports»(«Neighbour name»(σ, p, u)), "+
						"    «Pad ports»(λi:num. z(«Far endpoint»(σ, u, i))))",
					By(readNeighbors, mapOn, injective, vertex, At(candidates, V, σ, p, Q, u, f, names, labels)))
				a.Show(
					"the local test asks for the encoded global choice and crossing count",
					By(Normalized, sameCandidates, At(paddedCount, a.TermAs[Nat]("p(u)"), neighbours)))
			})

			mergeRule := ctx.Lemma(
				"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num. ∀f:(num → num). "+
					"    port_merge(V, σ, p, Q, f) ⇔ "+
					"    (∀u:num. u ∈ V ⇒ f(p(u)) = «Chosen at»(V, σ, p, Q, f, u)) ∧ "+
					"    (∀a:num. a ∉ image(p, V) ⇒ f(a) = a)",
				func(
					a *Argument,
					V *Expr[Set[Nat]],
					σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
					p *Arrow[Nat, Nat],
					Q *Expr[Nat],
					f *Arrow[Nat, Nat],
				) {
					a.Do(Simp(Fwd(PortMergeDef)))
					a.Iff()
					a.Forward(
						"the merge rule gives the selected key and fixes absent names",
						func(b *Argument, merge Fact) {
							b.Do(SplitConj(
								Case(
									"on a vertex name the merge uses the selected key",
									Derive(func(c *Argument) {
										u := c.FixAs[Nat]("u")
										vertex := c.Assume()
										c.Show(
											"the vertex witnesses that its name is in the image",
											By(merge.At(c.TermAs[Nat]("p(u)")), vertex, set_image.FunInImage.At(p, V, u)))
									})),
								Case(
									"outside the image the merge fixes the name",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										absent := c.Assume()
										c.Show(
											"the absence of the key selects the identity branch",
											By(merge.At(i), absent))
									}))))
						})
					a.Backward(
						"the choices at vertices and identity outside the image determine the merge",
						func(b *Argument, rule Fact) {
							imageRule := b.Have(
								"every name in the image has a vertex at which the choice is checked",
								"∀a:num. a ∈ image(p, V) ⇒ f(a) = «Choose key»(a, port_candidates(V, σ, p, Q, f, a))",
								By(
									rule,
									set_image.ForallInImage.At(
										p,
										V,
										b.TermAs[Set[Nat]]("λa:num. f(a) = «Choose key»(a, port_candidates(V, σ, p, Q, f, a))"))))
							i := b.FixAs[Nat]("i")
							b.Cases(b.TermAs[Bool]("i ∈ image(p, V)"))
							b.When(
								"a name in the image takes the checked choice",
								func(c *Argument, present Fact) {
									c.Show(
										"the merge conditional agrees with the vertex rule",
										By(imageRule.At(i), present))
								})
							b.Otherwise(
								"a name outside the image is fixed",
								func(c *Argument, absent Fact) {
									fixed := c.Have(
										"the rule fixes every name absent from the image",
										"∀a:num. a ∉ image(p, V) ⇒ f(a) = a",
										By(rule))
									c.Show(
										"the merge conditional selects the identity",
										By(fixed.At(i), absent))
								})
						})
				})

			keyBound := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀p:(num → num). " +
					"∀M Q:num. " +
					"∀f:(num → num). " +
					"∀u:num.",
				Hypotheses: []string{"∀v:num. v ∈ V ⇒ p(v) < M", "port_merge(V, σ, p, Q, f)", "u ∈ V"},
				Conclusion: "f(p(u)) < M",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				M, Q *Expr[Nat],
				f *Arrow[Nat, Nat],
				named, merge Fact,
				u *Expr[Nat],
				vertex Fact,
			) {
				name := a.TermAs[Nat]("p(u)")
				below := a.Have(
					"every name in the image is below M",
					"∀a:num. a ∈ image(p, V) ⇒ a < M",
					By(named, set_image.ForallInImage.At(p, V, a.TermAs[Set[Nat]]("λa:num. a < M"))))
				inImage := a.Have(
					"p(u) is a name in the image",
					"p(u) ∈ image(p, V)",
					By(vertex, set_image.FunInImage.At(p, V, u)))
				rule := a.Unfolded(merge, PortMergeDef)
				a.Cases(a.TermAs[Bool]("port_candidates(V, σ, p, Q, f, p(u)) = ∅"))
				a.When(
					"with no candidate the merge keeps the name p(u)",
					func(b *Argument, none Fact) {
						b.Show(
							"the name p(u) is below M",
							By(none, rule.At(name), inImage, below.At(name)))
					})
				a.Otherwise(
					"the merge sends p(u) to one of its candidates",
					func(b *Argument, some Fact) {
						b.Show(
							"a candidate is a name in the image, so below M",
							BySets(
								merge,
								inImage,
								some,
								MergeChoosesCandidate.At(V, σ, p, Q, f, name),
								PortCandidatesDef.At(V, σ, p, Q, f, name),
								below.At(b.TermAs[Nat]("f(p(u))"))))
					})
			})

			encodedDigits := ctx.Lemma(Statement{
				Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p f:(num → num). ∀u:num.",
				Hypotheses: []string{"u ∈ V"},
				Conclusion: "«Read key»(«Round labels»(V, σ, p, f, u)) = f(p(u)) ∧ " +
					"«Read count»(«Round labels»(V, σ, p, f, u)) = «Crossing count»(p(u), «Neighbour name»(σ, p, u))",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p, f *Arrow[Nat, Nat],
				u *Expr[Nat],
				vertex Fact,
			) {
				a.Show(
					"a vertex reads its assigned key and its actual crossing count",
					By(
						vertex,
						At(countBound, a.TermAs[Nat]("p(u)"), a.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")),
						At(
							digits,
							a.TermAs[Nat]("f(p(u))"),
							a.TermAs[Nat]("«Crossing count»(p(u), «Neighbour name»(σ, p, u))"))))
			})

			testedCount := ctx.Lemma(Statement{
				Binders:    "∀σ:(prod(num, num) → prod(num, num)). ∀p z:(num → num). ∀Q u:num.",
				Hypotheses: []string{"«Local test at»(Q, σ, p, z, u)"},
				Conclusion: "«Read count»(z(u)) = «Crossing count»(p(u), «Neighbour name»(σ, p, u))",
			}, func(
				a *Argument,
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p, z *Arrow[Nat, Nat],
				Q, u *Expr[Nat],
				passes Fact,
			) {
				neighbours := a.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")
				key, _ := a.LetAs[Nat]("key",
					"«Choose key»(p(u), "+
						"    «Round candidates»(Q, "+
						"        p(u), "+
						"        «Pad ports»(«Neighbour name»(σ, p, u)), "+
						"        «Pad ports»(λi:num. z(«Far endpoint»(σ, u, i)))))")
				label := a.Have(
					"the checked label stores the actual crossing count next to its key",
					"z(u) = «Round label»(key, «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
					By(passes, At(paddedCount, a.TermAs[Nat]("p(u)"), neighbours)))
				a.Show(
					"the remainder of the checked label is the crossing count",
					By(
						label,
						At(countBound, a.TermAs[Nat]("p(u)"), neighbours),
						At(digits, key, a.TermAs[Nat]("«Crossing count»(p(u), «Neighbour name»(σ, p, u))"))))
			})

			labelDomain := ctx.Lemma(
				"∀V:set(num). ∀A:num. ∀z:(num → num). "+
					"    z ∈ indexed_functions(V, λu:num. 0, λu:num. {j:num | j < A}) ⇔ "+
					"    (∀u:num. u ∈ V ⇒ z(u) < A) ∧ (∀u:num. u ∉ V ⇒ z(u) = 0)",
				func(a *Argument, V *Expr[Set[Nat]], A *Expr[Nat], z *Arrow[Nat, Nat]) {
					a.Show(
						"indexed labels stay in the alphabet on V and are zero outside V",
						BySets(
							indexed_functions.IndexedFunctionsDef.At(
								V,
								a.TermAs[Fun[Nat, Nat]]("λu:num. 0"),
								a.TermAs[Fun2[Nat, Nat, Bool]]("λu:num. {j:num | j < A}"))))
				})

			checks := ctx.Lemma(
				"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀A Q:num. ∀z:(num → num). "+
					"    port_checks(V, σ, p, A, «Round test»(Q), z) ⇔ "+
					"    (∀u:num. u ∈ V ⇒ z(u) < A) ∧ "+
					"    (∀u:num. u ∉ V ⇒ z(u) = 0) ∧ "+
					"    (∀u:num. u ∈ V ⇒ «Local test at»(Q, σ, p, z, u))",
				func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]], p *Arrow[Nat, Nat],
					A, Q *Expr[Nat], z *Arrow[Nat, Nat]) {
					a.Show(
						"a label function has the required domain and passes the test at every vertex",
						Simp(Fwd(port_tree_label.PortChecksDef)),
						Simp(Fwd(labelDomain)),
						Basic())
				})

			mergePasses := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀p:(num → num). " +
					"∀M Q:num. " +
					"∀f:(num → num).",
				Hypotheses: []string{"port_map_on(V, σ)", "port_names(V, M, p)", "port_merge(V, σ, p, Q, f)"},
				Conclusion: "port_checks(V, σ, p, (M + 2) ^ 4000, «Round test»(Q), «Round labels»(V, σ, p, f))",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				M, Q *Expr[Nat],
				f *Arrow[Nat, Nat],
				mapOn, names, merge Fact,
			) {
				z, encoding := a.LetAs[Fun[Nat, Nat]]("z", "«Round labels»(V, σ, p, f)")
				a.Do(Simp(Fwd(checks)))
				naming := a.Conjuncts(
					a.Unfolded(names, port_tree_label.PortNamesDef),
					"the names are distinct",
					"the names are below M")
				injective, below := naming[0], naming[1]
				readouts := a.Have(
					"the encoding supplies the required readouts",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "«Read key»(z(u)) = f(p(u)) ∧ " +
							"«Read count»(z(u)) = «Crossing count»(p(u), «Neighbour name»(σ, p, u))",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Nat]("u")
						vertex := b.Assume()
						b.Show(
							"division and remainder recover the two encoded fields",
							By(Normalized, encoding, vertex, At(encodedDigits, V, σ, p, f, u)))
					}))
				selected := a.Have(
					"the merge uses the chosen key at every vertex",
					"∀u:num. u ∈ V ⇒ f(p(u)) = «Chosen at»(V, σ, p, Q, f, u)",
					By(merge, At(mergeRule, V, σ, p, Q, f)))
				bounded := a.Have(
					"each chosen key is in the name space",
					"∀u:num. u ∈ V ⇒ f(p(u)) < M",
					By(below, merge, At(keyBound, V, σ, p, M, Q, f)))
				passes := a.Have(
					"the test asks for the label of the chosen key",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "«Local test at»(Q, σ, p, z, u) ⇔ " +
							"z(u) = " +
							"«Round label»(«Chosen at»(V, σ, p, Q, f, u), «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
					},
					By(mapOn, injective, readouts, At(localRule, V, σ, p, Q, z, f)))
				labels := a.Have(
					"each vertex receives the encoding of its key and count",
					"∀u:num. u ∈ V ⇒ z(u) = «Round label»(f(p(u)), «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("u")
						vertex := b.Assume()
						b.Show(
							"the encoding selects the label at a vertex",
							Simp(Fwd(encoding), Fwd(vertex)),
							Basic())
					}))
				a.Do(SplitConjAll(
					Case(
						"vertex labels fit in the alphabet",
						Derive(func(b *Argument) {
							u := b.FixAs[Nat]("u")
							vertex := b.Assume()
							b.Show(
								"the two bounded fields fit in the alphabet",
								By(
									bounded.At(u),
									vertex,
									labels.At(u),
									At(countBound, b.TermAs[Nat]("p(u)"), b.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")),
									At(
										alphabet,
										M,
										b.TermAs[Nat]("f(p(u))"),
										b.TermAs[Nat]("«Crossing count»(p(u), «Neighbour name»(σ, p, u))"))))
						})),
					Case(
						"the encoding is zero outside the vertex set",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("u")
							absent := b.Assume()
							b.Show(
								"the encoding selects zero off the map",
								By(encoding, absent))
						})),
					Case(
						"each vertex passes the local merge test",
						Derive(func(b *Argument) {
							u := b.FixAs[Nat]("u")
							vertex := b.Assume()
							exact := b.Have(
								"the recorded key is the one selected by the test",
								"z(u) = "+
									"«Round label»(«Chosen at»(V, σ, p, Q, f, u), «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
								By(labels.At(u), selected.At(u), vertex))
							b.Show(
								"the label therefore satisfies the test",
								By(passes.At(u), exact, vertex))
						}))))
			})

			passingMerge := ctx.Lemma(Statement{
				Binders: "∀V:set(num). " +
					"∀σ:(prod(num, num) → prod(num, num)). " +
					"∀p:(num → num). " +
					"∀M Q:num. " +
					"∀z:(num → num).",
				Hypotheses: []string{
					"port_map_on(V, σ)", "port_names(V, M, p)",
					"port_checks(V, σ, p, (M + 2) ^ 4000, «Round test»(Q), z)",
				},
				Conclusion: "∃f:(num → num). " +
					"    port_merge(V, σ, p, Q, f) ∧ " +
					"    z = «Round labels»(V, σ, p, f) ∧ " +
					"    (∀u:num. u ∈ V ⇒ «Read key»(z(u)) = f(p(u)))",
			}, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				M, Q *Expr[Nat],
				z *Arrow[Nat, Nat],
				mapOn, names, passing Fact,
			) {
				checked := a.Conjuncts(
					a.Simplified(passing, Fwd(checks)),
					"the labels stay in the alphabet on V",
					"the labels vanish off V",
					"every vertex passes the local test")
				offMap, tests := checked[1], checked[2]
				injective := a.Have(
					"the vertex names distinguish the vertices",
					"injective_on(V, p)",
					By(names, port_tree_label.PortNamesDef.At(V, M, p)))
				_, inverse := a.ObtainAs[Fun[Nat, Nat]](
					"take the inverse of the naming function on the vertex image",
					"∃g:(num → num). ∀u:num. u ∈ V ⇒ g(p(u)) = u",
					By(injective, functions.InjectiveOnLeftInverse.At(p, V)))
				merge, lookup := a.LetAs[Fun[Nat, Nat]]("merge",
					"λa:num. COND(a ∈ image(p, V), «Read key»(z(g(a))), a)")
				reads := a.Have(
					"the defined map reads the key of the uniquely named vertex",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "«Read key»(z(u)) = merge(p(u)) ∧ " +
							"«Read count»(z(u)) = «Crossing count»(p(u), «Neighbour name»(σ, p, u))",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Nat]("u")
						vertex := b.Assume()
						key := b.Have(
							"the name lookup returns the incoming label's key",
							"«Read key»(z(u)) = merge(p(u))",
							By(inverse.At(u), vertex, lookup, set_image.FunInImage.At(p, V, u)))
						b.Show(
							"a passing label also records the actual crossing count",
							By(key, tests.At(u), vertex, At(testedCount, σ, p, z, Q, u)))
					}))
				local := a.Have(
					"the checked tests can now be read as the global merge rule",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "«Local test at»(Q, σ, p, z, u) ⇔ " +
							"z(u) = " +
							"«Round label»(«Chosen at»(V, σ, p, Q, merge, u), " +
							"    «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
					},
					By(mapOn, injective, reads, At(localRule, V, σ, p, Q, z, merge)))
				equations := a.Have(
					"the passing labels store the global choices",
					Statement{
						Binders: "∀u:num.",
						Hypotheses: []string{
							"u ∈ V",
						},
						Conclusion: "z(u) = " +
							"«Round label»(«Chosen at»(V, σ, p, Q, merge, u), " +
							"    «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Nat]("u")
						vertex := b.Assume()
						b.Show(
							"the local test supplies the label equation",
							By(local.At(u), tests.At(u), vertex))
					}))
				selected := a.Have(
					"every key in the image satisfies the merge rule",
					"∀u:num. u ∈ V ⇒ merge(p(u)) = «Chosen at»(V, σ, p, Q, merge, u)",
					Derive(func(b *Argument) {
						u := b.FixAs[Nat]("u")
						vertex := b.Assume()
						chosen := b.Have(
							"the quotient of the passing label is the chosen key",
							"«Read key»(z(u)) = «Chosen at»(V, σ, p, Q, merge, u)",
							By(
								equations.At(u),
								vertex,
								At(countBound, b.TermAs[Nat]("p(u)"), b.TermAs[Fun[Nat, Nat]]("«Neighbour name»(σ, p, u)")),
								At(digits, b.TermAs[Nat]("«Chosen at»(V, σ, p, Q, merge, u)"),
									b.TermAs[Nat]("«Crossing count»(p(u), «Neighbour name»(σ, p, u))"))))
						b.Show(
							"the defined map agrees with that key",
							By(reads.At(u), vertex, chosen))
					}))
				fixed := a.Have(
					"the map fixes names outside the image",
					"∀i:num. i ∉ image(p, V) ⇒ merge(i) = i",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						absent := b.Assume()
						b.Show(
							"the name lookup selects the identity",
							By(absent, lookup))
					}))
				merges := a.Have(
					"the keys read from the labels form a merge map",
					"port_merge(V, σ, p, Q, merge)",
					By(selected, fixed, At(mergeRule, V, σ, p, Q, merge)))
				a.Take(merge)
				a.Do(SplitConjAll(
					Case(
						"the constructed map satisfies the merge predicate",
						By(merges)),
					Case(
						"the passing labeling equals the encoding of the constructed map",
						Derive(func(b *Argument) {
							b.Do(Funext())
							u := b.FixAs[Nat]("u")
							b.Cases(b.TermAs[Bool]("u ∈ V"))
							b.When(
								"at a vertex both labels encode the same key and count",
								func(c *Argument, vertex Fact) {
									label := c.Have(
										"the passing label encodes the constructed map's key",
										"z(u) = «Round label»(merge(p(u)), «Crossing count»(p(u), «Neighbour name»(σ, p, u)))",
										By(equations.At(u), selected.At(u), vertex))
									c.Show(
										"the round encoding uses those same fields",
										By(label, vertex))
								})
							b.Otherwise(
								"both label functions vanish outside V",
								func(c *Argument, absent Fact) {
									c.Show(
										"the two labels are zero off the port map",
										By(offMap.At(u), absent))
								})
						})),
					Case(
						"the quotient at each vertex reads the constructed key",
						By(reads))))
			})

			return ctx.Theorem(headline, func(a *Argument, Q, M *Expr[Nat]) {
				a.Take(a.Term("«Round test»(Q)"))
				a.Take(a.TermAs[Fun[Nat, Nat]]("«Read key»"))
				V := a.FixAs[Set[Nat]]("V")
				σ := a.FixAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("σ")
				p := a.FixAs[Fun[Nat, Nat]]("p")
				hypotheses := a.Conjuncts(
					a.Assume(),
					"σ is a port map on V",
					"the names are distinct and below M")
				mapOn, names := hypotheses[0], hypotheses[1]
				a.Do(SplitConj(
					Case(
						"there is exactly one passing labeling",
						Derive(func(b *Argument) {
							uniqueMerge := b.Have(
								"the ordered star rule has a unique merge map",
								"∃!f:(num → num). port_merge(V, σ, p, Q, f)",
								By(mapOn, HeavyStarChoice.At(V, σ, p, Q)))
							f, merges := b.ObtainAs[Fun[Nat, Nat]](
								"take its merge map",
								"∃f:(num → num). port_merge(V, σ, p, Q, f)",
								By(Normalized, uniqueMerge))
							b.Take(b.TermAs[Fun[Nat, Nat]]("«Round labels»(V, σ, p, f)"))
							b.Do(SplitConj(
								Case(
									"the encoding of the merge passes",
									By(mapOn, names, merges, At(mergePasses, V, σ, p, M, Q, f))),
								Case(
									"any other passing labels encode the same map",
									Derive(func(c *Argument) {
										y := c.FixAs[Fun[Nat, Nat]]("y")
										passes := c.Assume()
										_, encoded := c.ObtainAs[Fun[Nat, Nat]](
											"the passing labels encode a merge map",
											"∃g:(num → num). "+
												"    port_merge(V, σ, p, Q, g) ∧ "+
												"    y = «Round labels»(V, σ, p, g) ∧ "+
												"    (∀u:num. u ∈ V ⇒ «Read key»(y(u)) = g(p(u)))",
											By(mapOn, names, passes, At(passingMerge, V, σ, p, M, Q, y)))
										same := c.Have(
											"the two merge maps are equal by uniqueness",
											"g = f",
											By(uniqueMerge, merges, encoded))
										encoding := c.Simplified(encoded, Fwd(same))
										c.Show(
											"both label functions are the encoding of f",
											By(encoding))
									}))))
						})),
					Case(
						"a passing labeling reads the chosen key at each vertex",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Nat]]("z")
							passes := b.Assume()
							g, reads := b.ObtainAs[Fun[Nat, Nat]](
								"take the merge map read from the labels",
								"∃g:(num → num). "+
									"    port_merge(V, σ, p, Q, g) ∧ "+
									"    z = «Round labels»(V, σ, p, g) ∧ "+
									"    (∀u:num. u ∈ V ⇒ «Read key»(z(u)) = g(p(u)))",
								By(mapOn, names, passes, At(passingMerge, V, σ, p, M, Q, z)))
							b.Take(g)
							b.Show(
								"the fixed quotient reader gives this merge map at each vertex",
								By(reads))
						}))))
			})
		}),
})}
