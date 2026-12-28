// controlled_site_map.go — a site map chosen by a control factor: the blocks of a tensor read under
// a control factor, each block restricting by a site map at s, give a restriction of the mixed
// tensors by one site map at s.

package tensor_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ControlledSiteMap — a tensor whose labels pair a label of a block with a label of a control factor
// Q, the block being the one Q's label reads, carries a site map of one block c as the site map of
// the whole by its block matrix: the matrix on the pairs whose control reads c, the identity on the
// others. Q's coefficient vanishes off the words whose control reads κ at every site, so the
// coefficients at a word are those of block κ times Q's. At a word whose label at s reads c, the
// row of the block matrix runs over the pairs of a label of block c with the control label of the
// word, where it is the row of the map; where Q's coefficient is not zero, κ is c and the row is the
// mapped block's coefficient times Q's. At a word whose label at s reads another block the row is
// the word's own label, and block κ is not the one mapped.
var ControlledSiteMap = controlledSiteMapThm{family.Add(registry.ProofEntry{
	Name: "ControlledSiteMap",
	Key:  "prop_fbd082d9de4274ea",
	Reading: "The labels at a site t pair a label q of Q with a label of the block " +
		"ϑ(t, q), and the coefficient at a word is the coefficient of block κ at its first " +
		"halves times Q's at its second halves. Ψ is Φ with block c mapped at s. Only the " +
		"control at sites of J is read, and only where Q's coefficient is not zero.",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J S:set(B). " +
			"∀Q:site_tensor(A, B). " +
			"∀ϑ:(B → (num → num) → C). " +
			"∀κ c:C. " +
			"∀Φ Ψ:(C → site_tensor(A, B)). " +
			"∀s:B. " +
			"∀L:set(num → num). " +
			"∀M:((num → num) → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, Q)",
			"∀d:C. site_tensor_on(R, J, Φ(d))",
			"∀d e:C. ∀t:B. t ∉ S ⇒ Φ(d).labels(t) = Φ(e).labels(t)",
			"∀z:(B → num → num). ∀t:B. t ∈ S ∧ Q.coeff(z) ≠ R.zero ⇒ ϑ(t, z(t)) = κ",
			"S ⊆ J",
			"s ∈ S",
			"finite(L)",
			"∀u v:(num → num). M(u, v) ∈ R.carrier",
			"Ψ(c) = site_map(R, s, L, M, Φ(c))",
			"∀d:C. d ≠ c ⇒ Ψ(d) = Φ(d)",
		},
		Conclusion: "«lifted» = «mixed»(Ψ)",
		Abbrev: Abbrev{
			// The tensor with blocks Ω under a control factor Q: at t the pairs of a label l of the block
			// ϑ(t, q) with a label q of Q, at a word the coefficient of block κ at its first halves times
			// Q's at its second.
			{Name: "mixedLabels", Text: "λΩ:(C → site_tensor(A, B)). λt:B. " +
				"    {label_pair(l, q) | q, l | q ∈ Q.labels(t) ∧ l ∈ Ω(ϑ(t, q)).labels(t)}"},
			{Name: "mixed", Text: "λΩ:(C → site_tensor(A, B)). " +
				"    site_tensor_of(«mixedLabels»(Ω), " +
				"        λz:(B → num → num). " +
				"            COND(∀t:B. z(t) ∈ «mixedLabels»(Ω, t), " +
				"                Ω(κ).coeff(«tags»(z)) * Q.coeff(«payloads»(z)), " +
				"                R.zero))"},
			// The block matrix of M at s: M between the first halves of two labels whose second halves
			// agree and read c, the identity where they agree and read another block, nothing between
			// labels whose second halves differ; and the mixed tensor of Φ mapped by it.
			{Name: "block", Text: "λa b:(num → num). " +
				"    COND(«payload»(a) = «payload»(b), " +
				"        COND(ϑ(s, «payload»(b)) = c, " +
				"            M(«tag»(a), «tag»(b)), " +
				"            COND(«tag»(a) = «tag»(b), R.one, R.zero)), " +
				"        R.zero)"},
			{Name: "lifted", Text: "site_map(R, s, «mixed»(Ψ).labels(s), «block», «mixed»(Φ))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		labelsAgree := ctx.Lemma(Statement{
			Binders: "∀Q:site_tensor(A, B). ∀ϑ:(B → (num → num) → C). ∀Φ Ω:(C → site_tensor(A, B)). ∀t:B.",
			Hypotheses: []string{
				"∀d:C. Ω(d).labels(t) = Φ(d).labels(t)",
			},
			Conclusion: "«mixedLabels»(Ω, t) = «mixedLabels»(Φ, t)",
		}, func(
			a *Argument,
			Q *Expr[SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Φ, Ω *Arrow[C, SiteTensor[A, B]],
			t *Expr[B],
			same Fact,
		) {
			a.Show(
				"every block carries the same labels at t",
				BySets(same))
		})

		pairHalves := ctx.Lemma(
			"∀u v:(num → num). «tag»(label_pair(u, v)) = u ∧ «payload»(label_pair(u, v)) = v",
			func(a *Argument, u, v *Arrow[Nat, Nat]) {
				a.Show(
					"a pair holds its first label at the even places and its second at the odd",
					Funext(),
					By(site_tensor.LabelPairEval))
			})

		labelParts := ctx.Lemma(Statement{
			Binders: "∀Q:site_tensor(A, B). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀Ω:(C → site_tensor(A, B)). " +
				"∀t:B. " +
				"∀w:(num → num).",
			Hypotheses: []string{
				"w ∈ «mixedLabels»(Ω, t)",
			},
			Conclusion: "«payload»(w) ∈ Q.labels(t) ∧ " +
				"«tag»(w) ∈ Ω(ϑ(t, «payload»(w))).labels(t) ∧ " +
				"w = label_pair(«tag»(w), «payload»(w))",
		}, func(
			a *Argument,
			Q *Expr[SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			Ω *Arrow[C, SiteTensor[A, B]],
			t *Expr[B],
			w *Arrow[Nat, Nat],
			inMixed Fact,
		) {
			q, l, paired := a.Obtain2As[Fun[Nat, Nat], Fun[Nat, Nat]](
				"w pairs a label l of the block a label q of Q reads with q",
				"∃q l:(num → num). q ∈ Q.labels(t) ∧ l ∈ Ω(ϑ(t, q)).labels(t) ∧ w = label_pair(l, q)",
				BySets(inMixed))
			parts := a.Conjuncts(
				paired,
				"q is a label of Q",
				"l is a label of q's block",
				"w is their pair")
			labelOfQ, labelOfBlock, isPair := parts[0], parts[1], parts[2]
			a.Show(
				"the halves of w are l and q",
				By(labelOfQ, labelOfBlock, isPair, At(pairHalves, l, q)))
		})

		silentCoeff := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀Q:site_tensor(A, B). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀κ:C. " +
				"∀Ω:(C → site_tensor(A, B)). " +
				"∀z:(B → num → num).",
			Hypotheses: []string{
				"∀d:C. site_tensor_on(R, J, Ω(d))",
				"Q.coeff(«payloads»(z)) = R.zero",
			},
			Conclusion: "«mixed»(Ω).coeff(z) = R.zero",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			Q *Expr[SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			κ *Expr[C],
			Ω *Arrow[C, SiteTensor[A, B]],
			z *Arrow2[B, Nat, Nat],
			onΩ, silent Fact,
		) {
			a.Show(
				"the coefficient at z is block κ's times Q's at the second halves of z, or zero",
				By(
					silent,
					onΩ,
					site_tensor.SiteCoeffDef,
					site_tensor.OnCoeffIn.Read(R),
					comm_ring.MulRightZeroOn.Read(R)))
		})

		wordCoefficient := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J S:set(B). " +
				"∀Q:site_tensor(A, B). " +
				"∀ϑ:(B → (num → num) → C). " +
				"∀κ c:C. " +
				"∀Φ Ψ:(C → site_tensor(A, B)). " +
				"∀s:B. " +
				"∀L:set(num → num). " +
				"∀M:((num → num) → (num → num) → A). " +
				"∀x:(B → num → num).",
			Hypotheses: []string{
				"site_tensor_on(R, J, Q)",
				"∀d:C. site_tensor_on(R, J, Φ(d))",
				"∀d:C. site_tensor_on(R, J, Ψ(d))",
				"∀d e:C. ∀t:B. t ∉ S ⇒ Ψ(d).labels(t) = Ψ(e).labels(t)",
				"∀z:(B → num → num). ∀t:B. t ∈ S ∧ Q.coeff(z) ≠ R.zero ⇒ ϑ(t, z(t)) = κ",
				"s ∈ J",
				"s ∈ S",
				"∀u v:(num → num). M(u, v) ∈ R.carrier",
				"Ψ(c) = site_map(R, s, L, M, Φ(c))",
				"∀d:C. d ≠ c ⇒ Ψ(d) = Φ(d)",
				"site_tensor_on(R, J, «mixed»(Φ))",
				"site_tensor_on(R, J, «mixed»(Ψ))",
				"∀u w:(num → num). «block»(u, w) ∈ R.carrier",
				"∀t:B. t ≠ s ⇒ «mixedLabels»(Ψ, t) = «mixedLabels»(Φ, t)",
				"«lifted».labels = «mixed»(Ψ).labels",
				"x ∈ «Words»(J, «mixed»(Ψ).labels)",
			},
			Conclusion: "«lifted».coeff(x) = «mixed»(Ψ).coeff(x)",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S *Expr[Set[B]],
			Q *Expr[SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			κ, c *Expr[C],
			Φ, Ψ *Arrow[C, SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			x *Arrow2[B, Nat, Nat],
			onQ, onΦ, onΨ, uniformΨ, controlled, active, activeS, entriesM, mapped, others, mixedΦOn, mixedΨOn, blockIn,
			agreeOff, liftedLabels, word Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			mixedΦ := a.TermAs[SiteTensor[A, B]]("«mixed»(Φ)")
			mixedΨ := a.TermAs[SiteTensor[A, B]]("«mixed»(Ψ)")
			xs := a.TermAs[Fun[Nat, Nat]]("x(s)")
			atSites := a.Have(
				"x reads a label of the mixed tensor of Ψ at every site",
				"∀t:B. x(t) ∈ «mixedLabels»(Ψ, t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					b.Show(
						"a word reads a label at every site",
						By(mixedΨOn, word, site_tensor.SiteLabelsDef, site_tensor.WordLabelAtSite.At(ops, J, mixedΨ, x, t)))
				}))
			rowSum := a.Have(
				"the map at s applies the row of the block matrix at x(s) to the mixed tensor of Φ",
				"«lifted».coeff(x) = "+
					"module_sum(R.add, "+
					"    R.zero, "+
					"    «mixed»(Φ).labels(s), "+
					"    λw:(num → num). «block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w)))",
				By(
					mixedΦOn,
					active,
					word,
					liftedLabels,
					site_tensor.SiteMapCoefficient.At(
						ops,
						J,
						mixedΦ,
						s,
						a.TermAs[Set[Fun[Nat, Nat]]]("«mixed»(Ψ).labels(s)"),
						a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«block»"),
						x)))
			xsParts := a.Conjuncts(
				GroupPremises(atSites.At(s), At(labelParts, Q, ϑ, Ψ, s, xs)),
				"the second half of x(s) is a label of Q",
				"its first half is a label of the block it reads, after the map",
				"x(s) is the pair of its halves")
			secondOfX, firstOfX, pairOfX := xsParts[0], xsParts[1], xsParts[2]
			termsIn := a.Have(
				"every term of the row lies in the ring",
				"∀w:(num → num). «block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w)) ∈ R.carrier",
				By(blockIn, mixedΦOn, site_tensor.OnCoeffIn.Read(R), comm_ring.MulIn.Read(R)))
			finiteMixed := a.Have(
				"the mixed tensor of Φ has finitely many labels at s",
				"finite(«mixed»(Φ).labels(s))",
				By(mixedΦOn, site_tensor.OnLabelsFinite))
			a.Cases(a.TermAs[Bool]("ϑ(s, «payload»(x(s))) = c"))
			a.When(
				"x(s) reads the block that is mapped",
				func(b *Argument, inBlock Fact) {
					q := b.TermAs[Fun[Nat, Nat]]("«payload»(x(s))")
					pairWith := b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
						"λu:(num → num). label_pair(u, «payload»(x(s)))")
					labelsΦc := b.TermAs[Set[Fun[Nat, Nat]]]("Φ(c).labels(s)")
					imageIn := b.Have(
						"a label of block c paired with the second half of x(s) is a label of the mixed tensor of Φ",
						"image(λu:(num → num). label_pair(u, «payload»(x(s))), Φ(c).labels(s)) ⊆ «mixed»(Φ).labels(s)",
						BySets(secondOfX, inBlock))
					injective := b.Have(
						"pairing with the second half of x(s) is one-to-one",
						"injective_on(Φ(c).labels(s), λu:(num → num). label_pair(u, «payload»(x(s))))",
						Simp(Fwd(functions.InjectiveOnDef)),
						Derive(func(e *Argument) {
							p := e.FixAs[Fun[Nat, Nat]]("p")
							r := e.FixAs[Fun[Nat, Nat]]("r")
							same := e.Assume()
							e.Show(
								"a pair determines its halves",
								By(same, site_tensor.LabelPairInjective.At(p, q, r, q)))
						}))
					offFibre := b.Have(
						"the block matrix has no entry at a label whose second half is not that of x(s)",
						Statement{
							Binders: "∀w:(num → num).",
							Hypotheses: []string{
								"w ∈ «mixed»(Φ).labels(s)",
								"w ∉ image(λu:(num → num). label_pair(u, «payload»(x(s))), Φ(c).labels(s))",
							},
							Conclusion: "«block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w)) = R.zero",
						},
						Derive(func(e *Argument) {
							w := e.FixAs[Fun[Nat, Nat]]("w")
							given := e.Conjuncts(
								e.Assume(),
								"w is a label of the mixed tensor of Φ at s",
								"w pairs no label of block c with the second half of x(s)")
							labelW, offBlock := given[0], given[1]
							wParts := e.Conjuncts(
								GroupPremises(e.Have(
									"w pairs a label of Q with one of the block it reads",
									"w ∈ «mixedLabels»(Φ, s)",
									By(labelW, site_tensor.SiteLabelsDef)), At(labelParts, Q, ϑ, Φ, s, w)),
								"the second half of w is a label of Q",
								"its first half is a label of the block it reads",
								"w is the pair of its halves")
							firstOfW, pairOfW := wParts[1], wParts[2]
							otherHalf := e.Have(
								"so the second half of w is not that of x(s)",
								"«payload»(w) ≠ «payload»(x(s))",
								By(offBlock, firstOfW, pairOfW, inBlock, set_basic.InImage.At(pairWith, labelsΦc, w)))
							noEntry := e.Have(
								"so the block matrix has no entry there",
								"«block»(x(s), w) = R.zero",
								By(otherHalf))
							e.Show(
								"a zero entry kills the term",
								By(
									noEntry,
									comm_ring.MulLeftZeroOn.Read(R).At(e.MemberOf[on.R](
										e.TermAs[A]("«mixed»(Φ).coeff(«updated»(x, s, w))"),
										e.Have(
											"the coefficient lies in the ring",
											"«mixed»(Φ).coeff(«updated»(x, s, w)) ∈ R.carrier",
											By(mixedΦOn, site_tensor.OnCoeffIn.Read(R)))))))
						}))
					finiteBlock := b.Have(
						"block c has finitely many labels at s",
						"finite(Φ(c).labels(s))",
						By(onΦ, site_tensor.OnLabelsFinite))
					fibre := b.Have(
						"the row runs over the pairs of a label of block c with the second half of x(s)",
						"module_sum(R.add, "+
							"    R.zero, "+
							"    «mixed»(Φ).labels(s), "+
							"    λw:(num → num). «block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w))) = "+
							"module_sum(R.add, "+
							"    R.zero, "+
							"    Φ(c).labels(s), "+
							"    λu:(num → num). "+
							"        «block»(x(s), label_pair(u, «payload»(x(s)))) * "+
							"        «mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))))",
						ByModuleSum(
							comm_ring.AddMonoidOn.Read(R),
							finiteMixed,
							finiteBlock,
							imageIn,
							injective,
							termsIn,
							offFibre))
					entry := b.Have(
						"on those pairs the block matrix is the row of M at the first half of x(s)",
						"∀u:(num → num). «block»(x(s), label_pair(u, «payload»(x(s)))) = M(«tag»(x(s)), u)",
						Derive(func(e *Argument) {
							u := e.FixAs[Fun[Nat, Nat]]("u")
							e.Show(
								"the second halves agree and read c",
								By(inBlock, At(pairHalves, u, q)))
						}))
					secondHalves := b.Have(
						"pairing at s with the second half of x(s) keeps the second halves of x",
						"∀u:(num → num). «payloads»(«updated»(x, s, label_pair(u, «payload»(x(s))))) = «payloads»(x)",
						Derive(func(e *Argument) {
							u := e.FixAs[Fun[Nat, Nat]]("u")
							e.Show(
								"at s the second half is that of x(s), elsewhere the word is x",
								Funext(),
								By(At(pairHalves, u, q)))
						}))
					b.Cases(b.TermAs[Bool]("Q.coeff(«payloads»(x)) = R.zero"))
					b.When(
						"Q vanishes at the second halves of x",
						func(e *Argument, silent Fact) {
							termZero := e.Have(
								"every term of the row vanishes with Q",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ∈ Φ(c).labels(s)"},
									Conclusion: "«block»(x(s), label_pair(u, «payload»(x(s)))) * " +
										"«mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))) = " +
										"R.zero",
								},
								Derive(func(f *Argument) {
									u := f.FixAs[Fun[Nat, Nat]]("u")
									f.Assume()
									updated := f.TermAs[Fun2[B, Nat, Nat]]("«updated»(x, s, label_pair(u, «payload»(x(s))))")
									coefficientZero := f.Have(
										"the coefficient of the mixed tensor of Φ there vanishes with Q's at the second halves of x",
										"«mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))) = R.zero",
										By(R, onΦ, silent, secondHalves.At(u), At(silentCoeff, ops, J, Q, ϑ, κ, Φ, updated)))
									paired := f.TermAs[Fun[Nat, Nat]]("label_pair(u, «payload»(x(s)))")
									f.Show(
										"a zero coefficient kills the term",
										By(
											coefficientZero,
											comm_ring.MulRightZeroOn.Read(R).At(f.MemberOf[on.R](
												f.TermAs[A]("«block»(x(s), label_pair(u, «payload»(x(s))))"),
												blockIn.At(xs, paired)))))
								}))
							rowZero := e.Have(
								"so the row is zero",
								"module_sum(R.add, "+
									"    R.zero, "+
									"    Φ(c).labels(s), "+
									"    λu:(num → num). "+
									"        «block»(x(s), label_pair(u, «payload»(x(s)))) * "+
									"        «mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s)))))) = "+
									"R.zero",
								ByModuleSum(comm_ring.AddMonoidOn.Read(R), finiteBlock, termZero))
							e.Show(
								"and so is the coefficient of the mixed tensor of Ψ at x",
								By(rowSum, fibre, rowZero, R, onΨ, silent, At(silentCoeff, ops, J, Q, ϑ, κ, Ψ, x)))
						})
					b.Otherwise(
						"Q does not vanish at the second halves of x",
						func(e *Argument, loud Fact) {
							onlyκ := e.Have(
								"so every site of S reads block κ",
								"∀t:B. t ∈ S ⇒ ϑ(t, «payload»(x(t))) = κ",
								By(loud, controlled))
							κIsC := e.Have(
								"and κ is c, the block x(s) reads",
								"κ = c",
								By(Normalized, onlyκ.At(s), activeS, inBlock))
							firstHalves := e.Have(
								"the first halves of x read labels of the mapped block at every site",
								"∀t:B. «tag»(x(t)) ∈ Ψ(c).labels(t)",
								Derive(func(f *Argument) {
									t := f.FixAs[B]("t")
									tParts := f.Conjuncts(
										GroupPremises(atSites.At(t), At(labelParts, Q, ϑ, Ψ, t, f.TermAs[Fun[Nat, Nat]]("x(t)"))),
										"the second half of x(t) is a label of Q",
										"its first half is a label of the block it reads",
										"x(t) is the pair of its halves")
									firstAtT := tParts[1]
									f.Cases(f.TermAs[Bool]("t ∈ S"))
									f.When(
										"at a site of S x reads block κ, which is c",
										func(g *Argument, inS Fact) {
											g.Show(
												"its first half is a label of that block",
												By(firstAtT, onlyκ.At(t), inS, κIsC))
										})
									f.Otherwise(
										"off S all blocks carry the same labels",
										func(g *Argument, outS Fact) {
											g.Show(
												"its first half is a label of every block",
												By(firstAtT, outS, uniformΨ))
										})
								}))
							evens := e.TermAs[Fun2[B, Nat, Nat]]("«tags»(x)")
							evensWord := e.Have(
								"so they form a word of the mapped block",
								"«tags»(x) ∈ «Words»(J, Ψ(c).labels)",
								By(
									onΨ,
									firstHalves,
									site_tensor.LabelledWordOnSites.At(ops, J, e.TermAs[SiteTensor[A, B]]("Ψ(c)"), evens)))
							mappedRow := e.Have(
								"the mapped block applies the row of M at the first half of x(s) to block c",
								"Ψ(c).coeff(«tags»(x)) = "+
									"module_sum(R.add, "+
									"    R.zero, "+
									"    Φ(c).labels(s), "+
									"    λu:(num → num). M(«tag»(x(s)), u) * Φ(c).coeff(«updated»(«tags»(x), s, u)))",
								mapped.Rw(),
								By(
									onΦ,
									active,
									evensWord,
									mapped,
									site_tensor.SiteMapCoefficient.At(
										ops,
										J,
										e.TermAs[SiteTensor[A, B]]("Φ(c)"),
										s,
										L,
										M,
										evens)))
							pointwise := e.Have(
								"each term of the row is the entry of M times block c's coefficient and Q's",
								Statement{
									Binders:    "∀u:(num → num).",
									Hypotheses: []string{"u ∈ Φ(c).labels(s)"},
									Conclusion: "«block»(x(s), label_pair(u, «payload»(x(s)))) * " +
										"«mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))) = " +
										"M(«tag»(x(s)), u) * Φ(c).coeff(«updated»(«tags»(x), s, u)) * Q.coeff(«payloads»(x))",
								},
								Derive(func(f *Argument) {
									u := f.FixAs[Fun[Nat, Nat]]("u")
									inBlockLabels := f.Assume()
									updatedWord := f.Have(
										"x paired at s with u reads a label of the mixed tensor of Φ at every site",
										"∀t:B. «updated»(x, s, label_pair(u, «payload»(x(s))), t) ∈ «mixedLabels»(Φ, t)",
										Derive(func(g *Argument) {
											t := g.FixAs[B]("t")
											g.Cases(g.TermAs[Bool]("t = s"))
											g.When(
												"at s it pairs u with the second half of x(s)",
												func(h *Argument, here Fact) {
													h.Show(
														"u is a label of block c, the block the second half reads",
														BySets(here, inBlockLabels, secondOfX, inBlock))
												})
											g.Otherwise(
												"elsewhere it is x, whose labels there are those of Φ",
												func(h *Argument, there Fact) {
													h.Show(
														"off s the mixed tensors of Φ and Ψ carry the same labels",
														By(there, atSites.At(t), agreeOff.At(t)))
												})
										}))
									firstUpdated := f.Have(
										"its first halves are those of x with u at s",
										"«tags»(«updated»(x, s, label_pair(u, «payload»(x(s))))) = «updated»(«tags»(x), s, u)",
										Funext(),
										By(At(pairHalves, u, q)))
									coefficient := f.Have(
										"the coefficient there is block c's at the first halves times Q's at x's second halves",
										"«mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))) = "+
											"Φ(c).coeff(«updated»(«tags»(x), s, u)) * Q.coeff(«payloads»(x))",
										By(updatedWord, firstUpdated, secondHalves.At(u), κIsC, site_tensor.SiteCoeffDef))
									entryM := f.MemberOf[on.R](
										f.TermAs[A]("M(«tag»(x(s)), u)"),
										entriesM.At(f.TermAs[Fun[Nat, Nat]]("«tag»(x(s))"), u))
									entryΦ := f.MemberOf[on.R](
										f.TermAs[A]("Φ(c).coeff(«updated»(«tags»(x), s, u))"),
										f.Have(
											"block c's coefficient lies in the ring",
											"Φ(c).coeff(«updated»(«tags»(x), s, u)) ∈ R.carrier",
											By(onΦ, site_tensor.OnCoeffIn.Read(R))))
									entryQ := f.MemberOf[on.R](
										f.TermAs[A]("Q.coeff(«payloads»(x))"),
										f.Have(
											"and so does Q's",
											"Q.coeff(«payloads»(x)) ∈ R.carrier",
											By(onQ, site_tensor.OnCoeffIn.Read(R))))
									f.Show(
										"regroup the entry of M with the two coefficients",
										By(
											entry.At(u),
											coefficient,
											ring.MulAssocOn.Read(comm_ring.RingOn.Read(R)).At(entryM, entryΦ, entryQ)))
								}))
							e.Show(
								"the row is that of the mapped block times Q's coefficient",
								CalcEq(
									Leg(
										e.TermAs[A]("module_sum(R.add, "+
											"    R.zero, "+
											"    «mixed»(Φ).labels(s), "+
											"    λw:(num → num). «block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w)))"),
										"the map at s applies the row of the block matrix at x(s)",
										By(rowSum)),
									Leg(
										e.TermAs[A]("module_sum(R.add, "+
											"    R.zero, "+
											"    Φ(c).labels(s), "+
											"    λu:(num → num). "+
											"        «block»(x(s), label_pair(u, «payload»(x(s)))) * "+
											"        «mixed»(Φ).coeff(«updated»(x, s, label_pair(u, «payload»(x(s))))))"),
										"the row runs over the pairs with the second half of x(s)",
										By(fibre)),
									Leg(
										e.TermAs[A]("module_sum(R.add, "+
											"    R.zero, "+
											"    Φ(c).labels(s), "+
											"    λu:(num → num). "+
											"        M(«tag»(x(s)), u) * Φ(c).coeff(«updated»(«tags»(x), s, u)) * Q.coeff(«payloads»(x)))"),
										"each term is the entry of M times block c's coefficient and Q's",
										ByModuleSum(pointwise)),
									Leg(
										e.TermAs[A]("module_sum(R.add, "+
											"    R.zero, "+
											"    Φ(c).labels(s), "+
											"    λu:(num → num). M(«tag»(x(s)), u) * Φ(c).coeff(«updated»(«tags»(x), s, u))) * "+
											"Q.coeff(«payloads»(x))"),
										"Q's coefficient comes out of the sum",
										ByModuleSum(
											R,
											finiteBlock,
											entriesM,
											onΦ,
											onQ,
											site_tensor.OnCoeffIn.Read(R),
											comm_ring.MulIn.Read(R))),
									Leg(
										e.TermAs[A]("Ψ(c).coeff(«tags»(x)) * Q.coeff(«payloads»(x))"),
										"the sum is the mapped block's row",
										By(mappedRow)),
									FinalLeg(
										"the coefficient of the mixed tensor of Ψ at x, block κ being c",
										By(atSites, κIsC, site_tensor.SiteCoeffDef))))
						})
				})
			a.Otherwise(
				"x(s) reads another block, on which the block matrix is the identity",
				func(b *Argument, outBlock Fact) {
					xsInΦ := b.Have(
						"x(s) is a label of the mixed tensor of Φ: the block it reads is not mapped",
						"x(s) ∈ «mixed»(Φ).labels(s)",
						BySets(secondOfX, firstOfX, pairOfX, outBlock, others.At(b.TermAs[C]("ϑ(s, «payload»(x(s)))"))))
					offDiagonal := b.Have(
						"the block matrix has no entry off the label x(s)",
						Statement{
							Binders: "∀w:(num → num).",
							Hypotheses: []string{
								"w ∈ «mixed»(Φ).labels(s)",
								"w ≠ x(s)",
							},
							Conclusion: "«block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w)) = R.zero",
						},
						Derive(func(e *Argument) {
							w := e.FixAs[Fun[Nat, Nat]]("w")
							given := e.Conjuncts(
								e.Assume(),
								"w is a label of the mixed tensor of Φ at s",
								"w is not x(s)")
							labelW, offDiagonalW := given[0], given[1]
							wParts := e.Conjuncts(
								GroupPremises(e.Have(
									"w pairs a label of Q with one of the block it reads",
									"w ∈ «mixedLabels»(Φ, s)",
									By(labelW, site_tensor.SiteLabelsDef)), At(labelParts, Q, ϑ, Φ, s, w)),
								"the second half of w is a label of Q",
								"its first half is a label of the block it reads",
								"w is the pair of its halves")
							pairOfW := wParts[2]
							zeroEntry := e.Have(
								"the block matrix has no entry between x(s) and w",
								"«block»(x(s), w) = R.zero",
								Derive(func(f *Argument) {
									f.Cases(f.TermAs[Bool]("«payload»(w) = «payload»(x(s))"))
									f.When(
										"w has the second half of x(s), so another first half",
										func(g *Argument, sameOdd Fact) {
											otherEven := g.Have(
												"the first halves differ, two labels with the same halves being equal",
												"«tag»(w) ≠ «tag»(x(s))",
												By(sameOdd, offDiagonalW, pairOfW, pairOfX))
											g.Show(
												"the block x(s) reads is not mapped, and the identity has no entry off its diagonal",
												By(sameOdd, otherEven, outBlock))
										})
									f.Otherwise(
										"there is no entry between labels with different second halves",
										func(g *Argument, otherOdd Fact) {
											g.Show(
												"the block matrix vanishes there",
												By(otherOdd))
										})
								}))
							e.Show(
								"a zero entry kills the term",
								By(
									zeroEntry,
									comm_ring.MulLeftZeroOn.Read(R).At(e.MemberOf[on.R](
										e.TermAs[A]("«mixed»(Φ).coeff(«updated»(x, s, w))"),
										e.Have(
											"the coefficient lies in the ring",
											"«mixed»(Φ).coeff(«updated»(x, s, w)) ∈ R.carrier",
											By(mixedΦOn, site_tensor.OnCoeffIn.Read(R)))))))
						}))
					single := b.Have(
						"so the row reduces to the label x(s)",
						"module_sum(R.add, "+
							"    R.zero, "+
							"    «mixed»(Φ).labels(s), "+
							"    λw:(num → num). «block»(x(s), w) * «mixed»(Φ).coeff(«updated»(x, s, w))) = "+
							"«block»(x(s), x(s)) * «mixed»(Φ).coeff(«updated»(x, s, x(s)))",
						ByModuleSum(comm_ring.AddMonoidOn.Read(R), finiteMixed, xsInΦ, termsIn, offDiagonal))
					unchanged := b.Have(
						"x with its own label at s is x",
						"«updated»(x, s, x(s)) = x",
						Funext(),
						Derive(func(e *Argument) {
							e.FixAs[B]("t")
							e.Cases(e.TermAs[Bool]("t = s"))
							e.When(
								"at s it reads x(s)",
								func(f *Argument, here Fact) {
									f.Show(
										"x(s) is x(t)",
										By(Normalized, here))
								})
							e.Otherwise(
								"elsewhere it reads x",
								func(f *Argument, there Fact) {
									f.Show(
										"x(t) itself",
										By(there))
								})
						}))
					wordOfΦ := b.Have(
						"x reads a label of the mixed tensor of Φ at every site",
						"∀t:B. x(t) ∈ «mixedLabels»(Φ, t)",
						Derive(func(e *Argument) {
							t := e.FixAs[B]("t")
							e.Cases(e.TermAs[Bool]("t = s"))
							e.When(
								"at s",
								func(f *Argument, here Fact) {
									f.Show(
										"x(s) is a label of the mixed tensor of Φ",
										By(here, xsInΦ, site_tensor.SiteLabelsDef))
								})
							e.Otherwise(
								"elsewhere the mixed tensors of Φ and Ψ carry the same labels",
								func(f *Argument, there Fact) {
									f.Show(
										"x(t) is a label of the mixed tensor of Ψ",
										By(there, atSites.At(t), agreeOff.At(t)))
								})
						}))
					sameBlock := b.Have(
						"where Q does not vanish at the second halves of x, "+
							"block κ is the one x(s) reads, which is not mapped",
						"Q.coeff(«payloads»(x)) ≠ R.zero ⇒ Ψ(κ) = Φ(κ)",
						By(controlled.At(b.TermAs[Fun2[B, Nat, Nat]]("«payloads»(x)"), s), activeS, outBlock, others.At(κ)))
					diagonal := b.Have(
						"the block matrix has the entry one at x(s), the block it reads not being mapped",
						"«block»(x(s), x(s)) = R.one",
						By(outBlock))
					rowValue := b.Have(
						"so the row is the coefficient of the mixed tensor of Φ at x",
						"«lifted».coeff(x) = «mixed»(Φ).coeff(x)",
						By(
							rowSum,
							single,
							diagonal,
							unchanged,
							ring.OneMulOn.Read(comm_ring.RingOn.Read(R)).At(b.MemberOf[on.R](
								b.TermAs[A]("«mixed»(Φ).coeff(x)"),
								b.Have(
									"which lies in the ring",
									"«mixed»(Φ).coeff(x) ∈ R.carrier",
									By(mixedΦOn, site_tensor.OnCoeffIn.Read(R)))))))
					valueΦ := b.Have(
						"at x the mixed tensor of Φ has block κ's coefficient times Q's",
						"«mixed»(Φ).coeff(x) = Φ(κ).coeff(«tags»(x)) * Q.coeff(«payloads»(x))",
						By(wordOfΦ, site_tensor.SiteCoeffDef))
					valueΨ := b.Have(
						"and that of Ψ the same with Ψ's block κ",
						"«mixed»(Ψ).coeff(x) = Ψ(κ).coeff(«tags»(x)) * Q.coeff(«payloads»(x))",
						By(atSites, site_tensor.SiteCoeffDef))
					b.Cases(b.TermAs[Bool]("Q.coeff(«payloads»(x)) = R.zero"))
					b.When(
						"Q vanishes at the second halves of x",
						func(e *Argument, silent Fact) {
							e.Show(
								"both coefficients vanish with Q's",
								By(
									rowValue,
									R,
									onΦ,
									onΨ,
									silent,
									At(silentCoeff, ops, J, Q, ϑ, κ, Φ, x),
									At(silentCoeff, ops, J, Q, ϑ, κ, Ψ, x)))
						})
					b.Otherwise(
						"Q does not vanish there, so block κ is not mapped",
						func(e *Argument, loud Fact) {
							e.Show(
								"the two blocks κ agree",
								By(rowValue, valueΦ, valueΨ, sameBlock, loud))
						})
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J, S *Expr[Set[B]],
			Q *Expr[SiteTensor[A, B]],
			ϑ *Arrow2[B, Fun[Nat, Nat], C],
			κ, c *Expr[C],
			Φ, Ψ *Arrow[C, SiteTensor[A, B]],
			s *Expr[B],
			L *Expr[Set[Fun[Nat, Nat]]],
			M *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], A],
			onQ, onΦ, uniformΦ, controlled, within, activeS, finiteL, entriesM, mapped, others Fact,
		) {
			ops := a.TermAs[RingOps[A]]("R")
			active := a.Have(
				"s is a site of J",
				"s ∈ J",
				BySets(within, activeS))
			mixedΨ := a.TermAs[SiteTensor[A, B]]("«mixed»(Ψ)")
			lifted := a.TermAs[SiteTensor[A, B]]("«lifted»")
			onΨ := a.Have(
				"every block after the map is a tensor on J",
				"∀d:C. site_tensor_on(R, J, Ψ(d))",
				Derive(func(b *Argument) {
					d := b.FixAs[C]("d")
					b.Cases(b.TermAs[Bool]("d = c"))
					b.When(
						"the mapped block",
						func(e *Argument, here Fact) {
							e.Show(
								"a site map keeps a tensor on J",
								By(here, mapped, onΦ, active, finiteL, entriesM, site_tensor.MapOn.Read(R)))
						})
					b.Otherwise(
						"another block, unchanged",
						func(e *Argument, other Fact) {
							e.Show(
								"Φ(d) lies on J",
								By(other, others.At(d), onΦ))
						})
				}))
			mixedΦOn := a.Have(
				"the mixed tensor of Φ lies on J",
				"site_tensor_on(R, J, «mixed»(Φ))",
				By(R, onQ, onΦ, At(site_tensor.MixedTensorOn, ops, J, Q, ϑ, κ, Φ)))
			mixedΨOn := a.Have(
				"and so does that of Ψ",
				"site_tensor_on(R, J, «mixed»(Ψ))",
				By(R, onQ, onΨ, At(site_tensor.MixedTensorOn, ops, J, Q, ϑ, κ, Ψ)))
			blockIn := a.Have(
				"the block matrix has its entries in the ring",
				"∀u w:(num → num). «block»(u, w) ∈ R.carrier",
				By(entriesM, comm_ring.ZeroIn.Read(R), comm_ring.OneIn.Read(R)))
			mapLabels := a.Have(
				"a site map at s keeps the labels at the other sites",
				Statement{
					Binders:    "∀T:site_tensor(A, B). ∀X:set(num → num). ∀N:((num → num) → (num → num) → A). ∀t:B.",
					Hypotheses: []string{"t ≠ s"},
					Conclusion: "site_map(R, s, X, N, T).labels(t) = T.labels(t)",
				},
				By(site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
			kept := a.Have(
				"away from s every block keeps its labels",
				"∀d:C. ∀t:B. t ≠ s ⇒ Ψ(d).labels(t) = Φ(d).labels(t)",
				Derive(func(b *Argument) {
					d := b.FixAs[C]("d")
					b.FixAs[B]("t")
					away := b.Assume()
					b.Cases(b.TermAs[Bool]("d = c"))
					b.When(
						"the mapped block keeps its labels away from s",
						func(e *Argument, here Fact) {
							e.Show(
								"Ψ(c) is Φ(c) mapped at s",
								By(here, mapped, away, mapLabels))
						})
					b.Otherwise(
						"another block is unchanged",
						func(e *Argument, other Fact) {
							e.Show(
								"Ψ(d) is Φ(d)",
								By(Normalized, other, others.At(d)))
						})
				}))
			uniformΨ := a.Have(
				"off S the blocks after the map carry one format, as they do before it",
				"∀d e:C. ∀t:B. t ∉ S ⇒ Ψ(d).labels(t) = Ψ(e).labels(t)",
				By(kept, uniformΦ, activeS))
			mapLabelsAt := a.Have(
				"a site map at s takes the given labels there",
				"∀T:site_tensor(A, B). ∀X:set(num → num). ∀N:((num → num) → (num → num) → A). "+
					"    site_map(R, s, X, N, T).labels(s) = X",
				By(site_tensor.SiteMapDef, site_tensor.SiteLabelsDef))
			agreeOff := a.Have(
				"off s the mixed tensors of Φ and Ψ carry the same labels",
				"∀t:B. t ≠ s ⇒ «mixedLabels»(Ψ, t) = «mixedLabels»(Φ, t)",
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					away := b.Assume()
					b.Show(
						"every block carries the same labels at t before and after the map",
						By(kept, away, At(labelsAgree, Q, ϑ, Φ, Ψ, t)))
				}))
			liftedLabels := a.Have(
				"the lifted map carries the labels of the mixed tensor of Ψ",
				"«lifted».labels = «mixed»(Ψ).labels",
				Funext(),
				Derive(func(b *Argument) {
					t := b.FixAs[B]("t")
					b.Cases(b.TermAs[Bool]("t = s"))
					b.When(
						"at s the map takes the labels of the mixed tensor of Ψ",
						func(e *Argument, here Fact) {
							e.Show(
								"read the labels at s",
								here.Rw(),
								By(mapLabelsAt))
						})
					b.Otherwise(
						"elsewhere it keeps those of the mixed tensor of Φ, which agree",
						func(e *Argument, there Fact) {
							e.Show(
								"off s the labels are those of Φ's mixed tensor, which are Ψ's",
								By(
									there,
									mapLabels.At(a.TermAs[SiteTensor[A, B]]("«mixed»(Φ)")),
									agreeOff.At(t),
									site_tensor.SiteLabelsDef))
						})
				}))
			liftedOn := a.Have(
				"the lifted map lies on J",
				"site_tensor_on(R, J, «lifted»)",
				By(
					mixedΦOn,
					active,
					At(site_tensor.OnLabelsFinite.Read(mixedΨOn), s),
					blockIn,
					site_tensor.MapOn.Read(R)))
			sameCoefficients := a.Have(
				"and the coefficients of the mixed tensor of Ψ",
				"«lifted».coeff = «mixed»(Ψ).coeff",
				Funext(),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun2[B, Nat, Nat]]("x")
					b.Cases(b.TermAs[Bool]("x ∈ «Words»(J, «mixed»(Ψ).labels)"))
					b.When(
						"at a word",
						func(e *Argument, isWord Fact) {
							e.Show(
								"compare the coefficients at the word",
								By(
									R,
									onQ,
									onΦ,
									onΨ,
									uniformΨ,
									controlled,
									active,
									activeS,
									entriesM,
									mapped,
									others,
									mixedΦOn,
									mixedΨOn,
									blockIn,
									agreeOff,
									liftedLabels,
									isWord,
									At(wordCoefficient, ops, J, S, Q, ϑ, κ, c, Φ, Ψ, s, L, M, x)))
						})
					b.Otherwise(
						"off the words both coefficients vanish",
						func(e *Argument, notWord Fact) {
							notLifted := e.Have(
								"it is no word of the lifted map either, which has the same labels",
								"x ∉ «Words»(J, «lifted».labels)",
								By(notWord, liftedLabels))
							e.Show(
								"a tensor on J has no coefficient off its words",
								By(
									notWord,
									notLifted,
									At(site_tensor.OnOffChoiceZero.Read(mixedΨOn), x),
									At(site_tensor.OnOffChoiceZero.Read(liftedOn), x)))
						})
				}))
			a.Show(
				"tensors with the same labels and coefficients are equal",
				By(liftedLabels, sameCoefficients, At(site_tensor.SiteTensorData.Ext, lifted, mixedΨ)))
		})
	}),
})}
