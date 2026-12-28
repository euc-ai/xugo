package slab_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_recode"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// FullConfigurationsRecode — recoding the sockets of a knit keeps the balanced sets of its full
// records: when the full socket of a full record pairs each half of the socket below it with a
// label, a set of full records balances on the full sockets over the recoded sockets exactly when
// it balances on the full sockets themselves. The full socket over the recoded socket is the full
// socket coded by the code of its two halves beside the label, and that coding is one-to-one on
// the full sockets and their reverses, the coding below being one-to-one on the sockets of the
// records and their reverses and the label being read off the code; so this is
// ConfigurationsRecode at the full records.
var FullConfigurationsRecode = fullConfigurationsRecodeThm{family.Add(registry.ProofEntry{
	Name: "FullConfigurationsRecode",
	Key:  "prop_67df3f6e46034b49",
	Reading: "R holds the records of a knit with sockets σ, and ν codes the sockets of R " +
		"and their reverses one-to-one; «coded» is the socket of KnitRecode. F holds the " +
		"full records: the full record q lies over the record π(q) and carries at the port p " +
		"the label ℓ(q, p) and the full socket χ(q, p), the two halves of the socket of π(q) " +
		"each paired with that label. «above» is the full socket read over the recoded socket.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀σ:(A → num → prod(B, B)). " +
			"∀ν:(prod(B, B) → C). " +
			"∀F:set(E). " +
			"∀π:(E → A). " +
			"∀ℓ:(E → num → num). " +
			"∀χ:(E → num → prod(prod(B, num), prod(B, num))). " +
			"∀S:set(E).",
		Hypotheses: []string{
			"image(π, F) ⊆ R",
			"S ⊆ F",
			"injective_on(«sockets»(R), ν)",
			"∀q:E. ∀p:num. χ(q, p) = ((fst(σ(π(q), p)), ℓ(q, p)), (snd(σ(π(q), p)), ℓ(q, p)))",
		},
		Conclusion: "disk_balanced(S, «above», λj:E. 1) ⇔ disk_balanced(S, χ, λj:E. 1)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "λX:set(A). " +
				"    {σ(j, p) | j:A, p:num | j ∈ X ∧ p < 4} ∪ {pair_swap(σ(j, p)) | j:A, p:num | j ∈ X ∧ p < 4}"},
			{Name: "coded", Text: "λj:A. λp:num. (ν(σ(j, p)), ν(pair_swap(σ(j, p))))"},
			{Name: "above", Text: "λj:E. λp:num. " +
				"    ((fst(«coded»(π(j), p)), ℓ(j, p)), (snd(«coded»(π(j), p)), ℓ(j, p)))"},
			{Name: "full sockets", Text: "{χ(j, p) | j:E, p:num | j ∈ F ∧ p < 4} ∪ " +
				"{pair_swap(χ(j, p)) | j:E, p:num | j ∈ F ∧ p < 4}"},
			{Name: "halves", Text: "λk:prod(prod(B, num), prod(B, num)). " +
				"    (ν((fst(fst(k)), fst(snd(k)))), snd(fst(k)))"},
		},
	},
		func(
			a *Argument,
			R *Expr[Set[A]],
			σ *Arrow2[A, Nat, Prod[B, B]],
			ν *Arrow[Prod[B, B], C],
			F *Expr[Set[E]],
			π *Arrow[E, A],
			ℓ *Arrow2[E, Nat, Nat],
			χ *Arrow2[E, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]],
			S *Expr[Set[E]],
			over, inside, coding, paired Fact,
		) {
			below := a.Have(
				"a full record lies over a record of R",
				"∀j:E. j ∈ F ⇒ π(j) ∈ R",
				BySets(over))
			shaped := a.Have(
				"a full socket or its reverse pairs the halves of a socket of R, or of its reverse, with one label",
				Statement{
					Binders: "∀k:prod(prod(B, num), prod(B, num)).",
					Hypotheses: []string{
						"k ∈ «full sockets»",
					},
					Conclusion: "∃a b:B. ∃l:num. k = ((a, l), (b, l)) ∧ (a, b) ∈ «sockets»(R)",
				},
				Derive(func(d *Argument) {
					d.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("k")
					member := d.Assume()
					either := d.Have(
						"k is the full socket of a port of a full record, or its reverse",
						"(∃j:E. ∃p:num. j ∈ F ∧ p < 4 ∧ k = χ(j, p)) ∨ "+
							"(∃j:E. ∃p:num. j ∈ F ∧ p < 4 ∧ k = pair_swap(χ(j, p)))",
						BySets(member))
					d.Show(
						"either way its halves are those of a socket of R or of its reverse",
						either.SplitDisj(
							LeftHolds(
								"the full socket of a port pairs the halves of the socket below it, in their order",
								Given(func(c *Argument, direct Fact) {
									j, p, at := c.Unpack2As[E, Nat](direct, "j", "p")
									socket := c.TermAs[Prod[B, B]]("σ(π(j), p)")
									c.Take(c.TermAs[B]("fst(σ(π(j), p))"))
									c.Take(c.TermAs[B]("snd(σ(π(j), p))"))
									c.Take(c.TermAs[Nat]("ℓ(j, p)"))
									c.Show(
										"and those halves are the socket of the record below",
										BySets(
											paired.At(j, p),
											below.At(j),
											at,
											At(pairs.PairEta.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()), socket)))
								})),
							RightHolds(
								"its reverse pairs them in the other order",
								Given(func(c *Argument, reversed Fact) {
									j, p, at := c.Unpack2As[E, Nat](reversed, "j", "p")
									c.Take(c.TermAs[B]("snd(σ(π(j), p))"))
									c.Take(c.TermAs[B]("fst(σ(π(j), p))"))
									c.Take(c.TermAs[Nat]("ℓ(j, p)"))
									c.Show(
										"and those halves are the reverse of the socket of the record below",
										BySets(
											paired.At(j, p),
											below.At(j),
											at,
											At(pairs.PairSwapDef, c.TermAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("χ(j, p)")),
											At(pairs.PairSwapDef, c.TermAs[Prod[B, B]]("σ(π(j), p)")),
											pairs.Fst.Inst(TypeBinder.BindA[Prod[B, Nat]](), TypeBinder.BindB[Prod[B, Nat]]()),
											pairs.Snd.Inst(TypeBinder.BindA[Prod[B, Nat]](), TypeBinder.BindB[Prod[B, Nat]]()),
											pairs.Fst,
											pairs.Snd))
								}))))
				}))
			apart := a.Have(
				"the code of the halves beside the label tells the full sockets and their reverses apart",
				Statement{
					Binders: "∀x y:prod(prod(B, num), prod(B, num)).",
					Hypotheses: []string{
						"x ∈ «full sockets»",
						"y ∈ «full sockets»",
						"«halves»(x) = «halves»(y)",
					},
					Conclusion: "x = y",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("x")
					y := d.FixAs[Prod[Prod[B, Nat], Prod[B, Nat]]]("y")
					given := d.Conjuncts(
						d.Assume(),
						"x is a full socket or a reverse",
						"so is y",
						"and they have the same code")
					xFull, yFull, sameCode := given[0], given[1], given[2]
					a0, b0, l0, xShape := d.Unpack3As[B, B, Nat](GroupPremises(xFull, shaped.At(x)), "a", "b", "l")
					u0, v0, m0, yShape := d.Unpack3As[B, B, Nat](GroupPremises(yFull, shaped.At(y)), "u", "v", "m")
					xIs := d.Conjuncts(
						xShape,
						"x pairs a and b with the label l",
						"and (a, b) is a socket of R or a reverse")
					xPairs, xSocket := xIs[0], xIs[1]
					yIs := d.Conjuncts(
						yShape,
						"y pairs u and v with the label m",
						"and (u, v) is a socket of R or a reverse")
					yPairs, ySocket := yIs[0], yIs[1]
					d.Do(xPairs.Rw())
					d.Do(yPairs.Rw())
					codes := d.Simplified(sameCode, Fwd(pairs.Fst), Fwd(pairs.Snd))
					d.Show(
						"equal codes and labels give equal halves, ν being "+
							"one-to-one on the sockets of R and their reverses",
						By(
							codes,
							coding,
							xSocket,
							ySocket,
							At(
								functions.InjectiveOnDef.Inst(TypeBinder.BindA[Prod[B, B]](), TypeBinder.BindB[C]()),
								d.TermAs[Set[Prod[B, B]]]("«sockets»(R)"),
								ν),
							At(
								pairs.PairEq.Inst(TypeBinder.BindA[C](), TypeBinder.BindB[Nat]()),
								d.TermAs[C]("ν((a, b))"),
								l0,
								d.TermAs[C]("ν((u, v))"),
								m0),
							At(pairs.PairEq.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[B]()), a0, b0, u0, v0)))
				}))
			halves := a.TermAs[Fun[Prod[Prod[B, Nat], Prod[B, Nat]], Prod[C, Nat]]]("«halves»")
			injective := a.Have(
				"so that coding is one-to-one on the full sockets and their reverses",
				"injective_on(«full sockets», «halves»)",
				By(
					apart,
					At(
						functions.InjectiveOnDef.Inst(
							TypeBinder.BindA[Prod[Prod[B, Nat], Prod[B, Nat]]](), TypeBinder.BindB[Prod[C, Nat]]()),
						a.TermAs[Set[Prod[Prod[B, Nat], Prod[B, Nat]]]]("«full sockets»"),
						halves)))
			recoded := a.Simplified(
				GroupPremises(inside, injective, At(knit_recode.ConfigurationsRecode, F, S, χ, halves)),
				Fwd(paired),
				Fwd(pairs.PairSwapDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd),
				Fwd(pairs.PairEta))
			a.Show(
				"the full sockets coded by their halves are the full sockets over the "+
					"recoded sockets, so this is ConfigurationsRecode at the full records",
				Simp(Fwd(paired), Fwd(pairs.PairSwapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(recoded))
		}),
})}
