package representative_host

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type (
	realSequence = Fun[Nat, Real]
	realArray    = Fun2[Nat, Nat, Real]
	treeData     = Prod[Fun[Nat, Nat], realArray]
	labelledTree = Prod[Nat, treeData]
)

// RepresentativeHost chooses representatives inside the carrier and encodes
// countable arrays and labelled tree data as real sequences.
var RepresentativeHost = representativeHostThm{family.Add(registry.ProofEntry{
	Name: "RepresentativeHost",
	Key:  "prop_e5193eb8671b37e5",
	Reading: "Subsets of the real sequence space admit representatives for equivalence classes in " +
		"the same space. Countable sequences and finite labelled trees on this carrier also fit in it.",
	Build: family.Sections(Statement{
		Binders: "∀X:set(num → real). ∀E:((num → real) → (num → real) → bool).",
		Hypotheses: []string{
			"∀x:(num → real). x ∈ X ⇒ E(x, x)",
			"∀x y z:(num → real). x ∈ X ∧ y ∈ X ∧ z ∈ X ∧ E(x, y) ∧ E(x, z) ⇒ E(y, z)",
		},
		Conclusion: "(∃r:((num → real) → num → real). " +
			"    (∀x:(num → real). x ∈ X ⇒ r(x) ∈ X ∧ E(x, r(x)) ∧ r(r(x)) = r(x)) ∧ " +
			"    (∀x y:(num → real). x ∈ X ∧ y ∈ X ⇒ (E(x, y) ⇔ r(x) = r(y)))) ∧ " +
			"(∃c:((num → num → real) → num → real). injective_on(𝕌, c)) ∧ " +
			"(∃c:(prod(num, prod(num → num, num → num → real)) → num → real). injective_on(𝕌, c))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			arrayCodes := ctx.Lemma(
				"∃c:((num → num → real) → num → real). injective_on(𝕌, c)",
				proveArrayEncoding,
			)
			treeCodes := ctx.Lemma(
				"∃c:(prod(num, prod(num → num, num → num → real)) → num → real). injective_on(𝕌, c)",
				func(a *Argument) { proveTreeEncoding(a, arrayCodes) },
			)
			return ctx.Theorem(headline, func(
				a *Argument,
				X *Expr[Set[realSequence]],
				E *Arrow2[realSequence, realSequence, Bool],
				reflexive, commonSource Fact,
			) {
				a.Show(
					"representatives and encodings for the sequence carrier",
					SplitConj(
						Case(
							"representatives and countable arrays",
							SplitConj(
								Case(
									"choose one representative per class",
									Derive(func(b *Argument) {
										proveRepresentatives(b, reflexive, commonSource)
									})),
								Case(
									"encode countable arrays",
									By(arrayCodes)),
							),
						),
						Case(
							"encode labelled tree data",
							By(treeCodes)),
					),
				)
			})
		}),
})}

func proveRepresentatives(a *Argument, reflexive, commonSource Fact) {
	symmetric := a.Have(
		"reflexivity and the common source rule give symmetry",
		"∀x y:(num → real). x ∈ X ∧ y ∈ X ∧ E(x, y) ⇒ E(y, x)",
		Derive(func(b *Argument) {
			x, y := b.FixAs[realSequence]("x"), b.FixAs[realSequence]("y")
			related := b.Assume()
			b.Show(
				"apply the common source rule to the arrows from x to y and x",
				By(related, reflexive.At(x), commonSource.At(x, y, x)))
		}))
	transitive := a.Have(
		"reverse the first arrow to obtain transitivity",
		"∀x y z:(num → real). x ∈ X ∧ y ∈ X ∧ z ∈ X ∧ E(x, y) ∧ E(y, z) ⇒ E(x, z)",
		Derive(func(b *Argument) {
			x, y := b.FixAs[realSequence]("x"), b.FixAs[realSequence]("y")
			z := b.FixAs[realSequence]("z")
			chain := b.Assume()
			b.Show(
				"the reversed arrow and the second arrow have source y",
				By(chain, symmetric.At(x, y), commonSource.At(y, x, z)))
		}))

	_, classDef := a.LetAs[Fun[realSequence, Set[realSequence]]](
		"classOf", "λx y:(num → real). y ∈ X ∧ E(x, y)",
	)
	sameClass := a.Have(
		"related points have the same class predicate",
		"∀x y:(num → real). x ∈ X ∧ y ∈ X ∧ E(x, y) ⇒ classOf(x) = classOf(y)",
		Derive(func(b *Argument) {
			x, y := b.FixAs[realSequence]("x"), b.FixAs[realSequence]("y")
			related := b.Assume()
			b.Do(Funext(), Simp(Fwd(classDef)))
			z := b.FixAs[realSequence]("z")
			b.Show(
				"the common source rule gives membership in one direction and transitivity gives the other",
				By(related, commonSource.At(x, y, z), transitive.At(x, y, z)))
		}))

	rep, repDef := a.LetAs[Fun[realSequence, realSequence]](
		"rep", "λx:(num → real). εy:(num → real). classOf(x, y)",
	)
	inClass := a.Have(
		"the chosen point lies in its class, which contains the original point",
		"∀x:(num → real). x ∈ X ⇒ rep(x) ∈ X ∧ E(x, rep(x))",
		Derive(func(b *Argument) {
			x := b.FixAs[realSequence]("x")
			inCarrier := b.Assume()
			b.Do(Simp(Fwd(repDef)), Simp(Fwd(classDef)))
			chosen := b.TermAs[realSequence]("εy:(num → real). y ∈ X ∧ E(x, y)")
			b.Show(
				"reflexivity supplies a point for Hilbert choice",
				By(HilbertDenotedAs("chosen", chosen), inCarrier, reflexive.At(x)))
		}),
	)

	sameRep := a.Have(
		"equal class predicates give the same Hilbert choice",
		"∀x y:(num → real). x ∈ X ∧ y ∈ X ∧ E(x, y) ⇒ rep(x) = rep(y)",
		Derive(func(b *Argument) {
			x, y := b.FixAs[realSequence]("x"), b.FixAs[realSequence]("y")
			related := b.Assume()
			b.Do(Simp(Fwd(repDef)))
			classEquality := b.Have(
				"both choices use the same predicate",
				"classOf(x) = classOf(y)",
				By(related, sameClass.At(x, y)))
			b.Show(
				"substitute the class predicate under Hilbert choice",
				Simp(Fwd(classEquality)),
				Refl())
		}))

	a.Take(rep)
	a.Show(
		"the representative fixes itself and identifies precisely its class",
		SplitConj(
			Case(
				"the chosen point is a fixed point",
				Derive(func(b *Argument) {
					x := b.FixAs[realSequence]("x")
					inCarrier := b.Assume()
					repr := b.TermAs[realSequence]("rep(x)")
					b.Show(
						"x and its choice choose the same point",
						By(inCarrier, inClass.At(x), sameRep.At(x, repr)))
				})),
			Case(
				"two points have the same choice exactly when they are related",
				Derive(func(b *Argument) {
					x, y := b.FixAs[realSequence]("x"), b.FixAs[realSequence]("y")
					inCarrier := b.Assume()
					b.Iff()
					b.Forward(
						"related points have the same choice",
						func(c *Argument, related Fact) {
							c.Show(
								"apply the choice law",
								By(inCarrier, related, sameRep.At(x, y)))
						})
					b.Backward(
						"a common choice joins the points by transitivity",
						func(c *Argument, choicesEqual Fact) {
							rx := c.TermAs[realSequence]("rep(x)")
							ry := c.TermAs[realSequence]("rep(y)")
							c.Show(
								"follow the arrow to the common choice and the reverse arrow to y",
								By(
									inCarrier,
									choicesEqual,
									inClass.At(x),
									inClass.At(y),
									symmetric.At(y, ry),
									transitive.At(x, rx, y)))
						})
				})),
		))
}

func proveArrayEncoding(a *Argument) {
	p, pInjective := a.ObtainAs[Fun[Prod[Nat, Nat], Nat]](
		"pairing gives a distinct natural number to every index pair",
		"∃p:(prod(num, num) → num). injective_on(𝕌, p)",
		By(
			cardinal.PairNumBijection,
			cardinal.CardEqDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]())),
		Named("p"),
	)
	_, decodePair := a.ObtainAs[Fun[Nat, Prod[Nat, Nat]]](
		"decode each paired index",
		"∃d:(num → prod(num, num)). ∀q:prod(num, num). d(p(q)) = q",
		By(pInjective, functions.InjectiveLeftInverse.At(p)),
		Named("d"),
	)
	flatten, flattenDef := a.LetAs[Fun[realArray, realSequence]](
		"flatten", "λf:(num → num → real). λn:num. f(fst(d(n)), snd(d(n)))",
	)
	restore := a.TermAs[Fun[realSequence, realArray]](
		"λs:(num → real). λi j:num. s(p((i, j)))",
	)
	a.Take(flatten)
	a.Show(
		"reading at each paired index restores the input array",
		Simp(Fwd(functions.InjectiveLeftInverse)),
		Witness(restore),
		Simp(Fwd(flattenDef), Fwd(decodePair), Fwd(pairs.Fst), Fwd(pairs.Snd)),
		Basic(),
	)
}

func proveTreeEncoding(a *Argument, arrayCodes *GoalStackNode) {
	pack, packDef := a.LetAs[Fun[labelledTree, realArray]](
		"pack",
		"λt:prod(num, prod(num → num, num → num → real)). λi j:num. "+
			"    COND(i = 0, "+
			"        COND(j = 0, real_of_num(fst(t)), real_of_num(fst(snd(t))(j - 1))), "+
			"        snd(snd(t))(i - 1, j))",
	)
	sizeCoordinate := a.Have(
		"the origin stores the size",
		"∀t:prod(num, prod(num → num, num → num → real)). pack(t, 0, 0) = real_of_num(fst(t))",
		Simp(Fwd(packDef)),
		Basic(),
	)
	parentCoordinate := a.Have(
		"the rest of the zeroth row stores the parent indices",
		"∀t:prod(num, prod(num → num, num → num → real)). ∀j:num. "+
			"    pack(t, 0, suc(j)) = real_of_num(fst(snd(t))(j))",
		Simp(Fwd(packDef), Fwd(nat_monus.SucSubOne)),
		Derive(func(b *Argument) {
			b.FixAs[labelledTree]("t")
			j := b.FixAs[Nat]("j")
			b.Show(
				"the successor column lies beyond the origin",
				By(peano.SucNotZero.At(j)))
		}),
	)
	labelCoordinate := a.Have(
		"the successor rows store the label array",
		"∀t:prod(num, prod(num → num, num → num → real)). ∀i j:num. pack(t, suc(i), j) = snd(snd(t))(i, j)",
		Simp(Fwd(packDef), Fwd(nat_monus.SucSubOne)),
		Derive(func(b *Argument) {
			b.FixAs[labelledTree]("t")
			i := b.FixAs[Nat]("i")
			b.FixAs[Nat]("j")
			b.Show(
				"the successor row lies beyond the zeroth row",
				By(peano.SucNotZero.At(i)))
		}),
	)

	packInjective := a.Have(
		"equal packed arrays determine all three components",
		"injective_on(𝕌, pack)",
		Simp(Fwd(functions.InjectiveOnDef)),
		Derive(func(b *Argument) {
			x, y := b.FixAs[labelledTree]("x"), b.FixAs[labelledTree]("y")
			equalCodes := b.Assume()
			sizeEqual := b.Have(
				"recover the size at the origin",
				"fst(x) = fst(y)",
				By(
					equalCodes,
					sizeCoordinate.At(x),
					sizeCoordinate.At(y),
					real_construction.OfNumEq.At(b.TermAs[Nat]("fst(x)"), b.TermAs[Nat]("fst(y)"))),
			)
			parentsEqual := b.Have(
				"recover each parent index from the zeroth row",
				"fst(snd(x)) = fst(snd(y))",
				Funext(),
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]("j")
					c.Show(
						"read the parent index at the successor column",
						By(
							equalCodes,
							parentCoordinate.At(x, j),
							parentCoordinate.At(y, j),
							real_construction.OfNumEq.At(c.TermAs[Nat]("fst(snd(x))(j)"), c.TermAs[Nat]("fst(snd(y))(j)"))))
				}),
			)
			labelsEqual := b.Have(
				"recover each label from the successor rows",
				"snd(snd(x)) = snd(snd(y))",
				Funext(),
				Derive(func(c *Argument) {
					i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
					c.Show(
						"read the label at the successor row and original column",
						By(equalCodes, labelCoordinate.At(x, i, j), labelCoordinate.At(y, i, j)))
				}),
			)
			b.Show(
				"pair extensionality reassembles the original triples",
				By(
					sizeEqual,
					parentsEqual,
					labelsEqual,
					pairs.PairEta.At(x),
					pairs.PairEta.At(y),
					pairs.PairEta.At(b.TermAs[treeData]("snd(x)")),
					pairs.PairEta.At(b.TermAs[treeData]("snd(y)"))))
		}),
	)
	flatten, flattenInjective := a.ObtainAs[Fun[realArray, realSequence]](
		"take an injective encoding of countable arrays",
		"∃c:((num → num → real) → num → real). injective_on(𝕌, c)",
		By(arrayCodes),
		Named("flatten"),
	)
	a.Take(a.TermAs[Fun[labelledTree, realSequence]]("flatten ∘ pack"))
	a.Show(
		"composing the two injective maps encodes the tree data as a sequence",
		By(
			flattenInjective,
			packInjective,
			functions.InjectiveOnCompose.At(flatten, pack,
				a.TermAs[Set[labelledTree]]("𝕌"), a.TermAs[Set[realArray]]("𝕌")),
			set_basic.InUniv.Inst[realArray]()))
}
