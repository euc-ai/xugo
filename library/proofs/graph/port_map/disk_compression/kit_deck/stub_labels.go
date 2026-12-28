package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// StubLabels — the labellings of an assembly's cut darts are the labellings of its windows' stubs:
// let V be cut by q into the parts P, each part i laid out by π one-to-one onto a window U(i) whose
// stubs b(i, k), k < s(i), are distinct darts, let a dart of V be cut exactly when it lies over a stub of its
// window, and let σ join the dart over each stub t to the dart over the stub φ(t). Then the sum of F
// over the labellings below m of the cut darts that agree across each cut wire is the sum of H over
// the labellings below m of the stubs that agree across φ, when F reads a labelling as H reads it at
// the stubs. The dart over a stub is a cut dart over it, distinct stubs have distinct darts and
// every cut dart lies over a stub, so reading a labelling at the stubs and labelling each cut dart
// by its stub are inverse to each other between the two sets of labellings (monoidal.Reindex).
var StubLabels = stubLabelsThm{family.Add(registry.ProofEntry{
	Name: "StubLabels",
	Key:  "prop_50d5d0f3d1aefb36",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀P:set(A). " +
			"∀q:(num → A). " +
			"∀π:(num → num). " +
			"∀U:(A → set(num)). " +
			"∀s:(A → num). " +
			"∀b:(A → num → prod(num, num)). " +
			"∀φ:(prod(A, num) → prod(A, num)). " +
			"∀m:num. " +
			"∀F:((prod(num, num) → num) → int). " +
			"∀H:((prod(A, num) → num) → int).",
		Hypotheses: []string{
			"image(q, V) = P",
			"∀i:A. i ∈ P ⇒ bijective_on(«part»(i), U(i), π)",
			"∀i:A. " +
				"    i ∈ P ⇒ injective_on({k:num | k < s(i)}, b(i)) ∧ port_boundary(s(i), b(i)) ⊆ port_darts(U(i))",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ " +
				"    (d ∈ «cut» ⇔ port_dart_map(π, d) ∈ port_boundary(s(q(fst(d))), b(q(fst(d)))))",
			"∀t:prod(A, num). t ∈ «stubs» ⇒ φ(t) ∈ «stubs» ∧ σ(«stub dart»(t)) = «stub dart»(φ(t))",
			"∀z:(prod(num, num) → num). z ∈ «labels» ⇒ F(z) = H(«at stubs»(z))",
		},
		Conclusion: "Σ_{z∈«labels»} F(z) = Σ_{ζ∈«stub labels»} H(ζ)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(σ(d))) ≠ q(fst(d))}"},
			{Name: "labels", Text: "{z:prod(num, num) → num | " +
				"    z ∈ port_states(«cut», m) ∧ (∀d:prod(num, num). d ∈ «cut» ⇒ z(d) = z(σ(d)))}"},
			{Name: "part", Text: "λi:A. {v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "over", Text: "λi:A. λe:prod(num, num). port_dart_map(inverse_on(«part»(i), π), e)"},
			{Name: "stubs", Text: "{t:prod(A, num) | fst(t) ∈ P ∧ snd(t) < s(fst(t))}"},
			{Name: "stub dart", Text: "λt:prod(A, num). «over»(fst(t), b(fst(t), snd(t)))"},
			{Name: "stub labels", Text: "{ζ:prod(A, num) → num | " +
				"    ζ ∈ indexed_functions(«stubs», λt:prod(A, num). 0, λt:prod(A, num). {j:num | j < m}) ∧ " +
				"    (∀t:prod(A, num). t ∈ «stubs» ⇒ ζ(t) = ζ(φ(t)))}"},
			{Name: "at stubs", Text: "λz:prod(num, num) → num. λt:prod(A, num). " +
				"    COND(t ∈ «stubs», z(«stub dart»(t)), 0)"},
			{Name: "stub of", Text: "λd:prod(num, num). inverse_on(«stubs», «stub dart», d)"},
			{Name: "from stubs", Text: "λζ:prod(A, num) → num. λd:prod(num, num). " +
				"    COND(d ∈ «cut», ζ(«stub of»(d)), 0)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			P *Expr[Set[A]],
			q *Arrow[Nat, A],
			π *Arrow[Nat, Nat],
			U *Arrow[A, Set[Nat]],
			s *Arrow[A, Nat],
			b *Arrow2[A, Nat, Prod[Nat, Nat]],
			φ *Arrow[Prod[A, Nat], Prod[A, Nat]],
			m *Expr[Nat],
			F *Arrow[Fun[Prod[Nat, Nat], Nat], Int],
			H *Arrow[Fun[Prod[A, Nat], Nat], Int],
			parts, layout, windows, overStubs, wired, reads Fact,
		) {
			stubs := a.TermAs[Set[Prod[A, Nat]]]("«stubs»")
			stubDart := a.TermAs[Fun[Prod[A, Nat], Prod[Nat, Nat]]]("«stub dart»")
			over := a.Have(
				"the dart over a stub is a cut dart of the stub's part, lying over the stub",
				Statement{
					Binders:    "∀t:prod(A, num).",
					Hypotheses: []string{"t ∈ «stubs»"},
					Conclusion: "«stub dart»(t) ∈ «cut» ∧ " +
						"q(fst(«stub dart»(t))) = fst(t) ∧ " +
						"port_dart_map(π, «stub dart»(t)) = b(fst(t), snd(t))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Prod[A, Nat]]("t")
					inStubs := c.Assume()
					i := c.TermAs[A]("fst(t)")
					window := c.TermAs[Set[Nat]]("U(fst(t))")
					stub := c.TermAs[Prod[Nat, Nat]]("b(fst(t), snd(t))")
					onBoundary := c.Have(
						"the stub lies on its window's boundary",
						"b(fst(t), snd(t)) ∈ port_boundary(s(fst(t)), b(fst(t)))",
						BySets(
							inStubs,
							set_image.FunInImage.At(
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(fst(t))"),
								c.TermAs[Set[Nat]]("{k:num | k < s(fst(t))}"),
								c.TermAs[Nat]("snd(t)")),
							port_map.PortBoundaryDef))
					inWindow := c.Have(
						"so it is a dart of the window",
						"b(fst(t), snd(t)) ∈ port_darts(U(fst(t)))",
						BySets(windows.At(i), inStubs, onBoundary))
					part := c.TermAs[Set[Nat]]("«part»(fst(t))")
					stubVertex := c.TermAs[Nat]("fst(b(fst(t), snd(t)))")
					overVertex := c.TermAs[Nat]("inverse_on(«part»(fst(t)), π, fst(b(fst(t), snd(t))))")
					laidOut := c.Have(
						"π lays a vertex of the part over the stub's vertex",
						"inverse_on(«part»(fst(t)), π, fst(b(fst(t), snd(t)))) ∈ «part»(fst(t)) ∧ "+
							"π(inverse_on(«part»(fst(t)), π, fst(b(fst(t), snd(t))))) = fst(b(fst(t), snd(t)))",
						By(
							layout.At(i),
							functions.BijectiveOnDef,
							inStubs,
							inWindow,
							port_map.PortDartMember.At(window, stub),
							functions.InverseOnIn.At(part, π, stubVertex),
							functions.InverseOnRight.At(part, π, stubVertex)))
					dart := c.Have(
						"so the dart over the stub is a dart of V in the part, lying over the stub",
						"«stub dart»(t) ∈ port_darts(V) ∧ "+
							"q(fst(«stub dart»(t))) = fst(t) ∧ "+
							"port_dart_map(π, «stub dart»(t)) = b(fst(t), snd(t))",
						By(
							laidOut,
							inWindow,
							port_map.PortDartMember.At(window, stub),
							port_map.PortDartAt.At(V, overVertex, c.TermAs[Nat]("snd(b(fst(t), snd(t)))")),
							port_map.PortDartMapDef,
							pairs.PairEta.At(stub),
							pairs.Fst,
							pairs.Snd))
					c.Show(
						"and it is cut, its image being a stub",
						By(dart, onBoundary, overStubs.At(c.TermAs[Prod[Nat, Nat]]("«stub dart»(t)"))))
				}))
			oneToOne := a.Have(
				"distinct stubs have distinct darts over them",
				"injective_on(«stubs», «stub dart»)",
				Simp(Fwd(functions.InjectiveOnDef)),
				Derive(func(c *Argument) {
					x := c.FixAs[Prod[A, Nat]]("x")
					y := c.FixAs[Prod[A, Nat]]("y")
					same := c.Assume()
					window := c.Have(
						"their darts lie in one part, over two stubs of its window with one image",
						"fst(x) = fst(y) ∧ b(fst(x), snd(x)) = b(fst(x), snd(y))",
						By(over.At(x), over.At(y), same))
					c.Show(
						"and the window's stubs are distinct, so the two stubs are one",
						By(
							window,
							same,
							windows.At(c.TermAs[A]("fst(x)")),
							functions.InjectiveOnDef.At(
								c.TermAs[Set[Nat]]("{k:num | k < s(fst(x))}"),
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(fst(x))")),
							pairs.PairEta.At(x),
							pairs.PairEta.At(y)))
				}))
			covered := a.Have(
				"every cut dart lies over a stub",
				"∀d:prod(num, num). d ∈ «cut» ⇒ d ∈ image(«stub dart», «stubs»)",
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					inCut := c.Assume()
					_, found := c.ObtainAs[Nat](
						"its image is a stub k of its part's window",
						"∃k:num. k < s(q(fst(d))) ∧ b(q(fst(d)), k) = port_dart_map(π, d)",
						By(
							inCut,
							overStubs.At(d),
							port_map.PortBoundaryMember.At(
								c.TermAs[Nat]("s(q(fst(d)))"),
								c.TermAs[Fun[Nat, Prod[Nat, Nat]]]("b(q(fst(d)))"),
								c.TermAs[Prod[Nat, Nat]]("port_dart_map(π, d)"))))
					onStub := c.Conjuncts(
						found,
						"k is a stub index of the window",
						"the stub k is the image of d")
					vertex := c.TermAs[Nat]("fst(d)")
					home := c.Have(
						"d's vertex lies in its part, which is a part of V",
						"fst(d) ∈ «part»(q(fst(d))) ∧ q(fst(d)) ∈ P",
						By(
							Normalized,
							inCut,
							parts,
							port_map.PortDartMember.At(V, d),
							set_image.FunInImage.At(q, V, vertex)))
					returned := c.Have(
						"the inverse of π returns d's vertex",
						"inverse_on(«part»(q(fst(d))), π, π(fst(d))) = fst(d)",
						By(
							home,
							layout.At(c.TermAs[A]("q(fst(d))")),
							functions.BijectiveOnDef,
							functions.InverseOnLeft.At(c.TermAs[Set[Nat]]("«part»(q(fst(d)))"), π, vertex)))
					overD := c.Have(
						"so d is the dart over the stub (q(fst(d)), k)",
						"«stub dart»((q(fst(d)), k)) = d",
						Simp(Fwd(onStub[1]), Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(port_map.PortDartMapDef)),
						By(returned, pairs.PairEta.At(d)))
					c.Show(
						"which is a stub",
						By(
							overD,
							found,
							home,
							set_image.FunInImage.At(stubDart, stubs, c.TermAs[Prod[A, Nat]]("(q(fst(d)), k)")),
							pairs.Fst,
							pairs.Snd))
				}))
			stubOf := a.Have(
				"a cut dart lies over its stub",
				"∀d:prod(num, num). d ∈ «cut» ⇒ «stub of»(d) ∈ «stubs» ∧ «stub dart»(«stub of»(d)) = d",
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					inCut := c.Assume()
					c.Show(
						"the inverse of the darts over the stubs returns it to one",
						By(
							covered.At(d),
							inCut,
							functions.InverseOnIn.At(stubs, stubDart, d),
							functions.InverseOnRight.At(stubs, stubDart, d)))
				}))
			stubOfDart := a.Have(
				"the stub of the dart over a stub is that stub",
				"∀t:prod(A, num). t ∈ «stubs» ⇒ «stub of»(«stub dart»(t)) = t",
				By(oneToOne, functions.InverseOnLeft))
			wires := a.Have(
				"σ joins a cut dart to the dart over the stub φ wires its stub to",
				"∀d:prod(num, num). d ∈ «cut» ⇒ σ(d) ∈ «cut» ∧ «stub of»(σ(d)) = φ(«stub of»(d))",
				Derive(func(c *Argument) {
					d := c.FixAs[Prod[Nat, Nat]]("d")
					inCut := c.Assume()
					wiredStub := c.TermAs[Prod[A, Nat]]("φ(«stub of»(d))")
					c.Show(
						"d is the dart over its stub, σ(d) the dart over the stub φ wires it to",
						By(
							stubOf.At(d),
							inCut,
							wired.At(c.TermAs[Prod[A, Nat]]("«stub of»(d)")),
							over.At(wiredStub),
							stubOfDart.At(wiredStub)))
				}))
			labels := a.Have(
				"a labelling of the cut darts is below m on them, agrees across each cut wire and is 0 off them",
				"∀z:prod(num, num) → num. "+
					"    z ∈ «labels» ⇔ "+
					"    (∀d:prod(num, num). d ∈ «cut» ⇒ z(d) < m ∧ z(d) = z(σ(d))) ∧ "+
					"    (∀d:prod(num, num). d ∉ «cut» ⇒ z(d) = 0)",
				Simp(Fwd(disk_value.PortStatesMember)),
				BySets())
			stubLabels := a.Have(
				"a labelling of the stubs is below m on them, agrees across φ and is 0 off them",
				"∀ζ:prod(A, num) → num. "+
					"    ζ ∈ «stub labels» ⇔ "+
					"    (∀t:prod(A, num). t ∈ «stubs» ⇒ ζ(t) < m ∧ ζ(t) = ζ(φ(t))) ∧ "+
					"    (∀t:prod(A, num). t ∉ «stubs» ⇒ ζ(t) = 0)",
				Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
			back := a.Have(
				"labelling each cut dart by its stub turns a stub labelling into a "+
					"cut labelling, which read at the stubs is the stub labelling again",
				Statement{
					Binders:    "∀ζ:prod(A, num) → num.",
					Hypotheses: []string{"ζ ∈ «stub labels»"},
					Conclusion: "«from stubs»(ζ) ∈ «labels» ∧ «at stubs»(«from stubs»(ζ)) = ζ",
				},
				Derive(func(c *Argument) {
					ζ := c.FixAs[Fun[Prod[A, Nat], Nat]]("ζ")
					inStubLabels := c.Assume()
					given := c.Conjuncts(
						c.Have(
							"ζ is below m on the stubs, agrees across φ and is 0 off them",
							"(∀t:prod(A, num). t ∈ «stubs» ⇒ ζ(t) < m ∧ ζ(t) = ζ(φ(t))) ∧ "+
								"(∀t:prod(A, num). t ∉ «stubs» ⇒ ζ(t) = 0)",
							By(stubLabels.At(ζ), inStubLabels)),
						"below m on the stubs, agreeing across φ",
						"0 off the stubs")
					onCut := c.Have(
						"on a cut dart it is ζ at the dart's stub, below m and as on the dart's mate",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ «cut»"},
							Conclusion: "«from stubs»(ζ, d) < m ∧ «from stubs»(ζ, d) = «from stubs»(ζ, σ(d))",
						},
						Derive(func(e *Argument) {
							d := e.FixAs[Prod[Nat, Nat]]("d")
							inCut := e.Assume()
							e.Show(
								"σ(d) lies over the stub φ wires d's stub to",
								By(inCut, stubOf.At(d), wires.At(d), given[0].At(e.TermAs[Prod[A, Nat]]("«stub of»(d)"))))
						}))
					offCut := c.Have(
						"off the cut darts it is 0",
						"∀d:prod(num, num). d ∉ «cut» ⇒ «from stubs»(ζ, d) = 0",
						Derive(func(e *Argument) {
							e.FixAs[Prod[Nat, Nat]]("d")
							outside := e.Assume()
							e.Show(
								"the labelling takes its other branch there",
								By(outside))
						}))
					c.Show(
						"so it is a cut labelling, and read at the stubs it is ζ",
						SplitConj(
							Case(
								"it is a cut labelling",
								By(labels, onCut, offCut)),
							Case(
								"read at the stubs it is ζ",
								Funext(),
								c.ForEach(func(t *Expr[Prod[A, Nat]]) Action {
									return By(given[1].At(t), stubOfDart.At(t), over.At(t))
								}))))
				}))
			forth := a.Have(
				"read at the stubs, a cut labelling is a stub labelling, which "+
					"labelling each cut dart by its stub undoes, and H reads it as F reads z",
				Statement{
					Binders:    "∀z:prod(num, num) → num.",
					Hypotheses: []string{"z ∈ «labels»"},
					Conclusion: "«at stubs»(z) ∈ «stub labels» ∧ " +
						"«from stubs»(«at stubs»(z)) = z ∧ " +
						"H(«at stubs»(z)) = F(z)",
				},
				Derive(func(c *Argument) {
					z := c.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					inLabels := c.Assume()
					given := c.Conjuncts(
						c.Have(
							"z is below m on the cut darts, agrees across each cut wire and is 0 off them",
							"(∀d:prod(num, num). d ∈ «cut» ⇒ z(d) < m ∧ z(d) = z(σ(d))) ∧ "+
								"(∀d:prod(num, num). d ∉ «cut» ⇒ z(d) = 0)",
							By(labels.At(z), inLabels)),
						"below m on the cut darts, agreeing across σ",
						"0 off the cut darts")
					onStubs := c.Have(
						"at a stub it is z at the dart over the stub, below m and as at the stub φ wires it to",
						"∀t:prod(A, num). t ∈ «stubs» ⇒ «at stubs»(z, t) < m ∧ «at stubs»(z, t) = «at stubs»(z, φ(t))",
						Derive(func(e *Argument) {
							t := e.FixAs[Prod[A, Nat]]("t")
							inStubs := e.Assume()
							e.Show(
								"σ joins the dart over t to the dart over φ(t)",
								By(inStubs, over.At(t), wired.At(t), given[0].At(e.TermAs[Prod[Nat, Nat]]("«stub dart»(t)"))))
						}))
					offStubs := c.Have(
						"off the stubs it is 0",
						"∀t:prod(A, num). t ∉ «stubs» ⇒ «at stubs»(z, t) = 0",
						Derive(func(e *Argument) {
							e.FixAs[Prod[A, Nat]]("t")
							outside := e.Assume()
							e.Show(
								"the reading takes its other branch there",
								By(outside))
						}))
					c.Show(
						"so it is a stub labelling, its stubs label the cut darts as z does, and H reads it as F reads z",
						SplitConjAll(
							Case(
								"it is a stub labelling",
								By(stubLabels, onStubs, offStubs)),
							Case(
								"labelling each cut dart by its stub gives z back",
								Funext(),
								c.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
									return By(given[1].At(d), stubOf.At(d))
								})),
							Case(
								"F reads z as H reads it at the stubs",
								By(reads.At(z), inLabels))))
				}))
			a.Show(
				"so the two sums run over corresponding labellings, F matched with H",
				Simp(Fwd(int_sum.IntSumDef)),
				By(
					back,
					forth,
					monoidal.Reindex.Read(int_ring.MonoidalAdd).At(
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labels»"),
						a.TermAs[Set[Fun[Prod[A, Nat], Nat]]]("«stub labels»"),
						F,
						H,
						a.TermAs[Fun2[Fun[Prod[Nat, Nat], Nat], Prod[A, Nat], Nat]]("«at stubs»"),
						a.TermAs[Fun2[Fun[Prod[A, Nat], Nat], Prod[Nat, Nat], Nat]]("«from stubs»"))))
		}),
})}

// StubLabelCount — the labellings below m of the stubs of finitely many windows, the stubs of window
// i being its indices below s(i), that agree across φ are finitely many, at most m to the power of the
// number of stubs: the stubs are the pairs of a window and an index below its count, Σ_{i∈P} s(i) of
// them, and these labellings are among the words of that length over m letters (WordCount).
var StubLabelCount = stubLabelCountThm{family.Add(registry.ProofEntry{
	Name: "StubLabelCount",
	Key:  "prop_b898a37c6b76c807",
	Build: family.Theorem(Statement{
		Binders:    "∀P:set(A). ∀s:(A → num). ∀φ:(prod(A, num) → prod(A, num)). ∀m:num.",
		Hypotheses: []string{"finite(P)"},
		Conclusion: "finite(«stub labels») ∧ card(«stub labels») ≤ m ^ Σ_{i∈P} s(i)",
		Abbrev: Abbrev{
			{Name: "stubs", Text: "{t:prod(A, num) | fst(t) ∈ P ∧ snd(t) < s(fst(t))}"},
			{Name: "stub labels", Text: "{ζ:prod(A, num) → num | " +
				"    ζ ∈ indexed_functions(«stubs», λt:prod(A, num). 0, λt:prod(A, num). {j:num | j < m}) ∧ " +
				"    (∀t:prod(A, num). t ∈ «stubs» ⇒ ζ(t) = ζ(φ(t)))}"},
			{Name: "words", Text: "indexed_functions(«stubs», " +
				"    λt:prod(A, num). 0, " +
				"    λt:prod(A, num). {j:num | j < m})"},
		},
	},
		func(
			a *Argument,
			P *Expr[Set[A]],
			s *Arrow[A, Nat],
			φ *Arrow[Prod[A, Nat], Prod[A, Nat]],
			m *Expr[Nat],
			finiteP Fact,
		) {
			stubs := a.TermAs[Set[Prod[A, Nat]]]("«stubs»")
			words := a.TermAs[Set[Fun[Prod[A, Nat], Nat]]]("«words»")
			labels := a.TermAs[Set[Fun[Prod[A, Nat], Nat]]]("«stub labels»")
			indices := a.TermAs[Fun[A, Set[Nat]]]("λi:A. {k:num | k < s(i)}")
			pairsOf := a.Have(
				"the stubs are the pairs of a window and an index below its stub count",
				"«stubs» = {(i, k) | i:A, k:num | i ∈ P ∧ k ∈ {k:num | k < s(i)}}",
				BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
			counted := a.Have(
				"so they are finitely many, Σ_{i∈P} s(i) in all",
				"finite(«stubs») ∧ card(«stubs») = Σ_{i∈P} s(i)",
				pairsOf.Rw(),
				By(
					finiteP,
					num_segment.FiniteBelowStrict,
					num_segment.CardBelowStrict,
					nat_sum.CardProductDependent.At(P, indices),
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[A, Nat, Prod[A, Nat]]]("λ(i:A) (k:num). (i, k)"), P, indices),
					nat_sum.Congruence.At(P, a.TermAs[Fun[A, Nat]]("λi:A. card({k:num | k < s(i)})"), s)))
			wordCount := a.Have(
				"the labellings below m of the stubs are m ^ Σ_{i∈P} s(i) words",
				"finite(«words») ∧ card(«words») = m ^ Σ_{i∈P} s(i)",
				By(
					counted,
					indexed_functions.WordCount.At(stubs, a.TermAs[Set[Nat]]("{j:num | j < m}"), a.TermAs[Nat]("0")),
					num_segment.FiniteBelowStrict.At(m),
					num_segment.CardBelowStrict.At(m)))
			among := a.Have(
				"the stub labellings agreeing across φ are among them",
				"«stub labels» ⊆ «words»",
				BySets())
			a.Show(
				"so they are finitely many, and at most as many",
				By(
					wordCount,
					among,
					finite_set.FiniteSubset.At(labels, words),
					cardinality.CardSubset.At(labels, words)))
		}),
})}
