package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/disk_euler"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/function_iterate"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// RunLabelsConstant — along a corner run a labeling that meets the run
// conditions keeps its kind and its tag, and the run stays among the darts:
// each step of the run leaves a dart off the boundary for the next port after
// its mate, where the conditions carry K and G over, in one direction or the
// other.
var RunLabelsConstant = runLabelsConstantThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsConstant",
	Key:  "prop_26699c0432072dec",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H:(prod(num, num) → num). " +
			"∀d e:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«run labels»(β, c, K, G, H)",
			"d ∈ port_darts(V)",
			"port_run(σ, port_boundary(n, b), d, e)",
		},
		Conclusion: "e ∈ port_darts(V) ∧ K(e) = K(d) ∧ G(e) = G(d)",
		Abbrev: Abbrev{
			{Name: "step", Text: "λu v:prod(num, num). " +
				"    snd(u) < 4 ∧ u ∉ port_boundary(n, b) ∧ port_rot(σ(u)) = v ∨ " +
				"    (snd(v) < 4 ∧ v ∉ port_boundary(n, b) ∧ port_rot(σ(v)) = u)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H *Arrow[portDart, Nat],
		d, e *Expr[portDart],
		portMap, labels, inDarts, run Fact,
	) {
		pairing := a.Unfolded(portMap, port_map.PortMapOnDef)
		step := a.Have(
			"a step of a run from a dart reaches a dart with the same kind and tag",
			Statement{
				Binders: "∀u v:prod(num, num).",
				Hypotheses: []string{
					"«step»(u, v)",
					"u ∈ port_darts(V) ∧ K(u) = K(d) ∧ G(u) = G(d)",
				},
				Conclusion: "v ∈ port_darts(V) ∧ K(v) = K(d) ∧ G(v) = G(d)",
			},
			Derive(func(a *Argument) {
				u, v := a.FixAs[portDart](), a.FixAs[portDart]()
				premises := a.Conjuncts(
					a.Assume(),
					"u and v are joined by a step",
					"u is a dart",
					"u has the kind of d",
					"u has the tag of d")
				a.Do(premises[0].SplitDisj(
					LeftHolds(
						"the step leaves u for the next port after its mate",
						Given(func(a *Argument, forward Fact) {
							a.Show(
								"the mate of u is a dart, so is its rotation, and the conditions at u carry K and G over",
								By(
									forward,
									premises[1],
									premises[2],
									premises[3],
									labels,
									GroupPremises(portMap, premises[1], At(port_map.PortNextDart, V, σ, u))))
						})),
					RightHolds(
						"the step leaves v for the next port after its mate, which is u",
						Given(func(a *Argument, backward Fact) {
							inside := a.Have(
								"v is a dart, since σ fixes the pairs off the darts and rotation keeps the vertex",
								"v ∈ port_darts(V)",
								By(
									backward,
									premises[1],
									pairing,
									port_map.PortDartMember.At(V, u),
									port_map.PortDartMember.At(V, v),
									port_map.PortRotVertex.At(a.TermAs[portDart]("σ(v)"))))
							a.Show(
								"the conditions at v carry K and G over to u",
								By(Normalized, backward, premises[2], premises[3], inside, labels))
						}))))
			}))
		a.Show(
			"the run carries the labels of d to e",
			By(
				run,
				inDarts,
				step,
				port_map.PortRunDef.At(σ, a.TermAs[Set[portDart]]("port_boundary(n, b)"), d, e),
				closure.ReflexiveTransitiveClosurePreserves.At(
					a.TermAs[Fun2[portDart, portDart, Bool]]("«step»"),
					a.TermAs[Set[portDart]]("λx:prod(num, num). x ∈ port_darts(V) ∧ K(x) = K(d) ∧ G(x) = G(d)"),
					d,
					e)))
	}),
})}

// RunLabelsDescend — from every dart the heights of a labeling that meets
// the run conditions lead, along its corner run, to a dart of height 0: a dart
// of positive height lies off the boundary and the next dart of its run is one
// lower, so induction on the height reaches 0.
var RunLabelsDescend = runLabelsDescendThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsDescend",
	Key:  "prop_768f73a572167d21",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H:(prod(num, num) → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"«run labels»(β, c, K, G, H)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "∃e:prod(num, num). " +
			"    e ∈ port_darts(V) ∧ H(e) = 0 ∧ port_run(σ, port_boundary(n, b), d, e)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H *Arrow[portDart, Nat],
		d *Expr[portDart],
		portMap, labels, inDarts Fact,
	) {
		C := a.TermAs[Set[portDart]]("port_boundary(n, b)")
		byHeight := a.Have(
			"by induction on m, a dart of height m descends along its run to a dart of height 0",
			Statement{
				Binders: "∀m:num. ∀x:prod(num, num).",
				Hypotheses: []string{
					"x ∈ port_darts(V)",
					"H(x) = m",
				},
				Conclusion: "∃e:prod(num, num). " +
					"    e ∈ port_darts(V) ∧ H(e) = 0 ∧ port_run(σ, port_boundary(n, b), x, e)",
			},
			Derive(func(a *Argument) {
				a.Induct("m")
				a.Base(
					"a dart of height 0 ends its own descent",
					func(a *Argument) {
						x := a.FixAs[portDart]("x")
						start := a.Assume()
						a.Take(x)
						a.Show(
							"the empty run",
							By(start, port_map.PortRunDef, closure.ReflexiveTransitiveClosureDef))
					})
				a.Step(
					"a dart of positive height steps to the next dart of its run, one lower",
					func(a *Argument, ih Fact) {
						x := a.FixAs[portDart]("x")
						start := a.Conjuncts(
							a.Assume(),
							"x is a dart",
							"x has height m + 1")
						next := a.TermAs[portDart]("port_rot(σ(x))")
						below := a.Have(
							"x lies off the boundary, and the next dart is a dart one lower",
							"x ∉ port_boundary(n, b) ∧ port_rot(σ(x)) ∈ port_darts(V) ∧ H(port_rot(σ(x))) = m",
							ByArith(
								start[0],
								start[1],
								labels.At(x),
								GroupPremises(portMap, start[0], At(port_map.PortNextDart, V, σ, x))))
						e, rest := a.UnpackAs[portDart](GroupPremises(below, ih.At(next)), "e")
						a.Take(e)
						a.Show(
							"one step of the run, then the rest of the descent",
							By(
								rest,
								below,
								start[0],
								port_map.PortDartMember.At(V, x),
								disk_euler.PortRunStep.At(σ, C, x),
								port_map.PortRunDef,
								closure.ReflexiveTransitiveClosureTransitive))
					})
			}))
		a.Show(
			"descend from d",
			By(inDarts, byHeight.At(a.TermAs[Nat]("H(d)"), d)))
	}),
})}

// RunLabelsZeros — a dart has height 0 exactly when it lies on the boundary
// or carries kind 0 with its own code as its tag, and no run holds two darts
// of height 0. A dart off the boundary with kind 0 and its own code descends
// to a dart of height 0 on its run, which carries the same kind and tag, so
// lies off the boundary and has its own code as tag: the code of the dart we
// started from, so it is that dart. Two darts of height 0 on one run share
// kind and tag: on the boundary the tag is the index of the terminal, and off
// it the code of the dart.
var RunLabelsZeros = runLabelsZerosThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsZeros",
	Key:  "prop_ac37184af5266506",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(port_darts(V), c)",
			"∀i:num. i < n ⇒ β(b(i)) = i + 1",
			"«run labels»(β, c, K, G, H)",
		},
		Conclusion: "(∀d:prod(num, num). " +
			"    d ∈ port_darts(V) ⇒ (H(d) = 0 ⇔ d ∈ port_boundary(n, b) ∨ K(d) = 0 ∧ G(d) = c(d))) ∧ " +
			"(∀d e:prod(num, num). " +
			"    d ∈ port_darts(V) ∧ H(d) = 0 ∧ H(e) = 0 ∧ port_run(σ, port_boundary(n, b), d, e) ⇒ e = d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H *Arrow[portDart, Nat],
		portMap, injective, indices, labels Fact,
	) {
		D := a.TermAs[Set[portDart]]("port_darts(V)")
		separates := a.Have(
			"c separates the darts",
			"∀x y:prod(num, num). x ∈ port_darts(V) ∧ y ∈ port_darts(V) ∧ c(x) = c(y) ⇒ x = y",
			By(injective, functions.InjectiveOnDef.At(D, c)))
		zeros := a.Have(
			"a dart has height 0 exactly on the boundary or with kind 0 and its own code",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V)"},
				Conclusion: "H(d) = 0 ⇔ d ∈ port_boundary(n, b) ∨ K(d) = 0 ∧ G(d) = c(d)",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				inDarts := a.Assume()
				e, descent := a.UnpackAs[portDart](
					GroupPremises(portMap, labels, inDarts, At(RunLabelsDescend, V, σ, n, b, β, c, K, G, H, d)), "e")
				reached := a.Conjuncts(
					descent,
					"e is a dart",
					"e has height 0",
					"d runs to e")
				same := a.Have(
					"e carries the kind and tag of d",
					"K(e) = K(d) ∧ G(e) = G(d)",
					By(portMap, labels, inDarts, reached[2], At(RunLabelsConstant, V, σ, n, b, β, c, K, G, H, d, e)))
				off := a.Have(
					"when d has kind 0, so has e, and e lies off the boundary",
					"K(d) = 0 ⇒ e ∉ port_boundary(n, b)",
					ByArith(reached[0], same, labels.At(e)))
				a.Show(
					"read the conditions at d and at e, which is d when it has the code of d",
					By(off, inDarts, reached[0], reached[1], same, labels.At(d), labels.At(e), separates.At(d, e)))
			}))
		alone := a.Have(
			"no run holds two darts of height 0",
			Statement{
				Binders: "∀d e:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
					"H(d) = 0",
					"H(e) = 0",
					"port_run(σ, port_boundary(n, b), d, e)",
				},
				Conclusion: "e = d",
			},
			Derive(func(a *Argument) {
				d, e := a.FixAs[portDart]("d"), a.FixAs[portDart]("e")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"d has height 0",
					"e has height 0",
					"d runs to e")
				same := a.Conjuncts(
					GroupPremises(
						portMap, labels, given[0], given[3], At(RunLabelsConstant, V, σ, n, b, β, c, K, G, H, d, e)),
					"e is a dart",
					"e has the kind of d",
					"e has the tag of d")
				onBoundary := a.Have(
					"two terminals with the same tag are the same terminal",
					"d ∈ port_boundary(n, b) ∧ e ∈ port_boundary(n, b) ∧ G(e) = G(d) ⇒ e = d",
					Derive(func(a *Argument) {
						ends := a.Conjuncts(
							a.Assume(),
							"d is a terminal",
							"e is a terminal",
							"they share their tag")
						i, atI := a.ObtainAs[Nat](
							"d is the terminal at an index i",
							"∃i:num. i < n ∧ b(i) = d",
							By(ends[0], port_map.PortBoundaryMember.At(n, b, d)))
						j, atJ := a.ObtainAs[Nat](
							"e is the terminal at an index j",
							"∃j:num. j < n ∧ b(j) = e",
							By(ends[1], port_map.PortBoundaryMember.At(n, b, e)))
						index := a.Have(
							"the tag of a terminal is its index, so the indices agree",
							"j = i",
							ByArith(
								atI,
								atJ,
								ends[0],
								ends[1],
								ends[2],
								labels.At(d),
								labels.At(e),
								given[0],
								same[0],
								indices.At(i),
								indices.At(j)))
						a.Show(
							"so do the terminals",
							By(atI, atJ, index))
					}))
				sides := a.Have(
					"d and e lie on the same side of the boundary",
					"d ∈ port_boundary(n, b) ⇔ e ∈ port_boundary(n, b)",
					ByArith(
						given[0],
						given[1],
						given[2],
						same[0],
						same[1],
						zeros.At(d),
						zeros.At(e),
						labels.At(d),
						labels.At(e)))
				a.Show(
					"read the zeros at d and at e",
					By(
						sides,
						given[0],
						given[1],
						given[2],
						same[0],
						same[1],
						same[2],
						onBoundary,
						zeros.At(d),
						zeros.At(e),
						separates.At(d, e)))
			}))
		a.Show(
			"both parts",
			By(zeros, alone))
	}),
})}

// RunLabelsUnique — two labelings that meet the run conditions agree on
// every dart. From a dart descend under each labeling to a dart of height 0;
// both lie on its run, where both labelings keep their kind and tag. A
// terminal fixes the kind 1 and its index as the tag under both; otherwise
// each tag is the code of its own labeling's end, at most the code of the
// other's, so they agree. The heights then agree by induction, since both
// vanish at the same darts and drop by one along the run elsewhere.
var RunLabelsUnique = runLabelsUniqueThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsUnique",
	Key:  "prop_f437cf341c220284",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K₁ G₁ H₁ K₂ G₂ H₂:(prod(num, num) → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(port_darts(V), c)",
			"∀i:num. i < n ⇒ β(b(i)) = i + 1",
			"«run labels»(β, c, K₁, G₁, H₁)",
			"«run labels»(β, c, K₂, G₂, H₂)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "K₂(d) = K₁(d) ∧ G₂(d) = G₁(d) ∧ H₂(d) = H₁(d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K1, G1, H1, K2, G2, H2 *Arrow[portDart, Nat],
		d *Expr[portDart],
		portMap, injective, indices, first, second, inDarts Fact,
	) {
		end := a.Have(
			"a run's end of height 0 fixes its start's kind and tag under both "+
				"labelings at a terminal, else bounds the other's tag by its code",
			Statement{
				Binders: "∀K G H K' G' H':(prod(num, num) → num). ∀x e:prod(num, num).",
				Hypotheses: []string{
					"«run labels»(β, c, K, G, H)",
					"«run labels»(β, c, K', G', H')",
					"x ∈ port_darts(V)",
					"H(e) = 0",
					"port_run(σ, port_boundary(n, b), x, e)",
				},
				Conclusion: "(e ∈ port_boundary(n, b) ⇒ K'(x) = K(x) ∧ G'(x) = G(x)) ∧ " +
					"(e ∉ port_boundary(n, b) ⇒ K(x) = 0 ∧ G(x) = c(e) ∧ (K'(x) = 0 ⇒ G'(x) ≤ c(e)))",
			},
			Derive(func(a *Argument) {
				K, G, H :=
					a.FixAs[Fun[portDart, Nat]]("K"), a.FixAs[Fun[portDart, Nat]]("G"), a.FixAs[Fun[portDart, Nat]]("H")
				Ko, Go, Ho :=
					a.FixAs[Fun[portDart, Nat]]("K'"),
					a.FixAs[Fun[portDart, Nat]]("G'"),
					a.FixAs[Fun[portDart, Nat]]("H'")
				x, e := a.FixAs[portDart]("x"), a.FixAs[portDart]("e")
				given := a.Conjuncts(
					a.Assume(),
					"the one labeling meets the run conditions",
					"so does the other",
					"x is a dart",
					"e has height 0 under the one",
					"x runs to e")
				a.Show(
					"both labelings carry the kind and tag of x to e, where the run conditions read them",
					ByArith(
						given[3],
						given[0].At(e),
						given[1].At(e),
						GroupPremises(
							portMap, given[0], given[2], given[4], At(RunLabelsConstant, V, σ, n, b, β, c, K, G, H, x, e)),
						GroupPremises(
							portMap, given[1], given[2], given[4], At(RunLabelsConstant, V, σ, n, b, β, c, Ko, Go, Ho, x, e))))
			}))
		kindsAndTags := a.Have(
			"the two labelings give every dart the same kind and tag",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ K₂(x) = K₁(x) ∧ G₂(x) = G₁(x)",
			Derive(func(a *Argument) {
				x := a.FixAs[portDart]("x")
				dart := a.Assume()
				e, end1 := a.UnpackAs[portDart](
					GroupPremises(portMap, first, dart, At(RunLabelsDescend, V, σ, n, b, β, c, K1, G1, H1, x)), "e")
				reach1 := a.Conjuncts(
					end1,
					"e is a dart",
					"e has height 0 under the first labeling",
					"x runs to e")
				f, end2 := a.UnpackAs[portDart](
					GroupPremises(portMap, second, dart, At(RunLabelsDescend, V, σ, n, b, β, c, K2, G2, H2, x)), "f")
				reach2 := a.Conjuncts(
					end2,
					"f is a dart",
					"f has height 0 under the second labeling",
					"x runs to f")
				a.Show(
					"a terminal end fixes both, and two ends off the boundary have codes each at most the other",
					ByArith(
						GroupPremises(first, second, dart, reach1[1], reach1[2], end.At(K1, G1, H1, K2, G2, H2, x, e)),
						GroupPremises(second, first, dart, reach2[1], reach2[2], end.At(K2, G2, H2, K1, G1, H1, x, f))))
			}))
		zeros1 := a.Conjuncts(
			GroupPremises(portMap, injective, indices, first, At(RunLabelsZeros, V, σ, n, b, β, c, K1, G1, H1)),
			"the first labeling vanishes on the boundary and at the darts of kind 0 tagged by their code",
			"no run holds two zeros of the first labeling")
		zeros2 := a.Conjuncts(
			GroupPremises(
				portMap, injective, indices, second, At(RunLabelsZeros, V, σ, n, b, β, c, K2, G2, H2)),
			"the second labeling vanishes on the boundary and at the darts of kind 0 tagged by their code",
			"no run holds two zeros of the second labeling")
		byHeight := a.Have(
			"by induction on m, a dart of first height m has second height m",
			"∀m:num. ∀x:prod(num, num). x ∈ port_darts(V) ∧ H₁(x) = m ⇒ H₂(x) = m",
			Derive(func(a *Argument) {
				a.Induct("m")
				a.Base(
					"both heights vanish at the same darts",
					func(a *Argument) {
						x := a.FixAs[portDart]("x")
						start := a.Assume()
						a.Show(
							"read the zeros of both labelings",
							ByArith(start, kindsAndTags.At(x), zeros1[0].At(x), zeros2[0].At(x)))
					})
				a.Step(
					"a dart of positive height is one above the next dart of its run, under both labelings",
					func(a *Argument, ih Fact) {
						x := a.FixAs[portDart]("x")
						start := a.Conjuncts(
							a.Assume(),
							"x is a dart",
							"x has height m + 1 under the first labeling")
						next := a.TermAs[portDart]("port_rot(σ(x))")
						positive := a.Have(
							"x is no zero of the first labeling, so none of the second",
							"H₂(x) ≠ 0",
							By(
								start[0],
								start[1],
								kindsAndTags.At(x),
								zeros1[0].At(x),
								zeros2[0].At(x),
								peano.SucNotZero.At(a.TermAs[Nat]("m"))))
						a.Show(
							"the next dart has height m under both",
							ByArith(
								positive,
								start[0],
								start[1],
								first.At(x),
								second.At(x),
								GroupPremises(portMap, start[0], At(port_map.PortNextDart, V, σ, x)),
								ih.At(next)))
					})
			}))
		a.Show(
			"kinds, tags and heights agree",
			ByArith(inDarts, kindsAndTags.At(d), byHeight.At(H1.Apply(d), d)))
	}),
})}

// RunLabelsCount — a labeling that meets the run conditions has as many darts
// of height 0 as there are corner runs. Every run descends to a dart of height
// 0, which has the same run, so the runs are the runs of the darts of height
// 0; and no run holds two of them, so a run determines its dart of height 0.
var RunLabelsCount = runLabelsCountThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsCount",
	Key:  "prop_52d8b512c990c0fc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(port_darts(V), c)",
			"∀i:num. i < n ⇒ β(b(i)) = i + 1",
			"«run labels»(β, c, K, G, H)",
		},
		Conclusion: "card(port_runs(V, σ, n, b)) = card({d:prod(num, num) | d ∈ port_darts(V) ∧ H(d) = 0})",
		Abbrev: Abbrev{
			{Name: "zeros", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ H(d) = 0}"},
			{Name: "run darts", Text: "λd:prod(num, num). " +
				"    {e:prod(num, num) | e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e)}"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H *Arrow[portDart, Nat],
		portMap, injective, indices, labels Fact,
	) {
		C := a.TermAs[Set[portDart]]("port_boundary(n, b)")
		D := a.TermAs[Set[portDart]]("port_darts(V)")
		Z := a.TermAs[Set[portDart]]("«zeros»")
		class := a.TermAs[Fun[portDart, Set[portDart]]]("«run darts»")
		runs := a.Conjuncts(
			At(port_map.PortRunEquivalence, σ, C),
			"a dart starts an empty run",
			"a run read backwards is a run",
			"two runs meeting at a dart make one")
		zeros := a.Conjuncts(
			GroupPremises(portMap, injective, indices, labels, At(RunLabelsZeros, V, σ, n, b, β, c, K, G, H)),
			"the zeros are the boundary and the darts of kind 0 tagged by their code",
			"no run holds two zeros")
		sameClass := a.Have(
			"darts on one run have the same run",
			"∀d e:prod(num, num). port_run(σ, port_boundary(n, b), d, e) ⇒ «run darts»(d) = «run darts»(e)",
			Derive(func(a *Argument) {
				d, e := a.FixAs[portDart]("d"), a.FixAs[portDart]("e")
				run := a.Assume()
				a.Show(
					"a run from one continues to a run from the other",
					BySets(run, runs[1].At(d, e), runs[2]))
			}))
		covered := a.Have(
			"the run of a dart is the run of a dart of height 0",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
				},
				Conclusion: "∃e:prod(num, num). e ∈ «zeros» ∧ «run darts»(d) = «run darts»(e)",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				inDarts := a.Assume()
				e, descent := a.UnpackAs[portDart](
					GroupPremises(portMap, labels, inDarts, At(RunLabelsDescend, V, σ, n, b, β, c, K, G, H, d)), "e")
				reached := a.Conjuncts(
					descent,
					"e is a dart",
					"e has height 0",
					"d runs to e")
				a.Take(e)
				a.Show(
					"d and e lie on one run",
					By(reached[0], reached[1], sameClass.At(d, e), reached[2]))
			}))
		sameRuns := a.Have(
			"the runs are the runs of the darts of height 0",
			"port_runs(V, σ, n, b) = image(«run darts», «zeros»)",
			Simp(Fwd(port_map.PortRunsDef)),
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(set_basic.Extension)))
				x := a.FixAs[Set[portDart]]("x")
				a.Show(
					"a run of a dart is a run of a dart of height 0, and conversely",
					By(covered, set_basic.InImage.At(class, D, x), set_basic.InImage.At(class, Z, x)))
			}))
		separated := a.Have(
			"distinct darts of height 0 have distinct runs",
			"injective_on(«zeros», «run darts»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(a *Argument) {
				x, y := a.FixAs[portDart]("x"), a.FixAs[portDart]("y")
				given := a.Assume()
				reach := a.Have(
					"y lies on its own run, which is the run of x",
					"port_run(σ, port_boundary(n, b), x, y)",
					BySets(given, runs[0].At(y)))
				a.Show(
					"so y is the zero of the run of x",
					By(given, reach, zeros[1].At(x, y)))
			}))
		finiteZeros := a.Have(
			"the darts of height 0 are finitely many",
			"finite(«zeros»)",
			By(
				portMap,
				port_map.PortMapOnDef.At(V, σ),
				port_map.PortDartsFinite.At(V),
				finite_set.FiniteRestrict.At(D, a.TermAs[Set[portDart]]("λd:prod(num, num). H(d) = 0"))))
		a.Show(
			"an injective image of a finite set has its size",
			By(sameRuns, separated, finiteZeros, cardinality.CardImageInj.At(class, Z)))
	}),
})}

// RunLabelsChain — under a labeling that meets the run conditions, the run
// after a terminal ends at the next terminal exactly when the dart after the
// terminal has kind 1 and the next index as its tag. The run ends at a dart
// of height 0 with the same kind and tag; kind 1 puts that dart on the
// boundary, where the tag is its index.
var RunLabelsChain = runLabelsChainThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsChain",
	Key:  "prop_117f504bf3df7be5",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H:(prod(num, num) → num). " +
			"∀i:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_boundary(n, b) ⊆ port_darts(V)",
			"∀k:num. k < n ⇒ β(b(k)) = k + 1",
			"«run labels»(β, c, K, G, H)",
			"i < n",
		},
		Conclusion: "port_run(σ, port_boundary(n, b), port_rot(b(i)), b(rem(i + 1, n))) ⇔ " +
			"K(port_rot(b(i))) = 1 ∧ G(port_rot(b(i))) = rem(i + 1, n)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H *Arrow[portDart, Nat],
		i *Expr[Nat],
		portMap, boundary, indices, labels, below Fact,
	) {
		C := a.TermAs[Set[portDart]]("port_boundary(n, b)")
		D := a.TermAs[Set[portDart]]("port_darts(V)")
		d := a.TermAs[portDart]("port_rot(b(i))")
		j := a.TermAs[Nat]("rem(i + 1, n)")
		next := a.TermAs[portDart]("b(rem(i + 1, n))")
		index := a.Have(
			"the next index is an index",
			"rem(i + 1, n) < n",
			ByArith(below, nat_div_mod.Division.At(a.TermAs[Nat]("i + 1"), n)))
		terminals := a.Have(
			"the terminal and the next one lie on the boundary, and the dart after the terminal is a dart",
			"b(i) ∈ port_boundary(n, b) ∧ "+
				"b(rem(i + 1, n)) ∈ port_boundary(n, b) ∧ "+
				"port_rot(b(i)) ∈ port_darts(V)",
			By(
				below,
				index,
				boundary,
				port_map.PortBoundaryMember.At(n, b, a.TermAs[portDart]("b(i)")),
				port_map.PortBoundaryMember.At(n, b, next),
				set_basic.SubsetDef.At(C, D),
				port_map.PortRotDart.At(V, a.TermAs[portDart]("b(i)"))))
		a.Iff()
		a.Forward(
			"the run carries the kind and tag of the next terminal back to the dart after the terminal",
			func(a *Argument, run Fact) {
				a.Show(
					"the next terminal has kind 1 and its index as tag",
					ByArith(
						terminals,
						index,
						labels.At(next),
						indices.At(j),
						GroupPremises(
							portMap, labels, terminals, run, At(RunLabelsConstant, V, σ, n, b, β, c, K, G, H, d, next))))
			})
		a.Backward(
			"the dart after the terminal descends to a terminal, the one its tag names",
			func(a *Argument, reading Fact) {
				e, descent := a.UnpackAs[portDart](
					GroupPremises(portMap, labels, terminals, At(RunLabelsDescend, V, σ, n, b, β, c, K, G, H, d)), "e")
				reached := a.Conjuncts(
					descent,
					"e is a dart",
					"e has height 0",
					"the dart after the terminal runs to e")
				same := a.Have(
					"e has kind 1 and tag rem(i + 1, n)",
					"K(e) = 1 ∧ G(e) = rem(i + 1, n)",
					ByArith(
						reading,
						GroupPremises(
							portMap, labels, terminals, reached[2], At(RunLabelsConstant, V, σ, n, b, β, c, K, G, H, d, e))))
				onBoundary := a.Have(
					"kind 1 at height 0 puts e on the boundary",
					"e ∈ port_boundary(n, b)",
					ByArith(reached[0], reached[1], same, labels.At(e)))
				k, atK := a.ObtainAs[Nat](
					"e is the terminal at an index k",
					"∃k:num. k < n ∧ b(k) = e",
					By(onBoundary, port_map.PortBoundaryMember.At(n, b, e)))
				named := a.Have(
					"its tag is its index, so k is the next index",
					"k = rem(i + 1, n)",
					ByArith(atK, same, onBoundary, reached[0], labels.At(e), indices.At(k)))
				a.Show(
					"so e is the next terminal",
					By(Normalized, reached[2], atK, named))
			})
	}),
})}

// PortWalkEnd — the walk from a dart by rotation after pairing has exactly
// one end, and a step off the boundary keeps it. The end is the first terminal
// the walk meets, when it meets one, and its dart of least code otherwise: a
// walk meets its first terminal at one time, and the codes separate the darts.
// From the next dart off the boundary the walk meets the terminals one step
// sooner, and since every dart returns to itself (port_map.PortStepPeriodic) it meets
// the same darts.
var PortWalkEnd = portWalkEndThm{family.Add(registry.ProofEntry{
	Name: "PortWalkEnd",
	Key:  "prop_869e1375ddc4b818",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀c:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(port_darts(V), c)",
		},
		Conclusion: "(∀d:prod(num, num). d ∈ port_darts(V) ⇒ ∃e:prod(num, num). «walk end»(d, e)) ∧ " +
			"(∀d e f:prod(num, num). d ∈ port_darts(V) ∧ «walk end»(d, e) ∧ «walk end»(d, f) ⇒ f = e) ∧ " +
			"(∀d e:prod(num, num). " +
			"    d ∈ port_darts(V) ∧ d ∉ port_boundary(n, b) ∧ «walk end»(d, e) ⇒ «walk end»(«next»(d), e))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		c *Arrow[portDart, Nat],
		portMap, injective Fact,
	) {
		D := a.TermAs[Set[portDart]]("port_darts(V)")
		T := a.TermAs[Fun[portDart, portDart]]("«next»")
		maps := a.Have(
			"the step maps darts to darts",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ «next»(x) ∈ port_darts(V)",
			By(portMap, port_map.PortNextDart))
		walkIn := a.Have(
			"a walk from a dart stays among the darts",
			"∀k:num. ∀x:prod(num, num). x ∈ port_darts(V) ⇒ function_iterate(«next», k, x) ∈ port_darts(V)",
			Derive(func(a *Argument) {
				k := a.FixAs[Nat]("k")
				x := a.FixAs[portDart]("x")
				inside := a.Assume()
				a.Show(
					"the step keeps the darts",
					By(inside, maps, function_iterate.IterateStaysIn.At(D, T, x, k)))
			}))
		exists := a.Have(
			"the walk from a dart has an end",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ∃e:prod(num, num). «walk end»(d, e)",
			Derive(func(a *Argument) {
				a.FixAs[portDart]("d")
				a.Assume()
				a.Cases(a.TermAs[Bool]("∃k:num. function_iterate(«next», k, d) ∈ port_boundary(n, b)"))
				a.When(
					"the walk meets the boundary: its end is the first terminal it meets",
					func(a *Argument, meets Fact) {
						k, first := a.ObtainAs[Nat](
							"a first time the walk meets the boundary",
							"∃k:num. "+
								"    function_iterate(«next», k, d) ∈ port_boundary(n, b) ∧ "+
								"    (∀m:num. m < k ⇒ ¬(function_iterate(«next», m, d) ∈ port_boundary(n, b)))",
							By(
								meets,
								nat_order.WellOrdering.At(
									a.TermAs[Set[Nat]]("λk:num. function_iterate(«next», k, d) ∈ port_boundary(n, b)"))))
						a.Take(a.TermAs[portDart]("function_iterate(«next», k, d)"))
						a.Do(Left())
						a.Take(k)
						a.Show(
							"the first terminal on the walk",
							By(first))
					})
				a.Otherwise(
					"the walk never meets the boundary: its end is its dart of least code",
					func(a *Argument, never Fact) {
						_, least := a.ObtainAs[Nat](
							"a step at which the walk reaches its least code",
							"∃m:num. ∀l:num. c(function_iterate(«next», m, d)) ≤ c(function_iterate(«next», l, d))",
							Derive(func(a *Argument) {
								_, lowest := a.ObtainAs[Nat](
									"the least code on the walk",
									"∃v:num. "+
										"    (∃m:num. c(function_iterate(«next», m, d)) = v) ∧ "+
										"    (∀w:num. w < v ⇒ ¬(∃m:num. c(function_iterate(«next», m, d)) = w))",
									By(
										nat_order.WellOrdering.At(
											a.TermAs[Set[Nat]]("λv:num. ∃m:num. c(function_iterate(«next», m, d)) = v")),
										a.Have(
											"the walk has a code, at its start",
											"∃m:num. c(function_iterate(«next», m, d)) = c(d)",
											Witness(a.TermAs[Nat]("0")),
											By(Normalized, nat_arith.FunctionIterateZero.At(T, a.TermAs[portDart]("d"))))))
								parts := a.Conjuncts(
									lowest,
									"v is a code on the walk",
									"no code on the walk is below v")
								m, at := a.UnpackAs[Nat](parts[0], "m")
								a.Take(m)
								l := a.FixAs[Nat]("l")
								notBelow := a.Have(
									"the code at l is a code on the walk, so not below v",
									"¬(c(function_iterate(«next», l, d)) < v)",
									By(
										parts[1].At(a.TermAs[Nat]("c(function_iterate(«next», l, d))")),
										a.Have(
											"it is reached at l",
											"∃m:num. c(function_iterate(«next», m, d)) = c(function_iterate(«next», l, d))",
											Witness(l),
											ByArith())))
								a.Show(
									"so the code at m is at most it",
									ByArith(at, notBelow))
							}))
						a.Take(a.TermAs[portDart]("function_iterate(«next», m, d)"))
						a.Show(
							"the dart of least code on the walk",
							By(never, least))
					})
			}))
		unique := a.Have(
			"the walk from a dart has one end",
			"∀d e f:prod(num, num). d ∈ port_darts(V) ∧ «walk end»(d, e) ∧ «walk end»(d, f) ⇒ f = e",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				a.FixAs[portDart]("e")
				a.FixAs[portDart]("f")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"e is an end of the walk",
					"f is an end of the walk")
				a.Do(given[1].SplitDisj(
					LeftHolds(
						"e is the first terminal on the walk",
						Given(func(a *Argument, firstE Fact) {
							k, atK := a.UnpackAs[Nat](firstE, "k")
							reachE := a.Conjuncts(
								atK,
								"the walk reaches e at k",
								"e is a terminal",
								"the walk meets no terminal before k")
							a.Do(given[2].SplitDisj(
								LeftHolds(
									"f is the first terminal on the walk too",
									Given(func(a *Argument, firstF Fact) {
										l, atL := a.UnpackAs[Nat](firstF, "l")
										reachF := a.Conjuncts(
											atL,
											"the walk reaches f at l",
											"f is a terminal",
											"the walk meets no terminal before l")
										same := a.Have(
											"neither first time comes before the other",
											"l = k",
											ByArith(
												a.Have(
													"at the earlier of the two the walk would already meet the boundary",
													"¬(k < l) ∧ ¬(l < k)",
													By(Normalized, reachE[0], reachE[1], reachF[0], reachF[1], reachE[2].At(l), reachF[2].At(k)))))
										a.Show(
											"so the two terminals are one",
											By(reachE[0], reachF[0], same))
									})),
								RightHolds(
									"f is the least code of a walk that never meets the boundary",
									Given(func(a *Argument, never Fact) {
										a.Show(
											"which the walk does at k",
											By(reachE[0], reachE[1], never))
									}))))
						})),
					RightHolds(
						"e is the dart of least code on a walk that never meets the boundary",
						Given(func(a *Argument, leastE Fact) {
							a.Do(given[2].SplitDisj(
								LeftHolds(
									"f would be a terminal on the walk",
									Given(func(a *Argument, firstF Fact) {
										a.Show(
											"but the walk meets none",
											By(leastE, firstF))
									})),
								RightHolds(
									"f is the dart of least code too",
									Given(func(a *Argument, leastF Fact) {
										partsE := a.Conjuncts(
											leastE,
											"the walk meets no terminal",
											"the walk reaches e",
											"e has the least code on the walk")
										partsF := a.Conjuncts(
											leastF,
											"the walk meets no terminal",
											"the walk reaches f",
											"f has the least code on the walk")
										k, atK := a.UnpackAs[Nat](partsE[1], "k")
										l, atL := a.UnpackAs[Nat](partsF[1], "l")
										sameCode := a.Have(
											"the two ends have the same code, each at most the other",
											"c(f) = c(e)",
											ByArith(atK, atL, partsE[2].At(l), partsF[2].At(k)))
										a.Show(
											"c separates the darts of the walk",
											By(
												atK,
												atL,
												sameCode,
												given[0],
												walkIn.At(k, d),
												walkIn.At(l, d),
												injective,
												functions.InjectiveOnDef.At(D, c)))
									}))))
						}))))
			}))
		step := a.Have(
			"a step off the boundary keeps the end of the walk",
			Statement{
				Binders: "∀d e:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
					"d ∉ port_boundary(n, b)",
					"«walk end»(d, e)",
				},
				Conclusion: "«walk end»(«next»(d), e)",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				a.FixAs[portDart]("e")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"d lies off the boundary",
					"e is the end of the walk from d")
				a.Do(given[2].SplitDisj(
					LeftHolds(
						"e is the first terminal on the walk from d",
						Given(func(a *Argument, firstE Fact) {
							_, atK := a.UnpackAs[Nat](firstE, "k")
							nonzero := a.Have(
								"the walk does not start on the boundary",
								"¬(k = 0)",
								By(atK, given[1], nat_arith.FunctionIterateZero.At(T, d)))
							earlier := a.TermAs[Nat]("k - 1")
							a.Do(Left())
							a.Take(earlier)
							a.Show(
								"from the next dart the walk meets e one step sooner, and no terminal before",
								By(
									atK,
									a.Have(
										"k is one more than k − 1",
										"k = suc(k - 1)",
										ByArith(nonzero)),
									nat_arith.FunctionIterateSucInner.At(T, earlier, d),
									a.Have(
										"before then the walk from the next dart meets no terminal",
										"∀m:num. m < k - 1 ⇒ function_iterate(«next», m, «next»(d)) ∉ port_boundary(n, b)",
										Derive(func(a *Argument) {
											m := a.FixAs[Nat]("m")
											before := a.Assume()
											a.Show(
												"it is the walk from d one step later",
												By(
													nat_arith.FunctionIterateSucInner.At(T, m, d),
													atK,
													a.Have(
														"one step later is still before k",
														"suc(m) < k",
														ByArith(before))))
										}))))
						})),
					RightHolds(
						"e is the dart of least code on a walk from d that meets no terminal",
						Given(func(a *Argument, leastE Fact) {
							parts := a.Conjuncts(
								leastE,
								"the walk meets no terminal",
								"the walk reaches e",
								"e has the least code on the walk")
							k, atK := a.UnpackAs[Nat](parts[1], "k")
							p, back := a.UnpackAs[Nat](
								GroupPremises(portMap, given[0], At(port_map.PortStepPeriodic, V, σ, d)), "p")
							a.Show(
								"the walk from the next dart is the walk from d one step on, which returns to d",
								By(
									atK,
									a.Have(
										"it meets no terminal",
										"∀m:num. function_iterate(«next», m, «next»(d)) ∉ port_boundary(n, b)",
										Derive(func(a *Argument) {
											m := a.FixAs[Nat]("m")
											a.Show(
												"it is the walk from d one step later",
												By(nat_arith.FunctionIterateSucInner.At(T, m, d), parts[0].At(a.TermAs[Nat]("suc(m)"))))
										})),
									a.Have(
										"it reaches e after k + p − 1 steps",
										"function_iterate(«next», k + p - 1, «next»(d)) = e",
										By(
											atK,
											back,
											a.Have(
												"p is positive",
												"suc(k + p - 1) = k + p",
												ByArith(back)),
											nat_arith.FunctionIterateSucInner.At(T, a.TermAs[Nat]("k + p - 1"), d),
											nat_arith.FunctionIterateAdd.At(T, k, p, d))),
									a.Have(
										"its codes are codes of the walk from d",
										"∀m:num. c(e) ≤ c(function_iterate(«next», m, «next»(d)))",
										Derive(func(a *Argument) {
											m := a.FixAs[Nat]("m")
											a.Show(
												"it is the walk from d one step later",
												By(nat_arith.FunctionIterateSucInner.At(T, m, d), parts[2].At(a.TermAs[Nat]("suc(m)"))))
										}))))
						}))))
			}))
		a.Show(
			"the end exists, it is one, and a step off the boundary keeps it",
			By(exists, unique, step))
	}),
})}

// RunLabelsExist — a port map with one-to-one dart codes below A, its
// terminals among the darts, β one more than the index at each terminal and
// at most A terminals carries a labeling that meets the run conditions, with
// kinds that are bits, tags below A and heights below the number of darts.
// The walk from a dart has one end, kept by a step off the boundary
// (PortWalkEnd): the kind says whether the end is a terminal, the tag is the
// index of the terminal or the code of the end, and the height is the first
// time the walk reaches the end.
var RunLabelsExist = runLabelsExistThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsExist",
	Key:  "prop_af23d63d4153de67",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c:(prod(num, num) → num). " +
			"∀A:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"injective_on(port_darts(V), c)",
			"port_boundary(n, b) ⊆ port_darts(V)",
			"∀i:num. i < n ⇒ β(b(i)) = i + 1",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ c(d) < A",
			"n ≤ A",
		},
		Conclusion: "∃K G H:(prod(num, num) → num). " +
			"    «run labels»(β, c, K, G, H) ∧ " +
			"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ K(d) ≤ 1 ∧ G(d) < A ∧ H(d) < 4 * card(V))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c *Arrow[portDart, Nat],
		A *Expr[Nat],
		portMap, injective, boundary, indices, codes, few Fact,
	) {
		D := a.TermAs[Set[portDart]]("port_darts(V)")
		C := a.TermAs[Set[portDart]]("port_boundary(n, b)")
		T := a.TermAs[Fun[portDart, portDart]]("«next»")
		pairing := a.Conjuncts(
			a.Unfolded(portMap, port_map.PortMapOnDef),
			"V is finite",
			"σ fixes the pairs off the darts",
			"σ pairs the darts among themselves")
		darts := a.Conjuncts(
			GroupPremises(pairing[0], At(port_map.PortDartCount, V)),
			"the darts are finitely many",
			"there are four darts at each vertex")
		maps := a.Have(
			"the step maps darts to darts",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ «next»(x) ∈ port_darts(V)",
			By(portMap, port_map.PortNextDart))
		walkIn := a.Have(
			"a walk from a dart stays among the darts",
			"∀k:num. ∀x:prod(num, num). x ∈ port_darts(V) ⇒ function_iterate(«next», k, x) ∈ port_darts(V)",
			Derive(func(a *Argument) {
				k := a.FixAs[Nat]("k")
				x := a.FixAs[portDart]("x")
				inside := a.Assume()
				a.Show(
					"the step keeps the darts",
					By(inside, maps, function_iterate.IterateStaysIn.At(D, T, x, k)))
			}))
		inDarts := a.Have(
			"the terminals are darts",
			"∀x:prod(num, num). x ∈ port_boundary(n, b) ⇒ x ∈ port_darts(V)",
			By(boundary, set_basic.SubsetDef.At(C, D)))
		ends := a.Conjuncts(
			GroupPremises(portMap, injective, At(PortWalkEnd, V, σ, n, b, c)),
			"the walk from a dart has an end",
			"the walk from a dart has one end",
			"a step off the boundary keeps the end of the walk")
		exists, unique, step := ends[0], ends[1], ends[2]
		_, rDef := a.LetAs[Fun[portDart, portDart]](
			"R", "λd:prod(num, num). εe:prod(num, num). «walk end»(d, e)")
		R := a.TermAs[Fun[portDart, portDart]]("R")
		hasEnd := a.Have(
			"R picks the end of the walk from each dart",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «walk end»(d, R(d))",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				inside := a.Assume()
				a.Show(
					"the walk has an end, which R chooses",
					rDef.Rw(),
					By(HilbertDenoted, inside, exists.At(d)))
			}))
		reach := a.Have(
			"the walk from a dart reaches its end, a dart",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ∃k:num. function_iterate(«next», k, d) = R(d)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				inside := a.Assume()
				a.Show(
					"either kind of end lies on the walk",
					By(inside, hasEnd.At(d)))
			}))
		endIn := a.Have(
			"the end of a dart is a dart",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ R(d) ∈ port_darts(V)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				inside := a.Assume()
				k, atK := a.UnpackAs[Nat](GroupPremises(inside, reach.At(d)), "k")
				a.Show(
					"walks stay among the darts",
					By(Normalized, atK, inside, walkIn.At(k, d)))
			}))
		keeps := a.Have(
			"a step off the boundary keeps R",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ port_boundary(n, b) ⇒ R(«next»(d)) = R(d)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"d lies off the boundary")
				next := a.TermAs[portDart]("«next»(d)")
				a.Show(
					"R(d) is an end of the walk from the next dart, which has one end",
					By(
						given[0],
						given[1],
						hasEnd.At(d),
						hasEnd.At(next),
						maps.At(d),
						step.At(d, a.TermAs[portDart]("R(d)")),
						unique.At(next, a.TermAs[portDart]("R(d)"), a.TermAs[portDart]("R(«next»(d))"))))
			}))
		fixes := a.Have(
			"a terminal is its own end",
			"∀d:prod(num, num). d ∈ port_boundary(n, b) ⇒ R(d) = d",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				terminal := a.Assume()
				own := a.Have(
					"the walk from a terminal meets it at once",
					"«walk end»(d, d)",
					Left(),
					Witness(a.TermAs[Nat]("0")),
					By(
						terminal,
						nat_arith.FunctionIterateZero.At(T, d),
						a.Have(
							"no time comes before 0",
							"∀m:num. ¬(m < 0)",
							ByArith())))
				a.Show(
					"the walk has one end",
					By(terminal, own, inDarts.At(d), hasEnd.At(d), unique.At(d, d, a.TermAs[portDart]("R(d)"))))
			}))
		least := a.Have(
			"an end off the boundary has the least code on the walk",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ R(d) ∉ port_boundary(n, b) ⇒ c(R(d)) ≤ c(d)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"R(d) lies off the boundary")
				a.Show(
					"the walk starts at d",
					By(given[0], given[1], hasEnd.At(d), nat_arith.FunctionIterateZero.At(T, d)))
			}))
		h, firstHit := a.UnpackAs[Fun[portDart, Nat]](
			GroupPremises(reach, function_iterate.FirstHitChoice.At(D, T, R)), "h")
		terminalIndex := a.Have(
			"a terminal's β is one more than its index",
			"∀d:prod(num, num). d ∈ port_boundary(n, b) ⇒ ∃i:num. i < n ∧ b(i) = d ∧ β(d) = i + 1",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				terminal := a.Assume()
				i, atI := a.ObtainAs[Nat](
					"d is the terminal at an index i",
					"∃i:num. i < n ∧ b(i) = d",
					By(terminal, port_map.PortBoundaryMember.At(n, b, d)))
				a.Take(i)
				a.Show(
					"read β there",
					By(Normalized, atI, indices.At(i)))
			}))
		a.Take(a.TermAs[Fun[portDart, Nat]]("λd:prod(num, num). COND(R(d) ∈ port_boundary(n, b), 1, 0)"))
		a.Take(a.TermAs[Fun[portDart, Nat]](
			"λd:prod(num, num). COND(R(d) ∈ port_boundary(n, b), β(R(d)) - 1, c(R(d)))"))
		a.Take(h)
		a.Do(SplitConj(
			Case(
				"the kind, tag and height meet the run conditions",
				Derive(func(a *Argument) {
					d := a.FixAs[portDart]("d")
					inside := a.Assume()
					next := a.TermAs[portDart]("«next»(d)")
					a.Do(SplitConj(
						Case(
							"off the boundary the next dart has the same end, and the height drops by one",
							Derive(func(a *Argument) {
								off := a.Assume()
								hitHere := firstHit.At(d)
								zero := a.Have(
									"the height is 0 exactly at the end",
									"h(d) = 0 ⇔ d = R(d)",
									By(
										inside,
										hitHere,
										function_iterate.FirstHitZero.At(T, d, a.TermAs[portDart]("R(d)"), a.TermAs[Nat]("h(d)"))))
								drop := a.Have(
									"away from the end the height is one more than at the next dart",
									"d ≠ R(d) ⇒ h(d) = 1 + h(«next»(d))",
									Derive(func(a *Argument) {
										away := a.Assume()
										a.Show(
											"both walks first reach the same end",
											By(
												away,
												inside,
												off,
												hitHere,
												maps.At(d),
												firstHit.At(next),
												keeps.At(d),
												function_iterate.FirstHitStep.At(
													T,
													d,
													a.TermAs[portDart]("R(d)"),
													a.TermAs[Nat]("h(d)"),
													a.TermAs[Nat]("h(«next»(d))"))))
									}))
								a.Show(
									"read the kind and tag at the common end",
									ByArith(off, inside, zero, drop, keeps.At(d), least.At(d)))
							})),
						Case(
							"a terminal is its own end, at height 0, tagged by its index",
							Derive(func(a *Argument) {
								terminal := a.Assume()
								_, atI := a.UnpackAs[Nat](GroupPremises(terminal, terminalIndex.At(d)), "i")
								ground := a.Have(
									"the walk from a terminal is at its end at once",
									"h(d) = 0",
									By(
										terminal,
										inside,
										firstHit.At(d),
										fixes.At(d),
										function_iterate.FirstHitZero.At(T, d, a.TermAs[portDart]("R(d)"), a.TermAs[Nat]("h(d)"))))
								a.Show(
									"read the conditions at the terminal",
									ByArith(terminal, atI, fixes.At(d), ground))
							}))))
				})),
			Case(
				"the kind is a bit, the tag is below A and the height below the number of darts",
				Derive(func(a *Argument) {
					d := a.FixAs[portDart]("d")
					inside := a.Assume()
					end := a.TermAs[portDart]("R(d)")
					a.Cases(a.TermAs[Bool]("R(d) ∈ port_boundary(n, b)"))
					a.When(
						"the end is a terminal, whose index is below n",
						func(a *Argument, terminal Fact) {
							_, atI := a.UnpackAs[Nat](GroupPremises(terminal, terminalIndex.At(end)), "i")
							a.Show(
								"read the bounds",
								ByArith(
									terminal,
									atI,
									few,
									darts[1],
									GroupPremises(
										darts[0],
										maps,
										inside,
										firstHit.At(d),
										function_iterate.FirstHitBound.At(D, T, d, end, a.TermAs[Nat]("h(d)")))))
						})
					a.Otherwise(
						"the end is a dart off the boundary, whose code is below A",
						func(a *Argument, offEnd Fact) {
							a.Show(
								"read the bounds",
								ByArith(
									offEnd,
									codes.At(end),
									endIn.At(d),
									inside,
									darts[1],
									GroupPremises(
										darts[0],
										maps,
										inside,
										firstHit.At(d),
										function_iterate.FirstHitBound.At(D, T, d, end, a.TermAs[Nat]("h(d)")))))
						})
				}))))
	}),
})}

// RunLabelsTransfer — the run conditions are read at the darts and at the
// next dart of a run after each, which is again a dart, so labelings that
// agree on the darts meet them together.
var RunLabelsTransfer = runLabelsTransferThm{family.Add(registry.ProofEntry{
	Name: "RunLabelsTransfer",
	Key:  "prop_aee8d96458fe3185",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀β c K G H K₂ G₂ H₂:(prod(num, num) → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀e:prod(num, num). e ∈ port_darts(V) ⇒ K₂(e) = K(e) ∧ G₂(e) = G(e) ∧ H₂(e) = H(e)",
			"«run labels»(β, c, K, G, H)",
			"d ∈ port_darts(V)",
		},
		Conclusion: "«meets»(β, c, K₂, G₂, H₂, d)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[portDart, portDart],
		n *Expr[Nat],
		b *Arrow[Nat, portDart],
		β, c, K, G, H, K2, G2, H2 *Arrow[portDart, Nat],
		d *Expr[portDart],
		portMap, agree, runs, dart Fact,
	) {
		next := a.TermAs[portDart]("port_rot(σ(d))")
		nextIn := a.Have(
			"the next dart of the run is a dart",
			"port_rot(σ(d)) ∈ port_darts(V)",
			By(portMap, dart, At(port_map.PortNextDart, V, σ, d)))
		here := a.Conjuncts(
			GroupPremises(dart, agree.At(d)),
			"the kinds agree at d",
			"the tags agree at d",
			"the heights agree at d")
		there := a.Conjuncts(
			GroupPremises(nextIn, agree.At(next)),
			"the kinds agree at the next dart",
			"the tags agree at the next dart",
			"the heights agree at the next dart")
		a.Do(here[0].Rw(), here[1].Rw(), here[2].Rw(), there[0].Rw(), there[1].Rw(), there[2].Rw())
		a.Show(
			"the conditions at d",
			By(dart, runs.At(d)))
	}),
})}
