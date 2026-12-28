package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CatalogWeight — the weight of an assembly of windows factors over its windows: let a port map σ
// on V be cut by a labelling q into the parts P, each part laid out by π one-to-one onto the vertices
// of a window U(i) with a map τ(i) of its darts, so that σ within a part is τ(i) there and every cut
// dart lands on an open dart of its window. Then the contraction of σ, each vertex v reading the
// table w of its part at π(v), is the sum, over the labellings z of the cut darts that agree across
// each cut wire, of the product over the parts of the contractions of their windows, each open dart
// of a window reading the label of the dart of V over it. The contraction factors over the parts at
// the labels of the cut darts (PortContractParts); on each part, its table is its window's at π, an
// open dart reads its own label back through the window, and π is an isomorphism of σ within the
// part onto τ(i), so the part relabels as its window (PortContractRelabel).
var CatalogWeight = catalogWeightThm{family.Add(registry.ProofEntry{
	Name: "CatalogWeight",
	Key:  "prop_d5c174249466668f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀P:set(A). " +
			"∀q:(num → A). " +
			"∀π:(num → num). " +
			"∀U:(A → set(num)). " +
			"∀τ:(A → prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(A → num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"image(q, V) = P",
			"∀i:A. i ∈ P ⇒ bijective_on(«part»(i), U(i), π)",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ q(fst(σ(d))) = q(fst(d)) ⇒ " +
				"    port_dart_map(π, σ(d)) = τ(q(fst(d)), port_dart_map(π, d))",
			"∀d:prod(num, num). d ∈ «cut» ⇒ τ(q(fst(d)), port_dart_map(π, d)) = port_dart_map(π, d)",
		},
		Conclusion: "port_contract(V, σ, m, λv:num. λy:(num → num). w(q(v), π(v), y), x) = " +
			"Σ_{z∈«labels»} Π_{i∈P} port_contract(U(i), τ(i), m, w(i), λe:prod(num, num). «read»(z, «over»(i, e)))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(σ(d))) ≠ q(fst(d))}"},
			{Name: "labels", Text: "{z:prod(num, num) → num | " +
				"    z ∈ port_states(«cut», m) ∧ (∀d:prod(num, num). d ∈ «cut» ⇒ z(d) = z(σ(d)))}"},
			{Name: "part", Text: "λi:A. {v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "read", Text: "λz:prod(num, num) → num. λd:prod(num, num). COND(d ∈ «cut», z(d), x(d))"},
			{Name: "over", Text: "λi:A. λe:prod(num, num). port_dart_map(inverse_on(«part»(i), π), e)"},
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
			τ *Arrow2[A, Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			w *Expr[Fun3[A, Nat, Fun[Nat, Nat], Int]],
			x *Arrow[Prod[Nat, Nat], Nat],
			portMap, parts, windows, inside, cutOpen Fact,
		) {
			wires := a.Have(
				"restricted to a part, σ is carried to the window's τ",
				Statement{
					Binders: "∀i:A. ∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(«part»(i))",
					},
					Conclusion: "port_dart_map(π, port_internal(«part»(i), σ, d)) = τ(i, port_dart_map(π, d))",
				},
				Derive(func(b *Argument) {
					b.FixAs[A]("i")
					d := b.FixAs[Prod[Nat, Nat]]("d")
					inPart := b.Assume()
					b.Cases(b.TermAs[Bool]("σ(d) ∈ port_darts(«part»(i))"))
					b.When(
						"σ joins d within the part",
						func(c *Argument, mateIn Fact) {
							within := c.Have(
								"d is a dart of V whose mate lies in its part",
								"d ∈ port_darts(V) ∧ q(fst(d)) = i ∧ q(fst(σ(d))) = i",
								BySets(inPart, mateIn, port_map.PortDartMember))
							c.Show(
								"the restriction keeps the mate, which τ gives",
								Simp(Fwd(port_map.PortInternalDef)),
								By(inPart, mateIn, within, inside.At(d)))
						})
					b.Otherwise(
						"σ joins d to another part",
						func(c *Argument, mateOut Fact) {
							dart := c.Have(
								"d and its mate are darts of V, d in part i",
								"d ∈ port_darts(V) ∧ q(fst(d)) = i ∧ σ(d) ∈ port_darts(V)",
								BySets(portMap, inPart, port_map.PortMapOnDef, port_map.PortDartMember))
							cut := c.Have(
								"so d is cut",
								"d ∈ «cut» ∧ q(fst(d)) = i",
								BySets(mateOut, dart, port_map.PortDartMember))
							c.Show(
								"the restriction fixes d, as τ fixes its image",
								Simp(Fwd(port_map.PortInternalDef)),
								By(mateOut, cut, cutOpen.At(d)))
						})
				}))
			partwise := a.Have(
				"each part, its labels read from z, contracts as its window",
				Statement{
					Binders: "∀z:prod(num, num) → num. ∀i:A.",
					Hypotheses: []string{
						"i ∈ P",
					},
					Conclusion: "port_contract(«part»(i), " +
						"    port_internal(«part»(i), σ), " +
						"    m, " +
						"    λv:num. λy:(num → num). w(q(v), π(v), y), " +
						"    «read»(z)) = " +
						"port_contract(U(i), τ(i), m, w(i), λe:prod(num, num). «read»(z, «over»(i, e)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					i := b.FixAs[A]("i")
					occurs := b.Assume()
					part := b.TermAs[Set[Nat]]("«part»(i)")
					restricted := b.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part»(i), σ)")
					window := b.Have(
						"π lays the part out one-to-one onto U(i)",
						"injective_on(«part»(i), π) ∧ image(π, «part»(i)) = U(i)",
						By(occurs, windows.At(i), functions.BijectiveOnDef))
					partMap := b.Have(
						"σ restricted to the part is a port map",
						"port_map_on(«part»(i), port_internal(«part»(i), σ))",
						BySets(portMap, port_map.PortInternalMap.At(V, part, σ)))
					iso := b.Have(
						"and π carries it isomorphically onto the window's τ",
						"port_isomorphism(«part»(i), port_internal(«part»(i), σ), U(i), τ(i), π)",
						By(occurs, windows.At(i), wires.At(i), port_map.PortIsomorphismDef))
					tables := b.Have(
						"on the part, q is i",
						"∀v:num. ∀y:(num → num). v ∈ «part»(i) ⇒ w(q(v), π(v), y) = w(i, π(v), y)",
						BySets())
					readBack := b.Have(
						"a dart of the part is the dart over its image",
						"∀d:prod(num, num). d ∈ port_darts(«part»(i)) ⇒ «over»(i, port_dart_map(π, d)) = d",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							inPart := c.Assume()
							c.Show(
								"the inverse of π returns its vertex",
								Simp(Fwd(port_map.PortDartMapDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
								By(
									inPart,
									window,
									port_map.PortDartMember.At(part, d),
									functions.InverseOnLeft.At(part, π, c.TermAs[Nat]("fst(d)")),
									pairs.PairEta.At(d)))
						}))
					openLabels := b.Have(
						"an open dart of the part reads its own label back through the window",
						Statement{
							Binders: "∀d:prod(num, num).",
							Hypotheses: []string{
								"d ∈ port_open(«part»(i), port_internal(«part»(i), σ))",
							},
							Conclusion: "«read»(z, d) = «read»(z, «over»(i, port_dart_map(π, d)))",
						},
						BySets(readBack, port_map.PortOpenDef))
					tableI := b.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). w(i, π(v), y)")
					read := b.TermAs[Fun[Prod[Nat, Nat], Nat]]("«read»(z)")
					b.Show(
						"weights, labels and the relabelling of the part",
						CalcEq(
							Leg(
								b.TermAs[Int](
									"port_contract(«part»(i), "+
										"    port_internal(«part»(i), σ), "+
										"    m, "+
										"    λv:num. λy:(num → num). w(i, π(v), y), "+
										"    «read»(z))"),
								"the part reads the table of i",
								By(
									tables,
									At(
										disk_value.PortContractOpenCongruence,
										part,
										restricted,
										m,
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). w(q(v), π(v), y)"),
										tableI,
										read))),
							Leg(
								b.TermAs[Int](
									"port_contract(«part»(i), "+
										"    port_internal(«part»(i), σ), "+
										"    m, "+
										"    λv:num. λy:(num → num). w(i, π(v), y), "+
										"    λd:prod(num, num). «read»(z, «over»(i, port_dart_map(π, d))))"),
								"its open darts read their labels through the window",
								By(
									openLabels,
									disk_value.PortContractOpenLabels.At(
										part,
										restricted,
										m,
										tableI,
										read,
										b.TermAs[Fun[Prod[Nat, Nat], Nat]](
											"λd:prod(num, num). «read»(z, «over»(i, port_dart_map(π, d)))")))),
							FinalLeg(
								"and the part relabels as its window",
								By(
									partMap,
									iso,
									At(
										disk_value.PortContractRelabel,
										b.TermAs[Set[Nat]]("U(i)"),
										part,
										b.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ(i)"),
										restricted,
										π,
										m,
										b.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("w(i)"),
										b.TermAs[Fun[Prod[Nat, Nat], Nat]]("λe:prod(num, num). «read»(z, «over»(i, e))"))))))
				}))
			products := a.Have(
				"so at every labelling of the cut darts the products over the parts agree",
				"∀z:prod(num, num) → num. "+
					"    Π_{i∈P} port_contract(«part»(i), port_internal(«part»(i), σ), m, λv:num. λy:(num → num). w(q(v), π(v), y), «read»(z)) = "+
					"    Π_{i∈P} port_contract(U(i), τ(i), m, w(i), λe:prod(num, num). «read»(z, «over»(i, e)))",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					b.Show(
						"part by part",
						By(
							partwise.At(z),
							monoidal.Congruence.Read(int_ring.MonoidalMul).At(
								P,
								b.TermAs[Fun[A, Int]](
									"λi:A. "+
										"    port_contract(«part»(i), "+
										"        port_internal(«part»(i), σ), "+
										"        m, "+
										"        λv:num. λy:(num → num). w(q(v), π(v), y), "+
										"        «read»(z))"),
								b.TermAs[Fun[A, Int]](
									"λi:A. port_contract(U(i), τ(i), m, w(i), λe:prod(num, num). «read»(z, «over»(i, e)))")),
							int_product.IntProductDef))
				}))
			a.Show(
				"factor over the parts at the labels of the cut darts, then lay each part out as its window",
				By(
					portMap,
					parts,
					products,
					At(
						disk_value.PortContractParts,
						V,
						σ,
						q,
						m,
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("λv:num. λy:(num → num). w(q(v), π(v), y)"),
						x),
					int_sum.Congruence.At(
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labels»"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λz:prod(num, num) → num. "+
								"    Π_{i∈P} port_contract(«part»(i), port_internal(«part»(i), σ), m, λv:num. λy:(num → num). w(q(v), π(v), y), «read»(z))"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λz:prod(num, num) → num. "+
								"    Π_{i∈P} port_contract(U(i), τ(i), m, w(i), λe:prod(num, num). «read»(z, «over»(i, e)))"))))
		}),
})}
