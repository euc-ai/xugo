package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// PortContractRelabel — a contraction does not see the names of its vertices: when π is an
// isomorphism of the port map μ on V onto τ on U, the contraction of μ on V, each vertex v reading
// the table of π(v) and each open dart the label of its image, is the contraction of τ on U. Pulling a labelling of U's darts back along π is a
// one-to-one correspondence onto the labellings of V's darts, inverse to pushing a labelling forward
// along the inverse of π, and the product over V of the tables at a pulled labelling is the product
// over U at the labelling itself.
var PortContractRelabel = portContractRelabelThm{family.Add(registry.ProofEntry{
	Name: "PortContractRelabel",
	Key:  "prop_d2fad48ee2183aec",
	Build: family.Theorem(Statement{
		Binders: "∀U V:set(num). " +
			"∀τ μ:(prod(num, num) → prod(num, num)). " +
			"∀π:(num → num). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, μ)",
			"port_isomorphism(V, μ, U, τ, π)",
		},
		Conclusion: "port_contract(V, " +
			"    μ, " +
			"    m, " +
			"    λv:num. λy:(num → num). w(π(v), y), " +
			"    λd:prod(num, num). x(port_dart_map(π, d))) = " +
			"port_contract(U, τ, m, w, x)",
		Abbrev: Abbrev{
			{Name: "labelsV", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), m) ∧ " +
				"    (∀d:prod(num, num). " +
				"        d ∈ port_darts(V) ⇒ y(d) = y(μ(d)) ∧ (μ(d) = d ⇒ y(d) = x(port_dart_map(π, d))))}"},
			{Name: "labelsU", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(U), m) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(U) ⇒ y(d) = y(τ(d)) ∧ (τ(d) = d ⇒ y(d) = x(d)))}"},
			{Name: "pulled", Text: "λy:prod(num, num) → num. λd:prod(num, num). " +
				"    COND(d ∈ port_darts(V), y(port_dart_map(π, d)), 0)"},
			{Name: "pushed", Text: "λz:prod(num, num) → num. λe:prod(num, num). " +
				"    COND(e ∈ port_darts(U), z(port_dart_map(inverse_on(V, π), e)), 0)"},
		},
	},
		func(
			a *Argument,
			U, V *Expr[Set[Nat]],
			τ, μ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			π *Arrow[Nat, Nat],
			m *Expr[Nat],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
			mapV, iso Fact,
		) {
			parts := a.Conjuncts(
				a.Simplified(iso, Fwd(port_map.PortIsomorphismDef)),
				"π maps V one-to-one onto U",
				"and carries each dart of V with its μ-mate to a dart of U with its τ-mate")
			carried := parts[1]
			sides := a.Conjuncts(
				a.Simplified(parts[0], Fwd(functions.BijectiveOnDef)),
				"π is one-to-one on V",
				"and maps V onto U")
			oneToOne, onto := sides[0], sides[1]
			darts := a.Have(
				"π carries the darts of V one-to-one onto those of U, the inverse of π carrying them back",
				"(∀d:prod(num, num). "+
					"    d ∈ port_darts(V) ⇒ "+
					"    port_dart_map(π, d) ∈ port_darts(U) ∧ "+
					"    port_dart_map(inverse_on(V, π), port_dart_map(π, d)) = d) ∧ "+
					"(∀e:prod(num, num). "+
					"    e ∈ port_darts(U) ⇒ "+
					"    port_dart_map(inverse_on(V, π), e) ∈ port_darts(V) ∧ "+
					"    port_dart_map(π, port_dart_map(inverse_on(V, π), e)) = e)",
				SplitConj(
					Case(
						"a dart of V goes to a dart of U, which the inverse of π returns",
						Derive(func(b *Argument) {
							d := b.FixAs[Prod[Nat, Nat]]("d")
							inV := b.Assume()
							v := b.TermAs[Nat]("fst(d)")
							b.Show(
								"its vertex lies in V, so its image lies in U = image(π, V)",
								By(
									onto,
									oneToOne,
									inV,
									port_map.PortDartMember.At(V, d),
									port_map.PortDartAt.At(U, b.TermAs[Nat]("π(fst(d))"), b.TermAs[Nat]("snd(d)")),
									set_image.FunInImage.At(π, V, v),
									functions.InverseOnLeft.At(V, π, v),
									pairs.PairEta.At(d),
									port_map.PortDartMapDef,
									pairs.Fst,
									pairs.Snd))
						})),
					Case(
						"a dart of U comes back to a dart of V",
						Derive(func(b *Argument) {
							e := b.FixAs[Prod[Nat, Nat]]("e")
							inU := b.Assume()
							u := b.TermAs[Nat]("fst(e)")
							b.Show(
								"its vertex lies in image(π, V), so the inverse of π takes it into V",
								By(
									onto,
									inU,
									port_map.PortDartMember.At(U, e),
									port_map.PortDartAt.At(V, b.TermAs[Nat]("inverse_on(V, π, fst(e))"), b.TermAs[Nat]("snd(e)")),
									functions.InverseOnIn.At(V, π, u),
									functions.InverseOnRight.At(V, π, u),
									pairs.PairEta.At(e),
									port_map.PortDartMapDef,
									pairs.Fst,
									pairs.Snd))
						}))))
			labelsU := a.Have(
				"a labelling of U is below m on its darts, agrees across each "+
					"wire of τ, reads x at each open dart and is 0 off the darts",
				"∀y:prod(num, num) → num. "+
					"    y ∈ «labelsU» ⇔ "+
					"    (∀e:prod(num, num). "+
					"        e ∈ port_darts(U) ⇒ y(e) < m ∧ y(e) = y(τ(e)) ∧ (τ(e) = e ⇒ y(e) = x(e))) ∧ "+
					"    (∀e:prod(num, num). e ∉ port_darts(U) ⇒ y(e) = 0)",
				Simp(Fwd(PortStatesMember)),
				BySets())
			labelsV := a.Have(
				"a labelling of V is below m on its darts, agrees across each wire "+
					"of μ, reads x at the image of each open dart and is 0 off the darts",
				"∀z:prod(num, num) → num. "+
					"    z ∈ «labelsV» ⇔ "+
					"    (∀d:prod(num, num). "+
					"        d ∈ port_darts(V) ⇒ "+
					"        z(d) < m ∧ z(d) = z(μ(d)) ∧ (μ(d) = d ⇒ z(d) = x(port_dart_map(π, d)))) ∧ "+
					"    (∀d:prod(num, num). d ∉ port_darts(V) ⇒ z(d) = 0)",
				Simp(Fwd(PortStatesMember)),
				BySets())
			wires := a.Have(
				"μ joins the darts of V among themselves, as τ joins their images",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "μ(d) ∈ port_darts(V) ∧ port_dart_map(π, μ(d)) = τ(port_dart_map(π, d))",
				},
				By(carried, mapV, port_map.PortMapOnDef))
			forth := a.Have(
				"pulled back along π, a labelling of U is one of V, which "+
					"pushed forward returns it, at the same product of tables",
				Statement{
					Binders: "∀y:prod(num, num) → num.",
					Hypotheses: []string{
						"y ∈ «labelsU»",
					},
					Conclusion: "«pulled»(y) ∈ «labelsV» ∧ " +
						"«pushed»(«pulled»(y)) = y ∧ " +
						"Π_{v∈V} w(π(v), λi:num. COND(i < 4, «pulled»(y, (v, i)), 0)) = " +
						"Π_{u∈U} w(u, λi:num. COND(i < 4, y((u, i)), 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					inU := b.Assume()
					b.Show(
						"it is a labelling of V, pushing it forward undoes the pull, and the products agree",
						SplitConjAll(
							Case(
								"the pulled labelling agrees across each wire of μ and reads x at each open dart",
								By(
									labelsU.At(y),
									labelsV.At(b.TermAs[Fun[Prod[Nat, Nat], Nat]]("«pulled»(y)")),
									wires,
									darts,
									inU)),
							Case(
								"pushed forward, it returns y",
								Funext(),
								By(labelsU.At(y), inU, darts)),
							Case(
								"the product over V is the product over its image U",
								Derive(func(c *Argument) {
									factors := c.Have(
										"each vertex v of V reads at its ports the labels y gives the ports of π(v)",
										Statement{
											Binders: "∀v:num.",
											Hypotheses: []string{
												"v ∈ V",
											},
											Conclusion: "w(π(v), λi:num. COND(i < 4, «pulled»(y, (v, i)), 0)) = " +
												"w(π(v), λi:num. COND(i < 4, y((π(v), i)), 0))",
										},
										Derive(func(e *Argument) {
											v := e.FixAs[Nat]("v")
											inV := e.Assume()
											ports := e.Have(
												"port by port, (v, i) is a dart of V for i < 4",
												"(λi:num. COND(i < 4, «pulled»(y, (v, i)), 0)) = (λi:num. COND(i < 4, y((π(v), i)), 0))",
												Funext(),
												e.ForEach(func(i *Expr[Nat]) Action {
													return By(
														Normalized,
														inV,
														port_map.PortDartAt.At(V, v, i),
														port_map.PortDartMapDef,
														pairs.Fst.At(v, i),
														pairs.Snd.At(v, i))
												}))
											e.Show(
												"so the tables read the same labels",
												By(ports))
										}))
									c.Show(
										"multiply over V, then over its image U",
										By(
											factors,
											onto,
											oneToOne,
											monoidal.Congruence.Read(int_ring.MonoidalMul).At(
												V,
												c.TermAs[Fun[Nat, Int]]("λv:num. w(π(v), λi:num. COND(i < 4, «pulled»(y, (v, i)), 0))"),
												c.TermAs[Fun[Nat, Int]]("λv:num. w(π(v), λi:num. COND(i < 4, y((π(v), i)), 0))")),
											monoidal.Image.Read(int_ring.MonoidalMul).At(
												π,
												c.TermAs[Fun[Nat, Int]]("λu:num. w(u, λi:num. COND(i < 4, y((u, i)), 0))"),
												V),
											int_product.IntProductDef,
											functions.ComposeApply))
								}))))
				}))
			back := a.Have(
				"pushed forward along the inverse of π, a labelling of V is one of U, which pulled back returns it",
				"∀z:(prod(num, num) → num). z ∈ «labelsV» ⇒ «pushed»(z) ∈ «labelsU» ∧ «pulled»(«pushed»(z)) = z",
				Derive(func(b *Argument) {
					z := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					inV := b.Assume()
					b.Show(
						"it is a labelling of U, and pulling it back undoes the push",
						SplitConj(
							Case(
								"the pushed labelling agrees across each wire of τ and reads x at each open dart",
								By(
									labelsU.At(b.TermAs[Fun[Prod[Nat, Nat], Nat]]("«pushed»(z)")),
									labelsV.At(z),
									wires,
									inV,
									darts)),
							Case(
								"pulled back, it returns z",
								Funext(),
								By(labelsV.At(z), inV, darts))))
				}))
			a.Show(
				"so the two contractions sum the same products over corresponding labellings",
				By(
					back,
					forth,
					monoidal.Reindex.Read(int_ring.MonoidalAdd).At(
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelsU»"),
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelsV»"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λy:prod(num, num) → num. Π_{u∈U} w(u, λi:num. COND(i < 4, y((u, i)), 0))"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λz:prod(num, num) → num. Π_{v∈V} w(π(v), λi:num. COND(i < 4, z((v, i)), 0))"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]("«pulled»"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]("«pushed»")),
					port_map.PortContractDef,
					int_sum.IntSumDef))
		}),
})}
