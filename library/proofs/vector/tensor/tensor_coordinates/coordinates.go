// coordinates.go — the coordinate arrays on J as the tensor product of the
// arrays on S and the arrays on J ∖ S: cutting a choice of labels over J at S
// pairs the choices over the two parts, the juxtaposition of two arrays is
// bilinear and takes a pair of generators to the generator at their glued
// choice, and the map it induces out of the tensor product has an inverse.

package tensor_coordinates

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tensor_product"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// A choice of one label at every site, a pair of two choices, and an array:
// a coefficient at every choice.
type (
	labelChoice = Fun2[B, Nat, Nat]
	choicePair  = Prod[labelChoice, labelChoice]
	coordArray  = Fun[labelChoice, A]
	// The arrays on a set of sites as a module, a member of the tensor
	// product of two of them, and that tensor product as a module.
	coordModule   = module_record.ModuleOps[A, coordArray]
	tensorElement = Set[Fun[Prod[coordArray, coordArray], A]]
	tensorModule  = module_record.ModuleOps[A, tensorElement]
)

// BoxRestrict — the part on K of a choice over J is a choice over K, for K
// inside J: on K it keeps the choice's labels, which lie in L since K lies in
// J, and off K it is the label λk. 0.
var BoxRestrict = boxRestrictThm{family.Add(registry.ProofEntry{
	Name: "BoxRestrict",
	Key:  "prop_5e384087ccd0ffc7",
	Build: family.Theorem(Statement{
		Binders: "∀J K:set(B). ∀L:(B → set(num → num)). ∀y:(B → num → num).",
		Hypotheses: []string{
			"K ⊆ J",
			"y ∈ «box»(L, J)",
		},
		Conclusion: "normalize_on(K, λk:num. 0, y) ∈ «box»(L, K)",
	}, func(
		a *Argument,
		J, K *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		y *Expr[labelChoice],
		inside, choice Fact,
	) {
		labels := a.Unfolded(choice, indexed_functions.IndexedFunctionsDef)
		a.Show(
			"on K the part reads y's labels, which lie in L since K lies in J, and off K it is λk. 0",
			Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(functions.NormalizeOnDef)),
			BySets(labels, inside))
	}),
})}

// BoxSplit — cutting a choice over J into its parts on S and on J ∖ S is a
// bijection of the choices over J onto the pairs of a choice over S and a
// choice over J ∖ S. Two choices over J with the same parts agree on S and
// on J ∖ S, so on J, and are equal; the parts of a choice over J are choices
// over S and over J ∖ S; and two such choices u and v are the parts of the
// choice that is u on S and v elsewhere, which is a choice over J.
var BoxSplit = boxSplitThm{family.Add(registry.ProofEntry{
	Name: "BoxSplit",
	Key:  "prop_56cf74bfd17b6414",
	Build: family.Theorem(Statement{
		Binders:    "∀J S:set(B). ∀L:(B → set(num → num)).",
		Hypotheses: []string{"S ⊆ J"},
		Conclusion: "injective_on(«box»(L, J), «cut») ∧ " +
			"image(«cut», «box»(L, J)) = set_cross(«box»(L, S), «box»(L, J ∖ S))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λy:(B → num → num). " +
				"    (normalize_on(S, λk:num. 0, y), normalize_on(J ∖ S, λk:num. 0, y))"},
		},
	}, func(a *Argument, J, S *Expr[Set[B]], L *Expr[Fun[B, Set[Fun[Nat, Nat]]]], inside Fact) {
		zero := a.TermAs[Fun[Nat, Nat]]("λk:num. 0")
		blank := a.TermAs[labelChoice]("λs:B. λk:num. 0")
		rest := a.TermAs[Set[B]]("J ∖ S")
		restInside := set_order.SubsetDiff.At(J, S)
		oneToOne := a.Have(
			"a choice over J is determined by its two parts",
			"injective_on(«box»(L, J), «cut»)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				y := b.FixAs[labelChoice]("y")
				z := b.FixAs[labelChoice]("z")
				given := b.Conjuncts(
					b.Assume(),
					"y is a choice over J",
					"so is z",
					"and the two have the same parts")
				sameParts := b.Have(
					"their parts on S agree, and so do their parts on J ∖ S",
					"normalize_on(S, λk:num. 0, y) = normalize_on(S, λk:num. 0, z) ∧ "+
						"normalize_on(J ∖ S, λk:num. 0, y) = normalize_on(J ∖ S, λk:num. 0, z)",
					By(given[2], pairs.PairEq))
				onS := b.Have(
					"so y and z agree on S",
					"∀i:B. i ∈ S ⇒ y(i) = z(i)",
					By(sameParts, functions.NormalizeOnEqIff.At(S, zero, y, z)))
				onRest := b.Have(
					"and on J ∖ S",
					"∀i:B. i ∈ J ∖ S ⇒ y(i) = z(i)",
					By(sameParts, functions.NormalizeOnEqIff.At(rest, zero, y, z)))
				onJ := b.Have(
					"hence on all of J",
					"∀i:B. i ∈ J ⇒ y(i) = z(i)",
					BySets(onS, onRest))
				b.Show(
					"two choices over J that agree on J are equal",
					By(given[0], given[1], onJ, indexed_functions.IndexedFunctionsExtensional))
			}))
		onto := a.Have(
			"the cuts of the choices over J are exactly the pairs of choices over S and over J ∖ S",
			"image(«cut», «box»(L, J)) = set_cross(«box»(L, S), «box»(L, J ∖ S))",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				b.FixAs[choicePair]("p")
				b.Iff()
				b.Forward(
					"the parts of a choice over J are choices over S and over J ∖ S",
					func(c *Argument, cutOfChoice Fact) {
						y, cut := c.UnpackAs[labelChoice](c.Simplified(cutOfChoice, Fwd(set_basic.InImage)), "y")
						given := c.Conjuncts(
							cut,
							"p is the cut of y",
							"y is a choice over J")
						c.Show(
							"each part is the restriction of y to a part of J",
							given[0].Rw(),
							By(
								given[1],
								inside,
								restInside,
								At(BoxRestrict, J, S, L, y),
								At(BoxRestrict, J, rest, L, y),
								set_product.InCross))
					})
				b.Backward(
					"a choice u over S and a choice v over J ∖ S are the parts of u on S and v elsewhere",
					func(c *Argument, pairOfChoices Fact) {
						u, v, pair := c.Unpack2As[labelChoice, labelChoice](
							c.Unfolded(pairOfChoices, set_product.SetCrossDef), "u", "v")
						given := c.Conjuncts(
							pair,
							"u is a choice over S",
							"v is a choice over J ∖ S",
							"and p is the pair of the two")
						uIn, vIn := given[0], given[1]
						glued := c.TermAs[labelChoice]("override_on(S, u, v)")
						gluedIn := c.Have(
							"u on S and v elsewhere is a choice over J",
							"override_on(S, u, v) ∈ «box»(L, J)",
							Simp(Fwd(indexed_functions.IndexedFunctionsDef), Fwd(functions.OverrideOnDef)),
							BySets(
								c.Unfolded(uIn, indexed_functions.IndexedFunctionsDef),
								c.Unfolded(vIn, indexed_functions.IndexedFunctionsDef),
								inside))
						onS := c.Have(
							"on S its part reads u",
							"∀i:B. i ∈ S ⇒ normalize_on(S, λk:num. 0, override_on(S, u, v), i) = u(i)",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(functions.OverrideOnDef)),
							BySets())
						onRest := c.Have(
							"on J ∖ S its part reads v",
							"∀i:B. i ∈ J ∖ S ⇒ normalize_on(J ∖ S, λk:num. 0, override_on(S, u, v), i) = v(i)",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(functions.OverrideOnDef)),
							BySets())
						partS := c.Have(
							"so its part on S is u",
							"normalize_on(S, λk:num. 0, override_on(S, u, v)) = u",
							By(
								inside,
								gluedIn,
								uIn,
								onS,
								At(BoxRestrict, J, S, L, glued),
								indexed_functions.IndexedFunctionsExtensional.At(
									S,
									blank,
									L,
									c.TermAs[labelChoice]("normalize_on(S, λk:num. 0, override_on(S, u, v))"),
									u)))
						partRest := c.Have(
							"and its part on J ∖ S is v",
							"normalize_on(J ∖ S, λk:num. 0, override_on(S, u, v)) = v",
							By(
								restInside,
								gluedIn,
								vIn,
								onRest,
								At(BoxRestrict, J, rest, L, glued),
								indexed_functions.IndexedFunctionsExtensional.At(
									rest,
									blank,
									L,
									c.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, override_on(S, u, v))"),
									v)))
						c.Show(
							"p is the cut of that choice over J",
							Simp(Fwd(set_basic.InImage)),
							Witness(glued),
							By(Normalized, partS, partRest, given[2], gluedIn))
					})
			}))
		a.Show(
			"cutting is one-to-one and onto the pairs",
			By(oneToOne, onto))
	}),
})}

// JoinDelta — the juxtaposition of the generators at the two parts of a
// choice y over J is the generator at y. At a choice z over J the
// juxtaposition is the product of the generators at y's parts read at z's
// parts: one at y, where the parts agree, and zero at any other z, whose
// parts are not both y's since cutting is one-to-one (BoxSplit). Off the
// choices over J it is zero, and so is the generator at y.
var JoinDelta = joinDeltaThm{family.Add(registry.ProofEntry{
	Name: "JoinDelta",
	Key:  "prop_d6d9f71a46541ee2",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:(B → set(num → num)). ∀y:(B → num → num).",
		Hypotheses: []string{
			"S ⊆ J",
			"y ∈ «box»(L, J)",
		},
		Conclusion: "«join»(L, " +
			"    delta_at(normalize_on(S, λk:num. 0, y)), " +
			"    delta_at(normalize_on(J ∖ S, λk:num. 0, y))) = " +
			"delta_at(y)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		y *Expr[labelChoice],
		inside, choice Fact,
	) {
		a.Show(
			"the two sides agree at every choice z",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[labelChoice]("z")
				separated := b.Have(
					"a choice over J with the parts of y is y",
					Statement{
						Hypotheses: []string{
							"z ∈ «box»(L, J)",
							"normalize_on(S, λk:num. 0, z) = normalize_on(S, λk:num. 0, y)",
							"normalize_on(J ∖ S, λk:num. 0, z) = normalize_on(J ∖ S, λk:num. 0, y)",
						},
						Conclusion: "z = y",
					},
					By(inside, choice, At(BoxSplit, J, S, L), functions.InjectiveOnDef, pairs.PairEq))
				b.Cases(b.Term("z = y"))
				b.When(
					"at y both generators read one, and one times one is one",
					func(c *Argument, atY Fact) {
						c.Show(
							"the juxtaposition at y is one times one",
							Simp(Fwd(free_module.DeltaAtDef)),
							ByArith(R, atY, choice, comm_ring.OneIn.Read(R)))
					})
				b.Otherwise(
					"away from y a part differs from y's, so a factor is zero, and so is the product",
					func(c *Argument, apart Fact) {
						c.Show(
							"the juxtaposition away from y has a zero factor or is zero outright",
							Simp(Fwd(free_module.DeltaAtDef)),
							By(
								apart,
								separated,
								comm_ring.OneIn.Read(R),
								comm_ring.ZeroIn.Read(R),
								comm_ring.MulLeftZeroOn.Read(R),
								comm_ring.MulRightZeroOn.Read(R)))
					})
			}))
	}),
})}

// JoinBilinear — the juxtaposition of an array on S and an array on J ∖ S is
// bilinear into the arrays on J. Its entry at a choice over J is the product
// of the two arrays' entries at the choice's parts, which is additive and
// homogeneous in each factor, and off the choices over J every entry is zero;
// so it vanishes off the finitely many choices over J, and its entries lie in
// the ring.
var JoinBilinear = joinBilinearThm{family.Add(registry.ProofEntry{
	Name: "JoinBilinear",
	Key:  "prop_b2acfeb681c3632a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:(B → set(num → num)).",
		Hypotheses: []string{
			"finite(J)",
			"∀s:B. finite(L(s))",
		},
		Conclusion: "bilinear_map(R, «coords»(L, S), «coords»(L, J ∖ S), «coords»(L, J), «join»(L))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		finiteSites, finiteLabels Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		rest := a.TermAs[Set[B]]("J ∖ S")
		boxS, boxRest, boxJ := a.TermAs[Set[labelChoice]]("«box»(L, S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J ∖ S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J)")
		values := a.Have(
			"an array takes its values in the ring",
			Statement{
				Binders:    "∀K:set(B). ∀u:((B → num → num) → A). ∀x:(B → num → num).",
				Hypotheses: []string{"u ∈ («coords»(L, K)).carrier"},
				Conclusion: "u(x) ∈ R.carrier",
			},
			By(function_module.FiniteSuppMember))
		juxtaposed := a.Have(
			"the juxtaposition of two arrays is an array on J",
			Statement{
				Binders: "∀u v:((B → num → num) → A).",
				Hypotheses: []string{
					"u ∈ («coords»(L, S)).carrier",
					"v ∈ («coords»(L, J ∖ S)).carrier",
				},
				Conclusion: "«join»(L, u, v) ∈ («coords»(L, J)).carrier",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[coordArray]("u")
				v := b.FixAs[coordArray]("v")
				members := b.Assume()
				support := b.Have(
					"it vanishes off the choices over J",
					"fun_support(R.zero, «join»(L, u, v)) ⊆ «box»(L, J)",
					Simp(Fwd(functions.FunSupportDef)),
					BySets())
				entries := b.Have(
					"its entries are products of entries of u and v, or zero, so lie in the ring",
					"∀y:(B → num → num). «join»(L, u, v, y) ∈ R.carrier",
					Derive(func(c *Argument) {
						c.FixAs[labelChoice]("y")
						c.Show(
							"the entries of u and v at y's parts lie in the ring, and so does their product",
							By(
								members,
								values.At(S, u, c.TermAs[labelChoice]("normalize_on(S, λk:num. 0, y)")),
								values.At(rest, v, c.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, y)")),
								comm_ring.MulIn.Read(R),
								comm_ring.ZeroIn.Read(R)))
					}))
				b.Show(
					"so its support lies in the finitely many choices over J, and its values lie in the ring",
					By(
						finiteSites,
						finiteLabels,
						support,
						entries,
						function_module.FiniteSuppMember,
						indexed_functions.IndexedFunctionsFinite.At(J, b.TermAs[labelChoice]("λs:B. λk:num. 0"), L),
						finite_set.FiniteSubset.At(
							b.TermAs[Set[labelChoice]]("fun_support(R.zero, «join»(L, u, v))"), boxJ)))
			}))
		addLeft := a.Have(
			"the juxtaposition adds in the array on S",
			Statement{
				Binders: "∀u u' v:((B → num → num) → A).",
				Hypotheses: []string{
					"u ∈ («coords»(L, S)).carrier",
					"u' ∈ («coords»(L, S)).carrier",
					"v ∈ («coords»(L, J ∖ S)).carrier",
				},
				Conclusion: "«join»(L, («coords»(L, S)).add(u, u'), v) = " +
					"(«coords»(L, J)).add(«join»(L, u, v), «join»(L, u', v))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[coordArray]("u")
				uPrime := b.FixAs[coordArray]("u'")
				v := b.FixAs[coordArray]("v")
				members := b.Assume()
				b.Show(
					"the two sides agree at every choice z, the sums being pointwise",
					Funext(),
					Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(function_module.FunAddDef)),
					Derive(func(c *Argument) {
						c.FixAs[labelChoice]("z")
						zS, zRest := c.TermAs[labelChoice]("normalize_on(S, λk:num. 0, z)"),
							c.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, z)")
						inBox := c.Assuming(
							c.Term("z ∈ «box»(L, J)"),
							"off the choices over J every entry is zero",
							Given(func(d *Argument, outside Fact) {
								d.Show(
									"zero is zero plus zero",
									ByArith(R, outside, comm_ring.ZeroIn.Read(R)))
							}))
						c.Show(
							"at a choice over J the product distributes over the sum",
							ByArith(
								R,
								inBox,
								members,
								values.At(S, u, zS),
								values.At(S, uPrime, zS),
								values.At(rest, v, zRest)))
					}))
			}))
		addRight := a.Have(
			"the juxtaposition adds in the array on J ∖ S",
			Statement{
				Binders: "∀u v v':((B → num → num) → A).",
				Hypotheses: []string{
					"u ∈ («coords»(L, S)).carrier",
					"v ∈ («coords»(L, J ∖ S)).carrier",
					"v' ∈ («coords»(L, J ∖ S)).carrier",
				},
				Conclusion: "«join»(L, u, («coords»(L, J ∖ S)).add(v, v')) = " +
					"(«coords»(L, J)).add(«join»(L, u, v), «join»(L, u, v'))",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[coordArray]("u")
				v := b.FixAs[coordArray]("v")
				vPrime := b.FixAs[coordArray]("v'")
				members := b.Assume()
				b.Show(
					"the two sides agree at every choice z, the sums being pointwise",
					Funext(),
					Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(function_module.FunAddDef)),
					Derive(func(c *Argument) {
						c.FixAs[labelChoice]("z")
						zS, zRest := c.TermAs[labelChoice]("normalize_on(S, λk:num. 0, z)"),
							c.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, z)")
						inBox := c.Assuming(
							c.Term("z ∈ «box»(L, J)"),
							"off the choices over J every entry is zero",
							Given(func(d *Argument, outside Fact) {
								d.Show(
									"zero is zero plus zero",
									ByArith(R, outside, comm_ring.ZeroIn.Read(R)))
							}))
						c.Show(
							"at a choice over J the product distributes over the sum",
							ByArith(
								R,
								inBox,
								members,
								values.At(S, u, zS),
								values.At(rest, v, zRest),
								values.At(rest, vPrime, zRest)))
					}))
			}))
		scaleLeft := a.Have(
			"a scalar on the array on S comes out of the juxtaposition",
			Statement{
				Binders: "∀c:A. ∀u v:((B → num → num) → A).",
				Hypotheses: []string{
					"c ∈ R.carrier",
					"u ∈ («coords»(L, S)).carrier",
					"v ∈ («coords»(L, J ∖ S)).carrier",
				},
				Conclusion: "«join»(L, («coords»(L, S)).smul(c, u), v) = («coords»(L, J)).smul(c, «join»(L, u, v))",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("c")
				u := b.FixAs[coordArray]("u")
				v := b.FixAs[coordArray]("v")
				members := b.Assume()
				b.Show(
					"the two sides agree at every choice z, the scaling being pointwise",
					Funext(),
					Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(function_module.FunSmulDef)),
					Derive(func(d *Argument) {
						d.FixAs[labelChoice]("z")
						zS, zRest := d.TermAs[labelChoice]("normalize_on(S, λk:num. 0, z)"),
							d.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, z)")
						inBox := d.Assuming(
							d.Term("z ∈ «box»(L, J)"),
							"off the choices over J every entry is zero",
							Given(func(e *Argument, outside Fact) {
								e.Show(
									"zero is c times zero",
									ByArith(R, outside, members, comm_ring.ZeroIn.Read(R)))
							}))
						d.Show(
							"at a choice over J the product is associative",
							ByArith(R, inBox, members, values.At(S, u, zS), values.At(rest, v, zRest)))
					}))
			}))
		scaleRight := a.Have(
			"a scalar on the array on J ∖ S comes out of the juxtaposition",
			Statement{
				Binders: "∀c:A. ∀u v:((B → num → num) → A).",
				Hypotheses: []string{
					"c ∈ R.carrier",
					"u ∈ («coords»(L, S)).carrier",
					"v ∈ («coords»(L, J ∖ S)).carrier",
				},
				Conclusion: "«join»(L, u, («coords»(L, J ∖ S)).smul(c, v)) = " +
					"(«coords»(L, J)).smul(c, «join»(L, u, v))",
			},
			Derive(func(b *Argument) {
				b.FixAs[A]("c")
				u := b.FixAs[coordArray]("u")
				v := b.FixAs[coordArray]("v")
				members := b.Assume()
				b.Show(
					"the two sides agree at every choice z, the scaling being pointwise",
					Funext(),
					Simp(Fwd(free_module.FreeModuleRecordDef), Fwd(function_module.FunSmulDef)),
					Derive(func(d *Argument) {
						d.FixAs[labelChoice]("z")
						zS, zRest := d.TermAs[labelChoice]("normalize_on(S, λk:num. 0, z)"),
							d.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, z)")
						inBox := d.Assuming(
							d.Term("z ∈ «box»(L, J)"),
							"off the choices over J every entry is zero",
							Given(func(e *Argument, outside Fact) {
								e.Show(
									"zero is c times zero",
									ByArith(R, outside, members, comm_ring.ZeroIn.Read(R)))
							}))
						d.Show(
							"at a choice over J the product is commutative and associative",
							ByArith(R, inBox, members, values.At(S, u, zS), values.At(rest, v, zRest)))
					}))
			}))
		a.Show(
			"the four laws and the carrier make the juxtaposition bilinear",
			By(
				juxtaposed,
				addLeft,
				addRight,
				scaleLeft,
				scaleRight,
				R,
				free_module.FreeModuleOn.At(ring, boxS),
				free_module.FreeModuleOn.At(ring, boxRest),
				free_module.FreeModuleOn.At(ring, boxJ),
				module_homomorphism.BilinearMapOfClauses.At(
					ring,
					a.TermAs[coordModule]("«coords»(L, S)"),
					a.TermAs[coordModule]("«coords»(L, J ∖ S)"),
					a.TermAs[coordModule]("«coords»(L, J)"),
					a.TermAs[Fun2[coordArray, coordArray, coordArray]]("«join»(L)"))))
	}),
})}

// CutTensorInverse — the arrays on J map linearly into the tensor product of
// the arrays on S with the arrays on J ∖ S, taking the juxtaposition of u and v
// to u ⊗ v. The map g is the linear extension of φ, which sends a choice y over
// J to the tensor of the generators at its two parts. On a pair of generators
// δ_p and δ_q it does what it should: p and q are the parts of a choice y over
// J (BoxSplit), whose generator their juxtaposition is (JoinDelta), and g
// sends δ_y to δ_p ⊗ δ_q. Juxtaposing and then applying g is bilinear, as the
// pure tensor is, and two bilinear maps out of the arrays on S and on J ∖ S
// that agree on the pairs of generators agree everywhere (FreeBilinearUnique).
var CutTensorInverse = cutTensorInverseThm{family.Add(registry.ProofEntry{
	Name: "CutTensorInverse",
	Key:  "prop_68a06f195b0e886a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:(B → set(num → num)).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"∀s:B. finite(L(s))",
		},
		Conclusion: "∃g:(((B → num → num) → A) → " +
			"        set(prod((B → num → num) → A, (B → num → num) → A) → A)). " +
			"    module_homomorphism(R, " +
			"        «coords»(L, J), " +
			"        tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), " +
			"        g) ∧ " +
			"    (∀u v:((B → num → num) → A). " +
			"        u ∈ («coords»(L, S)).carrier ∧ v ∈ («coords»(L, J ∖ S)).carrier ⇒ " +
			"        g(«join»(L, u, v)) = tensor(R, «coords»(L, S), «coords»(L, J ∖ S), u, v))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		finiteSites, inside, finiteLabels Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		rest := a.TermAs[Set[B]]("J ∖ S")
		boxS, boxRest, boxJ := a.TermAs[Set[labelChoice]]("«box»(L, S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J ∖ S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J)")
		onS, onRest, onJ := a.TermAs[coordModule]("«coords»(L, S)"),
			a.TermAs[coordModule]("«coords»(L, J ∖ S)"),
			a.TermAs[coordModule]("«coords»(L, J)")
		tensors := a.TermAs[tensorModule]("tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))")
		restInside := set_order.SubsetDiff.At(J, S)
		sModule := a.Have(
			"the arrays on S are a module",
			"module_on(R, «coords»(L, S))",
			By(R, free_module.FreeModuleOn.At(ring, boxS)))
		restModule := a.Have(
			"so are the arrays on J ∖ S",
			"module_on(R, «coords»(L, J ∖ S))",
			By(R, free_module.FreeModuleOn.At(ring, boxRest)))
		tensorsModule := a.Have(
			"and so is their tensor product",
			"module_on(R, tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)))",
			By(sModule, restModule, tensor_product.TensorModuleOn.At(ring, onS, onRest)))
		phi, phiDef := a.LetAs[Fun[labelChoice, tensorElement]](
			"φ",
			"λy:(B → num → num). "+
				"    tensor(R, "+
				"        «coords»(L, S), "+
				"        «coords»(L, J ∖ S), "+
				"        delta_at(normalize_on(S, λk:num. 0, y)), "+
				"        delta_at(normalize_on(J ∖ S, λk:num. 0, y)))")
		phiIn := a.Have(
			"φ takes the choices over J into the tensor product",
			Statement{
				Binders:    "∀y:(B → num → num).",
				Hypotheses: []string{"y ∈ «box»(L, J)"},
				Conclusion: "φ(y) ∈ (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).carrier",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[labelChoice]("y")
				choice := b.Assume()
				yS, yRest := b.TermAs[labelChoice]("normalize_on(S, λk:num. 0, y)"),
					b.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, y)")
				b.Show(
					"the generators at y's parts are arrays on S and on "+
						"J ∖ S, and their tensor lies in the tensor product",
					By(
						phiDef,
						sModule,
						restModule,
						inside,
						restInside,
						choice,
						At(BoxRestrict, J, S, L, y),
						At(BoxRestrict, J, rest, L, y),
						free_module.DeltaAtIn.Read(R).At(boxS, yS),
						free_module.DeltaAtIn.Read(R).At(boxRest, yRest),
						tensor_product.TensorIn.At(
							ring,
							onS,
							onRest,
							b.TermAs[coordArray]("delta_at(normalize_on(S, λk:num. 0, y))"),
							b.TermAs[coordArray]("delta_at(normalize_on(J ∖ S, λk:num. 0, y))")),
						tensor_product.TensorModuleCarrier.At(ring, onS, onRest)))
			}))
		g, gDef := a.LetAs[Fun[coordArray, tensorElement]](
			"g",
			"free_lift(R.zero, "+
				"    (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).add, "+
				"    (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).zero, "+
				"    (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).smul, "+
				"    φ)")
		gLinear := a.Have(
			"g is linear, the linear extension of φ",
			"module_homomorphism(R, «coords»(L, J), tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), g)",
			gDef.Rw(),
			By(phiIn, tensorsModule, free_module.FreeLiftHom.At(ring, tensors, boxJ, phi)))
		gOnGenerator := a.Have(
			"g sends the generator at a choice y over J to φ(y)",
			"∀y:(B → num → num). y ∈ «box»(L, J) ⇒ g(delta_at(y)) = φ(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[labelChoice]("y")
				choice := b.Assume()
				b.Show(
					"the linear extension of φ takes φ's value at a generator",
					gDef.Rw(),
					By(phiIn, tensorsModule, choice, free_module.FreeLiftDelta.At(ring, tensors, boxJ, phi, y)))
			}))
		onGenerators := a.Have(
			"g sends the juxtaposition of two generators to their tensor",
			Statement{
				Binders: "∀p q:(B → num → num).",
				Hypotheses: []string{
					"p ∈ «box»(L, S)",
					"q ∈ «box»(L, J ∖ S)",
				},
				Conclusion: "g(«join»(L, delta_at(p), delta_at(q))) = " +
					"tensor(R, «coords»(L, S), «coords»(L, J ∖ S), delta_at(p), delta_at(q))",
			},
			Derive(func(c *Argument) {
				first := c.FixAs[labelChoice]("p")
				second := c.FixAs[labelChoice]("q")
				pair := c.Assume()
				y, cut := c.ObtainAs[labelChoice](
					"p and q are the parts of a choice y over J",
					"∃y:(B → num → num). "+
						"    (p, q) = (normalize_on(S, λk:num. 0, y), normalize_on(J ∖ S, λk:num. 0, y)) ∧ y ∈ «box»(L, J)",
					By(
						inside,
						pair,
						At(BoxSplit, J, S, L),
						set_basic.InImage.At(
							c.TermAs[Fun[labelChoice, choicePair]](
								"λy:(B → num → num). (normalize_on(S, λk:num. 0, y), normalize_on(J ∖ S, λk:num. 0, y))"),
							boxJ,
							c.TermAs[choicePair]("(p, q)")),
						set_product.InCross.At(boxS, boxRest, first, second)))
				given := c.Conjuncts(
					cut,
					"(p, q) is the cut of y",
					"y is a choice over J")
				parts := c.Have(
					"p and q are y's parts",
					"p = normalize_on(S, λk:num. 0, y) ∧ q = normalize_on(J ∖ S, λk:num. 0, y)",
					By(given[0], pairs.PairEq))
				joined := c.Have(
					"so their generators juxtapose to the generator at y",
					"«join»(L, delta_at(p), delta_at(q)) = delta_at(y)",
					By(R, inside, given[1], parts, At(JoinDelta, ring, J, S, L, y)))
				c.Show(
					"which g sends to φ(y), the tensor of the generators at y's parts",
					joined.Rw(),
					By(parts, given[1], phiDef, gOnGenerator.At(y)))
			}))
		tensorBilinear := a.Have(
			"the pure tensor u ⊗ v is bilinear in u and v",
			"bilinear_map(R, "+
				"    «coords»(L, S), "+
				"    «coords»(L, J ∖ S), "+
				"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
				"    tensor(R, «coords»(L, S), «coords»(L, J ∖ S)))",
			By(
				sModule,
				restModule,
				tensorsModule,
				module_homomorphism.HomIdentity.At(ring, tensors),
				tensor_product.TensorLinearBilinear.At(
					ring,
					onS,
					onRest,
					tensors,
					a.TermAs[Fun[tensorElement, tensorElement]]("identity_map")),
				functions.IdentityApply))
		joinBilinear := a.Have(
			"and so is the juxtaposition",
			"bilinear_map(R, «coords»(L, S), «coords»(L, J ∖ S), «coords»(L, J), «join»(L))",
			By(R, finiteSites, finiteLabels, At(JoinBilinear, ring, J, S, L)))
		join := a.TermAs[Fun2[coordArray, coordArray, coordArray]]("«join»(L)")
		composite := a.Have(
			"so is juxtaposing and then applying g: with either array held, a linear map followed by g",
			"bilinear_map(R, "+
				"    «coords»(L, S), "+
				"    «coords»(L, J ∖ S), "+
				"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
				"    λu:((B → num → num) → A). λv:((B → num → num) → A). g(«join»(L, u, v)))",
			Simp(Fwd(module_homomorphism.BilinearMapDef)),
			SplitConj(
				Case(
					"with u held, juxtaposing u and then applying g is linear",
					Derive(func(b *Argument) {
						b.FixAs[coordArray]("u")
						array := b.Assume()
						juxtaposing := b.Have(
							"juxtaposing u is linear",
							"module_homomorphism(R, «coords»(L, J ∖ S), «coords»(L, J), «join»(L, u))",
							By(array, joinBilinear, module_homomorphism.BilinearMapDef.At(ring, onS, onRest, onJ, join)))
						b.Show(
							"and so is g",
							By(
								juxtaposing,
								gLinear,
								module_homomorphism.HomCompose.At(
									ring,
									onRest,
									onJ,
									tensors,
									b.TermAs[Fun[coordArray, coordArray]]("«join»(L, u)"),
									g),
								functions.ComposeApply))
					})),
				Case(
					"with v held, juxtaposing with v and then applying g is linear",
					Derive(func(b *Argument) {
						b.FixAs[coordArray]("v")
						array := b.Assume()
						juxtaposing := b.Have(
							"juxtaposing with v is linear",
							"module_homomorphism(R, «coords»(L, S), «coords»(L, J), λu:((B → num → num) → A). «join»(L, u, v))",
							By(array, joinBilinear, module_homomorphism.BilinearMapDef.At(ring, onS, onRest, onJ, join)))
						b.Show(
							"and so is g",
							By(
								juxtaposing,
								gLinear,
								module_homomorphism.HomCompose.At(
									ring,
									onS,
									onJ,
									tensors,
									b.TermAs[Fun[coordArray, coordArray]]("λu:((B → num → num) → A). «join»(L, u, v)"),
									g),
								functions.ComposeApply))
					})),
			))
		a.Take(g)
		a.Show(
			"g is linear, and g after the juxtaposition and the pure tensor are "+
				"bilinear and agree on the pairs of generators, so they agree everywhere",
			By(
				gLinear,
				tensorsModule,
				composite,
				tensorBilinear,
				onGenerators,
				Read(free_module.FreeBilinearUnique, tensorsModule).At(
					boxS,
					boxRest,
					a.TermAs[Fun2[coordArray, coordArray, tensorElement]](
						"λu:((B → num → num) → A). λv:((B → num → num) → A). g(«join»(L, u, v))"),
					a.TermAs[Fun2[coordArray, coordArray, tensorElement]](
						"tensor(R, «coords»(L, S), «coords»(L, J ∖ S))"))))
	}),
})}

// CutTensorIsomorphism — cut a finite set of sites J into S and J ∖ S: the
// coordinate arrays on J are the tensor product of the arrays on S with the
// arrays on J ∖ S, the pure tensor u ⊗ v going to the juxtaposition of u and
// v. The juxtaposition is bilinear (JoinBilinear), so it induces a linear h
// out of the tensor product, and CutTensorInverse gives a linear g back. The
// composite h ∘ g fixes each generator δ_y, g taking it to the tensor of the
// generators at y's parts, which h juxtaposes back to δ_y (JoinDelta); so it
// is the identity on the arrays on J (FreeLiftUnique). The composite g ∘ h
// fixes each pure tensor, so it is the identity on the tensor product
// (TensorUniversalUnique). With an inverse on either side h is a bijection.
var CutTensorIsomorphism = cutTensorIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CutTensorIsomorphism",
	Key:  "prop_b3e599f4f8114ac4",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀L:(B → set(num → num)).",
		Hypotheses: []string{
			"finite(J)",
			"S ⊆ J",
			"∀s:B. finite(L(s))",
		},
		Conclusion: "∃h:(set(prod((B → num → num) → A, (B → num → num) → A) → A) → (B → num → num) → A). " +
			"    module_isomorphism(R, " +
			"        tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), " +
			"        «coords»(L, J), " +
			"        h) ∧ " +
			"    (∀u v:((B → num → num) → A). " +
			"        u ∈ («coords»(L, S)).carrier ∧ v ∈ («coords»(L, J ∖ S)).carrier ⇒ " +
			"        h(tensor(R, «coords»(L, S), «coords»(L, J ∖ S), u, v)) = «join»(L, u, v))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		L *Expr[Fun[B, Set[Fun[Nat, Nat]]]],
		finiteSites, inside, finiteLabels Fact,
	) {
		ring := a.TermAs[module_record.RingOps[A]]("R")
		rest := a.TermAs[Set[B]]("J ∖ S")
		boxS, boxRest, boxJ := a.TermAs[Set[labelChoice]]("«box»(L, S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J ∖ S)"),
			a.TermAs[Set[labelChoice]]("«box»(L, J)")
		onS, onRest, onJ := a.TermAs[coordModule]("«coords»(L, S)"),
			a.TermAs[coordModule]("«coords»(L, J ∖ S)"),
			a.TermAs[coordModule]("«coords»(L, J)")
		tensors := a.TermAs[tensorModule]("tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))")
		sModule := a.Have(
			"the arrays on S are a module",
			"module_on(R, «coords»(L, S))",
			By(R, free_module.FreeModuleOn.At(ring, boxS)))
		restModule := a.Have(
			"so are the arrays on J ∖ S",
			"module_on(R, «coords»(L, J ∖ S))",
			By(R, free_module.FreeModuleOn.At(ring, boxRest)))
		jModule := a.Have(
			"and the arrays on J",
			"module_on(R, «coords»(L, J))",
			By(R, free_module.FreeModuleOn.At(ring, boxJ)))
		tensorsModule := a.Have(
			"and the tensor product of the first two",
			"module_on(R, tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)))",
			By(sModule, restModule, tensor_product.TensorModuleOn.At(ring, onS, onRest)))
		h, hFacts := a.ObtainAs[Fun[tensorElement, coordArray]](
			"the juxtaposition, being bilinear, induces a linear h out of the tensor product",
			"∃h:(set(prod((B → num → num) → A, (B → num → num) → A) → A) → (B → num → num) → A). "+
				"    module_homomorphism(R, "+
				"        tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
				"        «coords»(L, J), "+
				"        h) ∧ "+
				"    (∀u v:((B → num → num) → A). "+
				"        u ∈ («coords»(L, S)).carrier ∧ v ∈ («coords»(L, J ∖ S)).carrier ⇒ "+
				"        h(tensor(R, «coords»(L, S), «coords»(L, J ∖ S), u, v)) = «join»(L, u, v))",
			By(
				R,
				finiteSites,
				finiteLabels,
				sModule,
				At(JoinBilinear, ring, J, S, L),
				tensor_product.TensorUniversal.At(
					ring,
					onS,
					onRest,
					onJ,
					a.TermAs[Fun2[coordArray, coordArray, coordArray]]("«join»(L)"))))
		hParts := a.Conjuncts(
			hFacts,
			"h is linear",
			"and juxtaposes pure tensors")
		hLinear, hOnPure := hParts[0], hParts[1]
		g, gFacts := a.UnpackAs[Fun[coordArray, tensorElement]](
			GroupPremises(R, finiteSites, inside, finiteLabels, At(CutTensorInverse, ring, J, S, L)), "g")
		gParts := a.Conjuncts(
			gFacts,
			"g is linear",
			"and undoes the juxtaposition")
		gLinear, gOnJoin := gParts[0], gParts[1]
		fixesGenerators := a.Have(
			"h ∘ g fixes the generator at each choice y over J",
			"∀y:(B → num → num). y ∈ «box»(L, J) ⇒ h(g(delta_at(y))) = delta_at(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[labelChoice]("y")
				choice := b.Assume()
				yS, yRest := b.TermAs[labelChoice]("normalize_on(S, λk:num. 0, y)"),
					b.TermAs[labelChoice]("normalize_on(J ∖ S, λk:num. 0, y)")
				deltaS, deltaRest := b.TermAs[coordArray]("delta_at(normalize_on(S, λk:num. 0, y))"),
					b.TermAs[coordArray]("delta_at(normalize_on(J ∖ S, λk:num. 0, y))")
				joined := b.Have(
					"the generator at y is the juxtaposition of the generators at its parts",
					"«join»(L, "+
						"    delta_at(normalize_on(S, λk:num. 0, y)), "+
						"    delta_at(normalize_on(J ∖ S, λk:num. 0, y))) = "+
						"delta_at(y)",
					By(R, inside, choice, At(JoinDelta, ring, J, S, L, y)))
				generators := b.Have(
					"which are arrays on S and on J ∖ S",
					"delta_at(normalize_on(S, λk:num. 0, y)) ∈ («coords»(L, S)).carrier ∧ "+
						"delta_at(normalize_on(J ∖ S, λk:num. 0, y)) ∈ («coords»(L, J ∖ S)).carrier",
					By(
						inside,
						set_order.SubsetDiff.At(J, S),
						choice,
						At(BoxRestrict, J, S, L, y),
						At(BoxRestrict, J, rest, L, y),
						free_module.DeltaAtIn.Read(R).At(boxS, yS),
						free_module.DeltaAtIn.Read(R).At(boxRest, yRest)))
				b.Show(
					"g takes the juxtaposition to the tensor of the generators, which h juxtaposes back",
					joined.RwRev(),
					By(generators, gOnJoin.At(deltaS, deltaRest), hOnPure.At(deltaS, deltaRest)))
			}))
		hAfterG := a.Have(
			"h ∘ g is the identity on the arrays on J",
			"∀w:((B → num → num) → A). w ∈ («coords»(L, J)).carrier ⇒ h(g(w)) = w",
			Derive(func(b *Argument) {
				w := b.FixAs[coordArray]("w")
				array := b.Assume()
				composite := b.Have(
					"h ∘ g is linear",
					"module_homomorphism(R, «coords»(L, J), «coords»(L, J), λw:((B → num → num) → A). h(g(w)))",
					By(
						gLinear,
						hLinear,
						module_homomorphism.HomCompose.At(ring, onJ, tensors, onJ, g, h),
						functions.ComposeApply))
				identity := b.Have(
					"and so is the identity",
					"module_homomorphism(R, «coords»(L, J), «coords»(L, J), λw:((B → num → num) → A). w)",
					By(jModule, module_homomorphism.HomIdentity.At(ring, onJ), functions.IdentityApply))
				b.Show(
					"two linear maps agreeing on the generators agree at w",
					By(
						fixesGenerators,
						jModule,
						array,
						composite,
						identity,
						free_module.FreeLiftUnique.At(
							ring,
							onJ,
							boxJ,
							b.TermAs[Fun[coordArray, coordArray]]("λw:((B → num → num) → A). h(g(w))"),
							b.TermAs[Fun[coordArray, coordArray]]("λw:((B → num → num) → A). w"),
							w)))
			}))
		gAfterH := a.Have(
			"g ∘ h is the identity on the tensor product",
			Statement{
				Binders:    "∀t:set(prod((B → num → num) → A, (B → num → num) → A) → A).",
				Hypotheses: []string{"t ∈ (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).carrier"},
				Conclusion: "g(h(t)) = t",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[tensorElement]("t")
				member := b.Assume()
				fixesPure := b.Have(
					"g ∘ h fixes the pure tensors: h juxtaposes, and g undoes the juxtaposition",
					Statement{
						Binders: "∀u v:((B → num → num) → A).",
						Hypotheses: []string{
							"u ∈ («coords»(L, S)).carrier",
							"v ∈ («coords»(L, J ∖ S)).carrier",
						},
						Conclusion: "g(h(tensor(R, «coords»(L, S), «coords»(L, J ∖ S), u, v))) = " +
							"tensor(R, «coords»(L, S), «coords»(L, J ∖ S), u, v)",
					},
					By(hOnPure, gOnJoin))
				composite := b.Have(
					"g ∘ h is linear",
					"module_homomorphism(R, "+
						"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
						"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
						"    λt:set(prod((B → num → num) → A, (B → num → num) → A) → A). g(h(t)))",
					By(
						hLinear,
						gLinear,
						module_homomorphism.HomCompose.At(ring, tensors, onJ, tensors, h, g),
						functions.ComposeApply))
				identity := b.Have(
					"and so is the identity",
					"module_homomorphism(R, "+
						"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
						"    tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S)), "+
						"    λt:set(prod((B → num → num) → A, (B → num → num) → A) → A). t)",
					By(tensorsModule, module_homomorphism.HomIdentity.At(ring, tensors), functions.IdentityApply))
				b.Show(
					"two linear maps out of the tensor product agreeing on the pure tensors agree at t",
					By(
						fixesPure,
						sModule,
						restModule,
						member,
						composite,
						identity,
						tensor_product.TensorModuleCarrier.At(ring, onS, onRest),
						tensor_product.TensorUniversalUnique.At(
							ring,
							onS,
							onRest,
							tensors,
							b.TermAs[Fun[tensorElement, tensorElement]](
								"λt:set(prod((B → num → num) → A, (B → num → num) → A) → A). g(h(t))"),
							b.TermAs[Fun[tensorElement, tensorElement]](
								"λt:set(prod((B → num → num) → A, (B → num → num) → A) → A). t"),
							t)))
			}))
		bijective := a.Have(
			"with an inverse on either side, h is one-to-one and onto the arrays on J",
			"injective_on((tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).carrier, h) ∧ "+
				"image(h, (tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).carrier) = "+
				"(«coords»(L, J)).carrier",
			By(
				hAfterG,
				gAfterH,
				module_homomorphism.HomIn.Read(gLinear),
				module_homomorphism.HomIn.Read(hLinear),
				functions.TwoSidedInverseBijection.At(
					a.TermAs[Set[tensorElement]]("(tensor_module(R, «coords»(L, S), «coords»(L, J ∖ S))).carrier"),
					a.TermAs[Set[coordArray]]("(«coords»(L, J)).carrier"),
					h,
					g)))
		a.Take(h)
		a.Show(
			"h is a linear bijection that juxtaposes pure tensors",
			By(hLinear, bijective, hOnPure, module_homomorphism.ModuleIsomorphismDef))
	}),
})}
