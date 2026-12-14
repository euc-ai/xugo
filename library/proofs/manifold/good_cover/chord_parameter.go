package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// PackedParameterTube — an open set containing the packed diagonal over
// the parameter interval contains the packed pairs from a common open
// neighborhood. Pull back along the packing map, apply the tube lemma to
// the diagonal slice, and intersect the sides of an open rectangle.
var PackedParameterTube = packedParameterTubeThm{family.Add(registry.ProofEntry{
	Name: "PackedParameterTube",
	Key:  "prop_d7754aa65f84b62",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀H V:set(num → real). ∀x:(num → real).",
		Hypotheses: []string{
			"H ∈ euclidean_topology(2 * n + 1)",
			"V ∈ euclidean_topology(n)",
			"x ∈ V",
			"∀s:real. -(&1 / &2) ≤ s ∧ s ≤ &3 / &2 ⇒ «pack»(n, x, x, s) ∈ H",
		},
		Conclusion: "∃W:set(num → real). " +
			"    W ∈ euclidean_topology(n) ∧ " +
			"    x ∈ W ∧ " +
			"    W ⊆ V ∧ " +
			"    (∀u v:(num → real). ∀s:real. " +
			"        u ∈ W ∧ v ∈ W ∧ -(&1 / &2) ≤ s ∧ s ≤ &3 / &2 ⇒ «pack»(n, u, v, s) ∈ H)",
		Abbrev: Abbrev{
			{Name: "pack", Text: "λn:num. λu:(num → real). λv:(num → real). λs:real. λi:num. " +
				"    COND(i = 2 * n, s, COND(i < n, u(i), COND(i < n + n, v(i - n), &0)))"},
			{Name: "endpoint product", Text: "product_topology(euclidean_topology(n), euclidean_topology(n))"},
			{Name: "source", Text: "product_topology(«endpoint product», real_topology)"},
			{Name: "joined source", Text: "product_topology(euclidean_topology(n + n), real_topology)"},
			{Name: "join", Text: "λp:prod(num → real, num → real). λi:num. " +
				"    COND(i < n, fst(p)(i), COND(i < n + n, snd(p)(i - n), &0))"},
			{Name: "append", Text: "λp:prod(num → real, real). λi:num. COND(i = n + n, snd(p), fst(p)(i))"},
			{Name: "join with time", Text: "λp:prod(prod(num → real, num → real), real). " +
				"    («join»(fst(p)), snd(p))"},
			{Name: "packing", Text: "«append» ∘ «join with time»"},
			{Name: "interval", Text: "⟦-(&1 / &2), &3 / &2⟧"},
			{Name: "preimage", Text: "preimage_on(⋃«source», «packing», H)"},
		},
	}, func(a *Argument, n *Expr[Nat], H, V *Expr[Set[Fun[Nat, Real]]], x *Arrow[Nat, Real], h Fact) {
		type vector = Fun[Nat, Real]
		type endpoints = Prod[vector, vector]
		conditions := a.Conjuncts(
			h,
			"H is open in the packed space",
			"V is open in the endpoint space",
			"x lies in V",
			"the packed diagonal lies in H throughout the interval")
		openH, openV, inV, diagonal := conditions[0], conditions[1], conditions[2], conditions[3]
		space := a.TermAs[Set[Set[vector]]]("euclidean_topology(n)")
		product := a.TermAs[Set[Set[endpoints]]]("«endpoint product»")
		line := a.TermAs[Set[Set[Real]]]("real_topology")
		joinedSpace := a.TermAs[Set[Set[vector]]]("euclidean_topology(n + n)")
		joinedDim := a.TermAs[Nat]("n + n")
		target := a.TermAs[Set[Set[vector]]]("euclidean_topology(n + n + 1)")
		join := a.TermAs[Fun[endpoints, vector]]("«join»")
		appendCoordinate := a.TermAs[Fun[Prod[vector, Real], vector]]("«append»")
		identity := a.TermAs[Fun[Real, Real]]("λs:real. s")
		lower := a.TermAs[Real]("-(&1 / &2)")
		upper := a.TermAs[Real]("&3 / &2")
		interval := a.TermAs[Set[Real]]("«interval»")
		preimage := a.TermAs[Set[Prod[endpoints, Real]]]("«preimage»")
		xx := a.TermAs[endpoints]("(x, x)")

		topology := euclidean_topology.EuclideanTopology.At(n)
		productTopology := a.Have(
			"the endpoint product is a topological space",
			"is_topology(«endpoint product»)",
			By(topology, product_topology.ProductTopology.At(space, space)))
		joinContinuous := a.Have(
			"joining the endpoint blocks is continuous",
			"continuous_map(«endpoint product», euclidean_topology(n + n), «join»)",
			By(
				euclidean_topology.BlockHomeomorphism.At(n, n),
				continuous.HomeomorphicMap.At(product, joinedSpace, join)))
		identityContinuous := a.Have(
			"the parameter stays fixed under the continuous identity map",
			"continuous_map(real_topology, real_topology, λs:real. s)",
			By(continuous.Identity.At(line), functions.IdentityApply))
		productContinuous := a.Have(
			"the join paired with the parameter is continuous",
			"continuous_map(«source», «joined source», «join with time»)",
			By(
				joinContinuous,
				identityContinuous,
				product_topology.ProductMapContinuous.At(product, line, joinedSpace, line, join, identity)))
		packingContinuous := a.Have(
			"appending the parameter after the join gives a continuous packing map",
			"continuous_map(«source», euclidean_topology(n + n + 1), «packing»)",
			By(
				euclidean_topology.AppendCoordinateContinuous.At(joinedDim),
				continuous.Compose.Read(productContinuous).At(target, appendCoordinate)))
		dimension := a.Have(
			"the two endpoint blocks have total length 2n",
			"n + n = 2 * n",
			ByArith())
		openInTarget := a.Have(
			"H is open in the target of the packing map",
			"H ∈ euclidean_topology(n + n + 1)",
			By(Normalized, dimension, openH))
		openPreimage := a.Have(
			"the restricted preimage of H is open",
			"«preimage» ∈ «source»",
			By(openInTarget, At(continuous.PreimageOpen.Read(packingContinuous), H)))
		packingFormula := a.Have(
			"the packed vector has the two endpoint blocks followed by the parameter",
			"∀u v:(num → real). ∀s:real. «packing»(((u, v), s)) = «pack»(n, u, v, s)",
			Derive(func(b *Argument) {
				b.Fix("u")
				b.Fix("v")
				b.Fix("s")
				b.Show(
					"evaluate the composition and its pair projections",
					Simp(Fwd(functions.ComposeApply), Fwd(pairs.Fst), Fwd(pairs.Snd), Rev(dimension)),
					Basic())
			}))

		xInSpace := a.Have(
			"x lies in the endpoint space because it lies in the open set V",
			"x ∈ ⋃euclidean_topology(n)",
			BySets(openV, inV, set_order.MemberSubsetUnions.At(space, V)))
		carrier := a.TermAs[Set[vector]]("⋃euclidean_topology(n)")
		diagonalInProduct := a.Have(
			"the diagonal pair lies in the endpoint product",
			"(x, x) ∈ ⋃«endpoint product»",
			BySets(
				xInSpace,
				product_topology.ProductSpace.At(space, space),
				set_product.InCross.At(carrier, carrier, x, x)))
		diagonalPoints := a.Have(
			"every point of the diagonal over the interval lies in the preimage",
			"∀s:real. s ∈ «interval» ⇒ ((x, x), s) ∈ «preimage»",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				inInterval := b.Assume()
				inSource := b.Have(
					"the diagonal pair with this parameter lies in the source space",
					"((x, x), s) ∈ ⋃«source»",
					Simp(
						Fwd(product_topology.ProductSpace.Inst(TypeBinder.BindA[endpoints](), TypeBinder.BindB[Real]())),
						Fwd(real_topology.RealSpace),
						Fwd(set_product.InCross.Inst(TypeBinder.BindA[endpoints](), TypeBinder.BindB[Real]()))),
					BySets(diagonalInProduct))
				inH := b.Have(
					"the packing of the diagonal pair at this parameter lies in H",
					"«packing»(((x, x), s)) ∈ H",
					By(
						packingFormula.At(x, x, s),
						diagonal.At(s),
						inInterval,
						real_topology.ClosedIntervalMembership.At(s, lower, upper)))
				b.Show(
					"the diagonal point lies in the restricted preimage",
					BySets(inSource, inH))
			}))
		slice := a.Have(
			"the preimage contains the entire diagonal slice",
			"set_cross({(x, x)}, «interval») ⊆ «preimage»",
			Unfold(set_basic.SubsetDef),
			Derive(func(b *Argument) {
				p := b.FixAs[Prod[endpoints, Real]]("p")
				inSlice := b.Assume()
				point := b.Have(
					"a point of the slice has diagonal endpoints and a parameter in the interval",
					"fst(p) = (x, x) ∧ snd(p) ∈ «interval»",
					BySets(
						inSlice,
						set_product.InCrossProjections.At(
							b.TermAs[Set[endpoints]]("{(x, x)}"), interval, p)))
				pair := b.Have(
					"the slice point is the diagonal pair with its parameter",
					"p = ((x, x), snd(p))",
					By(Normalized, point, pairs.PairEta.At(p)))
				b.Show(
					"the diagonal point at this parameter lies in the preimage",
					By(diagonalPoints.At(b.TermAs[Real]("snd(p)")), point, pair))
			}))
		compactInterval := a.Have(
			"the closed parameter interval is compact",
			"compact_in(real_topology, «interval»)",
			By(real_topology.ClosedIntervalCompact.At(lower, upper)))
		U, tube := a.ObtainAs[Set[endpoints]](
			"the tube lemma gives an open neighborhood of the diagonal pair valid throughout the interval",
			"∃U:set(prod(num → real, num → real)). "+
				"    U ∈ «endpoint product» ∧ (x, x) ∈ U ∧ set_cross(U, «interval») ⊆ «preimage»",
			Named("U"),
			By(
				productTopology,
				compactInterval,
				openPreimage,
				diagonalInProduct,
				slice,
				product_topology.TubeLemma.At(product, line, interval, preimage, xx)))
		L, R, rectangle := a.Obtain2As[Set[vector], Set[vector]](
			"the endpoint neighborhood contains an open rectangle about the diagonal pair",
			"∃L R:set(num → real). "+
				"    L ∈ euclidean_topology(n) ∧ "+
				"    R ∈ euclidean_topology(n) ∧ "+
				"    (x, x) ∈ set_cross(L, R) ∧ "+
				"    set_cross(L, R) ⊆ U",
			Named("L", "R"),
			By(tube, product_topology.ProductOpenIff.At(space, space, U)))

		a.Take(a.TermAs[Set[vector]]("L ∩ R ∩ V"))
		a.Do(SplitConj(
			Case(
				"the common neighborhood is open, contains x, and lies in V",
				Derive(func(b *Argument) {
					open := b.Have(
						"the intersection of the two open sides with V is open",
						"L ∩ R ∩ V ∈ euclidean_topology(n)",
						By(
							topology,
							rectangle,
							openV,
							topological_space.InterOpen.At(space, L, R),
							topological_space.InterOpen.At(space, b.TermAs[Set[vector]]("L ∩ R"), V)))
					b.Show(
						"x lies in both sides and V, and the intersection is contained in V",
						BySets(open, rectangle, inV, set_product.InCross.At(L, R, x, x)))
				})),
			Case(
				"every pair in the common neighborhood packs into H at every parameter of the interval",
				Derive(func(b *Argument) {
					u := b.FixAs[vector]("u")
					v := b.FixAs[vector]("v")
					s := b.FixAs[Real]("s")
					inNeighborhood := b.Assume()
					inU := b.Have(
						"the two endpoints lie in the open rectangle and therefore in U",
						"(u, v) ∈ U",
						BySets(inNeighborhood, rectangle, set_product.InCross.At(L, R, u, v)))
					inPreimage := b.Have(
						"the endpoint pair and parameter lie in the tube inside the preimage",
						"((u, v), s) ∈ «preimage»",
						BySets(
							inNeighborhood,
							inU,
							tube,
							set_product.InCross.At(U, interval, b.TermAs[endpoints]("(u, v)"), s)))
					inH := b.Have(
						"membership in the restricted preimage puts the packing in H",
						"«packing»(((u, v), s)) ∈ H",
						BySets(inPreimage))
					b.Show(
						"the packing is the specified vector",
						By(inH, packingFormula.At(u, v, s)))
				})),
		))
	}),
})}
