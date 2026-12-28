package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListTranslateBound — bound the middle list by a chord of
// endpoint costs and one directed defect per entry. The endpoints supply
// two translations of the same layers. Their interpolated translation
// supplies the comparison list G.
var ProbeLimitListTranslateBound = probeLimitListTranslateBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListTranslateBound",
	Key:  "prop_e7aedea21bbe24f",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F₀ F₁ F₂ G P:(D → num → cone_probe(A)). " +
			"∀f g:(D → num → (num → num) → num). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I J:(D → num → prod(real, real)). " +
			"∀k n:num. " +
			"∀y z:(num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «valid»(F₀, i)} ∈ U",
			"{i:D | «valid»(F₁, i)} ∈ U",
			"{i:D | «valid»(F₂, i)} ∈ U",
			"{i:D | «valid»(G, i)} ∈ U",
			"{i:D | «valid layers»(P, i)} ∈ U",
			"&0 ≤ a",
			"a ≤ &1",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after»(F₀), " +
				"        λi:D. «L»(y, i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. g(i, j)))",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after»(F₂), " +
				"        λi:D. «L»(z, i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. g(i, j)))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after layers»(«mix»), " +
				"        λi:D. G(i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. f(i, j)))",
		},
		Conclusion: "ultra_below(U, " +
			"    «cost»(F₁), " +
			"    λi:D. (&1 - a) * «cost»(F₀, i) + a * «cost»(F₂, i) + «defects»(i))",
		Abbrev: Abbrev{
			{Name: "edge", Text: "λi:D. (&1 - a) * x(i) + a * z(i)"},
			{Name: "layers", Text: "λi:D. (&1 - a) * u(i) + a * w(i)"},
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "valid", Text: "λH:(D → num → cone_probe(A)). λi:D. ∀j:num. " +
				"    j < k ⇒ " +
				"    probe_on(K(i), ν(i), X(i, j), I(i, j), H(i, j)) ∧ " +
				"    probe_argument(C(i), X(i, j), I(i, j), f(i, j))"},
			{Name: "valid layers", Text: "λH:(D → num → cone_probe(A)). λi:D. ∀j:num. " +
				"    j < n ⇒ " +
				"    probe_on(K(i), ν(i), Y(i, j), J(i, j), H(i, j)) ∧ " +
				"    probe_argument(C(i), Y(i, j), J(i, j), g(i, j))"},
			{Name: "L", Text: "λv:(num → real). λi:D. λj:num. probe_translate(P(i, j), depth_site(v(j)))"},
			{Name: "mix", Text: "λj:num. (&1 - a) * y(j) + a * z(j)"},
			{Name: "after", Text: "λH:(D → num → cone_probe(A)). λi:D. " +
				"    probe_list_attach(K(i), C(i), H(i), f(i), k)"},
			{Name: "after layers", Text: "λv:(num → real). λi:D. " +
				"    probe_list_attach(K(i), C(i), «L»(v, i), g(i), n)"},
			{Name: "cost", Text: "λH:(D → num → cone_probe(A)). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), H(i), f(i), k)"},
			{Name: "layer cost", Text: "λv:(num → real). λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), «L»(v, i), g(i), n)"},
			{Name: "defects", Text: "λi:D. Σ_{j<k} probe_defect(K(i), p(i), F₁(i, j), G(i, j))"},
			{Name: "functional", Text: "λi:D. tensor_functional(K(i), ν(i), p(i))"},
			{Name: "context", Text: "λi:D. cone_context_on(K(i), ν(i), C(i))"},
			{Name: "base", Text: "λi:D. «functional»(i) ∧ «context»(i)"},
			{Name: "pair", Text: "λi:D. «valid»(G, i) ∧ «valid»(F₁, i)"},
			{Name: "convex", Text: "λi:D. " +
				"    «layer cost»(«mix», i) ≤ (&1 - a) * «layer cost»(y, i) + a * «layer cost»(z, i)"},
			{Name: "replace", Text: "λi:D. «cost»(F₁, i) ≤ «cost»(G, i) + «defects»(i)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A pointwise consequence of two conditions on filter-large sets
		// holds on their intersection and thus on a filter-large set.
		combine := listCostCombine(ctx)
		interpolate := listCostInterpolation(ctx, combine)
		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			F0, F1, F2, G, P *Arrow2[D, Nat, ConeProbe[A]],
			f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			X, Y *Arrow2[D, Nat, GroupOps[Nat]],
			I, J *Arrow2[D, Nat, Prod[Real, Real]],
			k, n *Expr[Nat],
			y, z *Arrow[Nat, Real],
			a *Expr[Real],
			system, context, valid0, valid1, valid2, validG, validP Fact,
			nonneg, atMostOne, supplyLeft, supplyRight, supplyMiddle Fact,
		) {
			ultra := arg.Have(
				"The system is indexed by an ultrafilter",
				"ultra_on(U)",
				By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
			moved := arg.Have(
				"Each choice of layer heights gives a valid list on a large set",
				"∀v:(num → real). {i:D | «valid layers»(«L»(v), i)} ∈ U",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]("v")
					inside := b.Have(
						"Depth translations preserve the probes and leave their arguments unchanged",
						"{i:D | «valid layers»(P, i)} ⊆ {i:D | «valid layers»(«L»(v), i)}",
						BySets(cone_probe.ProbeTranslateOn, plane_sector.DepthSiteInPlane))
					b.Show(
						"The translated list is valid wherever the original list is valid",
						By(ultra, validP, inside, ultrafilter.UltraOnDef.At(U)))
				}))
			leftLayers := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«L»(y)")
			rightLayers := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«L»(z)")
			mixedLayers := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«L»(«mix»)")
			mix := arg.TermAs[Fun[Nat, Real]]("«mix»")
			left := arg.Have(
				"F₀ supplies the layers at heights y",
				"ultra_below(U, «layer cost»(y), «cost»(F₀))",
				By(
					system,
					context,
					valid0,
					moved.At(y),
					supplyLeft,
					ProbeLimitListSupplyBound.At(U, K, ν, p, C, F0, leftLayers, f, g, X, Y, I, J, k, n)))
			right := arg.Have(
				"F₂ supplies the layers at heights z",
				"ultra_below(U, «layer cost»(z), «cost»(F₂))",
				By(
					system,
					context,
					valid2,
					moved.At(z),
					supplyRight,
					ProbeLimitListSupplyBound.At(U, K, ν, p, C, F2, rightLayers, f, g, X, Y, I, J, k, n)))
			middle := arg.Have(
				"The interpolated layers supply G",
				"ultra_below(U, «cost»(G), «layer cost»(«mix»))",
				By(
					system,
					context,
					moved.At(mix),
					validG,
					supplyMiddle,
					ProbeLimitListSupplyBound.At(U, K, ν, p, C, mixedLayers, G, g, f, Y, X, J, I, n, k)))
			base := arg.Have(
				"The functional and the context are valid together on a large set",
				"{i:D | «base»(i)} ∈ U",
				By(
					ultra,
					system,
					context,
					ProbeLimitSystemDef.At(U, K, ν, p),
					ProbeLimitContextDef.At(U, K, ν, C),
					At(combine, U,
						arg.TermAs[Set[D]]("«functional»"),
						arg.TermAs[Set[D]]("«context»"),
						arg.TermAs[Set[D]]("«base»"))))
			convex := arg.Have(
				"The joint cost of the interpolated layers lies below their chord on a large set",
				"{i:D | «convex»(i)} ∈ U",
				Derive(func(b *Argument) {
					bound := b.Have(
						"Interpolate all heights at once in a fixed context",
						"∀i:D. «base»(i) ∧ «valid layers»(P, i) ⇒ «convex»(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							data := c.Assume()
							c.Show(
								"Apply joint convexity to the original layers",
								By(
									data,
									nonneg,
									atMostOne,
									probe_lattice.ProbeListTranslateCostConvex.At(
										K.Apply(i),
										c.TermAs[Fun[A, Real]]("ν(i)"),
										c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										c.TermAs[Fun[Nat, ConeProbe[A]]]("P(i)"),
										c.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(i)"),
										c.TermAs[Fun[Nat, GroupOps[Nat]]]("Y(i)"),
										c.TermAs[Fun[Nat, Prod[Real, Real]]]("J(i)"),
										n, y, z, a)))
						}))
					b.Show(
						"Restrict to indices where the layers and context are valid",
						By(
							ultra,
							bound,
							validP,
							base,
							At(combine, U, b.TermAs[Set[D]]("«base»"),
								b.TermAs[Set[D]]("«valid layers»(P)"), b.TermAs[Set[D]]("«convex»"))))
				}))
			pair := arg.Have(
				"G and F₁ are valid together on a large set",
				"{i:D | «pair»(i)} ∈ U",
				By(
					ultra,
					validG,
					valid1,
					At(combine, U, arg.TermAs[Set[D]]("«valid»(G)"),
						arg.TermAs[Set[D]]("«valid»(F₁)"), arg.TermAs[Set[D]]("«pair»"))))
			replace := arg.Have(
				"Replacing G by F₁ costs at most the sum of the directed defects on a large set",
				"{i:D | «replace»(i)} ∈ U",
				Derive(func(b *Argument) {
					bound := b.Have(
						"Compare the two lists in the same context",
						"∀i:D. «base»(i) ∧ «pair»(i) ⇒ «replace»(i)",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							data := c.Assume()
							c.Show(
								"Charge each replacement the defect from F₁ to G",
								By(
									data,
									probe_lattice.ProbeListReplaceBound.At(
										K.Apply(i),
										c.TermAs[Fun[A, Real]]("ν(i)"),
										c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										c.TermAs[Fun[Nat, ConeProbe[A]]]("G(i)"),
										c.TermAs[Fun[Nat, ConeProbe[A]]]("F₁(i)"),
										c.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
										c.TermAs[Fun[Nat, GroupOps[Nat]]]("X(i)"),
										c.TermAs[Fun[Nat, Prod[Real, Real]]]("I(i)"),
										k)))
						}))
					b.Show(
						"Intersect validity of the context with validity of both lists",
						By(
							ultra,
							bound,
							pair,
							base,
							At(combine, U, b.TermAs[Set[D]]("«base»"),
								b.TermAs[Set[D]]("«pair»"), b.TermAs[Set[D]]("«replace»"))))
				}))
			arg.Show(
				"Bound the interpolated cost by the endpoint chord and add the directed defects",
				By(
					ultra,
					nonneg,
					atMostOne,
					left,
					right,
					middle,
					convex,
					replace,
					At(interpolate, U,
						arg.TermAs[Fun[D, Real]]("«cost»(F₀)"),
						arg.TermAs[Fun[D, Real]]("«cost»(F₁)"),
						arg.TermAs[Fun[D, Real]]("«cost»(F₂)"),
						arg.TermAs[Fun[D, Real]]("«layer cost»(y)"),
						arg.TermAs[Fun[D, Real]]("«layer cost»(«mix»)"),
						arg.TermAs[Fun[D, Real]]("«layer cost»(z)"),
						arg.TermAs[Fun[D, Real]]("«cost»(G)"),
						arg.TermAs[Fun[D, Real]]("«defects»"),
						a)))
		})
	}),
})}

func listCostInterpolation(ctx *Script, combine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). ∀x y z u v w b r:(D → real). ∀a:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"&0 ≤ a",
			"a ≤ &1",
			"ultra_below(U, u, x)",
			"ultra_below(U, w, z)",
			"ultra_below(U, b, v)",
			"{i:D | v(i) ≤ «layers»(i)} ∈ U",
			"{i:D | y(i) ≤ b(i) + r(i)} ∈ U",
		},
		Conclusion: "ultra_below(U, y, λi:D. «edge»(i) + r(i))",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		x, y, z, u, v, w, b, r *Arrow[D, Real],
		a *Expr[Real],
		ultra, nonneg, atMostOne, left, right, middle, convex, replace Fact,
	) {
		leftBound := arg.Unfolded(left, UltraBelowDef)
		rightBound := arg.Unfolded(right, UltraBelowDef)
		middleBound := arg.Unfolded(middle, UltraBelowDef)
		arg.Do(Simp(Fwd(UltraBelowDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		half := arg.TermAs[Real]("e / &2")
		above := arg.Have(
			"Half the tolerance is positive",
			"&0 < e / &2",
			ByArith(positive))
		weightedSet := arg.TermAs[Set[D]]("λi:D. «layers»(i) ≤ «edge»(i) + e / &2")
		weighted := arg.Have(
			"The endpoint weights add to one, so the weighted error costs at most half the tolerance",
			"{i:D | «layers»(i) ≤ «edge»(i) + e / &2} ∈ U",
			ByArith(
				ultra,
				atMostOne,
				nonneg,
				above,
				leftBound.At(half),
				rightBound.At(half),
				At(combine, U,
					arg.TermAs[Set[D]]("λi:D. u(i) < x(i) + e / &2"),
					arg.TermAs[Set[D]]("λi:D. w(i) < z(i) + e / &2"),
					weightedSet)))
		chordSet := arg.TermAs[Set[D]]("λi:D. v(i) ≤ «edge»(i) + e / &2")
		chord := arg.Have(
			"Convexity puts the interpolated layers below the same bound",
			"{i:D | v(i) ≤ «edge»(i) + e / &2} ∈ U",
			ByArith(
				ultra,
				convex,
				weighted,
				At(combine, U, arg.TermAs[Set[D]]("λi:D. v(i) ≤ «layers»(i)"), weightedSet, chordSet)))
		approxSet := arg.TermAs[Set[D]]("λi:D. y(i) < v(i) + r(i) + e / &2")
		approx := arg.Have(
			"Spend the other half on the comparison list and add the replacement cost",
			"{i:D | y(i) < v(i) + r(i) + e / &2} ∈ U",
			ByArith(
				ultra,
				above,
				middleBound.At(half),
				replace,
				At(combine, U,
					arg.TermAs[Set[D]]("λi:D. b(i) < v(i) + e / &2"),
					arg.TermAs[Set[D]]("λi:D. y(i) ≤ b(i) + r(i)"),
					approxSet)))
		arg.Show(
			"Intersect the two large sets and add the errors",
			ByArith(
				ultra,
				chord,
				approx,
				At(combine, U, chordSet, approxSet, arg.TermAs[Set[D]]("λi:D. y(i) < «edge»(i) + r(i) + e"))))
	})
}
