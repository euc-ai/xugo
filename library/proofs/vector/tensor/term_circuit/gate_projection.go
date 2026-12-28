package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitTemperedCongruence — a reading that agrees with a tempered
// one on assignments almost everywhere inherits its sector and tap depth.
var ProbeLimitTemperedCongruence = probeLimitTemperedCongruenceThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTemperedCongruence",
	Key:  "prop_a0566ed890d86c8d",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀J:prod(real, real). " +
			"∀y z:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_tempered(U, K, ν, p, C, X, J, y)",
			"«same»(z, y) ∈ U",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, C, X, J, z)",
		Abbrev: Abbrev{
			{Name: "same", Text: "λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), J, depth_site(h))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		argumentCongruence := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). " +
				"∀C:(D → cone_context(A)). " +
				"∀X:(D → group_ops(num)). " +
				"∀I:prod(real, real). " +
				"∀f g:(D → (num → num) → num).",
			Hypotheses: []string{
				"ultra_on(U)",
				"probe_limit_argument(U, C, X, λi:D. I, f)",
				"«same»(g, f) ∈ U",
			},
			Conclusion: "probe_limit_argument(U, C, X, λi:D. I, g)",
		},
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				C *Arrow[D, ConeContext[A]],
				X *Arrow[D, GroupOps[Nat]],
				I *Expr[Prod[Real, Real]],
				f, g *Arrow2[D, Fun[Nat, Nat], Nat],
				filter, input, same Fact,
			) {
				pointwise := a.Have(
					"Locality and carrier membership depend only on assignments",
					Statement{Binders: "∀i:D.", Hypotheses: []string{
						"probe_argument(C(i), X(i), I, f(i))",
						"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)",
					}, Conclusion: "probe_argument(C(i), X(i), I, g(i))"},
					Derive(func(b *Argument) {
						b.FixAs[D]("i")

						data := b.Simplified(b.Assume(), Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
						b.Show(
							"Replace both values in the locality test and each value in the carrier test",
							Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
							By(data))
					}))
				included := a.Have(
					"Use the indices where the original argument is valid and the values agree",
					"{i:D | probe_argument(C(i), X(i), I, f(i))} ∩ «same»(g, f) ⊆ "+
						"{i:D | probe_argument(C(i), X(i), I, g(i))}",
					BySets(pointwise))
				a.Show(
					"This intersection is large",
					Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
					By(
						filter,
						same,
						a.Unfolded(input, probe_limit.ProbeLimitArgumentDef),
						included,
						ultrafilter.UltraOnDef.At(U)))
			})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X *Arrow[D, GroupOps[Nat]],
			J *Expr[Prod[Real, Real]],
			y, z *Arrow2[D, Fun[Nat, Nat], Nat],
			system, tempered, same Fact,
		) {
			filter := a.Have(
				"The limit is taken along an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			data := a.Conjuncts(
				a.Unfolded(tempered, ProbeLimitTemperedDef),
				"The sector has positive width",
				"Its groups are finite abelian",
				"The reading is an argument on the sector",
				"A tap of the reading is supplied")
			valid := a.Have(
				"The new reading has the same sector type",
				"probe_limit_argument(U, C, X, λi:D. J, z)",
				By(filter, data[2], same, At(argumentCongruence, U, C, X, J, y, z)))
			bounded := a.Have(
				"The original depth also supplies the new reading",
				"∃h:real. probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), J, depth_site(h)), z)",
				Derive(func(b *Argument) {
					h, supplied := b.UnpackAs[Real](data[3], "h")
					b.Take(h)
					on := b.Have(
						"This tap is a probe on the given sector",
						"probe_limit_on(U, K, ν, X, λi:D. J, «tap»)",
						By(system, data[1], data[0], ProbeLimitDepthTapOn.At(U, K, ν, p, X, J, h)))
					b.Show(
						"Transfer supply at that depth",
						By(
							system,
							on,
							data[2],
							same,
							supplied,
							probe_limit.ProbeLimitSuppliedCongruence.At(
								U, K, ν, p, X, b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. J"), C,
								b.TermAs[Fun[D, ConeProbe[A]]]("«tap»"), y, z)))
				}))
			a.Show(
				"Keep the original group and sector",
				By(data[0], data[1], valid, bounded, ProbeLimitTemperedDef.At(U, K, ν, p, C, X, J, z)))
		})
	}),
})}

// ProbeLimitGateProjection — a map out of a binary gate transports its
// fragment to the projected gate. The map may include the sum of several
// output coordinates. Both the child readings and the projected value
// need agree with the chosen maps only on assignments.
var ProbeLimitGateProjection = probeLimitGateProjectionThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitGateProjection",
	Key:  "prop_6eefcf06f72c2669",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X₁ X₂ X Y:(D → group_ops(num)). " +
			"∀β γ:(D → num → num → num). " +
			"∀φ₁ φ₂ ψ:(D → num → num). " +
			"∀I₁ I₂ J:prod(real, real). " +
			"∀f₁ f₂ g₁ g₂ y z:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"«ports» ∈ U",
			"«gates» ∈ U",
			"probe_limit_argument(U, C, X₁, λi:D. I₁, f₁)",
			"probe_limit_argument(U, C, X₂, λi:D. I₂, f₂)",
			"«same»(g₁, «left») ∈ U",
			"«same»(g₂, «right») ∈ U",
			"«same»(z, «part») ∈ U",
			"probe_limit_fragment(U, K, ν, p, C, X, sector_hull(I₁, I₂), J, «source», y)",
		},
		Conclusion: "probe_limit_fragment(U, K, ν, p, C, Y, sector_hull(I₁, I₂), J, «target», z)",
		Abbrev: Abbrev{
			{Name: "same", Text: "λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "source", Text: "λi:D. λx:(num → num). β(i, f₁(i, x), f₂(i, x))"},
			{Name: "target", Text: "λi:D. λx:(num → num). γ(i, g₁(i, x), g₂(i, x))"},
			{Name: "image", Text: "λi:D. λx:(num → num). ψ(i, «source»(i, x))"},
			{Name: "part", Text: "λi:D. λx:(num → num). ψ(i, y(i, x))"},
			{Name: "left", Text: "λi:D. λx:(num → num). φ₁(i, f₁(i, x))"},
			{Name: "right", Text: "λi:D. λx:(num → num). φ₂(i, f₂(i, x))"},
			{Name: "ports", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), ψ(i)) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier)}"},
			{Name: "square", Text: "λi:D. ∀u v:num. " +
				"    u ∈ X₁(i).carrier ∧ v ∈ X₂(i).carrier ⇒ ψ(i, β(i, u, v)) = γ(i, φ₁(i, u), φ₂(i, v))"},
			{Name: "gates", Text: "{i:D | " +
				"    (∀u v:num. u ∈ X₁(i).carrier ∧ v ∈ X₂(i).carrier ⇒ β(i, u, v) ∈ X(i).carrier) ∧ «square»(i)}"},
			{Name: "inputs", Text: "{i:D | probe_argument(C(i), X₁(i), I₁, f₁(i))} ∩ " +
				"{i:D | probe_argument(C(i), X₂(i), I₂, f₂(i))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			fragmentCongruence := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C:(D → cone_context(A)). " +
					"∀X:(D → group_ops(num)). " +
					"∀I J:prod(real, real). " +
					"∀f g y z:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_argument(U, C, X, λi:D. I, f)",
					"«same»(g, f) ∈ U",
					"«same»(z, y) ∈ U",
					"probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y)",
				},
				Conclusion: "probe_limit_fragment(U, K, ν, p, C, X, I, J, g, z)",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X *Arrow[D, GroupOps[Nat]],
					I, J *Expr[Prod[Real, Real]],
					f, g, y, z *Arrow2[D, Fun[Nat, Nat], Nat],
					system, input, top, bottom, fragment Fact,
				) {
					filter := a.Have(
						"The limit is taken along an ultrafilter",
						"ultra_on(U)",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
					given := a.Conjuncts(
						a.Unfolded(fragment, ProbeLimitFragmentDef),
						"The original fragment is tempered",
						"Its discrepancy is supplied across the inner sector")
					data := a.Conjuncts(
						a.Unfolded(given[0], ProbeLimitTemperedDef),
						"The inner sector has positive width",
						"Its groups are finite abelian",
						"The fragment is an argument on the inner sector",
						"A tap of the fragment is supplied")
					a.Show(
						"Both readings agree on assignments on a large set of indices",
						Simp(Fwd(ProbeLimitFragmentDef)),
						SplitConj(
							Case(
								"The new fragment is tempered",
								By(system, given[0], bottom, ProbeLimitTemperedCongruence.At(U, K, ν, p, C, X, J, y, z))),
							Case(
								"Use the same across probes at every height",
								Derive(func(b *Argument) {
									laws := ultrafilter.UltraOnDef.At(U)
									identities := b.Have(
										"The identity preserves the operations of each group",
										"{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)} ⊆ "+
											"{i:D | group_homomorphism(X(i), X(i), identity_map)}",
										BySets(abelian_group.GroupOn, group_homomorphism.IdentityHom))
									hom := b.Have(
										"The identity is a homomorphism on a large set",
										"{i:D | group_homomorphism(X(i), X(i), identity_map)} ∈ U",
										By(filter, data[1], identities, laws))
									quotients := b.Have(
										"Equality of both readings on assignments gives equality of discrepancies",
										"«same»(g, f) ∩ «same»(z, y) ⊆ "+
											"«same»(probe_limit_quotient(X, g, z), probe_limit_quotient(X, f, y))",
										Simp(Fwd(ProbeLimitQuotientDef)),
										BySets())
									agree := b.Have(
										"The discrepancies agree on a large set",
										"«same»(probe_limit_quotient(X, g, z), probe_limit_quotient(X, f, y)) ∈ U",
										By(filter, top, bottom, quotients, laws))
									tests := b.Simplified(given[1], Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef))
									b.Do(Simp(Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef)))
									h := b.FixAs[Real]("h")
									floor, M, witness := b.Unpack2As[Real, Fun[D, ConeProbe[A]]](tests.At(h), "c", "M")
									test := b.Conjuncts(
										witness,
										"The probe tests the inner sector at this height",
										"It reads the original discrepancy")
									b.Take(floor)
									b.Take(M)
									ambient := b.Have(
										"The inner sector lies in the domain of the across probe",
										"sector_within(J, I) ∧ probe_limit_on(U, K, ν, X, λi:D. I, M)",
										By(test[0], probe_limit.ProbeLimitAcrossDef))
									valid := b.Have(
										"The quotient law for the identity puts the discrepancy in the ambient sector",
										"probe_limit_argument(U, C, X, λi:D. I, probe_limit_quotient(X, f, y))",
										By(
											filter,
											hom,
											ambient,
											input,
											data[2],
											ProbeLimitQuotientImage.At(
												U, C, X, X, b.TermAs[Fun2[D, Nat, Nat]]("λi:D. identity_map⟨A:num⟩"), I, J, f, y)))
									b.Show(
										"Transfer the reading without changing the floor or the probe",
										By(
											test[0],
											system,
											ambient,
											valid,
											agree,
											test[1],
											probe_limit.ProbeLimitSuppliedCongruence.At(
												U,
												K,
												ν,
												p,
												X,
												b.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. I"),
												C,
												M,
												b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_quotient(X, f, y)"),
												b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("probe_limit_quotient(X, g, z)"))))
								}))))
				})

			hullContains := ctx.Lemma(Statement{
				Binders: "∀I₁ I₂ L:prod(real, real).",
				Hypotheses: []string{
					"sector_within(L, I₁) ∨ sector_within(L, I₂)",
				},
				Conclusion: "sector_within(L, sector_hull(I₁, I₂))",
			},
				func(a *Argument, I1, I2, L *Expr[Prod[Real, Real]], inside Fact) {
					ends := a.Simplified(inside, Fwd(plane_sector.SectorWithinDef))
					a.Show(
						"The hull reaches both endpoints of each input sector",
						Simp(Fwd(plane_sector.SectorWithinDef), Fwd(SectorHullDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
						ByArith(ends))
				})

			gateArgument := ctx.Lemma(Statement{
				Binders: "∀C:cone_context(A). " +
					"∀X₁ X₂ X:group_ops(num). " +
					"∀β:(num → num → num). " +
					"∀I₁ I₂:prod(real, real). " +
					"∀f₁ f₂:((num → num) → num).",
				Hypotheses: []string{
					"∀u v:num. u ∈ X₁.carrier ∧ v ∈ X₂.carrier ⇒ β(u, v) ∈ X.carrier",
					"probe_argument(C, X₁, I₁, f₁)",
					"probe_argument(C, X₂, I₂, f₂)",
				},
				Conclusion: "probe_argument(C, X, sector_hull(I₁, I₂), λx:(num → num). β(f₁(x), f₂(x)))",
			},
				func(
					a *Argument,
					C *Expr[ConeContext[A]],
					X1, X2, X *Expr[GroupOps[Nat]],
					β *Arrow2[Nat, Nat, Nat],
					I1, I2 *Expr[Prod[Real, Real]],
					f1, f2 *Arrow[Fun[Nat, Nat], Nat],
					gate, first, second Fact,
				) {
					left := a.Simplified(first, Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
					right := a.Simplified(second, Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
					a.Show(
						"The gate product is an argument on the hull",
						Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
						SplitConj(
							Case(
								"Agreement on the hull determines both inputs",
								Derive(func(b *Argument) {
									x := b.FixAs[Fun[Nat, Nat]]("x")
									y := b.FixAs[Fun[Nat, Nat]]("y")
									same := b.Assume()
									firstData := b.Conjuncts(
										left,
										"The first value depends on its sector",
										"It lies in the first carrier")
									secondData := b.Conjuncts(
										right,
										"The second value depends on its sector",
										"It lies in the second carrier")
									within := At(hullContains, I1, I2)
									firstEqual := b.Have(
										"The assignments agree on the first input sector",
										"f₁(x) = f₁(y)",
										By(same, firstData[0].At(x, y), within))
									secondEqual := b.Have(
										"They agree on the second input sector",
										"f₂(x) = f₂(y)",
										By(same, secondData[0].At(x, y), within))
									b.Show(
										"The gate therefore has equal values",
										By(firstEqual, secondEqual))
								})),
							Case(
								"The gate sends the two input carriers into the output carrier",
								Derive(func(b *Argument) {
									b.FixAs[Fun[Nat, Nat]]("x")
									b.Show(
										"Apply closure at the two input values",
										By(b.Assume(), left, right, gate))
								}))))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X1, X2, X, Y *Arrow[D, GroupOps[Nat]],
					β, γ *Expr[Fun3[D, Nat, Nat, Nat]],
					φ1, φ2, ψ *Arrow2[D, Nat, Nat],
					I1, I2, J *Expr[Prod[Real, Real]],
					f1, f2, g1, g2, y, z *Arrow2[D, Fun[Nat, Nat], Nat],
					system, context, ports, gates, first, second, left, right, root, fragment Fact,
				) {
					filter := a.Have(
						"The limit is taken along an ultrafilter",
						"ultra_on(U)",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
					laws := ultrafilter.UltraOnDef.At(U)
					indices := a.Have(
						"Intersect the gate conditions with the two argument conditions",
						"«gates» ∩ «inputs» ∈ U",
						By(
							filter,
							gates,
							a.Unfolded(first, probe_limit.ProbeLimitArgumentDef),
							a.Unfolded(second, probe_limit.ProbeLimitArgumentDef),
							laws))
					included := a.Have(
						"On these indices the product has type the hull of the two sectors",
						"«gates» ∩ «inputs» ⊆ {i:D | probe_argument(C(i), X(i), sector_hull(I₁, I₂), «source»(i))}",
						BySets(gateArgument))
					input := a.Have(
						"The product is a limit argument on the hull",
						"probe_limit_argument(U, C, X, λi:D. sector_hull(I₁, I₂), «source»)",
						Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
						By(filter, indices, included, laws))
					maps := a.Have(
						"Keep the output homomorphism condition",
						"«ports» ⊆ {i:D | group_homomorphism(X(i), Y(i), ψ(i))}",
						BySets())
					hom := a.Have(
						"The output map is a homomorphism on a large set",
						"{i:D | group_homomorphism(X(i), Y(i), ψ(i))} ∈ U",
						By(filter, ports, maps, laws))
					I := a.TermAs[Prod[Real, Real]]("sector_hull(I₁, I₂)")
					product := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«source»")
					valid := a.Have(
						"The image of the product has the same ambient type",
						"probe_limit_argument(U, C, Y, λi:D. sector_hull(I₁, I₂), «image»)",
						By(filter, hom, input, ProbeLimitArgumentImage.At(U, C, X, Y, ψ, I, product)))
					transport := a.Have(
						"Transport the fragment through the output homomorphism",
						"probe_limit_fragment(U, K, ν, p, C, Y, sector_hull(I₁, I₂), J, «image», «part»)",
						By(
							system,
							context,
							ports,
							input,
							fragment,
							ProbeLimitFragmentHomomorphism.At(U, K, ν, p, C, X, Y, ψ, I, J, product, y)))
					pointwise := a.Have(
						"The projected gate gives the image of the original product on assignments",
						Statement{Binders: "∀i:D.", Hypotheses: []string{
							"probe_argument(C(i), X₁(i), I₁, f₁(i))",
							"probe_argument(C(i), X₂(i), I₂, f₂(i))",
							"«square»(i)",
							"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g₁(i, x) = «left»(i, x)",
							"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g₂(i, x) = «right»(i, x)",
						}, Conclusion: "∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ «target»(i, x) = «image»(i, x)"},
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							data := b.Conjuncts(
								b.Assume(),
								"The first input is valid",
								"The second input is valid",
								"The maps intertwine the gates on the two carriers",
								"The first child takes its projected values",
								"The second child takes its projected values")
							x := b.FixAs[Fun[Nat, Nat]]("x")
							assigned := b.Assume()
							values := b.Have(
								"Both child readings belong to their carriers",
								"f₁(i, x) ∈ X₁(i).carrier ∧ f₂(i, x) ∈ X₂(i).carrier",
								By(
									assigned,
									b.Unfolded(data[0], cone_probe.ProbeArgumentDef),
									b.Unfolded(data[1], cone_probe.ProbeArgumentDef)))
							b.Show(
								"Apply the intertwining identity at these readings",
								By(assigned, values, data[3].At(x), data[4].At(x), data[2].At(f1.Apply(i, x), f2.Apply(i, x))))
						}))
					joint := a.Have(
						"Restrict to indices where both projected child readings agree",
						"«gates» ∩ «inputs» ∩ «same»(g₁, «left») ∩ «same»(g₂, «right») ⊆ «same»(«target», «image»)",
						BySets(pointwise))
					agree := a.Have(
						"The two gate products agree on assignments on a large set",
						"«same»(«target», «image») ∈ U",
						By(filter, indices, left, right, joint, laws))
					a.Show(
						"Replace the product and the fragment by their prescribed values on assignments",
						By(
							system,
							valid,
							agree,
							root,
							transport,
							At(
								fragmentCongruence,
								U,
								K,
								ν,
								p,
								C,
								Y,
								I,
								J,
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«image»"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«target»"),
								a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«part»"),
								z)))
				})
		}),
})}
