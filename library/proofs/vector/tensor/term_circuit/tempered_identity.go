package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TemperedIdentity — the constant identity of a finite abelian group is
// tempered in every sector. No coordinates are needed to determine it,
// and its tap at depth zero costs nothing in every extension.
var TemperedIdentity = temperedIdentityThm{family.Add(registry.ProofEntry{
	Name: "TemperedIdentity",
	Key:  "prop_10b302e2fc69802c",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"«groups» ∈ U",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, C, X, I, «unit»)",
		Abbrev: Abbrev{
			{Name: "unit", Text: "λi:D. λx:(num → num). X(i).one"},
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I, depth_site(&0))"},
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			X *Arrow[D, GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			system, sector, groups Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"U is an ultrafilter",
				"The sizes are unbounded along U",
				"The functionals are valid on a large set")
			ultra, functionals := data[0], data[2]
			one := a.Have(
				"The identity belongs to the carrier",
				"∀i:D. abelian_group_on(X(i)) ⇒ X(i).one ∈ X(i).carrier",
				Derive(func(b *Argument) {
					b.FixAs[D]("i")
					abelian := b.Assume()
					b.Show(
						"Read the identity law of the underlying group",
						By(group.OneIn.Read(abelian_group.GroupOn.Read(abelian))))
				}))
			valid := a.Have(
				"The constant identity is determined by any sector and lies in the group",
				"«groups» ⊆ {i:D | probe_argument(C(i), X(i), I, «unit»(i))}",
				Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
				BySets(one))
			zero := a.TermAs[Real]("&0")
			a.Show(
				"Check the argument and supply a tap",
				Unfold(ProbeLimitTemperedDef),
				SplitConj(
					Case(
						"The argument is valid on a large set",
						Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
						By(sector, groups, ultra, valid, ultrafilter.UltraOnDef.At(U))),
					Case(
						"Depth zero works in every extension",
						Witness(zero),
						Simp(
							Fwd(probe_limit.ProbeLimitSuppliedDef),
							Fwd(probe_limit.ProbeLimitCarryDef),
							Fwd(probe_limit.UltraEqualDef)),
						Derive(func(b *Argument) {
							b.FixAs[Fun[D, ConeContext[A]]]("E")
							b.FixAs[Fun2[D, Nat, Nat]]("u")
							extensions := b.Unfolded(b.Assume(), probe_limit.ProbeLimitExtensionDef)
							b.FixAs[Real]("e")
							positive := b.Assume()
							estimate := b.Have(
								"At every common index the cost is within the tolerance",
								Statement{Binders: "∀i:D.", Hypotheses: []string{
									"tensor_functional(K(i), ν(i), p(i))",
									"abelian_group_on(X(i))",
									"finite(X(i).carrier)",
									"cone_extension(K(i), ν(i), C(i), E(i), u(i))",
								}, Conclusion: "|probe_cost(K(i), p(i), E(i), «tap»(i), «unit»(i)) - &0| < e"},
								Derive(func(c *Argument) {
									i := c.FixAs[D]("i")
									local := c.Assume()
									field := c.TermAs[FieldOps[A]]("K(i)")
									weight := c.TermAs[Fun[A, Real]]("ν(i)")
									price := c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
									port := c.TermAs[GroupOps[Nat]]("X(i)")
									probe := c.Have(
										"The tap at depth zero is a probe on the group",
										"probe_on(K(i), ν(i), X(i), I, «tap»(i))",
										By(
											local,
											sector,
											plane_sector.DepthSiteInPlane.At(zero),
											cone_probe.ProbeTapOn.At(
												field, weight, price, port, I, c.TermAs[Fun[Nat, Real]]("depth_site(&0)"))))
									free := c.Have(
										"Reading a constant in the extended context costs nothing",
										"probe_cost(K(i), p(i), E(i), «tap»(i), «unit»(i)) = &0",
										By(
											local,
											probe,
											one.At(i),
											cone_context.ConeExtensionContext,
											cone_probe.ProbeConstantCost.At(
												field,
												weight,
												price,
												port,
												I,
												c.TermAs[ConeContext[A]]("E(i)"),
												c.TermAs[ConeProbe[A]]("«tap»(i)"),
												c.TermAs[Nat]("X(i).one"))))
									c.Show(
										"Zero error is below every positive tolerance",
										ByArith(free, positive))
								}))
							common := b.Have(
								"The tolerance set contains the intersection of the three large sets",
								"«functionals» ∩ «groups» ∩ {i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ⊆ "+
									"{i:D | |probe_cost(K(i), p(i), E(i), «tap»(i), «unit»(i)) - &0| < e}",
								BySets(estimate))
							b.Show(
								"The tolerance set is large by intersection and upward closure",
								By(ultra, functionals, groups, extensions, common, ultrafilter.UltraOnDef.At(U)))
						}))))
		}),
})}
