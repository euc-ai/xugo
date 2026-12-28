package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshPlacedFunctionTap supplies a function of the fresh letters in sector J
// placed at depth h or deeper. Lower their explicit taps to h and list the
// selected letters. Agreement on this list determines the function, even
// when the list is empty.
var FreshPlacedFunctionTap = freshPlacedFunctionTapThm{family.Add(registry.ProofEntry{
	Name: "FreshPlacedFunctionTap",
	Key:  "prop_f30a641cf4ab6a5e",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀m:num. " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀t:(num → real). " +
			"∀Y:group_ops(num). " +
			"∀J:prod(real, real). " +
			"∀h:real. " +
			"∀g:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"∀j:num. j < m ⇒ abelian_group_on(X(j)) ∧ finite(X(j).carrier) ∧ fst(I(j)) < snd(I(j))",
			"fst(J) < snd(J)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"∀i:D. ∀x:(num → num). x ∈ «words» ⇒ g(i, x) ∈ Y.carrier",
			"∀i:D. ∀x y:(num → num). " +
				"    x ∈ «words» ∧ y ∈ «words» ∧ (∀j:num. j < m ∧ I(j) = J ∧ h ≤ t(j) ⇒ x(j) = y(j)) ⇒ " +
				"    g(i, x) = g(i, y)",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, «C», λi:D. Y, J, g) ∧ " +
			"probe_limit_supplied(U, K, ν, p, «C», «output», g)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λj:num. X(j).carrier"},
			{Name: "sites", Text: "λj:num. depth_site(t(j))"},
			{Name: "C", Text: "λi:D. cone_place(fresh_context(K(i), m, «Q», I), «sites»)"},
			{Name: "words", Text: "indexed_functions({j:num | j < m}, λj:num. 0, «Q»)"},
			{Name: "selected", Text: "{j:num | j < m ∧ I(j) = J ∧ h ≤ t(j)}"},
			{Name: "coordinate", Text: "λj:num. λx:(num → num). x(j)"},
			{Name: "lowered", Text: "λj:num. λi:D. probe_tap(K(i), X(j), J, depth_site(h))"},
			{Name: "original", Text: "λj:num. λi:D. probe_tap(K(i), X(j), J, «sites»(j))"},
			{Name: "output", Text: "λi:D. probe_tap(K(i), Y, J, depth_site(h))"},
			{Name: "fits", Text: "λδ:(num → num). λi:D. " +
				"    fst(J) < snd(J) ∧ " +
				"    abelian_group_on(Y) ∧ " +
				"    finite(Y.carrier) ∧ " +
				"    depth_site(h) ∈ vec_plane ∧ " +
				"    (∀k:num. " +
				"        k < card(«selected») ⇒ " +
				"        abelian_group_on(X(δ(k))) ∧ " +
				"        finite(X(δ(k)).carrier) ∧ " +
				"        depth_site(h) ∈ vec_plane ∧ " +
				"        (λu:num. depth_site(h, u) - depth_site(h, u)) ∈ sector_rear_cone(J)) ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(«C»(i)) ⇒ g(i, x) ∈ Y.carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«C»(i)) ∧ " +
				"        y ∈ cone_assignments(«C»(i)) ∧ " +
				"        (∀k:num. k < card(«selected») ⇒ x(δ(k)) = y(δ(k))) ⇒ " +
				"        g(i, x) = g(i, y))"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		m *Expr[Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		t *Arrow[Nat, Real],
		Y *Expr[GroupOps[Nat]],
		J *Expr[Prod[Real, Real]],
		h *Expr[Real],
		g *Arrow2[D, Fun[Nat, Nat], Nat],
		system, inputs, width, abelian, finite, values, determines Fact,
	) {
		base := a.Conjuncts(
			a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
			"The indices carry an ultrafilter",
			"The scale tends to infinity",
			"Tensor functionals exist on a large set")
		ultra, functionals := base[0], base[2]
		laws := a.Conjuncts(
			a.Unfolded(ultra, ultrafilter.UltraOnDef),
			"The empty set is small",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The ultrafilter decides every set")
		upward := laws[2]
		inhabited := a.Have(
			"Each alphabet contains the identity",
			"∀j:num. j < m ⇒ X(j).carrier ≠ ∅",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				active := b.Assume()
				b.Show(
					"Take the identity of the underlying group",
					Simp(Rev(set_basic.MemberNotEmpty)),
					Witness(b.TermAs[Nat]("X(j).one")),
					By(inputs.At(j), active, abelian_group.GroupOn.At(X.Apply(j)), group.OneIn.At(X.Apply(j))))
			}))
		Q := a.TermAs[Fun2[Nat, Nat, Bool]]("«Q»")
		sites := a.TermAs[Fun2[Nat, Nat, Real]]("«sites»")
		C := a.TermAs[Fun[D, ConeContext[A]]]("«C»")
		sector := a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. J")
		placed := a.Have(
			"Each functional sees a fresh context at the prescribed sites",
			"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ cone_context_on(K(i), ν(i), «C»(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				b.Show(
					"All alphabets are inhabited and the depth sites lie in the plane",
					By(
						b.Assume(),
						inputs,
						inhabited,
						plane_sector.DepthSiteInPlane,
						convolution_window.FreshPlacedValue.At(
							K.Apply(i),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							Q,
							I,
							sites,
							m)))
			}))
		context := a.Have(
			"The placed contexts are valid on a large set",
			"probe_limit_context(U, K, ν, «C»)",
			Simp(Fwd(probe_limit.ProbeLimitContextDef)),
			BySets(upward, functionals, placed))
		assignments := a.Have(
			"Placement leaves the independent choices of letters unchanged",
			"∀i:D. cone_assignments(«C»(i)) = «words»",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(cone_context.ConePlaceDef),
				Fwd(convolution_window.FreshContextDef)),
			Basic())

		lowered := a.Have(
			"Every selected leg supplies its own letter at depth h",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < m", "I(j) = J", "h ≤ t(j)"},
				Conclusion: "probe_limit_argument(U, «C», λi:D. X(j), λi:D. J, λi:D. «coordinate»(j)) ∧ " +
					"probe_limit_supplied(U, K, ν, p, «C», «lowered»(j), λi:D. «coordinate»(j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				selected := b.Assume()
				argument := b.Have(
					"The sector sees the coordinate and the word gives its group membership",
					"∀i:D. probe_argument(«C»(i), X(j), J, «coordinate»(j))",
					Derive(func(c *Argument) {
						c.FixAs[D]("i")
						c.Show(
							"Read the letter from the assigned word",
							Simp(
								Fwd(cone_probe.ProbeArgumentDef),
								Fwd(cone_context.ConeTypeDef),
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(cone_context.ConePlaceDef),
								Fwd(convolution_window.FreshContextDef)),
							SplitConj(
								Case(
									"Agreement throughout J includes the sector of j",
									Derive(func(d *Argument) {
										d.FixAs[Fun[Nat, Nat]]("x")
										d.FixAs[Fun[Nat, Nat]]("y")
										d.Show(
											"The sector contains itself",
											By(selected, d.Assume(), plane_sector.SectorWithinDef, real_order_ring.LessEqRefl))
									})),
								Case(
									"An active coordinate belongs to its alphabet",
									Derive(func(d *Argument) {
										d.FixAs[Fun[Nat, Nat]]("x")
										d.Show(
											"Read the indexed choice at j",
											ByIndex(d.Assume(), selected))
									}))))
					}))
				pointwise := b.Have(
					"At each functional the leg supplies the letter at its original depth",
					Statement{
						Binders:    "∀i:D.",
						Hypotheses: []string{"tensor_functional(K(i), ν(i), p(i))"},
						Conclusion: "probe_supplied(K(i), ν(i), p(i), «C»(i), «original»(j, i), «coordinate»(j))",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[D]("i")
						functional := c.Assume()
						explicit := c.Have(
							"Leg j of the fresh word carries the label of the jth letter",
							"cone_explicit_tap(K(i), «C»(i), «coordinate»(j), «sites»(j))",
							Simp(Fwd(cone_tap.ConeExplicitTapDef)),
							Witness(j),
							Simp(
								Fwd(cone_context.ConePlaceDef),
								Fwd(convolution_window.FreshContextDef),
								Fwd(site_tensor.SiteWordDef)),
							By(selected))
						c.Show(
							"An explicit tap supplies its argument",
							By(
								functional,
								placed.At(i),
								selected,
								inputs.At(j),
								width,
								argument.At(i),
								explicit,
								probe_lattice.ProbeExplicitTapSupplied.At(
									K.Apply(i),
									c.TermAs[Fun[A, Real]]("ν(i)"),
									c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
									X.Apply(j),
									J,
									c.TermAs[ConeContext[A]]("«C»(i)"),
									c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«coordinate»(j)"),
									c.TermAs[Fun[Nat, Real]]("«sites»(j)"))))
					}))
				suppliedOn := b.Have(
					"The indices supplying the original tap form a large set",
					"{i:D | probe_supplied(K(i), ν(i), p(i), «C»(i), «original»(j, i), «coordinate»(j))} ∈ U",
					BySets(functionals, upward, pointwise))
				admissible := b.Have(
					"The coordinate is an argument in the limit",
					"probe_limit_argument(U, «C», λi:D. X(j), λi:D. J, λi:D. «coordinate»(j))",
					Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
					BySets(functionals, upward, argument))
				reading := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. «coordinate»(j)")
				original := b.Have(
					"Pass the original tap to the limit",
					"probe_limit_supplied(U, K, ν, p, «C», «original»(j), λi:D. «coordinate»(j))",
					By(
						ultra,
						suppliedOn,
						probe_limit.ProbeLimitPointwiseSupplied.At(
							U, K, ν, p, C, b.TermAs[Fun[D, ConeProbe[A]]]("«original»(j)"), reading)))
				valid := b.Have(
					"The sector and finite abelian group are fixed across all indices",
					"{i:D | fst(J) < snd(J) ∧ abelian_group_on(X(j)) ∧ finite(X(j).carrier)} ∈ U",
					BySets(width, selected, inputs.At(j), functionals, upward))
				b.Show(
					"The selected depth is at least h, so the same argument is supplied at h",
					By(
						system,
						context,
						valid,
						selected,
						admissible,
						original,
						probe_limit.ProbeLimitTapShallower.At(
							U, K, ν, p, C, b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(j)"), sector, reading, h, t.Apply(j))))
			}))

		selected := a.TermAs[Set[Nat]]("«selected»")
		bounded := a.Have(
			"The selected indices form a finite subset of the m positions",
			"finite(«selected»)",
			BySets(
				num_segment.FiniteBelowStrict.At(m),
				finite_set.FiniteSubset.At(selected, a.TermAs[Set[Nat]]("{j:num | j < m}"))))
		_, _, listing := a.Unpack2As[Fun[Nat, Nat], Fun[Nat, Nat]](
			GroupPremises(bounded, num_segment.FiniteListing.At(selected)), "δ", "π")
		listed := a.Conjuncts(
			listing,
			"Each position lists a selected coordinate",
			"Every selected coordinate j occurs at position π(j)")
		eligible := a.Have(
			"Every listed coordinate is in sector J at a sufficient depth",
			"∀k:num. k < card(«selected») ⇒ δ(k) < m ∧ I(δ(k)) = J ∧ h ≤ t(δ(k))",
			BySets(listed[0]))
		supplies := a.Have(
			"Each member of the list is an admissible reading supplied at h",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < card(«selected»)"},
				Conclusion: "probe_limit_argument(U, «C», λi:D. X(δ(k)), λi:D. J, λi:D. «coordinate»(δ(k))) ∧ " +
					"probe_limit_supplied(U, K, ν, p, «C», «lowered»(δ(k)), λi:D. «coordinate»(δ(k)))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"Read the tap at the listed coordinate",
					By(b.Assume(), eligible.At(k), lowered.At(b.TermAs[Nat]("δ(k)"))))
			}))
		fits := a.Have(
			"At every index the list determines g and all taps share one site",
			"∀i:D. «fits»(δ, i)",
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				recovery := b.Have(
					"Agreement along the finite list determines the output",
					Statement{
						Binders: "∀x y:(num → num).",
						Hypotheses: []string{
							"x ∈ «words»",
							"y ∈ «words»",
							"∀k:num. k < card(«selected») ⇒ x(δ(k)) = y(δ(k))",
						},
						Conclusion: "g(i, x) = g(i, y)",
					},
					Derive(func(c *Argument) {
						x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
						pair := c.Conjuncts(
							c.Assume(),
							"The first assignment is a word",
							"The second assignment is a word",
							"The words agree along the list")
						agree := c.Have(
							"The two words agree at every selected coordinate",
							"∀j:num. j < m ∧ I(j) = J ∧ h ≤ t(j) ⇒ x(j) = y(j)",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								d.Show(
									"Recover j as δ(π(j))",
									BySets(d.Assume(), listed[1].At(j), pair[2].At(d.TermAs[Nat]("π(j)"))))
							}))
						c.Show(
							"Apply the dependence hypothesis to these words",
							By(pair[0], pair[1], agree, determines.At(i, x, y)))
					}))
				b.Show(
					"The common site gives zero displacement in the rear cone",
					assignments.At(i).Rw(),
					By(
						width,
						abelian,
						finite,
						eligible,
						inputs,
						values.At(i),
						recovery,
						plane_sector.DepthSiteInPlane.At(h),
						plane_sector.SectorRearConeSelf.At(J, b.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
			}))
		large := a.Have(
			"The tap conditions hold on a large set",
			"{i:D | «fits»(δ, i)} ∈ U",
			Derive(func(b *Argument) {
				included := b.Have(
					"Every index with a functional satisfies the conditions",
					"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | «fits»(δ, i)}",
					Simp(Fwd(set_basic.SubsetDef)),
					b.ForEach(func(i *Expr[D]) Action { return By(fits.At(i)) }))
				b.Show(
					"Use upward closure of the ultrafilter",
					By(functionals, included, upward))
			}))
		supplied := a.Have(
			"Supply g as a function of the listed taps at h",
			"probe_limit_supplied(U, K, ν, p, «C», «output», g)",
			By(
				system,
				context,
				large,
				supplies,
				probe_limit.ProbeLimitTapFunctionSupplied.At(U, K, ν, p, C, a.TermAs[Nat]("card(«selected»)"),
					a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λk:num. X(δ(k))"),
					a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. Y"), sector,
					a.TermAs[Fun3[D, Nat, Nat, Real]]("λi:D. λk:num. depth_site(h)"),
					a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(h)"),
					a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. λk:num. «coordinate»(δ(k))"), g)))
		argument := a.Have(
			"The output is a group-valued argument in J at each index",
			"∀i:D. probe_argument(«C»(i), Y, J, g(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				b.Show(
					"Identify the assignments and sectors of the placed context",
					Simp(
						Fwd(cone_probe.ProbeArgumentDef),
						Fwd(cone_context.ConeTypeDef),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(cone_context.ConePlaceDef),
						Fwd(convolution_window.FreshContextDef)),
					SplitConj(
						Case(
							"Agreement on all subsectors of J suffices",
							Derive(func(c *Argument) {
								x, y := c.FixAs[Fun[Nat, Nat]]("x"), c.FixAs[Fun[Nat, Nat]]("y")
								agree := c.Assume()
								restricted := c.Have(
									"Each selected coordinate has sector J itself",
									"∀j:num. j < m ∧ I(j) = J ∧ h ≤ t(j) ⇒ x(j) = y(j)",
									Derive(func(d *Argument) {
										d.FixAs[Nat]("j")
										d.Show(
											"Read the agreement at this coordinate",
											By(d.Assume(), agree, plane_sector.SectorWithinDef, real_order_ring.LessEqRefl))
									}))
								c.Show(
									"These are all the letters g needs",
									By(agree, restricted, determines.At(i, x, y)))
							})),
						Case(
							"The output lies in the target carrier",
							By(values.At(i)))))
			}))
		admissible := a.Have(
			"The target group and its argument are admissible in the limit",
			"{i:D | abelian_group_on(Y) ∧ finite(Y.carrier)} ∈ U ∧ "+
				"probe_limit_argument(U, «C», λi:D. Y, λi:D. J, g)",
			Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
			BySets(abelian, finite, functionals, upward, argument))
		a.Show(
			"The supplied tap at the common depth h witnesses tempering",
			Simp(Fwd(term_circuit.ProbeLimitTemperedDef)),
			By(width, admissible, supplied))
	}),
})}
