package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTapListData compares a list of tap probes with the window test
// extended by the same readings at one depth. At each prefix the original
// assignments remain available, so the next reading still fills its port.
var WindowTapListData = windowTapListDataThm{family.Add(registry.ProofEntry{
	Name: "WindowTapListData",
	Key:  "prop_425a53bf90b1031b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀T:window_test. " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀f:(num → (num → num) → num). " +
			"∀n:num. " +
			"∀h:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"T.site = λj:num. depth_site(h)",
			"∀j:num. j < n ⇒ image(f(j), cone_assignments(window_test_body(K, T))) = X(j).carrier",
		},
		Conclusion: "«prefix»(n)",
		Abbrev: Abbrev{
			{Name: "taps", Text: "λj:num. probe_tap(K, X(j), I(j), depth_site(h))"},
			{Name: "attached", Text: "λk:num. probe_list_attach(K, window_test_body(K, T), «taps», f, k)"},
			{Name: "tapped", Text: "λk:num. window_test_body(K, window_test_taps(T, k, f, λj:num. h))"},
			{Name: "prefix", Text: "λk:num. " +
				"    cone_context_on(K, ν, «tapped»(k)) ∧ " +
				"    «attached»(k).arity = «tapped»(k).arity ∧ " +
				"    (∀v:num. " +
				"        v < «attached»(k).arity ⇒ " +
				"        «attached»(k).alphabet(v) = «tapped»(k).alphabet(v) ∧ " +
				"        «attached»(k).sector(v) = «tapped»(k).sector(v)) ∧ " +
				"    «attached»(k).legs = «tapped»(k).legs ∧ " +
				"    «attached»(k).site = «tapped»(k).site ∧ " +
				"    (∀x:(num → num). " +
				"        x ∈ cone_assignments(«attached»(k)) ⇒ «attached»(k).body(x) = «tapped»(k).body(x))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			T *Expr[WindowTest],
			X *Arrow[Nat, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			f *Arrow[Nat, Fun[Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			h *Expr[Real],

			scalar, initial, sites, onto Fact,
		) {
			empty := a.Have(
				"The empty extension keeps even the sites beyond the last leg",
				"«tapped»(0) = window_test_body(K, T)",
				Simp(
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestTapsDef),
					Fwd(nat_arith.AddZero),
					Fwd(sites)),
				ByArith())
			prefixes := a.Have(
				"The two constructions agree through every prefix",
				"∀k:num. k ≤ n ⇒ «prefix»(k)",
				Derive(func(b *Argument) {
					b.Induct("k")
					b.Base(
						"Both constructions start from the original context",
						Simp(Fwd(probe_lattice.ProbeListAttachDef), Fwd(empty)),
						By(initial))
					b.Step(
						"Append the next reading to both contexts",
						func(c *Argument, previous Fact) {
							k := c.TermAs[Nat]("k")
							within := c.Assume()
							prefix := c.Have(
								"Agreement up to the current index",
								"«prefix»(k)",
								ByArith(within, previous))
							extendTest := c.Have(
								"One more reading adds a tap, including at the empty prefix",
								"«tapped»(suc(k)) = cone_tap(K, «tapped»(k), f(k), depth_site(h))",
								By(field.RingOn.Read(scalar), empty, WindowTestTapsStep.At(K, T, f, h, k), nat_arith.Add1.At(k)))
							variables := c.Have(
								"The extended test keeps the original variables",
								"«tapped»(k).arity = window_test_body(K, T).arity ∧ "+
									"«tapped»(k).alphabet = window_test_body(K, T).alphabet",
								Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(WindowTestTapsDef)),
								TrivialNormalized())
							active := c.Have(
								"The probes therefore keep the arity and all active alphabets",
								"«attached»(k).arity = window_test_body(K, T).arity ∧ "+
									"(∀v:num. "+
									"    v < window_test_body(K, T).arity ⇒ "+
									"    «attached»(k).alphabet(v) = window_test_body(K, T).alphabet(v))",
								By(variables, prefix))
							assignments := c.Have(
								"The active alphabets determine the assignments",
								"cone_assignments(«attached»(k)) = cone_assignments(window_test_body(K, T))",
								Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(active))
							full := c.Have(
								"The next reading still ranges over the port carrier",
								"image(f(k), cone_assignments(«attached»(k))) = X(k).carrier",
								ByArith(within, onto.At(k), assignments))
							arity := c.Conjuncts(
								active,
								"Unchanged arity",
								"Agreement of active alphabets")[0]
							extendList := c.Have(
								"Restriction to the original variables uses the arity of the current prefix",
								"«attached»(suc(k)) = "+
									"probe_attach(K, "+
									"    «attached»(k), "+
									"    «taps»(k), "+
									"    λx:(num → num). f(k, cone_assignment_pull(«attached»(k).arity, λi:num. i, x)))",
								Simp(Fwd(probe_lattice.ProbeListAttachDef), Rev(arity)),
								Refl())
							test := c.TermAs[ConeContext[A]]("«tapped»(k)")
							attached := c.TermAs[ConeContext[A]]("«attached»(k)")
							next := f.Apply(k)
							c.Show(
								"The tap preserves validity and its probe reproduces the data",
								extendTest.Rw(),
								extendList.Rw(),
								By(
									scalar,
									prefix,
									full,
									plane_sector.DepthSiteInPlane.At(h),
									cone_tap.ConeTapStructure.At(K, ν, test, next, c.TermAs[Fun[Nat, Real]]("depth_site(h)")),
									probe_lattice.ProbeAttachTapData.At(K, attached, test, X.Apply(k), I.Apply(k), next, h)))
						})
				}))
			a.Show(
				"Take the entire list",
				ByArith(prefixes.At(n)))
		}),
})}
