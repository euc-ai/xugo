package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeListBaseChange — pulling a list of readings along an identity
// extension of the same arity, legs and sites preserves its cost when
// the bodies restrict to each other through truncations. Each prefix
// preserves both restrictions, so the initial and final values agree
// across the two contexts.
var ProbeListBaseChange = probeListBaseChangeThm{family.Add(registry.ProofEntry{
	Name: "ProbeListBaseChange",
	Key:  "prop_29d27f6d7c3bce1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"D.arity = C.arity",
			"D.legs = C.legs",
			"D.site = C.site",
			"cone_extension(K, ν, C, D, «id»)",
			"∃S:set(num → real). " +
				"    finite(S) ∧ " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        cone_assignments(C), " +
				"        λx:(num → num). D.body(x), " +
				"        D.site, " +
				"        λx:(num → num). C.body(x), " +
				"        C.site)",
			"∃T:set(num → real). " +
				"    finite(T) ∧ " +
				"    T ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T, " +
				"        cone_assignments(D), " +
				"        λx:(num → num). C.body(x), " +
				"        C.site, " +
				"        λx:(num → num). D.body(x), " +
				"        D.site)",
			"∀j:num. j < k ⇒ probe_on(K, ν, X(j), I(j), F(j)) ∧ probe_argument(C, X(j), I(j), f(j))",
		},
		Conclusion: "probe_list_cost(K, p, C, F, f, k) = probe_list_cost(K, p, D, F, «lift», k)",
		Abbrev: Abbrev{
			{Name: "id", Text: "λi:num. i"},
			{Name: "lift", Text: "λj:num. λx:(num → num). f(j, cone_assignment_pull(C.arity, «id», x))"},
			{Name: "source", Text: "λn:num. probe_list_attach(K, C, F, f, n)"},
			{Name: "target", Text: "λn:num. probe_list_attach(K, D, F, «lift», n)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D *Expr[ConeContext[A]],
			F *Arrow[Nat, ConeProbe[A]],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X *Arrow[Nat, GroupOps[Nat]],
			I *Arrow[Nat, Prod[Real, Real]],
			k *Expr[Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			arity, legs, sites, extension, toD, toC, valid Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			field := ultrametric_log_abs.LogAbsField.Read(valuation)
			context := cone_context.ConeExtensionSource.Read(extension)
			parallel := a.Have(
				"Each prefix preserves the identity extension and both restrictions",
				Statement{
					Binders: "∀n:num.",
					Hypotheses: []string{
						"n ≤ k",
					},
					Conclusion: "«target»(n).arity = «source»(n).arity ∧ " +
						"«target»(n).legs = «source»(n).legs ∧ " +
						"«target»(n).site = «source»(n).site ∧ " +
						"cone_extension(K, ν, «source»(n), «target»(n), «id») ∧ " +
						"(∃S:set(num → real). " +
						"    finite(S) ∧ " +
						"    S ⊆ vec_plane ∧ " +
						"    truncation_restriction(K, " +
						"        ν, " +
						"        S, " +
						"        cone_assignments(«source»(n)), " +
						"        λx:(num → num). «target»(n).body(x), " +
						"        «target»(n).site, " +
						"        λx:(num → num). «source»(n).body(x), " +
						"        «source»(n).site)) ∧ " +
						"(∃T:set(num → real). " +
						"    finite(T) ∧ " +
						"    T ⊆ vec_plane ∧ " +
						"    truncation_restriction(K, " +
						"        ν, " +
						"        T, " +
						"        cone_assignments(«target»(n)), " +
						"        λx:(num → num). «source»(n).body(x), " +
						"        «source»(n).site, " +
						"        λx:(num → num). «target»(n).body(x), " +
						"        «target»(n).site))",
				},
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Induct(n)
					b.Base(
						"The empty prefix leaves the two contexts unchanged",
						Simp(Fwd(ProbeListAttachDef)),
						By(toD, toC, sites, arity, legs, extension))
					b.Step(
						"Attach the next probe with the same argument on both sides",
						func(c *Argument, previous Fact) {
							within := c.Assume()
							bounds := c.Have(
								"The prefix and the next reading lie in the list",
								"n ≤ k ∧ n < k",
								ByArith(within))
							earlier := c.Have(
								"All readings in the prefix are valid over C",
								"∀j:num. j < n ⇒ probe_on(K, ν, X(j), I(j), F(j)) ∧ probe_argument(C, X(j), I(j), f(j))",
								By(valid, bounds, nat_order.LessThanTrans))
							prefix := c.Have(
								"The prefix extends C even when it is empty",
								"cone_extension(K, ν, C, «source»(n), «id»)",
								By(
									earlier,
									valuation,
									field,
									context,
									ProbeListExtension.At(K, ν, C, F, f, X, I, n),
									cone_context.ConeExtensionSelf.At(K, ν, C)))
							left := c.TermAs[ConeContext[A]]("«source»(n)")
							right := c.TermAs[ConeContext[A]]("«target»(n)")
							id := c.TermAs[Fun[Nat, Nat]]("«id»")
							next := c.Have(
								"The next argument reads the original variables of the prefix",
								"probe_on(K, ν, X(n), I(n), F(n)) ∧ probe_argument(«source»(n), X(n), I(n), «lift»(n))",
								By(
									bounds,
									valid.At(n),
									prefix,
									cone_probe.ProbeArgumentExtension.At(
										K, ν, C, left, id, X.Apply(n), I.Apply(n), c.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(n)"))))
							cut := c.Have(
								"Restricting first to D retains exactly the coordinates read from C",
								"∀x:(num → num). "+
									"    cone_assignment_pull(C.arity, «id», cone_assignment_pull(D.arity, «id», x)) = "+
									"    cone_assignment_pull(C.arity, «id», x)",
								arity.Rw(),
								Simp(Fwd(cone_context.ConeAssignmentPullDef)),
								Basic())
							c.Show(
								"The two attachments therefore preserve the comparison",
								Simp(Fwd(ProbeListAttachDef), Fwd(cut)),
								By(
									valuation,
									bounds,
									previous,
									next,
									ProbeAttachParallel.At(
										K,
										ν,
										left,
										right,
										X.Apply(n),
										I.Apply(n),
										F.Apply(n),
										c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«lift»(n)"))))
						})
				}))
			attached := a.Have(
				"The two completed lists have equal cone values",
				"cone_value(K, p, «source»(k)) = cone_value(K, p, «target»(k))",
				By(
					functional,
					parallel.At(k),
					nat_order.LessEqRefl,
					ProbeBaseValue.At(
						K, ν, p, a.TermAs[ConeContext[A]]("«source»(k)"), a.TermAs[ConeContext[A]]("«target»(k)"))))
			initial := a.Have(
				"The initial cone values also agree",
				"cone_value(K, p, C) = cone_value(K, p, D)",
				By(functional, arity, extension, toD, toC, ProbeBaseValue.At(K, ν, p, C, D)))
			a.Show(
				"Subtract the initial values and the common seed sum",
				Simp(Fwd(ProbeListCostDef), Fwd(initial), Fwd(attached)),
				Refl())
		}),
})}
