package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitTemperedCarry keeps a common depth in an extension.
// The argument pulls back along the variable map, and the same tap
// supplies the pulled value.
var ProbeLimitTemperedCarry = probeLimitTemperedCarryThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTemperedCarry",
	Key:  "prop_8e1b0f485c3c79c5",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:prod(real, real). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C, E, u)",
			"probe_limit_tempered(U, K, ν, p, C, X, I, f)",
		},
		Conclusion: "probe_limit_tempered(U, K, ν, p, E, X, I, probe_limit_carry(C, u, f))",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			u *Arrow2[D, Nat, Nat],
			X *Arrow[D, GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			system, extension, tempered Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(tempered, ProbeLimitTemperedDef),
				"The sector has positive length",
				"The groups are finite abelian on a large set",
				"The value is an argument of the specified type",
				"A tap supplies it at some depth")
			context := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"U is an ultrafilter",
				"The system has an unbounded scale",
				"The functionals are valid on a large set")
			a.Show(
				"The same sector and tap suffice in the extension",
				Simp(Fwd(ProbeLimitTemperedDef)),
				SplitConj(
					Case(
						"The argument pulls back without changing its type",
						By(data[0], data[1], context[0], data[2], extension, probe_limit.ProbeLimitArgumentCarry)),
					Case(
						"Keep the depth of the supplying tap",
						Derive(func(b *Argument) {
							h, supply := b.UnpackAs[Real](data[3])
							b.Take(h)
							b.Show(
								"Supply persists along the extension",
								By(system, extension, supply, probe_limit.ProbeLimitSupplyExtension))
						}))))
		}),
})}

// TermRealizationCarry — precomposing inputs and values with assignment
// pullback realizes the same term in an extension. The pointwise equations
// pull back together and every gate keeps its fragment at every depth.
var TermRealizationCarry = termRealizationCarryThm{family.Add(registry.ProofEntry{
	Name: "TermRealizationCarry",
	Key:  "prop_3a49b7f1e8e5b42c",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀u:(D → num → num). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀t:gate_term(D).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_extension(U, K, ν, C, E, u)",
			"term_realized(U, K, ν, p, C, Z, S, l, r, t)",
		},
		Conclusion: "term_realized(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    E, " +
			"    Z, " +
			"    S, " +
			"    λm:num. probe_limit_carry(C, u, l(m)), " +
			"    λq:gate_term(D). probe_limit_carry(C, u, r(q)), " +
			"    t)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			carryFragment := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C E:(D → cone_context(A)). " +
					"∀u:(D → num → num). " +
					"∀X:(D → group_ops(num)). " +
					"∀I J:prod(real, real). " +
					"∀f y:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_extension(U, K, ν, C, E, u)",
					"probe_limit_fragment(U, K, ν, p, C, X, I, J, f, y)",
				},
				Conclusion: "probe_limit_fragment(U, " +
					"    K, " +
					"    ν, " +
					"    p, " +
					"    E, " +
					"    X, " +
					"    I, " +
					"    J, " +
					"    probe_limit_carry(C, u, f), " +
					"    probe_limit_carry(C, u, y))",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					u *Arrow2[D, Nat, Nat],
					X *Arrow[D, GroupOps[Nat]],
					I, J *Expr[Prod[Real, Real]],
					f, y *Arrow2[D, Fun[Nat, Nat], Nat],
					system, extension, fragment Fact,
				) {
					parts := a.Conjuncts(
						a.Unfolded(fragment, ProbeLimitFragmentDef),
						"The fragment is tempered on its own sector",
						"It agrees with the value across that sector")
					a.Show(
						"Pull back the fragment together with the value",
						Simp(Fwd(ProbeLimitFragmentDef)),
						SplitConj(
							Case(
								"The fragment stays tempered",
								By(parts[0], system, extension, ProbeLimitTemperedCarry)),
							Case(
								"At each depth keep the same floor and probe",
								Derive(func(b *Argument) {
									b.Do(Simp(Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef)))
									h := b.FixAs[Real]("h")
									tests := b.Simplified(parts[1], Fwd(ProbeLimitAgreeAcrossDef), Fwd(ProbeLimitCongruentAcrossDef))
									floor, M, witness := b.Unpack2As[Real, Fun[D, ConeProbe[A]]](tests.At(h), "c", "M")
									b.Take(floor)
									b.Take(M)
									quotient := b.Have(
										"Pullback commutes with the pointwise quotient",
										"probe_limit_quotient(X, probe_limit_carry(C, u, f), probe_limit_carry(C, u, y)) = "+
											"probe_limit_carry(C, u, probe_limit_quotient(X, f, y))",
										Simp(Fwd(ProbeLimitQuotientDef), Fwd(probe_limit.ProbeLimitCarryDef)),
										Basic())
									b.Show(
										"The same probe supplies the quotient in the extension",
										Simp(Fwd(quotient)),
										By(witness, system, extension, probe_limit.ProbeLimitSupplyExtension))
								}))))
				})
			carryEquation := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀C E:(D → cone_context(A)). " +
					"∀u:(D → num → num). " +
					"∀f g:(D → (num → num) → num).",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"probe_limit_extension(U, K, ν, C, E, u)",
					"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ f(i, x) = g(i, x)} ∈ U",
				},
				Conclusion: "{i:D | " +
					"    ∀x:(num → num). " +
					"        x ∈ cone_assignments(E(i)) ⇒ " +
					"        probe_limit_carry(C, u, f, i, x) = probe_limit_carry(C, u, g, i, x)} ∈ " +
					"U",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					u *Arrow2[D, Nat, Nat],
					f, g *Arrow2[D, Fun[Nat, Nat], Nat],
					system, extension, equation Fact,
				) {
					context := a.Conjuncts(
						a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
						"U is an ultrafilter",
						"The system has an unbounded scale",
						"The functionals are valid on a large set")
					valid := a.Have(
						"Where the extension and the equation hold, each new assignment pulls back to an old one",
						"{i:D | cone_extension(K(i), ν(i), C(i), E(i), u(i))} ∩ "+
							"{i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ f(i, x) = g(i, x)} ⊆ "+
							"{i:D | "+
							"    ∀x:(num → num). "+
							"        x ∈ cone_assignments(E(i)) ⇒ "+
							"        probe_limit_carry(C, u, f, i, x) = probe_limit_carry(C, u, g, i, x)}",
						Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
						BySets(cone_context.ConeExtensionPull))
					a.Show(
						"The equation holds on a large set of indices in the extension",
						By(
							equation,
							a.Unfolded(extension, probe_limit.ProbeLimitExtensionDef),
							valid,
							a.Unfolded(context[0], ultrafilter.UltraOnDef)))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C, E *Arrow[D, ConeContext[A]],
					u *Arrow2[D, Nat, Nat],
					Z *Arrow2[Nat, D, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
				) {
					a.Show(
						"Induct on the term",
						ByInduction(GateTermData.Induct,
							Case(
								"At an input carry both its tap and its equation",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("m")
									b.Do(Simp(Fwd(TermRealizedDef)))
									data := b.Conjuncts(
										b.Assume(),
										"The system is valid",
										"E extends C",
										"The input is tempered",
										"The leaf reads this input")
									b.Show(
										"The leaf reads the carried input",
										SplitConj(
											Case(
												"The input stays tempered",
												By(data[0], data[1], data[2], ProbeLimitTemperedCarry)),
											Case(
												"The two readings still agree",
												By(data[3], data[0], data[1], carryEquation))))
								})),
							Case(
								"A map acts on the value at the pulled back assignment",
								Derive(func(b *Argument) {
									b.FixAs[Fun2[D, Nat, Nat]]("α")
									b.FixAs[Fun[D, GroupOps[Nat]]]("X")
									b.FixAs[Prod[Real, Real]]("I")
									b.FixAs[GateTerm[D]]("v")
									child := b.Assume()
									b.Do(Simp(Fwd(TermRealizedDef)))
									data := b.Conjuncts(
										b.Assume(),
										"The system is valid",
										"E extends C",
										"The subterm is realized",
										"The map gives the output")
									commute := b.Have(
										"Pullback commutes with applying the map",
										"∀i:D. ∀x:(num → num). "+
											"    α(i, probe_limit_carry(C, u, r(v), i, x)) = "+
											"    probe_limit_carry(C, u, λj:D. λz:(num → num). α(j, r(v, j, z)), i, x)",
										Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
										Basic())
									b.Show(
										"The same map gives the new output",
										SplitConj(
											Case(
												"Carry the subterm by induction",
												By(child, data[0], data[1], data[2])),
											Case(
												"Carry the map equation",
												Simp(Fwd(commute)),
												By(data[3], data[0], data[1], carryEquation))))
								})),
							Case(
								"The product in the common group is pointwise",
								Derive(func(b *Argument) {
									b.FixAs[GateTerm[D]]("v")
									b.FixAs[GateTerm[D]]("w")
									first, second := b.Assume(), b.Assume()
									b.Do(Simp(Fwd(TermRealizedDef)))
									data := b.Conjuncts(
										b.Assume(),
										"The system is valid",
										"E extends C",
										"The first summand is realized",
										"The second summand is realized",
										"The output is the product")
									commute := b.Have(
										"Pullback commutes with the group operation",
										"∀i:D. ∀x:(num → num). "+
											"    term_group(Z, v, i).mul(probe_limit_carry(C, u, r(v), i, x), "+
											"        probe_limit_carry(C, u, r(w), i, x)) = "+
											"    probe_limit_carry(C, "+
											"        u, "+
											"        λj:D. λz:(num → num). term_group(Z, v, j).mul(r(v, j, z), r(w, j, z)), "+
											"        i, "+
											"        x)",
										Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
										Basic())
									b.Show(
										"The product realizes the sum",
										SplitConj(
											Case(
												"Carry both summands by induction",
												By(first, second, data[0], data[1], data[2], data[3])),
											Case(
												"Carry the product equation",
												Simp(Fwd(commute)),
												By(data[4], data[0], data[1], carryEquation))))
								})),
							Case(
								"At a gate carry the fragment of the raw product",
								Derive(func(b *Argument) {
									b.FixAs[Fun3[D, Nat, Nat, Nat]]("β")
									b.FixAs[Fun[D, GroupOps[Nat]]]("X")
									b.FixAs[Prod[Real, Real]]("J")
									b.FixAs[GateTerm[D]]("v")
									b.FixAs[GateTerm[D]]("w")
									first, second := b.Assume(), b.Assume()
									b.Do(Simp(Fwd(TermRealizedDef)))
									data := b.Conjuncts(
										b.Assume(),
										"The system is valid",
										"E extends C",
										"The first input is realized",
										"The second input is realized",
										"The output is a fragment")
									commute := b.Have(
										"Pullback commutes with the raw gate operation",
										"(λi:D. λx:(num → num). "+
											"    β(i, probe_limit_carry(C, u, r(v), i, x), probe_limit_carry(C, u, r(w), i, x))) = "+
											"probe_limit_carry(C, u, λj:D. λz:(num → num). β(j, r(v, j, z), r(w, j, z)))",
										Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
										Basic())
									b.Show(
										"The gate retains its output sector and its fragment",
										SplitConj(
											Case(
												"Carry both inputs by induction",
												By(first, second, data[0], data[1], data[2], data[3])),
											Case(
												"The fragment belongs to the product of the carried inputs",
												Simp(Fwd(commute)),
												By(data[0], data[1], data[4], carryFragment))))
								}))))
				})
		}),
})}
