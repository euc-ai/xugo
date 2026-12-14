// quotient_degree_map.go — degreewise linear maps preserving the
// designated submodules induce maps on the quotient degrees.
// This construction uses only the module structures.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// A linear map preserving the submodules takes a coset into the
// corresponding target coset. Adding the target submodule fills it.
func quotientCosetImage(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:module_ops(A, B). " +
			"∀L:module_ops(A, C). " +
			"∀K:set(B). " +
			"∀J:set(C). " +
			"∀f:(B → C). " +
			"∀u:B.",
		Hypotheses: []string{
			"submodule(R, M, K)",
			"submodule(R, L, J)",
			"module_homomorphism(R, M, L, f)",
			"∀v:B. v ∈ K ⇒ f(v) ∈ J",
			"u ∈ M.carrier",
		},
		Conclusion: "set_mul(L.add, image(f, left_coset(M.add, u, K)), J) = left_coset(L.add, f(u), J)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			L *Expr[ModuleOps[A, C]],
			K *Expr[Set[B]],
			J *Expr[Set[C]],
			f *Arrow[B, C],
			u *Expr[B],
			given Fact,
		) {
			laws := a.Conjuncts(
				given,
				"the source submodule",
				"the target submodule",
				"linearity of f",
				"f carries K into J",
				"u is a vector of the source")
			a.Show(
				"the target submodule absorbs the image of the source coset",
				By(
					submodule.SubmoduleSubgroup.Read(laws[0]),
					submodule.SubmoduleSubgroup.Read(laws[1]),
					laws[3],
					laws[4],
					At(quotient_group.ImageLeftCosetMul.Read(module_homomorphism.HomGroup.Read(laws[2])), K, J, u),
					module_record.ModuleAdditiveGroupFields),
			)
		})
}

// A commuting square with the class projections makes its bottom
// map linear. The two degrees may differ, as for the coboundary.
func linearOnQuotientClasses(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀N:(num → set(B)). " +
			"∀Q':complex_ops(A, C). " +
			"∀N':(num → set(C)). " +
			"∀n m:num. " +
			"∀f:(B → C). " +
			"∀h:((num → set(B)) → num → set(C)).",
		Hypotheses: []string{
			"∀j:num. module_on(R, complex_module(Q, j))",
			"∀j:num. submodule(R, complex_module(Q, j), N(j))",
			"∀j:num. module_on(R, complex_module(Q', j))",
			"∀j:num. submodule(R, complex_module(Q', j), N'(j))",
			"module_homomorphism(R, complex_module(Q, n), complex_module(Q', m), f)",
			"∀u:B. " +
				"    u ∈ Q.terms(n) ⇒ " +
				"    h(quotient_complex_class(Q, N, n, u)) = quotient_complex_class(Q', N', m, f(u))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    «paddedDegree»(n), " +
			"    complex_module(quotient_complex(Q', N'), m), " +
			"    h)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			Q *Expr[ComplexOps[A, B]],
			N *Arrow[Nat, Set[B]],
			QPrime *Expr[ComplexOps[A, C]],
			NPrime *Arrow[Nat, Set[C]],
			n, m *Expr[Nat],
			f *Arrow[B, C],
			h *Arrow[Fun[Nat, Set[B]], Fun[Nat, Set[C]]],
			degrees, submodules, degreesPrime, submodulesPrime, linear, square Fact,
		) {
			sourceLaws := a.Conjuncts(
				GroupPremises(degrees, submodules, QuotientDegreeProjection.At(R, Q, N, n)),
				"the source projection is linear",
				"the source projection is onto",
				"its kernel is N(n)")
			targetLaws := a.Conjuncts(
				GroupPremises(degreesPrime, submodulesPrime, QuotientDegreeProjection.At(R, QPrime, NPrime, m)),
				"the target projection is linear",
				"the target projection is onto",
				"its kernel is N'(m)")
			composite := a.Have(
				"the original map followed by the target projection is linear",
				"module_homomorphism(R, "+
					"    complex_module(Q, n), "+
					"    complex_module(quotient_complex(Q', N'), m), "+
					"    quotient_complex_class(Q', N', m) ∘ f)",
				By(
					linear,
					targetLaws[0],
					module_homomorphism.HomCompose.At(
						R,
						a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
						a.TermAs[ModuleOps[A, C]]("complex_module(Q', m)"),
						a.TermAs[ModuleOps[A, Fun2[Nat, C, Bool]]]("complex_module(quotient_complex(Q', N'), m)"),
						f,
						a.TermAs[Fun3[C, Nat, C, Bool]]("quotient_complex_class(Q', N', m)"))),
			)
			factorization := a.Have(
				"the projected map factors through the source projection",
				Statement{
					Binders: "∀u:B.",
					Hypotheses: []string{
						"u ∈ complex_module(Q, n).carrier",
					},
					Conclusion: "h(quotient_complex_class(Q, N, n, u)) = (quotient_complex_class(Q', N', m) ∘ f)(u)",
				},
				By(square, functions.ComposeApply, chain_complex.ComplexModuleDef),
			)
			a.Show(
				"linearity descends through the surjective projection",
				By(
					sourceLaws[0],
					composite,
					sourceLaws[1],
					factorization,
					module_homomorphism.HomDescends.At(
						R,
						a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
						a.TermAs[ModuleOps[A, Fun2[Nat, B, Bool]]]("«paddedDegree»(n)"),
						a.TermAs[ModuleOps[A, Fun2[Nat, C, Bool]]]("complex_module(quotient_complex(Q', N'), m)"),
						a.TermAs[Fun3[B, Nat, B, Bool]]("quotient_complex_class(Q, N, n)"),
						a.TermAs[Fun3[B, Nat, C, Bool]]("quotient_complex_class(Q', N', m) ∘ f"),
						h),
					chain_complex.ComplexModuleDef),
			)
		})
}

// QuotientDegreeMap — a degreewise linear map g carrying the submodules
// N(j) into N'(j) induces a linear map of each quotient degree, taking
// the class of u to the class of g(n, u). The class formula follows
// coordinate by coordinate. Linearity descends along the source projection.
var QuotientDegreeMap = quotientDegreeMapThm{family.Add(registry.ProofEntry{
	Name: "QuotientDegreeMap",
	Key:  "prop_3896b15b6fa09581",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:complex_ops(A, B). " +
			"∀N:(num → set(B)). " +
			"∀Q':complex_ops(A, C). " +
			"∀N':(num → set(C)). " +
			"∀g:(num → B → C). " +
			"∀n:num.",
		Hypotheses: []string{
			"∀j:num. submodule(R, complex_module(Q, j), N(j))",
			"∀j:num. submodule(R, complex_module(Q', j), N'(j))",
			"∀m:num. module_homomorphism(R, complex_module(Q, m), complex_module(Q', m), g(m))",
			"∀m:num. ∀u:B. u ∈ N(m) ⇒ g(m, u) ∈ N'(m)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    «paddedDegree»(n), " +
			"    complex_module(quotient_complex(Q', N'), n), " +
			"    quotient_complex_map(Q', N', g, n)) ∧ " +
			"(∀u:B. " +
			"    u ∈ Q.terms(n) ⇒ " +
			"    quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
			"    quotient_complex_class(Q', N', n, g(n, u)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			mapCoset := quotientCosetImage(ctx)
			mapPadding := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀M:module_ops(A, B). " +
					"∀L:module_ops(A, C). " +
					"∀K:set(B). " +
					"∀J:set(C). " +
					"∀f:(B → C).",
				Hypotheses: []string{
					"submodule(R, M, K)",
					"submodule(R, L, J)",
					"module_homomorphism(R, M, L, f)",
					"∀v:B. v ∈ K ⇒ f(v) ∈ J",
				},
				Conclusion: "set_mul(L.add, image(f, K), J) = J",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					M *Expr[ModuleOps[A, B]],
					L *Expr[ModuleOps[A, C]],
					K *Expr[Set[B]],
					J *Expr[Set[C]],
					f *Arrow[B, C],
					given Fact,
				) {
					laws := a.Conjuncts(
						given,
						"the source submodule",
						"the target submodule",
						"linearity of f",
						"f carries K into J")
					sourceZeroCoset := a.Have(
						"the source submodule is the coset of its zero",
						"left_coset(M.add, M.zero, K) = K",
						By(
							module_homomorphism.HomSource.Read(laws[2]),
							submodule.SubmoduleSubset.Read(laws[0]),
							submodule.QuotientZeroCoset.At(R, M, K),
							submodule.QuotientModuleDef.At(M, K),
							module_record.ModZeroDef),
					)
					targetZeroCoset := a.Have(
						"the target submodule is the coset of its zero",
						"left_coset(L.add, L.zero, J) = J",
						By(
							module_homomorphism.HomTarget.Read(laws[2]),
							submodule.SubmoduleSubset.Read(laws[1]),
							submodule.QuotientZeroCoset.At(R, L, J),
							submodule.QuotientModuleDef.At(L, J),
							module_record.ModZeroDef),
					)
					sourceZero := a.Have(
						"the source zero is in its module",
						"M.zero ∈ M.carrier",
						BySets(submodule.SubmoduleZero.Read(laws[0]), submodule.SubmoduleSubset.Read(laws[0])),
					)
					imageCoset := a.Have(
						"widening the image of the zero coset gives the coset of the image of zero",
						"set_mul(L.add, image(f, left_coset(M.add, M.zero, K)), J) = left_coset(L.add, f(M.zero), J)",
						By(
							laws[3],
							sourceZero,
							laws[0],
							laws[1],
							laws[2],
							At(
								ctx.AtTypeVars(mapCoset, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
								R,
								M,
								L,
								K,
								J,
								f,
								a.TermAs[B]("M.zero"))),
					)
					a.Show(
						"linearity sends zero to zero so the target coset is its submodule",
						By(
							Normalized,
							module_homomorphism.HomZero.Read(laws[2]),
							sourceZeroCoset,
							targetZeroCoset,
							imageCoset),
					)
				})
			inducedClass := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). " +
					"∀Q:complex_ops(A, B). " +
					"∀N:(num → set(B)). " +
					"∀Q':complex_ops(A, C). " +
					"∀N':(num → set(C)). " +
					"∀g:(num → B → C). " +
					"∀n:num. " +
					"∀u:B.",
				Hypotheses: []string{
					"∀j:num. submodule(R, complex_module(Q, j), N(j))",
					"∀j:num. submodule(R, complex_module(Q', j), N'(j))",
					"∀j:num. module_homomorphism(R, complex_module(Q, j), complex_module(Q', j), g(j))",
					"∀j:num. ∀v:B. v ∈ N(j) ⇒ g(j, v) ∈ N'(j)",
					"u ∈ Q.terms(n)",
				},
				Conclusion: "quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
					"quotient_complex_class(Q', N', n, g(n, u))",
			}, func(a *Argument, R *Expr[RingOps[A]], Q *Expr[ComplexOps[A, B]], N *Arrow[Nat, Set[B]],
				QPrime *Expr[ComplexOps[A, C]], NPrime *Arrow[Nat, Set[C]], g *Arrow2[Nat, B, C],
				n *Expr[Nat], u *Expr[B], sub, subPrime, linear, preserves, in Fact) {
				a.Do(Funext())
				m := a.FixAs[Nat]("m")
				a.FixAs[C]("v")
				a.Cases(a.Term("m = n"))
				a.When(
					"at n the image coset is the coset of g(n, u)",
					func(b *Argument, atDegree Fact) {
						b.Show(
							"widen the image by the target submodule",
							Simp(Fwd(atDegree), Fwd(QuotientComplexMapDef), Fwd(QuotientComplexClassDef)),
							By(
								preserves.At(n),
								linear.At(n),
								sub.At(n),
								subPrime.At(n),
								in,
								At(ctx.AtTypeVars(mapCoset, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
									R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
									b.TermAs[ModuleOps[A, C]]("complex_module(Q', n)"),
									b.TermAs[Set[B]]("N(n)"), b.TermAs[Set[C]]("N'(n)"),
									b.TermAs[Fun[B, C]]("g(n)"), u),
								chain_complex.ComplexModuleDef))
					})
				a.Otherwise(
					"away from n the zero padding maps to zero padding",
					func(b *Argument, awayFromDegree Fact) {
						b.Show(
							"the image of N(m) is absorbed by N'(m)",
							Simp(Fwd(awayFromDegree), Fwd(QuotientComplexMapDef), Fwd(QuotientComplexClassDef)),
							By(
								preserves.At(m),
								linear.At(m),
								sub.At(m),
								subPrime.At(m),
								At(ctx.AtTypeVars(mapPadding, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
									R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, m)"),
									b.TermAs[ModuleOps[A, C]]("complex_module(Q', m)"),
									b.TermAs[Set[B]]("N(m)"), b.TermAs[Set[C]]("N'(m)"),
									b.TermAs[Fun[B, C]]("g(m)")),
								chain_complex.ComplexModuleDef))
					})
			})
			linearOnClasses := linearOnQuotientClasses(ctx)
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				Q *Expr[ComplexOps[A, B]],
				N *Expr[Fun2[Nat, B, Bool]],
				QPrime *Expr[ComplexOps[A, C]],
				NPrime *Expr[Fun2[Nat, C, Bool]],
				g *Expr[Fun2[Nat, B, C]],
				n *Expr[Nat],
				sub, subPrime, linear, keeps Fact,
			) {
				degrees := a.Have(
					"the source degrees are modules",
					"∀j:num. module_on(R, complex_module(Q, j))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"the source of the linear map in degree j",
							By(module_homomorphism.HomSource.Read(b.Simplified(linear.At(j)))))
					}))
				degreesPrime := a.Have(
					"the target degrees are modules",
					"∀j:num. module_on(R, complex_module(Q', j))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"the target of the linear map in degree j",
							By(module_homomorphism.HomTarget.Read(b.Simplified(linear.At(j)))))
					}))
				onClasses := a.Have(
					"the induced map takes the class of u to the class of its image",
					Statement{
						Binders:    "∀u:B.",
						Hypotheses: []string{"u ∈ Q.terms(n)"},
						Conclusion: "quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
							"quotient_complex_class(Q', N', n, g(n, u))",
					},
					By(
						sub,
						subPrime,
						linear,
						keeps,
						At(
							ctx.AtTypeVars(inducedClass, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
							R,
							Q,
							N,
							QPrime,
							NPrime,
							g,
							n)))
				a.Show(
					"the linear map on quotient degrees and its values on classes",
					SplitConj(
						Case(
							"linearity descends along the class projections",
							By(
								degrees,
								sub,
								degreesPrime,
								subPrime,
								linear.At(n),
								onClasses,
								At(
									ctx.AtTypeVars(
										linearOnClasses, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[C]()),
									R, Q, N, QPrime, NPrime, n, n,
									a.TermAs[Fun[B, C]]("g(n)"),
									a.TermAs[Fun[Fun[Nat, Set[B]], Fun[Nat, Set[C]]]]("quotient_complex_map(Q', N', g, n)")))),
						Case(
							"the class formula",
							By(onClasses))))
			})
		}),
})}
