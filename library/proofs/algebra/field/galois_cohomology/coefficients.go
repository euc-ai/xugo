// coefficients.go — Galois cochains along homomorphisms of coefficients. A
// homomorphism of modules of the Galois group of the separable closure carries
// cochains seen at a finite level to cochains seen at the same level, so it
// induces a map of Galois cochain complexes (GaloisCoefficientCochainMap). A
// short exact sequence of modules whose middle term is discrete gives a short
// exact sequence of Galois cochain complexes (GaloisCochainsShortExact): a
// cochain seen at a level takes finitely many values, finitely many members of
// a discrete module are fixed above one level, so the values of a cochain lift
// to values fixed above one level. In degree zero the cohomology is the part of
// the module the whole group fixes (GaloisCohomologyZero).

package galois_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/inflation_restriction"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// galoisCochainsAlongHom — a homomorphism of modules of the Galois group
// carries a cochain seen at a finite level L to a cochain seen at L.
var galoisCochainsAlongHom = galoisCochainsAlongHomThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainsAlongHom",
	Key:  "prop_739f8bf284cc572d",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀P:module_ops(C, D). " +
			"∀act:(permutation(A) → B → B). " +
			"∀α:(permutation(A) → D → D). " +
			"∀f:(B → D). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, «G», N, act, P, α, f)",
			"c ∈ galois_cochains(M, K, N, act, n)",
		},
		Conclusion: "(λt:(num → permutation(A)). f(c(t))) ∈ galois_cochains(M, K, P, α, n)",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "group_tuples(«G», n)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		P *Expr[ModuleOps[C, D]],
		act *Arrow2[Permutation[A], B, B],
		α *Arrow2[Permutation[A], D, D],
		f *Arrow[B, D],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, Permutation[A]], B],
		equivariant, cochain Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		parts := a.Conjuncts(
			a.Unfolded(equivariant, group_module.GroupModuleHomomorphismDef),
			"N is a module of the group",
			"P is a module of the group",
			"f is linear",
			"f commutes with the actions")
		data := a.Conjuncts(
			a.Unfolded(cochain, GaloisCochainsDef),
			"c is a cochain with values in N",
			"c is seen at a finite level")
		L, level := a.UnpackAs[Set[A]](data[1], "L")
		levelParts := a.Conjuncts(
			level,
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"c is seen at L")
		seen := a.Conjuncts(
			a.Unfolded(levelParts[3], SeenAtLevelDef),
			"c reads only the restrictions to L",
			"the values of c are fixed above L")
		supported := a.Conjuncts(
			a.Have(
				"c takes its values in N and vanishes off the tuples",
				"(∀t:(num → permutation(A)). c(t) ∈ N.carrier) ∧ "+
					"(∀t:(num → permutation(A)). t ∉ «tuples» ⇒ c(t) = N.zero)",
				BySets(a.Unfolded(data[0], function_module.FunModuleDef))),
			"the values lie in N",
			"the values off the tuples are zero")
		zero := a.Have(
			"f carries zero to zero",
			"f(N.zero) = P.zero",
			By(module_homomorphism.HomZero.Read(parts[2])))
		into := a.Have(
			"f ∘ c takes its values in P and vanishes off the tuples",
			"(λt:(num → permutation(A)). f(c(t))) ∈ fun_module(P.zero, P.carrier, «tuples»)",
			Simp(Fwd(function_module.FunModuleDef)),
			BySets(supported[0], supported[1], zero, module_homomorphism.HomIn.Read(parts[2])))
		fixed := a.Have(
			"the values of f ∘ c are fixed above L",
			Statement{
				Binders: "∀t:(num → permutation(A)). ∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ field_automorphisms(M, L, separable_closure(M, K))",
				},
				Conclusion: "α(p, f(c(t))) = f(c(t))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				p := b.FixAs[Permutation[A]]("p")
				in := b.Assume()
				member := b.Have(
					"an automorphism fixing L fixes K",
					"p ∈ «G».carrier",
					BySets(in, levelParts[1], field_automorphism.AutomorphismsAntitone.Read(M).At(K, L, S)))
				b.Show(
					"f carries the fixed value to a fixed value",
					By(member, supported[0].At(t), in, parts[3].At(p, c.Apply(t)), seen[1].At(t, p)))
			}))
		seenImage := a.Have(
			"f ∘ c is seen at L",
			"seen_at_level(M, K, L, α, n, λt:(num → permutation(A)). f(c(t)))",
			Simp(Fwd(SeenAtLevelDef)),
			By(seen[0], fixed))
		witness := a.Have(
			"L is a finite Galois level f ∘ c is seen at",
			"∃V:set(A). "+
				"    subfield(M, V) ∧ "+
				"    K ⊆ V ∧ "+
				"    galois_over(M, K, V) ∧ "+
				"    seen_at_level(M, K, V, α, n, λt:(num → permutation(A)). f(c(t)))",
			Derive(func(b *Argument) {
				b.Take(L)
				b.Show(
					"L is one",
					By(levelParts[0], levelParts[1], levelParts[2], seenImage))
			}))
		a.Show(
			"f ∘ c is a cochain seen at a finite level",
			Simp(Fwd(GaloisCochainsDef)),
			BySets(into, witness))
	}),
})}

// galoisCochainComplexFrame — the Galois cochain complex is the group cochain
// complex with its terms cut down to the cochains seen at a finite level.
var galoisCochainComplexFrame = galoisCochainComplexFrameThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainComplexFrame",
	Key:  "prop_4db86c74fbc189ce",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num.",
		Conclusion: "complex_module(«galois», n) = " +
			"restrict_module(complex_module(«cochains», n), galois_cochains(M, K, N, act, n)) ∧ " +
			"«galois».terms(n) = galois_cochains(M, K, N, act, n) ∧ " +
			"«galois».d = «cochains».d ∧ " +
			"«galois».zero = «cochains».zero",
		Abbrev: Abbrev{
			{Name: "galois", Text: "galois_cochain_complex(R, M, K, N, act)"},
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
		},
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
	) {
		a.Show(
			"the Galois complex keeps the operations and the coboundary of the group cochains",
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(GaloisCochainComplexDef),
				Fwd(chain_complex.ComplexAddDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(chain_complex.ComplexNegDef),
				Fwd(chain_complex.ComplexSmulDef),
				Fwd(chain_complex.ComplexTermsDef),
				Fwd(chain_complex.ComplexDifferentialDef)),
			Basic())
	}),
})}

// GaloisCoefficientCochainMap — A homomorphism of modules of the Galois group of the separable closure induces a map of Galois cochain complexes, composing each cochain with it.
var GaloisCoefficientCochainMap = galoisCoefficientCochainMapThm{family.Add(registry.ProofEntry{
	Name: "GaloisCoefficientCochainMap",
	Key:  "prop_ef10c100c86815d5",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀P:module_ops(C, D). " +
			"∀act:(permutation(A) → B → B). " +
			"∀α:(permutation(A) → D → D). " +
			"∀f:(B → D).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module_homomorphism(R, «G», N, act, P, α, f)",
		},
		Conclusion: "cochain_map(R, " +
			"    galois_cochain_complex(R, M, K, N, act), " +
			"    galois_cochain_complex(R, M, K, P, α), " +
			"    «compose»)",
		Abbrev: Abbrev{
			{Name: "sourceCochains", Text: "group_cochain_complex(R, «G», N, act)"},
			{Name: "targetCochains", Text: "group_cochain_complex(R, «G», P, α)"},
			{Name: "compose", Text: "λk:num. λc:((num → permutation(A)) → B). λt:(num → permutation(A)). " +
				"    f(c(t))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		P *Expr[ModuleOps[C, D]],
		act *Arrow2[Permutation[A], B, B],
		α *Arrow2[Permutation[A], D, D],
		f *Arrow[B, D],
		closed, subK, equivariant Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type SourceCochain = Fun[Tuple, B]
		type TargetCochain = Fun[Tuple, D]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		parts := a.Conjuncts(
			a.Unfolded(equivariant, group_module.GroupModuleHomomorphismDef),
			"N is a module of the group",
			"P is a module of the group",
			"f is linear",
			"f commutes with the actions")
		abstract := a.Have(
			"composing with f is a map of the group cochain complexes",
			"cochain_map(R, «sourceCochains», «targetCochains», «compose»)",
			By(equivariant, group_cohomology.GroupCoefficientCochainMap.At(R, G, N, act, P, α, f)))
		sourceFrame := At(galoisCochainComplexFrame, ambient, K, R, N, act)
		targetFrame := At(galoisCochainComplexFrame, ambient, K, R, P, α)
		a.Show(
			"the map of group cochains restricts to the cochains seen at a finite level",
			Simp(Fwd(cochain_complex.CochainMapDef)),
			SplitConjAll(
				Case(
					"in each degree the restricted map is linear",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						sourceTerms := b.TermAs[Set[SourceCochain]]("galois_cochains(M, K, N, act, n)")
						targetTerms := b.TermAs[Set[TargetCochain]]("galois_cochains(M, K, P, α, n)")
						X := b.TermAs[ModuleOps[C, SourceCochain]]("complex_module(«sourceCochains», n)")
						Y := b.TermAs[ModuleOps[C, TargetCochain]]("complex_module(«targetCochains», n)")
						mapn := b.TermAs[Fun[SourceCochain, TargetCochain]]("«compose»(n)")
						subSource := b.Have(
							"the source cochains seen at a finite level are a submodule",
							"submodule(R, complex_module(«sourceCochains», n), galois_cochains(M, K, N, act, n))",
							By(M, closed, subK, parts[0], At(galoisCochainsSubmodule, ambient, K, R, N, act).At(n)))
						subTarget := b.Have(
							"the target cochains seen at a finite level are a submodule",
							"submodule(R, complex_module(«targetCochains», n), galois_cochains(M, K, P, α, n))",
							By(M, closed, subK, parts[1], At(galoisCochainsSubmodule, ambient, K, R, P, α).At(n)))
						into := b.Have(
							"composing with f keeps the cochains seen at a finite level",
							Statement{
								Binders: "∀c:((num → permutation(A)) → B).",
								Hypotheses: []string{
									"c ∈ galois_cochains(M, K, N, act, n)",
								},
								Conclusion: "«compose»(n, c) ∈ galois_cochains(M, K, P, α, n)",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[SourceCochain]("c")
								c.Show(
									"f ∘ c is seen at the level of c",
									By(M, equivariant, c.Assume(), At(galoisCochainsAlongHom, ambient, K, R, N, P, act, α, f, n, x)))
							}))
						linear := b.Have(
							"composing with f is linear on the group cochains of degree n",
							"module_homomorphism(R, "+
								"    complex_module(«sourceCochains», n), "+
								"    complex_module(«targetCochains», n), "+
								"    «compose»(n))",
							By(At(cochain_complex.CochainMapHom.Read(abstract), n)))
						restricted := b.Have(
							"composing with f is linear between the two submodules",
							"module_homomorphism(R, "+
								"    restrict_module(complex_module(«sourceCochains», n), galois_cochains(M, K, N, act, n)), "+
								"    restrict_module(complex_module(«targetCochains», n), galois_cochains(M, K, P, α, n)), "+
								"    «compose»(n))",
							By(
								linear,
								subSource,
								subTarget,
								into,
								module_homomorphism.HomRestrict.At(R, X, Y, mapn, sourceTerms, targetTerms)))
						labels := []string{
							"the degree module is cut down",
							"the terms are the cochains seen at a finite level",
							"the coboundary is unchanged",
							"the zero is unchanged",
						}
						sourceParts := b.Conjuncts(
							sourceFrame.At(n),
							labels...)
						targetParts := b.Conjuncts(
							targetFrame.At(n),
							labels...)
						b.Show(
							"the degree modules are the two submodules",
							sourceParts[0].Rw(),
							targetParts[0].Rw(),
							By(restricted))
					})),
				Case(
					"the coboundaries commute with composing",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						c := b.FixAs[SourceCochain]("c")
						input := b.Assume()
						cochain := b.Have(
							"c is a group cochain of degree n",
							"c ∈ «sourceCochains».terms(n)",
							Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
							BySets(b.Conjuncts(
								b.Unfolded(input, GaloisCochainsDef),
								"c takes its values in N",
								"c is seen at a finite level")[0]))
						sourceValue := b.Have(
							"the Galois coboundary of c is its group coboundary",
							"galois_cochain_complex(R, M, K, N, act).d(n, c) = «sourceCochains».d(n, c)",
							Simp(Fwd(GaloisCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
							Basic())
						targetValue := b.Have(
							"the Galois coboundary of f ∘ c is its group coboundary",
							"galois_cochain_complex(R, M, K, P, α).d(n, «compose»(n, c)) = "+
								"«targetCochains».d(n, «compose»(n, c))",
							Simp(Fwd(GaloisCochainComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
							Basic())
						b.Show(
							"the square of the group cochain map",
							By(cochain, sourceValue, targetValue, At(cochain_complex.CochainMapSquare.Read(abstract), n, c)))
					}))))
	}),
})}

// galoisCochainsPreimage — along a one-to-one homomorphism of modules of the
// Galois group, a cochain seen at a finite level whose values are all images
// is the image of the cochain of preimages, seen at the same level.
var galoisCochainsPreimage = galoisCochainsPreimageThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainsPreimage",
	Key:  "prop_47c3deb19c069f23",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀P:module_ops(C, D). " +
			"∀act:(permutation(A) → B → B). " +
			"∀α:(permutation(A) → D → D). " +
			"∀f:(B → D). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → D).",
		Hypotheses: []string{
			"group_module_homomorphism(R, «G», N, act, P, α, f)",
			"injective_on(N.carrier, f)",
			"c ∈ galois_cochains(M, K, P, α, n)",
			"∀t:(num → permutation(A)). c(t) ∈ image(f, N.carrier)",
		},
		Conclusion: "«preimage» ∈ galois_cochains(M, K, N, act, n) ∧ " +
			"(λt:(num → permutation(A)). f(«preimage»(t))) = c",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "group_tuples(«G», n)"},
			{Name: "preimage", Text: "λt:(num → permutation(A)). inverse_on(N.carrier, f, c(t))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		P *Expr[ModuleOps[C, D]],
		act *Arrow2[Permutation[A], B, B],
		α *Arrow2[Permutation[A], D, D],
		f *Arrow[B, D],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, Permutation[A]], D],
		equivariant, injective, cochain, image Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		carrier := a.TermAs[Set[B]]("N.carrier")
		parts := a.Conjuncts(
			a.Unfolded(equivariant, group_module.GroupModuleHomomorphismDef),
			"N is a module of the group",
			"P is a module of the group",
			"f is linear",
			"f commutes with the actions")
		sourceAction := a.Have(
			"the group acts on N",
			"group_action(«G», N.carrier, act)",
			By(a.Unfolded(parts[0], group_module.GroupModuleDef)))
		data := a.Conjuncts(
			a.Unfolded(cochain, GaloisCochainsDef),
			"c is a cochain with values in P",
			"c is seen at a finite level")
		L, level := a.UnpackAs[Set[A]](data[1], "L")
		levelParts := a.Conjuncts(
			level,
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"c is seen at L")
		seen := a.Conjuncts(
			a.Unfolded(levelParts[3], SeenAtLevelDef),
			"c reads only the restrictions to L",
			"the values of c are fixed above L")
		values := a.Conjuncts(
			a.Have(
				"the preimages lie in N and map to the values of c",
				"(∀t:(num → permutation(A)). «preimage»(t) ∈ N.carrier) ∧ "+
					"(∀t:(num → permutation(A)). f(«preimage»(t)) = c(t))",
				SplitConjAll(
					Case(
						"each preimage lies in N",
						Derive(func(b *Argument) {
							t := b.FixAs[Tuple]("t")
							b.Show(
								"the inverse chooses a member of N",
								By(image.At(t), functions.InverseOnIn.At(carrier, f, c.Apply(t))))
						})),
					Case(
						"each preimage maps to its value",
						Derive(func(b *Argument) {
							t := b.FixAs[Tuple]("t")
							b.Show(
								"the inverse chooses a preimage",
								By(image.At(t), functions.InverseOnRight.At(carrier, f, c.Apply(t))))
						})))),
			"the preimages lie in N",
			"the preimages map to the values")
		zero := a.Have(
			"zero lies in N and f carries it to zero",
			"N.zero ∈ N.carrier ∧ f(N.zero) = P.zero",
			By(
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(parts[2]))),
				module_homomorphism.HomZero.Read(parts[2])))
		off := a.Have(
			"c vanishes off the tuples",
			"∀t:(num → permutation(A)). t ∉ «tuples» ⇒ c(t) = P.zero",
			BySets(a.Unfolded(data[0], function_module.FunModuleDef)))
		offPreimage := a.Have(
			"the cochain of preimages vanishes off the tuples",
			"∀t:(num → permutation(A)). t ∉ «tuples» ⇒ «preimage»(t) = N.zero",
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				notIn := b.Assume()
				b.Show(
					"the only preimage of zero is zero",
					injective.Simp(Fwd(functions.InjectiveOnDef)),
					By(notIn, values[0].At(t), values[1].At(t), off.At(t), zero, injective))
			}))
		supported := a.Have(
			"the cochain of preimages takes its values in N and vanishes off the tuples",
			"«preimage» ∈ fun_module(N.zero, N.carrier, «tuples»)",
			Simp(Fwd(function_module.FunModuleDef)),
			BySets(values[0], offPreimage))
		fixed := a.Have(
			"the preimages are fixed above L",
			Statement{
				Binders: "∀t:(num → permutation(A)). ∀p:permutation(A).",
				Hypotheses: []string{
					"p ∈ field_automorphisms(M, L, separable_closure(M, K))",
				},
				Conclusion: "act(p, «preimage»(t)) = «preimage»(t)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				p := b.FixAs[Permutation[A]]("p")
				in := b.Assume()
				member := b.Have(
					"an automorphism fixing L fixes K",
					"p ∈ «G».carrier",
					BySets(in, levelParts[1], field_automorphism.AutomorphismsAntitone.Read(M).At(K, L, S)))
				x := b.TermAs[B]("«preimage»(t)")
				kept := b.Have(
					"the action keeps N",
					"act(p, «preimage»(t)) ∈ N.carrier",
					By(member, values[0].At(t), At(group_action.ActIn.Read(sourceAction), p, x)))
				agrees := b.Have(
					"f carries the moved preimage to the value of c",
					"f(act(p, «preimage»(t))) = f(«preimage»(t))",
					By(member, in, values[0].At(t), values[1].At(t), parts[3].At(p, x), seen[1].At(t, p)))
				b.Show(
					"f is one-to-one",
					injective.Simp(Fwd(functions.InjectiveOnDef)),
					By(kept, agrees, values[0].At(t), injective))
			}))
		seenPreimage := a.Have(
			"the cochain of preimages is seen at L",
			"seen_at_level(M, K, L, act, n, «preimage»)",
			Simp(Fwd(SeenAtLevelDef)),
			By(seen[0], fixed))
		witness := a.Have(
			"L is a finite Galois level the cochain of preimages is seen at",
			"∃V:set(A). "+
				"    subfield(M, V) ∧ K ⊆ V ∧ galois_over(M, K, V) ∧ seen_at_level(M, K, V, act, n, «preimage»)",
			Derive(func(b *Argument) {
				b.Take(L)
				b.Show(
					"L is one",
					By(levelParts[0], levelParts[1], levelParts[2], seenPreimage))
			}))
		a.Show(
			"the cochain of preimages is seen at a finite level and maps to c",
			SplitConjAll(
				Case(
					"it is a cochain seen at a finite level",
					Simp(Fwd(GaloisCochainsDef)),
					BySets(supported, witness)),
				Case(
					"it maps to c at every tuple",
					Funext(),
					By(values[1]))))
	}),
})}

// galoisCochainsMiddleExact — a one-to-one homomorphism followed by one exact
// at its target, of modules of the Galois group, stays one-to-one and exact
// on the cochains seen at a finite level.
var galoisCochainsMiddleExact = galoisCochainsMiddleExactThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainsMiddleExact",
	Key:  "prop_51866ccea519699a",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀P:module_ops(C, D). " +
			"∀Q:module_ops(C, E). " +
			"∀α:(permutation(A) → B → B). " +
			"∀β:(permutation(A) → D → D). " +
			"∀γ:(permutation(A) → E → E). " +
			"∀i:(B → D). " +
			"∀p:(D → E). " +
			"∀n:num.",
		Hypotheses: []string{
			"group_module_homomorphism(R, «G», N, α, P, β, i)",
			"group_module_homomorphism(R, «G», P, β, Q, γ, p)",
			"injective_on(N.carrier, i)",
			"exact_at(Q.zero, N.carrier, P.carrier, i, p)",
		},
		Conclusion: "injective_on(«source», «iCochain») ∧ " +
			"exact_at(«zero», «source», «middle», «iCochain», «pCochain»)",
		Abbrev: Abbrev{
			{Name: "source", Text: "galois_cochains(M, K, N, α, n)"},
			{Name: "middle", Text: "galois_cochains(M, K, P, β, n)"},
			{Name: "iCochain", Text: "λc:((num → permutation(A)) → B). λt:(num → permutation(A)). i(c(t))"},
			{Name: "pCochain", Text: "λc:((num → permutation(A)) → D). λt:(num → permutation(A)). p(c(t))"},
			{Name: "zero", Text: "λt:(num → permutation(A)). Q.zero"},
			{Name: "kernel", Text: "group_kernel(«zero», «middle», «pCochain»)"},
			{Name: "image", Text: "image(«iCochain», «source»)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		P *Expr[ModuleOps[C, D]],
		Q *Expr[ModuleOps[C, E]],
		α *Arrow2[Permutation[A], B, B],
		β *Arrow2[Permutation[A], D, D],
		γ *Arrow2[Permutation[A], E, E],
		i *Arrow[B, D],
		p *Arrow[D, E],
		n *Expr[Nat],
		left, right, inj, exact Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type SourceCochain = Fun[Tuple, B]
		type MiddleCochain = Fun[Tuple, D]
		ambient := a.TermAs[FieldOps[A]]("M")
		inc := a.TermAs[Fun[SourceCochain, MiddleCochain]]("«iCochain»")
		S := a.TermAs[Set[SourceCochain]]("«source»")
		pointwise := a.Unfolded(exact, module_homomorphism.ExactAtDef)
		sourceValues := a.Have(
			"a source cochain takes its values in N",
			"∀c:((num → permutation(A)) → B). ∀t:(num → permutation(A)). c ∈ «source» ⇒ c(t) ∈ N.carrier",
			Derive(func(b *Argument) {
				b.FixAs[SourceCochain]("c")
				b.FixAs[Tuple]("t")
				cochain := b.Conjuncts(
					b.Unfolded(b.Assume(), GaloisCochainsDef),
					"c takes its values in N",
					"c is seen at a finite level")[0]
				b.Show(
					"the values lie in N",
					BySets(b.Unfolded(cochain, function_module.FunModuleDef)))
			}))
		middleValues := a.Have(
			"a middle cochain takes its values in P",
			"∀c:((num → permutation(A)) → D). ∀t:(num → permutation(A)). c ∈ «middle» ⇒ c(t) ∈ P.carrier",
			Derive(func(b *Argument) {
				b.FixAs[MiddleCochain]("c")
				b.FixAs[Tuple]("t")
				cochain := b.Conjuncts(
					b.Unfolded(b.Assume(), GaloisCochainsDef),
					"c takes its values in P",
					"c is seen at a finite level")[0]
				b.Show(
					"the values lie in P",
					BySets(b.Unfolded(cochain, function_module.FunModuleDef)))
			}))
		a.Show(
			"composing keeps injectivity and exactness at the middle",
			SplitConjAll(
				Case(
					"composing with i is one-to-one",
					Simp(Fwd(functions.InjectiveOnDef)),
					Derive(func(b *Argument) {
						c := b.FixAs[SourceCochain]("c")
						d := b.FixAs[SourceCochain]("d")
						args := b.Conjuncts(
							b.Assume(),
							"c is a source cochain",
							"d is a source cochain",
							"i ∘ c = i ∘ d")
						b.Do(Funext())
						t := b.FixAs[Tuple]("t")
						values := b.Have(
							"i takes one value at t",
							"i(c(t)) = i(d(t))",
							By(Normalized, args[2]))
						b.Show(
							"i is one-to-one",
							inj.Simp(Fwd(functions.InjectiveOnDef)),
							By(args[0], args[1], values, sourceValues.At(c, t), sourceValues.At(d, t), inj))
					})),
				Case(
					"the image of composing with i is the kernel of composing with p",
					Simp(Fwd(module_homomorphism.ExactAtDef)),
					Derive(func(b *Argument) {
						forward := b.Have(
							"p kills the composites with i",
							"«image» ⊆ «kernel»",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(c *Argument) {
								c.FixAs[MiddleCochain]("v")
								u, data := c.UnpackAs[SourceCochain](c.Simplified(c.Assume(), Fwd(set_basic.InImage)), "u")
								mid := c.Have(
									"i ∘ u is seen at a finite level",
									"v ∈ «middle»",
									By(M, left, data, At(galoisCochainsAlongHom, ambient, K, R, N, P, α, β, i, n, u)))
								killed := c.Have(
									"p ∘ i ∘ u is zero",
									"«pCochain»(v) = «zero»",
									Funext(),
									Derive(func(d *Argument) {
										t := d.FixAs[Tuple]("t")
										member := d.Have(
											"u(t) lies in N",
											"u(t) ∈ N.carrier",
											By(data, sourceValues.At(u, t)))
										inImage := d.Have(
											"i(u(t)) is an image of i",
											"i(u(t)) ∈ image(i, N.carrier)",
											By(member, set_image.FunInImage.At(i, d.TermAs[Set[B]]("N.carrier"), d.TermAs[B]("u(t)"))))
										ker := d.Have(
											"p kills i(u(t))",
											"i(u(t)) ∈ group_kernel(Q.zero, P.carrier, p)",
											pointwise.RwRev(),
											By(inImage))
										d.Show(
											"the value at t is zero",
											BySets(Normalized, data, d.Unfolded(ker, group_homomorphism.GroupKernelDef)))
									}))
								c.Show(
									"v lies in the kernel",
									Simp(Fwd(group_homomorphism.GroupKernelDef)),
									BySets(mid, killed))
							}))
						back := b.Have(
							"a cochain p kills comes through i",
							"«kernel» ⊆ «image»",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(c *Argument) {
								v := c.FixAs[MiddleCochain]("v")
								k := c.Conjuncts(
									c.Have(
										"v is a middle cochain that p kills",
										"v ∈ «middle» ∧ «pCochain»(v) = «zero»",
										BySets(c.Unfolded(c.Assume(), group_homomorphism.GroupKernelDef))),
									"v is a middle cochain",
									"p kills v")
								in := c.Have(
									"each value of v is an image of i",
									"∀t:(num → permutation(A)). v(t) ∈ image(i, N.carrier)",
									Derive(func(d *Argument) {
										t := d.FixAs[Tuple]("t")
										zero := d.Have(
											"p kills v(t)",
											"p(v(t)) = Q.zero",
											By(Normalized, k[1]))
										d.Show(
											"exactness of the coefficients",
											pointwise.Rw(),
											Simp(Fwd(group_homomorphism.GroupKernelDef)),
											BySets(k[0], middleValues.At(v, t), zero))
									}))
								lift := c.TermAs[SourceCochain]("λt:(num → permutation(A)). inverse_on(N.carrier, i, v(t))")
								lifted := c.Have(
									"the cochain of preimages is a source cochain and maps to v",
									"(λt:(num → permutation(A)). inverse_on(N.carrier, i, v(t))) ∈ «source» ∧ "+
										"«iCochain»(λt:(num → permutation(A)). inverse_on(N.carrier, i, v(t))) = v",
									By(M, left, inj, k[0], in, At(galoisCochainsPreimage, ambient, K, R, N, P, α, β, i, n, v)))
								c.Show(
									"v is an image",
									By(lifted, set_image.FunInImage.At(inc, S, lift)))
							}))
						b.Show(
							"the two inclusions",
							By(forward, back, set_order.SubsetAntisym))
					}))))
	}),
})}

// groupTuplesFinite — a finite group has finitely many tuples of each length.
var groupTuplesFinite = groupTuplesFiniteThm{family.Add(registry.ProofEntry{
	Name: "groupTuplesFinite",
	Key:  "prop_24d7bda36e3e97e9",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(C). ∀n:num.",
		Hypotheses: []string{"finite(G.carrier)"},
		Conclusion: "finite(group_tuples(G, n))",
	}, func(a *Argument, G *Expr[GroupOps[C]], n *Expr[Nat], finite Fact) {
		maps := a.Have(
			"a tuple takes its first n values in the group and the identity after them",
			"group_tuples(G, n) ⊆ "+
				"{t:(num → C) | "+
				"    (∀j:num. j ∈ {i:num | i < n} ⇒ t(j) ∈ G.carrier) ∧ "+
				"    (∀j:num. j ∉ {i:num | i < n} ⇒ t(j) = G.one)}",
			Simp(Fwd(group_cohomology.GroupTuplesDef)),
			BySets(nat_order.NotLessThan))
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		carrier := a.TermAs[Set[C]]("G.carrier")
		one := a.TermAs[C]("G.one")
		a.Show(
			"finitely many choices of values on finitely many indices",
			By(
				finite,
				maps,
				num_segment.FiniteBelowStrict.At(n),
				cardinality.FiniteFunspace.At(indices, carrier, one),
				finite_set.FiniteSubset))
	}),
})}

// seenAtLevelFiniteValues — a cochain seen at a finite Galois level takes
// finitely many values on the tuples: it is pulled back from a cochain of the
// finite Galois group of the level along restriction.
var seenAtLevelFiniteValues = seenAtLevelFiniteValuesThm{family.Add(registry.ProofEntry{
	Name: "seenAtLevelFiniteValues",
	Key:  "prop_906359ec9144a8ac",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K L:set(A). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"subfield(M, L)",
			"K ⊆ L",
			"galois_over(M, K, L)",
			"N.zero ∈ N.carrier",
			"c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», n))",
			"seen_at_level(M, K, L, act, n, c)",
		},
		Conclusion: "finite(image(c, group_tuples(«G», n)))",
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K, L *Expr[Set[A]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, Permutation[A]], B],
		closed, subK, subL, below, galois, zero, cochain, seen Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		J := a.TermAs[GroupOps[Permutation[A]]]("galois_group(M, K, L)")
		r, rDef := a.LetAs[Fun[Permutation[A], Permutation[A]]](
			"r", "λp:permutation(A). permutation_restrict(L, p)")
		restriction := a.Have(
			"restriction to L is a homomorphism onto Gal(L/K)",
			"group_homomorphism(«G», galois_group(M, K, L), r) ∧ "+
				"image(r, «G».carrier) = galois_group(M, K, L).carrier ∧ "+
				"(∀p:permutation(A). "+
				"    p ∈ «G».carrier ⇒ ∀x:A. x ∈ L ⇒ permutation_map(r(p), x) = permutation_map(p, x))",
			rDef.Rw(),
			By(closed, subK, subL, below, galois, separable_closure.AbsoluteGaloisRestriction.Read(M).At(K, L)))
		rParts := a.Conjuncts(
			restriction,
			"r is a homomorphism",
			"r is onto",
			"r(p) agrees with p on L")
		reads := a.Conjuncts(
			a.Unfolded(seen, SeenAtLevelDef),
			"c reads only the restrictions to L",
			"the values of c are fixed above L")
		groupOn := a.Have(
			"the Galois group is a group",
			"group_on(«G»)",
			By(field_automorphism.GaloisGroupOn.Read(M).At(K, S)))
		entries := a.Have(
			"the entries of a tuple lie in the group",
			"∀t:(num → permutation(A)). ∀j:num. t ∈ group_tuples(«G», n) ⇒ t(j) ∈ «G».carrier",
			Simp(Fwd(group_cohomology.GroupTuplesDef)),
			BySets(nat_order.NotLessThan, group.OneIn.Read(groupOn)))
		byImages := a.Have(
			"c reads only the images of the entries under r",
			Statement{
				Binders: "∀t u:(num → permutation(A)).",
				Hypotheses: []string{
					"t ∈ group_tuples(«G», n)",
					"u ∈ group_tuples(«G», n)",
					"∀j:num. r(t(j)) = r(u(j))",
				},
				Conclusion: "c(t) = c(u)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				u := b.FixAs[Tuple]("u")
				args := b.Conjuncts(
					b.Assume(),
					"t is a tuple",
					"u is a tuple",
					"r takes the same values on the entries")
				agree := b.Have(
					"the entries of t and u agree on L",
					"∀j:num. ∀x:A. x ∈ L ⇒ permutation_map(t(j), x) = permutation_map(u(j), x)",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.FixAs[A]("x")
						in := d.Assume()
						tj := d.TermAs[Permutation[A]]("t(j)")
						uj := d.TermAs[Permutation[A]]("u(j)")
						d.Show(
							"both entries agree on L with their common image under r",
							By(
								in,
								args[2].At(j),
								entries.At(t, j),
								entries.At(u, j),
								args[0],
								args[1],
								rParts[2].At(tj),
								rParts[2].At(uj)))
					}))
				b.Show(
					"c reads only the restrictions to L",
					By(args[0], args[1], agree, reads[0].At(t, u)))
			}))
		_, factored := a.ObtainAs[Fun[Tuple, B]](
			"c is pulled back from a cochain d of Gal(L/K)",
			"∃d:((num → permutation(A)) → B). "+
				"    d ∈ fun_module(N.zero, N.carrier, group_tuples(galois_group(M, K, L), n)) ∧ "+
				"    group_cochain_pullback(«G», N, r, n, d) = c",
			By(
				rParts[0],
				rParts[1],
				zero,
				cochain,
				byImages,
				inflation_restriction.FactoringCochainDescends.At(G, J, N, r, n, c)),
			Named("d"))
		finiteGroup := a.Have(
			"Gal(L/K) is finite",
			"finite(galois_group(M, K, L).carrier)",
			By(M, subK, subL, below, galois, At(galoisGroupFinite, ambient, K, L)))
		values := a.Have(
			"d takes finitely many values",
			"finite(image(d, group_tuples(galois_group(M, K, L), n)))",
			By(finiteGroup, At(groupTuplesFinite, J, n), finite_set.FiniteImage))
		subset := a.Have(
			"every value of c is a value of d",
			"image(c, group_tuples(«G», n)) ⊆ image(d, group_tuples(galois_group(M, K, L), n))",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[B]("y")
				t, from := b.UnpackAs[Tuple](b.Simplified(b.Assume(), Fwd(set_basic.InImage)), "t")
				imageTuple := b.Have(
					"the images of the entries of t form a tuple of Gal(L/K)",
					"(λj:num. r(t(j))) ∈ group_tuples(galois_group(M, K, L), n)",
					By(rParts[0], from, group_cohomology.GroupTupleImages.At(G, J, r, n, t)))
				value := b.Have(
					"the value of c at t is the value of d at that tuple",
					"y = d(λj:num. r(t(j)))",
					By(from, b.Simplified(factored, Fwd(group_cohomology.GroupCochainPullbackDef))))
				b.Show(
					"y is a value of d",
					Simp(Fwd(set_basic.InImage)),
					Derive(func(e *Argument) {
						e.Take(e.TermAs[Tuple]("λj:num. r(t(j))"))
						e.Show(
							"at the tuple of images",
							By(imageTuple, value))
					}))
			}))
		a.Show(
			"a subset of a finite set is finite",
			By(values, subset, finite_set.FiniteSubset))
	}),
})}

// discreteFiniteLevel — finitely many members of a discrete module of the
// Galois group are fixed above one finite Galois level: two levels lie in a
// third.
var discreteFiniteLevel = discreteFiniteLevelThm{family.Add(registry.ProofEntry{
	Name: "discreteFiniteLevel",
	Key:  "prop_5ed2a08940a64590",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀Y:set(B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"galois_discrete(M, K, N, act)",
			"finite(Y)",
			"Y ⊆ N.carrier",
		},
		Conclusion: "«fixedAbove»(Y)",
		Abbrev: Abbrev{
			{Name: "fixedAbove", Text: "λZ:set(B). ∃L:set(A). " +
				"    subfield(M, L) ∧ " +
				"    K ⊆ L ∧ " +
				"    galois_over(M, K, L) ∧ " +
				"    (∀x:B. ∀p:permutation(A). " +
				"        x ∈ Z ∧ p ∈ field_automorphisms(M, L, separable_closure(M, K)) ⇒ act(p, x) = x)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		Y *Expr[Set[B]],
		closed, subK, discrete, finite, inside Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		property := a.TermAs[Set[Set[B]]]("«fixedAbove»")
		inN := a.TermAs[Set[B]]("λx:B. x ∈ N.carrier")
		levels := a.Simplified(discrete, Fwd(GaloisDiscreteDef))
		empty := a.Have(
			"no member needs fixing",
			"«fixedAbove»(∅)",
			Derive(func(b *Argument) {
				envelopes := b.Have(
					"a finite subset of the separable closure lies in a finite Galois extension of K",
					Statement{
						Binders: "∀X:set(A).",
						Hypotheses: []string{
							"finite(X)",
							"X ⊆ separable_closure(M, K)",
						},
						Conclusion: "∃P:set(A). subfield(M, P) ∧ K ⊆ P ∧ X ⊆ P ∧ galois_over(M, K, P)",
					},
					By(M, closed, subK, At(separable_closure.SeparableClosureUnion, ambient, K)))
				L, some := b.ObtainAs[Set[A]](
					"take a finite Galois extension L of K",
					"∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L)",
					BySets(finite_set.FiniteRules, envelopes.At(b.TermAs[Set[A]]("∅"))),
					Named("L"))
				b.Take(L)
				b.Show(
					"the empty set has no member to fix",
					BySets(some))
			}))
		step := a.Have(
			"one more member is fixed above a level containing both levels",
			Statement{
				Binders: "∀x:B. ∀Z:set(B).",
				Hypotheses: []string{
					"«fixedAbove»(Z)",
					"x ∉ Z",
					"finite(Z)",
					"x ∈ N.carrier",
					"∀y:B. y ∈ Z ⇒ y ∈ N.carrier",
				},
				Conclusion: "«fixedAbove»(insert(x, Z))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[B]("x")
				b.FixAs[Set[B]]("Z")
				args := b.Conjuncts(
					b.Assume(),
					"Z is fixed above a level",
					"x is not in Z",
					"Z is finite",
					"x lies in N",
					"Z lies in N")
				L, old := b.UnpackAs[Set[A]](args[0], "L")
				V, own := b.UnpackAs[Set[A]](b.Have(
					"x is fixed above a finite level",
					"∃V:set(A). "+
						"    subfield(M, V) ∧ "+
						"    K ⊆ V ∧ "+
						"    galois_over(M, K, V) ∧ "+
						"    (∀p:permutation(A). p ∈ field_automorphisms(M, V, separable_closure(M, K)) ⇒ act(p, x) = x)",
					By(args[3], levels.At(x))), "V")
				oldParts := b.Conjuncts(
					old,
					"L is a subfield",
					"L contains K",
					"L is Galois over K",
					"Z is fixed above L")
				ownParts := b.Conjuncts(
					own,
					"V is a subfield",
					"V contains K",
					"V is Galois over K",
					"x is fixed above V")
				W, common := b.ObtainAs[Set[A]](
					"take a finite Galois extension W containing L and V",
					"∃W:set(A). subfield(M, W) ∧ K ⊆ W ∧ galois_over(M, K, W) ∧ L ⊆ W ∧ V ⊆ W",
					By(M, closed, subK, old, own, At(separable_closure.FiniteLevelsDirected, ambient, K, L, V)),
					Named("W"))
				commonParts := b.Conjuncts(
					common,
					"W is a subfield",
					"W contains K",
					"W is Galois over K",
					"W contains L",
					"W contains V")
				fixed := b.Have(
					"every member of insert(x, Z) is fixed above W",
					Statement{
						Binders: "∀y:B. ∀p:permutation(A).",
						Hypotheses: []string{
							"y ∈ insert(x, Z)",
							"p ∈ field_automorphisms(M, W, separable_closure(M, K))",
						},
						Conclusion: "act(p, y) = y",
					},
					Derive(func(c *Argument) {
						y := c.FixAs[B]("y")
						p := c.FixAs[Permutation[A]]("p")
						in := c.Conjuncts(
							c.Assume(),
							"y is x or lies in Z",
							"p fixes W")
						smaller := c.Have(
							"p fixes L and V",
							"p ∈ field_automorphisms(M, L, separable_closure(M, K)) ∧ "+
								"p ∈ field_automorphisms(M, V, separable_closure(M, K))",
							BySets(
								in[1],
								commonParts[3],
								commonParts[4],
								field_automorphism.AutomorphismsAntitone.Read(M).At(L, W, S),
								field_automorphism.AutomorphismsAntitone.Read(M).At(V, W, S)))
						c.Cases(c.Term("y = x"))
						c.When(
							"y is the new member",
							func(d *Argument, equal Fact) {
								d.Show(
									"x is fixed above V",
									By(equal, smaller, ownParts[3].At(p)))
							})
						c.Otherwise(
							"y lies in Z",
							func(d *Argument, different Fact) {
								inZ := d.Have(
									"y lies in Z",
									"y ∈ Z",
									BySets(in[0], different))
								d.Show(
									"Z is fixed above L",
									By(inZ, smaller, oldParts[3].At(y, p)))
							})
					}))
				b.Take(W)
				b.Show(
					"W is a finite Galois level fixing insert(x, Z)",
					By(commonParts[0], commonParts[1], commonParts[2], fixed))
			}))
		guard := a.Have(
			"every member of Y lies in N",
			"∀y:B. y ∈ Y ⇒ y ∈ N.carrier",
			BySets(inside))
		a.Show(
			"induction on the finite set Y",
			By(empty, step, finite, guard, At(finite_set.FiniteInductFreshOn, property, inN, Y)))
	}),
})}

// galoisCochainsLift — along a homomorphism of modules of the Galois group
// onto Q from a discrete module P, every cochain seen at a finite level lifts
// to one: a choice of preimages takes finitely many values, all fixed above
// one level.
var galoisCochainsLift = galoisCochainsLiftThm{family.Add(registry.ProofEntry{
	Name: "galoisCochainsLift",
	Key:  "prop_92c06b6227389145",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀P:module_ops(C, D). " +
			"∀Q:module_ops(C, E). " +
			"∀β:(permutation(A) → D → D). " +
			"∀γ:(permutation(A) → E → E). " +
			"∀p:(D → E). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → E).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module_homomorphism(R, «G», P, β, Q, γ, p)",
			"galois_discrete(M, K, P, β)",
			"image(p, P.carrier) = Q.carrier",
			"c ∈ galois_cochains(M, K, Q, γ, n)",
		},
		Conclusion: "«lift» ∈ galois_cochains(M, K, P, β, n) ∧ " +
			"(λt:(num → permutation(A)). p(«lift»(t))) = c",
		Abbrev: Abbrev{
			{Name: "tuples", Text: "group_tuples(«G», n)"},
			{Name: "values", Text: "image(inverse_on(P.carrier, p), image(c, «tuples»))"},
			{Name: "lift", Text: "λt:(num → permutation(A)). " +
				"    COND(t ∈ «tuples», inverse_on(P.carrier, p, c(t)), P.zero)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		P *Expr[ModuleOps[C, D]],
		Q *Expr[ModuleOps[C, E]],
		β *Arrow2[Permutation[A], D, D],
		γ *Arrow2[Permutation[A], E, E],
		p *Arrow[D, E],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, Permutation[A]], E],
		closed, subK, equivariant, discrete, onto, cochain Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		ambient := a.TermAs[FieldOps[A]]("M")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		carrier := a.TermAs[Set[D]]("P.carrier")
		selected := a.TermAs[Set[D]]("«values»")
		choose := a.TermAs[Fun[E, D]]("inverse_on(P.carrier, p)")
		tuples := a.TermAs[Set[Tuple]]("«tuples»")
		targetValues := a.TermAs[Set[E]]("image(c, «tuples»)")
		maps := a.Conjuncts(
			a.Unfolded(equivariant, group_module.GroupModuleHomomorphismDef),
			"P is a module of the group",
			"Q is a module of the group",
			"p is linear",
			"p commutes with the actions")
		zero := a.Have(
			"zero lies in P and p carries it to zero",
			"P.zero ∈ P.carrier ∧ p(P.zero) = Q.zero",
			By(
				group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(maps[2]))),
				module_homomorphism.HomZero.Read(maps[2])))
		targetZero := a.Have(
			"zero lies in Q",
			"Q.zero ∈ Q.carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomTarget.Read(maps[2])))))
		data := a.Conjuncts(
			a.Unfolded(cochain, GaloisCochainsDef),
			"c is a cochain with values in Q",
			"c is seen at a finite level")
		L, level := a.UnpackAs[Set[A]](data[1], "L")
		levelParts := a.Conjuncts(
			level,
			"L is a subfield",
			"L contains K",
			"L is Galois over K",
			"c is seen at L")
		seen := a.Conjuncts(
			a.Unfolded(levelParts[3], SeenAtLevelDef),
			"c reads only the restrictions to L",
			"the values of c are fixed above L")
		support := a.Conjuncts(
			a.Have(
				"c takes its values in Q and vanishes off the tuples",
				"(∀t:(num → permutation(A)). c(t) ∈ Q.carrier) ∧ "+
					"(∀t:(num → permutation(A)). t ∉ «tuples» ⇒ c(t) = Q.zero)",
				BySets(a.Unfolded(data[0], function_module.FunModuleDef))),
			"the values lie in Q",
			"the values off the tuples are zero")
		chosen := a.Have(
			"each value of c has a chosen preimage in P",
			"∀t:(num → permutation(A)). "+
				"    inverse_on(P.carrier, p, c(t)) ∈ P.carrier ∧ p(inverse_on(P.carrier, p, c(t))) = c(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				in := b.Have(
					"c(t) is an image of p",
					"c(t) ∈ image(p, P.carrier)",
					onto.Rw(),
					By(support[0].At(t)))
				b.Show(
					"the inverse chooses a preimage",
					By(
						in,
						functions.InverseOnIn.At(carrier, p, c.Apply(t)),
						functions.InverseOnRight.At(carrier, p, c.Apply(t))))
			}))
		finite := a.Have(
			"c takes finitely many values on the tuples",
			"finite(image(c, «tuples»))",
			By(
				M,
				closed,
				subK,
				levelParts[0],
				levelParts[1],
				levelParts[2],
				targetZero,
				data[0],
				levelParts[3],
				At(seenAtLevelFiniteValues, ambient, K, L, Q, γ, n, c)))
		finiteChosen := a.Have(
			"finitely many preimages are chosen",
			"finite(«values»)",
			By(finite, finite_set.FiniteImage.At(choose, targetValues)))
		chosenIn := a.Have(
			"the chosen preimages lie in P",
			"«values» ⊆ P.carrier",
			BySets(chosen))
		W, fixedAbove := a.ObtainAs[Set[A]](
			"the chosen preimages are fixed above one finite level W",
			"∃W:set(A). "+
				"    subfield(M, W) ∧ "+
				"    K ⊆ W ∧ "+
				"    galois_over(M, K, W) ∧ "+
				"    (∀x:D. ∀q:permutation(A). "+
				"        x ∈ «values» ∧ q ∈ field_automorphisms(M, W, separable_closure(M, K)) ⇒ β(q, x) = x)",
			By(
				M,
				closed,
				subK,
				discrete,
				finiteChosen,
				chosenIn,
				At(discreteFiniteLevel, ambient, K, P, β, selected)),
			Named("W"))
		fixedParts := a.Conjuncts(
			fixedAbove,
			"W is a subfield",
			"W contains K",
			"W is Galois over K",
			"W fixes the chosen preimages")
		V, common := a.ObtainAs[Set[A]](
			"take a finite Galois extension V containing L and W",
			"∃V:set(A). subfield(M, V) ∧ K ⊆ V ∧ galois_over(M, K, V) ∧ L ⊆ V ∧ W ⊆ V",
			By(
				M,
				closed,
				subK,
				level,
				fixedAbove,
				At(separable_closure.FiniteLevelsDirected, ambient, K, L, W)),
			Named("V"))
		commonParts := a.Conjuncts(
			common,
			"V is a subfield",
			"V contains K",
			"V is Galois over K",
			"V contains L",
			"V contains W")
		liftSupport := a.Have(
			"the lift takes its values in P and vanishes off the tuples",
			"(∀t:(num → permutation(A)). «lift»(t) ∈ P.carrier) ∧ "+
				"(∀t:(num → permutation(A)). t ∉ «tuples» ⇒ «lift»(t) = P.zero)",
			SplitConjAll(
				Case(
					"each value lies in P",
					Derive(func(b *Argument) {
						t := b.FixAs[Tuple]("t")
						b.Cases(b.Term("t ∈ «tuples»"))
						b.When(
							"at a tuple",
							func(d *Argument, in Fact) {
								d.Show(
									"the chosen preimage lies in P",
									CondRewrite(),
									By(in, chosen.At(t)))
							})
						b.Otherwise(
							"off the tuples",
							func(d *Argument, off Fact) {
								d.Show(
									"zero lies in P",
									CondRewrite(),
									By(off, zero))
							})
					})),
				Case(
					"the lift is zero off the tuples",
					Derive(func(b *Argument) {
						b.FixAs[Tuple]("t")
						b.Show(
							"the lift is padded with zero",
							CondRewrite(),
							By(b.Assume()))
					}))))
		supported := a.Have(
			"the lift is a cochain with values in P",
			"«lift» ∈ fun_module(P.zero, P.carrier, «tuples»)",
			Simp(Fwd(function_module.FunModuleDef)),
			BySets(liftSupport))
		reads := a.Have(
			"the lift reads only the restrictions to V",
			Statement{
				Binders: "∀t u:(num → permutation(A)).",
				Hypotheses: []string{
					"t ∈ «tuples»",
					"u ∈ «tuples»",
					"∀j:num. ∀x:A. x ∈ V ⇒ permutation_map(t(j), x) = permutation_map(u(j), x)",
				},
				Conclusion: "«lift»(t) = «lift»(u)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				u := b.FixAs[Tuple]("u")
				in := b.Assume()
				equal := b.Have(
					"c takes one value at t and u",
					"c(t) = c(u)",
					BySets(in, commonParts[3], seen[0].At(t, u)))
				b.Show(
					"one value has one chosen preimage",
					CondRewrite(),
					By(in, equal))
			}))
		fixed := a.Have(
			"the values of the lift are fixed above V",
			Statement{
				Binders: "∀t:(num → permutation(A)). ∀q:permutation(A).",
				Hypotheses: []string{
					"q ∈ field_automorphisms(M, V, separable_closure(M, K))",
				},
				Conclusion: "β(q, «lift»(t)) = «lift»(t)",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[Tuple]("t")
				q := b.FixAs[Permutation[A]]("q")
				aut := b.Assume()
				b.Cases(b.Term("t ∈ «tuples»"))
				b.When(
					"at a tuple the value is a chosen preimage",
					func(d *Argument, in Fact) {
						x := d.TermAs[D]("inverse_on(P.carrier, p, c(t))")
						value := d.Have(
							"c(t) is a value of c",
							"c(t) ∈ image(c, «tuples»)",
							By(in, set_image.FunInImage.At(c, tuples, t)))
						isChosen := d.Have(
							"the chosen preimage is one of the chosen values",
							"inverse_on(P.carrier, p, c(t)) ∈ «values»",
							By(value, set_image.FunInImage.At(choose, targetValues, c.Apply(t))))
						smaller := d.Have(
							"q fixes W",
							"q ∈ field_automorphisms(M, W, separable_closure(M, K))",
							BySets(aut, commonParts[4], field_automorphism.AutomorphismsAntitone.Read(M).At(W, V, S)))
						d.Show(
							"W fixes the chosen preimage",
							CondRewrite(),
							By(in, isChosen, smaller, fixedParts[3].At(x, q)))
					})
				b.Otherwise(
					"off the tuples the value is zero",
					func(d *Argument, off Fact) {
						member := d.Have(
							"q lies in the Galois group",
							"q ∈ «G».carrier",
							BySets(aut, commonParts[1], field_automorphism.AutomorphismsAntitone.Read(M).At(K, V, S)))
						linear := d.Have(
							"q acts linearly on P",
							"module_homomorphism(R, P, P, β(q))",
							By(member, d.Unfolded(maps[0], group_module.GroupModuleDef)))
						d.Show(
							"a linear map fixes zero",
							CondRewrite(),
							By(off, module_homomorphism.HomZero.Read(linear)))
					})
			}))
		seenLift := a.Have(
			"the lift is seen at V",
			"seen_at_level(M, K, V, β, n, «lift»)",
			Simp(Fwd(SeenAtLevelDef)),
			By(reads, fixed))
		witness := a.Have(
			"V is a finite Galois level the lift is seen at",
			"∃U:set(A). subfield(M, U) ∧ K ⊆ U ∧ galois_over(M, K, U) ∧ seen_at_level(M, K, U, β, n, «lift»)",
			Derive(func(b *Argument) {
				b.Take(V)
				b.Show(
					"V is one",
					By(commonParts[0], commonParts[1], commonParts[2], seenLift))
			}))
		a.Show(
			"the lift is seen at a finite level and p carries it to c",
			SplitConjAll(
				Case(
					"it is a cochain seen at a finite level",
					Simp(Fwd(GaloisCochainsDef)),
					BySets(supported, witness)),
				Case(
					"p carries it to c",
					Funext(),
					Derive(func(b *Argument) {
						t := b.FixAs[Tuple]("t")
						b.Cases(b.Term("t ∈ «tuples»"))
						b.When(
							"at a tuple",
							func(d *Argument, in Fact) {
								d.Show(
									"the chosen preimage maps to c(t)",
									CondRewrite(),
									By(in, chosen.At(t)))
							})
						b.Otherwise(
							"off the tuples",
							func(d *Argument, off Fact) {
								d.Show(
									"zero maps to zero",
									CondRewrite(),
									By(off, support[1].At(t), zero))
							})
					}))))
	}),
})}

// GaloisCochainsShortExact — A short exact sequence of modules of the Galois group of the separable closure whose middle term is discrete gives a short exact sequence of Galois cochain complexes.
var GaloisCochainsShortExact = galoisCochainsShortExactThm{family.Add(registry.ProofEntry{
	Name: "GaloisCochainsShortExact",
	Key:  "prop_38e9c65a331a42c9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀P:module_ops(C, D). " +
			"∀Q:module_ops(C, E). " +
			"∀α:(permutation(A) → B → B). " +
			"∀β:(permutation(A) → D → D). " +
			"∀γ:(permutation(A) → E → E). " +
			"∀i:(B → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module_homomorphism(R, «G», N, α, P, β, i)",
			"group_module_homomorphism(R, «G», P, β, Q, γ, p)",
			"short_exact_modules(R, N, P, Q, i, p)",
			"galois_discrete(M, K, P, β)",
		},
		Conclusion: "short_exact_cochain_complexes(R, «first», «middle», «last», «iCochains», «pCochains»)",
		Abbrev: Abbrev{
			{Name: "first", Text: "galois_cochain_complex(R, M, K, N, α)"},
			{Name: "middle", Text: "galois_cochain_complex(R, M, K, P, β)"},
			{Name: "last", Text: "galois_cochain_complex(R, M, K, Q, γ)"},
			{Name: "iCochains", Text: "λk:num. λc:((num → permutation(A)) → B). λt:(num → permutation(A)). " +
				"    i(c(t))"},
			{Name: "pCochains", Text: "λk:num. λc:((num → permutation(A)) → D). λt:(num → permutation(A)). " +
				"    p(c(t))"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		P *Expr[ModuleOps[C, D]],
		Q *Expr[ModuleOps[C, E]],
		α *Arrow2[Permutation[A], B, B],
		β *Arrow2[Permutation[A], D, D],
		γ *Arrow2[Permutation[A], E, E],
		i *Arrow[B, D],
		p *Arrow[D, E],
		closed, subK, left, right, exact, discrete Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type MiddleCochain = Fun[Tuple, D]
		type LastCochain = Fun[Tuple, E]
		ambient := a.TermAs[FieldOps[A]]("M")
		sequence := a.Conjuncts(
			a.Unfolded(exact, module_homomorphism.ShortExactModules),
			"i is linear",
			"p is linear",
			"i is one-to-one",
			"the sequence is exact at P",
			"p is onto")
		leftParts := a.Conjuncts(
			a.Unfolded(left, group_module.GroupModuleHomomorphismDef),
			"N is a module of the group",
			"P is a module of the group",
			"i is linear",
			"i commutes with the actions")
		rightParts := a.Conjuncts(
			a.Unfolded(right, group_module.GroupModuleHomomorphismDef),
			"P is a module of the group",
			"Q is a module of the group",
			"p is linear",
			"p commutes with the actions")
		degrees := a.Have(
			"in each degree composing is one-to-one, exact at the middle and onto",
			"∀n:num. "+
				"    injective_on(«first».terms(n), «iCochains»(n)) ∧ "+
				"    exact_at(«last».zero, "+
				"        «first».terms(n), "+
				"        «middle».terms(n), "+
				"        «iCochains»(n), "+
				"        «pCochains»(n)) ∧ "+
				"    image(«pCochains»(n), «middle».terms(n)) = «last».terms(n)",
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				labels := []string{
					"the degree module is cut down",
					"the terms are the cochains seen at a finite level",
					"the coboundary is unchanged",
					"the zero is unchanged",
				}
				firstFrame := b.Conjuncts(
					At(galoisCochainComplexFrame, ambient, K, R, N, α, n),
					labels...)
				middleFrame := b.Conjuncts(
					At(galoisCochainComplexFrame, ambient, K, R, P, β, n),
					labels...)
				lastFrame := b.Conjuncts(
					At(galoisCochainComplexFrame, ambient, K, R, Q, γ, n),
					labels...)
				zero := b.Have(
					"the zero of the last complex is the zero cochain",
					"«last».zero = (λt:(num → permutation(A)). Q.zero)",
					Simp(
						Fwd(GaloisCochainComplexDef),
						Fwd(group_cohomology.GroupCochainComplexDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(function_module.FunZeroDef)),
					Basic())
				onto := b.Have(
					"composing with p is onto",
					"image(«pCochains»(n), «middle».terms(n)) = «last».terms(n)",
					Derive(func(c *Argument) {
						mapn := c.TermAs[Fun[MiddleCochain, LastCochain]]("«pCochains»(n)")
						middleTerms := c.TermAs[Set[MiddleCochain]]("«middle».terms(n)")
						into := c.Have(
							"composing with p keeps the cochains seen at a finite level",
							"image(«pCochains»(n), «middle».terms(n)) ⊆ «last».terms(n)",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(d *Argument) {
								d.FixAs[LastCochain]("v")
								u, from := d.UnpackAs[MiddleCochain](d.Simplified(d.Assume(), Fwd(set_basic.InImage)), "u")
								d.Show(
									"p ∘ u is seen at the level of u",
									By(
										M,
										right,
										from,
										middleFrame[1],
										lastFrame[1],
										At(galoisCochainsAlongHom, ambient, K, R, P, Q, β, γ, p, n, u)))
							}))
						lifts := c.Have(
							"every cochain of Q seen at a finite level is p composed with one of P",
							"«last».terms(n) ⊆ image(«pCochains»(n), «middle».terms(n))",
							Simp(Fwd(set_basic.SubsetDef)),
							Derive(func(d *Argument) {
								v := d.FixAs[LastCochain]("v")
								in := d.Assume()
								u := d.TermAs[MiddleCochain]("λt:(num → permutation(A)). " +
									"    COND(t ∈ group_tuples(«G», n), inverse_on(P.carrier, p, v(t)), P.zero)")
								lift := d.Have(
									"the lift of v is seen at a finite level and maps to v",
									"(λt:(num → permutation(A)). "+
										"    COND(t ∈ group_tuples(«G», n), inverse_on(P.carrier, p, v(t)), P.zero)) ∈ "+
										"«middle».terms(n) ∧ "+
										"«pCochains»(n, "+
										"    λt:(num → permutation(A)). "+
										"        COND(t ∈ group_tuples(«G», n), inverse_on(P.carrier, p, v(t)), P.zero)) = "+
										"v",
									By(
										M,
										closed,
										subK,
										right,
										discrete,
										sequence[4],
										in,
										middleFrame[1],
										lastFrame[1],
										At(galoisCochainsLift, ambient, K, R, P, Q, β, γ, p, n, v)))
								d.Show(
									"v is an image",
									By(lift, set_image.FunInImage.At(mapn, middleTerms, u)))
							}))
						c.Show(
							"the two inclusions",
							By(into, lifts, set_order.SubsetAntisym))
					}))
				b.Show(
					"injectivity and exactness at the middle carry over to cochains",
					By(
						M,
						left,
						right,
						sequence[2],
						sequence[3],
						firstFrame[1],
						middleFrame[1],
						zero,
						onto,
						At(galoisCochainsMiddleExact, ambient, K, R, N, P, Q, α, β, γ, i, p, n)))
			}))
		a.Show(
			"the Galois cochain complexes form a short exact sequence",
			Simp(Fwd(cohomology_long_exact.ShortExactCochainComplexes), Fwd(chain_complex.ExactComplexesDef)),
			SplitConjAll(
				Case(
					"the cochains of N seen at a finite level form a complex",
					By(M, closed, subK, leftParts[0], At(GaloisCochainComplex, ambient, K, R, N, α))),
				Case(
					"the cochains of P seen at a finite level form a complex",
					By(M, closed, subK, leftParts[1], At(GaloisCochainComplex, ambient, K, R, P, β))),
				Case(
					"the cochains of Q seen at a finite level form a complex",
					By(M, closed, subK, rightParts[1], At(GaloisCochainComplex, ambient, K, R, Q, γ))),
				Case(
					"composing with i is a cochain map",
					By(M, closed, subK, left, At(GaloisCoefficientCochainMap, ambient, K, R, N, P, α, β, i))),
				Case(
					"composing with p is a cochain map",
					By(M, closed, subK, right, At(GaloisCoefficientCochainMap, ambient, K, R, P, Q, β, γ, p))),
				Case(
					"composing with i is one-to-one in every degree",
					By(degrees)),
				Case(
					"the sequence is exact at the middle in every degree",
					By(degrees)),
				Case(
					"composing with p is onto in every degree",
					By(degrees))))
	}),
})}

// galoisZeroCocycles — every 0-cocycle of the Galois group is seen at any
// finite level: its one value is fixed by the whole group, so the 0-cocycles
// of the Galois cochain complex are those of the group cochain complex.
var galoisZeroCocycles = galoisZeroCocyclesThm{family.Add(registry.ProofEntry{
	Name: "galoisZeroCocycles",
	Key:  "prop_1085f92b27c255fd",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "cocycles(galois_cochain_complex(R, M, K, N, act), 0) = cocycles(«cochains», 0)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
			{Name: "invariants", Text: "group_invariants(«G», N.carrier, act)"},
			{Name: "emptyTuple", Text: "λj:num. «G».one"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		closed, subK, action Fact,
	) {
		type Tuple = Fun[Nat, Permutation[A]]
		type Cochain = Fun[Tuple, B]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		S := a.TermAs[Set[A]]("separable_closure(M, K)")
		groupZero := a.Have(
			"evaluation at the empty tuple identifies the 0-cocycles of the group with the invariants",
			"module_isomorphism(R, "+
				"    restrict_module(complex_module(«cochains», 0), cocycles(«cochains», 0)), "+
				"    restrict_module(N, «invariants»), "+
				"    λc:((num → permutation(A)) → B). c(«emptyTuple»))",
			By(action, group_cohomology.GroupCohomologyZero.At(R, G, N, act)))
		evalOnto := a.Have(
			"evaluation maps the 0-cocycles onto the invariants",
			"image(λc:((num → permutation(A)) → B). c(«emptyTuple»), cocycles(«cochains», 0)) = «invariants»",
			By(a.Simplified(
				groupZero,
				Fwd(module_homomorphism.ModuleIsomorphismDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(module_record.ModCarrierDef))))
		envelopes := a.Have(
			"a finite subset of the separable closure lies in a finite Galois extension of K",
			Statement{
				Binders: "∀X:set(A).",
				Hypotheses: []string{
					"finite(X)",
					"X ⊆ separable_closure(M, K)",
				},
				Conclusion: "∃P:set(A). subfield(M, P) ∧ K ⊆ P ∧ X ⊆ P ∧ galois_over(M, K, P)",
			},
			By(M, closed, subK, At(separable_closure.SeparableClosureUnion, ambient, K)))
		L, someLevel := a.ObtainAs[Set[A]](
			"take a finite Galois extension L of K",
			"∃L:set(A). subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L)",
			BySets(finite_set.FiniteRules, envelopes.At(a.TermAs[Set[A]]("∅"))),
			Named("L"))
		levelParts := a.Conjuncts(
			someLevel,
			"L is a subfield",
			"L contains K",
			"L is Galois over K")
		a.Show(
			"the two sets of 0-cocycles have the same members",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				c := b.FixAs[Cochain]("c")
				b.Iff()
				b.Forward(
					"a 0-cocycle of the Galois complex is one of the group complex",
					func(d *Argument, galoisCocycle Fact) {
						unfolded := d.Simplified(
							galoisCocycle,
							Fwd(cochain_complex.CocyclesDef),
							Fwd(GaloisCochainComplexDef),
							Fwd(chain_complex.ComplexTermsDef),
							Fwd(chain_complex.ComplexZeroDef),
							Fwd(chain_complex.ComplexDifferentialDef))
						d.Show(
							"the Galois complex has the terms, zero and coboundary of the group cochains",
							Simp(
								Fwd(cochain_complex.CocyclesDef),
								Fwd(group_cohomology.GroupCochainComplexDef),
								Fwd(chain_complex.ComplexTermsDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(chain_complex.ComplexDifferentialDef)),
							BySets(d.Unfolded(unfolded, GaloisCochainsDef)))
					})
				b.Backward(
					"a 0-cocycle of the group is seen at L",
					func(d *Argument, groupCocycle Fact) {
						eval := d.TermAs[Fun[Cochain, B]]("λc:((num → permutation(A)) → B). c(«emptyTuple»)")
						cycles := d.TermAs[Set[Cochain]]("cocycles(«cochains», 0)")
						inImage := d.Have(
							"the value at the empty tuple is a value of evaluation",
							"c(«emptyTuple») ∈ "+
								"image(λc:((num → permutation(A)) → B). c(«emptyTuple»), cocycles(«cochains», 0))",
							By(groupCocycle, set_image.FunInImage.At(eval, cycles, c)))
						value := d.Have(
							"the value at the empty tuple is invariant",
							"c(«emptyTuple») ∈ «invariants»",
							evalOnto.RwRev(),
							By(inImage))
						fun := d.Have(
							"c is a cochain with values in N",
							"c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», 0))",
							By(d.Simplified(
								groupCocycle,
								Fwd(cochain_complex.CocyclesDef),
								Fwd(group_cohomology.GroupCochainComplexDef),
								Fwd(chain_complex.ComplexTermsDef))))
						fixed := d.Have(
							"the whole group fixes the value at the empty tuple",
							"∀p:permutation(A). p ∈ «G».carrier ⇒ act(p, c(«emptyTuple»)) = c(«emptyTuple»)",
							BySets(d.Unfolded(value, group_module.GroupInvariantsDef)))
						off := d.Have(
							"c vanishes away from the empty tuple",
							"∀t:(num → permutation(A)). t ≠ «emptyTuple» ⇒ c(t) = N.zero",
							Derive(func(e *Argument) {
								e.FixAs[Tuple]("t")
								e.Show(
									"the only tuple of length zero is the empty tuple",
									BySets(
										e.Assume(),
										e.Simplified(fun, Fwd(function_module.FunModuleDef), Fwd(group_cohomology.GroupTuplesZero))))
							}))
						zeroFixed := d.Have(
							"the group fixes zero",
							"∀p:permutation(A). p ∈ «G».carrier ⇒ act(p, N.zero) = N.zero",
							Derive(func(e *Argument) {
								e.FixAs[Permutation[A]]("p")
								linear := e.Have(
									"p acts linearly on N",
									"module_homomorphism(R, N, N, act(p))",
									By(e.Assume(), e.Unfolded(action, group_module.GroupModuleDef)))
								e.Show(
									"a linear map fixes zero",
									By(module_homomorphism.HomZero.Read(linear)))
							}))
						allFixed := d.Have(
							"every value of c is fixed above L",
							Statement{
								Binders: "∀t:(num → permutation(A)). ∀p:permutation(A).",
								Hypotheses: []string{
									"p ∈ field_automorphisms(M, L, separable_closure(M, K))",
								},
								Conclusion: "act(p, c(t)) = c(t)",
							},
							Derive(func(e *Argument) {
								t := e.FixAs[Tuple]("t")
								p := e.FixAs[Permutation[A]]("p")
								inG := e.Have(
									"an automorphism fixing L fixes K",
									"p ∈ «G».carrier",
									BySets(e.Assume(), levelParts[1], field_automorphism.AutomorphismsAntitone.Read(M).At(K, L, S)))
								e.Cases(e.Term("t = «emptyTuple»"))
								e.When(
									"at the empty tuple the value is invariant",
									func(f *Argument, eq Fact) {
										f.Show(
											"the whole group fixes it",
											By(eq, inG, fixed.At(p)))
									})
								e.Otherwise(
									"away from the empty tuple the value is zero",
									func(f *Argument, neq Fact) {
										f.Show(
											"zero is fixed",
											By(neq, off.At(t), inG, zeroFixed.At(p)))
									})
							}))
						constant := d.Have(
							"c takes one value on the tuples of length zero",
							"∀t u:(num → permutation(A)). t ∈ group_tuples(«G», 0) ∧ u ∈ group_tuples(«G», 0) ⇒ c(t) = c(u)",
							Simp(Fwd(group_cohomology.GroupTuplesZero)),
							BySets())
						seen := d.Have(
							"c is seen at L",
							"seen_at_level(M, K, L, act, 0, c)",
							Simp(Fwd(SeenAtLevelDef)),
							By(constant, allFixed))
						witness := d.Have(
							"L is a finite Galois level c is seen at",
							"∃V:set(A). subfield(M, V) ∧ K ⊆ V ∧ galois_over(M, K, V) ∧ seen_at_level(M, K, V, act, 0, c)",
							Derive(func(e *Argument) {
								e.Take(L)
								e.Show(
									"L is one",
									By(levelParts[0], levelParts[1], levelParts[2], seen))
							}))
						inGalois := d.Have(
							"c is a cochain seen at a finite level",
							"c ∈ galois_cochains(M, K, N, act, 0)",
							Simp(Fwd(GaloisCochainsDef)),
							BySets(fun, witness))
						killed := d.Have(
							"the coboundary kills c",
							"«cochains».d(0, c) = «cochains».zero",
							Simp(
								Fwd(group_cohomology.GroupCochainComplexDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(chain_complex.ComplexDifferentialDef)),
							BySets(groupCocycle))
						d.Show(
							"the Galois coboundary is the group coboundary",
							Simp(
								Fwd(cochain_complex.CocyclesDef),
								Fwd(GaloisCochainComplexDef),
								Fwd(chain_complex.ComplexTermsDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(chain_complex.ComplexDifferentialDef)),
							BySets(
								inGalois,
								killed,
								group_cohomology.GroupCochainComplexDef,
								chain_complex.ComplexZeroDef,
								chain_complex.ComplexDifferentialDef))
					})
			}))
	}),
})}

// GaloisCohomologyZero — For a module of the Galois group of the separable closure, evaluation at the empty tuple identifies the Galois cohomology in degree zero with the members of the module that the whole group fixes.
var GaloisCohomologyZero = galoisCohomologyZeroThm{family.Add(registry.ProofEntry{
	Name: "GaloisCohomologyZero",
	Key:  "prop_9a9a20813fdfe7ba",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). " +
			"∀K:set(A). " +
			"∀R:ring_ops(C). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"group_module(R, «G», N, act)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    galois_cohomology(R, M, K, N, act, 0), " +
			"    restrict_module(N, «invariants»), " +
			"    induced_map(λc:((num → permutation(A)) → B). c(«emptyTuple»)))",
		Abbrev: Abbrev{
			{Name: "galois", Text: "galois_cochain_complex(R, M, K, N, act)"},
			{Name: "cochains", Text: "group_cochain_complex(R, «G», N, act)"},
			{Name: "invariants", Text: "group_invariants(«G», N.carrier, act)"},
			{Name: "emptyTuple", Text: "λj:num. «G».one"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		K *Expr[Set[A]],
		R *Expr[RingOps[C]],
		N *Expr[ModuleOps[C, B]],
		act *Arrow2[Permutation[A], B, B],
		closed, subK, action Fact,
	) {
		type Cochain = Fun[Fun[Nat, Permutation[A]], B]
		ambient := a.TermAs[FieldOps[A]]("M")
		G := a.TermAs[GroupOps[Permutation[A]]]("«G»")
		Q := a.TermAs[ComplexOps[C, Cochain]]("«galois»")
		I := a.TermAs[ModuleOps[C, B]]("restrict_module(N, «invariants»)")
		eval := a.TermAs[Fun[Cochain, B]]("λc:((num → permutation(A)) → B). c(«emptyTuple»)")
		cycles := a.Have(
			"the two complexes have the same 0-cocycles",
			"cocycles(«galois», 0) = cocycles(«cochains», 0)",
			By(M, closed, subK, action, At(galoisZeroCocycles, ambient, K, R, N, act)))
		sameModule := a.Have(
			"the two modules of 0-cocycles are one",
			"restrict_module(complex_module(«galois», 0), cocycles(«galois», 0)) = "+
				"restrict_module(complex_module(«cochains», 0), cocycles(«cochains», 0))",
			cycles.Rw(),
			Simp(
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(module_record.RestrictModuleDef),
				Fwd(GaloisCochainComplexDef),
				Fwd(chain_complex.ComplexAddDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(chain_complex.ComplexNegDef),
				Fwd(chain_complex.ComplexSmulDef)),
			Basic())
		iso := a.Have(
			"evaluation at the empty tuple is an isomorphism from the 0-cocycles onto the invariants",
			"module_isomorphism(R, "+
				"    restrict_module(complex_module(«galois», 0), cocycles(«galois», 0)), "+
				"    restrict_module(N, «invariants»), "+
				"    λc:((num → permutation(A)) → B). c(«emptyTuple»))",
			sameModule.Rw(),
			By(action, group_cohomology.GroupCohomologyZero.At(R, G, N, act)))
		a.Show(
			"the isomorphism passes to the cohomology in degree zero",
			Simp(Fwd(GaloisCohomologyDef)),
			By(iso, At(cochain_complex.CohomologyZeroInducedIsomorphism, R, Q, I, eval)))
	}),
})}
