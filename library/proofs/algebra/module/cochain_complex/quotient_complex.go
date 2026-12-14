// quotient_complex.go — subcomplexes of a cochain complex, the complex a
// family of subsets carries with the operations of Q, and the quotient
// of a complex by a family of subsets, one in each degree, on a graded
// host: a class of degree n is a family of cosets that holds a coset of
// N(n) at n and N(m) itself at every other degree, so each degree has its
// own zero. The projection carries a vector to its class, and a map of
// complexes that carries the subsets into each other induces a map of the
// quotients. By a subcomplex, the quotient is a cochain complex and both
// maps are cochain maps (QuotientCochainComplex).

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CochainSubcomplexDef — `cochain_subcomplex(R, Q, N)`: N is a subcomplex
// of the cochain complex Q, a submodule of each degree that the coboundary
// carries into the next.
var CochainSubcomplexDef = cochainSubcomplexDefThm{family.Define(registry.DefEntry{
	Name:  "CochainSubcomplexDef",
	Key:   "prop_edbd82b0659cf612",
	Const: "cochain_subcomplex",
	Type:  "ring_ops(A) → complex_ops(A, B) → (num → set(B)) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)). " +
			"    cochain_subcomplex(R, Q, N) ⇔ " +
			"    cochain_complex(R, Q) ∧ " +
			"    (∀n:num. submodule(R, complex_module(Q, n), N(n))) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ N(n) ⇒ Q.d(n, u) ∈ N(n + 1))",
	},
	Deps: []registry.EntryLike{CochainComplex},
	Reading: "The predicate holds cochain_complex(R, Q), so a subcomplex is one " +
		"of a cochain complex and a statement about it asks nothing more of Q. The " +
		"quotient of Q by a subcomplex is a cochain complex (QuotientCochainComplex).",
})}

// SubcomplexDef — `subcomplex(Q, N)`: the complex with the operations and
// coboundary of Q on the degrees N(n).
var SubcomplexDef = subcomplexDefThm{family.Define(registry.DefEntry{
	Name:  "SubcomplexDef",
	Key:   "prop_196e12fb5342251f",
	Const: "subcomplex",
	Type:  "complex_ops(A, B) → (num → set(B)) → complex_ops(A, B)",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀N:(num → set(B)). " +
			"    subcomplex(Q, N) = pack_complex(Q.add, Q.zero, Q.neg, Q.smul, N, Q.d)",
	},
	Reading: "Nothing is asked of N here: when N is a subcomplex of a cochain " +
		"complex Q, cochain_subcomplex(R, Q, N), it is a cochain complex included " +
		"in Q by a cochain map (cohomology_long_exact.SubcomplexCochainComplex).",
})}

// QuotientComplexDef — `quotient_complex(Q, N)`: the complex of the cosets
// of N(n) in Q.terms(n), on the host num → set(B).
var QuotientComplexDef = quotientComplexDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexDef",
	Key:   "prop_96583e9d4fc85db0",
	Const: "quotient_complex",
	Type:  "complex_ops(A, B) → (num → set(B)) → complex_ops(A, num → set(B))",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀N:(num → set(B)). " +
			"    quotient_complex(Q, N) = " +
			"    pack_complex(λγ:(num → set(B)). λδ:(num → set(B)). λm:num. set_mul(Q.add, γ(m), δ(m)), " +
			"        λm:num. N(m), " +
			"        λγ:(num → set(B)). λm:num. set_inv(Q.neg, γ(m)), " +
			"        λr:A. λγ:(num → set(B)). λm:num. quotient_smul(Q.add, Q.smul, N(m), r, γ(m)), " +
			"        λn:num. " +
			"            {γ:(num → set(B)) | " +
			"                γ(n) ∈ left_cosets(Q.add, Q.terms(n), N(n)) ∧ (∀m:num. m ≠ n ⇒ γ(m) = N(m))}, " +
			"        λn:num. λγ:(num → set(B)). λm:num. " +
			"            COND(m = n + 1, set_mul(Q.add, image(Q.d(n), γ(n)), N(n + 1)), N(m)))",
	},
	Reading: "A class of degree n is read at n; at every other degree it holds N " +
		"there, the zero of that degree, since one complex record has one zero. The " +
		"coboundary sends the coset at n to the coset of its image at n + 1, the set " +
		"product with N(n + 1) choosing no representative. It is a cochain complex when " +
		"N is a subcomplex of Q, cochain_subcomplex(R, Q, N); nothing is asked of N here.",
})}

// QuotientComplexClassDef — `quotient_complex_class(Q, N, n, u)`: the class
// of a vector of degree n in the quotient complex.
var QuotientComplexClassDef = quotientComplexClassDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexClassDef",
	Key:   "prop_cb5edc22ccb10e92",
	Const: "quotient_complex_class",
	Type:  "complex_ops(A, B) → (num → set(B)) → num → B → num → set(B)",
	Equations: []string{
		"∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num. ∀u:B. " +
			"    quotient_complex_class(Q, N, n, u) = λm:num. COND(m = n, left_coset(Q.add, u, N(n)), N(m))",
	},
	Reading: "As n varies, quotient_complex_class(Q, N) is the " +
		"projection of Q onto quotient_complex(Q, N), degree by degree.",
})}

// QuotientComplexMapDef — `quotient_complex_map(Q', N', g, n, γ)`: the map of
// quotient complexes that a map g of the underlying complexes induces.
var QuotientComplexMapDef = quotientComplexMapDefThm{family.Define(registry.DefEntry{
	Name:  "QuotientComplexMapDef",
	Key:   "prop_ed7accc2ad020b6d",
	Const: "quotient_complex_map",
	Type: "complex_ops(A, C) → " +
		"(num → set(C)) → " +
		"(num → B → C) → " +
		"num → " +
		"(num → set(B)) → " +
		"num → " +
		"set(C)",
	Equations: []string{
		"∀Q':complex_ops(A, C). ∀N':(num → set(C)). ∀g:(num → B → C). ∀n:num. ∀γ:(num → set(B)). " +
			"    quotient_complex_map(Q', N', g, n, γ) = λm:num. set_mul(Q'.add, image(g(m), γ(m)), N'(m))",
	},
	Reading: "Each degree's coset is carried by g and widened by N' there, " +
		"so a g that carries N(m) into N'(m) sends the zero of every degree to the " +
		"zero there. Only the target complex is an argument, as for cohomology_map.",
})}

// QuotientDegreeProjection — for a submodule N(j) of each degree module,
// taking classes in degree n is linear and onto with kernel N(n).
// Evaluation at n identifies the padded degree with the ordinary
// quotient and the class map with its projection.
var QuotientDegreeProjection = quotientDegreeProjectionThm{family.Add(registry.ProofEntry{
	Name: "QuotientDegreeProjection",
	Key:  "prop_2ade957bbdf67a0a",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num.",
		Hypotheses: []string{
			"∀j:num. module_on(R, complex_module(Q, j))",
			"∀j:num. submodule(R, complex_module(Q, j), N(j))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(Q, n), " +
			"    «paddedDegree»(n), " +
			"    quotient_complex_class(Q, N, n)) ∧ " +
			"image(quotient_complex_class(Q, N, n), Q.terms(n)) = quotient_complex(Q, N).terms(n) ∧ " +
			"group_kernel(quotient_complex(Q, N).zero, Q.terms(n), quotient_complex_class(Q, N, n)) = N(n)",
		Abbrev: Abbrev{
			{Name: "degreeQuotient", Text: "λj:num. quotient_module(complex_module(Q, j), N(j))"},
			{Name: "padCoset", Text: "λj:num. λs:set(B). λm:num. COND(m = j, s, N(m))"},
			{Name: "supportedDegree", Text: "λj:num. " +
				"    mk_module( " +
				"        λγ:(num → set(B)). λδ:(num → set(B)). λm:num. «degreeQuotient»(m).add(γ(m), δ(m)), " +
				"        λm:num. «degreeQuotient»(m).zero, " +
				"        λγ:(num → set(B)). λm:num. «degreeQuotient»(m).neg(γ(m)), " +
				"        λr:A. λγ:(num → set(B)). λm:num. «degreeQuotient»(m).smul(r, γ(m)), " +
				"        {γ:(num → set(B)) | " +
				"            γ(j) ∈ «degreeQuotient»(j).carrier ∧ " +
				"            (∀m:num. m ≠ j ⇒ γ(m) = «degreeQuotient»(m).zero)})"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			degreeRecord := ctx.Lemma("∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num. "+
				"    «paddedDegree»(n) = «supportedDegree»(n)",
				func(a *Argument, Q *Expr[ComplexOps[A, B]], N *Arrow[Nat, Set[B]], n *Expr[Nat]) {
					a.Show(
						"the packed operations are the degreewise coset operations",
						Simp(
							Fwd(QuotientComplexDef),
							Fwd(chain_complex.ComplexModuleDef),
							Fwd(submodule.QuotientModuleDef),
							Fwd(module_record.ModAddDef),
							Fwd(module_record.ModNegDef),
							Fwd(module_record.ModSmulDef),
							Fwd(module_record.ModCarrierDef)),
						Basic(),
						Congr(),
						Basic(),
					)
				})
			readDegree := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num.",
				Hypotheses: []string{
					"∀j:num. module_on(R, complex_module(Q, j))",
					"∀j:num. submodule(R, complex_module(Q, j), N(j))",
				},
				Conclusion: "module_isomorphism(R, " +
					"    «paddedDegree»(n), " +
					"    «degreeQuotient»(n), " +
					"    λγ:(num → set(B)). γ(n)) ∧ " +
					"module_homomorphism(R, «degreeQuotient»(n), «paddedDegree»(n), «padCoset»(n))",
			}, func(
				a *Argument,
				R *Expr[RingOps[A]],
				Q *Expr[ComplexOps[A, B]],
				N *Arrow[Nat, Set[B]],
				n *Expr[Nat],
				degrees, submodules Fact,
			) {
				modules := a.Have(
					"every ordinary quotient degree is a module",
					"∀j:num. module_on(R, «degreeQuotient»(j))",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Show(
							"the quotient of the original degree by N there",
							By(
								submodules.At(j),
								degrees.At(j),
								submodule.QuotientModuleOn.At(
									R, b.TermAs[ModuleOps[A, B]]("complex_module(Q, j)"), b.TermAs[Set[B]]("N(j)"))))
					}))
				supported := a.Have(
					"evaluation and padding give the maps of a supported degree",
					"module_isomorphism(R, «supportedDegree»(n), «degreeQuotient»(n), λγ:(num → set(B)). γ(n)) ∧ "+
						"module_homomorphism(R, "+
						"    «degreeQuotient»(n), "+
						"    «supportedDegree»(n), "+
						"    λs:set(B). λm:num. COND(m = n, s, «degreeQuotient»(m).zero))",
					By(
						modules,
						SupportedCochainModule.At(R, a.TermAs[Fun[Nat, ModuleOps[A, Set[B]]]]("«degreeQuotient»"), n)))
				rules := a.Simplified(
					supported,
					Fwd(submodule.QuotientModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModNegDef),
					Fwd(module_record.ModSmulDef),
					Fwd(module_record.ModCarrierDef),
					Fwd(chain_complex.ComplexModuleDef))
				a.Show(
					"the padded quotient degree has these same evaluation and padding maps",
					Simp(
						Fwd(degreeRecord),
						Fwd(submodule.QuotientModuleDef),
						Fwd(module_record.ModAddDef),
						Fwd(module_record.ModZeroDef),
						Fwd(module_record.ModNegDef),
						Fwd(module_record.ModSmulDef),
						Fwd(module_record.ModCarrierDef),
						Fwd(chain_complex.ComplexModuleDef)),
					By(rules))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				R *Expr[RingOps[A]],
				Q *Expr[ComplexOps[A, B]],
				N *Arrow[Nat, Set[B]],
				n *Expr[Nat],
				degrees, submodules Fact,
			) {
				padClass := a.Have(
					"a class pads the corresponding ordinary coset",
					"quotient_complex_class(Q, N, n) = "+
						"(λs:set(B). λm:num. «padCoset»(n, s, m)) ∘ coset_map(Q.add, N(n))",
					Simp(Fwd(QuotientComplexClassDef), Fwd(group.CosetMapDef), Fwd(functions.ComposeApply)),
					Basic(),
				)
				evaluateClass := a.Have(
					"evaluation of a class recovers that coset",
					"(λγ:(num → set(B)). γ(n)) ∘ quotient_complex_class(Q, N, n) = coset_map(Q.add, N(n))",
					Simp(Fwd(QuotientComplexClassDef), Fwd(group.CosetMapDef), Fwd(functions.ComposeApply)),
					Basic(),
				)
				originalDegree := degrees.At(n)
				submoduleAt := submodules.At(n)
				transport := a.Have(
					"evaluation and padding identify the two degree modules",
					"module_isomorphism(R, «paddedDegree»(n), «degreeQuotient»(n), λγ:(num → set(B)). γ(n)) ∧ "+
						"module_homomorphism(R, "+
						"    «degreeQuotient»(n), "+
						"    «paddedDegree»(n), "+
						"    λs:set(B). λm:num. «padCoset»(n, s, m))",
					By(degrees, submodules, At(readDegree, R, Q, N, n)),
				)
				coordinateMaps := a.Conjuncts(
					transport,
					"evaluation is an isomorphism",
					"padding is linear")
				cosetLinear := a.Have(
					"the ordinary coset map is linear",
					"module_homomorphism(R, complex_module(Q, n), «degreeQuotient»(n), coset_map(Q.add, N(n)))",
					By(
						originalDegree,
						submoduleAt,
						module_homomorphism.ProjectionHom.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[Set[B]]("N(n)"))),
				)
				classLinear := a.Have(
					"padding the ordinary coset map gives the class projection",
					"module_homomorphism(R, complex_module(Q, n), «paddedDegree»(n), quotient_complex_class(Q, N, n))",
					Simp(Fwd(padClass)),
					By(
						cosetLinear,
						coordinateMaps[1],
						module_homomorphism.HomCompose.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[ModuleOps[A, Set[B]]]("«degreeQuotient»(n)"),
							a.TermAs[ModuleOps[A, Fun2[Nat, B, Bool]]]("«paddedDegree»(n)"),
							a.TermAs[Fun2[B, B, Bool]]("coset_map(Q.add, N(n))"),
							a.TermAs[Fun3[Set[B], Nat, B, Bool]]("λs:set(B). λm:num. «padCoset»(n, s, m)"))),
				)
				evaluationLaws := a.Unfolded(coordinateMaps[0], module_homomorphism.ModuleIsomorphismDef)
				evaluationParts := a.Conjuncts(
					evaluationLaws,
					"evaluation is linear",
					"evaluation is injective on its degree",
					"evaluation is onto")
				cosetOnto := a.Have(
					"the ordinary coset map is onto",
					"image(coset_map(Q.add, N(n)), complex_module(Q, n).carrier) = «degreeQuotient»(n).carrier",
					By(
						originalDegree,
						submoduleAt,
						submodule.QuotientProjectionAdditive.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[Set[B]]("N(n)")),
						submodule.QuotientModuleDef.At(
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[Set[B]]("N(n)")),
						module_record.ModCarrierDef,
						chain_complex.ComplexModuleDef),
				)
				sourceIdentity := a.Have(
					"the identity preserves the original degree module",
					"module_isomorphism(R, complex_module(Q, n), complex_module(Q, n), identity_map)",
					By(
						originalDegree,
						module_homomorphism.IsomorphismIdentity.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"))),
				)
				square := a.Have(
					"the projection square commutes under evaluation",
					Statement{
						Binders: "∀x:B.",
						Hypotheses: []string{
							"x ∈ complex_module(Q, n).carrier",
						},
						Conclusion: "(λγ:(num → set(B)). γ(n))(quotient_complex_class(Q, N, n, x)) = " +
							"coset_map(Q.add, N(n), identity_map(x))",
					},
					By(evaluateClass, functions.ComposeApply, functions.IdentityApply),
				)
				classOnto := a.Have(
					"the padded class map is onto by evaluation",
					"image(quotient_complex_class(Q, N, n), complex_module(Q, n).carrier) = «paddedDegree»(n).carrier",
					By(
						classLinear,
						sourceIdentity,
						coordinateMaps[0],
						square,
						cosetOnto,
						module_homomorphism.OntoAcrossIsomorphisms.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[ModuleOps[A, Fun2[Nat, B, Bool]]]("«paddedDegree»(n)"),
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[ModuleOps[A, Set[B]]]("«degreeQuotient»(n)"),
							a.TermAs[Fun3[B, Nat, B, Bool]]("quotient_complex_class(Q, N, n)"),
							a.TermAs[Fun2[B, B, Bool]]("coset_map(Q.add, N(n))"),
							a.TermAs[Fun[B, B]]("identity_map"),
							a.TermAs[Fun2[Fun2[Nat, B, Bool], B, Bool]]("λγ:(num → set(B)). γ(n)"))),
				)
				classIn := a.Have(
					"classes land in the padded degree",
					Statement{
						Binders: "∀u:B.",
						Hypotheses: []string{
							"u ∈ complex_module(Q, n).carrier",
						},
						Conclusion: "quotient_complex_class(Q, N, n, u) ∈ «paddedDegree»(n).carrier",
					},
					By(module_homomorphism.HomIn.Read(classLinear)),
				)
				cosetKernel := a.Have(
					"the ordinary coset map has kernel N in degree n",
					"group_kernel(«degreeQuotient»(n).zero, complex_module(Q, n).carrier, coset_map(Q.add, N(n))) = "+
						"N(n)",
					Simp(Fwd(submodule.QuotientModuleDef), Fwd(module_record.ModZeroDef)),
					By(
						originalDegree,
						submoduleAt,
						module_homomorphism.ProjectionKernel.At(
							R,
							a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
							a.TermAs[Set[B]]("N(n)"))),
				)
				kernelUnderEvaluation := a.Have(
					"injective evaluation preserves the kernel",
					"group_kernel(«paddedDegree»(n).zero, "+
						"    complex_module(Q, n).carrier, "+
						"    quotient_complex_class(Q, N, n)) = "+
						"group_kernel(«degreeQuotient»(n).zero, "+
						"    complex_module(Q, n).carrier, "+
						"    (λγ:(num → set(B)). γ(n)) ∘ quotient_complex_class(Q, N, n))",
					By(
						classIn,
						evaluationParts[0],
						evaluationParts[1],
						module_homomorphism.KernelComposeInjective.At(
							R,
							a.TermAs[ModuleOps[A, Fun2[Nat, B, Bool]]]("«paddedDegree»(n)"),
							a.TermAs[ModuleOps[A, Set[B]]]("«degreeQuotient»(n)"),
							a.TermAs[Set[B]]("complex_module(Q, n).carrier"),
							a.TermAs[Fun3[B, Nat, B, Bool]]("quotient_complex_class(Q, N, n)"),
							a.TermAs[Fun2[Fun2[Nat, B, Bool], B, Bool]]("λγ:(num → set(B)). γ(n)"))),
				)
				a.Show(
					"the padded projection is linear and onto with kernel N in degree n",
					kernelUnderEvaluation.Simp(Fwd(evaluateClass)),
					By(
						classLinear,
						classOnto,
						cosetKernel,
						kernelUnderEvaluation,
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						QuotientComplexDef,
						chain_complex.ComplexZeroDef,
						submodule.QuotientModuleDef,
						module_record.ModZeroDef),
				)
			})
		}),
})}

// QuotientCochainComplex constructs the quotient of a cochain complex by a
// subcomplex. Taking classes is a cochain map onto the quotient, with the
// subcomplex as its degreewise kernel. A cochain map preserving the
// subcomplexes induces the map taking a class to the class of its image.
var QuotientCochainComplex = quotientCochainComplexThm{family.Add(registry.ProofEntry{
	Name: "QuotientCochainComplex",
	Key:  "prop_d67a44b8fe60dad3",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)).",
		Hypotheses: []string{
			"cochain_subcomplex(R, Q, N)",
		},
		Conclusion: "cochain_complex(R, quotient_complex(Q, N)) ∧ " +
			"cochain_map(R, Q, quotient_complex(Q, N), λn:num. quotient_complex_class(Q, N, n)) ∧ " +
			"(∀n:num. " +
			"    image(quotient_complex_class(Q, N, n), Q.terms(n)) = quotient_complex(Q, N).terms(n)) ∧ " +
			"(∀n:num. " +
			"    group_kernel(quotient_complex(Q, N).zero, Q.terms(n), quotient_complex_class(Q, N, n)) = " +
			"    N(n)) ∧ " +
			"(∀Q':complex_ops(A, C). ∀N':(num → set(C)). ∀g:(num → B → C). " +
			"    cochain_subcomplex(R, Q', N') ∧ " +
			"    cochain_map(R, Q, Q', g) ∧ " +
			"    (∀n:num. ∀u:B. u ∈ N(n) ⇒ g(n, u) ∈ N'(n)) ⇒ " +
			"    cochain_map(R, " +
			"        quotient_complex(Q, N), " +
			"        quotient_complex(Q', N'), " +
			"        λn:num. quotient_complex_map(Q', N', g, n)) ∧ " +
			"    (∀n:num. ∀u:B. " +
			"        u ∈ Q.terms(n) ⇒ " +
			"        quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
			"        quotient_complex_class(Q', N', n, g(n, u))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			mapCoset := quotientCosetImage(ctx)
			differentialClass := ctx.Lemma(Statement{
				Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀N:(num → set(B)). ∀n:num. ∀u:B.",
				Hypotheses: []string{
					"cochain_subcomplex(R, Q, N)",
					"u ∈ Q.terms(n)",
				},
				Conclusion: "quotient_complex(Q, N).d(n, quotient_complex_class(Q, N, n, u)) = " +
					"quotient_complex_class(Q, N, n + 1, Q.d(n, u))",
			},
				func(
					a *Argument,
					R *Expr[RingOps[A]],
					Q *Expr[ComplexOps[A, B]],
					N *Arrow[Nat, Set[B]],
					n *Expr[Nat],
					u *Expr[B],
					given Fact,
				) {
					input := a.Conjuncts(
						given,
						"N is a subcomplex",
						"u lies in degree n")
					subcomplex := a.Unfolded(input[0], CochainSubcomplexDef)
					subcomplexLaws := a.Conjuncts(
						subcomplex,
						"Q is a cochain complex",
						"N is a submodule in each degree",
						"d preserves N")
					imageCoset := a.Have(
						"the image of the degree-n coset widens to the coset of the coboundary",
						"set_mul(Q.add, image(Q.d(n), left_coset(Q.add, u, N(n))), N(n + 1)) = "+
							"left_coset(Q.add, Q.d(n, u), N(n + 1))",
						By(
							At(subcomplexLaws[2], n),
							At(subcomplexLaws[1], n),
							At(subcomplexLaws[1], a.TermAs[Nat]("n + 1")),
							input[1],
							At(CochainCoboundaryHom.Read(subcomplexLaws[0]), n),
							At(
								ctx.AtTypeVars(mapCoset, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
								R,
								a.TermAs[ModuleOps[A, B]]("complex_module(Q, n)"),
								a.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1)"),
								a.TermAs[Set[B]]("N(n)"),
								a.TermAs[Set[B]]("N(n + 1)"),
								a.TermAs[Fun[B, B]]("Q.d(n)"),
								u),
							chain_complex.ComplexModuleDef),
					)
					a.Show(
						"the quotient coboundary pads that coset at n + 1",
						Funext(),
						StripQuant(),
						Simp(
							Fwd(QuotientComplexDef),
							Fwd(QuotientComplexClassDef),
							Fwd(chain_complex.ComplexDifferentialDef)),
						By(imageCoset),
					)
				})
			linearOnClasses := linearOnQuotientClasses(ctx)
			return ctx.Theorem(headline, func(a *Argument, R *Expr[RingOps[A]], Q *Expr[ComplexOps[A, B]],
				N *Arrow[Nat, Set[B]], sub Fact) {
				source := a.Conjuncts(
					a.Unfolded(sub, CochainSubcomplexDef),
					"Q is a cochain complex",
					"N consists of submodules",
					"the differential preserves N")
				classes := a.Have(
					"each class projection is linear and onto with kernel N",
					"∀n:num. "+
						"    module_homomorphism(R, "+
						"        complex_module(Q, n), "+
						"        «paddedDegree»(n), "+
						"        quotient_complex_class(Q, N, n)) ∧ "+
						"    image(quotient_complex_class(Q, N, n), Q.terms(n)) = quotient_complex(Q, N).terms(n) ∧ "+
						"    group_kernel(quotient_complex(Q, N).zero, Q.terms(n), quotient_complex_class(Q, N, n)) = N(n)",
					By(CochainModules.Read(source[0]), source[1], At(QuotientDegreeProjection, R, Q, N)))
				dOnClasses := a.Have(
					"the quotient differential takes the class of u to the class of d(u)",
					Statement{
						Binders:    "∀n:num. ∀u:B.",
						Hypotheses: []string{"u ∈ Q.terms(n)"},
						Conclusion: "quotient_complex(Q, N).d(n, quotient_complex_class(Q, N, n, u)) = " +
							"quotient_complex_class(Q, N, n + 1, Q.d(n, u))",
					},
					By(
						sub,
						At(ctx.AtTypeVars(differentialClass, TypeBinder.BindA[A](), TypeBinder.BindB[B]()), R, Q, N)))
				linearD := a.Have(
					"the differential descends linearly between quotient degrees",
					"∀n:num. "+
						"    module_homomorphism(R, «paddedDegree»(n), «paddedDegree»(n + 1), quotient_complex(Q, N).d(n))",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						next := b.TermAs[Nat]("n + 1")
						b.Show(
							"the square on classes induces the linear map",
							By(
								CochainModules.Read(source[0]),
								source[1],
								dOnClasses.At(n),
								At(CochainCoboundaryHom.Read(source[0]), n),
								At(
									ctx.AtTypeVars(
										linearOnClasses, TypeBinder.BindA[A](), TypeBinder.BindB[B](), TypeBinder.BindC[B]()),
									R,
									Q,
									N,
									Q,
									N,
									n,
									next,
									b.TermAs[Fun[B, B]]("Q.d(n)"),
									b.TermAs[Fun3[Fun2[Nat, B, Bool], Nat, B, Bool]]("quotient_complex(Q, N).d(n)"))))
					}))
				representatives := a.Have(
					"every quotient vector has a representative in its degree",
					Statement{
						Binders:    "∀n:num. ∀γ:(num → set(B)).",
						Hypotheses: []string{"γ ∈ quotient_complex(Q, N).terms(n)"},
						Conclusion: "∃u:B. u ∈ Q.terms(n) ∧ γ = quotient_complex_class(Q, N, n, u)",
					},
					Derive(func(b *Argument) {
						n, γ := b.FixAs[Nat]("n"), b.FixAs[Fun[Nat, Set[B]]]("γ")
						in := b.Assume()
						b.Show(
							"membership in the image gives a representative",
							By(
								in,
								classes.At(n),
								set_basic.InImage.At(b.TermAs[Fun[B, Fun[Nat, Set[B]]]]("quotient_complex_class(Q, N, n)"),
									b.TermAs[Set[B]]("Q.terms(n)"), γ)))
					}))
				dIn := CochainCoboundaryIn.Read(source[0])
				classZero := a.Have(
					"the class of the original zero is the quotient zero",
					"∀n:num. quotient_complex_class(Q, N, n, Q.zero) = quotient_complex(Q, N).zero",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						proj := b.Have(
							"the class map in this degree is linear",
							"module_homomorphism(R, complex_module(Q, n), «paddedDegree»(n), quotient_complex_class(Q, N, n))",
							By(classes.At(n)))
						b.Show(
							"the class projection preserves zero",
							By(module_homomorphism.HomZero.Read(proj), chain_complex.ComplexModuleDef))
					}))
				dSquared := a.Have(
					"the quotient differential squares to zero",
					Statement{
						Binders:    "∀n:num. ∀γ:(num → set(B)).",
						Hypotheses: []string{"γ ∈ quotient_complex(Q, N).terms(n)"},
						Conclusion: "quotient_complex(Q, N).d(n + 1, quotient_complex(Q, N).d(n, γ)) = " +
							"quotient_complex(Q, N).zero",
					},
					Derive(func(b *Argument) {
						n, γ := b.FixAs[Nat]("n"), b.FixAs[Fun[Nat, Set[B]]]("γ")
						in := b.Assume()
						u, representation := b.UnpackAs[B](GroupPremises(in, representatives.At(n, γ)), "u")
						rep := b.Conjuncts(
							representation,
							"u lies in degree n",
							"γ is the class of u")
						next := b.TermAs[Nat]("n + 1")
						b.Show(
							"two quotient differentials give the class of the original double differential",
							By(
								rep[1],
								rep[0],
								dOnClasses.At(n, u),
								At(dIn, n, u),
								dOnClasses.At(next, b.TermAs[B]("Q.d(n,u)")),
								classZero.At(b.TermAs[Nat]("n + 1 + 1")),
								At(CochainCoboundaryTwice.Read(source[0]), n, u)))
					}))
				modules := a.Have(
					"each quotient degree is a module",
					"∀n:num. module_on(R, «paddedDegree»(n))",
					Derive(func(b *Argument) {
						n := b.FixAs[Nat]("n")
						d := b.Have(
							"the quotient differential is a homomorphism from this degree",
							"module_homomorphism(R, «paddedDegree»(n), «paddedDegree»(n + 1), quotient_complex(Q, N).d(n))",
							By(linearD.At(n)))
						b.Show(
							"the source of the differential is a module",
							By(module_homomorphism.HomSource.Read(d)))
					}))
				a.Show(
					"the quotient and its maps",
					SplitConjAll(
						Case(
							"the quotient is a cochain complex",
							By(modules, linearD, dSquared, CochainComplex)),
						Case(
							"the class projections commute with the coboundary",
							By(classes, dOnClasses, CochainMapDef)),
						Case(
							"the class projections are onto",
							By(classes)),
						Case(
							"the class projection kernels are the given submodules",
							By(classes)),
						Case(
							"a cochain map preserving the subcomplexes descends",
							Derive(func(b *Argument) {
								QPrime := b.FixAs[ComplexOps[A, C]]("Q'")
								NPrime := b.FixAs[Fun[Nat, Set[C]]]("N'")
								g := b.FixAs[Fun2[Nat, B, C]]("g")
								given := b.Conjuncts(
									b.Assume(),
									"the target subcomplex",
									"g is a cochain map",
									"g preserves the subcomplexes")
								mapLaws := b.Conjuncts(
									b.Unfolded(given[1], CochainMapDef),
									"g is linear in each degree",
									"g commutes with the original differentials")
								target := b.Conjuncts(
									b.Unfolded(given[0], CochainSubcomplexDef),
									"Q' is a cochain complex",
									"N' consists of submodules",
									"the target differential preserves N'")
								degreeMaps := b.Have(
									"the induced maps are linear and carry classes to classes of images",
									"∀n:num. "+
										"    module_homomorphism(R, "+
										"        «paddedDegree»(n), "+
										"        complex_module(quotient_complex(Q', N'), n), "+
										"        quotient_complex_map(Q', N', g, n)) ∧ "+
										"    (∀u:B. "+
										"        u ∈ Q.terms(n) ⇒ "+
										"        quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = "+
										"        quotient_complex_class(Q', N', n, g(n, u)))",
									Derive(func(c *Argument) {
										n := c.FixAs[Nat]("n")
										c.Show(
											"the map in degree n descends because g preserves the subcomplexes",
											By(source[1], target[1], mapLaws[0], given[2], QuotientDegreeMap.At(R, Q, N, QPrime, NPrime, g, n)))
									}))
								onClasses := b.Have(
									"the induced map takes each class to the class of its image",
									Statement{
										Binders:    "∀n:num. ∀u:B.",
										Hypotheses: []string{"u ∈ Q.terms(n)"},
										Conclusion: "quotient_complex_map(Q', N', g, n, quotient_complex_class(Q, N, n, u)) = " +
											"quotient_complex_class(Q', N', n, g(n, u))",
									},
									By(degreeMaps))
								targetD := b.Have(
									"the target quotient differential sends classes to classes of coboundaries",
									Statement{
										Binders:    "∀n:num. ∀v:C.",
										Hypotheses: []string{"v ∈ Q'.terms(n)"},
										Conclusion: "quotient_complex(Q', N').d(n, quotient_complex_class(Q', N', n, v)) = " +
											"quotient_complex_class(Q', N', n + 1, Q'.d(n, v))",
									},
									By(
										given[0],
										At(
											ctx.AtTypeVars(differentialClass, TypeBinder.BindA[A](), TypeBinder.BindB[C]()),
											R,
											QPrime,
											NPrime)))
								square := b.Have(
									"the induced map commutes with the quotient differential",
									Statement{
										Binders:    "∀n:num. ∀γ:(num → set(B)).",
										Hypotheses: []string{"γ ∈ quotient_complex(Q,N).terms(n)"},
										Conclusion: "quotient_complex_map(Q',N',g,n+1,quotient_complex(Q,N).d(n,γ)) = " +
											"quotient_complex(Q',N').d(n,quotient_complex_map(Q',N',g,n,γ))",
									},
									Derive(func(c *Argument) {
										n, γ := c.FixAs[Nat]("n"), c.FixAs[Fun[Nat, Set[B]]]("γ")
										in := c.Assume()
										u, representation := c.UnpackAs[B](GroupPremises(in, representatives.At(n, γ)), "u")
										rep := c.Conjuncts(
											representation,
											"u lies in degree n",
											"γ is the class of u")
										c.Show(
											"the two paths give the classes of equal original vectors",
											By(
												rep[1],
												rep[0],
												mapLaws[1].At(n, u),
												dOnClasses.At(n, u),
												onClasses.At(n, u),
												At(dIn, n, u),
												At(CochainMapIn.Read(given[1]), n, u),
												onClasses.At(c.TermAs[Nat]("n + 1"), c.TermAs[B]("Q.d(n,u)")),
												targetD.At(n, c.TermAs[C]("g(n,u)"))))
									}))
								b.Show(
									"the induced map is a cochain map with the stated action on classes",
									SplitConj(
										Case(
											"linearity and the coboundary square give a cochain map",
											By(degreeMaps, square, CochainMapDef)),
										Case(
											"the formula on classes",
											By(onClasses))))
							}))))
			})
		}),
})}
