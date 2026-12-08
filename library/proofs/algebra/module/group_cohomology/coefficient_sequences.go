package group_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupCochainMapDifferential — composing with a homomorphism of modules of
// G commutes with the coboundary, for any function with values in the
// source module: on a tuple f carries the leading action and the signed face
// sum to their images, and off the tuples both coboundaries are zero.
var GroupCochainMapDifferential = groupCochainMapDifferentialThm{family.Add(registry.ProofEntry{
	Name: "GroupCochainMapDifferential",
	Key:  "prop_f4941803fe1fd658",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀X:module_ops(A, B). " +
			"∀Y:module_ops(A, D). " +
			"∀a:(C → B → B). " +
			"∀b:(C → D → D). " +
			"∀f:(B → D). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, X, a, Y, b, f)",
			"∀u:(num → C). c(u) ∈ X.carrier",
		},
		Conclusion: "f ∘ group_cochain_complex(R, G, X, a).d(n, c) = " +
			"group_cochain_complex(R, G, Y, b).d(n, f ∘ c)",
		Abbrev: Abbrev{
			{Name: "headTerm", Text: "a(t(0), c(tuple_drop(1, t)))"},
			{Name: "tailValue", Text: "c(tuple_drop(1, t))"},
			{Name: "faceValues", Text: "λj:num. c(group_tuple_face(G, n, j, t))"},
			{Name: "signs", Text: "λj:num. alternating_sign(R.one, R.neg, j + 1)"},
			{Name: "faceTerms", Text: "λj:num. " +
				"    X.smul(alternating_sign(R.one, R.neg, j + 1), c(group_tuple_face(G, n, j, t)))"},
			{Name: "faceSum", Text: "module_sum(X.add, X.zero, {j:num | j ≤ n}, «faceTerms»)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		X *Expr[ModuleOps[A, B]],
		Y *Expr[ModuleOps[A, D]],
		a *Arrow2[C, B, B],
		b *Arrow2[C, D, D],
		f *Arrow[B, D],
		n *Expr[Nat],
		c *Arrow[Fun[Nat, C], B],
		given Fact,
	) {
		parts := arg.Conjuncts(
			given,
			"f is a homomorphism of modules of G",
			"all values of c lie in X")
		hom, values := parts[0], parts[1]
		linear := group_module.GroupModuleHomLinear.Read(hom)
		arg.Do(Simp(
			Fwd(functions.ComposeApply),
			Fwd(GroupCochainComplexDef),
			Fwd(chain_complex.ComplexDifferentialDef)), Funext())
		arg.FixAs[Fun[Nat, C]]("t")
		arg.Cases(arg.Term("t ∈ group_tuples(G, n + 1)"))
		arg.When(
			"on the tuples, f carries the leading action and the signed face sum to their images",
			func(e *Argument, tuple Fact) {
				mod := module_homomorphism.HomSource.Read(linear)
				action := group_module.GroupModuleAction.Read(group_module.GroupModuleHomSource.Read(hom))
				firstIndex := e.Have(
					"a tuple of length n + 1 has a first entry",
					"0 < n + 1",
					ByArith())
				first := e.Have(
					"the first entry is a member of G",
					"t(0) ∈ G.carrier",
					BySets(tuple, firstIndex, GroupTuplesDef.At(G, e.TermAs[Nat]("n + 1"))))
				g := e.TermAs[C]("t(0)")
				tail := e.TermAs[Fun[Nat, C]]("tuple_drop(1, t)")
				headValue := e.TermAs[B]("«headTerm»")
				tailValue := e.TermAs[B]("«tailValue»")
				headIn := e.Have(
					"the action by the first entry gives a value in X",
					"«headTerm» ∈ X.carrier",
					By(first, At(values, tail), At(group_action.ActIn.Read(action), g, tailValue)))
				indices := e.TermAs[Set[Nat]]("{j:num | j ≤ n}")
				finite := e.Have(
					"the face indices are finite",
					"finite({j:num | j ≤ n})",
					By(num_segment.FiniteBelow.At(n)))
				signsIn := e.Have(
					"the alternating signs are scalars",
					"∀j:num. alternating_sign(R.one, R.neg, j + 1) ∈ R.carrier",
					By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(mod))))
				faceImages := e.Have(
					"f carries the signed face combination to the combination of the image values",
					"f(«faceSum») = "+
						"module_sum(Y.add, "+
						"    Y.zero, "+
						"    {j:num | j ≤ n}, "+
						"    λj:num. Y.smul(alternating_sign(R.one, R.neg, j + 1), f(c(group_tuple_face(G, n, j, t)))))",
					By(
						linear,
						finite,
						values,
						signsIn,
						module_homomorphism.HomCombination.At(
							R, X, Y, f, indices, e.TermAs[Fun[Nat, A]]("«signs»"), e.TermAs[Fun[Nat, B]]("«faceValues»"))))
				termsIn := e.Have(
					"every signed face value lies in X",
					"∀j:num. "+
						"    X.smul(alternating_sign(R.one, R.neg, j + 1), c(group_tuple_face(G, n, j, t))) ∈ X.carrier",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						face := d.TermAs[Fun[Nat, C]]("group_tuple_face(G, n, j, t)")
						d.Do(By(
							At(signsIn, j),
							At(values, face),
							At(module.SmulIn.Read(mod), d.TermAs[A]("alternating_sign(R.one, R.neg, j + 1)"), c.Apply(face))))
					}))
				sumIn := e.Have(
					"the finite sum of the signed values lies in X",
					"«faceSum» ∈ X.carrier",
					By(
						finite,
						termsIn,
						At(module.ModuleSumIn.Read(mod), indices, e.TermAs[Fun[Nat, B]]("«faceTerms»"))))
				headImage := e.Have(
					"f commutes with the leading action",
					"f(«headTerm») = b(t(0), f(«tailValue»))",
					By(first, At(values, tail), group_module.GroupModuleHomEquivariant.Read(hom)))
				e.Show(
					"apply additivity to the leading term and the face sum",
					Simp(Fwd(GroupCoboundaryDef)),
					By(
						tuple,
						headIn,
						sumIn,
						headImage,
						faceImages,
						At(module_homomorphism.HomAdd.Read(linear), headValue, e.TermAs[B]("«faceSum»"))))
			})
		arg.Otherwise(
			"outside the tuples, f takes the source zero to the target zero",
			func(e *Argument, offTuple Fact) {
				e.Show(
					"both differentials use their off-tuple value",
					Simp(Fwd(GroupCoboundaryDef)),
					By(offTuple, module_homomorphism.HomZero.Read(linear)))
			})
	}),
})}

// GroupCoefficientCochainMap — A homomorphism of modules of the group
// induces a cochain map of their cochain complexes, composing each cochain
// with it.
var GroupCoefficientCochainMap = groupCoefficientCochainMapThm{family.Add(registry.ProofEntry{
	Name: "GroupCoefficientCochainMap",
	Key:  "prop_4170324484678c5c",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀N:module_ops(A, D). " +
			"∀act':(C → D → D). " +
			"∀f:(B → D).",
		Hypotheses: []string{"group_module_homomorphism(R, G, M, act, N, act', f)"},
		Conclusion: "cochain_map(R, " +
			"    group_cochain_complex(R, G, M, act), " +
			"    group_cochain_complex(R, G, N, act'), " +
			"    λn:num. λc:((num → C) → B). λt:(num → C). f(c(t)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		mapsSupported := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). " +
				"∀M:module_ops(A, B). " +
				"∀N:module_ops(A, D). " +
				"∀f:(B → D). " +
				"∀S:set(E). " +
				"∀c:(E → B).",
			Hypotheses: []string{"module_homomorphism(R, M, N, f)", "c ∈ fun_module(M.zero, M.carrier, S)"},
			Conclusion: "(λt:E. f(c(t))) ∈ fun_module(N.zero, N.carrier, S)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, D]],
			f *Arrow[B, D],
			S *Expr[Set[E]],
			c *Arrow[E, B],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"f is linear",
				"c takes values in M and is zero off S")
			linear, supported := parts[0], parts[1]
			coordinates := a.Unfolded(supported, function_module.FunModuleDef)
			a.Show(
				"f takes each value into N and takes the zero off S to the target zero",
				Simp(Fwd(function_module.FunModuleDef)),
				BySets(
					coordinates,
					module_homomorphism.HomIn.Read(linear),
					module_homomorphism.HomZero.Read(linear)))
		})
		mapModule := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, D). ∀f:(B → D). ∀S:set(E).",
			Hypotheses: []string{"module_homomorphism(R, M, N, f)"},
			Conclusion: "module_homomorphism(R, " +
				"    function_module(M, S), " +
				"    function_module(N, S), " +
				"    λc:(E → B). λt:E. f(c(t)))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, D]],
			f *Arrow[B, D],
			S *Expr[Set[E]],
			linear Fact,
		) {
			sourceMod := module_homomorphism.HomSource.Read(linear)
			targetMod := module_homomorphism.HomTarget.Read(linear)
			sourceCarrier := function_module.FunModuleDef.At(
				a.TermAs[B]("M.zero"), a.TermAs[Set[B]]("M.carrier"), S)
			a.Show(
				"applying a linear map to all the values of a function is linear",
				Simp(Fwd(module_homomorphism.ModuleHomomorphismDef)),
				SplitConjAll(
					Case(
						"the source function space is a module",
						By(At(function_module.FunModuleOn.Read(sourceMod), S))),
					Case(
						"the target function space is a module",
						By(At(function_module.FunModuleOn.Read(targetMod), S))),
					Case(
						"composition sends supported functions to supported functions",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[E, B]]("u")
							supported := b.Assume()
							b.Do(By(linear, supported, At(mapsSupported, R, M, N, f, S, u)))
						})),
					Case(
						"a sum is carried to the sum of the images at every coordinate",
						Derive(func(b *Argument) {
							b.FixAs[Fun[E, B]]("u")
							b.FixAs[Fun[E, B]]("v")
							supported := b.Assume()
							b.Do(Funext())
							b.FixAs[E]("t")
							b.Do(Simp(Fwd(function_module.FunAddDef)), BySets(
								supported,
								sourceCarrier,
								At(module_homomorphism.HomAdd.Read(linear), b.TermAs[B]("u(t)"), b.TermAs[B]("v(t)"))))
						})),
					Case(
						"a multiple is carried to the multiple of its image at every coordinate",
						Derive(func(b *Argument) {
							r := b.FixAs[A]("r")
							b.FixAs[Fun[E, B]]("u")
							given := b.Assume()
							b.Do(Funext())
							b.FixAs[E]("t")
							b.Do(Simp(Fwd(function_module.FunSmulDef)), BySets(
								given,
								sourceCarrier,
								At(module_homomorphism.HomSmul.Read(linear), r, b.TermAs[B]("u(t)"))))
						}))))
		})
		cochainDegreeModule := ctx.Lemma(
			"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num. "+
				"    complex_module(group_cochain_complex(R, G, M, act), n) = "+
				"    function_module(M, group_tuples(G, n))",
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				G *Expr[GroupOps[C]],
				M *Expr[ModuleOps[A, B]],
				act *Arrow2[C, B, B],
				n *Expr[Nat],
			) {
				a.Show(
					"the degree module uses the pointwise operations and is supported on the tuples of that degree",
					Simp(
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(GroupCochainComplexDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexNegDef),
						Fwd(chain_complex.ComplexSmulDef),
						Fwd(chain_complex.ComplexTermsDef),
						Fwd(function_module.FunctionModuleDef)),
					Basic())
			})

		return ctx.Theorem(headline, func(
			a *Argument,
			R *Expr[RingOps[A]],
			G *Expr[GroupOps[C]],
			M *Expr[ModuleOps[A, B]],
			act *Arrow2[C, B, B],
			N *Expr[ModuleOps[A, D]],
			actPrime *Arrow2[C, D, D],
			f *Arrow[B, D],
			hom Fact,
		) {
			linear := group_module.GroupModuleHomLinear.Read(hom)
			a.Show(
				"the induced maps are linear in every degree and commute with coboundaries",
				Simp(Fwd(cochain_complex.CochainMapDef)),
				SplitConj(
					Case(
						"each component is a linear map between the degree modules",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							tuples := b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)")
							b.Do(By(
								Normalized,
								linear,
								At(cochainDegreeModule, R, G, M, act, n),
								At(
									ctx.AtTypeVars(
										cochainDegreeModule, TypeBinder.BindA[A](), TypeBinder.BindB[D](), TypeBinder.BindC[C]()),
									R,
									G,
									N,
									actPrime,
									n),
								At(
									ctx.AtTypeVars(
										mapModule,
										TypeBinder.BindA[A](),
										TypeBinder.BindB[B](),
										TypeBinder.BindD[D](),
										TypeBinder.BindE[Fun[Nat, C]]()),
									R,
									M,
									N,
									f,
									tuples)))
						})),
					Case(
						"each square commutes by the pointwise coboundary law",
						Derive(func(b *Argument) {
							n := b.FixAs[Nat]("n")
							u := b.FixAs[Fun[Fun[Nat, C], B]]("u")
							cochain := b.Assume()
							values := b.Have(
								"every value of the cochain lies in M",
								"∀s:(num → C). u(s) ∈ M.carrier",
								BySets(
									cochain,
									function_module.FunModuleDef.At(
										b.TermAs[B]("M.zero"),
										b.TermAs[Set[B]]("M.carrier"),
										b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)"))))
							b.Show(
								"composing with f commutes with the coboundary",
								By(
									values,
									hom,
									GroupCochainMapDifferential.At(R, G, M, N, act, actPrime, f, n, u),
									functions.ComposeApply))
						}))))
		})

	}),
})}

// GroupCohomologyLongExact — A short exact sequence of modules of a group induces a
// short exact sequence of cochain complexes.
var GroupCohomologyLongExact = groupCohomologyLongExactThm{family.Add(registry.ProofEntry{
	Name: "GroupCohomologyLongExact",
	Key:  "prop_d58e9348d274812",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M':module_ops(A, B). " +
			"∀act':(C → B → B). " +
			"∀M:module_ops(A, D). " +
			"∀act:(C → D → D). " +
			"∀M'':module_ops(A, E). " +
			"∀act'':(C → E → E). " +
			"∀i:(B → D). " +
			"∀p:(D → E).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, M', act', M, act, i)",
			"group_module_homomorphism(R, G, M, act, M'', act'', p)",
			"injective_on(M'.carrier, i)",
			"exact_at(M''.zero, M'.carrier, M.carrier, i, p)",
			"image(p, M.carrier) = M''.carrier",
		},
		Conclusion: "short_exact_cochain_complexes(R, " +
			"    «subcomplex», " +
			"    «complex», " +
			"    «quotientComplex», " +
			"    «inclusion», " +
			"    «projection»)",
		Abbrev: Abbrev{
			{Name: "subcomplex", Text: "group_cochain_complex(R, G, M', act')"},
			{Name: "complex", Text: "group_cochain_complex(R, G, M, act)"},
			{Name: "quotientComplex", Text: "group_cochain_complex(R, G, M'', act'')"},
			{Name: "inclusion", Text: "λn:num. λc:((num → C) → B). λt:(num → C). i(c(t))"},
			{Name: "projection", Text: "λn:num. λc:((num → C) → D). λt:(num → C). p(c(t))"},
			{Name: "preimage", Text: "λt:E. COND(t ∈ S, inverse_on(M.carrier, f, y(t)), M.zero)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {

		functionImage := ctx.Lemma(Statement{
			Binders:    "∀R:ring_ops(A). ∀M:module_ops(A, B). ∀N:module_ops(A, D). ∀f:(B → D). ∀S:set(E).",
			Hypotheses: []string{"module_homomorphism(R, M, N, f)"},
			Conclusion: "image(λc:(E → B). λt:E. f(c(t)), fun_module(M.zero, M.carrier, S)) = " +
				"fun_module(N.zero, image(f, M.carrier), S)",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[A, D]],
			f *Arrow[B, D],
			S *Expr[Set[E]],
			linear Fact,
		) {
			carrier := a.TermAs[Set[B]]("M.carrier")
			zero := module_homomorphism.HomZero.Read(linear)
			zeroIn := group.OneIn.Read(module.AddGroupOn.Read(module_homomorphism.HomSource.Read(linear)))
			a.Do(Simp(Fwd(set_basic.Extension)))
			a.FixAs[Fun[E, D]]("y")
			a.Do(Simp(Fwd(set_basic.InImage)))
			a.Iff()
			a.Forward(
				"each value of an image function is an image value and off the support it is zero",
				func(b *Argument, image Fact) {
					_, el := b.UnpackAs[Fun[E, B]](image, "c")
					parts := b.Conjuncts(
						el,
						"y is the composition with f",
						"c is supported on S")
					coordinates := b.Unfolded(parts[1], function_module.FunModuleDef)
					b.Show(
						"the composition is supported on S and takes all its values in the coefficient image",
						parts[0].Rw(),
						Simp(Fwd(function_module.FunModuleDef)),
						BySets(coordinates, zero, At(set_image.FunInImage, f, carrier)))
				})
			a.Backward(
				"choose a preimage on the support and extend it by zero",
				func(b *Argument, inImage Fact) {
					pointwise := b.Have(
						"the values lie in the coefficient image and vanish off S",
						"∀t:E. y(t) ∈ image(f, M.carrier) ∧ (t ∉ S ⇒ y(t) = N.zero)",
						BySets(
							inImage,
							function_module.FunModuleDef.At(b.TermAs[D]("N.zero"), b.TermAs[Set[D]]("image(f, M.carrier)"), S)))
					lift := b.TermAs[Fun[E, B]]("«preimage»")
					b.Take(lift)
					b.Show(
						"the chosen function is supported on S and maps to y",
						SplitConj(
							Case(
								"the chosen function maps to y point by point",
								Derive(func(d *Argument) {
									d.Do(Funext())
									t := d.FixAs[E]("t")
									d.Cases(d.Term("t ∈ S"))
									d.When(
										"on S, inverse_on selects a preimage of the value",
										func(e *Argument, active Fact) {
											e.Do(By(active, At(pointwise, t), functions.InverseOnRight.At(carrier, f, e.TermAs[D]("y(t)"))))
										})
									d.Otherwise(
										"off S, both y and the mapped lift are zero",
										func(e *Argument, inactive Fact) {
											e.Do(By(Normalized, inactive, At(pointwise, t), zero))
										})
								})),
							Case(
								"the lift takes values in M and is zero off S",
								Simp(Fwd(function_module.FunModuleDef)),
								BySets(pointwise, zeroIn, At(functions.InverseOnIn, carrier, f)))))
				})
		})
		functionKernel := ctx.Lemma(
			"∀M:module_ops(A, B). ∀N:module_ops(A, D). ∀f:(B → D). ∀S:set(E). "+
				"    group_kernel(fun_zero⟨D:E⟩(N.zero), "+
				"        fun_module(M.zero, M.carrier, S), "+
				"        λc:(E → B). λt:E. f(c(t))) = "+
				"    fun_module(M.zero, group_kernel(N.zero, M.carrier, f), S)",
			func(
				a *Argument,
				M *Expr[ModuleOps[A, B]],
				N *Expr[ModuleOps[A, D]],
				f *Arrow[B, D],
				S *Expr[Set[E]],
			) {
				a.Show(
					"a function in the kernel has values in the coefficient kernel and is zero off S",
					Simp(Fwd(set_basic.Extension)),
					StripQuant(),
					Simp(
						Fwd(group_homomorphism.GroupKernelDef),
						Fwd(function_module.FunModuleDef),
						Fwd(function_module.FunZeroDef)),
					BySets())
			})
		functionInjective := ctx.Lemma(Statement{
			Binders:    "∀M:module_ops(A, B). ∀f:(B → D). ∀S:set(E).",
			Hypotheses: []string{"injective_on(M.carrier, f)"},
			Conclusion: "injective_on(fun_module(M.zero, M.carrier, S), λc:(E → B). λt:E. f(c(t)))",
		}, func(a *Argument, M *Expr[ModuleOps[A, B]], f *Arrow[B, D], S *Expr[Set[E]], injective Fact) {
			a.Do(Simp(Fwd(functions.InjectiveOnDef)))
			a.FixAs[Fun[E, B]]("x")
			a.FixAs[Fun[E, B]]("y")
			parts := a.Conjuncts(
				a.Assume(),
				"x is a supported function",
				"y is a supported function",
				"their composites agree")
			a.Do(Funext())
			a.FixAs[E]("t")
			values := a.Have(
				"the composites agree at t",
				"f(x(t)) = f(y(t))",
				parts[2].CongrArg(a.Term("λh:(E → D). h(t)")),
				Basic())
			a.Show(
				"injectivity of f identifies the values of x and y at t",
				BySets(
					parts[0],
					parts[1],
					values,
					functions.InjectiveOnDef.At(a.TermAs[Set[B]]("M.carrier"), f),
					injective,
					function_module.FunModuleDef.At(a.TermAs[B]("M.zero"), a.TermAs[Set[B]]("M.carrier"), S)))
		})

		return ctx.Theorem(headline,
			func(
				a *Argument,
				R *Expr[RingOps[A]],
				G *Expr[GroupOps[C]],
				MPrime *Expr[ModuleOps[A, B]],
				actPrime *Arrow2[C, B, B],
				M *Expr[ModuleOps[A, D]],
				act *Arrow2[C, D, D],
				MDoublePrime *Expr[ModuleOps[A, E]],
				actDoublePrime *Arrow2[C, E, E],
				i *Arrow[B, D],
				p *Arrow[D, E],
				given Fact,
			) {
				parts := a.Conjuncts(
					given,
					"the inclusion is equivariant and linear",
					"the projection is equivariant and linear",
					"the coefficient inclusion is injective",
					"the coefficient sequence is exact in the middle",
					"the coefficient projection is onto")
				inclusion, projection, injective, exact, onto := parts[0], parts[1], parts[2], parts[3], parts[4]
				a.Show(
					"the complexes and induced maps give a short exact sequence degree by degree",
					Simp(Fwd(cohomology_long_exact.ShortExactCochainComplexes)),
					SplitConjAll(
						Case(
							"the source coefficients give a cochain complex",
							By(
								group_module.GroupModuleHomSource.Read(inclusion),
								GroupCochainComplex.At(R, G, MPrime, actPrime))),
						Case(
							"the middle coefficients give a cochain complex",
							By(group_module.GroupModuleHomTarget.Read(inclusion), GroupCochainComplex.At(R, G, M, act))),
						Case(
							"the target coefficients give a cochain complex",
							By(
								group_module.GroupModuleHomTarget.Read(projection),
								GroupCochainComplex.At(R, G, MDoublePrime, actDoublePrime))),
						Case(
							"the coefficient inclusion induces a cochain map",
							By(inclusion, At(GroupCoefficientCochainMap, R, G, MPrime, actPrime, M, act, i))),
						Case(
							"the coefficient projection induces a cochain map",
							By(
								projection,
								At(
									Inst(
										GroupCoefficientCochainMap,
										TypeBinder.BindA[A](),
										TypeBinder.BindB[D](),
										TypeBinder.BindC[C](),
										TypeBinder.BindD[E]()),
									R,
									G,
									M,
									act,
									MDoublePrime,
									actDoublePrime,
									p))),
						Case(
							"injectivity, equality of image and kernel, and surjectivity hold degreewise",
							Simp(
								Fwd(chain_complex.ExactComplexesDef),
								Fwd(GroupCochainComplexDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(chain_complex.ComplexTermsDef)),
							SplitConjAll(
								Case(
									"injectivity of the inclusion holds coordinatewise",
									Derive(func(b *Argument) {
										b.FixAs[Nat]("n")
										b.Do(By(
											injective,
											At(
												ctx.AtTypeVars(
													functionInjective,
													TypeBinder.BindA[A](),
													TypeBinder.BindB[B](),
													TypeBinder.BindD[D](),
													TypeBinder.BindE[Fun[Nat, C]]()),
												MPrime,
												i,
												b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)"))))
									})),
								Case(
									"the image and kernel are supported functions with the same coefficient values",
									Derive(func(b *Argument) {
										b.FixAs[Nat]("n")
										tuples := b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)")
										b.Do(Simp(Fwd(module_homomorphism.ExactAtDef)), By(
											exact,
											group_module.GroupModuleHomLinear.Read(inclusion),
											At(
												ctx.AtTypeVars(
													functionImage,
													TypeBinder.BindA[A](),
													TypeBinder.BindB[B](),
													TypeBinder.BindD[D](),
													TypeBinder.BindE[Fun[Nat, C]]()),
												R,
												MPrime,
												M,
												i,
												tuples),
											At(
												ctx.AtTypeVars(
													functionKernel,
													TypeBinder.BindA[A](),
													TypeBinder.BindB[D](),
													TypeBinder.BindD[E](),
													TypeBinder.BindE[Fun[Nat, C]]()),
												M,
												MDoublePrime,
												p,
												tuples),
											module_homomorphism.ExactAtDef.At(
												b.TermAs[E]("M''.zero"), b.TermAs[Set[B]]("M'.carrier"), b.TermAs[Set[D]]("M.carrier"), i, p)))
									})),
								Case(
									"the projection reaches every function supported on the tuples",
									Derive(func(b *Argument) {
										b.FixAs[Nat]("n")
										tuples := b.TermAs[Set[Fun[Nat, C]]]("group_tuples(G, n)")
										b.Do(By(
											onto,
											group_module.GroupModuleHomLinear.Read(projection),
											At(
												ctx.AtTypeVars(
													functionImage,
													TypeBinder.BindA[A](),
													TypeBinder.BindB[D](),
													TypeBinder.BindD[E](),
													TypeBinder.BindE[Fun[Nat, C]]()),
												R,
												M,
												MDoublePrime,
												p,
												tuples)))
									}))))))
			})
	}),
	Reading: "The long exact sequence of cohomology follows from the long exact sequence of " +
		"chain_complex, with coconnecting_hom as the connecting map. Lifts are chosen tuple by tuple.",
})}

// kernelSequence — the kernel K of a homomorphism e of modules of G from N
// onto M is a module of G, stable as e commutes with the actions, and
// 0 → K → N → M → 0 gives a short exact sequence of cochain complexes.
var kernelSequence = kernelSequenceThm{family.Add(registry.ProofEntry{
	Name: "kernelSequence",
	Key:  "prop_7528c87520bc8816",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀N:module_ops(A, B). " +
			"∀α:(C → B → B). " +
			"∀M:module_ops(A, D). " +
			"∀act:(C → D → D). " +
			"∀e:(B → D).",
		Hypotheses: []string{
			"group_module_homomorphism(R, G, N, α, M, act, e)",
			"image(e, N.carrier) = M.carrier",
		},
		Conclusion: "group_module(R, G, «kernel», α) ∧ " +
			"short_exact_cochain_complexes(R, " +
			"    group_cochain_complex(R, G, «kernel», α), " +
			"    group_cochain_complex(R, G, N, α), " +
			"    group_cochain_complex(R, G, M, act), " +
			"    λn:num. λc:((num → C) → B). λt:(num → C). c(t), " +
			"    λn:num. λc:((num → C) → B). λt:(num → C). e(c(t)))",
		Abbrev: Abbrev{
			{Name: "kernel", Text: "restrict_module(N, group_kernel(M.zero, N.carrier, e))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		N *Expr[ModuleOps[A, B]],
		α *Arrow2[C, B, B],
		M *Expr[ModuleOps[A, D]],
		act *Arrow2[C, D, D],
		e *Arrow[B, D],
		hom, onto Fact,
	) {
		linear := group_module.GroupModuleHomLinear.Read(hom)
		source := group_module.GroupModuleHomSource.Read(hom)
		target := group_module.GroupModuleHomTarget.Read(hom)
		kernel := a.TermAs[Set[B]]("group_kernel(M.zero, N.carrier, e)")
		kernelSub := a.Have(
			"the kernel of e is a submodule of N",
			"submodule(R, N, group_kernel(M.zero, N.carrier, e))",
			By(module_homomorphism.KernelSubmodule.Read(linear)))
		stable := a.Have(
			"the kernel is stable under G: e(g·x) = g·e(x) = g·0 = 0",
			Statement{
				Binders: "∀g:C. ∀x:B.",
				Hypotheses: []string{
					"g ∈ G.carrier",
					"x ∈ group_kernel(M.zero, N.carrier, e)",
				},
				Conclusion: "α(g, x) ∈ group_kernel(M.zero, N.carrier, e)",
			},
			Derive(func(b *Argument) {
				g := b.FixAs[C]("g")
				x := b.FixAs[B]("x")
				given := b.Conjuncts(
					b.Simplified(b.Assume(), Fwd(group_homomorphism.GroupKernelDef)),
					"g lies in G",
					"x lies in N and e kills it")
				b.Show(
					"e(g·x) = g·e(x) = g·0",
					Simp(Fwd(group_homomorphism.GroupKernelDef)),
					By(
						given[0],
						given[1],
						At(group_module.GroupModuleHomEquivariant.Read(hom), g, x),
						group_action.ActIn.Read(group_module.GroupModuleAction.Read(source)),
						module_homomorphism.HomZero.At(R, M, M, b.TermAs[Fun[D, D]]("act(g)")),
						At(group_module.GroupModuleLinear.Read(target), g)))
			}))
		restricted := a.Have(
			"so the kernel, with the restricted action, is a module of G",
			"group_module(R, G, «kernel», α)",
			Simp(Fwd(group_module.GroupModuleDef)),
			By(
				kernelSub,
				stable,
				group_module.GroupModuleModule.Read(source),
				submodule.SubmoduleModuleOn,
				group_action.SubsetAction.At(G, a.TermAs[Set[B]]("N.carrier"), α, kernel),
				group_module.GroupModuleAction.Read(source),
				submodule.SubmoduleSubset,
				module_homomorphism.HomRestrict,
				group_module.GroupModuleLinear.Read(source)))
		inclusion := a.Have(
			"and its inclusion into N is a homomorphism of modules of G",
			"group_module_homomorphism(R, G, «kernel», α, N, α, λx:B. x)",
			Simp(Fwd(group_module.GroupModuleHomomorphismDef)),
			By(
				restricted,
				source,
				kernelSub,
				group_module.GroupModuleModule.Read(source),
				module_homomorphism.HomIdentity,
				module_homomorphism.HomRestrictSource,
				functions.IdentityApply))
		exact := a.Have(
			"the image of the inclusion is the kernel of e",
			"exact_at(M.zero, «kernel».carrier, N.carrier, λx:B. x, e)",
			By(module_homomorphism.ExactAtDef, set_image.ImageIdentity, module_record.RestrictModuleFields))
		a.Show(
			"so 0 → K → N → M → 0 is a short exact sequence of modules of G",
			SplitConj(
				Case(
					"the kernel is a module of G",
					By(restricted)),
				Case(
					"its cochain sequence is short exact",
					By(
						inclusion,
						hom,
						exact,
						onto,
						functions.IdentityInjective.At(a.TermAs[Set[B]]("«kernel».carrier")),
						functions.IdentityApply,
						At(GroupCohomologyLongExact, R, G, a.TermAs[ModuleOps[A, B]]("«kernel»"), α, N, α, M, act,
							a.TermAs[Fun[B, B]]("λx:B. x"), e)))))
	}),
})}
