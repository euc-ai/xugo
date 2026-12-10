package hilbert_space

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/metric_space"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

func normDistanceTranslate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:module_ops(complex, A). ∀v:(A → real). ∀x y z:A.",
		Hypotheses: []string{
			"module_on(complex_ring, M)",
			"x ∈ M.carrier",
			"y ∈ M.carrier",
			"z ∈ M.carrier",
		},
		Conclusion: "norm_distance(M, v, x + z, y + z) = norm_distance(M, v, x, y)",
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		v *Arrow[A, Real],
		x, y, z *Expr[A],
		mod, hx, hy, hz Fact,
	) {
		additive := module.AddGroupOn.Read(mod)
		xz := a.TermAs[A]("x + z")
		yz := a.TermAs[A]("y + z")
		diff := a.Have(
			"the common translate cancels in the difference",
			"(x + z) + -(y + z) = x + -y",
			By(
				Normalized,
				hx,
				hy,
				hz,
				group.MulIn.Read(additive).AsFact().At(x, z),
				group.InvIn.Read(additive).AsFact().At(z),
				group.InvIn.Read(additive).AsFact().At(y),
				group.InvMulOn.Read(additive).AsFact().At(y, z),
				group.AssocOn.Read(additive).AsFact().At(xz, a.TermAs[A]("-z"), a.TermAs[A]("-y")),
				group.MulInvCancelRightOn.Read(additive).AsFact().At(z, x)))
		a.Show(
			"the norm sees the same difference",
			By(diff, NormDistanceDef.At(M, v, xz, yz), NormDistanceDef.At(M, v, x, y)))
	})
}

func normScaleVectorContinuous(ctx *Script) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Binders:    "∀y:A.",
		Hypotheses: []string{"y ∈ M.carrier"},
		Conclusion: "continuous_map(complex_topology, norm_topology(M, v), «scale»)",
		Abbrev:     Abbrev{{Name: "scale", Text: "λz:complex. M.smul(z, y)"}},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		v *Arrow[A, Real],
		norm NormedSpaceFact[on.M],
		y *Expr[A],
		yIn Fact,
	) {
		laws := readNormed(a, norm)
		mod, homogeneous := laws.moduleOn, laws.homogeneous
		d := a.TermAs[Fun2[A, A, Real]]("norm_distance(M, v)")
		univ := a.TermAs[Set[Complex]]("𝕌")
		carrier := a.TermAs[Set[A]]("M.carrier")
		scalarDistance := a.TermAs[Fun2[Complex, Complex, Real]]("complex_dist")
		scale := a.TermAs[Fun[Complex, A]]("«scale»")
		lipschitz := a.Have(
			"the scalar map is Lipschitz with factor the norm of y",
			"lipschitz_map(𝕌⟨A:complex⟩, complex_dist, M.carrier, norm_distance(M, v), «scale»)",
			Unfold(complete_metric.LipschitzMap),
			SplitConj(
				Case(
					"all scalar multiples of y are vectors of the module",
					Derive(func(b *Argument) {
						s := b.FixAs[Complex]("s")
						sIn := b.Assume()
						b.Show(
							"the carrier is closed under scaling",
							By(sIn, yIn, module.SmulIn.Read(mod).AsFact().At(s, y)))
					})),
				Case(
					"v(y) is a Lipschitz constant for the scalar map",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("v(y)"))
						s := b.FixAs[Complex]("s")
						t := b.FixAs[Complex]("t")
						scalars := b.Assume()
						difference := b.Have(
							"scaling distributes over scalar subtraction",
							"M.smul(s, y) + -M.smul(t, y) = M.smul(s - t, y)",
							By(
								Normalized,
								scalars,
								yIn,
								complex_field.ComplexSubDef.At(s, t),
								module.NegSmul.Read(mod).AsFact().At(t, y),
								module.SmulAddRight.Read(mod).AsFact().At(s, b.TermAs[Complex]("-t"), y),
								set_basic.InUniv.At(b.TermAs[Complex]("-t"))))
						b.Show(
							"homogeneity prices the difference by the modulus times the norm of y",
							ByArith(
								difference,
								yIn,
								homogeneous.At(b.TermAs[Complex]("s - t"), y),
								NormDistanceDef.At(M, v, b.TermAs[A]("M.smul(s, y)"), b.TermAs[A]("M.smul(t, y)")),
								complex_topology.ComplexDistDef.At(s, t)))
					}))),
		)
		uniform := a.Have(
			"the Lipschitz scalar map is uniformly continuous",
			"uniformly_continuous_map(𝕌⟨A:complex⟩, complex_dist, M.carrier, norm_distance(M, v), «scale»)",
			By(
				lipschitz,
				complex_topology.ComplexMetric,
				complete_metric.LipschitzImpUniformlyContinuous.At(univ, scalarDistance, carrier, d, scale)))
		a.Show(
			"uniform continuity gives continuity for the two metric topologies",
			By(
				Normalized,
				uniform,
				NormMetric.Read(norm),
				complex_topology.ComplexTopologyDef,
				NormTopologyDef.At(M, v),
				complete_metric.UniformlyContinuousImpContinuous.At(univ, scalarDistance, carrier, d, scale)))
	})
}

func normAdditionContinuous(ctx *Script, translation *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Conclusion: "continuous_map(product_topology(norm_topology(M, v), norm_topology(M, v)), " +
			"    norm_topology(M, v), " +
			"    «addPair»)",
		Abbrev: Abbrev{
			{Name: "addPair", Text: "λp:prod(A, A). M.add(fst(p), snd(p))"},
			{Name: "pairDistance", Text: "product_metric(norm_distance(M, v), norm_distance(M, v))"},
			{Name: "start", Text: "M.add(fst(p), snd(p))"},
			{Name: "middle", Text: "M.add(fst(q), snd(p))"},
			{Name: "end", Text: "M.add(fst(q), snd(q))"},
		},
	}), func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		v *Arrow[A, Real],
		norm NormedSpaceFact[on.M],
	) {
		mod := readNormed(a, norm).moduleOn
		additive := module.AddGroupOn.Read(mod)
		metric := NormMetric.Read(norm)
		carrier := a.TermAs[Set[A]]("M.carrier")
		d := a.TermAs[Fun2[A, A, Real]]("norm_distance(M, v)")
		pairSpace := a.TermAs[Set[Prod[A, A]]]("set_cross(M.carrier, M.carrier)")
		pairDistance := a.TermAs[Fun2[Prod[A, A], Prod[A, A], Real]]("«pairDistance»")
		addPair := a.TermAs[Fun[Prod[A, A], A]]("«addPair»")
		pairMetric := a.Have(
			"the pair distance is a metric",
			"metric_space(set_cross(M.carrier, M.carrier), «pairDistance»)",
			By(metric, metric_space.ProductMetric.At(carrier, d, carrier, d)))
		lipschitz := a.Have(
			"addition is Lipschitz for the maximum of the two coordinate distances",
			"lipschitz_map(set_cross(M.carrier, M.carrier), "+
				"    «pairDistance», "+
				"    M.carrier, "+
				"    norm_distance(M, v), "+
				"    «addPair»)",
			Unfold(complete_metric.LipschitzMap),
			SplitConj(
				Case(
					"the carrier is closed under addition",
					Derive(func(b *Argument) {
						p := b.FixAs[Prod[A, A]]("p")
						in := b.Assume()
						b.Show(
							"the sum of the two coordinates belongs to the carrier",
							By(
								in,
								set_product.InCrossProjections.At(carrier, carrier, p),
								group.MulIn.Read(additive).AsFact().At(b.TermAs[A]("fst(p)"), b.TermAs[A]("snd(p)"))))
					})),
				Case(
					"the two coordinate changes contribute at most twice their maximum",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("&2"))
						p := b.FixAs[Prod[A, A]]("p")
						q := b.FixAs[Prod[A, A]]("q")
						in := b.Assume()
						x, y := b.TermAs[A]("fst(p)"), b.TermAs[A]("snd(p)")
						u, w := b.TermAs[A]("fst(q)"), b.TermAs[A]("snd(q)")
						f, m, t := b.TermAs[A]("«start»"), b.TermAs[A]("«middle»"), b.TermAs[A]("«end»")
						points := b.Have(
							"all four coordinates are vectors of the module",
							"fst(p) ∈ M.carrier ∧ snd(p) ∈ M.carrier ∧ fst(q) ∈ M.carrier ∧ snd(q) ∈ M.carrier",
							By(
								in,
								set_product.InCrossProjections.At(carrier, carrier, p),
								set_product.InCrossProjections.At(carrier, carrier, q)))
						sums := b.Have(
							"each intermediate sum belongs to the carrier",
							"«start» ∈ M.carrier ∧ «middle» ∈ M.carrier ∧ «end» ∈ M.carrier",
							By(
								points,
								group.MulIn.Read(additive).AsFact().At(x, y),
								group.MulIn.Read(additive).AsFact().At(u, y),
								group.MulIn.Read(additive).AsFact().At(u, w)))
						first := b.Have(
							"changing the first coordinate contributes exactly its distance",
							"norm_distance(M, v, «start», «middle») = norm_distance(M, v, fst(p), fst(q))",
							By(mod, points, At(translation, M, v, x, u, y)))
						second := b.Have(
							"changing the second coordinate contributes exactly its distance",
							"norm_distance(M, v, «middle», «end») = norm_distance(M, v, snd(p), snd(q))",
							By(
								mod,
								points,
								module.AddComm.Read(mod).AsFact().At(u, y),
								module.AddComm.Read(mod).AsFact().At(u, w),
								At(translation, M, v, y, w, u)))
						b.Show(
							"go through the sum of the new first coordinate and the old second coordinate",
							ByArith(
								first,
								second,
								sums,
								metric_space.DistTriangle.Read(metric).AsFact().At(f, m, t),
								metric_space.ProductMetricDef.At(d, d, p, q),
								At(real_sup_inf.MaxUpperBound, b.TermAs[Real]("norm_distance(M, v, fst(p), fst(q))"),
									b.TermAs[Real]("norm_distance(M, v, snd(p), snd(q))"))))
					}))),
		)
		uniform := a.Have(
			"addition is uniformly continuous for the pair distance",
			"uniformly_continuous_map(set_cross(M.carrier, M.carrier), "+
				"    «pairDistance», "+
				"    M.carrier, "+
				"    norm_distance(M, v), "+
				"    «addPair»)",
			By(
				lipschitz,
				pairMetric,
				complete_metric.LipschitzImpUniformlyContinuous.At(pairSpace, pairDistance, carrier, d, addPair)))
		a.Show(
			"the pair distance induces the product topology",
			By(
				metric,
				uniform,
				NormTopologyDef.At(M, v),
				metric_space.ProductMetricTopology.At(carrier, d, carrier, d),
				complete_metric.UniformlyContinuousImpContinuous.At(pairSpace, pairDistance, carrier, d, addPair)))
	})
}

func normFiniteSumContinuous(ctx *Script, addition *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Binders: "∀T:set(set(C)). ∀F:set(D). ∀f:(D → C → A).",
		Hypotheses: []string{
			"is_topology(T)",
			"finite(F)",
			"∀i:D. i ∈ F ⇒ continuous_map(T, norm_topology(M, v), f(i))",
		},
		Conclusion: "continuous_map(T, " +
			"    norm_topology(M, v), " +
			"    λu:C. module_sum(M.add, M.zero, F, λi:D. f(i, u)))",
		Abbrev: Abbrev{
			{Name: "addPair", Text: "λp:prod(A, A). M.add(fst(p), snd(p))"},
			{Name: "partial", Text: "λu:C. module_sum(M.add, M.zero, s, λi:D. f(i, u))"},
			{Name: "extended", Text: "λu:C. module_sum(M.add, M.zero, insert(x, s), λi:D. f(i, u))"},
			{Name: "paired", Text: "λu:C. (f(x, u), module_sum(M.add, M.zero, s, λi:D. f(i, u)))"},
			{Name: "added", Text: "λu:C. M.add(f(x, u), module_sum(M.add, M.zero, s, λi:D. f(i, u)))"},
			{Name: "partialAt", Text: "module_sum(M.add, M.zero, s, λi:D. f(i, u))"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], norm NormedSpaceFact[on.M],
		T *Expr[Set[Set[C]]], F *Expr[Set[D]], f *Arrow[D, Fun[C, A]], topology, finite, terms Fact) {
		mod := readNormed(a, norm).moduleOn
		normSpace := a.Have(
			"the norm topology has the module carrier as its space",
			"⋃norm_topology(M, v) = M.carrier",
			By(
				Normalized,
				NormTopologyDef.At(M, v),
				metric_space.MetricTopologySpace.At(
					a.TermAs[Set[A]]("M.carrier"), a.TermAs[Fun2[A, A, Real]]("norm_distance(M, v)"))))
		vtop := a.TermAs[Set[Set[A]]]("norm_topology(M, v)")
		zero := a.TermAs[A]("M.zero")
		zeroIn := a.Have(
			"zero belongs to the carrier",
			"M.zero ∈ M.carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(mod))))
		motive := a.TermAs[Fun[Set[D], Bool]](
			"λs:set(D). " +
				"    (∀i:D. i ∈ s ⇒ continuous_map(T, norm_topology(M, v), f(i))) ⇒ " +
				"    continuous_map(T, norm_topology(M, v), λu:C. module_sum(M.add, M.zero, s, λi:D. f(i, u)))")
		a.Show(
			"a finite sum is continuous by adjoining the summands one at a time",
			ByInduction(At(finite_set.FiniteInductFresh, motive, F), finite, terms,
				Case(
					"the empty sum is the constant zero",
					Derive(func(b *Argument) {
						b.Assume()
						b.Show(
							"a constant map to zero is continuous",
							Simp(Fwd(finite_sum.ModuleSumEmpty.Inst(TypeBinder.BindB[A](), TypeBinder.BindD[D]()))),
							By(topology, normSpace, zeroIn, continuous.Constant.At(T, vtop, zero)))
					})),
				Case(
					"adding one summand uses continuity of vector addition",
					Derive(func(b *Argument) {
						x := b.FixAs[D]("x")
						s := b.FixAs[Set[D]]("s")
						step := b.Assume()
						all := b.Assume()
						first := b.Have(
							"the new summand is continuous",
							"continuous_map(T, norm_topology(M, v), f(x))",
							BySets(all.At(x)))
						previousTerms := b.Have(
							"the earlier summands are continuous",
							"∀i:D. i ∈ s ⇒ continuous_map(T, norm_topology(M, v), f(i))",
							BySets(all))
						previous := b.Have(
							"the earlier sum is continuous",
							"continuous_map(T, norm_topology(M, v), «partial»)",
							By(previousTerms, step))
						pair := b.TermAs[Fun[C, Prod[A, A]]]("«paired»")
						pairTop := b.TermAs[Set[Set[Prod[A, A]]]](
							"product_topology(norm_topology(M, v), norm_topology(M, v))")
						paired := b.Have(
							"the new summand and the earlier sum form a continuous pair",
							"continuous_map(T, product_topology(norm_topology(M, v), norm_topology(M, v)), «paired»)",
							Simp(
								Fwd(product_topology.PairedContinuousIff.Inst(
									TypeBinder.BindC[C](), TypeBinder.BindA[A](), TypeBinder.BindB[A]())),
								Fwd(pairs.Fst),
								Fwd(pairs.Snd)),
							By(first, previous))
						addPair := b.TermAs[Fun[Prod[A, A], A]]("«addPair»")
						composed := b.Have(
							"compose the pair with addition",
							"continuous_map(T, norm_topology(M, v), «addPair» ∘ «paired»)",
							By(norm, paired, At(addition, M, v), continuous.Compose.At(T, pairTop, pair, vtop, addPair)))
						added := b.Simplified(composed, Fwd(functions.ComposeApply), Fwd(pairs.Fst), Fwd(pairs.Snd))
						agree := b.Have(
							"the sum at each point is the new summand plus the earlier sum",
							Statement{Binders: "∀u:C.", Hypotheses: []string{"u ∈ ⋃T"},
								Conclusion: "M.add(f(x, u), «partialAt») = module_sum(M.add, M.zero, insert(x, s), λi:D. f(i, u))"},
							Derive(func(c *Argument) {
								u := c.FixAs[C]("u")
								uIn := c.Assume()
								headIn := c.Have(
									"the new summand lies in the carrier",
									"f(x, u) ∈ M.carrier",
									By(Normalized, first, uIn, normSpace, continuous.MapsInto.At(T, vtop, f.Apply(x), u)))
								oldIn := c.Have(
									"the earlier summands lie in the carrier",
									"∀i:D. i ∈ s ⇒ f(i, u) ∈ M.carrier",
									Derive(func(d *Argument) {
										i := d.FixAs[D]("i")
										in := d.Assume()
										d.Show(
											"continuity supplies each value in the target space",
											By(
												Normalized,
												previousTerms.At(i),
												in,
												uIn,
												normSpace,
												continuous.MapsInto.At(T, vtop, f.Apply(i), u)))
									}))
								c.Show(
									"the insertion formula for the module sum",
									By(
										step,
										headIn,
										oldIn,
										finite_sum.ModuleSumInsert.Read(module.AddMonoidOn.Read(mod)).At(
											s, x, c.TermAs[Fun[D, A]]("λi:D. f(i, u)"))))
							}))
						b.Show(
							"the pointwise sum is continuous",
							By(
								agree,
								added,
								continuous.Eq.At(T, vtop, b.TermAs[Fun[C, A]]("«added»"), b.TermAs[Fun[C, A]]("«extended»"))))
					}))))
	})
}

func compactCoefficientCombinations(
	ctx *Script,
	scaleContinuous, finiteSum *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Binders: "∀F:set(A). ∀K:(A → set(complex)).",
		Hypotheses: []string{
			"finite(F)",
			"F ⊆ M.carrier",
			"∀i:A. i ∈ F ⇒ compact_in(complex_topology, K(i))",
		},
		Conclusion: "compact_in(norm_topology(M, v), image(«synthesis», «coefficients»))",
		Abbrev: Abbrev{
			{Name: "synthesis", Text: "λc:A → complex. module_sum(M.add, M.zero, F, λi:A. M.smul(c(i), i))"},
			{Name: "zeroCoefficients", Text: "λi:A. complex_ring.zero"},
			{Name: "coefficients", Text: "indexed_functions(F, «zeroCoefficients», K)"},
			{Name: "topologies", Text: "λi:A. subtopology(complex_topology, K(i))"},
			{Name: "spaces", Text: "λi:A. ⋃subtopology(complex_topology, K(i))"},
			{Name: "product", Text: "indexed_product_topology(F, «zeroCoefficients», «topologies»)"},
			{Name: "productSpace", Text: "indexed_functions(F, «zeroCoefficients», «spaces»)"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], norm NormedSpaceFact[on.M],
		F *Expr[Set[A]], K *Arrow[A, Set[Complex]], finite, inCarrier, factors Fact) {
		z := a.TermAs[Fun[A, Complex]]("«zeroCoefficients»")
		t := a.TermAs[Fun[A, Set[Set[Complex]]]]("«topologies»")
		s := a.TermAs[Fun[A, Set[Complex]]]("«spaces»")
		P := a.TermAs[Set[Set[Fun[A, Complex]]]]("«product»")
		vtop := a.TermAs[Set[Set[A]]]("norm_topology(M, v)")
		cTop := a.TermAs[Set[Set[Complex]]]("complex_topology")
		syn := a.TermAs[Fun[Fun[A, Complex], A]]("«synthesis»")
		X := a.TermAs[Set[Fun[A, Complex]]]("«productSpace»")
		carriers := a.Have(
			"each factor has exactly its given point set",
			"∀i:A. ⋃subtopology(complex_topology, K(i)) = K(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				b.Show(
					"the complex topology has the whole plane as its space",
					By(
						topological_space.SubtopologySpaceOfSubset.At(cTop, K.Apply(i)),
						complex_topology.ComplexTopologySpace,
						set_order.SubsetUniv))
			}))
		compactFactors := a.Have(
			"the factors are compact as spaces",
			Statement{Binders: "∀i:A.", Hypotheses: []string{"i ∈ F"},
				Conclusion: "compact_in(subtopology(complex_topology, K(i)), " +
					"    ⋃subtopology(complex_topology, K(i)))"},
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				in := b.Assume()
				b.Show(
					"compactness restricts to the subspace itself",
					By(
						Normalized,
						in,
						factors.At(i),
						carriers.At(i),
						compact.CompactInOwnSubtopology.At(cTop, K.Apply(i))))
			}))
		coefficientSpace := a.Have(
			"the points of the product are the coefficient box, zero off F",
			"«productSpace» = «coefficients»",
			By(carriers, indexed_functions.IndexedFunctionsCongruence.At(F, z, s, K)))
		productCompact := a.Have(
			"the product of the compact factors is compact",
			"compact_in(«product», «productSpace»)",
			By(compactFactors, product_topology.Tychonoff.At(F, z, t)))
		summands := a.Have(
			"each coordinate times its vector is continuous",
			"∀i:A. i ∈ F ⇒ continuous_map(«product», norm_topology(M, v), λc:(A → complex). M.smul(c(i), i))",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				in := b.Assume()
				proj := b.TermAs[Fun[Fun[A, Complex], Complex]]("λc:A → complex. c(i)")
				picked := b.Have(
					"the coordinate projection is continuous into the factor",
					"continuous_map(«product», subtopology(complex_topology, K(i)), λc:A → complex. c(i))",
					By(in, product_topology.IndexedProjectionContinuous.At(F, z, t, i)))
				scalar := b.Have(
					"the coordinate is continuous as a complex value",
					"continuous_map(«product», complex_topology, λc:A → complex. c(i))",
					By(picked, continuous.IntoSubtopology.At(P, cTop, proj, K.Apply(i))))
				basisVector := b.Have(
					"the basis vector belongs to the carrier",
					"i ∈ M.carrier",
					BySets(in, inCarrier))
				scale := b.TermAs[Fun[Complex, A]]("λw:complex. M.smul(w, i)")
				composed := b.Have(
					"follow the projection by the scalar map of the vector",
					"continuous_map(«product», "+
						"    norm_topology(M, v), "+
						"    (λw:complex. M.smul(w, i)) ∘ (λc:A → complex. c(i)))",
					By(
						norm,
						basisVector,
						scalar,
						At(scaleContinuous, M, v, i),
						continuous.Compose.At(P, cTop, proj, vtop, scale)))
				b.Show(
					"the composite is the summand",
					By(b.Simplified(composed, Fwd(functions.ComposeApply))))
			}))
		synthesisContinuous := a.Have(
			"synthesis is the finite sum of the continuous terms",
			"continuous_map(«product», norm_topology(M, v), «synthesis»)",
			By(
				norm,
				finite,
				summands,
				product_topology.IndexedProductTopology.At(F, z, t),
				At(
					finiteSum,
					M,
					v,
					P,
					F,
					a.TermAs[Fun2[A, Fun[A, Complex], A]]("λi:A. λc:A → complex. M.smul(c(i), i)"))))
		a.Show(
			"the synthesis image of the compact product is compact",
			By(
				coefficientSpace,
				productCompact,
				synthesisContinuous,
				continuous.ImageCompact.At(P, vtop, syn, X)))
	})
}

func scaleFiniteCombination(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀M:module_ops(complex, A). ∀F:set(A). ∀t:complex. ∀c:(A → complex).",
		Hypotheses: []string{"module_on(complex_ring, M)", "finite(F)", "F ⊆ M.carrier"},
		Conclusion: "M.smul(t, module_sum(M.add, M.zero, F, «unscaledTerms»)) = " +
			"module_sum(M.add, M.zero, F, «scaledTerms»)",
		Abbrev: Abbrev{
			{Name: "unscaledTerms", Text: "λi:A. M.smul(c(i), i)"},
			{Name: "scaledTerms", Text: "λi:A. M.smul(t * c(i), i)"},
			{Name: "nestedTerms", Text: "λi:A. M.smul(t, M.smul(c(i), i))"},
		},
	}, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		F *Expr[Set[A]],
		t *Expr[Complex],
		c *Arrow[A, Complex],
		mod, finite, inCarrier Fact,
	) {
		terms := a.Have(
			"the original summands lie in the module",
			"∀i:A. i ∈ F ⇒ M.smul(c(i), i) ∈ M.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				in := b.Assume()
				inM := b.Have(
					"the vector belongs to the carrier",
					"i ∈ M.carrier",
					BySets(in, inCarrier))
				b.Show(
					"scale that vector by its coefficient",
					By(inM, set_basic.InUniv.At(c.Apply(i)), module.SmulIn.Read(mod).AsFact().At(c.Apply(i), i)))
			}))
		distribute := a.Have(
			"successive scalings multiply the two coefficients",
			"∀i:A. i ∈ F ⇒ M.smul(t, M.smul(c(i), i)) = M.smul(t * c(i), i)",
			Derive(func(b *Argument) {
				i := b.FixAs[A]("i")
				in := b.Assume()
				inM := b.Have(
					"the vector belongs to the carrier",
					"i ∈ M.carrier",
					BySets(in, inCarrier))
				b.Show(
					"use associativity of the scalar action",
					By(
						inM,
						set_basic.InUniv.At(t),
						set_basic.InUniv.At(c.Apply(i)),
						module.SmulMul.Read(mod).AsFact().At(t, c.Apply(i), i)))
			}))
		a.Show(
			"scale the finite sum term by term",
			By(
				finite,
				terms,
				distribute,
				set_basic.InUniv.At(t),
				module.ModuleSumSmul.Read(mod).AsFact().At(F, t, a.TermAs[Fun[A, A]]("«unscaledTerms»")),
				finite_sum.ModuleSumCongruence.At(a.TermAs[Fun2[A, A, A]]("M.add"), a.TermAs[A]("M.zero"),
					F, a.TermAs[Fun[A, A]]("«nestedTerms»"), a.TermAs[Fun[A, A]]("«scaledTerms»"))))
	})
}

func compactModulusDisc(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀r:real. compact_in(complex_topology, {z:complex | |z| ≤ r})",
		func(a *Argument, r *Expr[Real]) {
			same := a.Have(
				"subtracting the centre zero leaves each complex number unchanged",
				"∀z:complex. z - complex_ring.zero = z",
				Derive(func(b *Argument) {
					b.FixAs[Complex]("z")
					b.Show(
						"subtract zero",
						ByArith())
				}))
			disc := a.Have(
				"the modulus sublevel is the closed disc about zero",
				"{z:complex | |z - complex_ring.zero| ≤ r} = {z:complex | |z| ≤ r}",
				BySets(same))
			a.Show(
				"closed discs are compact",
				By(disc, complex_topology.ClosedDiscCompact.At(a.TermAs[Complex]("complex_ring.zero"), r)))
		})
}

func positiveGapForNormalizedCombinations(
	ctx *Script,
	compactBox, compactDisc *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Binders:    "∀F:set(A).",
		Hypotheses: []string{"finite(F)", "module_independent(complex_ring, M, F)"},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀c:(A → complex). " +
			"        (∀i:A. i ∈ F ⇒ |c(i)| ≤ &1) ∧ " +
			"        (∀i:A. i ∉ F ⇒ c(i) = complex_ring.zero) ∧ " +
			"        (∃i:A. i ∈ F ∧ c(i) = complex_ring.one) ⇒ " +
			"        δ ≤ v(«linearCombination»(c)))",
		Abbrev: Abbrev{
			{Name: "linearCombination", Text: "λc:A → complex. " +
				"    module_sum(M.add, M.zero, F, λi:A. M.smul(c(i), i))"},
			{Name: "unitDisc", Text: "{z:complex | |z| ≤ &1}"},
			{Name: "faceFactors", Text: "λe:A. λi:A. COND(i = e, {complex_ring.one}, «unitDisc»)"},
			{Name: "zeroCoefficients", Text: "λi:A. complex_ring.zero"},
			{Name: "faceBox", Text: "λe:A. indexed_functions(F, «zeroCoefficients», «faceFactors»(e))"},
			{Name: "faces", Text: "λe:A. image(«linearCombination», «faceBox»(e))"},
			{Name: "familyOfFaces", Text: "image(«faces», F)"},
			{Name: "normalizedCombinations", Text: "⋃«familyOfFaces»"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], norm NormedSpaceFact[on.M],
		F *Expr[Set[A]], finite, independent Fact) {
		carrier := a.TermAs[Set[A]]("M.carrier")
		d := a.TermAs[Fun2[A, A, Real]]("norm_distance(M, v)")
		vtop := a.TermAs[Set[Set[A]]]("norm_topology(M, v)")
		cTop := a.TermAs[Set[Set[Complex]]]("complex_topology")
		zero := a.TermAs[A]("M.zero")
		syn := a.TermAs[Fun[Fun[A, Complex], A]]("«linearCombination»")
		zeroCoefficients := a.TermAs[Fun[A, Complex]]("«zeroCoefficients»")
		faces := a.TermAs[Fun[A, Set[A]]]("«faces»")
		familyOfFaces := a.TermAs[Set[Set[A]]]("«familyOfFaces»")
		normalizedCombinations := a.TermAs[Set[A]]("«normalizedCombinations»")
		metric := NormMetric.Read(norm)
		mod := readNormed(a, norm).moduleOn
		vectorSet := a.Have(
			"independent vectors belong to the carrier",
			"F ⊆ M.carrier",
			By(linear_independence.IndependentInCarrier.Read(independent)))
		one := a.TermAs[Complex]("complex_ring.one")
		oneSet := a.TermAs[Set[Complex]]("{complex_ring.one}")
		finiteOne := a.Have(
			"the singleton containing one is finite",
			"finite({complex_ring.one})",
			By(
				finite_set.FiniteInsert.At(one, a.TermAs[Set[Complex]]("∅")),
				finite_set.FiniteRules.Inst[Complex]()))
		oneIn := a.Have(
			"the singleton lies in the complex plane",
			"{complex_ring.one} ⊆ ⋃complex_topology",
			BySets(complex_topology.ComplexTopologySpace))
		compactOne := a.Have(
			"the singleton containing one is compact",
			"compact_in(complex_topology, {complex_ring.one})",
			By(finiteOne, oneIn, compact.FiniteCompact.At(cTop, oneSet)))
		compactFaces := a.Have(
			"each face of the coefficient box has compact synthesis image",
			"∀e:A. e ∈ F ⇒ compact_in(norm_topology(M, v), «faces»(e))",
			Derive(func(b *Argument) {
				b.FixAs[A]("e")
				b.Assume()
				factors := b.Have(
					"a face has the singleton at e and closed discs at its other coordinates",
					"∀i:A. i ∈ F ⇒ compact_in(complex_topology, «faceFactors»(e, i))",
					Derive(func(c *Argument) {
						c.FixAs[A]("i")
						c.Assume()
						c.Cases(c.Term("i = e"))
						c.When(
							"at e the coefficient is one",
							func(e *Argument, same Fact) {
								e.Show(
									"the singleton is compact",
									By(same, compactOne))
							})
						c.Otherwise(
							"away from e the coefficient lies in the unit disc",
							func(e *Argument, other Fact) {
								e.Show(
									"the closed disc is compact",
									By(other, At(compactDisc, e.TermAs[Real]("&1"))))
							})
					}))
				b.Show(
					"synthesis preserves compactness of the coefficient face",
					By(
						norm,
						finite,
						vectorSet,
						factors,
						At(compactBox, M, v, F, b.TermAs[Fun[A, Set[Complex]]]("«faceFactors»(e)"))))
			}))
		finitelyMany := a.Have(
			"there are finitely many faces",
			"finite(«familyOfFaces»)",
			By(finite, finite_set.FiniteImage.At(faces, F)))
		compactMembers := a.Have(
			"all members of the family of faces are compact",
			"∀K:set(A). K ∈ «familyOfFaces» ⇒ compact_in(norm_topology(M, v), K)",
			By(
				compactFaces,
				set_image.ForallInImage.At(
					faces, F, a.TermAs[Set[Set[A]]]("λK:set(A). compact_in(norm_topology(M, v), K)"))))
		combinationsCompact := a.Have(
			"the union of the synthesized faces is compact",
			"compact_in(norm_topology(M, v), «normalizedCombinations»)",
			By(finitelyMany, compactMembers, compact.CompactUnions.At(vtop, familyOfFaces)))
		outside := a.Have(
			"the synthesized faces omit zero",
			"M.zero ∉ «normalizedCombinations»",
			Derive(func(b *Argument) {
				inside := b.SupposeNot()
				e, c, witnesses := b.Obtain2As[A, Fun[A, Complex]](
					"a face representing zero supplies a vector e and coefficients c",
					"∃e:A. ∃c:(A → complex). e ∈ F ∧ c ∈ «faceBox»(e) ∧ «linearCombination»(c) = M.zero",
					BySets(inside))
				parts := b.Conjuncts(
					witnesses,
					"e indexes the face",
					"the coefficients lie on that face",
					"the combination vanishes")
				atFace := b.Have(
					"the distinguished coordinate is one",
					"c(e) = complex_ring.one",
					BySets(
						parts[0],
						parts[1],
						indexed_functions.IndexedFunctionsCoordinate.At(F, zeroCoefficients,
							b.TermAs[Fun[A, Set[Complex]]]("«faceFactors»(e)"), e, c)))
				scalars := b.Have(
					"all coefficients are complex scalars",
					"∀i:A. i ∈ F ⇒ c(i) ∈ complex_ring.carrier",
					Derive(func(f *Argument) {
						f.FixAs[A]("i")
						f.Assume()
						f.Show(
							"every complex number is a scalar of the complex ring",
							By(complexScalar(f.TermAs[Complex]("c(i)"))))
					}))
				vanishing := b.Have(
					"independence forces its distinguished coefficient to vanish",
					"c(e) = complex_ring.zero",
					By(
						finite,
						scalars,
						parts[0],
						parts[2],
						set_order.SubsetRefl.At(F),
						linear_independence.IndependentVanishingCombination.Read(independent).At(F, c, e)))
				b.Show(
					"the complex scalar one is nonzero",
					ByArith(atFace, vanishing))
			}))
		mTop := a.TermAs[Set[Set[A]]]("metric_topology(M.carrier, norm_distance(M, v))")
		combinationsClosed := a.Have(
			"the compact set of normalized combinations is closed in the metric topology",
			"closed_in(metric_topology(M.carrier, norm_distance(M, v)), «normalizedCombinations»)",
			By(
				metric,
				combinationsCompact,
				NormTopologyDef.At(M, v),
				metric_space.MetricHausdorff.At(carrier, d),
				metric_space.MetricTopology.At(carrier, d),
				compact.CompactClosed.At(mTop, normalizedCombinations)))
		zeroIn := a.Have(
			"zero belongs to the carrier",
			"M.zero ∈ M.carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(mod))))
		closedReading := metric_space.ClosedIff.At(carrier, d, normalizedCombinations)
		combinationsSubset := a.Have(
			"the normalized combinations lie in the carrier",
			"«normalizedCombinations» ⊆ M.carrier",
			By(combinationsClosed, closedReading))
		δ, separation := a.ObtainAs[Real](
			"a ball about zero misses the closed set of normalized combinations",
			"∃δ:real. &0 < δ ∧ ball(M.carrier, norm_distance(M, v), M.zero, δ) ∩ «normalizedCombinations» = ∅",
			By(combinationsClosed, closedReading, zeroIn, outside))
		gap := a.Have(
			"δ bounds the norm of every normalized combination from below",
			"∀x:A. x ∈ «normalizedCombinations» ⇒ δ ≤ v(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				in := b.Assume()
				inM := b.Have(
					"the point is a vector of the module",
					"x ∈ M.carrier",
					By(in, combinationsSubset, set_basic.SubsetDef.At(normalizedCombinations, carrier)))
				ball := b.TermAs[Set[A]]("ball(M.carrier, norm_distance(M, v), M.zero, δ)")
				out := b.Have(
					"a normalized combination cannot lie in the disjoint ball",
					"x ∉ ball(M.carrier, norm_distance(M, v), M.zero, δ)",
					By(
						separation,
						in,
						set_basic.InInter.At(ball, normalizedCombinations, x),
						set_basic.NotInEmpty.At(x)))
				far := b.Have(
					"its distance from the centre is at least δ",
					"¬(norm_distance(M, v, M.zero, x) < δ)",
					BySets(out, inM, metric_space.BallDef.At(carrier, d, zero, δ)))
				b.Show(
					"the distance from zero is the norm",
					ByArith(
						far,
						mod,
						inM,
						zeroIn,
						metric_space.DistSym.Read(metric).AsFact().At(zero, x),
						NormDistanceZero.At(M, v, x)))
			}))
		a.Take(δ)
		a.Show(
			"the ball radius works for all normalized combinations",
			SplitConj(
				Case(
					"the radius is positive",
					By(separation)),
				Case(
					"normalized coefficients lie on one of the faces",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[A, Complex]]("c")
						normalized := b.Conjuncts(
							b.Assume(),
							"the moduli are at most one",
							"the coefficients vanish off F",
							"one coefficient is one")
						_, distinguished := b.UnpackAs[A](normalized[2], "e")
						factors := b.Have(
							"each active coefficient belongs to the corresponding factor",
							"∀i:A. i ∈ F ⇒ c(i) ∈ «faceFactors»(e, i)",
							Derive(func(e *Argument) {
								i := e.FixAs[A]("i")
								in := e.Assume()
								e.Cases(e.Term("i = e"))
								e.When(
									"the distinguished coefficient lies in the singleton",
									func(f *Argument, same Fact) {
										f.Show(
											"it equals one",
											BySets(Normalized, same, distinguished))
									})
								e.Otherwise(
									"the remaining coefficients lie in the closed unit disc",
									func(f *Argument, other Fact) {
										f.Show(
											"their moduli are bounded by one",
											BySets(Normalized, other, in, normalized[0].At(i)))
									})
							}))
						faceFactors := b.TermAs[Fun[A, Set[Complex]]]("«faceFactors»(e)")
						faceBox := b.TermAs[Set[Fun[A, Complex]]]("«faceBox»(e)")
						coefficients := b.Have(
							"the coefficients belong to the face box",
							"c ∈ «faceBox»(e)",
							BySets(
								factors,
								normalized[1],
								indexed_functions.IndexedFunctionsDef.At(F, zeroCoefficients, faceFactors)))
						onFace := b.Have(
							"the vector belongs to the synthesized face",
							"«linearCombination»(c) ∈ «faces»(e)",
							By(coefficients, set_image.FunInImage.At(syn, faceBox, c)))
						isNormalized := b.Have(
							"so the combination is one of the normalized combinations",
							"«linearCombination»(c) ∈ «normalizedCombinations»",
							BySets(distinguished, onFace))
						b.Show(
							"apply the lower bound to the normalized combination",
							By(isNormalized, gap.At(b.TermAs[A]("«linearCombination»(c)"))))
					}))))
	})
}

func normControlsFiniteCoordinates(ctx *Script, gap, scaleSum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(NormedSpace.Statement(Statement{
		Binders:    "∀F:set(A).",
		Hypotheses: []string{"finite(F)", "module_independent(complex_ring, M, F)"},
		Conclusion: "∃δ:real. " +
			"    &0 < δ ∧ " +
			"    (∀c:(A → complex). ∀i:A. " +
			"        (∀j:A. j ∉ F ⇒ c(j) = complex_ring.zero) ∧ i ∈ F ⇒ " +
			"        δ * |c(i)| ≤ v(«linearCombination»(c)))",
		Abbrev: Abbrev{
			{Name: "linearCombination", Text: "λc:A → complex. " +
				"    module_sum(M.add, M.zero, F, λj:A. M.smul(c(j), j))"},
			{Name: "moduli", Text: "image(λj:A. |c(j)|, F)"},
			{Name: "largest", Text: "|c(e)|"},
			{Name: "inverseCoefficient", Text: "complex_inv(c(e))"},
			{Name: "normalizedCoefficients", Text: "λj:A. «inverseCoefficient» * c(j)"},
		},
	}), func(a *Argument, M *Expr[ModuleOps[Complex, A]], v *Arrow[A, Real], norm NormedSpaceFact[on.M],
		F *Expr[Set[A]], finite, independent Fact) {
		laws := readNormed(a, norm)
		mod, definite, homogeneous := laws.moduleOn, laws.definite, laws.homogeneous
		FIn := a.Have(
			"the independent vectors belong to the carrier",
			"F ⊆ M.carrier",
			By(linear_independence.IndependentInCarrier.Read(independent)))
		δ, separation := a.UnpackAs[Real](GroupPremises(norm, finite, independent, At(gap, M, v, F)), "δ")
		bounds := a.Conjuncts(
			separation,
			"δ is positive",
			"δ bounds the normalized combinations")
		a.Take(δ)
		a.Show(
			"the same δ controls every coordinate",
			SplitConj(
				Case(
					"δ is positive",
					By(bounds[0])),
				Case(
					"compare each coordinate to the largest modulus",
					Derive(func(b *Argument) {
						c := b.FixAs[Fun[A, Complex]]("c")
						i := b.FixAs[A]("i")
						given := b.Conjuncts(
							b.Assume(),
							"the coefficients vanish off F",
							"i belongs to F")
						combination := b.TermAs[A]("«linearCombination»(c)")
						termsIn := b.Have(
							"the summands belong to the carrier",
							"∀j:A. j ∈ F ⇒ M.smul(c(j), j) ∈ M.carrier",
							Derive(func(d *Argument) {
								j := d.FixAs[A]("j")
								in := d.Assume()
								jIn := d.Have(
									"the basis vector belongs to the carrier",
									"j ∈ M.carrier",
									BySets(in, FIn))
								d.Show(
									"scale the vector by its coefficient",
									By(
										jIn,
										set_basic.InUniv.At(d.TermAs[Complex]("c(j)")),
										module.SmulIn.Read(mod).AsFact().At(d.TermAs[Complex]("c(j)"), j)))
							}))
						sumIn := b.Have(
							"the sum is a vector of the module",
							"«linearCombination»(c) ∈ M.carrier",
							By(
								finite,
								termsIn,
								module.ModuleSumIn.Read(mod).At(F, b.TermAs[Fun[A, A]]("λj:A. M.smul(c(j), j)"))))
						b.Cases(b.Term("c(i) = complex_ring.zero"))
						b.When(
							"a zero coefficient is bounded by nonnegativity of the norm",
							func(d *Argument, isZero Fact) {
								d.Show(
									"the left side vanishes",
									ByArith(isZero, sumIn, definite.At(combination)))
							})
						b.Otherwise(
							"normalize by a coefficient of maximal modulus",
							func(d *Argument, nonzero Fact) {
								abs := d.TermAs[Fun[A, Real]]("λj:A. |c(j)|")
								moduli := d.TermAs[Set[Real]]("«moduli»")
								finiteModuli := d.Have(
									"the set of moduli is finite",
									"finite(«moduli»)",
									By(finite, finite_set.FiniteImage.At(abs, F)))
								modulusIn := d.Have(
									"the modulus at i is one of the moduli",
									"|c(i)| ∈ «moduli»",
									By(given[1], set_image.FunInImage.At(abs, F, i)))
								nonempty := d.Have(
									"there is at least one modulus",
									"«moduli» ≠ ∅",
									BySets(modulusIn))
								maximum := d.Have(
									"the finite set of moduli attains its supremum",
									"sup(«moduli») ∈ «moduli» ∧ (∀r:real. r ∈ «moduli» ⇒ r ≤ sup(«moduli»))",
									By(finiteModuli, nonempty, real_sup_inf.SupFiniteAttained.At(moduli)))
								e, attained := d.ObtainAs[A](
									"a basis vector e attains the maximum",
									"∃e:A. e ∈ F ∧ |c(e)| = sup(«moduli»)",
									BySets(maximum))
								dominates := d.Have(
									"the modulus at e bounds every coefficient",
									"∀j:A. j ∈ F ⇒ |c(j)| ≤ «largest»",
									Derive(func(f *Argument) {
										j := f.FixAs[A]("j")
										in := f.Assume()
										jIn := f.Have(
											"the modulus at j is in the set",
											"|c(j)| ∈ «moduli»",
											By(in, set_image.FunInImage.At(abs, F, j)))
										f.Show(
											"use the supremum attained at e",
											By(jIn, maximum, attained))
									}))
								positiveI := d.Have(
									"the nonzero coefficient at i has positive modulus",
									"&0 < |c(i)|",
									ByArith(
										nonzero,
										complex_abs.AbsNonneg.At(d.TermAs[Complex]("c(i)")),
										complex_abs.AbsEqZero.At(d.TermAs[Complex]("c(i)"))))
								positive := d.Have(
									"the maximum modulus is positive",
									"&0 < «largest»",
									ByArith(positiveI, given[1], dominates.At(i)))
								largest := d.TermAs[Real]("«largest»")
								inv := d.TermAs[Complex]("«inverseCoefficient»")
								nonzeroMax := d.Have(
									"the maximizing coefficient is nonzero",
									"c(e) ≠ complex_ring.zero",
									ByArith(positive, complex_abs.AbsEqZero.At(d.TermAs[Complex]("c(e)"))))
								unit := d.Have(
									"its inverse rescales the coefficient at e to one",
									"«inverseCoefficient» * c(e) = complex_ring.one",
									By(nonzeroMax, field.MulLeftInverse.Read(complex_field.Field).At(d.TermAs[Complex]("c(e)"))))
								invNonneg := d.Have(
									"the inverse of the maximum modulus is nonnegative",
									"&0 ≤ real_inv(«largest»)",
									ByArith(positive, At(real_order_field.InvNonneg, largest)))
								invCancel := d.Have(
									"the reciprocal cancels its positive modulus",
									"real_inv(«largest») * «largest» = &1",
									ByArith(positive, field.MulLeftInverse.Read(real_field.Field).At(largest)))
								normalized := d.TermAs[Fun[A, Complex]]("«normalizedCoefficients»")
								normedModuli := d.Have(
									"every normalized coefficient on F has modulus at most one",
									"∀j:A. j ∈ F ⇒ |«inverseCoefficient» * c(j)| ≤ &1",
									Derive(func(f *Argument) {
										j := f.FixAs[A]("j")
										in := f.Assume()
										absJ := f.TermAs[Real]("|c(j)|")
										le := f.Have(
											"j is dominated by the maximum",
											"|c(j)| ≤ «largest»",
											By(in, dominates.At(j)))
										f.Show(
											"multiply by the nonnegative reciprocal modulus",
											ByArith(
												le,
												invNonneg,
												invCancel,
												complex_abs.AbsInv.At(d.TermAs[Complex]("c(e)")),
												complex_abs.AbsMul.At(inv, f.TermAs[Complex]("c(j)")),
												At(real_order_ring.LessEqMulLeft, f.TermAs[Real]("real_inv(«largest»)"), absJ, largest)))
									}))
								off := d.Have(
									"normalization preserves the zero coefficients off F",
									"∀j:A. j ∉ F ⇒ «inverseCoefficient» * c(j) = complex_ring.zero",
									Derive(func(f *Argument) {
										j := f.FixAs[A]("j")
										out := f.Assume()
										f.Show(
											"scaling zero gives zero",
											ByArith(out, given[0].At(j)))
									}))
								one := d.Have(
									"e witnesses a normalized coefficient equal to one",
									"∃j:A. j ∈ F ∧ «inverseCoefficient» * c(j) = complex_ring.one",
									Derive(func(f *Argument) {
										f.Take(e)
										f.Show(
											"the maximizing coefficient becomes one",
											By(attained, unit))
									}))
								lower := d.Have(
									"the normalized combination has norm at least δ",
									"δ ≤ v(«linearCombination»(«normalizedCoefficients»))",
									By(bounds[1].At(normalized), normedModuli, off, one))
								scaled := d.Have(
									"normalizing coefficients scales their combination",
									"«linearCombination»(«normalizedCoefficients») = "+
										"M.smul(«inverseCoefficient», «linearCombination»(c))",
									By(mod, finite, FIn, At(scaleSum, M, F, inv, c)))
								value := d.Have(
									"the scaled norm is the inverse modulus times the original norm",
									"v(M.smul(«inverseCoefficient», «linearCombination»(c))) = "+
										"|«inverseCoefficient»| * v(«linearCombination»(c))",
									By(sumIn, homogeneous.At(inv, combination)))
								quotient := d.Have(
									"the original norm divided by the maximum modulus is at least δ",
									"δ ≤ v(«linearCombination»(c)) / «largest»",
									ByArith(
										lower,
										scaled,
										value,
										complex_abs.AbsInv.At(d.TermAs[Complex]("c(e)")),
										real_field.RealDivDef.At(d.TermAs[Real]("v(«linearCombination»(c))"), largest)))
								maxBound := d.Have(
									"multiply by the positive maximum modulus",
									"δ * «largest» ≤ v(«linearCombination»(c))",
									By(
										positive,
										quotient,
										At(real_order_field.LessEqDivMulLeft, δ, d.TermAs[Real]("v(«linearCombination»(c))"), largest)))
								iBound := d.Have(
									"the coefficient at i is bounded by the maximum",
									"|c(i)| ≤ «largest»",
									By(given[1], dominates.At(i)))
								d.Show(
									"the norm also bounds δ times the modulus of the coefficient at i",
									ByArith(
										iBound,
										bounds[0],
										maxBound,
										At(real_order_ring.LessEqMulLeft, δ, d.TermAs[Real]("|c(i)|"), largest)))
							})
					}))))
	})
}

// FiniteDimensionalHeineBorel — a closed norm-bounded subset of a finite-dimensional
// submodule is compact. A positive norm bound on the normalized basis combinations
// bounds every coefficient, placing the subset inside a compact image of a product
// of closed complex discs.
var FiniteDimensionalHeineBorel = finiteDimensionalHeineBorelThm{family.Add(registry.ProofEntry{
	Name: "FiniteDimensionalHeineBorel",
	Key:  "prop_ad631fbb6b8948f3",
	Reading: "The finite-dimensional submodule E carries S; M itself may " +
		"be infinite dimensional, and S is closed and bounded in the norm of M.",
	Build: family.Sections(NormedSpace.Statement(Statement{
		Binders: "∀E S:set(A). ∀B:real.",
		Hypotheses: []string{
			"submodule(complex_ring, M, E)",
			"finite_dimensional(complex_ring, restrict_module(M, E))",
			"S ⊆ E",
			"closed_in(norm_topology(M, v), S)",
			"∀x:A. x ∈ S ⇒ v(x) ≤ B",
		},
		Conclusion: "compact_in(norm_topology(M, v), S)",
		Abbrev: Abbrev{
			{Name: "basisCombination", Text: "λc:A → complex. " +
				"    module_sum(M.add, M.zero, F, λi:A. M.smul(c(i), i))"},
			{Name: "boundDisc", Text: "{z:complex | |z| ≤ B / δ}"},
			{Name: "discFactors", Text: "λi:A. «boundDisc»"},
			{Name: "zeroFunction", Text: "λi:A. complex_ring.zero"},
			{Name: "boundedCoefficients", Text: "indexed_functions(F, «zeroFunction», «discFactors»)"},
			{Name: "boundedCombinations", Text: "image(«basisCombination», «boundedCoefficients»)"},
			{Name: "coordinates", Text: "module_basis_coordinates(complex_ring, restrict_module(M, E), F, x)"},
		},
	}), buildFiniteDimensionalHeineBorel),
})}

func buildFiniteDimensionalHeineBorel(ctx *Script, headline string) *GoalStackNode {
	scaleContinuous := normScaleVectorContinuous(ctx)
	translation := normDistanceTranslate(ctx)
	addition := normAdditionContinuous(ctx, translation)
	finiteSum := normFiniteSumContinuous(ctx, addition)
	compactBox := compactCoefficientCombinations(ctx, scaleContinuous, finiteSum)
	scaleSum := scaleFiniteCombination(ctx)
	compactDisc := compactModulusDisc(ctx)
	gap := positiveGapForNormalizedCombinations(ctx, compactBox, compactDisc)
	coordinateBound := normControlsFiniteCoordinates(ctx, gap, scaleSum)
	return ctx.Theorem(headline, func(
		a *Argument,
		M *Expr[ModuleOps[Complex, A]],
		v *Arrow[A, Real],
		norm NormedSpaceFact[on.M],
		E, S *Expr[Set[A]],
		B *Expr[Real],
		sub, dimension, inSubmodule, closed, bounded Fact,
	) {
		mod := readNormed(a, norm).moduleOn
		restrictedModule := a.Have(
			"the restriction to the submodule is a module",
			"module_on(complex_ring, restrict_module(M, E))",
			By(sub, submodule.SubmoduleModuleOn.Read(mod).At(E)))
		F, basis := a.UnpackAs[Set[A]](a.Unfolded(dimension, module_dimension.FiniteDimensionalDef), "F")
		basisParts := a.Conjuncts(
			basis,
			"the basis is finite",
			"the basis spans E and is independent there")
		finite, basisOnE := basisParts[0], basisParts[1]
		independent := a.Have(
			"the basis of the submodule is independent in the ambient module",
			"module_independent(complex_ring, M, F)",
			By(basisOnE, sub, linear_independence.BasisRestrict.Read(mod).At(E, F)))
		basisIn := a.Have(
			"the basis lies in the ambient carrier",
			"F ⊆ M.carrier",
			By(linear_independence.IndependentInCarrier.Read(independent)))
		δ, estimate := a.UnpackAs[Real](
			GroupPremises(norm, finite, independent, At(coordinateBound, M, v, F)), "δ")
		control := a.Conjuncts(
			estimate,
			"δ is positive",
			"the norm controls every basis coefficient")
		factors := a.TermAs[Fun[A, Set[Complex]]]("«discFactors»")
		coefficientBox := a.TermAs[Set[Fun[A, Complex]]]("«boundedCoefficients»")
		combinationBox := a.TermAs[Set[A]]("«boundedCombinations»")
		synthesis := a.TermAs[Fun[Fun[A, Complex], A]]("«basisCombination»")
		compactFactors := a.Have(
			"the coefficient discs of radius B/δ are compact",
			"∀i:A. i ∈ F ⇒ compact_in(complex_topology, «boundDisc»)",
			By(At(compactDisc, a.TermAs[Real]("B / δ"))))
		compactImage := a.Have(
			"the image of the coefficient box is compact",
			"compact_in(norm_topology(M, v), «boundedCombinations»)",
			By(norm, finite, basisIn, compactFactors, At(compactBox, M, v, F, factors)))
		contained := a.Have(
			"each point of S is synthesized from coefficients in the box",
			"S ⊆ «boundedCombinations»",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				in := b.Assume()
				xIn := b.Have(
					"a point of S lies in the restricted carrier",
					"x ∈ restrict_module(M, E).carrier",
					BySets(in, inSubmodule))
				coords := b.TermAs[Fun[A, Complex]]("«coordinates»")
				basisLaw := module_dimension.BasisCoordinatesSpec.Read(restrictedModule).AsFact().At(F, x)
				off := b.Have(
					"basis coordinates vanish off the basis",
					"∀i:A. i ∉ F ⇒ «coordinates»(i) = complex_ring.zero",
					By(finite, basisOnE, xIn, basisLaw))
				expansion := b.Have(
					"the basis coordinates synthesize x in the ambient module",
					"«basisCombination»(«coordinates») = x",
					By(finite, basisOnE, xIn, basisLaw))
				boundedCoordinates := b.Have(
					"each active coefficient has modulus at most B/δ",
					"∀i:A. i ∈ F ⇒ |«coordinates»(i)| ≤ B / δ",
					Derive(func(c *Argument) {
						i := c.FixAs[A]("i")
						iIn := c.Assume()
						controlled := c.Have(
							"δ times the coordinate modulus is bounded by the norm of x",
							"δ * |«coordinates»(i)| ≤ v(x)",
							By(off, expansion, iIn, control[1].At(coords, i)))
						rescale := c.Have(
							"B bounds the coordinate modulus times δ",
							"|«coordinates»(i)| * δ ≤ B",
							ByArith(controlled, in, bounded.At(x)))
						c.Show(
							"divide by the positive δ",
							By(
								control[0],
								rescale,
								At(real_order_field.LessEqDivMulLeft, c.TermAs[Real]("|«coordinates»(i)|"), B, δ)))
					}))
				inBox := b.Have(
					"the coordinates lie in the coefficient box",
					"«coordinates» ∈ «boundedCoefficients»",
					BySets(
						off,
						boundedCoordinates,
						indexed_functions.IndexedFunctionsDef.At(F, b.TermAs[Fun[A, Complex]]("«zeroFunction»"), factors)))
				b.Show(
					"x is the image of those coordinates",
					By(inBox, expansion, set_image.FunInImage.At(synthesis, coefficientBox, coords)))
			}))
		intersection := a.Have(
			"intersecting the image with S leaves S",
			"«boundedCombinations» ∩ S = S",
			By(
				contained,
				set_order.SubsetInterAbsorption.At(S, combinationBox),
				set_algebra.InterComm.At(combinationBox, S)))
		a.Show(
			"a compact set intersected with a closed set is compact",
			By(
				intersection,
				compactImage,
				closed,
				compact.CompactInterClosed.At(a.TermAs[Set[Set[A]]]("norm_topology(M, v)"), combinationBox, S)))
	})
}
