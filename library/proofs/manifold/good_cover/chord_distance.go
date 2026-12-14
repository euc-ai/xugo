package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_algebra"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/function_support"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// WeightedChartCoordinateSmooth — multiplying a chart coordinate by its
// partition weight gives a smooth function on the entire manifold.
var WeightedChartCoordinateSmooth = weightedChartCoordinateSmoothThm{family.Add(registry.ProofEntry{
	Name: "WeightedChartCoordinateSmooth",
	Key:  "prop_2b87d775abd2145a",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀k i:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "smooth_manifold_function(M, «feature»)",
		Abbrev: Abbrev{
			{Name: "feature", Text: "λx:A. ρ(k, x) * snd(c(k), x, i)"},
			{Name: "weight support", Text: "function_support(M.topology, &0, ρ(k))"},
			{Name: "chart domain", Text: "fst(c(k))"},
			{Name: "coordinate image", Text: "image(snd(c(k)), «chart domain»)"},
			{Name: "restricted weight", Text: "normalize_on(«chart domain», &0, ρ(k))"},
			{Name: "restricted coordinate", Text: "normalize_on(«chart domain», &0, λx:A. snd(c(k), x, i))"},
			{Name: "feature support", Text: "function_support(M.topology, &0, «feature»)"},
			{Name: "chart submanifold", Text: "open_submanifold(M, «chart domain»)"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow[Nat, Fun[A, Real]],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		k, i *Expr[Nat],
		partition Fact,
	) {
		chart := a.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c(k)")
		weight := a.TermAs[Fun[A, Real]]("ρ(k)")
		coordinate := a.TermAs[Fun[A, Real]]("λx:A. snd(c(k), x, i)")
		dimension := a.TermAs[Nat]("M.dim")
		topology := a.TermAs[Set[Set[A]]]("M.topology")
		domain := a.TermAs[Set[A]]("«chart domain»")
		zero := a.TermAs[Real]("&0")
		feature := a.TermAs[Fun[A, Real]]("«feature»")
		support := a.TermAs[Set[A]]("«feature support»")
		restrictedWeight := a.TermAs[Fun[A, Real]]("«restricted weight»")
		restrictedCoordinate := a.TermAs[Fun[A, Real]]("«restricted coordinate»")
		chartSubmanifold := a.TermAs[ManifoldOps[A]]("«chart submanifold»")
		partitionChart := a.Have(
			"the partition weight is smooth and its support lies inside its compatible chart",
			"smooth_manifold_on(M) ∧ "+
				"compatible_chart(M, c(k)) ∧ "+
				"smooth_manifold_function(M, ρ(k)) ∧ "+
				"«weight support» ⊆ «chart domain»",
			By(partition, ChartPartitionDef.At(M, ρ, c)))
		openChart := a.Have(
			"the chart domain is open in the manifold",
			"«chart domain» ∈ M.topology ∧ is_topology(M.topology)",
			By(
				partitionChart,
				smooth_manifold.CompatibleChartDomainOpen.At(M, chart),
				smooth_manifold.SmoothManifoldTopology.At(M)))
		valuesAreVectors := a.Have(
			"the chart associates a vector of the manifold dimension to each point of its domain",
			"∀x:A. x ∈ «chart domain» ⇒ vec⟨M.dim⟩(snd(c(k), x))",
			By(
				partitionChart,
				smooth_manifold.CompatibleChartIsChart.At(M, chart),
				At(smooth_manifold.ChartCoordinateVector.Inst[A](), dimension, topology, chart)))
		imageIsEuclidean := a.Have(
			"the chart image lies in Euclidean space of the manifold dimension",
			"«coordinate image» ⊆ {u:num → real | vec⟨M.dim⟩(u)}",
			BySets(valuesAreVectors))
		smoothCoordinate := a.Have(
			"the coordinate projection gives a smooth coordinate function on the chart domain",
			"smooth_manifold_function(«chart submanifold», «restricted coordinate»)",
			By(
				imageIsEuclidean,
				partitionChart,
				vec_smooth.SmoothCoordinate.At(dimension, a.TermAs[Set[Fun[Nat, Real]]]("«coordinate image»"), i),
				smooth_manifold.CoordinateFunctionSmooth.At(
					M, chart, a.TermAs[Fun[Fun[Nat, Real], Real]]("λu:(num → real). u(i)")),
				functions.ComposeApply))
		weightVanishes := a.Have(
			"the weight vanishes away from its chart domain",
			"∀x:A. x ∉ «chart domain» ⇒ ρ(k, x) = &0",
			By(
				partitionChart,
				At(smooth_manifold.SmoothFunctionVanishesOff.Inst[A](), M, weight),
				At(
					function_support.SupportOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Real]()),
					topology,
					zero,
					weight),
				set_basic.SubsetDef.At(a.TermAs[Set[A]]("«weight support»"), domain)))
		product := a.Have(
			"the weighted coordinate equals the product of the two functions restricted to the chart domain",
			"«feature» = λx:A. «restricted weight»(x) * «restricted coordinate»(x)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				x := b.FixAs[A]("x")
				b.Show(
					"the factors agree on the chart domain, and both products vanish outside it",
					By(
						weightVanishes.At(x),
						functions.NormalizeOnIn.At(domain, zero, weight, x),
						functions.NormalizeOnIn.At(domain, zero, coordinate, x),
						functions.NormalizeOnOut.At(domain, zero, weight, x),
						real_ring.MulLeftZero))
			}))
		smoothInChart := a.Have(
			"the weighted coordinate is smooth on the chart submanifold",
			"smooth_manifold_function(«chart submanifold», «feature»)",
			Simp(Fwd(product)),
			By(
				smoothCoordinate,
				openChart,
				partitionChart,
				smooth_manifold.FunctionRestrict.At(M, domain, weight),
				smooth_manifold.FunctionMul.At(chartSubmanifold, restrictedWeight, restrictedCoordinate)))
		productSupport := a.Have(
			"the support of the product lies in the intersection of both supports",
			"«feature support» ⊆ «weight support» ∩ function_support(M.topology, &0, λx:A. snd(c(k), x, i))",
			By(
				function_support.SupportProduct.At(
					topology,
					zero,
					zero,
					zero,
					weight,
					coordinate,
					a.TermAs[Fun2[Real, Real, Real]]("λa b:real. a * b")),
				real_ring.MulLeftZero,
				real_ring.MulRightZero))
		supportInside := a.Have(
			"the weighted coordinate has support inside the chart domain",
			"«feature support» ⊆ «chart domain»",
			BySets(productSupport, partitionChart))
		supportUnchanged := a.Have(
			"restricting to the chart domain keeps the whole support",
			"function_support(subtopology(M.topology, «chart domain»), &0, «feature») = «feature support»",
			By(
				supportInside,
				openChart,
				function_support.SupportRestrictOpen.At(topology, zero, feature, domain),
				set_algebra.InterComm.At(domain, support),
				set_order.SubsetInterAbsorption.At(support, domain)))
		a.Show(
			"the support is closed in the manifold, so extension by zero is smooth",
			By(
				supportUnchanged,
				smoothInChart,
				openChart,
				partitionChart,
				function_support.SupportClosed.At(topology, zero, feature),
				smooth_manifold.FunctionExtendZero.At(M, domain, feature)))
	}),
})}

// ChordDistanceFinitePrefix — a cutoff past every nonzero weight at two
// points lets their chord distance be read as a finite sum.
var ChordDistanceFinitePrefix = chordDistanceFinitePrefixThm{family.Add(registry.ProofEntry{
	Name: "ChordDistanceFinitePrefix",
	Key:  "prop_be69ace8808a5fe3",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀x y:A. " +
			"∀N:num.",
		Hypotheses: []string{"∀k:num. N ≤ k ⇒ ρ(k, x) = &0 ∧ ρ(k, y) = &0"},
		Conclusion: "chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y)",
		Abbrev: Abbrev{
			{Name: "chord term", Text: "λk:num. λx:A. λy:A. " +
				"    (ρ(k, x) - ρ(k, y)) * (ρ(k, x) - ρ(k, y)) + " +
				"    Σ_{i<M.dim} (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i)) * " +
				"    (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i))"},
			{Name: "active chord indices", Text: "{k:num | ρ(k, x) ≠ &0 ∨ ρ(k, y) ≠ &0}"},
			{Name: "cutoff indices", Text: "{k:num | k < N}"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		x, y *Expr[A],
		N *Expr[Nat],
		vanishes Fact,
	) {
		active := a.TermAs[Set[Nat]]("«active chord indices»")
		cutoff := a.TermAs[Set[Nat]]("«cutoff indices»")
		term := a.TermAs[Fun[Nat, Real]]("λk:num. «chord term»(k, x, y)")
		insideCutoff := a.Have(
			"every active index lies below the cutoff",
			"«active chord indices» ⊆ «cutoff indices»",
			BySets(vanishes, nat_order.NotLessThan))
		inactiveZero := a.Have(
			"the chord term vanishes at every extra index below the cutoff",
			"∀k:num. k ∈ «cutoff indices» ∧ k ∉ «active chord indices» ⇒ «chord term»(k, x, y) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				extra := b.Assume()
				zeroWeights := b.Have(
					"both weights vanish at this index",
					"ρ(k, x) = &0 ∧ ρ(k, y) = &0",
					BySets(extra))
				b.Show(
					"every squared coordinate difference is zero",
					Simp(Fwd(zeroWeights), Fwd(real_ring.MulLeftZero), Fwd(real_ring.SubRefl), Fwd(real_sum.Zero)),
					ByArith())
			}))
		a.Show(
			"extending the active set to the whole prefix adds only zero terms",
			Simp(Fwd(ChordDistanceDef)),
			By(inactiveZero, insideCutoff, real_sum.Superset.At(active, cutoff, term)))
	}),
})}

// ChartPartitionPositiveWeight — every manifold point has a positive
// partition weight and belongs to that weight's chart.
var ChartPartitionPositiveWeight = chartPartitionPositiveWeightThm{family.Add(registry.ProofEntry{
	Name: "ChartPartitionPositiveWeight",
	Key:  "prop_23bdbc790a513a50",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology"},
		Conclusion: "∃k:num. &0 < ρ(k, p) ∧ compatible_chart(M, c(k)) ∧ p ∈ fst(c(k))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		activeChart := ctx.Lemma(Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀ρ:(num → A → real). " +
				"∀c:(num → prod(set(A), A → num → real)). " +
				"∀p:A. " +
				"∀k:num.",
			Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "ρ(k, p) ≠ &0"},
			Conclusion: "&0 < ρ(k, p) ∧ compatible_chart(M, c(k)) ∧ p ∈ fst(c(k))",
		}, func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ρ *Arrow2[Nat, A, Real],
			c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
			p *Expr[A],
			k *Expr[Nat],
			atPoint Fact,
		) {
			partitionChart := a.Have(
				"the weight is nonnegative and supported inside its compatible chart",
				"&0 ≤ ρ(k, p) ∧ compatible_chart(M, c(k)) ∧ function_support(M.topology, &0, ρ(k)) ⊆ fst(c(k))",
				By(atPoint, ChartPartitionDef.At(M, ρ, c)))
			topology := a.TermAs[Set[Set[A]]]("M.topology")
			zero := a.TermAs[Real]("&0")
			weight := a.TermAs[Fun[A, Real]]("ρ(k)")
			support := a.TermAs[Set[A]]("function_support(M.topology, &0, ρ(k))")
			domain := a.TermAs[Set[A]]("fst(c(k))")
			inSupport := a.Have(
				"the weight is nonzero at p, so its support contains p",
				"p ∈ function_support(M.topology, &0, ρ(k))",
				By(atPoint, function_support.SupportOutside.At(topology, zero, weight, p)))
			a.Show(
				"the weight is positive and its support puts p in the chart domain",
				ByArith(inSupport, partitionChart, atPoint, set_basic.SubsetDef.At(support, domain)))
		})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				ρ *Arrow2[Nat, A, Real],
				c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
				p *Expr[A],
				atPoint Fact,
			) {
				partitionLaw := ChartPartitionDef.At(M, ρ, c)
				_, tail := a.ObtainAs[Nat](
					"local finite support gives a cutoff at p",
					"∃N:num. ∀j:num. N ≤ j ⇒ ρ(j, p) = &0",
					By(atPoint, partitionLaw))
				one := a.Have(
					"the weights through the cutoff sum to one",
					"Σ_{k<N} ρ(k, p) = &1",
					By(tail, atPoint, partitionLaw))
				oneNonzero := a.Have(
					"one is nonzero",
					"&1 ≠ &0",
					ByArith())
				k, nonzero := a.ObtainAs[Nat](
					"a zero weight at every index would give a zero sum",
					"∃k:num. ρ(k, p) ≠ &0",
					By(
						oneNonzero,
						one,
						real_sum.EqZero.At(
							a.TermAs[Set[Nat]]("{j:num | j < N}"),
							a.TermAs[Fun[Nat, Real]]("λj:num. ρ(j, p)"))))
				a.Show(
					"take an index with nonzero weight and use its chart",
					Witness(k),
					By(nonzero, atPoint, At(ctx.AtTypeVars(activeChart, TypeBinder.BindA[A]()), M, ρ, c, p, k)))
			})
	}),
})}

type chartScalar = Fun[Fun[Nat, Real], Real]

func hessianAtZeroOfSquare(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀U:set(num → real). ∀h:((num → real) → real). ∀x:(num → real). ∀i j:num.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_on⟨n⟩(U, h)",
			"x ∈ U",
			"h(x) = &0",
			"i < n",
			"j < n",
		},
		Conclusion: "partial_derivative(partial_derivative(«square function», i), j, x) = " +
			"&2 * partial_derivative(h, i, x) * partial_derivative(h, j, x)",
		Abbrev: Abbrev{
			{Name: "square function", Text: "λy:(num → real). h(y) * h(y)"},
			{Name: "mixed partial", Text: "partial_derivative(partial_derivative(h, i), j, x)"},
			{Name: "square slope", Text: "λy:(num → real). " +
				"    partial_derivative(h, i, y) * h(y) + h(y) * partial_derivative(h, i, y)"},
			{Name: "first product slope", Text: "«mixed partial» * h(x) + " +
				"partial_derivative(h, i, x) * partial_derivative(h, j, x)"},
			{Name: "second product slope", Text: "partial_derivative(h, j, x) * " +
				"partial_derivative(h, i, x) + " +
				"h(x) * «mixed partial»"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		h *Arrow[Fun[Nat, Real], Real],
		x *Arrow[Nat, Real],
		i, j *Expr[Nat],
		hypotheses Fact,
	) {
		square := a.TermAs[chartScalar]("«square function»")
		first := a.TermAs[chartScalar]("partial_derivative(h, i)")
		slope := a.TermAs[chartScalar]("«square slope»")
		derivative := a.Have(
			"the first partial of the square is the product-rule sum on the open set",
			"∀y:(num → real). y ∈ U ⇒ partial_derivative(«square function», i, y) = «square slope»(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				inU := b.Assume()
				dy := b.TermAs[Real]("partial_derivative(h, i, y)")
				b.Show(
					"differentiate both copies of h",
					By(
						inU,
						hypotheses,
						vec_smooth.SmoothPartial.At(n, U, h, i),
						vec_smooth.PartialDerivativeMul.At(h, h, i, y, dy, dy),
						vec_smooth.PartialDerivativeValue.At(square, i, y, b.TermAs[Real]("«square slope»(y)"))))
			}))
		local := a.Have(
			"the second partial only reads the first partial on the open set",
			"partial_derivative(partial_derivative(«square function», i), j, x) = "+
				"partial_derivative(«square slope», j, x)",
			By(
				derivative,
				hypotheses,
				vec_smooth.PartialDerivativeOpenLocal.At(
					n, U, a.TermAs[chartScalar]("partial_derivative(«square function», i)"), slope, j, x)))
		mixed := a.TermAs[Real]("«mixed partial»")
		other := a.TermAs[Real]("partial_derivative(h, j, x)")
		products := a.Have(
			"the two products in the first partial differentiate by Leibniz's rule",
			"partial_derivative_at(λy:(num → real). partial_derivative(h, i, y) * h(y), "+
				"    j, "+
				"    x, "+
				"    «first product slope») ∧ "+
				"partial_derivative_at(λy:(num → real). h(y) * partial_derivative(h, i, y), "+
				"    j, "+
				"    x, "+
				"    «second product slope»)",
			By(
				hypotheses,
				vec_smooth.SmoothPartial.At(n, U, h, i),
				vec_smooth.SmoothPartial.At(n, U, h, j),
				vec_smooth.SmoothPartial.At(n, U, first, j),
				vec_smooth.PartialDerivativeMul.At(first, h, j, x, mixed, other),
				vec_smooth.PartialDerivativeMul.At(h, first, j, x, other, mixed)))
		second := a.Have(
			"the derivative of the first partial is the sum of the product derivatives",
			"partial_derivative(«square slope», j, x) = «first product slope» + «second product slope»",
			By(
				products,
				vec_smooth.PartialDerivativeAdd.At(
					a.TermAs[chartScalar]("λy:(num → real). partial_derivative(h, i, y) * h(y)"),
					a.TermAs[chartScalar]("λy:(num → real). h(y) * partial_derivative(h, i, y)"),
					j, x, a.TermAs[Real]("«first product slope»"), a.TermAs[Real]("«second product slope»")),
				vec_smooth.PartialDerivativeValue.At(
					slope, j, x, a.TermAs[Real]("«first product slope» + «second product slope»"))))
		a.Show(
			"at the zero of h, only the cross products of first partials survive",
			ByArith(local, second, hypotheses))
	})
}

func hessianOfFiniteSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n N:num. " +
			"∀U:set(num → real). " +
			"∀F:(num → (num → real) → real). " +
			"∀x:(num → real). " +
			"∀i j:num.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀k:num. k < N ⇒ vec_smooth_on⟨n⟩(U, F(k))",
			"x ∈ U",
			"i < n",
			"j < n",
		},
		Conclusion: "partial_derivative(partial_derivative(«smooth sum», i), j, x) = " +
			"Σ_{k<N} «summand Hessian»(k)",
		Abbrev: Abbrev{
			{Name: "smooth sum", Text: "λy:(num → real). Σ_{k<N} F(k, y)"},
			{Name: "sum of first partials", Text: "λy:(num → real). Σ_{k<N} partial_derivative(F(k), i, y)"},
			{Name: "summand Hessian", Text: "λk:num. partial_derivative(partial_derivative(F(k), i), j, x)"},
		},
	}, func(
		a *Argument,
		n, N *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		F *Arrow2[Nat, Fun[Nat, Real], Real],
		x *Arrow[Nat, Real],
		i, j *Expr[Nat],
		smooth Fact,
	) {
		total := a.TermAs[chartScalar]("«smooth sum»")
		slope := a.TermAs[chartScalar]("«sum of first partials»")
		first := a.Have(
			"the first partial of the finite sum agrees with the sum of first partials on the open set",
			"∀y:(num → real). y ∈ U ⇒ partial_derivative(«smooth sum», i, y) = «sum of first partials»(y)",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				inU := b.Assume()
				summandSlopes := b.Have(
					"each summand has the stated first partial derivative",
					"∀k:num. k < N ⇒ partial_derivative_at(F(k), i, y, partial_derivative(F(k), i, y))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						below := c.Assume()
						c.Show(
							"smoothness gives the partial derivative of this summand",
							By(below, inU, smooth, vec_smooth.SmoothPartial.At(n, U, c.TermAs[chartScalar]("F(k)"), i)))
					}))
				b.Show(
					"sum the first partials at the point",
					By(
						summandSlopes,
						vec_smooth.PartialDerivativeSum.At(
							N, F, b.TermAs[Fun[Nat, Real]]("λk:num. partial_derivative(F(k), i, y)"), i, y),
						vec_smooth.PartialDerivativeValue.At(total, i, y, b.TermAs[Real]("«sum of first partials»(y)"))))
			}))
		second := a.Have(
			"the first partial of each summand has its next partial derivative at x",
			"∀k:num. k < N ⇒ partial_derivative_at(partial_derivative(F(k), i), j, x, «summand Hessian»(k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				below := b.Assume()
				b.Show(
					"the first partial is itself smooth",
					By(
						below,
						smooth,
						vec_smooth.SmoothPartial.At(n, U, b.TermAs[chartScalar]("F(k)"), i),
						vec_smooth.SmoothPartial.At(n, U, b.TermAs[chartScalar]("partial_derivative(F(k), i)"), j)))
			}))
		a.Show(
			"differentiate the sum of first partials on the open set",
			By(
				first,
				second,
				smooth,
				vec_smooth.PartialDerivativeOpenLocal.At(
					n, U, a.TermAs[chartScalar]("partial_derivative(«smooth sum», i)"), slope, j, x),
				vec_smooth.PartialDerivativeSum.At(
					N,
					a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("λk:num. partial_derivative(F(k), i)"),
					a.TermAs[Fun[Nat, Real]]("«summand Hessian»"),
					j,
					x),
				vec_smooth.PartialDerivativeValue.At(slope, j, x, a.TermAs[Real]("Σ_{k<N} «summand Hessian»(k)"))))
	})
}

func dotOfFiniteSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n N:num. ∀F:(num → num → real). ∀v:(num → real).",
		Conclusion: "⟪«vector prefix sum», v⟫_n = Σ_{k<N} ⟪F(k), v⟫_n",
		Abbrev: Abbrev{
			{Name: "vector prefix sum", Text: "λi:num. Σ_{k<N} F(k, i)"},
			{Name: "contraction summand", Text: "λi k:num. F(k, i) * v(i)"},
		},
	}, func(a *Argument, n, N *Expr[Nat], F *Arrow2[Nat, Nat, Real], v *Arrow[Nat, Real]) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		prefix := a.TermAs[Set[Nat]]("{k:num | k < N}")
		distribute := a.Have(
			"multiplying each coordinate by the fixed vector distributes through its sum",
			"∀i:num. «vector prefix sum»(i) * v(i) = Σ_{k<N} «contraction summand»(i, k)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"pull the scalar inside the coordinate sum",
					By(real_sum.ScalarRight.At(
						b.TermAs[Real]("v(i)"), b.TermAs[Fun[Nat, Real]]("λk:num. F(k, i)"), prefix)))
			}))
		a.Show(
			"contract the two finite index sets in the opposite order",
			Simp(Fwd(euclidean.DotIsSum)),
			By(
				distribute,
				real_sum.CongruenceEverywhere.At(indices,
					a.TermAs[Fun[Nat, Real]]("λi:num. «vector prefix sum»(i) * v(i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. Σ_{k<N} «contraction summand»(i, k)")),
				real_sum.Swap.At(indices, prefix, a.TermAs[Fun2[Nat, Nat, Real]]("«contraction summand»")),
				num_segment.FiniteBelowStrict.At(n),
				num_segment.FiniteBelowStrict.At(N)))
	})
}

func quadraticOfFiniteSum(ctx *Script, dotSum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n N:num. ∀P:(num → num → num → real). ∀v:(num → real).",
		Conclusion: "«quadratic form»(«matrix prefix sum») = Σ_{k<N} «quadratic form»(P(k))",
		Abbrev: Abbrev{
			{Name: "quadratic form", Text: "λA:(num → num → real). ⟪v, matrix_act⟨n⟩(A, v)⟫_n"},
			{Name: "matrix prefix sum", Text: "λi j:num. Σ_{k<N} P(k, i, j)"},
		},
	}, func(a *Argument, n, N *Expr[Nat], P *Expr[Fun3[Nat, Nat, Nat, Real]], v *Arrow[Nat, Real]) {
		acts := a.Have(
			"the action of the matrix sum adds the actions of the individual matrices",
			"matrix_act⟨n⟩(«matrix prefix sum», v) = λi:num. Σ_{k<N} matrix_act⟨n⟩(P(k), v, i)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Show(
					"apply the dot-product sum law to row i",
					Simp(Fwd(matrix.MatrixActDef)),
					By(At(dotSum, n, N, b.TermAs[Fun2[Nat, Nat, Real]]("λk j:num. P(k, i, j)"), v)))
			}))
		symmetric := a.Have(
			"each individual quadratic form is the same with its two dot-product arguments exchanged",
			"∀k:num. ⟪matrix_act⟨n⟩(P(k), v), v⟫_n = «quadratic form»(P(k))",
			By(dot.Sym.Read(real_ring.CommRing)))
		a.Show(
			"the quadratic form is linear in the matrix",
			By(
				symmetric,
				acts,
				At(
					dot.Sym.Read(real_ring.CommRing),
					n,
					v,
					a.TermAs[Fun[Nat, Real]]("matrix_act⟨n⟩(«matrix prefix sum», v)")),
				At(dotSum, n, N, a.TermAs[Fun2[Nat, Nat, Real]]("λk i:num. matrix_act⟨n⟩(P(k), v, i)"), v),
				real_sum.CongruenceEverywhere.At(
					a.TermAs[Set[Nat]]("{k:num | k < N}"),
					a.TermAs[Fun[Nat, Real]]("λk:num. ⟪matrix_act⟨n⟩(P(k), v), v⟫_n"),
					a.TermAs[Fun[Nat, Real]]("λk:num. «quadratic form»(P(k))"))))
	})
}

func quadraticOfRankOne(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀a:real. ∀u v:(num → real).",
		Conclusion: "⟪v, matrix_act⟨n⟩(«rank one matrix», v)⟫_n = " +
			"a * («directional pairing» * «directional pairing»)",
		Abbrev: Abbrev{
			{Name: "rank one matrix", Text: "λi j:num. a * u(i) * u(j)"},
			{Name: "directional pairing", Text: "⟪u, v⟫_n"},
		},
	}, func(arg *Argument, n *Expr[Nat], a *Expr[Real], u, v *Arrow[Nat, Real]) {
		row := arg.Have(
			"row i pairs the scaled copy of u with v",
			"∀i:num. matrix_act⟨n⟩(«rank one matrix», v, i) = a * u(i) * «directional pairing»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				scale := b.TermAs[Real]("a * u(i)")
				b.Show(
					"move the scalar out of the dot product",
					Simp(Fwd(matrix.MatrixActDef)),
					By(
						At(vec_space.VecScalarMulDef.Inst[Real](), b.TermAs[Op[Real]]("λa b:real. a * b"), scale, u),
						At(dot.SmulLeft.Read(real_ring.CommRing), n, scale, u, v)))
			}))
		acts := arg.Have(
			"the action returns u multiplied by the scalar pairing",
			"matrix_act⟨n⟩(«rank one matrix», v) = (a * «directional pairing») • u",
			Derive(func(b *Argument) {
				b.Do(Funext())
				i := b.FixAs[Nat]("i")
				b.Show(
					"the two scalar factors commute",
					Simp(Fwd(vec_space.VecScalarMulDef)),
					ByArith(row.At(i)))
			}))
		arg.Show(
			"the second pairing gives the square",
			Simp(Fwd(acts)),
			ByArith(
				At(
					dot.Sym.Read(real_ring.CommRing),
					n,
					v,
					arg.TermAs[Fun[Nat, Real]]("(a * «directional pairing») • u")),
				At(dot.SmulLeft.Read(real_ring.CommRing), n, arg.TermAs[Real]("a * «directional pairing»"), u, v)))
	})
}

func quadraticCongruence(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀P Q:(num → num → real). ∀v:(num → real).",
		Hypotheses: []string{"∀i j:num. i < n ∧ j < n ⇒ P(i, j) = Q(i, j)"},
		Conclusion: "«quadratic form»(P) = «quadratic form»(Q)",
		Abbrev: Abbrev{
			{Name: "quadratic form", Text: "λA:(num → num → real). ⟪v, matrix_act⟨n⟩(A, v)⟫_n"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		P, Q *Arrow2[Nat, Nat, Real],
		v *Arrow[Nat, Real],
		sameEntries Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		sameAction := a.Have(
			"the two matrix actions agree at every coordinate used by the outer dot product",
			"∀i:num. i ∈ {k:num | k < n} ⇒ matrix_act⟨n⟩(P, v, i) = matrix_act⟨n⟩(Q, v, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				inside := b.Assume()
				sameRow := b.Have(
					"the row products agree for each active column",
					"∀j:num. j ∈ {k:num | k < n} ⇒ P(i, j) * v(j) = Q(i, j) * v(j)",
					BySets(sameEntries, inside))
				b.Show(
					"their row dot products therefore agree",
					Simp(Fwd(euclidean.DotIsSum), Fwd(matrix.MatrixActDef)),
					By(
						sameRow,
						real_sum.Congruence.At(indices,
							b.TermAs[Fun[Nat, Real]]("λj:num. P(i, j) * v(j)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. Q(i, j) * v(j)"))))
			}))
		a.Show(
			"the quadratic form reads only those coordinates",
			Simp(Fwd(euclidean.DotIsSum)),
			By(
				sameAction,
				real_sum.Congruence.At(indices,
					a.TermAs[Fun[Nat, Real]]("λi:num. v(i) * matrix_act⟨n⟩(P, v, i)"),
					a.TermAs[Fun[Nat, Real]]("λi:num. v(i) * matrix_act⟨n⟩(Q, v, i)"))))
	})
}

func gramOfFiniteFamily(ctx *Script, sum, rankOne *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n N:num. ∀F:(num → num → real). ∀v:(num → real).",
		Conclusion: "«quadratic form»(λi j:num. Σ_{k<N} «rank one summand»(k, i, j)) = " +
			"Σ_{k<N} «squared pairing»(k)",
		Abbrev: Abbrev{
			{Name: "quadratic form", Text: "λA:(num → num → real). ⟪v, matrix_act⟨n⟩(A, v)⟫_n"},
			{Name: "rank one summand", Text: "λk i j:num. &2 * F(k, i) * F(k, j)"},
			{Name: "squared pairing", Text: "λk:num. &2 * (⟪F(k), v⟫_n * ⟪F(k), v⟫_n)"},
		},
	}, func(a *Argument, n, N *Expr[Nat], F *Arrow2[Nat, Nat, Real], v *Arrow[Nat, Real]) {
		terms := a.Have(
			"each rank-one matrix contributes the square of one pairing",
			"∀k:num. «quadratic form»(«rank one summand»(k)) = «squared pairing»(k)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"evaluate the quadratic form of the rank-one matrix",
					By(At(rankOne, n, b.TermAs[Real]("&2"), b.TermAs[Fun[Nat, Real]]("F(k)"), v)))
			}))
		a.Show(
			"sum the pairings by linearity in the matrix",
			By(
				terms,
				At(sum, n, N, a.TermAs[Fun3[Nat, Nat, Nat, Real]]("«rank one summand»"), v),
				real_sum.CongruenceEverywhere.At(
					a.TermAs[Set[Nat]]("{k:num | k < N}"),
					a.TermAs[Fun[Nat, Real]]("λk:num. «quadratic form»(«rank one summand»(k))"),
					a.TermAs[Fun[Nat, Real]]("«squared pairing»"))))
	})
}

func positiveQuadraticOfGram(ctx *Script, gram, sum, congruence *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n N L:num. ∀J:(num → num → num → real). ∀H:(num → num → real). ∀v:(num → real).",
		Hypotheses: []string{
			"∀i j:num. i < n ∧ j < n ⇒ H(i, j) = Σ_{k<N} «Gram block»(k, i, j)",
			"∃k l:num. k < N ∧ l < L ∧ ⟪J(k, l), v⟫_n ≠ &0",
		},
		Conclusion: "&0 < «quadratic form»(H)",
		Abbrev: Abbrev{
			{Name: "quadratic form", Text: "λA:(num → num → real). ⟪v, matrix_act⟨n⟩(A, v)⟫_n"},
			{Name: "Gram block", Text: "λk i j:num. Σ_{l<L} &2 * J(k, l, i) * J(k, l, j)"},
			{Name: "Gram square", Text: "λk l:num. &2 * (⟪J(k, l), v⟫_n * ⟪J(k, l), v⟫_n)"},
			{Name: "block sum of squares", Text: "λk:num. Σ_{l<L} «Gram square»(k, l)"},
		},
	}, func(
		a *Argument,
		n, N, L *Expr[Nat],
		J *Expr[Fun3[Nat, Nat, Nat, Real]],
		H *Arrow2[Nat, Nat, Real],
		v *Arrow[Nat, Real],
		hypotheses Fact,
	) {
		prefix := a.TermAs[Set[Nat]]("{k:num | k < N}")
		indices := a.TermAs[Set[Nat]]("{l:num | l < L}")
		block := a.TermAs[Fun3[Nat, Nat, Nat, Real]]("«Gram block»")
		squares := a.TermAs[Fun[Nat, Real]]("«block sum of squares»")
		blockForm := a.Have(
			"within each block the quadratic form is the sum of squared pairings",
			"∀k:num. «quadratic form»(«Gram block»(k)) = «block sum of squares»(k)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"apply the Gram form of one block",
					By(At(gram, n, L, b.TermAs[Fun2[Nat, Nat, Real]]("J(k)"), v)))
			}))
		wholeForm := a.Have(
			"the quadratic form of H is the sum of all the block forms",
			"«quadratic form»(H) = Σ_{k<N} «block sum of squares»(k)",
			By(
				blockForm,
				hypotheses,
				At(congruence, n, H, a.TermAs[Fun2[Nat, Nat, Real]]("λi j:num. Σ_{k<N} «Gram block»(k, i, j)"), v),
				At(sum, n, N, block, v),
				real_sum.CongruenceEverywhere.At(prefix,
					a.TermAs[Fun[Nat, Real]]("λk:num. «quadratic form»(«Gram block»(k))"), squares)))
		nonnegative := a.Have(
			"every weighted square in every block is nonnegative",
			"∀k l:num. &0 ≤ «Gram square»(k, l)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.FixAs[Nat]("l")
				b.Show(
					"twice a square is nonnegative",
					ByArith(real_order_ring.SquareNonneg.At(b.TermAs[Real]("⟪J(k, l), v⟫_n"))))
			}))
		nonnegativeBlocks := a.Have(
			"each block sum is nonnegative",
			"∀k:num. k ∈ {j:num | j < N} ⇒ &0 ≤ «block sum of squares»(k)",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"sum the nonnegative squares in that block",
					By(nonnegative.At(k), real_sum.Nonneg.At(indices, b.TermAs[Fun[Nat, Real]]("«Gram square»(k)"))))
			}))
		k, l, active := a.Obtain2As[Nat, Nat](
			"choose the block and coordinate whose pairing is nonzero",
			"∃k l:num. k < N ∧ l < L ∧ ⟪J(k, l), v⟫_n ≠ &0",
			By(hypotheses))
		inIndices := a.Have(
			"both chosen indices are in range",
			"k ∈ {j:num | j < N} ∧ l ∈ {j:num | j < L}",
			BySets(active))
		positiveSquare := a.Have(
			"the chosen square is strictly positive",
			"&0 < «Gram square»(k, l)",
			ByArith(
				active,
				real_order_ring.SquarePos.At(a.TermAs[Real]("⟪J(k, l), v⟫_n")),
				real_order_ring.MulPos.At(a.TermAs[Real]("&2"), a.TermAs[Real]("⟪J(k, l), v⟫_n * ⟪J(k, l), v⟫_n"))))
		positiveBlock := a.Have(
			"the chosen block has a positive summand and no negative summands",
			"&0 < «block sum of squares»(k)",
			By(
				nonnegative.At(k),
				positiveSquare,
				inIndices,
				num_segment.FiniteBelowStrict.At(L),
				real_sum.Positive.At(indices, a.TermAs[Fun[Nat, Real]]("«Gram square»(k)"), l)))
		a.Show(
			"a positive block among nonnegative blocks makes the quadratic form positive",
			By(
				nonnegativeBlocks,
				wholeForm,
				positiveBlock,
				inIndices,
				num_segment.FiniteBelowStrict.At(N),
				real_sum.Positive.At(prefix, squares, k)))
	})
}

func hessianOfSquaredOffset(ctx *Script, squareAtZero *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀f:((num → real) → real). ∀x:(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "vec_smooth_on⟨n⟩(U, f)", "x ∈ U"},
		Conclusion: "vec_smooth_on⟨n⟩(U, «squared offset feature») ∧ " +
			"(∀i j:num. " +
			"    i < n ∧ j < n ⇒ " +
			"    partial_derivative(partial_derivative(«squared offset feature», i), j, x) = " +
			"    &2 * partial_derivative(f, i, x) * partial_derivative(f, j, x))",
		Abbrev: Abbrev{
			{Name: "offset feature", Text: "λy:(num → real). f(y) + -f(x)"},
			{Name: "squared offset feature", Text: "λy:(num → real). " +
				"    «offset feature»(y) * «offset feature»(y)"},
			{Name: "negative base value", Text: "λy:(num → real). -f(x)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f *Arrow[Fun[Nat, Real], Real],
		x *Arrow[Nat, Real],
		smooth Fact,
	) {
		offset := a.TermAs[chartScalar]("«offset feature»")
		base := a.TermAs[Real]("-f(x)")
		constant := a.TermAs[chartScalar]("«negative base value»")
		smoothOffset := a.Have(
			"translating the function by its constant base value preserves smoothness",
			"vec_smooth_on⟨n⟩(U, «offset feature»)",
			By(
				smooth,
				vec_smooth.SmoothAdd.At(n, U, f, constant),
				vec_smooth.SmoothConst.At(n, U, base),
				euclidean_topology.OpenSubsetSpace.At(n, U)))
		sameSlope := a.Have(
			"the constant offset has no effect on any partial derivative at x",
			"∀j:num. j < n ⇒ partial_derivative(«offset feature», j, x) = partial_derivative(f, j, x)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				zero := b.TermAs[Real]("&0")
				partial := b.TermAs[Real]("partial_derivative(f, j, x)")
				b.Show(
					"the partial derivative of the constant summand is zero",
					ByArith(
						inside,
						smooth,
						vec_smooth.SmoothPartial.At(n, U, f, j),
						vec_smooth.PartialDerivativeConst.At(j, x, base),
						vec_smooth.PartialDerivativeAdd.At(f, constant, j, x, partial, zero),
						vec_smooth.PartialDerivativeValue.At(
							offset, j, x, b.TermAs[Real]("partial_derivative(f, j, x) + &0"))))
			}))
		zeroOffset := a.Have(
			"the offset vanishes at the base point",
			"«offset feature»(x) = &0",
			ByArith())
		a.Do(SplitConj(
			Case(
				"squaring preserves smoothness on the open set",
				By(smoothOffset, smooth, vec_smooth.SmoothMul.At(n, U, offset, offset))),
			Case(
				"the squared offset has the Hessian of a square at a zero",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Show(
						"use the partials of the original function in the second derivative formula",
						By(
							sameSlope.At(i),
							sameSlope.At(j),
							zeroOffset,
							inside,
							smooth,
							smoothOffset,
							At(squareAtZero, n, U, offset, x, i, j)))
				}))))
	})
}

func hessianOfFiniteSquaredFeatures(
	ctx *Script,
	finiteSum, squaredOffset *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n N L:num. " +
			"∀U:set(num → real). " +
			"∀F:(num → num → (num → real) → real). " +
			"∀x:(num → real). " +
			"∀g:((num → real) → real). " +
			"∀i j:num.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)", "x ∈ U", "i < n", "j < n",
			"∀k l:num. k < N ∧ l < L ⇒ vec_smooth_on⟨n⟩(U, F(k, l))",
			"∀y:(num → real). y ∈ U ⇒ g(y) = «sum of squared features»(y)",
		},
		Conclusion: "partial_derivative(partial_derivative(g, i), j, x) = " +
			"Σ_{k<N} Σ_{l<L} «feature Hessian»(k, l)",
		Abbrev: Abbrev{
			{Name: "squared feature offset", Text: "λk l:num. λy:(num → real). " +
				"    (F(k, l, y) + -F(k, l, x)) * (F(k, l, y) + -F(k, l, x))"},
			{Name: "sum of feature offsets", Text: "λk:num. λy:(num → real). " +
				"    Σ_{l<L} «squared feature offset»(k, l, y)"},
			{Name: "sum of squared features", Text: "λy:(num → real). Σ_{k<N} «sum of feature offsets»(k, y)"},
			{Name: "feature Hessian", Text: "λk l:num. " +
				"    &2 * partial_derivative(F(k, l), i, x) * partial_derivative(F(k, l), j, x)"},
		},
	}, func(
		a *Argument,
		n, N, L *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		F *Expr[Fun3[Nat, Nat, Fun[Nat, Real], Real]],
		x *Arrow[Nat, Real],
		g *Arrow[Fun[Nat, Real], Real],
		i, j *Expr[Nat],
		localFeatures Fact,
	) {
		total := a.TermAs[chartScalar]("«sum of squared features»")
		rows := a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«sum of feature offsets»")
		prefix := a.TermAs[Set[Nat]]("{k:num | k < N}")
		indices := a.TermAs[Set[Nat]]("{l:num | l < L}")
		firstAgreement := a.Have(
			"the first partial of g agrees with that of the squared feature sum throughout U",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ U"},
				Conclusion: "partial_derivative(g, i, y) = partial_derivative(«sum of squared features», i, y)",
			},
			By(localFeatures, At(vec_smooth.PartialDerivativeOpenLocal, n, U, g, total, i)))
		secondAgreement := a.Have(
			"the agreement on U makes the two second partials equal at x",
			"partial_derivative(partial_derivative(g, i), j, x) = "+
				"partial_derivative(partial_derivative(«sum of squared features», i), j, x)",
			By(
				firstAgreement,
				localFeatures,
				vec_smooth.PartialDerivativeOpenLocal.At(
					n, U, a.TermAs[chartScalar]("partial_derivative(g, i)"),
					a.TermAs[chartScalar]("partial_derivative(«sum of squared features», i)"), j, x)))
		squaresSmooth := a.Have(
			"the square of each feature after subtracting its value at x is smooth",
			"∀k l:num. k < N ∧ l < L ⇒ vec_smooth_on⟨n⟩(U, «squared feature offset»(k, l))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.FixAs[Nat]("l")
				active := b.Assume()
				b.Show(
					"squaring the offset preserves smoothness",
					By(active, localFeatures, At(squaredOffset, n, U, b.TermAs[chartScalar]("F(k, l)"), x)))
			}))
		rowsSmooth := a.Have(
			"each block sum of smoothly varying squares is smooth",
			"∀k:num. k < N ⇒ vec_smooth_on⟨n⟩(U, «sum of feature offsets»(k))",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				active := b.Assume()
				b.Show(
					"smoothness is preserved by the sum in this block",
					By(
						squaresSmooth.At(k),
						active,
						localFeatures,
						vec_smooth.SmoothSum.At(
							n, U, L, b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«squared feature offset»(k)"))))
			}))
		blockHessians := a.Have(
			"within each block the Hessian is the sum of the feature Hessians",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k ∈ {j:num | j < N}"},
				Conclusion: "partial_derivative(partial_derivative(«sum of feature offsets»(k), i), j, x) = " +
					"Σ_{l<L} «feature Hessian»(k, l)",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				inPrefix := b.Assume()
				squareHessians := b.Have(
					"the Hessian of each squared offset is twice the outer product of the feature's first partials",
					Statement{
						Binders:    "∀l:num.",
						Hypotheses: []string{"l ∈ {j:num | j < L}"},
						Conclusion: "partial_derivative(partial_derivative(«squared feature offset»(k, l), i), j, x) = " +
							"«feature Hessian»(k, l)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("l")
						inBlock := c.Assume()
						c.Show(
							"evaluate the Hessian of the active squared offset",
							BySets(
								inPrefix,
								inBlock,
								localFeatures,
								At(squaredOffset, n, U, c.TermAs[chartScalar]("F(k, l)"), x)))
					}))
				below := b.Have(
					"the block lies below the cutoff",
					"k < N",
					BySets(inPrefix))
				b.Show(
					"sum the Hessian entries through the block",
					By(
						squaresSmooth.At(k),
						squareHessians,
						below,
						localFeatures,
						At(
							finiteSum,
							n,
							L,
							U,
							b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«squared feature offset»(k)"),
							x,
							i,
							j),
						real_sum.Congruence.At(indices,
							b.TermAs[Fun[Nat, Real]](
								"λl:num. partial_derivative(partial_derivative(«squared feature offset»(k, l), i), j, x)"),
							b.TermAs[Fun[Nat, Real]]("«feature Hessian»(k)"))))
			}))
		a.Show(
			"sum the block Hessians and transport the result to g",
			By(
				blockHessians,
				rowsSmooth,
				secondAgreement,
				localFeatures,
				At(finiteSum, n, N, U, rows, x, i, j),
				real_sum.Congruence.At(prefix,
					a.TermAs[Fun[Nat, Real]](
						"λk:num. partial_derivative(partial_derivative(«sum of feature offsets»(k), i), j, x)"),
					a.TermAs[Fun[Nat, Real]]("λk:num. Σ_{l<L} «feature Hessian»(k, l)"))))
	})
}

func directionalProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀f g:((num → real) → real). ∀x v:(num → real).",
		Hypotheses: []string{"vec_smooth_on⟨n⟩(U, f)", "vec_smooth_on⟨n⟩(U, g)", "x ∈ U"},
		Conclusion: "«directional derivative»(«feature product») = " +
			"«directional derivative»(f) * g(x) + f(x) * «directional derivative»(g)",
		Abbrev: Abbrev{
			{Name: "directional derivative", Text: "λh:((num → real) → real). " +
				"    ⟪(λi:num. partial_derivative(h, i, x)), v⟫_n"},
			{Name: "feature product", Text: "λy:(num → real). f(y) * g(y)"},
			{Name: "first pairing term", Text: "λi:num. partial_derivative(f, i, x) * v(i)"},
			{Name: "second pairing term", Text: "λi:num. partial_derivative(g, i, x) * v(i)"},
			{Name: "product partial", Text: "λi:num. " +
				"    partial_derivative(f, i, x) * g(x) + f(x) * partial_derivative(g, i, x)"},
			{Name: "product pairing term", Text: "λi:num. partial_derivative(«feature product», i, x) * v(i)"},
		},
	}, func(
		a *Argument,
		n *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		f, g *Arrow[Fun[Nat, Real], Real],
		x, v *Arrow[Nat, Real],
		smooth Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		product := a.TermAs[chartScalar]("«feature product»")
		partials := a.Have(
			"each active partial of the product obeys Leibniz's rule",
			"∀i:num. i ∈ {j:num | j < n} ⇒ partial_derivative(«feature product», i, x) = «product partial»(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inside := b.Assume()
				b.Show(
					"take the partial derivative of the product at x",
					BySets(
						inside,
						smooth,
						vec_smooth.SmoothPartial.At(n, U, f, i),
						vec_smooth.SmoothPartial.At(n, U, g, i),
						vec_smooth.PartialDerivativeMul.At(f, g, i, x,
							b.TermAs[Real]("partial_derivative(f, i, x)"), b.TermAs[Real]("partial_derivative(g, i, x)")),
						vec_smooth.PartialDerivativeValue.At(product, i, x, b.TermAs[Real]("«product partial»(i)"))))
			}))
		distribute := a.Have(
			"pairing each product partial with the direction distributes over the two factors",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < n}"},
				Conclusion: "«product pairing term»(i) = " +
					"g(x) * «first pairing term»(i) + f(x) * «second pairing term»(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Assume()
				b.Show(
					"expand the product rule in this summand",
					Simp(Fwd(partials)),
					ByArith())
			}))
		weightedFirst := a.TermAs[Fun[Nat, Real]]("λi:num. g(x) * «first pairing term»(i)")
		weightedSecond := a.TermAs[Fun[Nat, Real]]("λi:num. f(x) * «second pairing term»(i)")
		a.Show(
			"sum the two terms separately, taking each constant value outside its sum",
			Simp(Fwd(euclidean.DotIsSum)),
			ByArith(
				distribute,
				real_sum.Congruence.At(indices, a.TermAs[Fun[Nat, Real]]("«product pairing term»"),
					a.TermAs[Fun[Nat, Real]](
						"λi:num. g(x) * «first pairing term»(i) + f(x) * «second pairing term»(i)")),
				num_segment.FiniteBelowStrict.At(n),
				real_sum.Add.At(weightedFirst, weightedSecond, indices),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("g(x)"), a.TermAs[Fun[Nat, Real]]("«first pairing term»"), indices),
				real_sum.ScalarLeft.At(
					a.TermAs[Real]("f(x)"), a.TermAs[Fun[Nat, Real]]("«second pairing term»"), indices)))
	})
}

func activeChartDerivativeInjective(ctx *Script, productRule *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A. " +
			"∀e:prod(set(A), A → num → real). " +
			"∀k:num. " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "compatible_chart(M, c(k))",
			"p ∈ fst(e)", "p ∈ fst(c(k))", "&0 < ρ(k, p)", "vec⟨M.dim⟩(v)",
			"«chart directional derivative»(«active weight in chart») = &0",
			"∀i:num. i < M.dim ⇒ «chart directional derivative»(«weighted transition coordinate»(i)) = &0",
		},
		Conclusion: "v = λi:num. &0",
		Abbrev: Abbrev{
			{Name: "active overlap", Text: "image(snd(e), fst(e) ∩ fst(c(k)))"},
			{Name: "inverse chart", Text: "inverse_on(fst(e), snd(e))"},
			{Name: "active weight in chart", Text: "λy:(num → real). ρ(k, «inverse chart»(y))"},
			{Name: "active coordinate change", Text: "λy:(num → real). snd(c(k), «inverse chart»(y))"},
			{Name: "transition coordinate", Text: "λi:num. λy:(num → real). «active coordinate change»(y, i)"},
			{Name: "weighted transition coordinate", Text: "λi:num. λy:(num → real). " +
				"    «active weight in chart»(y) * «transition coordinate»(i, y)"},
			{Name: "chart directional derivative", Text: "λf:((num → real) → real). " +
				"    ⟪(λj:num. partial_derivative(f, j, snd(e, p))), v⟫_(M.dim)"},
			{Name: "truncated Jacobian summand", Text: "λi j:num. " +
				"    COND(i < M.dim ∧ j < M.dim, " +
				"        partial_derivative(«transition coordinate»(i), j, snd(e, p)), " +
				"        &0) * " +
				"    v(j)"},
			{Name: "Jacobian summand", Text: "λi j:num. " +
				"    partial_derivative(«transition coordinate»(i), j, snd(e, p)) * v(j)"},
			{Name: "inverse transition Jacobian", Text: "vec_jacobian_matrix⟨M.dim, M.dim⟩( " +
				"    λy:(num → real). snd(e, inverse_on(fst(c(k)), snd(c(k)), y)), snd(c(k), p))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p *Expr[A],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		k *Expr[Nat],
		v *Arrow[Nat, Real],
		active Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		chart := a.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c(k)")
		domain := a.TermAs[Set[A]]("fst(e)")
		coords := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
		otherCoords := a.TermAs[Fun2[A, Nat, Real]]("snd(c(k))")
		inverse := a.TermAs[Fun[Fun[Nat, Real], A]]("«inverse chart»")
		base := a.TermAs[Fun[Nat, Real]]("snd(e, p)")
		overlap := a.TermAs[Set[Fun[Nat, Real]]]("«active overlap»")
		transition := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«active coordinate change»")
		weight := a.TermAs[chartScalar]("«active weight in chart»")
		manifold := a.Have(
			"the partition has a smooth atlas and the active weight is smooth",
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas) ∧ smooth_manifold_function(M, ρ(k))",
			By(active, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldAtlas.At(M)))
		transitionSmooth := a.Have(
			"the transition is smooth on the open overlap",
			"«active overlap» ∈ euclidean_topology(M.dim) ∧ "+
				"vec_smooth_map_on⟨M.dim, M.dim⟩(«active overlap», «active coordinate change»)",
			By(
				active,
				manifold,
				smooth_manifold.CompatibleTransition.At(M, e, chart),
				At(
					vec_smooth.DiffeomorphicMapDef,
					n,
					overlap,
					a.TermAs[Set[Fun[Nat, Real]]]("image(snd(c(k)), fst(c(k)) ∩ fst(e))"),
					a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("snd(c(k)) ∘ «inverse chart»")),
				At(
					functions.ComposeApply.Inst(
						TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[A](), TypeBinder.BindC[Fun[Nat, Real]]()),
					otherCoords,
					inverse)))
		inside := a.Have(
			"the point lies in the common chart domain and the overlap image lies in the source image",
			"p ∈ fst(e) ∩ fst(c(k)) ∧ «active overlap» ⊆ image(snd(e), fst(e))",
			BySets(active))
		atBase := a.Have(
			"the base lies in the overlap and the inverse chart reads the original weight there",
			"snd(e, p) ∈ «active overlap» ∧ «active weight in chart»(snd(e, p)) = ρ(k, p)",
			By(
				inside,
				active,
				set_image.FunInImage.At(coords, a.TermAs[Set[A]]("fst(e) ∩ fst(c(k))"), p),
				smooth_manifold.CompatibleChartInjective.At(M, e),
				functions.InverseOnLeft.At(domain, coords, p)))
		weightSmooth := a.Have(
			"the weight remains smooth after restricting its chart expression to the overlap",
			"vec_smooth_on⟨M.dim⟩(«active overlap», «active weight in chart»)",
			By(
				inside,
				active,
				manifold,
				smooth_manifold.SmoothFunctionInCharts.At(M, a.TermAs[Fun[A, Real]]("ρ(k)"), e),
				At(
					functions.ComposeApply.Inst(
						TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[A](), TypeBinder.BindC[Real]()),
					a.TermAs[Fun[A, Real]]("ρ(k)"),
					inverse),
				vec_smooth.SmoothSubset.At(
					n, a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))"), overlap, weight)))
		pairings := a.Have(
			"the derivative of every active transition coordinate annihilates the direction",
			"∀i:num. i < M.dim ⇒ «chart directional derivative»(«transition coordinate»(i)) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				rule := b.Have(
					"apply the directional product rule to the weighted transition coordinate",
					"«chart directional derivative»(«weighted transition coordinate»(i)) = "+
						"«chart directional derivative»(«active weight in chart») * "+
						"«transition coordinate»(i, snd(e, p)) + "+
						"«active weight in chart»(snd(e, p)) * «chart directional derivative»(«transition coordinate»(i))",
					By(
						below,
						transitionSmooth,
						atBase,
						weightSmooth,
						At(vec_smooth.SmoothMapOnDef, n, n, overlap, transition),
						At(productRule, n, overlap, weight, b.TermAs[chartScalar]("«transition coordinate»(i)"), base, v)))
				b.Show(
					"cancel the positive weight in the product rule",
					ByArith(
						below,
						rule,
						active,
						atBase,
						real_ring.MulEqZero.At(
							b.TermAs[Real]("ρ(k, p)"),
							b.TermAs[Real]("«chart directional derivative»(«transition coordinate»(i))"))))
			}))
		annihilated := a.Have(
			"the transition Jacobian sends the direction to zero",
			"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«active coordinate change», snd(e, p)), "+
				"    v) = "+
				"λi:num. &0",
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				indices := b.TermAs[Set[Nat]]("{j:num | j < M.dim}")
				truncated := b.TermAs[Fun[Nat, Real]]("«truncated Jacobian summand»(i)")
				b.Cases(b.Term("i < M.dim"))
				b.When(
					"an active row is the directional derivative of this transition coordinate",
					func(c *Argument, below Fact) {
						c.Show(
							"use the vanishing directional pairing",
							Simp(Fwd(vec_smooth.JacobianMatrixDef), Fwd(euclidean.DotIsSum), Fwd(matrix.MatrixActDef)),
							BySets(
								pairings.At(i),
								below,
								At(
									euclidean.DotIsSum,
									n,
									c.TermAs[Fun[Nat, Real]]("λj:num. partial_derivative(«transition coordinate»(i), j, snd(e, p))"),
									v),
								real_sum.Congruence.At(indices, truncated, c.TermAs[Fun[Nat, Real]]("«Jacobian summand»(i)"))))
					})
				b.Otherwise(
					"an inactive row of the Jacobian has only zero entries",
					func(c *Argument, outside Fact) {
						c.Show(
							"sum zero summands",
							Simp(Fwd(vec_smooth.JacobianMatrixDef), Fwd(euclidean.DotIsSum), Fwd(matrix.MatrixActDef)),
							By(outside, real_sum.EqZero.At(indices, truncated), real_ring.MulLeftZero))
					})
			}))
		inverseRule := a.Have(
			"the inverse transition Jacobian recovers the original direction",
			"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩( "+
				"        o(snd(e), o(λt:A. t, inverse_on(fst(c(k)), snd(c(k))))), snd(c(k), p)), "+
				"    matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩( "+
				"            o(snd(c(k)), o(λt:A. t, «inverse chart»)), snd(e, p)), "+
				"        v)) = "+
				"v",
			By(active, manifold, smooth_manifold.TransitionDerivativeInverse.At(M, e, chart, p, v)))
		zero := a.Have(
			"the inverse transition Jacobian sends zero to zero",
			"matrix_act⟨M.dim⟩(«inverse transition Jacobian», λi:num. &0) = λi:num. &0",
			Funext(),
			StripQuant(),
			Simp(
				Fwd(euclidean.DotIsSum),
				Fwd(real_ring.MulRightZero),
				Fwd(matrix.MatrixActDef),
				Fwd(real_sum.Zero)),
			Basic())
		expandedInverse := a.Have(
			"in coordinates the two transition Jacobians compose to the identity",
			"matrix_act⟨M.dim⟩(«inverse transition Jacobian», "+
				"    matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«active coordinate change», snd(e, p)), "+
				"        v)) = "+
				"v",
			inverseRule.Simp(Fwd(functions.ComposeApply)),
			Basic())
		a.Show(
			"apply the inverse Jacobian to the zero image",
			By(expandedInverse, zero, annihilated))
	})
}

func chordFeatureComponents(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)). ∀k:num.",
		Conclusion: "(λx:A. «chord feature»(k, 0, x)) = ρ(k) ∧ " +
			"(∀i:num. (λx:A. «chord feature»(k, i + 1, x)) = λx:A. ρ(k, x) * snd(c(k), x, i))",
		Abbrev: Abbrev{
			{Name: "chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
		},
	}, func(
		a *Argument,
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		k *Expr[Nat],
	) {
		a.Show(
			"the feature block consists of the weight followed by its weighted coordinates",
			SplitConj(
				Case(
					"the weight occupies slot zero",
					Funext(),
					StripQuant(),
					Basic()),
				Case(
					"coordinate i occupies slot i plus one",
					StripQuant(),
					Funext(),
					StripQuant(),
					ByArith())))
	})
}

func squaredDifferenceReverse(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀a b:real. (b + -a) * (b + -a) = (a - b) * (a - b)",
		func(arg *Argument, a, b *Expr[Real]) {
			arg.Show(
				"squaring removes the sign of the difference",
				ByArith())
		})
}

func squaredFeaturesFormChord(ctx *Script, components, reverse *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k:num.",
		Conclusion: "sum({l:num | l < M.dim + 1}, «square feature chord») = «chord term»(k, p, z)",
		Abbrev: Abbrev{
			{Name: "chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
			{Name: "chord term", Text: "λk:num. λx y:A. " +
				"    (ρ(k, x) - ρ(k, y)) * (ρ(k, x) - ρ(k, y)) + " +
				"    Σ_{i<M.dim} (ρ(k, x) * snd(c(k), x, i) - ρ(k, y) * snd(c(k), y, i)) * " +
				"    (ρ(k, x) * snd(c(k), x, i) - ρ(k, y) * snd(c(k), y, i))"},
			{Name: "square feature chord", Text: "λl:num. " +
				"    («chord feature»(k, l, z) + -«chord feature»(k, l, p)) * " +
				"    («chord feature»(k, l, z) + -«chord feature»(k, l, p))"},
			{Name: "weighted coordinate difference", Text: "λi:num. " +
				"    ρ(k, p) * snd(c(k), p, i) - ρ(k, z) * snd(c(k), z, i)"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k *Expr[Nat],
	) {
		block := At(components, ρ, c, k)
		coordinates := a.Have(
			"every positive slot gives the squared difference of a weighted coordinate",
			"∀i:num. "+
				"    «square feature chord»(i + 1) = "+
				"    «weighted coordinate difference»(i) * «weighted coordinate difference»(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"evaluate both features in slot i plus one",
					By(
						block,
						At(reverse,
							b.TermAs[Real]("ρ(k, p) * snd(c(k), p, i)"), b.TermAs[Real]("ρ(k, z) * snd(c(k), z, i)"))))
			}))
		a.Show(
			"peel off the weight slot and sum the squared coordinate differences",
			Simp(Fwd(real_sum.SumBelowPeelFirst)),
			By(
				coordinates,
				block,
				At(reverse, a.TermAs[Real]("ρ(k, p)"), a.TermAs[Real]("ρ(k, z)")),
				real_sum.CongruenceEverywhere.At(a.TermAs[Set[Nat]]("{i:num | i < M.dim}"),
					a.TermAs[Fun[Nat, Real]]("λi:num. «square feature chord»(i + 1)"),
					a.TermAs[Fun[Nat, Real]](
						"λi:num. «weighted coordinate difference»(i) * «weighted coordinate difference»(i)"))))
	})
}

func packedChordFeatureSmooth(ctx *Script, components *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀k l:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "smooth_manifold_function(M, λx:A. «chord feature»(k, l, x))",
		Abbrev: Abbrev{
			{Name: "chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		k, l *Expr[Nat],
		partition Fact,
	) {
		block := At(components, ρ, c, k)
		a.Cases(a.Term("l = 0"))
		a.When(
			"slot zero reads the original partition weight",
			func(b *Argument, zero Fact) {
				b.Show(
					"use smoothness of the partition weight",
					By(zero, block, partition, ChartPartitionDef.At(M, ρ, c)))
			})
		a.Otherwise(
			"a positive slot reads a weighted chart coordinate",
			func(b *Argument, positive Fact) {
				slot := b.Have(
					"the slot is the successor of its coordinate index",
					"l = l - 1 + 1",
					ByArith(positive))
				b.Show(
					"use global smoothness of the weighted coordinate",
					By(slot, block, partition, At(WeightedChartCoordinateSmooth, M, ρ, c, k, b.TermAs[Nat]("l - 1"))))
			})
	})
}

func chartCutImage(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). ∀e:prod(set(A), A → num → real). ∀U:set(A). ∀y:(num → real).",
		Hypotheses: []string{"is_topology(M.topology)", "compatible_chart(M, e)", "U ∈ M.topology",
			"y ∈ image(snd(e), fst(e))", "«inverse chart»(y) ∈ U"},
		Conclusion: "y ∈ «cut image» ∧ " +
			"«cut image» ∈ euclidean_topology(M.dim) ∧ " +
			"«cut image» ⊆ image(snd(e), fst(e)) ∧ " +
			"(∀z:(num → real). z ∈ «cut image» ⇒ «inverse chart»(z) ∈ U)",
		Abbrev: Abbrev{
			{Name: "inverse chart", Text: "inverse_on(fst(e), snd(e))"},
			{Name: "cut domain", Text: "U ∩ fst(e)"},
			{Name: "cut image", Text: "image(snd(e), «cut domain»)"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		U *Expr[Set[A]],
		y *Arrow[Nat, Real],
		chart Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		dom := a.TermAs[Set[A]]("fst(e)")
		coords := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
		restricted := a.TermAs[Set[A]]("«cut domain»")
		subsets := a.Have(
			"the cut domain lies in both U and the chart domain",
			"«cut domain» ⊆ fst(e) ∧ «cut domain» ⊆ U",
			BySets())
		openCut := a.Have(
			"the cut domain is a manifold open set",
			"«cut domain» ∈ M.topology",
			By(
				chart,
				smooth_manifold.CompatibleChartDomainOpen.At(M, e),
				topological_space.InterOpen.At(T, U, dom)))
		inCut := a.Have(
			"the inverse of y lies in the cut domain",
			"«inverse chart»(y) ∈ «cut domain»",
			BySets(chart, functions.InverseOnIn.At(dom, coords, y)))
		inImage := a.Have(
			"y is in the image of the cut domain",
			"y ∈ «cut image»",
			By(
				Normalized,
				inCut,
				chart,
				functions.InverseOnRight.At(dom, coords, y),
				set_image.FunInImage.At(coords, restricted, a.TermAs[A]("«inverse chart»(y)"))))
		subimage := a.Have(
			"the cut image lies within the original chart image",
			"«cut image» ⊆ image(snd(e), fst(e))",
			BySets())
		preimage := a.Have(
			"the inverse chart maps the cut image into U",
			"∀z:(num → real). z ∈ «cut image» ⇒ «inverse chart»(z) ∈ U",
			By(
				chart,
				subsets,
				smooth_manifold.CompatibleChartInjective.At(M, e),
				At(smooth_manifold.ChartPointIn, e, restricted),
				set_basic.SubsetDef.At(restricted, U)))
		a.Show(
			"combine the image properties with openness under the chart",
			By(
				chart,
				subsets,
				openCut,
				inImage,
				subimage,
				preimage,
				smooth_manifold.CompatibleChartIsChart.At(M, e),
				At(smooth_manifold.ChartOpenImage.Inst[A](), a.TermAs[Nat]("M.dim"), T, e, restricted)))
	})
}

func diagonalChordPrefix(
	ctx *Script,
	chartCut, smoothFeature, squaredFeatures *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A. " +
			"∀e:prod(set(A), A → num → real). " +
			"∀k:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "p ∈ fst(e)"},
		Conclusion: "∃N:num. ∃U:set(num → real). " +
			"    k < N ∧ " +
			"    U ∈ euclidean_topology(M.dim) ∧ " +
			"    snd(e, p) ∈ U ∧ " +
			"    (∀j l:num. vec_smooth_on⟨M.dim⟩(U, λy:(num → real). «coordinate feature»(j, l, y))) ∧ " +
			"    (∀y:(num → real). " +
			"        y ∈ U ⇒ " +
			"        «coordinate chord distance»(y) = " +
			"        Σ_{j<N} Σ_{l<M.dim + 1} «coordinate squared offset»(j, l, y))",
		Abbrev: Abbrev{
			{Name: "chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
			{Name: "inverse chart", Text: "inverse_on(fst(e), snd(e))"},
			{Name: "coordinate feature", Text: "λk l:num. λy:(num → real). " +
				"    «chord feature»(k, l, «inverse chart»(y))"},
			{Name: "coordinate chord distance", Text: "λy:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, c, p, «inverse chart»(y))"},
			{Name: "coordinate squared offset", Text: "λk l:num. λy:(num → real). " +
				"    («coordinate feature»(k, l, y) + -«coordinate feature»(k, l, snd(e, p))) * " +
				"    («coordinate feature»(k, l, y) + -«coordinate feature»(k, l, snd(e, p)))"},
			{Name: "chord term", Text: "λk:num. λx y:A. " +
				"    (ρ(k, x) - ρ(k, y)) * (ρ(k, x) - ρ(k, y)) + " +
				"    Σ_{i<M.dim} (ρ(k, x) * snd(c(k), x, i) - ρ(k, y) * snd(c(k), y, i)) * " +
				"    (ρ(k, x) * snd(c(k), x, i) - ρ(k, y) * snd(c(k), y, i))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p *Expr[A],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		k *Expr[Nat],
		partitionChart Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		T := a.TermAs[Set[Set[A]]]("M.topology")
		dom := a.TermAs[Set[A]]("fst(e)")
		coords := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
		inverse := a.TermAs[Fun[Fun[Nat, Real], A]]("«inverse chart»")
		base := a.TermAs[Fun[Nat, Real]]("snd(e, p)")
		fullImage := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))")
		manifold := a.Have(
			"the topology is valid and the base point belongs to its carrier",
			"is_topology(M.topology) ∧ p ∈ ⋃M.topology",
			By(
				partitionChart,
				ChartPartitionDef.At(M, ρ, c),
				smooth_manifold.SmoothManifoldTopology.At(M),
				smooth_manifold.CompatibleChartDomainOpen.At(M, e),
				set_order.MemberSubsetUnions.At(T, dom),
				set_basic.SubsetDef.At(dom, a.TermAs[Set[A]]("⋃M.topology"))))
		O, _, tails := a.Obtain2As[Set[A], Nat](
			"choose an open neighborhood with a common cutoff",
			"∃O:set(A). ∃B:num. O ∈ M.topology ∧ p ∈ O ∧ (∀z:A. ∀j:num. z ∈ O ∧ B ≤ j ⇒ ρ(j, z) = &0)",
			Named("O", "B"),
			By(manifold, partitionChart, ChartPartitionDef.At(M, ρ, c)))
		baseIn := a.Have(
			"the base chart coordinate is in the chart image and inverts to p",
			"snd(e, p) ∈ image(snd(e), fst(e)) ∧ «inverse chart»(snd(e, p)) = p",
			By(
				partitionChart,
				set_image.FunInImage.At(coords, dom, p),
				smooth_manifold.CompatibleChartInjective.At(M, e),
				functions.InverseOnLeft.At(dom, coords, p)))
		U, imageDef := a.LetAs[Set[Fun[Nat, Real]]]("U", "image(snd(e), O ∩ fst(e))")
		N, cutoffDef := a.LetAs[Nat]("N", "B + k + 1")
		cut := a.Have(
			"the restricted chart image is an open neighborhood whose inverse image lies in O",
			"snd(e, p) ∈ U ∧ "+
				"U ∈ euclidean_topology(M.dim) ∧ "+
				"U ⊆ image(snd(e), fst(e)) ∧ "+
				"(∀y:(num → real). y ∈ U ⇒ «inverse chart»(y) ∈ O)",
			By(Normalized, manifold, baseIn, tails, partitionChart, imageDef, At(chartCut, M, e, O, base)))
		smooth := a.Have(
			"each coordinate feature remains smooth on the restricted chart image",
			"∀j l:num. vec_smooth_on⟨M.dim⟩(U, λy:(num → real). «coordinate feature»(j, l, y))",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				l := b.FixAs[Nat]("l")
				feature := b.TermAs[Fun[A, Real]]("λx:A. «chord feature»(j, l, x)")
				b.Show(
					"restrict the chart expression of the smooth feature",
					By(
						cut,
						partitionChart,
						At(smoothFeature, M, ρ, c, j, l),
						smooth_manifold.SmoothFunctionInCharts.At(M, feature, e),
						At(
							functions.ComposeApply.Inst(
								TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[A](), TypeBinder.BindC[Real]()),
							feature,
							inverse),
						vec_smooth.SmoothSubset.At(
							n, fullImage, U, b.TermAs[chartScalar]("λy:(num → real). «coordinate feature»(j, l, y)"))))
			}))
		agreement := a.Have(
			"the chart chord distance is the finite sum of squared feature offsets",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ U"},
				Conclusion: "«coordinate chord distance»(y) = " +
					"Σ_{j<N} Σ_{l<M.dim + 1} «coordinate squared offset»(j, l, y)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				inside := b.Assume()
				z := b.TermAs[A]("«inverse chart»(y)")
				bothTails := b.Have(
					"at and above N the weights vanish at both manifold points",
					"∀j:num. N ≤ j ⇒ ρ(j, p) = &0 ∧ ρ(j, «inverse chart»(y)) = &0",
					ByArith(inside, tails, cut, cutoffDef))
				row := b.Have(
					"summing the square offsets in each feature block gives its chord term",
					"∀j:num. "+
						"    Σ_{l<M.dim + 1} «coordinate squared offset»(j, l, y) = «chord term»(j, p, «inverse chart»(y))",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"pull the feature block back to the two manifold points",
							By(baseIn, At(squaredFeatures, M, ρ, c, p, z, j)))
					}))
				b.Show(
					"use the common finite prefix and identify each of its summands",
					By(
						row,
						bothTails,
						partitionChart,
						At(ChordDistanceFinitePrefix, M, ρ, c, p, z, N),
						real_sum.CongruenceEverywhere.At(b.TermAs[Set[Nat]]("{j:num | j < N}"),
							b.TermAs[Fun[Nat, Real]]("λj:num. Σ_{l<M.dim + 1} «coordinate squared offset»(j, l, y)"),
							b.TermAs[Fun[Nat, Real]]("λj:num. «chord term»(j, p, «inverse chart»(y))"))))
			}))
		a.Show(
			"the cutoff exceeds k and the image is an open chart neighborhood with the claimed feature sum",
			Witness(N),
			Witness(U),
			ByArith(cutoffDef, cut, smooth, agreement))
	})
}

func chordFeatureDetectsDirection(
	ctx *Script,
	activeChart, components *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A. " +
			"∀e:prod(set(A), A → num → real). " +
			"∀k:num. " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)", "compatible_chart(M, e)", "compatible_chart(M, c(k))",
			"p ∈ fst(e)", "p ∈ fst(c(k))", "&0 < ρ(k, p)", "vec⟨M.dim⟩(v)", "v ≠ λi:num. &0",
		},
		Conclusion: "∃l:num. " +
			"    l < M.dim + 1 ∧ «chart directional derivative»(«coordinate feature»(k, l)) ≠ &0",
		Abbrev: Abbrev{
			{Name: "chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
			{Name: "inverse chart", Text: "inverse_on(fst(e), snd(e))"},
			{Name: "coordinate feature", Text: "λk l:num. λy:(num → real). " +
				"    «chord feature»(k, l, «inverse chart»(y))"},
			{Name: "coordinate chord distance", Text: "λy:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, c, p, «inverse chart»(y))"},
			{Name: "coordinate squared offset", Text: "λk l:num. λy:(num → real). " +
				"    («coordinate feature»(k, l, y) + -«coordinate feature»(k, l, snd(e, p))) * " +
				"    («coordinate feature»(k, l, y) + -«coordinate feature»(k, l, snd(e, p)))"},
			{Name: "chart directional derivative", Text: "λf:((num → real) → real). " +
				"    ⟪(λj:num. partial_derivative(f, j, snd(e, p))), v⟫_(M.dim)"},
			{Name: "chart feature gradient", Text: "λk l j:num. " +
				"    partial_derivative(«coordinate feature»(k, l), j, snd(e, p))"},
			{Name: "active weight in chart", Text: "λy:(num → real). ρ(k, «inverse chart»(y))"},
			{Name: "weighted transition coordinate", Text: "λi:num. λy:(num → real). " +
				"    «active weight in chart»(y) * snd(c(k), «inverse chart»(y), i)"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p *Expr[A],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		k *Expr[Nat],
		v *Arrow[Nat, Real],
		active Fact,
	) {
		block := At(components, ρ, c, k)
		a.Show(
			"the features of the active chart cannot all have zero pairing with the direction",
			Derive(func(b *Argument) {
				none := b.SupposeNot()
				allZero := b.Have(
					"if no slot detects the direction then every slot has zero pairing",
					"∀l:num. l < M.dim + 1 ⇒ «chart directional derivative»(«coordinate feature»(k, l)) = &0",
					By(none))
				weightZero := b.Have(
					"slot zero implies the weight derivative annihilates the direction",
					"«chart directional derivative»(«active weight in chart») = &0",
					ByArith(allZero.At(b.TermAs[Nat]("0")), block))
				coordsZero := b.Have(
					"the remaining slots imply the same for the weighted coordinates",
					"∀i:num. i < M.dim ⇒ «chart directional derivative»(«weighted transition coordinate»(i)) = &0",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						inside := d.Assume()
						d.Show(
							"read the derivative of the feature in slot i plus one",
							ByArith(allZero.At(d.TermAs[Nat]("i + 1")), inside, block))
					}))
				b.Show(
					"the invertible chart transition forces the direction to vanish",
					By(coordsZero, weightZero, active, At(activeChart, M, ρ, c, p, e, k, v)))
			}))
	})
}

// ChordDistanceDiagonalHessian — the Hessian in the varying chart
// argument is positive definite at the diagonal.
var ChordDistanceDiagonalHessian = chordDistanceDiagonalHessianThm{family.Add(registry.ProofEntry{
	Name: "ChordDistanceDiagonalHessian",
	Key:  "prop_e2b9f08bd93e809c",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A. " +
			"∀e:prod(set(A), A → num → real). " +
			"∀v:(num → real).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)",
			"compatible_chart(M, e)",
			"p ∈ fst(e)",
			"vec⟨M.dim⟩(v)",
			"v ≠ λi:num. &0",
		},
		Conclusion: "&0 < ⟪v, matrix_act⟨M.dim⟩(«chart Hessian», v)⟫_(M.dim)",
		Abbrev: Abbrev{
			{Name: "diagonal chord feature", Text: "λk l:num. λx:A. " +
				"    COND(l = 0, ρ(k, x), ρ(k, x) * snd(c(k), x, l - 1))"},
			{Name: "diagonal inverse chart", Text: "inverse_on(fst(e), snd(e))"},
			{Name: "diagonal coordinate feature", Text: "λk l:num. λy:(num → real). " +
				"    «diagonal chord feature»(k, l, «diagonal inverse chart»(y))"},
			{Name: "diagonal coordinate chord distance", Text: "λy:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, c, p, «diagonal inverse chart»(y))"},
			{Name: "diagonal coordinate squared offset", Text: "λk l:num. λy:(num → real). " +
				"    («diagonal coordinate feature»(k, l, y) + " +
				"        -«diagonal coordinate feature»(k, l, snd(e, p))) * " +
				"    («diagonal coordinate feature»(k, l, y) + -«diagonal coordinate feature»(k, l, snd(e, p)))"},
			{Name: "diagonal directional derivative", Text: "λf:((num → real) → real). " +
				"    ⟪(λj:num. partial_derivative(f, j, snd(e, p))), v⟫_(M.dim)"},
			{Name: "diagonal feature gradient", Text: "λk l j:num. " +
				"    partial_derivative(«diagonal coordinate feature»(k, l), j, snd(e, p))"},
			{Name: "chart Hessian", Text: "λi j:num. " +
				"    partial_derivative(partial_derivative( " +
				"            λy:(num → real). chord_distance⟨M.dim⟩(ρ, c, p, inverse_on(fst(e), snd(e), y)), i), " +
				"        j, " +
				"        snd(e, p))"},
		},
	}, buildChordDistanceDiagonalHessian),
})}

func buildChordDistanceDiagonalHessian(ctx *Script, headline string) *GoalStackNode {
	squareAtZero := hessianAtZeroOfSquare(ctx)
	sumHessian := hessianOfFiniteSum(ctx)
	sumDot := dotOfFiniteSum(ctx)
	sumQuadratic := quadraticOfFiniteSum(ctx, sumDot)
	rankOne := quadraticOfRankOne(ctx)
	congruence := quadraticCongruence(ctx)
	gram := gramOfFiniteFamily(ctx, sumQuadratic, rankOne)
	positiveGram := positiveQuadraticOfGram(ctx, gram, sumQuadratic, congruence)
	squaredOffset := hessianOfSquaredOffset(ctx, squareAtZero)
	featureHessians := hessianOfFiniteSquaredFeatures(ctx, sumHessian, squaredOffset)
	directionProduct := directionalProduct(ctx)
	activeChart := activeChartDerivativeInjective(ctx, directionProduct)
	components := chordFeatureComponents(ctx)
	reverse := squaredDifferenceReverse(ctx)
	squaredFeatures := squaredFeaturesFormChord(ctx, components, reverse)
	smoothFeature := packedChordFeatureSmooth(ctx, components)
	chartCut := chartCutImage(ctx)
	prefix := diagonalChordPrefix(ctx, chartCut, smoothFeature, squaredFeatures)
	detectsDirection := chordFeatureDetectsDirection(ctx, activeChart, components)
	return ctx.Theorem(headline, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p *Expr[A],
		e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		v *Arrow[Nat, Real],
		partitionChart Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		width := a.TermAs[Nat]("M.dim + 1")
		base := a.TermAs[Fun[Nat, Real]]("snd(e, p)")
		distance := a.TermAs[chartScalar]("«diagonal coordinate chord distance»")
		features := a.TermAs[Fun3[Nat, Nat, Fun[Nat, Real], Real]]("«diagonal coordinate feature»")
		gradient := a.TermAs[Fun3[Nat, Nat, Nat, Real]]("«diagonal feature gradient»")
		hessian := a.TermAs[Fun2[Nat, Nat, Real]]("«chart Hessian»")
		inManifold := a.Have(
			"the chart domain lies inside the manifold carrier",
			"p ∈ ⋃M.topology",
			By(
				partitionChart,
				smooth_manifold.CompatibleChartDomainOpen.At(M, e),
				set_order.MemberSubsetUnions.At(a.TermAs[Set[Set[A]]]("M.topology"), a.TermAs[Set[A]]("fst(e)")),
				set_basic.SubsetDef.At(a.TermAs[Set[A]]("fst(e)"), a.TermAs[Set[A]]("⋃M.topology"))))
		k, active := a.ObtainAs[Nat](
			"choose a positive weight whose chart contains p",
			"∃k:num. &0 < ρ(k, p) ∧ compatible_chart(M, c(k)) ∧ p ∈ fst(c(k))",
			Named("k"),
			By(partitionChart, inManifold, At(ChartPartitionPositiveWeight, M, ρ, c, p)))
		N, U, finite := a.Obtain2As[Nat, Set[Fun[Nat, Real]]](
			"choose an open chart neighborhood with a finite feature prefix containing that weight",
			"∃N:num. ∃U:set(num → real). "+
				"    k < N ∧ "+
				"    U ∈ euclidean_topology(M.dim) ∧ "+
				"    snd(e, p) ∈ U ∧ "+
				"    (∀j l:num. "+
				"        vec_smooth_on⟨M.dim⟩(U, λy:(num → real). «diagonal coordinate feature»(j, l, y))) ∧ "+
				"    (∀y:(num → real). "+
				"        y ∈ U ⇒ "+
				"        «diagonal coordinate chord distance»(y) = "+
				"        Σ_{j<N} Σ_{l<M.dim + 1} «diagonal coordinate squared offset»(j, l, y))",
			Named("N", "U"),
			By(partitionChart, At(prefix, M, ρ, c, p, e, k)))
		entries := a.Have(
			"the active Hessian entries are twice the Gram sum of feature gradients",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < M.dim", "j < M.dim"},
				Conclusion: "«chart Hessian»(i, j) = " +
					"Σ_{k<N} Σ_{l<M.dim + 1} &2 * " +
					"«diagonal feature gradient»(k, l, i) * " +
					"«diagonal feature gradient»(k, l, j)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				b.Show(
					"differentiate the squared differences at their common zero",
					By(inside, finite, At(featureHessians, n, N, width, U, features, base, distance, i, j)))
			}))
		nonvanishing := a.Have(
			"one feature of the active weight has a nonzero derivative in direction v",
			"∃l:num. "+
				"    l < M.dim + 1 ∧ «diagonal directional derivative»(«diagonal coordinate feature»(k, l)) ≠ &0",
			By(active, partitionChart, At(detectsDirection, M, ρ, c, p, e, k, v)))
		a.Show(
			"the Gram quadratic is positive because it sums nonnegative squares and one is positive",
			By(entries, nonvanishing, finite, At(positiveGram, n, N, width, gradient, hessian, v)))
	})
}

// PartitionChordDistance gives the partition chord distance and its local chart properties.
var PartitionChordDistance = partitionChordDistanceThm{family.Add(registry.ProofEntry{
	Name: "PartitionChordDistance",
	Key:  "prop_aabda7b868c06d66",
	Build: family.Sections(Statement{
		Binders:    "∀M:manifold_ops(A). ∀ρ:(num → A → real). ∀c:(num → prod(set(A), A → num → real)).",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "(∀p z:A. " +
			"    p ∈ ⋃M.topology ∧ z ∈ ⋃M.topology ⇒ " +
			"    ∃O P:set(A). ∃N:num. " +
			"        O ∈ M.topology ∧ " +
			"        P ∈ M.topology ∧ " +
			"        p ∈ O ∧ " +
			"        z ∈ P ∧ " +
			"        (∀x y:A. " +
			"            x ∈ O ∧ y ∈ P ⇒ " +
			"            chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y))) ∧ " +
			"(∀p z:A. " +
			"    p ∈ ⋃M.topology ∧ z ∈ ⋃M.topology ⇒ " +
			"    &0 ≤ chord_distance⟨M.dim⟩(ρ, c, p, z) ∧ " +
			"    (chord_distance⟨M.dim⟩(ρ, c, p, z) = &0 ⇔ p = z)) ∧ " +
			"(∀d e:prod(set(A), A → num → real). " +
			"    compatible_chart(M, d) ∧ compatible_chart(M, e) ⇒ " +
			"    vec_smooth_on⟨2 * M.dim⟩({w:num → real | " +
			"            vec⟨2 * M.dim⟩(w) ∧ " +
			"            «first block»(M.dim, w) ∈ image(snd(d), fst(d)) ∧ " +
			"            «second block»(M.dim, w) ∈ image(snd(e), fst(e))}, " +
			"        λw:(num → real). " +
			"            chord_distance⟨M.dim⟩(ρ, " +
			"                c, " +
			"                inverse_on(fst(d), snd(d), «first block»(M.dim, w)), " +
			"                inverse_on(fst(e), snd(e), «second block»(M.dim, w))))) ∧ " +
			"(∀p:A. ∀V:set(A). " +
			"    V ∈ M.topology ∧ p ∈ V ⇒ " +
			"    ∃O:set(A). ∃δ:real. " +
			"        O ∈ M.topology ∧ " +
			"        p ∈ O ∧ " +
			"        O ⊆ V ∧ " +
			"        &0 < δ ∧ " +
			"        (∀q z:A. q ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ chord_distance⟨M.dim⟩(ρ, c, q, z))) ∧ " +
			"(∀p:A. ∀e:prod(set(A), A → num → real). ∀v:(num → real). " +
			"    compatible_chart(M, e) ∧ p ∈ fst(e) ∧ vec⟨M.dim⟩(v) ∧ v ≠ (λi:num. &0) ⇒ " +
			"    &0 < ⟪v, matrix_act⟨M.dim⟩(«chart Hessian»(p, e), v)⟫_(M.dim))",
		Abbrev: Abbrev{
			{Name: "chord term", Text: "λk:num. λx:A. λy:A. " +
				"    (ρ(k, x) - ρ(k, y)) * (ρ(k, x) - ρ(k, y)) + " +
				"    Σ_{i<M.dim} (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i)) * " +
				"    (ρ(k, x) * snd(c(k))(x, i) - ρ(k, y) * snd(c(k))(y, i))"},
			{Name: "chart Hessian", Text: "λp:A. λe:prod(set(A), A → num → real). λi:num. λj:num. " +
				"    partial_derivative(partial_derivative( " +
				"            λy:(num → real). chord_distance⟨M.dim⟩(ρ, c, p, inverse_on(fst(e), snd(e), y)), i), " +
				"        j, " +
				"        snd(e, p))"},
		},
	}, buildPartitionChordDistance),
	Reading: "D is read on the manifold only, and a pair of coordinate vectors y, y′ " +
		"of two charts is the vector of length 2*M.dim with y in its first M.dim places. " +
		"The tail form of chart_partition is what makes the sum defining D finite near a " +
		"pair; a weight positive at a point separates it from every other point through " +
		"the injective chart. In dimension zero the Hessian condition is vacuous.",
})}

func chordPairNeighborhood(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "z ∈ ⋃M.topology"},
		Conclusion: "∃O P:set(A). ∃N:num. " +
			"    O ∈ M.topology ∧ " +
			"    P ∈ M.topology ∧ " +
			"    p ∈ O ∧ " +
			"    z ∈ P ∧ " +
			"    (∀x y:A. x ∈ O ∧ y ∈ P ⇒ chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y))",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		partition Fact,
	) {
		law := ChartPartitionDef.At(M, ρ, c)
		O, _, left := a.Obtain2As[Set[A], Nat](
			"choose a neighborhood and a cutoff at p",
			"∃O:set(A). ∃L:num. O ∈ M.topology ∧ p ∈ O ∧ (∀y:A. ∀j:num. y ∈ O ∧ L ≤ j ⇒ ρ(j, y) = &0)",
			Named("O", "L"),
			By(partition, law))
		P, _, right := a.Obtain2As[Set[A], Nat](
			"choose a neighborhood and a cutoff at z",
			"∃P:set(A). ∃K:num. P ∈ M.topology ∧ z ∈ P ∧ (∀y:A. ∀j:num. y ∈ P ∧ K ≤ j ⇒ ρ(j, y) = &0)",
			Named("P", "K"),
			By(partition, law))
		N := a.TermAs[Nat]("L + K")
		distances := a.Have(
			"the sum of the cutoffs computes all chord distances between the neighborhoods",
			"∀x y:A. x ∈ O ∧ y ∈ P ⇒ chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<L + K} «chord term»(k, x, y)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				inside := b.Assume()
				tails := b.Have(
					"at and past the common cutoff both weights vanish",
					"∀j:num. L + K ≤ j ⇒ ρ(j, x) = &0 ∧ ρ(j, y) = &0",
					ByArith(inside, left, right))
				b.Show(
					"compute the chord distance through the common prefix",
					By(partition, tails, At(ChordDistanceFinitePrefix, M, ρ, c, x, y, N)))
			}))
		a.Show(
			"take both neighborhoods with the summed cutoff",
			Witness(O),
			Witness(P),
			Witness(N),
			By(left, right, distances))
	})
}

func chordSummandNonnegative(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k:num.",
		Conclusion: "&0 ≤ «chord term»(k, p, z) ∧ " +
			"(«chord term»(k, p, z) = &0 ⇒ " +
			"    ρ(k, p) = ρ(k, z) ∧ " +
			"    (∀i:num. i < M.dim ⇒ ρ(k, p) * snd(c(k), p, i) = ρ(k, z) * snd(c(k), z, i)))",
		Abbrev: Abbrev{
			{Name: "coordinate difference", Text: "λi:num. " +
				"    ρ(k, p) * snd(c(k), p, i) - ρ(k, z) * snd(c(k), z, i)"},
			{Name: "coordinate square", Text: "λi:num. " +
				"    «coordinate difference»(i) * «coordinate difference»(i)"},
			{Name: "weight square", Text: "(ρ(k, p) - ρ(k, z)) * (ρ(k, p) - ρ(k, z))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k *Expr[Nat],
	) {
		n := a.TermAs[Nat]("M.dim")
		indices := a.TermAs[Set[Nat]]("{i:num | i < M.dim}")
		squares := a.TermAs[Fun[Nat, Real]]("«coordinate square»")
		weightNonnegative := real_order_ring.SquareNonneg.At(a.TermAs[Real]("ρ(k, p) - ρ(k, z)"))
		coordinatesNonnegative := a.Have(
			"every squared coordinate difference is nonnegative",
			"∀i:num. i ∈ {j:num | j < M.dim} ⇒ &0 ≤ «coordinate square»(i)",
			StripQuant(),
			StripImp(),
			By(real_order_ring.SquareNonneg))
		sumNonnegative := a.Have(
			"their sum is also nonnegative",
			"&0 ≤ Σ_{i<M.dim} «coordinate square»(i)",
			By(coordinatesNonnegative, real_sum.Nonneg.At(indices, squares)))
		a.Show(
			"the block is nonnegative and a zero block forces both parts to vanish",
			SplitConj(
				Case(
					"the weight square and the coordinate sum are each nonnegative",
					ByArith(weightNonnegative, sumNonnegative)),
				Case(
					"vanishing forces equality of the weights and all weighted coordinates",
					Derive(func(b *Argument) {
						zero := b.Assume()
						bothZero := b.Have(
							"both nonnegative contributions to the chord term vanish",
							"«weight square» = &0 ∧ Σ_{i<M.dim} «coordinate square»(i) = &0",
							ByArith(zero, weightNonnegative, sumNonnegative))
						wp := b.TermAs[Real]("ρ(k, p)")
						wz := b.TermAs[Real]("ρ(k, z)")
						diff := b.TermAs[Real]("ρ(k, p) - ρ(k, z)")
						b.Show(
							"cancel each squared difference separately",
							SplitConj(
								Case(
									"the scalar weights agree",
									By(bothZero, real_ring.MulEqZero.At(diff, diff), real_ring.SubEqZero.At(wp, wz))),
								Case(
									"all weighted coordinates agree",
									Derive(func(d *Argument) {
										i := d.FixAs[Nat]("i")
										below := d.Assume()
										active := d.Have(
											"the coordinate index is in the finite sum",
											"i ∈ {j:num | j < M.dim}",
											BySets(below))
										diff := d.TermAs[Real]("«coordinate difference»(i)")
										left := d.TermAs[Real]("ρ(k, p) * snd(c(k), p, i)")
										right := d.TermAs[Real]("ρ(k, z) * snd(c(k), z, i)")
										d.Show(
											"the active nonnegative summand in a zero sum vanishes",
											By(
												coordinatesNonnegative,
												active,
												bothZero,
												num_segment.FiniteBelowStrict.At(n),
												real_sum.NonnegEqZero.At(indices, squares, i),
												real_ring.MulEqZero.At(diff, diff),
												real_ring.SubEqZero.At(left, right)))
									}))))
					}))))
	})
}

func finiteChordSummandBound(ctx *Script, nonnegative *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k N:num.",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)",
			"k < N",
			"∀j:num. N ≤ j ⇒ ρ(j, p) = &0 ∧ ρ(j, z) = &0",
		},
		Conclusion: "&0 ≤ chord_distance⟨M.dim⟩(ρ, c, p, z) ∧ " +
			"«chord term»(k, p, z) ≤ chord_distance⟨M.dim⟩(ρ, c, p, z)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k, N *Expr[Nat],
		prefix Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < N}")
		terms := a.TermAs[Fun[Nat, Real]]("λi:num. «chord term»(i, p, z)")
		D := a.TermAs[Real]("chord_distance⟨M.dim⟩(ρ, c, p, z)")
		finite := a.Have(
			"the chord distance equals this finite sum",
			"chord_distance⟨M.dim⟩(ρ, c, p, z) = Σ_{k<N} «chord term»(k, p, z)",
			By(prefix, At(ChordDistanceFinitePrefix, M, ρ, c, p, z, N)))
		summands := a.Have(
			"all terms in the sum are nonnegative",
			"∀j:num. j ∈ {i:num | i < N} ⇒ &0 ≤ «chord term»(j, p, z)",
			By(At(nonnegative, M, ρ, c, p, z)))
		active := a.Have(
			"the selected term is in the finite sum",
			"k ∈ {i:num | i < N}",
			BySets(prefix))
		a.Show(
			"compare a summand with the sum of the nonnegative terms",
			ByArith(
				finite,
				summands,
				active,
				real_sum.Nonneg.At(indices, terms),
				num_segment.FiniteBelowStrict.At(N),
				real_sum.TermBound.At(indices, terms, D, k)))
	})
}

func pointPairCutoff(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "z ∈ ⋃M.topology"},
		Conclusion: "∃N:num. k < N ∧ (∀j:num. N ≤ j ⇒ ρ(j, p) = &0 ∧ ρ(j, z) = &0)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k *Expr[Nat],
		partition Fact,
	) {
		law := ChartPartitionDef.At(M, ρ, c)
		_, left := a.ObtainAs[Nat](
			"choose a cutoff for p",
			"∃L:num. ∀j:num. L ≤ j ⇒ ρ(j, p) = &0",
			Named("L"),
			By(partition, law))
		_, right := a.ObtainAs[Nat](
			"choose a cutoff for z",
			"∃K:num. ∀j:num. K ≤ j ⇒ ρ(j, z) = &0",
			Named("K"),
			By(partition, law))
		a.Show(
			"the sum of the cutoffs and k plus one is beyond both cutoffs and k",
			Witness(a.TermAs[Nat]("L + K + k + 1")),
			ByArith(left, right))
	})
}

func chordSummandBound(ctx *Script, cutoff, finiteBound *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "z ∈ ⋃M.topology"},
		Conclusion: "&0 ≤ chord_distance⟨M.dim⟩(ρ, c, p, z) ∧ " +
			"«chord term»(k, p, z) ≤ chord_distance⟨M.dim⟩(ρ, c, p, z)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k *Expr[Nat],
		partition Fact,
	) {
		N, tails := a.ObtainAs[Nat](
			"choose a cutoff that retains k and includes all nonzero weights",
			"∃N:num. k < N ∧ (∀j:num. N ≤ j ⇒ ρ(j, p) = &0 ∧ ρ(j, z) = &0)",
			By(partition, At(cutoff, M, ρ, c, p, z, k)))
		a.Show(
			"apply the summand bound for this finite prefix",
			By(tails, partition, At(finiteBound, M, ρ, c, p, z, k, N)))
	})
}

func activeChordTermSeparates(ctx *Script, summands *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A. " +
			"∀k:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "z ∈ ⋃M.topology",
			"&0 < ρ(k, p)", "«chord term»(k, p, z) = &0"},
		Conclusion: "p = z",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		k *Expr[Nat],
		partition Fact,
	) {
		equalFeatures := a.Have(
			"its two weights and all its weighted coordinates agree",
			"ρ(k, p) = ρ(k, z) ∧ (∀i:num. i < M.dim ⇒ ρ(k, p) * snd(c(k), p, i) = ρ(k, z) * snd(c(k), z, i))",
			By(partition, At(summands, M, ρ, c, p, z, k)))
		nonzero := a.Have(
			"the common weight is nonzero",
			"ρ(k, p) ≠ &0 ∧ ρ(k, z) ≠ &0",
			ByArith(partition, equalFeatures))
		T := a.TermAs[Set[Set[A]]]("M.topology")
		n := a.TermAs[Nat]("M.dim")
		chart := a.TermAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c(k)")
		chartDomain := a.TermAs[Set[A]]("fst(c(k))")
		weight := a.TermAs[Fun[A, Real]]("ρ(k)")
		zeroReal := a.TermAs[Real]("&0")
		support := a.TermAs[Set[A]]("function_support(M.topology, &0, ρ(k))")
		inSupport := a.Have(
			"the common nonzero weight puts both points inside its support",
			"p ∈ function_support(M.topology, &0, ρ(k)) ∧ z ∈ function_support(M.topology, &0, ρ(k))",
			By(
				partition,
				nonzero,
				function_support.SupportOutside.At(T, zeroReal, weight, p),
				function_support.SupportOutside.At(T, zeroReal, weight, z)))
		inChart := a.Have(
			"the support lies inside the active compatible chart",
			"compatible_chart(M, c(k)) ∧ p ∈ fst(c(k)) ∧ z ∈ fst(c(k))",
			By(
				partition,
				inSupport,
				ChartPartitionDef.At(M, ρ, c),
				set_basic.SubsetDef.At(support, chartDomain)))
		equalCoordinates := a.Have(
			"cancel the common nonzero weight at every active coordinate",
			"∀i:num. i < M.dim ⇒ snd(c(k), p, i) = snd(c(k), z, i)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				inside := d.Assume()
				d.Show(
					"apply scalar cancellation at this coordinate",
					By(
						inside,
						nonzero,
						equalFeatures,
						real_ring.MulLeftCancel.At(d.TermAs[Real]("ρ(k, p)"),
							d.TermAs[Real]("snd(c(k), p, i)"), d.TermAs[Real]("snd(c(k), z, i)"))))
			}))
		vectors := a.Have(
			"both chart coordinates are vectors of the manifold dimension",
			"vec⟨M.dim⟩(snd(c(k), p)) ∧ vec⟨M.dim⟩(snd(c(k), z))",
			By(
				inChart,
				smooth_manifold.CompatibleChartIsChart.At(M, chart),
				At(smooth_manifold.ChartCoordinateVector.Inst[A](), n, T, chart, p),
				At(smooth_manifold.ChartCoordinateVector.Inst[A](), n, T, chart, z)))
		coordinates := a.Have(
			"the two vectors agree by coordinate extensionality",
			"snd(c(k), p) = snd(c(k), z)",
			By(
				equalCoordinates,
				vectors,
				At(vec_space.Extensionality.Inst[Real](), zeroReal, n,
					a.TermAs[Fun[Nat, Real]]("snd(c(k), p)"), a.TermAs[Fun[Nat, Real]]("snd(c(k), z)"))))
		a.Show(
			"injectivity of the active chart identifies p and z",
			By(
				coordinates,
				inChart,
				smooth_manifold.CompatibleChartInjective.At(M, chart),
				functions.InjectiveOnDef.At(chartDomain, a.TermAs[Fun2[A, Nat, Real]]("snd(c(k))"))))
	})
}

func chordDistanceSeparates(
	ctx *Script,
	summands, summandBound, activeTerm *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p z:A.",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "p ∈ ⋃M.topology", "z ∈ ⋃M.topology"},
		Conclusion: "&0 ≤ chord_distance⟨M.dim⟩(ρ, c, p, z) ∧ " +
			"(chord_distance⟨M.dim⟩(ρ, c, p, z) = &0 ⇔ p = z)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p, z *Expr[A],
		partition Fact,
	) {
		a.Show(
			"the distance is nonnegative and separates pairs",
			SplitConj(
				Case(
					"every finite prefix is a sum of nonnegative terms",
					By(partition, At(summandBound, M, ρ, c, p, z, a.TermAs[Nat]("0")))),
				Case(
					"the distance vanishes precisely when the two points agree",
					SplitIff(
						Forward(
							"a zero distance forces agreement in any active chart",
							Derive(func(b *Argument) {
								zero := b.Hyp("chord_distance⟨M.dim⟩(ρ, c, p, z) = &0")
								k, positive := b.ObtainAs[Nat](
									"choose a positive weight at p",
									"∃k:num. &0 < ρ(k, p) ∧ compatible_chart(M, c(k)) ∧ p ∈ fst(c(k))",
									By(partition, At(ChartPartitionPositiveWeight, M, ρ, c, p)))
								properties := At(summands, M, ρ, c, p, z, k)
								termZero := b.Have(
									"the active summand is between zero and the vanishing distance",
									"«chord term»(k, p, z) = &0",
									ByArith(zero, properties, partition, At(summandBound, M, ρ, c, p, z, k)))
								b.Show(
									"a vanishing term with positive weight forces equality of the points",
									By(termZero, positive, partition, At(activeTerm, M, ρ, c, p, z, k)))
							})),
						Backward(
							"on the diagonal every feature difference is zero",
							Derive(func(b *Argument) {
								same := b.Hyp("p = z")
								b.Show(
									"unfold the distance and sum the zero squares",
									Simp(
										Fwd(same),
										Fwd(ChordDistanceDef),
										Fwd(real_ring.SubRefl),
										Fwd(real_ring.MulLeftZero),
										Fwd(real_ring.AddRightId),
										Fwd(real_sum.Zero)),
									Basic())
							}))))))
	})
}

func blockPreimageOpen(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n k m:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(m)"},
		Conclusion: "{w:num → real | vec⟨n⟩(w) ∧ (λi:num. «coordinate block»(w, i)) ∈ U} ∈ " +
			"euclidean_topology(n)",
		Abbrev: Abbrev{
			{Name: "coordinate block", Text: "λw:(num → real). λi:num. COND(i < m, w(k + i), &0)"},
		},
	}, func(a *Argument, n, k, m *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], open Fact) {
		space := a.TermAs[Set[Fun[Nat, Real]]]("{w:num → real | vec⟨n⟩(w)}")
		topology := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
		block := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate block»")
		continuousBlock := a.Have(
			"the coordinate block is a continuous map between the Euclidean spaces",
			"continuous_map(euclidean_topology(n), euclidean_topology(m), «coordinate block»)",
			By(
				At(vec_smooth.SmoothCoordinateBlock, n, k, m, space),
				set_order.SubsetRefl.At(space),
				At(vec_smooth.VecSmoothMapContinuous, n, m, space, block),
				euclidean_topology.EuclideanSpace.At(n),
				topological_space.SubtopologySelf.At(topology)))
		preimage := a.Have(
			"the preimage of U under the coordinate block is open",
			"preimage_on(⋃euclidean_topology(n), «coordinate block», U) ∈ euclidean_topology(n)",
			By(open, At(continuous.PreimageOpen.Read(continuousBlock), U)))
		membership := a.Have(
			"the preimage consists of the n-vectors whose selected block is in U",
			"preimage_on(⋃euclidean_topology(n), «coordinate block», U) = "+
				"{w:num → real | vec⟨n⟩(w) ∧ (λi:num. «coordinate block»(w, i)) ∈ U}",
			BySets(euclidean_topology.EuclideanSpace.At(n)))
		a.Show(
			"transfer openness to that set of vectors",
			By(preimage, membership))
	})
}

func firstBlockAtZero(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n:num. "+
		"    (λw:(num → real). λi:num. COND(i < n, w(0 + i), &0)) = "+
		"    λw:(num → real). λi:num. «first block»(n, w, i)", func(a *Argument) {
		a.Show(
			"a block from index zero is the first block",
			Simp(Fwd(nat_arith.AddLeftZeroClause)),
			Basic())
	})
}

func blockRectangleOpen(ctx *Script, preimage, firstAtZero *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀U V:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(n)"},
		Conclusion: "«block rectangle»(n, U, V) ∈ euclidean_topology(2 * n)",
		Abbrev: Abbrev{
			{Name: "block rectangle", Text: "λn:num. λU V:set(num → real). " +
				"    {w:num → real | vec⟨2 * n⟩(w) ∧ «first block»(n, w) ∈ U ∧ «second block»(n, w) ∈ V}"},
		},
	}, func(a *Argument, n *Expr[Nat], U, V *Expr[Set[Fun[Nat, Real]]], open Fact) {
		dimension := a.TermAs[Nat]("2 * n")
		left := a.Have(
			"the first block condition defines an open set",
			"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «first block»(n, w, i)) ∈ U} ∈ euclidean_topology(2 * n)",
			By(open, At(preimage, dimension, a.TermAs[Nat]("0"), n, U), At(firstAtZero, n)))
		right := a.Have(
			"the second block condition defines an open set",
			"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «second block»(n, w, i)) ∈ V} ∈ "+
				"euclidean_topology(2 * n)",
			By(open, At(preimage, dimension, n, n, V)))
		intersection := a.Have(
			"the block rectangle is the intersection of the two preimages",
			"«block rectangle»(n, U, V) = "+
				"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «first block»(n, w, i)) ∈ U} ∩ "+
				"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «second block»(n, w, i)) ∈ V}",
			BySets())
		a.Show(
			"finite intersections of open sets are open",
			By(
				left,
				right,
				intersection,
				euclidean_topology.EuclideanTopology.At(dimension),
				topological_space.InterOpen.At(
					a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(2 * n)"),
					a.TermAs[Set[Fun[Nat, Real]]](
						"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «first block»(n, w, i)) ∈ U}"),
					a.TermAs[Set[Fun[Nat, Real]]](
						"{w:num → real | vec⟨2 * n⟩(w) ∧ (λi:num. «second block»(n, w, i)) ∈ V}"))))
	})
}

func squareDifferenceInCharts(
	ctx *Script,
	rectangleOpen, firstAtZero *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀d e:prod(set(A), A → num → real). " +
			"∀U V:set(num → real). " +
			"∀f:(A → real).",
		Hypotheses: []string{
			"compatible_chart(M, d)", "compatible_chart(M, e)", "smooth_manifold_function(M, f)",
			"U ∈ euclidean_topology(M.dim)", "V ∈ euclidean_topology(M.dim)",
			"U ⊆ image(snd(d), fst(d))", "V ⊆ image(snd(e), fst(e))",
		},
		Conclusion: "vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), " +
			"    «feature difference square»(f))",
		Abbrev: Abbrev{
			{Name: "block rectangle", Text: "λn:num. λU V:set(num → real). " +
				"    {w:num → real | vec⟨2 * n⟩(w) ∧ «first block»(n, w) ∈ U ∧ «second block»(n, w) ∈ V}"},
			{Name: "first chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(d), snd(d), «first block»(M.dim, w))"},
			{Name: "second chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(e), snd(e), «second block»(M.dim, w))"},
			{Name: "feature difference square", Text: "λf:(A → real). λw:(num → real). " +
				"    (f(«first chart point»(w)) - f(«second chart point»(w))) * " +
				"    (f(«first chart point»(w)) - f(«second chart point»(w)))"},
			{Name: "first block projection", Text: "λw:(num → real). λi:num. «first block»(M.dim, w, i)"},
			{Name: "second block projection", Text: "λw:(num → real). λi:num. «second block»(M.dim, w, i)"},
			{Name: "first chart feature", Text: "λy:(num → real). f(inverse_on(fst(d), snd(d), y))"},
			{Name: "second chart feature", Text: "λy:(num → real). f(inverse_on(fst(e), snd(e), y))"},
			{Name: "feature difference", Text: "λw:(num → real). " +
				"    f(«first chart point»(w)) - f(«second chart point»(w))"},
		},
	}, func(a *Argument, M *Expr[ManifoldOps[A]], d, e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		U, V *Expr[Set[Fun[Nat, Real]]], f *Arrow[A, Real], charts Fact) {
		n := a.TermAs[Nat]("M.dim")
		total := a.TermAs[Nat]("2 * M.dim")
		rectangle := a.TermAs[Set[Fun[Nat, Real]]]("«block rectangle»(M.dim, U, V)")
		leftBlock := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«first block projection»")
		rightBlock := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«second block projection»")
		firstChart := a.TermAs[chartScalar]("«first chart feature»")
		secondChart := a.TermAs[chartScalar]("«second chart feature»")
		compose := functions.ComposeApply.Inst(
			TypeBinder.BindA[Fun[Nat, Real]](), TypeBinder.BindB[A](), TypeBinder.BindC[Real]())
		open := a.Have(
			"the block rectangle is open",
			"«block rectangle»(M.dim, U, V) ∈ euclidean_topology(2 * M.dim)",
			By(charts, At(rectangleOpen, n, U, V)))
		domain := a.Have(
			"all vectors in the rectangle have length 2 * M.dim",
			"«block rectangle»(M.dim, U, V) ⊆ {w:num → real | vec⟨2 * M.dim⟩(w)}",
			BySets())
		projections := a.Have(
			"both block projections are smooth on the rectangle",
			"vec_smooth_map_on⟨2 * M.dim, M.dim⟩(«block rectangle»(M.dim, U, V), «first block projection») ∧ "+
				"vec_smooth_map_on⟨2 * M.dim, M.dim⟩(«block rectangle»(M.dim, U, V), «second block projection»)",
			By(
				domain,
				At(vec_smooth.SmoothCoordinateBlock, total, a.TermAs[Nat]("0"), n, rectangle),
				At(firstAtZero, n),
				At(vec_smooth.SmoothCoordinateBlock, total, n, n, rectangle)))
		ranges := a.Have(
			"each block projection lands in its open chart image",
			Statement{
				Binders:    "∀w:(num → real).",
				Hypotheses: []string{"w ∈ «block rectangle»(M.dim, U, V)"},
				Conclusion: "«first block projection»(w) ∈ U ∧ «second block projection»(w) ∈ V",
			},
			BySets())
		first := a.Have(
			"the feature read through the first chart is smooth on U",
			"vec_smooth_on⟨M.dim⟩(U, «first chart feature»)",
			By(
				charts,
				smooth_manifold.SmoothFunctionInCharts.At(M, f, d),
				At(compose, f, a.TermAs[Fun[Fun[Nat, Real], A]]("inverse_on(fst(d), snd(d))")),
				vec_smooth.SmoothSubset.At(
					n, a.TermAs[Set[Fun[Nat, Real]]]("image(snd(d), fst(d))"), U, firstChart)))
		second := a.Have(
			"the feature read through the second chart is smooth on V",
			"vec_smooth_on⟨M.dim⟩(V, «second chart feature»)",
			By(
				charts,
				smooth_manifold.SmoothFunctionInCharts.At(M, f, e),
				At(compose, f, a.TermAs[Fun[Fun[Nat, Real], A]]("inverse_on(fst(e), snd(e))")),
				vec_smooth.SmoothSubset.At(
					n, a.TermAs[Set[Fun[Nat, Real]]]("image(snd(e), fst(e))"), V, secondChart)))
		firstOnRectangle := a.Have(
			"pull the first chart feature back through the first block projection",
			"vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), "+
				"    λw:(num → real). f(«first chart point»(w)))",
			By(
				ranges,
				open,
				charts,
				projections,
				first,
				At(vec_smooth.SmoothCompose, total, n, rectangle, U, leftBlock, firstChart)))
		secondOnRectangle := a.Have(
			"pull the second chart feature back through the second block projection",
			"vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), "+
				"    λw:(num → real). f(«second chart point»(w)))",
			By(
				ranges,
				open,
				charts,
				projections,
				second,
				At(vec_smooth.SmoothCompose, total, n, rectangle, V, rightBlock, secondChart)))
		difference := a.TermAs[chartScalar]("«feature difference»")
		a.Show(
			"subtract the two smooth pullbacks and square their difference",
			By(
				open,
				firstOnRectangle,
				secondOnRectangle,
				vec_smooth.SmoothSub.At(total, rectangle,
					a.TermAs[chartScalar]("λw:(num → real). f(«first chart point»(w))"),
					a.TermAs[chartScalar]("λw:(num → real). f(«second chart point»(w))")),
				vec_smooth.SmoothMul.At(total, rectangle, difference, difference)))
	})
}

func chordPrefixSmoothInCharts(
	ctx *Script,
	rectangleOpen, smoothSquare *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀d e:prod(set(A), A → num → real). " +
			"∀U V:set(num → real). " +
			"∀N:num.",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)", "compatible_chart(M, d)", "compatible_chart(M, e)",
			"U ∈ euclidean_topology(M.dim)", "V ∈ euclidean_topology(M.dim)",
			"U ⊆ image(snd(d), fst(d))", "V ⊆ image(snd(e), fst(e))",
		},
		Conclusion: "vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), " +
			"    λw:(num → real). Σ_{k<N} «chord term»(k, «first chart point»(w), «second chart point»(w)))",
		Abbrev: Abbrev{
			{Name: "block rectangle", Text: "λn:num. λU V:set(num → real). " +
				"    {w:num → real | vec⟨2 * n⟩(w) ∧ «first block»(n, w) ∈ U ∧ «second block»(n, w) ∈ V}"},
			{Name: "first chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(d), snd(d), «first block»(M.dim, w))"},
			{Name: "second chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(e), snd(e), «second block»(M.dim, w))"},
			{Name: "feature difference square", Text: "λf:(A → real). λw:(num → real). " +
				"    (f(«first chart point»(w)) - f(«second chart point»(w))) * " +
				"    (f(«first chart point»(w)) - f(«second chart point»(w)))"},
			{Name: "weighted chart square", Text: "λk i:num. " +
				"    «feature difference square»(λx:A. ρ(k, x) * snd(c(k), x, i))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		d, e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		U, V *Expr[Set[Fun[Nat, Real]]],
		N *Expr[Nat],
		charts Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		total := a.TermAs[Nat]("2 * M.dim")
		rectangle := a.TermAs[Set[Fun[Nat, Real]]]("«block rectangle»(M.dim, U, V)")
		open := a.Have(
			"the rectangle in the two chart images is open",
			"«block rectangle»(M.dim, U, V) ∈ euclidean_topology(2 * M.dim)",
			By(charts, At(rectangleOpen, n, U, V)))
		blocks := a.Have(
			"the chord term at each index of the prefix is smooth in the block coordinates",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"k < N"},
				Conclusion: "vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), " +
					"    λw:(num → real). «chord term»(k, «first chart point»(w), «second chart point»(w)))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Assume()
				weight := b.Have(
					"the square of the difference of the two weights is smooth",
					"vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), «feature difference square»(ρ(k)))",
					By(
						charts,
						ChartPartitionDef.At(M, ρ, c),
						At(smoothSquare, M, d, e, U, V, b.TermAs[Fun[A, Real]]("ρ(k)"))))
				coordinates := b.Have(
					"each square of a difference of weighted coordinates is smooth",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < M.dim"},
						Conclusion: "vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), " +
							"    «weighted chart square»(k, i))",
					},
					Derive(func(darg *Argument) {
						i := darg.FixAs[Nat]("i")
						darg.Assume()
						darg.Show(
							"apply the square-difference result to this weighted coordinate",
							By(
								charts,
								At(WeightedChartCoordinateSmooth, M, ρ, c, k, i),
								At(smoothSquare, M, d, e, U, V, darg.TermAs[Fun[A, Real]]("λx:A. ρ(k, x) * snd(c(k), x, i)"))))
					}))
				b.Show(
					"add the weight square to the sum of the squared coordinate differences",
					By(
						weight,
						coordinates,
						open,
						vec_smooth.SmoothSum.At(total, rectangle, n,
							b.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«weighted chart square»(k)")),
						vec_smooth.SmoothAdd.At(total, rectangle,
							b.TermAs[chartScalar]("«feature difference square»(ρ(k))"),
							b.TermAs[chartScalar]("λw:(num → real). Σ_{i<M.dim} «weighted chart square»(k, i, w)"))))
			}))
		a.Show(
			"sum the finite prefix of smooth terms",
			By(
				open,
				blocks,
				vec_smooth.SmoothSum.At(total, rectangle, N,
					a.TermAs[Fun2[Nat, Fun[Nat, Real], Real]](
						"λk:num. λw:(num → real). «chord term»(k, «first chart point»(w), «second chart point»(w))"))))
	})
}

func chordDistanceSmoothInCharts(
	ctx *Script,
	pairNeighborhood, openRectangle, smoothPrefix, chartCut *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀d e:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"chart_partition(M, ρ, c)",
			"compatible_chart(M, d)",
			"compatible_chart(M, e)",
		},
		Conclusion: "vec_smooth_on⟨2 * M.dim⟩(«chart rectangle», «chord in charts»)",
		Abbrev: Abbrev{
			{Name: "block rectangle", Text: "λn:num. λU V:set(num → real). " +
				"    {w:num → real | vec⟨2 * n⟩(w) ∧ «first block»(n, w) ∈ U ∧ «second block»(n, w) ∈ V}"},
			{Name: "first chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(d), snd(d), «first block»(M.dim, w))"},
			{Name: "second chart point", Text: "λw:(num → real). " +
				"    inverse_on(fst(e), snd(e), «second block»(M.dim, w))"},
			{Name: "chart rectangle", Text: "«block rectangle»(M.dim, " +
				"    image(snd(d), fst(d)), " +
				"    image(snd(e), fst(e)))"},
			{Name: "chord in charts", Text: "λw:(num → real). " +
				"    chord_distance⟨M.dim⟩(ρ, c, «first chart point»(w), «second chart point»(w))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		d, e *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		charts Fact,
	) {
		n := a.TermAs[Nat]("M.dim")
		total := a.TermAs[Nat]("2 * M.dim")
		global := a.TermAs[Set[Fun[Nat, Real]]]("«chart rectangle»")
		distance := a.TermAs[chartScalar]("«chord in charts»")
		topology := a.Have(
			"a chart partition lives on a smooth manifold topology",
			"is_topology(M.topology)",
			By(charts, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldTopology.At(M)))
		local := a.Have(
			"each chart pair has a neighborhood in which the chord distance is smooth",
			Statement{
				Binders:    "∀w:(num → real).",
				Hypotheses: []string{"w ∈ «chart rectangle»"},
				Conclusion: "∃W:set(num → real). w ∈ W ∧ vec_smooth_on⟨2 * M.dim⟩(W, «chord in charts»)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("w")
				inside := b.Assume()
				left := b.TermAs[Fun[Nat, Real]]("«first block»(M.dim, w)")
				right := b.TermAs[Fun[Nat, Real]]("«second block»(M.dim, w)")
				inImages := b.Have(
					"each block of w lies in its chart image",
					"vec⟨2 * M.dim⟩(w) ∧ "+
						"«first block»(M.dim, w) ∈ image(snd(d), fst(d)) ∧ "+
						"«second block»(M.dim, w) ∈ image(snd(e), fst(e))",
					BySets(inside))
				inManifold := b.Have(
					"inverting the two blocks gives manifold points",
					"«first chart point»(w) ∈ ⋃M.topology ∧ «second chart point»(w) ∈ ⋃M.topology",
					By(
						charts,
						inImages,
						smooth_manifold.CompatibleChartImage.At(M, d),
						smooth_manifold.CompatibleChartImage.At(M, e)))
				O, P, N, near := b.Obtain3As[Set[A], Set[A], Nat](
					"choose neighborhoods of the two points and a common chord cutoff",
					"∃O P:set(A). ∃N:num. "+
						"    O ∈ M.topology ∧ "+
						"    P ∈ M.topology ∧ "+
						"    «first chart point»(w) ∈ O ∧ "+
						"    «second chart point»(w) ∈ P ∧ "+
						"    (∀x y:A. x ∈ O ∧ y ∈ P ⇒ chord_distance⟨M.dim⟩(ρ, c, x, y) = Σ_{k<N} «chord term»(k, x, y))",
					Named("O", "P", "N"),
					By(
						charts,
						inManifold,
						At(pairNeighborhood, M, ρ, c,
							b.TermAs[A]("«first chart point»(w)"), b.TermAs[A]("«second chart point»(w)"))))
				U, leftImage := b.LetAs[Set[Fun[Nat, Real]]]("U", "image(snd(d), O ∩ fst(d))")
				V, rightImage := b.LetAs[Set[Fun[Nat, Real]]]("V", "image(snd(e), P ∩ fst(e))")
				leftCut := b.Have(
					"cut the first chart image to the neighborhood O",
					"«first block»(M.dim, w) ∈ U ∧ "+
						"U ∈ euclidean_topology(M.dim) ∧ "+
						"U ⊆ image(snd(d), fst(d)) ∧ "+
						"(∀y:(num → real). y ∈ U ⇒ inverse_on(fst(d), snd(d), y) ∈ O)",
					By(topology, near, charts, inImages, leftImage, At(chartCut, M, d, O, left)))
				rightCut := b.Have(
					"cut the second chart image to the neighborhood P",
					"«second block»(M.dim, w) ∈ V ∧ "+
						"V ∈ euclidean_topology(M.dim) ∧ "+
						"V ⊆ image(snd(e), fst(e)) ∧ "+
						"(∀y:(num → real). y ∈ V ⇒ inverse_on(fst(e), snd(e), y) ∈ P)",
					By(topology, near, charts, inImages, rightImage, At(chartCut, M, e, P, right)))
				W := b.TermAs[Set[Fun[Nat, Real]]]("«block rectangle»(M.dim, U, V)")
				wIn := b.Have(
					"the restricted block rectangle contains w",
					"w ∈ «block rectangle»(M.dim, U, V)",
					BySets(leftCut, rightCut, inImages))
				pairs := b.Have(
					"every point of the restricted rectangle inverts to a pair in O and P",
					Statement{
						Binders:    "∀u:(num → real).",
						Hypotheses: []string{"u ∈ «block rectangle»(M.dim, U, V)"},
						Conclusion: "«first chart point»(u) ∈ O ∧ «second chart point»(u) ∈ P",
					},
					BySets(leftCut, rightCut))
				agree := b.Have(
					"the chord distance equals the finite prefix throughout that rectangle",
					Statement{
						Binders:    "∀u:(num → real).",
						Hypotheses: []string{"u ∈ «block rectangle»(M.dim, U, V)"},
						Conclusion: "«chord in charts»(u) = " +
							"Σ_{k<N} «chord term»(k, «first chart point»(u), «second chart point»(u))",
					},
					By(pairs, near))
				smooth := b.Have(
					"the chosen finite prefix is smooth on the restricted rectangle",
					"vec_smooth_on⟨2 * M.dim⟩(«block rectangle»(M.dim, U, V), "+
						"    λu:(num → real). Σ_{k<N} «chord term»(k, «first chart point»(u), «second chart point»(u)))",
					By(leftCut, rightCut, charts, At(smoothPrefix, M, ρ, c, d, e, U, V, N)))
				b.Show(
					"use the restricted rectangle and transfer smoothness through pointwise agreement",
					Witness(W),
					By(
						agree,
						wIn,
						leftCut,
						rightCut,
						smooth,
						At(openRectangle, n, U, V),
						vec_smooth.SmoothCongruence.At(
							total,
							W,
							b.TermAs[chartScalar](
								"λu:(num → real). Σ_{k<N} «chord term»(k, «first chart point»(u), «second chart point»(u))"),
							distance)))
			}))
		a.Show(
			"smoothness is local on the chart rectangle",
			By(local, vec_smooth.SmoothLocal.At(total, global, distance)))
	})
}

func pairSquareContinuous(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀T:set(set(A)). ∀f:(A → real).",
		Hypotheses: []string{"is_topology(T)", "continuous_map(T, real_topology, f)"},
		Conclusion: "continuous_map(product_topology(T, T), " +
			"    real_topology, " +
			"    λp:prod(A, A). «pair square difference»(f, p))",
		Abbrev: Abbrev{
			{Name: "pair square difference", Text: "λf:(A → real). λp:prod(A, A). " +
				"    (f(fst(p)) - f(snd(p))) * (f(fst(p)) - f(snd(p)))"},
		},
	}, func(a *Argument, T *Expr[Set[Set[A]]], f *Arrow[A, Real], continuousFeature Fact) {
		P := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(T, T)")
		R := a.TermAs[Set[Set[Real]]]("real_topology")
		first := a.TermAs[Fun[Prod[A, A], A]]("λp:prod(A, A). fst(p)")
		second := a.TermAs[Fun[Prod[A, A], A]]("λp:prod(A, A). snd(p)")
		compose := functions.ComposeApply.Inst(
			TypeBinder.BindA[Prod[A, A]](), TypeBinder.BindB[A](), TypeBinder.BindC[Real]())
		pullbacks := a.Have(
			"composing f with either projection is continuous",
			"continuous_map(product_topology(T, T), real_topology, λp:prod(A, A). f(fst(p))) ∧ "+
				"continuous_map(product_topology(T, T), real_topology, λp:prod(A, A). f(snd(p)))",
			By(
				Normalized,
				continuousFeature,
				product_topology.FstContinuous.At(T, T),
				product_topology.SndContinuous.At(T, T),
				continuous.Compose.At(P, T, first, R, f),
				continuous.Compose.At(P, T, second, R, f),
				At(compose, f, first),
				At(compose, f, second)))
		diff := a.TermAs[Fun[Prod[A, A], Real]]("λp:prod(A, A). f(fst(p)) - f(snd(p))")
		a.Show(
			"subtract the pullbacks and multiply the continuous difference by itself",
			By(
				continuousFeature,
				pullbacks,
				product_topology.ProductTopology.At(T, T),
				real_valued.ContinuousRealSub.At(P, a.TermAs[Fun[Prod[A, A], Real]]("λp:prod(A, A). f(fst(p))"),
					a.TermAs[Fun[Prod[A, A], Real]]("λp:prod(A, A). f(snd(p))")),
				real_valued.ContinuousRealMul.At(P, diff, diff)))
	})
}

func chordSummandContinuous(ctx *Script, pairSquare *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀k:num.",
		Hypotheses: []string{"chart_partition(M, ρ, c)"},
		Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
			"    real_topology, " +
			"    λp:prod(A, A). «chord term»(k, fst(p), snd(p)))",
		Abbrev: Abbrev{
			{Name: "pair square difference", Text: "λf:(A → real). λp:prod(A, A). " +
				"    (f(fst(p)) - f(snd(p))) * (f(fst(p)) - f(snd(p)))"},
			{Name: "pair coordinate square", Text: "λi:num. " +
				"    «pair square difference»(λx:A. ρ(k, x) * snd(c(k), x, i))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		k *Expr[Nat],
		partition Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		P := a.TermAs[Set[Set[Prod[A, A]]]]("product_topology(M.topology, M.topology)")
		weight := a.TermAs[Fun[A, Real]]("ρ(k)")
		n := a.TermAs[Nat]("M.dim")
		manifold := a.Have(
			"the manifold topology is valid and the weight is smooth",
			"is_topology(M.topology) ∧ smooth_manifold_function(M, ρ(k))",
			By(partition, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldTopology.At(M)))
		weightSquare := a.Have(
			"the squared weight difference is jointly continuous",
			"continuous_map(product_topology(M.topology, M.topology), "+
				"    real_topology, "+
				"    «pair square difference»(ρ(k)))",
			By(manifold, smooth_manifold.FunctionContinuous.At(M, weight), At(pairSquare, T, weight)))
		coordinateSquares := a.Have(
			"each squared difference of weighted coordinates is jointly continuous",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < M.dim"},
				Conclusion: "continuous_map(product_topology(M.topology, M.topology), " +
					"    real_topology, " +
					"    «pair coordinate square»(i))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Assume()
				feature := b.TermAs[Fun[A, Real]]("λx:A. ρ(k, x) * snd(c(k), x, i)")
				b.Show(
					"apply the continuous square-difference result to the smooth feature",
					By(
						manifold,
						partition,
						At(WeightedChartCoordinateSmooth, M, ρ, c, k, i),
						smooth_manifold.FunctionContinuous.At(M, feature),
						At(pairSquare, T, feature)))
			}))
		a.Show(
			"sum the coordinate contributions and add the weight contribution",
			By(
				coordinateSquares,
				manifold,
				weightSquare,
				product_topology.ProductTopology.At(T, T),
				real_valued.ContinuousRealSum.At(
					P, a.TermAs[Fun2[Nat, Prod[A, A], Real]]("«pair coordinate square»"), n),
				real_valued.ContinuousRealAdd.At(
					P,
					a.TermAs[Fun[Prod[A, A], Real]]("«pair square difference»(ρ(k))"),
					a.TermAs[Fun[Prod[A, A], Real]]("λp:prod(A, A). Σ_{i<M.dim} «pair coordinate square»(i, p)"))))
	})
}

func positiveCompactSliceBound(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀T:set(set(A)). ∀F:(prod(A, A) → real). ∀K:set(A). ∀p:A.",
		Hypotheses: []string{
			"is_topology(T)", "compact_in(T, K)", "continuous_map(product_topology(T, T), real_topology, F)",
			"p ∈ ⋃T", "∀z:A. z ∈ K ⇒ &0 < F((p, z))",
		},
		Conclusion: "∃O:set(A). ∃δ:real. O ∈ T ∧ p ∈ O ∧ &0 < δ ∧ (∀q z:A. q ∈ O ∧ z ∈ K ⇒ δ ≤ F((q, z)))",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		F *Arrow[Prod[A, A], Real],
		K *Expr[Set[A]],
		p *Expr[A],
		slice Fact,
	) {
		a.Cases(a.Term("K = ∅"))
		a.When(
			"an empty slice has any positive lower bound",
			func(b *Argument, empty Fact) {
				one := b.Have(
					"one is positive",
					"&0 < &1",
					ByArith())
				b.Show(
					"use the entire open carrier and bound one",
					Witness(b.TermAs[Set[A]]("⋃T")),
					Witness(b.TermAs[Real]("&1")),
					BySets(empty, one, slice, topological_space.SpaceOpen.At(T)))
			})
		a.Otherwise(
			"on a nonempty compact slice take half the positive minimum",
			func(b *Argument, nonempty Fact) {
				P := b.TermAs[Set[Set[Prod[A, A]]]]("product_topology(T, T)")
				R := b.TermAs[Set[Set[Real]]]("real_topology")
				insertion := b.TermAs[Fun[A, Prod[A, A]]]("λz:A. (p, z)")
				f := b.TermAs[Fun[A, Real]]("λz:A. F((p, z))")
				continuousSlice := b.Have(
					"F with first point p fixed is continuous",
					"continuous_map(T, real_topology, λz:A. F((p, z)))",
					By(
						Normalized,
						slice,
						product_topology.SliceRightContinuous.At(T, T, p),
						continuous.Compose.At(T, P, insertion, R, F),
						At(
							functions.ComposeApply.Inst(
								TypeBinder.BindA[A](), TypeBinder.BindB[Prod[A, A]](), TypeBinder.BindC[Real]()),
							F,
							insertion)))
				_, minimum := b.ObtainAs[A](
					"choose a point attaining the minimum of F on the slice",
					"∃y:A. y ∈ K ∧ (∀z:A. z ∈ K ⇒ F((p, y)) ≤ F((p, z)))",
					Named("y"),
					By(slice, nonempty, continuousSlice, real_valued.ContinuousCompactMinimum.At(T, f, K)))
				bound := b.Have(
					"half the minimum is positive and strictly smaller than every value on the slice",
					"&0 < F((p, y)) / &2 ∧ (∀z:A. z ∈ K ⇒ F((p, y)) / &2 < F((p, z)))",
					ByArith(minimum, slice))
				W, definition := b.LetAs[Set[Prod[A, A]]]("W",
					"preimage_on(⋃product_topology(T, T), F, {v:real | F((p, y)) / &2 < v})")
				open := b.Have(
					"the strict superlevel set of F is open",
					"W ∈ product_topology(T, T)",
					By(
						slice,
						definition,
						real_topology.RayAboveOpen.At(b.TermAs[Real]("F((p, y)) / &2")),
						continuous.PreimageOpen.At(P, R, F, b.TermAs[Set[Real]]("{v:real | F((p, y)) / &2 < v}"))))
				carrier := b.Have(
					"the compact set lies in the carrier of T",
					"K ⊆ ⋃T",
					By(slice, compact.CompactInDef.At(T, K)))
				inW := b.Have(
					"the whole slice at p lies in the open superlevel set",
					"set_cross({p}, K) ⊆ W",
					Simp(Fwd(set_basic.SubsetDef)),
					Derive(func(d *Argument) {
						w := d.FixAs[Prod[A, A]]("w")
						inside := d.Assume()
						parts := d.Conjuncts(
							bound,
							"half the minimum is positive",
							"it strictly bounds the values on K")
						d.Show(
							"the first coordinate is p and the second is in K",
							BySets(
								parts[1].At(d.TermAs[A]("snd(w)")),
								definition,
								carrier,
								slice,
								inside,
								product_topology.ProductSpace.At(T, T),
								set_product.InCrossProjections.At(d.TermAs[Set[A]]("{p}"), K, w),
								set_product.InCrossProjections.At(d.TermAs[Set[A]]("⋃T"), d.TermAs[Set[A]]("⋃T"), w),
								pairs.PairEta.At(w)))
					}))
				O, tube := b.ObtainAs[Set[A]](
					"fit an open tube around the compact slice",
					"∃O:set(A). O ∈ T ∧ p ∈ O ∧ set_cross(O, K) ⊆ W",
					By(open, inW, slice, product_topology.TubeLemma.At(T, T, K, W, p)))
				values := b.Have(
					"the whole tube has F strictly above half the minimum",
					"∀q z:A. q ∈ O ∧ z ∈ K ⇒ F((p, y)) / &2 < F((q, z))",
					BySets(tube, definition, At(set_product.InCross, O, K)))
				b.Show(
					"take the first-factor neighborhood of the tube and the chosen bound",
					Witness(O),
					Witness(b.TermAs[Real]("F((p, y)) / &2")),
					ByArith(values, bound, tube))
			})
	})
}

func chordDistanceBoundOutside(
	ctx *Script,
	summands, summandBound, activeTerm, continuousTerm, compactSlice *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀ρ:(num → A → real). " +
			"∀c:(num → prod(set(A), A → num → real)). " +
			"∀p:A. " +
			"∀V:set(A).",
		Hypotheses: []string{"chart_partition(M, ρ, c)", "V ∈ M.topology", "p ∈ V"},
		Conclusion: "∃O:set(A). ∃δ:real. " +
			"    O ∈ M.topology ∧ " +
			"    p ∈ O ∧ " +
			"    O ⊆ V ∧ " +
			"    &0 < δ ∧ " +
			"    (∀q z:A. q ∈ O ∧ z ∈ ⋃M.topology ∧ z ∉ V ⇒ δ ≤ chord_distance⟨M.dim⟩(ρ, c, q, z))",
		Abbrev: Abbrev{
			{Name: "weight support", Text: "function_support(M.topology, &0, ρ(k))"},
			{Name: "support outside V", Text: "«weight support» ∩ (⋃M.topology ∖ V)"},
			{Name: "weight neighborhood", Text: "preimage_on(⋃M.topology, ρ(k), {u:real | ρ(k, p) / &2 < u})"},
			{Name: "coordinate difference square", Text: "λq z:A. λi:num. " +
				"    (ρ(k, q) * snd(c(k), q, i) - ρ(k, z) * snd(c(k), z, i)) * " +
				"    (ρ(k, q) * snd(c(k), q, i) - ρ(k, z) * snd(c(k), z, i))"},
		},
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]],
		p *Expr[A],
		V *Expr[Set[A]],
		neighborhood Fact,
	) {
		T := a.TermAs[Set[Set[A]]]("M.topology")
		inManifold := a.Have(
			"the point of V lies in the manifold carrier",
			"p ∈ ⋃M.topology",
			BySets(neighborhood))
		k, positive := a.ObtainAs[Nat](
			"choose a positive weight at p",
			"∃k:num. &0 < ρ(k, p)",
			By(Normalized, neighborhood, inManifold, At(ChartPartitionPositiveWeight, M, ρ, c, p)))
		weight := a.TermAs[Fun[A, Real]]("ρ(k)")
		support := a.TermAs[Set[A]]("«weight support»")
		K := a.TermAs[Set[A]]("«support outside V»")
		half := a.TermAs[Real]("ρ(k, p) / &2")
		halfSquare := a.TermAs[Real]("ρ(k, p) / &2 * (ρ(k, p) / &2)")
		close := a.TermAs[Set[A]]("«weight neighborhood»")
		manifold := a.Have(
			"the smooth partition weight has compact support",
			"is_topology(M.topology) ∧ "+
				"compact_in(M.topology, «weight support») ∧ "+
				"smooth_manifold_function(M, ρ(k))",
			By(neighborhood, ChartPartitionDef.At(M, ρ, c), smooth_manifold.SmoothManifoldTopology.At(M)))
		compactOutside := a.Have(
			"cutting the compact support by the closed complement of V preserves compactness",
			"compact_in(M.topology, «support outside V»)",
			By(
				manifold,
				neighborhood,
				topological_space.OpenClosedComplement.At(T, V),
				compact.CompactInterClosed.At(T, support, a.TermAs[Set[A]]("⋃M.topology ∖ V"))))
		strict := a.Have(
			"the active term based at p is positive throughout the support outside V",
			"∀z:A. z ∈ «support outside V» ⇒ &0 < «chord term»(k, p, z)",
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				inside := b.Assume()
				distinct := b.Have(
					"a point in this set lies in the manifold and differs from p",
					"z ∈ ⋃M.topology ∧ z ≠ p",
					BySets(inside, neighborhood))
				nonzero := b.Have(
					"the positive weight makes this chord summand nonzero",
					"«chord term»(k, p, z) ≠ &0",
					By(positive, inManifold, distinct, neighborhood, At(activeTerm, M, ρ, c, p, z, k)))
				b.Show(
					"the nonzero summand is nonnegative",
					ByArith(nonzero, At(summands, M, ρ, c, p, z, k)))
			}))
		B, ε, tube := a.Obtain2As[Set[A], Real](
			"choose a tube with a positive bound over the compact support outside V",
			"∃B:set(A). ∃ε:real. "+
				"    B ∈ M.topology ∧ "+
				"    p ∈ B ∧ "+
				"    &0 < ε ∧ "+
				"    (∀q z:A. q ∈ B ∧ z ∈ «support outside V» ⇒ ε ≤ «chord term»(k, q, z))",
			By(
				strict,
				compactOutside,
				inManifold,
				manifold,
				neighborhood,
				At(continuousTerm, M, ρ, c, k),
				At(
					compactSlice,
					T,
					a.TermAs[Fun[Prod[A, A], Real]]("λx:prod(A, A). «chord term»(k, fst(x), snd(x))"),
					K,
					p),
				pairs.Fst.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
				pairs.Snd.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]())))
		closeOpen := a.Have(
			"the weight is above half its value at p on an open set",
			"«weight neighborhood» ∈ M.topology",
			By(
				manifold,
				smooth_manifold.FunctionContinuous.At(M, weight),
				real_topology.RayAboveOpen.At(half),
				continuous.PreimageOpen.At(T, a.TermAs[Set[Set[Real]]]("real_topology"), weight,
					a.TermAs[Set[Real]]("{r:real | ρ(k, p) / &2 < r}"))))
		halfBounds := a.Have(
			"half the value at p lies strictly between zero and the value at p",
			"&0 < ρ(k, p) / &2 ∧ ρ(k, p) / &2 < ρ(k, p)",
			ByArith(positive))
		pClose := a.Have(
			"p belongs to the weight neighborhood",
			"p ∈ «weight neighborhood»",
			BySets(inManifold, halfBounds))
		O := a.TermAs[Set[A]]("B ∩ «weight neighborhood» ∩ V")
		δ := a.TermAs[Real]("min(ε, ρ(k, p) / &2 * (ρ(k, p) / &2))")
		open := a.Have(
			"intersect the compact-slice tube, the weight neighborhood, and V",
			"B ∩ «weight neighborhood» ∩ V ∈ M.topology ∧ "+
				"p ∈ B ∩ «weight neighborhood» ∩ V ∧ "+
				"B ∩ «weight neighborhood» ∩ V ⊆ V",
			BySets(
				pClose,
				closeOpen,
				manifold,
				tube,
				neighborhood,
				topological_space.InterOpen.At(T, B, close),
				topological_space.InterOpen.At(T, a.TermAs[Set[A]]("B ∩ «weight neighborhood»"), V)))
		minimum := a.Have(
			"the smaller of the two positive bounds is positive and below both",
			"&0 < min(ε, ρ(k, p) / &2 * (ρ(k, p) / &2)) ∧ "+
				"min(ε, ρ(k, p) / &2 * (ρ(k, p) / &2)) ≤ ε ∧ "+
				"min(ε, ρ(k, p) / &2 * (ρ(k, p) / &2)) ≤ ρ(k, p) / &2 * (ρ(k, p) / &2)",
			ByArith(
				halfBounds,
				tube,
				real_order_ring.MulPos.At(half, half),
				real_sup_inf.LessThanMin.At(ε, halfSquare, a.TermAs[Real]("&0")),
				real_sup_inf.MinLowerBound.At(ε, halfSquare)))
		uniform := a.Have(
			"the smaller bound works for every q in the intersection and every z outside V",
			Statement{
				Binders:    "∀q z:A.",
				Hypotheses: []string{"q ∈ B ∩ «weight neighborhood» ∩ V", "z ∈ ⋃M.topology", "z ∉ V"},
				Conclusion: "min(ε, ρ(k, p) / &2 * (ρ(k, p) / &2)) ≤ chord_distance⟨M.dim⟩(ρ, c, q, z)",
			},
			Derive(func(b *Argument) {
				q := b.FixAs[A]("q")
				z := b.FixAs[A]("z")
				outside := b.Assume()
				qNear := b.Have(
					"q lies in the tube and its weight exceeds half the value at p",
					"q ∈ B ∧ q ∈ ⋃M.topology ∧ ρ(k, p) / &2 < ρ(k, q)",
					BySets(outside))
				compare := b.Have(
					"the distance bounds the chosen summand from above",
					"«chord term»(k, q, z) ≤ chord_distance⟨M.dim⟩(ρ, c, q, z)",
					By(qNear, outside, neighborhood, At(summandBound, M, ρ, c, q, z, k)))
				b.Cases(b.Term("z ∈ «weight support»"))
				b.When(
					"inside the compact support apply the bound on the tube",
					func(d *Argument, inSupport Fact) {
						inK := d.Have(
							"z lies in the part of the compact support outside V",
							"z ∈ «support outside V»",
							BySets(inSupport, outside))
						d.Show(
							"the chosen bound is at most the tube bound",
							ByArith(inK, qNear, tube, minimum, compare))
					})
				b.Otherwise(
					"outside the support the weight difference alone gives the bound",
					func(d *Argument, offSupport Fact) {
						zWeight := d.Have(
							"the weight at z vanishes outside its support",
							"ρ(k, z) = &0",
							By(offSupport, outside, function_support.SupportOutside.At(T, d.TermAs[Real]("&0"), weight, z)))
						coordinatePart := d.Have(
							"the sum of squares of coordinate differences is nonnegative",
							"&0 ≤ Σ_{i<M.dim} «coordinate difference square»(q, z, i)",
							By(
								real_sum.Nonneg.At(d.TermAs[Set[Nat]]("{i:num | i < M.dim}"),
									d.TermAs[Fun[Nat, Real]]("«coordinate difference square»(q, z)")),
								real_order_ring.SquareNonneg))
						qWeight := d.TermAs[Real]("ρ(k, q)")
						d.Show(
							"the square of the weight difference bounds the square of half the value at p",
							ByArith(
								zWeight,
								coordinatePart,
								compare,
								halfBounds,
								minimum,
								qNear,
								real_order_ring.LessEqMul2.At(half, qWeight, half, qWeight)))
					})
			}))
		a.Show(
			"take the common neighborhood inside V and the smaller lower bound",
			Witness(O),
			Witness(δ),
			By(uniform, minimum, open))
	})
}

func buildPartitionChordDistance(ctx *Script, headline string) *GoalStackNode {
	pairNeighborhood := chordPairNeighborhood(ctx)
	summands := chordSummandNonnegative(ctx)
	finiteBound := finiteChordSummandBound(ctx, summands)
	cutoff := pointPairCutoff(ctx)
	summandBound := chordSummandBound(ctx, cutoff, finiteBound)
	activeTerm := activeChordTermSeparates(ctx, summands)
	separation := chordDistanceSeparates(ctx, summands, summandBound, activeTerm)

	preimageOpen := blockPreimageOpen(ctx)
	firstAtZero := firstBlockAtZero(ctx)
	openRectangle := blockRectangleOpen(ctx, preimageOpen, firstAtZero)
	smoothSquare := squareDifferenceInCharts(ctx, openRectangle, firstAtZero)
	smoothPrefix := chordPrefixSmoothInCharts(ctx, openRectangle, smoothSquare)
	chartCut := chartCutImage(ctx)
	chartSmoothness := chordDistanceSmoothInCharts(
		ctx, pairNeighborhood, openRectangle, smoothPrefix, chartCut)

	pairSquare := pairSquareContinuous(ctx)
	continuousTerm := chordSummandContinuous(ctx, pairSquare)
	compactSlice := positiveCompactSliceBound(ctx)
	outsideBound := chordDistanceBoundOutside(
		ctx, summands, summandBound, activeTerm, continuousTerm, compactSlice)

	return ctx.Theorem(headline, func(a *Argument, M *Expr[ManifoldOps[A]], ρ *Arrow2[Nat, A, Real],
		c *Arrow[Nat, Prod[Set[A], Fun2[A, Nat, Real]]], partition Fact) {
		a.Show(
			"the local finite chord sums give the distance and its chart properties",
			SplitConjAll(
				Case(
					"local finite support computes the distance near a pair",
					Cite(pairNeighborhood)),
				Case(
					"the squared differences separate distinct points",
					Cite(separation)),
				Case(
					"finite sums of smooth squared differences give chart smoothness",
					Cite(chartSmoothness)),
				Case(
					"one active term supplies a positive bound off a neighborhood",
					Cite(outsideBound)),
				Case(
					"the diagonal Hessian is positive definite",
					By(partition, At(ChordDistanceDiagonalHessian, M, ρ, c)))))
	})
}
