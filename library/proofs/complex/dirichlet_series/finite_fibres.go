package dirichlet_series

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_cpow"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_series"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/complex/unordered_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// DirichletSumsByFiniteFibres — for an index map N, positive on J with finite fibres (the norm of
// an ideal, for instance), the terms N(j)^(-s) over J have as unordered sum the Dirichlet sum v of
// the fibre sizes, when that series also converges at re(s): grouped by fibre, the sums over the
// cutoffs 1 ≤ N(j) ≤ k + 1 are its partial sums, and the series at re(s) bounds what a finite set
// adds beyond a cutoff.
var DirichletSumsByFiniteFibres = dirichletSumsByFiniteFibresThm{family.Add(registry.ProofEntry{
	Name: "DirichletSumsByFiniteFibres",
	Key:  "prop_62ed9f2ebf450d03",
	Build: family.Sections(Statement{
		Binders: "∀J:set(A). ∀N:(A → num). ∀s v r:complex.",
		Hypotheses: []string{
			"∀j:A. j ∈ J ⇒ 0 < N(j)",
			"∀n:num. finite(«fibre»(n))",
			"dirichlet_sums(«multiplicity», s, v)",
			"dirichlet_sums(«multiplicity», &re(s), r)",
		},
		Conclusion: "unordered_complex_sums(J, λj:A. complex_cpow(&N(j), -s), v)",
		Abbrev: Abbrev{
			{Name: "band", Text: "λT:set(num). {j:A | j ∈ J ∧ N(j) ∈ T}"},
			{Name: "fibre", Text: "λn:num. {j:A | j ∈ J ∧ N(j) = n}"},
			{Name: "multiplicity", Text: "λn:num. complex_of_real(&card(«fibre»(n)))"},
			{Name: "cutoffs", Text: "λk:num. «band»(1 .. k + 1)"},
			{Name: "cutoffSums", Text: "λs:complex. λk:num. Σ_{j∈«cutoffs»(k)} complex_cpow(&N(j), -s)"},
			{Name: "dirichletTerms", Text: "λs:complex. λn:num. " +
				"    «multiplicity»(n + 1) * complex_cpow(&(n + 1), -s)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		ring := complex_field.CommRing
		addition := comm_ring.MonoidalAdd.Read(ring)
		monoid := comm_ring.AddMonoid.Read(ring)
		monoidOn := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
		moduleOn := module.RegularModuleOn.Read(complex_field.CommRingOn)

		finiteBand := ctx.Lemma(Statement{
			Binders:    "∀J:set(A). ∀N:(A → num). ∀T:set(num).",
			Hypotheses: []string{"finite(T)", "∀n:num. n ∈ T ⇒ finite(«fibre»(n))"},
			Conclusion: "finite(«band»(T))",
		}, func(a *Argument, J *Expr[Set[A]], N *Arrow[A, Nat], T *Expr[Set[Nat]], finiteT, fibres Fact) {
			union := a.Have(
				"the band is the union of its fibres",
				"«band»(T) = ⋃image(«fibre», T)",
				BySets())
			finiteMembers := a.Have(
				"each member of the union is a finite fibre",
				"∀U:set(A). U ∈ image(«fibre», T) ⇒ finite(U)",
				Derive(func(b *Argument) {
					U := b.FixAs[Set[A]]("U")
					inImage := b.Assume()
					b.Show(
						"read the fibre index from image membership",
						By(fibres, inImage, set_basic.InImage.At(b.TermAs[Fun[Nat, Set[A]]]("«fibre»"), T, U)))
				}))
			image := a.Have(
				"finitely many fibres are indexed by the band",
				"finite(image(«fibre», T))",
				By(finiteT, finite_set.FiniteImage.At(a.TermAs[Fun[Nat, Set[A]]]("«fibre»"), T)))
			a.Show(
				"a finite union of finite fibres is finite",
				By(
					image,
					finiteMembers,
					union,
					finite_set.FiniteUnions.At(a.TermAs[Set[Set[A]]]("image(«fibre», T)"))))
		})
		constantSum := ctx.Lemma(Statement{
			Binders:    "∀U:set(A). ∀z:complex.",
			Hypotheses: []string{"finite(U)"},
			Conclusion: "module_sum(complex_add, &0, U, λj:A. z) = &card(U) * z",
		}, func(a *Argument, U *Expr[Set[A]], z *Expr[Complex], finiteU Fact) {
			a.Show(
				"the additive power of one is the complex numeral",
				By(
					finiteU,
					At(module.ModuleSumConstant.Read(moduleOn), U, z),
					complex_field.AddPowOne.At(a.TermAs[Nat]("card(U)")),
					set_basic.InUniv))
		})
		bandSum := ctx.Lemma(Statement{
			Binders:    "∀J:set(A). ∀N:(A → num). ∀T:set(num). ∀f:(num → complex).",
			Hypotheses: []string{"finite(T)", "∀n:num. n ∈ T ⇒ finite(«fibre»(n))"},
			Conclusion: "module_sum(complex_add, &0, «band»(T), λj:A. f(N(j))) = " +
				"Σ_{n∈T} «multiplicity»(n) * f(n)",
			Abbrev: Abbrev{
				{Name: "fibreTotals", Text: "λn:num. " +
					"    module_sum(complex_add, &0, {j:A | j ∈ «band»(T) ∧ N(j) = n}, λj:A. f(N(j)))"},
			},
		}, func(
			a *Argument,
			J *Expr[Set[A]],
			N *Arrow[A, Nat],
			T *Expr[Set[Nat]],
			f *Arrow[Nat, Complex],
			finiteT, fibres Fact,
		) {
			band := a.TermAs[Set[A]]("«band»(T)")
			summand := a.TermAs[Fun[A, Complex]]("λj:A. f(N(j))")
			finiteDomain := a.Have(
				"the band is finite",
				"finite(«band»(T))",
				By(finiteT, fibres, At(finiteBand, J, N, T)))
			imageIn := a.Have(
				"N maps the band into T",
				"image(N, «band»(T)) ⊆ T",
				BySets())
			partition := a.Have(
				"partition the band into its fibres",
				"module_sum(complex_add, &0, «band»(T), λj:A. f(N(j))) = "+
					"module_sum(complex_add, &0, T, «fibreTotals»)",
				By(
					finiteDomain,
					finiteT,
					imageIn,
					At(finite_sum.ModuleSumFibres.Read(monoidOn), band, T, N, summand),
					set_basic.InUniv))
			totals := a.Have(
				"each fibre contributes its multiplicity times its common value",
				"∀n:num. n ∈ T ⇒ «fibreTotals»(n) = «multiplicity»(n) * f(n)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					inT := b.Assume()
					fullFibre := b.Have(
						"the band contains the full fibre at this index",
						"{j:A | j ∈ «band»(T) ∧ N(j) = n} = «fibre»(n)",
						BySets(inT))
					constant := b.Have(
						"the summand has one value on the fibre",
						"module_sum(complex_add, &0, «fibre»(n), λj:A. f(N(j))) = "+
							"module_sum(complex_add, &0, «fibre»(n), λj:A. f(n))",
						BySets(finite_sum.ModuleSumCongruence))
					b.Show(
						"sum the constant on the full fibre",
						By(
							constant,
							fullFibre,
							inT,
							fibres.At(n),
							At(constantSum,
								b.TermAs[Set[A]]("«fibre»(n)"), f.Apply(n))))
				}))
			weighted := a.Have(
				"replace the fibre totals by the weighted values",
				"module_sum(complex_add, &0, T, «fibreTotals») = "+
					"module_sum(complex_add, &0, T, λn:num. «multiplicity»(n) * f(n))",
				By(totals, finite_sum.ModuleSumCongruence))
			a.Show(
				"read the resulting finite sum over T",
				By(
					partition,
					weighted,
					finiteT,
					At(finite_sum.ModuleSumIteratedOp.Read(monoid),
						T, a.TermAs[Fun[Nat, Complex]]("λn:num. «multiplicity»(n) * f(n)"))))
		})
		sumDiff := ctx.Lemma(Statement{
			Binders:    "∀U F:set(A). ∀f:(A → complex).",
			Hypotheses: []string{"finite(U)", "F ⊆ U"},
			Conclusion: "Σ_{j∈U} f(j) - (Σ_{j∈F} f(j)) = Σ_{j∈U ∖ F} f(j)",
		}, func(a *Argument, U, F *Expr[Set[A]], f *Arrow[A, Complex], finiteU, included Fact) {
			a.Show(
				"subtract the sum over the smaller set",
				ByArith(finiteU, included, At(monoidal.Diff.Read(addition), U, F, f)))
		})
		majorizedTail := ctx.Lemma(Statement{
			Binders:    "∀F G H:set(A). ∀f g:(A → complex).",
			Hypotheses: []string{"finite(H)", "F ⊆ G", "G ⊆ H", "∀j:A. j ∈ H ∖ F ⇒ |f(j)| ≤ re(g(j))"},
			Conclusion: "|Σ_{j∈G} f(j) - Σ_{j∈F} f(j)| ≤ |Σ_{j∈H} g(j) - Σ_{j∈F} g(j)|",
		}, func(
			a *Argument,
			F, G, H *Expr[Set[A]],
			f, g *Arrow[A, Complex],
			finiteH, fInsideG, gInsideH, dominates Fact,
		) {
			sets := a.Have(
				"the intermediate set and both remainders are finite and nested",
				"finite(G) ∧ finite(G ∖ F) ∧ finite(H ∖ F) ∧ F ⊆ H ∧ G ∖ F ⊆ H ∖ F",
				BySets(finiteH, fInsideG, gInsideH, finite_set.FiniteSubset))
			parts := a.Conjuncts(
				sets,
				"G is finite",
				"G ∖ F is finite",
				"H ∖ F is finite",
				"F lies in H",
				"G ∖ F lies in H ∖ F")
			small := a.TermAs[Set[A]]("G ∖ F")
			large := a.TermAs[Set[A]]("H ∖ F")
			absF := a.TermAs[Fun[A, Real]]("λj:A. |f(j)|")
			reG := a.TermAs[Fun[A, Real]]("λj:A. re(g(j))")
			smallTail := a.Have(
				"the triangle inequality bounds the smaller remainder",
				"|Σ_{j∈G} f(j) - Σ_{j∈F} f(j)| ≤ Σ_{j∈G ∖ F} |f(j)|",
				By(parts[0], parts[1], fInsideG, At(sumDiff, G, F, f), complex_series.AbsSumLessEq.At(small, f)))
			largeTail := a.Have(
				"enlarge the remainder for the nonnegative modulus sum",
				"Σ_{j∈G ∖ F} |f(j)| ≤ Σ_{j∈H ∖ F} |f(j)|",
				By(parts[2], parts[4], real_sum.Subset.At(small, large, absF), complex_abs.AbsNonneg))
			majorant := a.Have(
				"sum the pointwise majorant on the larger remainder",
				"Σ_{j∈H ∖ F} |f(j)| ≤ Σ_{j∈H ∖ F} re(g(j))",
				By(parts[2], dominates, real_sum.Monotone.At(large, absF, reG)))
			toModulus := a.Have(
				"the majorizing sum is bounded by the modulus of the larger difference",
				"Σ_{j∈H ∖ F} re(g(j)) ≤ |Σ_{j∈H} g(j) - Σ_{j∈F} g(j)|",
				Derive(func(b *Argument) {
					part := b.Have(
						"take the real part of the larger difference",
						"Σ_{j∈H ∖ F} re(g(j)) = re(Σ_{j∈H} g(j) - Σ_{j∈F} g(j))",
						By(finiteH, parts[2], parts[3], At(sumDiff, H, F, g), complex_series.SumParts.At(large, g)))
					b.Show(
						"the real part is at most the modulus",
						ByArith(part, complex_abs.ReLessEqAbs.At(b.TermAs[Complex]("(Σ_{j∈H} g(j)) - (Σ_{j∈F} g(j))"))))
				}))
			a.Show(
				"combine the finite remainder bounds",
				ByArith(smallTail, largeTail, majorant, toModulus))
		})
		cofinalSum := ctx.Lemma(Statement{
			Binders: "∀J:set(A). ∀E:(num → set(A)). ∀f g:(A → complex). ∀v r:complex.",
			Hypotheses: []string{
				"∀n:num. finite(E(n)) ∧ E(n) ⊆ J",
				"∀G:set(A). finite(G) ∧ G ⊆ J ⇒ ∃m:num. ∀n:num. m ≤ n ⇒ G ⊆ E(n)",
				"∀j:A. j ∈ J ⇒ |f(j)| ≤ re(g(j))",
				"«fPartials» ⟶ v",
				"«gPartials» ⟶ r",
			},
			Conclusion: "unordered_complex_sums(J, f, v)",
			Abbrev: Abbrev{
				{Name: "fPartials", Text: "λn:num. Σ_{j∈E(n)} f(j)"},
				{Name: "gPartials", Text: "λn:num. Σ_{j∈E(n)} g(j)"},
			},
		}, func(
			a *Argument,
			J *Expr[Set[A]],
			E *Arrow2[Nat, A, Bool],
			f, g *Arrow[A, Complex],
			v, r *Expr[Complex],
			cutoffFacts, cofinal, dominates, fLimit, gLimit Fact,
		) {
			a.Do(Unfold(unordered_sum.SumsDef))
			a.FixAs[Real]("ε")
			positive := a.Assume()
			fNear := a.Unfolded(fLimit, complex_topology.ComplexConvergesToDef)
			gNear := a.Unfolded(gLimit, complex_topology.ComplexConvergesToDef)
			third := a.TermAs[Real]("ε / &3")
			smallPositive := a.Have(
				"allocate one third of the error",
				"&0 < ε / &3",
				ByArith(positive))
			_, fClose := a.ObtainAs[Nat](
				"choose a cutoff for the original sum",
				"∃p:num. ∀n:num. p ≤ n ⇒ |«fPartials»(n) - v| < ε / &3",
				By(smallPositive, fNear.At(third)),
				Named("p"))
			_, gClose := a.ObtainAs[Nat](
				"choose a cutoff for the majorant sum",
				"∃q:num. ∀n:num. q ≤ n ⇒ |«gPartials»(n) - r| < ε / &3",
				By(smallPositive, gNear.At(third)),
				Named("q"))
			baseIndex := a.TermAs[Nat]("p + q")
			a.Take(a.TermAs[Set[A]]("E(p + q)"))
			a.Do(SplitConj(
				Case(
					"the common cutoff is a finite subset of the domain",
					By(cutoffFacts.At(baseIndex))),
				Case(
					"every finite superset of the cutoff approximates the limit",
					Derive(func(b *Argument) {
						G := b.FixAs[Set[A]]("G")
						facts := b.Conjuncts(
							b.Assume(),
							"the intermediate set is finite",
							"the intermediate set contains the common cutoff",
							"the intermediate set lies in the domain")
						_, eventually := b.ObtainAs[Nat](
							"choose a cutoff that eventually contains the intermediate set",
							"∃m:num. ∀n:num. m ≤ n ⇒ G ⊆ E(n)",
							By(facts[0], facts[2], cofinal.At(G)),
							Named("m"))
						largeIndex := b.TermAs[Nat]("p + q + m")
						contained := b.Have(
							"the larger cutoff contains the intermediate set",
							"G ⊆ E(p + q + m)",
							ByArith(eventually.At(largeIndex)))
						tailDomination := b.Have(
							"the majorant controls the larger remainder pointwise",
							"∀j:A. j ∈ E(p + q + m) ∖ E(p + q) ⇒ |f(j)| ≤ re(g(j))",
							BySets(cutoffFacts.At(largeIndex), dominates))
						tail := b.Have(
							"control the intermediate remainder by the larger majorant remainder",
							"|Σ_{j∈G} f(j) - «fPartials»(p + q)| ≤ |«gPartials»(p + q + m) - «gPartials»(p + q)|",
							By(
								cutoffFacts.At(largeIndex),
								facts[1],
								contained,
								tailDomination,
								At(majorizedTail,
									b.TermAs[Set[A]]("E(p + q)"), G, b.TermAs[Set[A]]("E(p + q + m)"), f, g)))
						majorantGap := b.Have(
							"both majorant cutoffs are close to their common limit",
							"|«gPartials»(p + q + m) - «gPartials»(p + q)| < ε / &3 + ε / &3",
							ByArith(
								gClose.At(largeIndex),
								gClose.At(baseIndex),
								complex_abs.AbsSubTriangle.At(b.TermAs[Complex]("«gPartials»(p + q + m)"),
									r, b.TermAs[Complex]("«gPartials»(p + q)")),
								complex_abs.AbsSubComm.At(r, b.TermAs[Complex]("«gPartials»(p + q)"))))
						near := b.Have(
							"the intermediate sum approximates the original limit",
							"|Σ_{j∈G} f(j) - v| < ε",
							ByArith(
								tail,
								majorantGap,
								fClose.At(baseIndex),
								complex_abs.AbsSubTriangle.At(b.TermAs[Complex]("Σ_{j∈G} f(j)"),
									b.TermAs[Complex]("«fPartials»(p + q)"), v)))
						b.Show(
							"read the intermediate sum as a finite module sum",
							By(Normalized, facts[0], near, At(finite_sum.ModuleSumIteratedOp.Read(monoid), G, f)))
					})),
			))
		})
		partialLimit := ctx.Lemma(Statement{
			Binders:    "∀J:set(A). ∀N:(A → num). ∀s v:complex.",
			Hypotheses: []string{"∀n:num. finite(«fibre»(n))", "dirichlet_sums(«multiplicity», s, v)"},
			Conclusion: "«cutoffSums»(s) ⟶ v",
		}, func(a *Argument, J *Expr[Set[A]], N *Arrow[A, Nat], s, v *Expr[Complex], fibres, sums Fact) {
			series := a.Unfolded(sums, DirichletSumsDef)
			partialSums := a.Have(
				"the ordinary Dirichlet partial sums converge",
				"(λk:num. Σ_{n∈0 .. k} «dirichletTerms»(s, n)) ⟶ v",
				By(series, complex_series.SumsIffPartialSums))
			same := a.Have(
				"the cutoff sums are the partial sums of the series",
				"«cutoffSums»(s) = (λk:num. Σ_{n∈0 .. k} «dirichletTerms»(s, n))",
				Funext(),
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]("k")
					last := b.TermAs[Nat]("k + 1")
					one := b.TermAs[Nat]("1")
					band := b.TermAs[Set[Nat]]("1 .. k + 1")
					weight := b.TermAs[Fun[Nat, Complex]]("λn:num. complex_cpow(&n, -s)")
					finite := b.Have(
						"the cutoff is finite",
						"finite(«cutoffs»(k))",
						By(fibres, num_segment.Finite.At(one, last), At(finiteBand, J, N, band)))
					grouped := b.Have(
						"group the cutoff terms by their index",
						"«cutoffSums»(s, k) = Σ_{n∈1 .. k + 1} «multiplicity»(n) * complex_cpow(&n, -s)",
						By(
							fibres,
							finite,
							num_segment.Finite.At(one, last),
							At(bandSum, J, N, band, weight),
							At(finite_sum.ModuleSumIteratedOp.Read(monoid), b.TermAs[Set[A]]("«cutoffs»(k)"),
								b.TermAs[Fun[A, Complex]]("λj:A. complex_cpow(&N(j), -s)"))))
					b.Show(
						"shift the indices 1 .. k + 1 to the terms 0 .. k of the series",
						ByArith(
							grouped,
							At(monoidal.Shift.Read(addition), b.TermAs[Nat]("0"), k, one,
								b.TermAs[Fun[Nat, Complex]]("λn:num. «multiplicity»(n) * complex_cpow(&n, -s)"))))
				}))
			a.Show(
				"transfer convergence to the cutoff sums",
				By(same, partialSums))
		})
		return ctx.Lemma(headline,
			func(
				a *Argument,
				J *Expr[Set[A]],
				N *Arrow[A, Nat],
				s, v, r *Expr[Complex],
				positive, fibres, sums, realSums Fact,
			) {
				cutoffFacts := a.Have(
					"the cutoffs are finite subsets of the domain",
					"∀k:num. finite(«cutoffs»(k)) ∧ «cutoffs»(k) ⊆ J",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("k")
						b.Do(SplitConj(
							Case(
								"the cutoff is a finite union of finite fibres",
								By(
									fibres,
									num_segment.Finite.At(b.TermAs[Nat]("1"), b.TermAs[Nat]("k + 1")),
									At(finiteBand,
										J, N, b.TermAs[Set[Nat]]("1 .. k + 1")))),
							Case(
								"each object in the cutoff belongs to the domain",
								BySets()),
						))
					}))
				cofinal := a.Have(
					"each finite subset is eventually contained in the cutoffs",
					"∀G:set(A). finite(G) ∧ G ⊆ J ⇒ ∃m:num. ∀n:num. m ≤ n ⇒ G ⊆ «cutoffs»(n)",
					Derive(func(b *Argument) {
						G := b.FixAs[Set[A]]("G")
						facts := b.Conjuncts(
							b.Assume(),
							"the subset is finite",
							"the subset lies in the domain")
						m, indexBound := b.ObtainAs[Nat](
							"bound the finite image of G under N",
							"∃m:num. image(N, G) ⊆ 0 .. m",
							By(
								facts[0],
								finite_set.FiniteImage.At(N, G),
								num_segment.FiniteIffBounded.At(b.TermAs[Set[Nat]]("image(N, G)"))),
							Named("m"))
						b.Take(m)
						b.FixAs[Nat]("n")
						after := b.Assume()
						b.Do(Simp(Fwd(set_basic.SubsetDef)))
						x := b.FixAs[A]("x")
						inG := b.Assume()
						bounded := b.Have(
							"the index of an element of G is bounded",
							"N(x) ≤ m",
							BySets(inG, indexBound))
						inJ := b.Have(
							"the element belongs to the domain",
							"x ∈ J",
							BySets(inG, facts[1]))
						inBand := b.Have(
							"the positive index lies within the larger cutoff",
							"N(x) ∈ 1 .. n + 1",
							Simp(Fwd(num_segment.IntervalDef)),
							Derive(func(c *Argument) {
								rangeFacts := c.Have(
									"combine positivity with the bound",
									"1 ≤ N(x) ∧ N(x) ≤ n + 1",
									ByArith(after, bounded, inJ, positive.At(x)))
								c.Show(
									"read the range as interval membership",
									BySets(rangeFacts))
							}))
						b.Show(
							"the element lies in the cutoff",
							BySets(inJ, inBand))
					}))
				majorant := a.Have(
					"the real point majorizes the modulus of each term",
					"∀j:A. j ∈ J ⇒ |complex_cpow(&N(j), -s)| ≤ re(complex_cpow(&N(j), -&re(s)))",
					Derive(func(b *Argument) {
						j := b.FixAs[A]("j")
						inJ := b.Assume()
						base := b.TermAs[Real]("&N(j)")
						re := b.TermAs[Real]("re(s)")
						positiveBase := b.Have(
							"the power has a positive real base",
							"&0 < real_of_num(N(j))",
							ByArith(inJ, positive.At(j)))
						modulus := b.Have(
							"evaluate the modulus at the real part of the exponent",
							"|complex_cpow(&N(j), -s)| = real_rpow(&N(j), -re(s))",
							By(
								positiveBase,
								complex_cpow.AbsCpow.At(base, b.TermAs[Complex]("-s")),
								complex_field.PartsNeg.At(s)))
						realTerm := b.Have(
							"the term at the real point is that real power",
							"re(complex_cpow(&N(j), -&re(s))) = real_rpow(&N(j), -re(s))",
							By(
								positiveBase,
								complex_field.OfRealNeg.At(re),
								complex_cpow.CpowRealExponent.At(base, b.TermAs[Real]("-re(s)")),
								complex_field.PartsOfReal.At(b.TermAs[Real]("real_rpow(&N(j), -re(s))"))))
						b.Show(
							"the real term equals the modulus",
							ByArith(modulus, realTerm))
					}))
				fLimit := a.Have(
					"the cutoff sums at s converge to the Dirichlet sum",
					"«cutoffSums»(s) ⟶ v",
					By(fibres, sums, At(partialLimit, J, N, s, v)))
				gLimit := a.Have(
					"the cutoff sums at re(s) converge as well",
					"«cutoffSums»(complex_of_real(re(s))) ⟶ r",
					By(fibres, realSums, At(partialLimit, J, N, a.TermAs[Complex]("complex_of_real(re(s))"), r)))
				a.Show(
					"the finite cutoffs and their majorant determine the unordered sum",
					By(
						cutoffFacts,
						cofinal,
						majorant,
						fLimit,
						gLimit,
						At(cofinalSum, J, a.TermAs[Fun2[Nat, A, Bool]]("«cutoffs»"),
							a.TermAs[Fun[A, Complex]]("λj:A. complex_cpow(&N(j), -s)"),
							a.TermAs[Fun[A, Complex]]("λj:A. complex_cpow(&N(j), -&re(s))"), v, r)))
			})
	}),
})}
