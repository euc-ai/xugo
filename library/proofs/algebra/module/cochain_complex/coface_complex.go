// coface_complex.go — the alternating coface complex: a complex whose
// differential is, in every degree, the alternating sum of linear cofaces
// satisfying the cosimplicial identities is a cochain complex. The group
// cochains and the Čech cochains are complexes of this shape.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// AlternatingCofaceComplex — a complex Q is a cochain complex when its
// differential Q.d(n) is the alternating sum Σ_{i ∈ 0 .. n + 1} (−1)ⁱ δ(n, i)
// of linear cofaces δ(n, i), from degree n to n + 1, that satisfy the
// cosimplicial identities δ(n + 1, j) ∘ δ(n, i) = δ(n + 1, i) ∘ δ(n, j − 1)
// for i < j: in the square of the differential the two composites of each
// identity carry opposite signs and cancel in pairs.
var AlternatingCofaceComplex = alternatingCofaceComplexThm{family.Add(registry.ProofEntry{
	Name: "AlternatingCofaceComplex",
	Key:  "prop_cd6bb4f4bda885d6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀Q:complex_ops(A, B). ∀δ:(num → num → B → B).",
		Hypotheses: []string{
			"∀n:num. module_on(R, complex_module(Q, n))",
			"∀n i:num. " +
				"    i ≤ n + 1 ⇒ module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), δ(n, i))",
			"∀n i j:num. ∀u:B. " +
				"    u ∈ Q.terms(n) ∧ i < j ∧ j ≤ n + 2 ⇒ δ(n + 1, j, δ(n, i, u)) = δ(n + 1, i, δ(n, j - 1, u))",
			"∀n:num. ∀u:B. " +
				"    u ∈ Q.terms(n) ⇒ " +
				"    Q.d(n, u) = " +
				"    module_sum(Q.add, Q.zero, 0 .. n + 1, λi:num. Q.smul(alternating_sign(i), δ(n, i, u)))",
		},
		Conclusion: "cochain_complex(R, Q)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			Q *Expr[ComplexOps[A, B]],
			δ *Expr[Fun3[Nat, Nat, B, B]],
			modules, cofaces, identities, differential Fact,
		) {
			zero := a.TermAs[Nat]("0")
			ops := a.Have(
				"the module in each degree carries Q's operations on Q.terms(n)",
				"∀n:num. "+
					"    complex_module(Q, n).add = Q.add ∧ "+
					"    complex_module(Q, n).zero = Q.zero ∧ "+
					"    complex_module(Q, n).smul = Q.smul ∧ "+
					"    complex_module(Q, n).carrier = Q.terms(n)",
				Simp(
					Fwd(chain_complex.ComplexModuleDef),
					Fwd(module_record.ModAddDef),
					Fwd(module_record.ModZeroDef),
					Fwd(module_record.ModSmulDef),
					Fwd(module_record.ModCarrierDef)),
				Basic())
			negs := a.Have(
				"and Q's negation",
				"∀n:num. complex_module(Q, n).neg = Q.neg",
				Simp(Fwd(chain_complex.ComplexModuleDef), Fwd(module_record.ModNegDef)),
				Basic())
			ring := a.Have(
				"the scalars form a commutative ring",
				"comm_ring_on(R)",
				By(modules.At(zero), module.RingOn))
			signs := a.Have(
				"the signs are scalars",
				"∀i:num. alternating_sign(i) ∈ R.carrier",
				By(comm_ring.AlternatingSignIn.Read(ring)))
			faces := a.Have(
				"a coface carries a term of degree n to a term of degree n + 1",
				"∀n i:num. ∀u:B. i ≤ n + 1 ∧ u ∈ Q.terms(n) ⇒ δ(n, i, u) ∈ Q.terms(n + 1)",
				Derive(func(b *Argument) {
					n, i := b.FixAs[Nat]("n"), b.FixAs[Nat]("i")
					b.FixAs[B]("u")
					given := b.Assume()
					b.Show(
						"a homomorphism maps the source carrier into the target",
						By(given, ops.At(n), ops.At(b.TermAs[Nat]("n + 1")), cofaces.At(n, i), module_homomorphism.HomIn))
				}))
			linear := a.Have(
				"the differential is a homomorphism in every degree",
				"∀n:num. module_homomorphism(R, complex_module(Q, n), complex_module(Q, n + 1), Q.d(n))",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					next := b.TermAs[Nat]("n + 1")
					source := b.TermAs[ModuleOps[A, B]]("complex_module(Q, n)")
					target := b.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1)")
					scaled := b.Have(
						"each signed coface is a homomorphism",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ 0 .. n + 1",
							},
							Conclusion: "module_homomorphism(R, " +
								"    complex_module(Q, n), " +
								"    complex_module(Q, n + 1), " +
								"    λu:B. complex_module(Q, n + 1).smul(alternating_sign(i), δ(n, i, u)))",
						},
						Simp(Fwd(num_segment.MembershipFromZero)),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							inRange := c.Assume()
							c.Show(
								"a scalar multiple of a homomorphism",
								By(
									inRange,
									cofaces.At(n, i),
									signs.At(i),
									At(module_homomorphism.HomScalarMultiple, R, source, target,
										c.TermAs[Fun[B, B]]("δ(n, i)"), c.TermAs[A]("alternating_sign(i)"))))
						}))
					sum := b.Have(
						"so is their alternating sum",
						"module_homomorphism(R, "+
							"    complex_module(Q, n), "+
							"    complex_module(Q, n + 1), "+
							"    λu:B. "+
							"        module_sum(complex_module(Q, n + 1).add, "+
							"            complex_module(Q, n + 1).zero, "+
							"            0 .. n + 1, "+
							"            λi:num. complex_module(Q, n + 1).smul(alternating_sign(i), δ(n, i, u))))",
						By(
							modules.At(n),
							modules.At(next),
							scaled,
							num_segment.Finite.At(zero, next),
							At(module_homomorphism.HomFiniteSum, R, source, target, b.TermAs[Set[Nat]]("0 .. n + 1"),
								b.TermAs[Fun2[Nat, B, B]](
									"λi:num. λu:B. complex_module(Q, n + 1).smul(alternating_sign(i), δ(n, i, u))"))))
					b.Show(
						"and the differential agrees with it on the terms of degree n",
						By(sum, ops.At(n), ops.At(next), differential.At(n), module_homomorphism.HomCongruence))
				}))
			a.Show(
				"the three laws of a cochain complex",
				Simp(Fwd(CochainComplex)),
				SplitConjAll(
					Case(
						"every degree is a module",
						By(modules)),
					Case(
						"every differential is a homomorphism",
						By(linear)),
					Case(
						"two differentials in a row vanish",
						Derive(func(c *Argument) {
							n, u := c.FixAs[Nat]("n"), c.FixAs[B]("u")
							uIn := c.Assume()
							next, top := c.TermAs[Nat]("n + 1"), c.TermAs[Nat]("n + 1 + 1")
							inner := c.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1)")
							outer := c.TermAs[ModuleOps[A, B]]("complex_module(Q, n + 1 + 1)")
							outerModule := c.Have(
								"degree n + 2 is a module",
								"module_on(R, complex_module(Q, n + 1 + 1))",
								By(modules.At(top)))
							dIn := c.Have(
								"Q.d(n, u) is a term of degree n + 1",
								"Q.d(n, u) ∈ Q.terms(n + 1)",
								By(uIn, ops.At(n), ops.At(next), linear.At(n), module_homomorphism.HomIn))
							facesIn := c.Have(
								"the cofaces of u are terms of degree n + 1",
								"∀i:num. i ∈ 0 .. n + 1 ⇒ δ(n, i, u) ∈ complex_module(Q, n + 1).carrier",
								Simp(Fwd(num_segment.MembershipFromZero)),
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									inRange := d.Assume()
									d.Show(
										"a coface of a term",
										By(inRange, uIn, ops.At(next), faces.At(n, i, u)))
								}))
							expanded := c.Have(
								"a coface of Q.d(n, u) is the alternating sum of the composite cofaces",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j ≤ n + 1 + 1",
									},
									Conclusion: "δ(n + 1, j, Q.d(n, u)) = " +
										"module_sum(Q.add, " +
										"    Q.zero, " +
										"    0 .. n + 1, " +
										"    λi:num. Q.smul(alternating_sign(i), δ(n + 1, j, δ(n, i, u))))",
								},
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									jRange := d.Assume()
									d.Show(
										"a homomorphism carries the combination to the combination of the images",
										CalcEq(
											Leg(
												d.TermAs[B](
													"δ(n + 1, "+
														"    j, "+
														"    module_sum(Q.add, Q.zero, 0 .. n + 1, λi:num. Q.smul(alternating_sign(i), δ(n, i, u))))"),
												"expand Q.d(n, u)",
												By(uIn, differential.At(n, u))),
											FinalLeg(
												"δ(n + 1, j) is linear",
												By(
													jRange,
													cofaces.At(next, j),
													facesIn,
													signs,
													num_segment.Finite.At(zero, next),
													ops.At(next),
													ops.At(top),
													At(module_homomorphism.HomCombination, R, inner, outer,
														d.TermAs[Fun[B, B]]("δ(n + 1, j)"),
														d.TermAs[Set[Nat]]("0 .. n + 1"),
														d.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
														d.TermAs[Fun[Nat, B]]("λi:num. δ(n, i, u)")))),
										))
								}))
							composites := c.Have(
								"the composite cofaces are terms of degree n + 2",
								"∀j i:num. j ≤ n + 1 + 1 ∧ i ≤ n + 1 ⇒ δ(n + 1, j, δ(n, i, u)) ∈ Q.terms(n + 1 + 1)",
								Derive(func(d *Argument) {
									j, i := d.FixAs[Nat]("j"), d.FixAs[Nat]("i")
									ranges := d.Assume()
									d.Show(
										"two cofaces in a row",
										By(ranges, uIn, faces.At(n, i, u), faces.At(next, j, d.TermAs[B]("δ(n, i, u)"))))
								}))
							distributed := c.Have(
								"the outer sign multiplies into the inner sum, where each composite is negated j + i times",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j ≤ n + 1 + 1",
									},
									Conclusion: "Q.smul(alternating_sign(j), " +
										"    module_sum(Q.add, " +
										"        Q.zero, " +
										"        0 .. n + 1, " +
										"        λi:num. Q.smul(alternating_sign(i), δ(n + 1, j, δ(n, i, u))))) = " +
										"module_sum(Q.add, " +
										"    Q.zero, " +
										"    0 .. n + 1, " +
										"    λi:num. alternating_sign(δ(n + 1, j, δ(n, i, u)), Q.neg, j + i))",
								},
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									jRange := d.Assume()
									row := d.Have(
										"the row of composites lies in degree n + 2",
										"∀i:num. i ∈ 0 .. n + 1 ⇒ δ(n + 1, j, δ(n, i, u)) ∈ Q.terms(n + 1 + 1)",
										Simp(Fwd(num_segment.MembershipFromZero)),
										ByArith(jRange, composites))
									termwise := d.Have(
										"in every term the two signs scale the composite to it negated j + i times",
										Statement{
											Binders: "∀i:num.",
											Hypotheses: []string{
												"i ∈ 0 .. n + 1",
											},
											Conclusion: "Q.smul(alternating_sign(j), Q.smul(alternating_sign(i), δ(n + 1, j, δ(n, i, u)))) = " +
												"alternating_sign(δ(n + 1, j, δ(n, i, u)), Q.neg, j + i)",
										},
										Derive(func(e *Argument) {
											i := e.FixAs[Nat]("i")
											inRange := e.Assume()
											composite := e.TermAs[B]("δ(n + 1, j, δ(n, i, u))")
											e.Show(
												"scaling by two signs in a row is scaling by their product, which negates j + i times",
												CalcEq(
													Leg(
														e.TermAs[B]("Q.smul(alternating_sign(j) * alternating_sign(i), δ(n + 1, j, δ(n, i, u)))"),
														"scaling twice is scaling by the product",
														By(modules.At(top), ops.At(top), row.At(i), inRange, signs.At(j), signs.At(i), module.SmulMul)),
													FinalLeg(
														"a product of two signs negates j + i times",
														By(
															ops.At(top),
															negs.At(top),
															row.At(i),
															inRange,
															At(module.AlternatingSignSmul.Read(outerModule), j, i, composite))),
												))
										}))
									d.Show(
										"the sign passes into every term, where two signs negate j + i times",
										CalcEq(
											Leg(
												d.TermAs[B]("module_sum(Q.add, "+
													"    Q.zero, "+
													"    0 .. n + 1, "+
													"    λi:num. Q.smul(alternating_sign(j), Q.smul(alternating_sign(i), δ(n + 1, j, δ(n, i, u)))))"),
												"a scalar passes through a finite sum",
												By(
													modules.At(top),
													ops.At(top),
													row,
													signs,
													num_segment.Finite.At(zero, next),
													module.SmulIn,
													At(module.ModuleSumSmul, R, outer, d.TermAs[Set[Nat]]("0 .. n + 1"),
														d.TermAs[A]("alternating_sign(j)"),
														d.TermAs[Fun[Nat, B]]("λi:num. Q.smul(alternating_sign(i), δ(n + 1, j, δ(n, i, u)))")))),
											FinalLeg(
												"two signs in a row negate j + i times",
												By(termwise, finite_sum.ModuleSumCongruence)),
										))
								}))
							repeats := c.Have(
								"each composite repeats one row below its mirror image",
								"∀i j:num. j ≤ i ∧ i ≤ n + 1 ⇒ δ(n + 1, i + 1, δ(n, j, u)) = δ(n + 1, j, δ(n, i, u))",
								Derive(func(d *Argument) {
									d.FixAs[Nat]("i")
									j := d.FixAs[Nat]("j")
									ranges := d.Assume()
									bounds := d.Have(
										"the identity applies to j < i + 1 ≤ n + 2, and i + 1 − 1 is i",
										"j < i + 1 ∧ i + 1 ≤ n + 2 ∧ i + 1 - 1 = i",
										ByArith(ranges))
									d.Show(
										"the cosimplicial identity",
										By(uIn, bounds, identities.At(n, j, d.TermAs[Nat]("i + 1"), u)))
								}))
							cancel := c.Have(
								"the composites, each negated j + i times, cancel in adjacent pairs",
								"module_sum(Q.add, "+
									"    Q.zero, "+
									"    0 .. n + 1 + 1, "+
									"    λj:num. "+
									"        module_sum(Q.add, "+
									"            Q.zero, "+
									"            0 .. n + 1, "+
									"            λi:num. alternating_sign(δ(n + 1, j, δ(n, i, u)), Q.neg, j + i))) = "+
									"Q.zero",
								By(
									ops.At(top),
									negs.At(top),
									composites,
									repeats,
									finite_sum.ModuleSumAlternatingPairsCancel.Read(module.AddAbelianGroupOn.Read(outerModule)).At(
										c.TermAs[Fun2[Nat, Nat, B]]("λj:num. λi:num. δ(n + 1, j, δ(n, i, u))"),
										next)))
							rows := c.Have(
								"each signed coface of Q.d(n, u) is a row of composites negated j + i times",
								Statement{
									Binders: "∀j:num.",
									Hypotheses: []string{
										"j ∈ 0 .. n + 1 + 1",
									},
									Conclusion: "Q.smul(alternating_sign(j), δ(n + 1, j, Q.d(n, u))) = " +
										"module_sum(Q.add, " +
										"    Q.zero, " +
										"    0 .. n + 1, " +
										"    λi:num. alternating_sign(δ(n + 1, j, δ(n, i, u)), Q.neg, j + i))",
								},
								Simp(Fwd(num_segment.MembershipFromZero)),
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									jRange := d.Assume()
									d.Show(
										"expand the coface of Q.d(n, u), then negate each composite j + i times",
										By(jRange, expanded.At(j), distributed.At(j)))
								}))
							c.Show(
								"expand both differentials and cancel",
								CalcEq(
									Leg(
										c.TermAs[B]("module_sum(Q.add, "+
											"    Q.zero, "+
											"    0 .. n + 1 + 1, "+
											"    λj:num. Q.smul(alternating_sign(j), δ(n + 1, j, Q.d(n, u))))"),
										"expand the outer differential",
										By(dIn, differential.At(next, c.TermAs[B]("Q.d(n, u)")))),
									Leg(
										c.TermAs[B]("module_sum(Q.add, "+
											"    Q.zero, "+
											"    0 .. n + 1 + 1, "+
											"    λj:num. "+
											"        module_sum(Q.add, "+
											"            Q.zero, "+
											"            0 .. n + 1, "+
											"            λi:num. alternating_sign(δ(n + 1, j, δ(n, i, u)), Q.neg, j + i)))"),
										"expand the inner differential and negate each composite j + i times",
										By(rows, finite_sum.ModuleSumCongruence)),
									FinalLeg(
										"the negated composites cancel in pairs",
										By(cancel)),
								))
						})),
				))
		}),
})}
