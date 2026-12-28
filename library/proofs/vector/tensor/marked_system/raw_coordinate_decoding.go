package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchBasisIntegral — the chosen basis spans the ring of integers,
// and every basis vector used in an active coordinate belongs to it.
var BatchBasisIntegral = batchBasisIntegralThm{family.Add(registry.ProofEntry{
	Name: "BatchBasisIntegral",
	Key:  "prop_6f1aa5609147f95b",
	Build: family.Theorem(Statement{
		Binders:    "∀E:field_ops(complex).",
		Hypotheses: []string{"nf_host(E)"},
		Conclusion: "integral_basis(field_ring(E), nf_degree(E), batch_basis(E)) ∧ " +
			"(∀j:num. j < nf_degree(E) ⇒ batch_basis(E, j) ∈ nf_integers(E).carrier)",
	}, func(a *Argument, E *Expr[FieldOps[Complex]], host Fact) {
		a.Have(
			"The ring of integers admits an integral basis",
			"∃b:(num → complex). integral_basis(field_ring(E), nf_degree(E), b)",
			By(host, number_field_places.HostIntegralBasis.At(E)))
		basis := a.Have(
			"The choice in batch coordinates is such a basis",
			"integral_basis(field_ring(E), nf_degree(E), batch_basis(E))",
			Unfold(BatchBasisDef))
		carrier := a.Have(
			"The restricted module has the algebraic integers as its carrier",
			"restrict_module(regular_module(field_ring(E)), ring_of_integers(field_ring(E))).carrier = "+
				"ring_of_integers(field_ring(E))",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Basic())
		a.Show(
			"The indexed basis takes its values in this module",
			SplitConj(
				Case(
					"The chosen basis is integral",
					By(basis)),
				Case(
					"Every active basis element is an algebraic integer",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						below := b.Assume()
						degree := b.TermAs[Nat]("nf_degree(E)")
						B := b.TermAs[Fun[Nat, Complex]]("batch_basis(E)")
						b.Show(
							"Apply the carrier property of the indexed basis",
							By(
								host,
								basis,
								carrier,
								below,
								number_field_places.HostComplexArithmetic.At(E),
								At(ring_of_integers.IntegralBasisDef.Inst[Complex](), b.Term("field_ring(E)"), degree, B),
								At(
									linear_independence.IndexedBasisInCarrier.Inst(
										TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
									b.Term("restrict_ring(field_ring(E), integer_image(field_ring(E)))"),
									b.Term("restrict_module(regular_module(field_ring(E)), ring_of_integers(field_ring(E)))"),
									degree,
									B,
									j)))
					}))))
	}),
})}

// BatchCoordinateDecoding recovers an integral batch from its coordinates.
// Each block gives an integer linear combination of the chosen basis.
// Decoding is additive and ignores all coordinates past the last block.
var BatchCoordinateDecoding = batchCoordinateDecodingThm{family.Add(registry.ProofEntry{
	Name: "BatchCoordinateDecoding",
	Key:  "prop_15e3772b1be99ff2",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀N:num.",
		Hypotheses: []string{
			"nf_host(E)",
		},
		Conclusion: "(∀x:(num → int). «D»(x) ∈ batch_vectors(E, N)) ∧ " +
			"(∀x y:(num → int). «D»(λc:num. x(c) + y(c)) = (λi:num. «D»(x, i) + «D»(y, i))) ∧ " +
			"(∀x y:(num → int). (∀c:num. c < N * nf_degree(E) ⇒ x(c) = y(c)) ⇒ «D»(x) = «D»(y)) ∧ " +
			"(∀v:(num → complex). v ∈ batch_vectors(E, N) ⇒ «D»(batch_coordinates(E, v)) = v)",
		Abbrev: Abbrev{
			{Name: "J", Text: "{j:num | j < nf_degree(E)}"},
			{Name: "synth", Text: "λc:(num → int). " +
				"    module_sum(complex_add, &0, «J», λj:num. &real_of_int(c(j)) * batch_basis(E, j))"},
			{Name: "block", Text: "λx:(num → int). λi j:num. x(i * nf_degree(E) + j)"},
			{Name: "D", Text: "λx:(num → int). λi:num. COND(i < N, «synth»(«block»(x, i)), &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		integralSum := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀c:(num → int).",
			Hypotheses: []string{
				"nf_host(E)",
				"∀j:num. j < nf_degree(E) ⇒ batch_basis(E, j) ∈ nf_integers(E).carrier",
			},
			Conclusion: "«synth»(c) ∈ nf_integers(E).carrier",
		}, func(a *Argument, E *Expr[FieldOps[Complex]], c *Arrow[Nat, Int], host, entries Fact) {
			R := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
			ring := a.Have(
				"The integers of E form a ring",
				"comm_ring_on(nf_integers(E))",
				By(host, number_field_places.IntegersCommRing.At(E)))
			scalars := a.Have(
				"The embedding of rational integers restricts to this ring",
				"∀z:int. complex_of_real(real_of_int(z)) ∈ nf_integers(E).carrier",
				Derive(func(b *Argument) {
					z := b.FixAs[Int]("z")
					b.Show(
						"Restrict the integer map of E to its subring of integers",
						By(
							Normalized,
							ring,
							host,
							number_field_places.IntegersSubring.At(E),
							number_field_places.HostIntegerMap.At(E, z),
							characteristic_zero.IntegerMapRestriction.At(
								b.TermAs[module_record.RingOps[Complex]]("field_ring(E)"),
								b.TermAs[Set[Complex]]("nf_integers(E).carrier"),
								z),
							characteristic_zero.IntegerMapInCarrier.At(R, z)))
				}))
			operations := number_field_places.HostComplexArithmetic.At(E)
			addition := a.Have(
				"The additive monoid uses complex addition and zero",
				"comm_monoid_on(nf_integers(E).carrier, complex_add, &0)",
				By(Normalized, ring, host, operations, comm_ring.AddMonoidOn.At(R)))
			terms := a.Have(
				"Each basis element retains integrality under integer scaling",
				"∀j:num. j ∈ «J» ⇒ &real_of_int(c(j)) * batch_basis(E, j) ∈ nf_integers(E).carrier",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inRange := b.Assume()
					b.Show(
						"Multiply the coefficient by the basis element in the ring of integers",
						By(
							Normalized,
							ring,
							host,
							scalars.At(c.Apply(j)),
							entries.At(j),
							inRange,
							operations,
							comm_ring.MulIn.At(
								R,
								b.TermAs[Complex]("complex_of_real(real_of_int(c(j)))"),
								b.TermAs[Complex]("batch_basis(E, j)"))))
				}))
			a.Show(
				"Sum the integral terms over the basis",
				By(
					terms,
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("nf_degree(E)")),
					finite_sum.ModuleSumIn.Read(addition)))
		})
		sumAdd := ctx.Lemma("∀N:num. ∀f g:(num → complex). "+
			"    module_sum(complex_add, &0, {i:num | i < N}, λi:num. f(i) + g(i)) = "+
			"    module_sum(complex_add, &0, {i:num | i < N}, f) + "+
			"    module_sum(complex_add, &0, {i:num | i < N}, g)",
			func(a *Argument, N *Expr[Nat], f, g *Arrow[Nat, Complex]) {
				addition := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
				a.Show(
					"Split a finite sum of complex numbers term by term",
					By(num_segment.FiniteBelowStrict.At(N), finite_sum.ModuleSumAdd.Read(addition)))
			})
		padAdd := ctx.Lemma("∀p:bool. ∀x y:complex. COND(p, x + y, &0) = COND(p, x, &0) + COND(p, y, &0)",
			func(a *Argument, p *Expr[Bool], x, y *Expr[Complex]) {
				addition := comm_ring.AddMonoid.Read(complex_field.CommRing)
				a.Show(
					"Padding both summands by zero pads their sum by zero",
					By(comm_monoid.LeftIdentity.Read(addition)))
			})
		sameSum := ctx.Lemma(Statement{
			Binders:    "∀E:field_ops(complex). ∀c b:(num → int).",
			Hypotheses: []string{"∀j:num. j < nf_degree(E) ⇒ c(j) = b(j)"},
			Conclusion: "«synth»(c) = «synth»(b)",
		}, func(a *Argument, E *Expr[FieldOps[Complex]], c, b *Arrow[Nat, Int], agree Fact) {
			a.Show(
				"Only the coordinates indexed by the basis contribute",
				ByModuleSum(agree))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			N *Expr[Nat],
			host Fact,
		) {
			chosen := a.Conjuncts(
				GroupPremises(host, BatchBasisIntegral.At(E)),
				"The chosen basis is integral",
				"All active basis elements are algebraic integers")
			basis, entries := chosen[0], chosen[1]

			a.Show(
				"Read the integer coordinates one block at a time",
				SplitConjAll(
					Case(
						"The result is an integral batch",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Int]]("x")
							b.Do(Simp(Fwd(BatchVectorsDef)))
							rows := b.Have(
								"Every block gives an integer of E",
								"∀i:num. «synth»(«block»(x, i)) ∈ nf_integers(E).carrier",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									c.Show(
										"Use the coefficients in this block",
										By(host, entries, At(integralSum, E, c.TermAs[Fun[Nat, Int]]("«block»(x, i)"))))
								}))
							b.Show(
								"Keep the first N sums and put zeros beyond them",
								ByArith(rows))
						})),
					Case(
						"Addition passes through the embedding, the weighted sum and the padding",
						StripQuant(),
						Simp(
							Fwd(real_int.AddBridge),
							Fwd(complex_field.OfRealAdd),
							Fwd(comm_ring.RightDistrib.Read(complex_field.CommRing)),
							Fwd(sumAdd),
							Fwd(padAdd)),
						Basic()),
					Case(
						"The first N blocks determine the result",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Int]]("x")
							b.FixAs[Fun[Nat, Int]]("y")
							agree := b.Assume()
							b.Do(Funext())
							b.FixAs[Nat]("i")
							equal := b.Have(
								"The two sums agree at each retained index",
								"i < N ⇒ «synth»(«block»(x, i)) = «synth»(«block»(y, i))",
								Derive(func(c *Argument) {
									active := c.Assume()
									end := c.Have(
										"The block ends within the given coordinates",
										"(i + 1) * nf_degree(E) ≤ N * nf_degree(E)",
										ByArith(active))
									block := c.Have(
										"The two inputs agree throughout this block",
										"∀j:num. j < nf_degree(E) ⇒ «block»(x, i, j) = «block»(y, i, j)",
										Derive(func(d *Argument) {
											d.FixAs[Nat]("j")
											inside := d.Assume()
											d.Show(
												"The offset stays below the end of the block",
												ByArith(agree.At(d.TermAs[Nat]("i * nf_degree(E) + j")), inside, end))
										}))
									c.Show(
										"Use the same coefficients on the basis",
										By(
											block,
											At(sameSum, E, c.TermAs[Fun[Nat, Int]]("«block»(x, i)"), c.TermAs[Fun[Nat, Int]]("«block»(y, i)"))))
								}))
							b.Show(
								"Both outputs have the same zero padding",
								By(equal))
						})),
					Case(
						"Decoding the coordinates recovers the batch",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Complex]]("v")
							vector := b.Unfolded(b.Assume(), BatchVectorsDef)
							b.Do(Funext())
							i := b.FixAs[Nat]("i")
							block := b.Have(
								"Block i consists of the coordinates of entry i",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j < nf_degree(E)"},
									Conclusion: "«block»(batch_coordinates(E, v), i, j) = nf_coordinates(E, batch_basis(E), v(i), j)",
								},
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									inside := c.Assume()
									c.Show(
										"Division by the degree reads the block number and the offset",
										Simp(Fwd(BatchCoordinatesDef)),
										By(Normalized, inside, nat_div_mod.DivModMultAdd.At(c.TermAs[Nat]("nf_degree(E)"), j, i)))
								}))
							recover := b.Have(
								"The integral basis expansion recovers every retained entry",
								"i < N ⇒ «synth»(«block»(batch_coordinates(E, v), i)) = v(i)",
								Derive(func(c *Argument) {
									active := c.Assume()
									c.Show(
										"Sum the coordinates of this entry against the basis",
										By(
											host,
											block,
											active,
											vector,
											basis,
											At(
												sameSum,
												E,
												c.TermAs[Fun[Nat, Int]]("«block»(batch_coordinates(E, v), i)"),
												c.TermAs[Fun[Nat, Int]]("nf_coordinates(E, batch_basis(E), v(i))")),
											number_field_places.NfCombinationDef.At(
												c.TermAs[Fun[Nat, Complex]]("batch_basis(E)"),
												c.TermAs[Nat]("nf_degree(E)"),
												c.TermAs[Fun[Nat, Int]]("nf_coordinates(E, batch_basis(E), v(i))")),
											number_field_places.CoordinateExpansion.At(
												E, c.TermAs[Fun[Nat, Complex]]("batch_basis(E)"), c.TermAs[Complex]("v(i)"))))
								}))
							b.Show(
								"Outside the batch the original entry is already zero",
								By(vector, recover, nat_order.NotLessThan.At(i, N)))
						}))))
		})
	}),
})}
