package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchStructureOnBasis decodes the structure constants as the product
// of two basis monomials. The quotient of each index gives the degree
// and its remainder selects an integral basis element. If the degrees
// sum to at least N, reducing modulo Tᴺ − δ multiplies the product by δ.
var BatchStructureOnBasis = batchStructureOnBasisThm{family.Add(registry.ProofEntry{
	Name: "BatchStructureOnBasis",
	Key:  "prop_fe31df212fee3651",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀N:num. ∀δ:complex. ∀a b:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ nf_integers(E).carrier",
			"a < «rank»",
			"b < «rank»",
		},
		Conclusion: "«D»(«γ») = batch_product(N, δ, «D»(«e»(a)), «D»(«e»(b)))",
		Abbrev: Abbrev{
			{Name: "rank", Text: "N * nf_degree(E)"},
			{Name: "slot", Text: "λi j:num. i * nf_degree(E) + j"},
			{Name: "terms", Text: "λx:(num → int). λi j:num. " +
				"    &real_of_int(x(«slot»(i, j))) * batch_basis(E, j)"},
			{Name: "block", Text: "λx:(num → int). λi:num. " +
				"    module_sum(complex_add, &0, {j:num | j < nf_degree(E)}, «terms»(x, i))"},
			{Name: "D", Text: "λx:(num → int). λi:num. COND(i < N, «block»(x, i), &0)"},
			{Name: "e", Text: "λa k:num. COND(k = a, int_of_num(1), int_of_num(0))"},
			{Name: "mono", Text: "λs:num. λc:complex. λi:num. COND(i = s, c, &0)"},
			{Name: "power", Text: "λt:num. monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "reduced", Text: "λm:num. λz:complex. λi:num. COND(m = i, z, COND(m = i + N, δ * z, &0))"},
			{Name: "output", Text: "λm:num. λz:complex. λi:num. COND(i < N, «reduced»(m, z, i), &0)"},
			{Name: "degree", Text: "λk:num. div(k, nf_degree(E))"},
			{Name: "index", Text: "λk:num. rem(k, nf_degree(E))"},
			{Name: "coeff", Text: "λk:num. batch_basis(E, «index»(k))"},
			{Name: "sum", Text: "«degree»(a) + «degree»(b)"},
			{Name: "pair", Text: "«coeff»(a) * «coeff»(b)"},
			{Name: "γ", Text: "batch_structure(E, N, δ, a, b)"},
			{Name: "coords", Text: "λz:complex. nf_coordinates(E, batch_basis(E), z)"},
			{Name: "expansion", Text: "λz:complex. " +
				"    module_sum(complex_add, " +
				"        &0, " +
				"        {j:num | j < nf_degree(E)}, " +
				"        λj:num. &real_of_int(«coords»(z, j)) * batch_basis(E, j))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			unitScalar := ctx.Lemma(
				"∀a k:num. ∀z:complex. &real_of_int(«e»(a, k)) * z = «mono»(a, z, k)",
				func(arg *Argument, a, k *Expr[Nat], z *Expr[Complex]) {
					arg.Show(
						"Multiplication by a coordinate of the unit vector keeps z exactly at a",
						By(
							real_int.OfNumBridge.At(ctx.Nat(0)),
							real_int.OfNumBridge.At(ctx.Nat(1)),
							comm_ring.MulLeftZero.Read(complex_field.CommRing),
							comm_monoid.LeftIdentity.Read(complex_field.MulMonoid)))
				})

			unitMonomial := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀N a s r:num.",
				Hypotheses: []string{
					"a = «slot»(s, r)",
					"r < nf_degree(E)",
					"s < N",
				},
				Conclusion: "«D»(«e»(a)) = «mono»(s, batch_basis(E, r))",
			}, func(
				arg *Argument,
				E *Expr[FieldOps[Complex]],
				N, a, s, r *Expr[Nat],
				position, column, row Fact,
			) {
				arg.Do(Funext())
				i := arg.FixAs[Nat]("i")
				d := arg.TermAs[Nat]("nf_degree(E)")
				division := nat_div_mod.DivModUniq.At(a, d, s, r)
				offColumn := arg.Have(
					"No column other than r can contain the unit entry",
					"∀j:num. j < nf_degree(E) ∧ j ≠ r ⇒ «terms»(«e»(a), i, j) = &0",
					Derive(func(p *Argument) {
						j := p.FixAs[Nat]("j")
						other := p.Assume()
						p.Show(
							"A second remainder would contradict uniqueness of division",
							By(
								other,
								position,
								column,
								division,
								nat_div_mod.DivModUniq.At(a, d, i, j),
								At(unitScalar, a, p.TermAs[Nat]("«slot»(i, j)"), p.TermAs[Complex]("batch_basis(E, j)"))))
					}))
				addition := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
				indices := arg.TermAs[Set[Nat]]("{j:num | j < nf_degree(E)}")
				terms := arg.TermAs[Fun[Nat, Complex]]("«terms»(«e»(a), i)")
				onlyColumn := arg.Have(
					"Sum the single possible contribution at column r",
					"«block»(«e»(a), i) = «terms»(«e»(a), i, r)",
					By(
						offColumn,
						column,
						num_segment.FiniteBelowStrict.At(d),
						finite_sum.ModuleSumAtOneIndex.Read(addition).At(indices, r, terms)))
				arg.Show(
					"The quotient selects row s, which lies inside the batch",
					By(
						onlyColumn,
						position,
						column,
						row,
						division,
						nat_div_mod.DivModUniq.At(a, d, i, r),
						At(unitScalar, a, arg.TermAs[Nat]("«slot»(i, r)"), arg.TermAs[Complex]("batch_basis(E, r)"))))
			})

			monomialProduct := ctx.Lemma(Statement{
				Binders: "∀N s r:num. ∀δ c d:complex.",
				Hypotheses: []string{
					"s < N",
					"r < N",
				},
				Conclusion: "batch_product(N, δ, «mono»(s, c), «mono»(r, d)) = «output»(s + r, c * d)",
			}, func(a *Argument, N, s, r *Expr[Nat], δ, c, d *Expr[Complex], left, right Fact) {
				lifted := a.Have(
					"Multiply the two lifts with no initial power of δ",
					"batch_product(N, δ, «mono»(s, c * «power»(0)), «mono»(r, d * «power»(0))) = "+
						"COND(s + r < N, «mono»(s + r, (c * d) * «power»(0)), «mono»(s + r - N, (c * d) * «power»(1)))",
					By(left, right, BatchDigitLiftProduct.At(N, ctx.Nat(0), ctx.Nat(0), s, r, δ, c, d)))
				product := a.Simplified(
					lifted,
					Fwd(comm_monoid.PowOne.Read(complex_field.MulMonoid)),
					Fwd(comm_monoid.MonoidPowDef),
					Fwd(comm_monoid.RightIdentity.Read(complex_field.MulMonoid)))
				a.Do(product.Rw(), Funext())
				a.FixAs[Nat]("j")
				a.Cases(a.TermAs[Bool]("s + r < N"))
				a.When(
					"The product degree lies below N",
					func(b *Argument, below Fact) {
						position := b.Have(
							"The direct degree lies in the batch and no wrapped degree occurs",
							"s + r ≠ j + N ∧ (j = s + r ⇒ j < N)",
							ByArith(below))
						b.Show(
							"Only degree s + r receives the coefficient product",
							By(below, position))
					})
				a.Otherwise(
					"The product degree crosses N",
					func(b *Argument, carry Fact) {
						position := b.Have(
							"Subtracting N once puts the reduced degree inside the batch",
							"(j < N ⇒ s + r ≠ j) ∧ (s + r = j + N ⇔ j = s + r - N) ∧ (j = s + r - N ⇒ j < N)",
							ByArith(carry, left, right))
						shift := b.Have(
							"The shift may multiply the coefficient on either side",
							"c * d * δ = δ * (c * d)",
							ByArith())
						b.Show(
							"Only degree s + r − N receives the shifted product",
							By(Normalized, carry, shift, position))
					})
			})

			readBlock := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀i:num. ∀v:(num → int). ∀z:complex.",
				Hypotheses: []string{
					"nf_host(E)",
					"integral_basis(field_ring(E), nf_degree(E), batch_basis(E))",
					"z ∈ nf_integers(E).carrier",
					"∀j:num. j < nf_degree(E) ⇒ v(«slot»(i, j)) = «coords»(z, j)",
				},
				Conclusion: "«block»(v, i) = z",
			}, func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				i *Expr[Nat],
				v *Arrow[Nat, Int],
				z *Expr[Complex],
				host, basis, integral, coordinates Fact,
			) {
				sameTerms := a.Have(
					"Each coordinate multiplies the same basis element",
					"∀j:num. j < nf_degree(E) ⇒ «terms»(v, i, j) = &real_of_int(«coords»(z, j)) * batch_basis(E, j)",
					By(Normalized, coordinates))
				sameSum := a.Have(
					"The block sum is the integral basis expansion",
					"«block»(v, i) = «expansion»(z)",
					ByModuleSum(sameTerms))
				a.Show(
					"The expansion recovers the integer z",
					By(
						sameSum,
						host,
						basis,
						integral,
						number_field_places.NfCombinationDef.At(
							a.TermAs[Fun[Nat, Complex]]("batch_basis(E)"),
							a.TermAs[Nat]("nf_degree(E)"),
							a.TermAs[Fun[Nat, Int]]("nf_coordinates(E, batch_basis(E), z)")),
						number_field_places.CoordinateExpansion.At(E, a.TermAs[Fun[Nat, Complex]]("batch_basis(E)"), z)))
			})

			structureBlock := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀N:num. ∀δ:complex. ∀a b i:num.",
				Hypotheses: []string{
					"nf_host(E)",
					"integral_basis(field_ring(E), nf_degree(E), batch_basis(E))",
					"«pair» ∈ nf_integers(E).carrier",
					"δ * «pair» ∈ nf_integers(E).carrier",
				},
				Conclusion: "«block»(«γ», i) = «reduced»(«sum», «pair», i)",
			}, func(
				arg *Argument,
				E *Expr[FieldOps[Complex]],
				N *Expr[Nat],
				δ *Expr[Complex],
				a, b, i *Expr[Nat],
				host, basis, integral, shifted Fact,
			) {
				d := arg.TermAs[Nat]("nf_degree(E)")
				γ := arg.TermAs[Fun[Nat, Int]]("«γ»")
				slots := arg.Have(
					"Within a block every coordinate uses the same degree test",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < nf_degree(E)"},
						Conclusion: "«γ»(«slot»(i, j)) = " +
							"COND(«sum» = i, «coords»(«pair», j), COND(«sum» = i + N, «coords»(δ * «pair», j), int_of_num(0)))",
					},
					Derive(func(p *Argument) {
						j := p.FixAs[Nat]("j")
						inside := p.Assume()
						p.Show(
							"Division of the slot recovers block i and column j",
							Simp(Fwd(BatchStructureDef)),
							By(inside, nat_div_mod.DivModMultAdd.At(d, j, i)))
					}))
				arg.Cases(arg.TermAs[Bool]("«sum» = i"))
				arg.When(
					"The degrees add to i",
					func(p *Argument, direct Fact) {
						coordinates := p.Have(
							"The block contains the coordinates of the coefficient product",
							"∀j:num. j < nf_degree(E) ⇒ «γ»(«slot»(i, j)) = «coords»(«pair», j)",
							By(Normalized, slots, direct))
						p.Show(
							"Recover the coefficient product",
							By(coordinates, direct, host, basis, integral, At(readBlock, E, i, γ, p.TermAs[Complex]("«pair»"))))
					})
				arg.Otherwise(
					"There is no direct contribution",
					func(p *Argument, other Fact) {
						p.Cases(p.TermAs[Bool]("«sum» = i + N"))
						p.When(
							"The degrees add to i + N",
							func(q *Argument, wrapped Fact) {
								coordinates := q.Have(
									"The block contains the coordinates after multiplication by δ",
									"∀j:num. j < nf_degree(E) ⇒ «γ»(«slot»(i, j)) = «coords»(δ * «pair», j)",
									By(Normalized, other, slots, wrapped))
								q.Show(
									"Recover the shifted coefficient product",
									By(
										other,
										coordinates,
										wrapped,
										host,
										basis,
										shifted,
										At(readBlock, E, i, γ, q.TermAs[Complex]("δ * «pair»"))))
							})
						p.Otherwise(
							"Neither degree contributes",
							func(q *Argument, noCarry Fact) {
								zero := q.Have(
									"Every summand in the block vanishes",
									"∀j:num. j < nf_degree(E) ⇒ «terms»(«γ», i, j) = &0",
									By(
										other,
										noCarry,
										slots,
										real_int.OfNumBridge.At(ctx.Nat(0)),
										comm_ring.MulLeftZero.Read(complex_field.CommRing)))
								addition := comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)
								indices := q.TermAs[Set[Nat]]("{j:num | j < nf_degree(E)}")
								terms := q.TermAs[Fun[Nat, Complex]]("«terms»(«γ», i)")
								q.Show(
									"The sum of the block is zero",
									By(
										other,
										noCarry,
										zero,
										num_segment.FiniteBelowStrict.At(d),
										finite_sum.ModuleSumIdentity.Read(addition).At(indices, terms)))
							})
					})
			})

			integerProduct := ctx.Lemma(Statement{
				Binders: "∀E:field_ops(complex). ∀x y:complex.",
				Hypotheses: []string{
					"nf_host(E)",
					"x ∈ nf_integers(E).carrier",
					"y ∈ nf_integers(E).carrier",
				},
				Conclusion: "x * y ∈ nf_integers(E).carrier",
			}, func(a *Argument, E *Expr[FieldOps[Complex]], x, y *Expr[Complex], host, left, right Fact) {
				R := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
				a.Show(
					"Multiplication in the ring of integers agrees with complex multiplication",
					By(
						Normalized,
						host,
						left,
						right,
						number_field_places.IntegersCommRing.At(E),
						number_field_places.HostComplexArithmetic.At(E),
						comm_ring.MulIn.At(R, x, y)))
			})

			locate := ctx.Lemma(Statement{
				Binders:    "∀N d k:num.",
				Hypotheses: []string{"k < N * d"},
				Conclusion: "k = div(k, d) * d + rem(k, d) ∧ rem(k, d) < d ∧ div(k, d) < N",
			}, func(a *Argument, N, d, k *Expr[Nat], inside Fact) {
				a.Show(
					"Divide by the block size to locate the row and column",
					ByArith(inside, nat_div_mod.Division.At(k, d)))
			})

			return ctx.Theorem(headline, func(
				arg *Argument,
				E *Expr[FieldOps[Complex]],
				N *Expr[Nat],
				δ *Expr[Complex],
				a, b *Expr[Nat],
				host, shift, left, right Fact,
			) {
				chosen := arg.Conjuncts(
					GroupPremises(host, BatchBasisIntegral.At(E)),
					"The chosen basis is integral",
					"All active basis elements are algebraic integers")
				basis, entries := chosen[0], chosen[1]

				d := arg.TermAs[Nat]("nf_degree(E)")
				positions := arg.Have(
					"Each input index selects one degree and one basis element",
					"a = «slot»(«degree»(a), «index»(a)) ∧ "+
						"«index»(a) < nf_degree(E) ∧ "+
						"«degree»(a) < N ∧ "+
						"b = «slot»(«degree»(b), «index»(b)) ∧ "+
						"«index»(b) < nf_degree(E) ∧ "+
						"«degree»(b) < N",
					By(left, right, At(locate, N, d, a), At(locate, N, d, b)))
				s, r := arg.TermAs[Nat]("«degree»(a)"), arg.TermAs[Nat]("«degree»(b)")
				j, k := arg.TermAs[Nat]("«index»(a)"), arg.TermAs[Nat]("«index»(b)")
				x, y := arg.TermAs[Complex]("«coeff»(a)"), arg.TermAs[Complex]("«coeff»(b)")
				integral := arg.Have(
					"Both possible output coefficients are integers of E",
					"«pair» ∈ nf_integers(E).carrier ∧ δ * «pair» ∈ nf_integers(E).carrier",
					By(
						host,
						shift,
						positions,
						entries.At(j),
						entries.At(k),
						At(integerProduct, E, x, y),
						At(integerProduct, E, δ, arg.TermAs[Complex]("«pair»"))))
				product := arg.Have(
					"Decode the two unit vectors and multiply their monomials",
					"batch_product(N, δ, «D»(«e»(a)), «D»(«e»(b))) = «output»(«sum», «pair»)",
					By(
						positions,
						At(unitMonomial, E, N, a, s, j),
						At(unitMonomial, E, N, b, r, k),
						At(monomialProduct, N, s, r, δ, x, y)))
				arg.Do(product.Rw(), Funext())
				i := arg.FixAs[Nat]("i")
				arg.Show(
					"The decoded blocks agree with the product and both sides have zero padding",
					By(host, integral, basis, At(structureBlock, E, N, δ, a, b, i)))
			})
		}),
})}
