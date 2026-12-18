package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FactoredKernelRows: a complex matrix on rows I and columns J that factors through a finite set K,
// its entry (i, j) the sum over k ∈ K of F(i, k) · G(j, k), has at most card(K) rows whose common kernel
// is the kernel of the whole matrix: the rows of F realizing a basis of the span of its rows.
var FactoredKernelRows = factoredKernelRowsThm{family.Add(registry.ProofEntry{
	Name: "FactoredKernelRows",
	Key:  "prop_5a5aad8e7a6bf8c3",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀J:set(B). ∀K:set(D). ∀F:(A → D → complex). ∀G:(B → D → complex).",
		Hypotheses: []string{
			"finite(J)",
			"finite(K)",
		},
		Conclusion: "∃I₁:set(A). " +
			"    I₁ ⊆ I ∧ " +
			"    finite(I₁) ∧ " +
			"    card(I₁) ≤ card(K) ∧ " +
			"    (∀w:(B → complex). " +
			"        (∀i:A. " +
			"            i ∈ I₁ ⇒ " +
			"            module_sum(complex_add, " +
			"                &0, " +
			"                J, " +
			"                λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j)) = " +
			"            &0) ⇒ " +
			"        ∀i:A. " +
			"            i ∈ I ⇒ " +
			"            module_sum(complex_add, " +
			"                &0, " +
			"                J, " +
			"                λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j)) = " +
			"            &0)",
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			J *Expr[Set[B]],
			K *Expr[Set[D]],
			F *Arrow2[A, D, Complex],
			G *Arrow2[B, D, Complex],
			finiteJ, finiteK Fact,
		) {
			complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
			U, UDef := a.LetAs[module_record.ModuleOps[Complex, Fun[D, Complex]]](
				"U",
				"free_module_record(field_ring(complex_field_ops), K)")
			f, fDef := a.LetAs[Fun2[A, D, Complex]]("f", "λi:A. λk:D. COND(k ∈ K, F(i, k), &0)")
			X, XDef := a.LetAs[Set[Fun[D, Complex]]]("X", "image(f, I)")
			rowIn := a.Have(
				"each row of F, padded by zero off K, is a vector of ℂ^K",
				"∀i:A. f(i) ∈ U.carrier",
				Derive(func(b *Argument) {
					b.FixAs[A]("i")
					b.Show(
						"a function on K with complex values is a vector of ℂ^K",
						Simp(Fwd(UDef), Fwd(fDef)),
						BySets(
							Normalized,
							finiteK,
							free_module.FiniteFreeModuleMember,
							complex_field.ComplexFieldRing,
							complex_field.ComplexRingDef,
							set_basic.InUniv),
					)
				}),
			)
			rowsIn := a.Have(
				"so the rows X of F lie in ℂ^K",
				"X ⊆ U.carrier",
				BySets(Normalized, rowIn, XDef),
			)
			E, basisRows := a.ObtainAs[Set[Fun[D, Complex]]](
				"the rows X contain an independent set E of at most card(K) rows with their span",
				"∃E:set(D → complex). "+
					"    E ⊆ X ∧ "+
					"    finite(E) ∧ "+
					"    card(E) ≤ card(K) ∧ "+
					"    module_span(field_ring(complex_field_ops), U, E) = "+
					"    module_span(field_ring(complex_field_ops), U, X)",
				Simp(Fwd(UDef)),
				UDef.Rw(),
				By(
					finiteK,
					rowsIn,
					module_dimension.IndependentSpanningSubset.Inst(
						TypeBinder.BindA[Complex](), TypeBinder.BindB[D]()).At(
						a.TermAs[FieldOps[Complex]]("complex_field_ops"),
						K,
						X),
					complex_field.FieldOn),
			)
			basisParts := a.Conjuncts(
				basisRows,
				"E is drawn from the rows",
				"E is finite",
				"E has at most card(K) rows",
				"E spans the rows")
			sel, selDef := a.LetAs[Fun[Fun[D, Complex], A]]("sel", "inverse_on(I, f)")
			H, HDef := a.LetAs[Set[A]]("H", "image(sel, E)")
			representatives := a.Have(
				"each row of E is the row of F at an index of I",
				"∀y:(D → complex). y ∈ E ⇒ sel(y) ∈ I ∧ f(sel(y)) = y",
				BySets(
					Normalized,
					basisParts[0],
					XDef,
					selDef,
					functions.InverseOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[D, Complex]]()).At(I, f),
					functions.InverseOnRight.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[D, Complex]]()).At(I, f)),
			)
			HInI := a.Have(
				"so the indices H of the rows of E lie in I",
				"H ⊆ I",
				BySets(
					Normalized,
					representatives,
					HDef,
					set_basic.InImage.Inst(TypeBinder.BindA[Fun[D, Complex]](), TypeBinder.BindB[A]()).At(sel, E)),
			)
			HSmall := a.Have(
				"and there are at most card(K) of them",
				"finite(H) ∧ card(H) ≤ card(K)",
				By(
					Normalized,
					basisParts[1],
					HDef,
					basisParts[2],
					finite_set.FiniteImage.Inst(TypeBinder.BindA[Fun[D, Complex]](), TypeBinder.BindB[A]()).At(sel, E),
					cardinality.CardImageLe.Inst(TypeBinder.BindA[Fun[D, Complex]](), TypeBinder.BindB[A]()).At(sel, E),
					nat_order.LessEqTrans),
			)
			HSmallParts := a.Conjuncts(
				HSmall,
				"H is finite",
				"H has at most card(K) elements")
			a.Take(H)
			a.Show(
				"H is the set of rows",
				SplitConj(
					Case(
						"H is a finite set of at most card(K) indices in I",
						By(HInI, HSmallParts[0], HSmallParts[1]),
					),
					Case(
						"a vector w killed by the rows at H is killed by every row",
						Derive(func(b *Argument) {
							b.FixAs[Fun[B, Complex]]("w")
							killedOnH := b.Assume()

							u, uDef := b.LetAs[Fun[D, Complex]](
								"u",
								"λk:D. COND(k ∈ K, module_sum(complex_add, &0, J, λj:B. G(j, k) * w(j)), &0)")
							uIn := b.Have(
								"pairing the columns of G with w gives a vector u of ℂ^K",
								"u ∈ U.carrier",
								Simp(Fwd(UDef), Fwd(uDef)),
								BySets(
									Normalized,
									finiteK,
									free_module.FiniteFreeModuleMember,
									complex_field.ComplexFieldRing,
									complex_field.ComplexRingDef,
									set_basic.InUniv),
							)
							pairing := b.Have(
								"row i of the matrix applied to w is the pairing of the row f(i) with u",
								"∀i:A. "+
									"    module_sum(complex_add, "+
									"        &0, "+
									"        J, "+
									"        λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j)) = "+
									"    module_sum(complex_add, &0, K, λk:D. f(i, k) * u(k))",
								Derive(func(c *Argument) {
									c.FixAs[A]("i")
									distributed := c.Have(
										"w(j) distributes over the sum over K",
										Statement{
											Binders: "∀j:B.",
											Hypotheses: []string{
												"j ∈ J",
											},
											Conclusion: "module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j) = " +
												"module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k) * w(j))",
										},
										Derive(func(d *Argument) {
											d.FixAs[B]("j")
											d.Assume()
											d.Show(
												"a factor comes out of a finite sum on the right",
												By(
													finiteK,
													ring.RightDistribSumOn.Read(complexRing).AsFact().At(
														K,
														d.TermAs[Complex]("w(j)"),
														d.TermAs[Fun[D, Complex]]("λk:D. F(i, k) * G(j, k)")),
													set_basic.InUniv),
											)
										}),
									)
									summedOverJ := c.Have(
										"at every column j",
										"module_sum(complex_add, "+
											"    &0, "+
											"    J, "+
											"    λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j)) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    J, "+
											"    λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k) * w(j)))",
										By(
											distributed,
											finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
												c.TermAs[Op[Complex]]("complex_add"),
												c.TermAs[Complex]("complex_of_real(&0)"),
												J,
												c.TermAs[Fun[B, Complex]](
													"λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k)) * w(j)"),
												c.TermAs[Fun[B, Complex]](
													"λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k) * w(j))"))),
									)
									swapped := c.Have(
										"the two finite sums are exchanged",
										"module_sum(complex_add, "+
											"    &0, "+
											"    J, "+
											"    λj:B. module_sum(complex_add, &0, K, λk:D. F(i, k) * G(j, k) * w(j))) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    K, "+
											"    λk:D. module_sum(complex_add, &0, J, λj:B. F(i, k) * G(j, k) * w(j)))",
										BySets(
											Normalized,
											finiteJ,
											finiteK,
											finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)).AsFact().At(
												J,
												K,
												c.TermAs[Fun2[B, D, Complex]]("λj:B. λk:D. F(i, k) * G(j, k) * w(j)"))),
									)
									termwise := c.Have(
										"the term at k is F(i, k) · u(k)",
										Statement{
											Binders: "∀k:D.",
											Hypotheses: []string{
												"k ∈ K",
											},
											Conclusion: "(λk:D. module_sum(complex_add, &0, J, λj:B. F(i, k) * G(j, k) * w(j)))(k) = " +
												"f(i, k) * u(k)",
										},
										Derive(func(d *Argument) {
											d.FixAs[D]("k")
											kInK := d.Assume()

											regrouped := d.Have(
												"regroup each term",
												"∀j:B. j ∈ J ⇒ (λj:B. F(i, k) * G(j, k) * w(j))(j) = (λj:B. F(i, k) * (G(j, k) * w(j)))(j)",
												By(comm_monoid.Assoc.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
											)
											regroupedSum := d.Have(
												"and the sum over J",
												"module_sum(complex_add, &0, J, λj:B. F(i, k) * G(j, k) * w(j)) = "+
													"module_sum(complex_add, &0, J, λj:B. F(i, k) * (G(j, k) * w(j)))",
												By(
													regrouped,
													finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
														d.TermAs[Op[Complex]]("complex_add"),
														d.TermAs[Complex]("complex_of_real(&0)"),
														J,
														d.TermAs[Fun[B, Complex]]("λj:B. F(i, k) * G(j, k) * w(j)"),
														d.TermAs[Fun[B, Complex]]("λj:B. F(i, k) * (G(j, k) * w(j))"))),
											)
											factored := d.Have(
												"F(i, k) comes out of the sum over J",
												"F(i, k) * module_sum(complex_add, &0, J, λj:B. G(j, k) * w(j)) = "+
													"module_sum(complex_add, &0, J, λj:B. F(i, k) * (G(j, k) * w(j)))",
												By(
													finiteJ,
													ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
														J,
														d.TermAs[Complex]("F(i, k)"),
														d.TermAs[Fun[B, Complex]]("λj:B. G(j, k) * w(j)")),
													set_basic.InUniv),
											)
											d.Show(
												"which is f(i, k) · u(k) on K",
												Simp(Fwd(fDef), Fwd(uDef)),
												By(kInK, regroupedSum, factored),
											)
										}),
									)
									summedOverK := c.Have(
										"at every k ∈ K",
										"module_sum(complex_add, "+
											"    &0, "+
											"    K, "+
											"    λk:D. module_sum(complex_add, &0, J, λj:B. F(i, k) * G(j, k) * w(j))) = "+
											"module_sum(complex_add, &0, K, λk:D. f(i, k) * u(k))",
										By(
											termwise,
											finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[D]()).At(
												c.TermAs[Op[Complex]]("complex_add"),
												c.TermAs[Complex]("complex_of_real(&0)"),
												K,
												c.TermAs[Fun[D, Complex]](
													"λk:D. module_sum(complex_add, &0, J, λj:B. F(i, k) * G(j, k) * w(j))"),
												c.TermAs[Fun[D, Complex]]("λk:D. f(i, k) * u(k)"))),
									)
									c.Show(
										"chain the three equations",
										By(summedOverJ, swapped, summedOverK),
									)
								}),
							)
							basisKilled := b.Have(
								"every row of E pairs to zero with u",
								"∀e:(D → complex). e ∈ E ⇒ module_sum(complex_add, &0, K, λk:D. e(k) * u(k)) = &0",
								Derive(func(c *Argument) {
									e := c.FixAs[Fun[D, Complex]]("e")
									eInE := c.Assume()

									realized := c.Have(
										"e is the row of F at sel(e), an index in H",
										"sel(e) ∈ H ∧ f(sel(e)) = e",
										BySets(
											Normalized,
											representatives.At(e),
											eInE,
											HDef,
											set_basic.InImage.Inst(TypeBinder.BindA[Fun[D, Complex]](), TypeBinder.BindB[A]()).At(
												sel,
												E,
												c.TermAs[A]("sel(e)"))),
									)
									c.Show(
										"w is killed by the row at sel(e)",
										By(killedOnH.At(c.TermAs[A]("sel(e)")), pairing.At(c.TermAs[A]("sel(e)")), realized),
									)
								}),
							)
							basisIn := b.Have(
								"the rows of E lie in ℂ^K",
								"E ⊆ U.carrier",
								By(basisParts[0], rowsIn, set_order.SubsetTrans),
							)
							i := b.FixAs[A]("i")
							iInI := b.Assume()

							inSpan := b.Have(
								"the row f(i) lies in the span of E",
								"f(i) ∈ module_span(field_ring(complex_field_ops), U, E)",
								Derive(func(c *Argument) {
									isRow := c.Have(
										"f(i) is a row",
										"f(i) ∈ X",
										BySets(iInI, XDef),
									)
									c.Show(
										"the rows span what E spans",
										BySets(
											Normalized,
											isRow,
											basisParts[3],
											submodule.SubsetSpan.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[D, Complex]]()).At(
												b.Term("field_ring(complex_field_ops)"),
												U,
												X)),
									)
								}),
							)
							killed := b.Have(
								"a vector of the span of E pairs to zero with u, as each vector of E does",
								"module_sum(complex_add, &0, K, λk:D. f(i, k) * u(k)) = &0",
								UDef.Rw(),
								Derive(func(c *Argument) {
									spanOverComplex := c.Simplified(inSpan, Fwd(complex_field.ComplexFieldRing))
									uInCarrier := c.Simplified(uIn, Fwd(complex_field.ComplexFieldRing))
									basisInCarrier := c.Simplified(basisIn, Fwd(complex_field.ComplexFieldRing))
									c.Show(
										"pairing with u is linear",
										By(
											finiteK,
											spanOverComplex,
											uInCarrier,
											basisInCarrier,
											basisKilled,
											module_dimension.StandardPairingVanishesOnSpan.Read(complex_field.CommRingOn).AsFact().At(
												K,
												E,
												u,
												b.TermAs[Fun[D, Complex]]("f(i)"))),
									)
								}),
							)
							b.Show(
								"so the row at i kills w",
								By(pairing.At(i), killed),
							)
						}),
					),
				),
			)
		}),
})}
