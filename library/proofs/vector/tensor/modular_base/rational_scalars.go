package modular_base

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// ModularTermRational: a modular term of a tensor over the modular base, under local maps whose values lie in a
// window, is itself a modular scalar — each local value is rational, and the modular term folds them and the
// coefficients of the tensor by the ring operations of the modular base.
var ModularTermRational = modularTermRationalThm{family.Add(registry.ProofEntry{
	Name: "ModularTermRational",
	Key:  "prop_2d6def17bce46b80",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). " +
			"∀Y:site_tensor(complex, B). " +
			"∀L:(B → (num → num) → (num → num) → complex). " +
			"∀x:(B → num → num). " +
			"∀h:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"modular_maps(modular_base, S, h, L)",
		},
		Conclusion: "modular_term(S, Y, L, x) ∈ modular_base.carrier",
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			L *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]],
			x *Arrow2[B, Nat, Nat],
			h *Expr[Nat],
			onY, windowedMaps Fact,
		) {
			finiteS := a.Have(
				"the sites of Y are finitely many",
				"finite(S)",
				By(onY, site_tensor.OnFinite.At(a.TermAs[RingOps[Complex]]("field_ring(modular_base)"), S, Y)),
			)
			labelsFinite := a.Have(
				"Y has finitely many labels at each site",
				"∀s:B. finite(Y.labels(s))",
				By(
					onY,
					At(
						site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
						a.Term("field_ring(modular_base)"),
						S,
						Y)),
			)
			finiteIndices := a.Have(
				"so Y has finitely many indices",
				"finite(modular_indices(S, Y))",
				By(
					Normalized,
					finiteS,
					labelsFinite,
					tensor_local_price.ModularIndicesDef.At(S, Y),
					indexed_functions.IndexedFunctionsFinite.At(
						S,
						a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
						a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("Y.labels"))),
			)
			ring := a.Have(
				"the modular scalars form a commutative ring",
				"comm_ring_on(field_ring(modular_base))",
				By(ModularBaseField, field.RingOn.At(a.TermAs[FieldOps[Complex]]("modular_base"))),
			)
			operations := a.Conjuncts(
				a.Have(
					"its operations are those of ℂ, on the carrier of the modular base",
					"field_ring(modular_base).add = complex_add ∧ "+
						"field_ring(modular_base).zero = &0 ∧ "+
						"field_ring(modular_base).mul = complex_mul ∧ "+
						"field_ring(modular_base).one = &1 ∧ "+
						"field_ring(modular_base).carrier = modular_base.carrier",
					By(ModularBaseDef, field.FieldRingDef, field.RestrictFieldDef, complex_field.ComplexFieldOpsDef),
				),
				"its addition is that of ℂ",
				"its zero is that of ℂ",
				"its multiplication is that of ℂ",
				"its one is that of ℂ",
				"its carrier is the carrier of the modular base")
			windows := a.Unfolded(windowedMaps, ModularMapsDef)
			mapValues := a.Have(
				"the local maps take modular scalars at the sites",
				"∀i:B. ∀u v:(num → num). i ∈ S ⇒ L(i, u, v) ∈ field_ring(modular_base).carrier",
				Derive(func(b *Argument) {
					i := b.FixAs[B]("i")
					u := b.FixAs[Fun[Nat, Nat]]("u")
					v := b.FixAs[Fun[Nat, Nat]]("v")
					inS := b.Assume()
					b.Show(
						"a value in a window is a modular scalar",
						By(windows.At(i, u, v), operations[4], inS, WindowBound.At(h, b.TermAs[Complex]("L(i, u, v)"))),
					)
				}),
			)
			mulMonoid := a.Have(
				"the modular scalars form a monoid under multiplication",
				"comm_monoid_on(field_ring(modular_base).carrier, "+
					"    field_ring(modular_base).mul, "+
					"    field_ring(modular_base).one)",
				By(ring, comm_ring.MulMonoidOn.Inst[Complex]().At(a.Term("field_ring(modular_base)"))),
			)
			addMonoid := a.Have(
				"and under addition",
				"comm_monoid_on(field_ring(modular_base).carrier, "+
					"    field_ring(modular_base).add, "+
					"    field_ring(modular_base).zero)",
				By(ring, comm_ring.AddMonoidOn.Inst[Complex]().At(a.Term("field_ring(modular_base)"))),
			)
			localProducts := a.Have(
				"the product of the local values over the sites is a modular scalar",
				"∀y:(B → num → num). "+
					"    module_sum(field_ring(modular_base).mul, "+
					"        field_ring(modular_base).one, "+
					"        S, "+
					"        λi:B. L(i, x(i), y(i))) ∈ "+
					"    field_ring(modular_base).carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					factors := b.Have(
						"each factor is a modular scalar",
						"∀i:B. i ∈ S ⇒ L(i, x(i), y(i)) ∈ field_ring(modular_base).carrier",
						By(mapValues),
					)
					b.Show(
						"a finite product of modular scalars is one",
						By(
							finiteS,
							mulMonoid,
							factors,
							finite_sum.ModuleSumIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindD[B]()).At(
								b.TermAs[Set[Complex]]("field_ring(modular_base).carrier"),
								b.TermAs[Op[Complex]]("field_ring(modular_base).mul"),
								b.TermAs[Complex]("field_ring(modular_base).one"),
								S,
								b.TermAs[Fun[B, Complex]]("λi:B. L(i, x(i), y(i))"))),
					)
				}),
			)
			summands := a.Have(
				"each summand of the modular term is a modular scalar",
				Statement{
					Binders: "∀y:(B → num → num).",
					Hypotheses: []string{
						"y ∈ modular_indices(S, Y)",
					},
					Conclusion: "(λy:(B → num → num). " +
						"    field_ring(modular_base).mul(Y.coeff(y), " +
						"        module_sum(field_ring(modular_base).mul, " +
						"            field_ring(modular_base).one, " +
						"            S, " +
						"            λi:B. L(i, x(i), y(i)))))(y) ∈ " +
						"field_ring(modular_base).carrier",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					index := b.Assume()
					coefficient := b.Have(
						"the coefficient of Y at an index is a modular scalar",
						"Y.coeff(y) ∈ field_ring(modular_base).carrier",
						By(
							Normalized,
							onY,
							index,
							tensor_local_price.ModularIndicesDef.At(S, Y),
							site_tensor.OnChoiceCoeff.At(b.TermAs[RingOps[Complex]]("field_ring(modular_base)"), S, Y, y)),
					)
					b.Show(
						"so is its product with the local values",
						By(
							ring,
							coefficient,
							localProducts.At(y),
							comm_ring.MulIn.At(
								b.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								b.TermAs[Complex]("Y.coeff(y)"),
								b.TermAs[Complex](
									"module_sum(field_ring(modular_base).mul, "+
										"    field_ring(modular_base).one, "+
										"    S, "+
										"    λi:B. L(i, x(i), y(i)))"))),
					)
				}),
			)
			summed := a.Have(
				"so their finite sum is a modular scalar",
				"module_sum(field_ring(modular_base).add, "+
					"    field_ring(modular_base).zero, "+
					"    modular_indices(S, Y), "+
					"    λy:(B → num → num). "+
					"        field_ring(modular_base).mul(Y.coeff(y), "+
					"            module_sum(field_ring(modular_base).mul, "+
					"                field_ring(modular_base).one, "+
					"                S, "+
					"                λi:B. L(i, x(i), y(i))))) ∈ "+
					"field_ring(modular_base).carrier",
				By(
					finiteIndices,
					addMonoid,
					summands,
					finite_sum.ModuleSumIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindD[Fun2[B, Nat, Nat]]()).At(
						a.TermAs[Set[Complex]]("field_ring(modular_base).carrier"),
						a.TermAs[Op[Complex]]("field_ring(modular_base).add"),
						a.TermAs[Complex]("field_ring(modular_base).zero"),
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("modular_indices(S, Y)"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], Complex]](
							"λy:(B → num → num). "+
								"    field_ring(modular_base).mul(Y.coeff(y), "+
								"        module_sum(field_ring(modular_base).mul, "+
								"            field_ring(modular_base).one, "+
								"            S, "+
								"            λi:B. L(i, x(i), y(i))))"))),
			)
			term := a.Have(
				"the modular term is that sum, the operations of the modular base being those of ℂ",
				"modular_term(S, Y, L, x) = "+
					"module_sum(field_ring(modular_base).add, "+
					"    field_ring(modular_base).zero, "+
					"    modular_indices(S, Y), "+
					"    λy:(B → num → num). "+
					"        field_ring(modular_base).mul(Y.coeff(y), "+
					"            module_sum(field_ring(modular_base).mul, "+
					"                field_ring(modular_base).one, "+
					"                S, "+
					"                λi:B. L(i, x(i), y(i)))))",
				By(operations[0], operations[1], operations[2], operations[3], ModularTermDef.At(S, Y, L, x)),
			)
			a.Show(
				"the modular term is a modular scalar",
				By(operations[4], summed, term),
			)
		}),
})}

// ScaledModularTerm — one modular term, cleared of its window denominators, is a bounded integer of ℂ: a
// denominator of the coefficients together with the window denominator 2^h at every site makes it an integer,
// at most the number of indices times the coefficients' bound times the windows' bound at each site. Cleared,
// the term is a sum over the indices of a cleared coefficient times a product over the sites of cleared local
// values, each a bounded integer.
var ScaledModularTerm = scaledModularTermThm{family.Add(registry.ProofEntry{
	Name: "ScaledModularTerm",
	Key:  "prop_9c9bbbdfe11f7fca",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). " +
			"∀Y:site_tensor(complex, B). " +
			"∀L:(B → (num → num) → (num → num) → complex). " +
			"∀x:(B → num → num). " +
			"∀h:num. " +
			"∀d:complex. " +
			"∀u:real.",
		Hypotheses: []string{
			"finite(S)",
			"finite(modular_indices(S, Y))",
			"&0 ≤ u",
			"modular_maps(modular_base, S, h, L)",
			"∀y:(B → num → num). " +
				"    y ∈ modular_indices(S, Y) ⇒ " +
				"    d * Y.coeff(y) ∈ integer_image(complex_ring) ∧ |d * Y.coeff(y)| ≤ u",
		},
		Conclusion: "«scaled» ∈ integer_image(complex_ring) ∧ " +
			"|«scaled»| ≤ &card(modular_indices(S, Y)) * (u * (&2 ^ h * &2 ^ h) ^ card(S))",
		Abbrev: Abbrev{
			{Name: "scaled", Text: "d * " +
				"monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * " +
				"modular_term(S, Y, L, x)"},
			{Name: "cleared", Text: "λy:(B → num → num). " +
				"    d * Y.coeff(y) * module_sum(complex_mul, &1, S, λs:B. &(&2 ^ h) * L(s, x(s), y(s)))"},
		},
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			L *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], Complex]],
			x *Arrow2[B, Nat, Nat],
			h *Expr[Nat],
			d *Expr[Complex],
			u *Expr[Real],
			finiteS, finiteIndices, uNonnegative, windowedMaps, coefficients Fact,
		) {
			localValues := a.Have(
				"2^h clears every local value to an integer of absolute value at most 2^h · 2^h",
				Statement{
					Binders:    "∀y:(B → num → num). ∀s:B.",
					Hypotheses: []string{"s ∈ S"},
					Conclusion: "&(&2 ^ h) * L(s, x(s), y(s)) ∈ integer_image(complex_ring) ∧ " +
						"|&(&2 ^ h) * L(s, x(s), y(s))| ≤ &2 ^ h * &2 ^ h",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					b.FixAs[B]("s")
					site := b.Assume()
					b.Show(
						"a value in the window of height h is cleared by 2^h",
						By(site, windowedMaps, ModularMapsDef, ScaledWindow.At(h, b.TermAs[Complex]("L(s, x(s), y(s))"))),
					)
				}),
			)
			windowNonnegative := a.Have(
				"the window bound is nonnegative",
				"&0 ≤ &2 ^ h * &2 ^ h",
				ByArith(),
			)
			summands := a.Have(
				"so each cleared summand is an integer of absolute value at most u · (2^h · 2^h)^card(S)",
				Statement{
					Binders:    "∀y:(B → num → num).",
					Hypotheses: []string{"y ∈ modular_indices(S, Y)"},
					Conclusion: "«cleared»(y) ∈ integer_image(complex_ring) ∧ " +
						"|«cleared»(y)| ≤ u * (&2 ^ h * &2 ^ h) ^ card(S)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					index := b.Assume()
					b.Show(
						"a cleared coefficient times a product of card(S) bounded integers",
						By(
							finiteS,
							windowNonnegative,
							index,
							localValues.At(y),
							coefficients.At(y),
							IntegerFoldBounds.At(
								S,
								b.TermAs[Fun[B, Complex]]("λs:B. &(&2 ^ h) * L(s, x(s), y(s))"),
								b.TermAs[Real]("&2 ^ h * &2 ^ h")),
							IntegerProductBound.At(
								b.TermAs[Complex]("d * Y.coeff(y)"),
								b.TermAs[Complex]("module_sum(complex_mul, &1, S, λs:B. &(&2 ^ h) * L(s, x(s), y(s)))"),
								u,
								b.TermAs[Real]("(&2 ^ h * &2 ^ h) ^ card(S)"))),
					)
				}),
			)
			summandNonnegative := a.Have(
				"that bound is nonnegative",
				"&0 ≤ u * (&2 ^ h * &2 ^ h) ^ card(S)",
				ByArith(uNonnegative),
			)
			factorsOut := a.Have(
				"2^h comes out of the product over the sites as (2^h)^card(S)",
				"∀y:(B → num → num). "+
					"    d * "+
					"    monoid_pow(complex_mul, &1, &(&2 ^ h), card(S)) * "+
					"    (Y.coeff(y) * module_sum(complex_mul, &1, S, λs:B. L(s, x(s), y(s)))) = "+
					"    «cleared»(y)",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					b.Show(
						"the constant factor of the product, then a ring identity",
						ByArith(
							finiteS,
							ConstantFactorProduct.At(
								b.TermAs[Complex]("&(&2 ^ h)"),
								b.TermAs[Fun[B, Complex]]("λs:B. L(s, x(s), y(s))"),
								S)),
					)
				}),
			)
			sum := a.Have(
				"so the scaled modular term is the sum of the cleared summands",
				"«scaled» = module_sum(complex_add, &0, modular_indices(S, Y), «cleared»)",
				Simp(Fwd(ModularTermDef), Rev(factorsOut)),
				By(
					finiteIndices,
					ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(complex_field.CommRingOn)),
					set_basic.InUniv),
			)
			a.Show(
				"a sum of card(modular_indices(S, Y)) such integers",
				By(
					finiteIndices,
					summandNonnegative,
					summands,
					sum,
					IntegerFoldBounds.At(
						a.TermAs[Set[Fun2[B, Nat, Nat]]]("modular_indices(S, Y)"),
						a.TermAs[Fun[Fun2[B, Nat, Nat], Complex]]("«cleared»"),
						a.TermAs[Real]("u * (&2 ^ h * &2 ^ h) ^ card(S)"))),
			)
		}),
})}

// MatrixCommonDenominator: a finite matrix of modular scalars has a common denominator — a positive natural
// number d and an integer matrix B with d · F(i, j) = B(i, j) at every entry — the common denominator of its
// finitely many values.
var MatrixCommonDenominator = matrixCommonDenominatorThm{family.Add(registry.ProofEntry{
	Name: "MatrixCommonDenominator",
	Key:  "prop_dbeeeb41ab2aa464",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). ∀J:set(B). ∀F:(A → B → complex).",
		Hypotheses: []string{
			"finite(I)",
			"finite(J)",
			"∀i:A. ∀j:B. i ∈ I ∧ j ∈ J ⇒ F(i, j) ∈ modular_base.carrier",
		},
		Conclusion: "∃d:num. ∃B:(A → B → int). " +
			"    0 < d ∧ (∀i:A. ∀j:B. i ∈ I ∧ j ∈ J ⇒ &d * F(i, j) = &real_of_int(B(i, j)))",
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			J *Expr[Set[B]],
			F *Arrow2[A, B, Complex],
			finiteI, finiteJ, rationalEntries Fact,
		) {
			X, XDef := a.LetAs[Set[Prod[A, B]]]("X", "set_cross(I, J)")
			v, vDef := a.LetAs[Fun[Prod[A, B], Complex]]("v", "λp:prod(A, B). F(fst(p), snd(p))")
			C, CDef := a.LetAs[Set[Complex]]("C", "image(v, X)")
			finiteX := a.Have(
				"the matrix has finitely many entries",
				"finite(X)",
				By(Normalized, finiteI, finiteJ, XDef, finite_set.FiniteProduct.At(I, J)),
			)
			finiteC := a.Have(
				"so finitely many values",
				"finite(C)",
				By(Normalized, finiteX, CDef, finite_set.FiniteImage.At(v, X)),
			)
			entries := a.Have(
				"every entry is a modular scalar",
				"∀p:prod(A, B). p ∈ X ⇒ v(p) ∈ modular_base.carrier",
				Derive(func(b *Argument) {
					p := b.FixAs[Prod[A, B]]("p")
					inX := b.Assume()
					sides := b.Have(
						"its row lies in I and its column in J",
						"fst(p) ∈ I ∧ snd(p) ∈ J",
						By(Normalized, inX, XDef, set_product.InCrossProjections.At(I, J, p)),
					)
					b.Do(Simp(Fwd(vDef)))
					b.Show(
						"the entry there is a modular scalar",
						By(sides, rationalEntries.At(b.TermAs[A]("fst(p)"), b.TermAs[B]("snd(p)"))),
					)
				}),
			)
			values := a.Have(
				"so every value is a modular scalar",
				"C ⊆ modular_base.carrier",
				BySets(
					Normalized,
					entries,
					CDef,
					set_basic.InImage.Inst(TypeBinder.BindA[Prod[A, B]](), TypeBinder.BindB[Complex]()).At(v, X)),
			)
			d, denominator := a.ObtainAs[Nat](
				"the finitely many values have a common denominator d",
				"∃d:num. 0 < d ∧ (∀x:complex. x ∈ C ⇒ ∃z:int. &d * x = &real_of_int(z))",
				By(finiteC, values, CommonDenominator.At(C)),
				Named("d"),
			)
			cleared := a.Conjuncts(
				denominator,
				"d is positive",
				"d clears every value")
			numerators := a.Have(
				"each scalar has an integer numerator, chosen arbitrarily off the values",
				"∀x:complex. ∃b:int. x ∈ C ⇒ &d * x = &real_of_int(b)",
				Derive(func(b *Argument) {
					x := b.FixAs[Complex]("x")
					b.Cases(b.TermAs[Bool]("x ∈ C"))
					b.When(
						"a value has the numerator d clears it to",
						func(c *Argument, inC Fact) {
							c.Show(
								"d clears x",
								By(inC, cleared[1].At(x)),
							)
						})
					b.Otherwise(
						"any numerator serves off the values",
						func(c *Argument, outside Fact) {
							c.Take(c.TermAs[Int]("0"))
							c.Show(
								"x is no value",
								By(outside),
							)
						})
				}),
			)
			_, numerator := a.Obtain(
				"choose a numerator for every scalar",
				"∃b:(complex → int). ∀x:complex. x ∈ C ⇒ &d * x = &real_of_int(b(x))",
				By(numerators),
				Named("b"),
			)
			a.Take(d)
			a.Take(a.TermAs[Fun2[A, B, Int]]("λi:A. λj:B. b(F(i, j))"))
			a.Show(
				"d and the numerators of the entries",
				SplitConj(
					Case(
						"the denominator is positive",
						By(cleared[0]),
					),
					Case(
						"each entry is its numerator over d",
						Derive(func(b *Argument) {
							i := b.FixAs[A]("i")
							j := b.FixAs[B]("j")
							entry := b.Conjuncts(
								b.Assume(),
								"i is a row",
								"j is a column")
							inX := b.Have(
								"(i, j) indexes an entry",
								"(i, j) ∈ X",
								By(Normalized, entry[0], entry[1], XDef, set_product.InCross.At(I, J, i, j)),
							)
							isValue := b.Have(
								"its entry is a value",
								"v((i, j)) ∈ C",
								BySets(inX, CDef),
							)
							atEntry := b.Have(
								"the entry at (i, j) is F(i, j)",
								"v((i, j)) = F(i, j)",
								By(vDef, pairs.Fst, pairs.Snd),
							)
							b.Show(
								"d clears F(i, j) to its numerator",
								By(atEntry, isValue, numerator.At(b.TermAs[Complex]("F(i, j)"))),
							)
						}),
					),
				),
			)
		}),
})}

// ClearedMatrixInverse: a matrix M with an inverse N, both with entries in the modular base, clears to
// integers — common denominators d₀ of M and d₁ of N make B₀ = d₀ M and B₁ = d₁ N integral, and B₁ inverts B₀
// up to the scalar q = d₀ d₁.
var ClearedMatrixInverse = clearedMatrixInverseThm{family.Add(registry.ProofEntry{
	Name: "ClearedMatrixInverse",
	Key:  "prop_6f7572c726870481",
	Build: family.Theorem(Statement{
		Binders: "∀E:set(A). ∀K:set(D). ∀M:(A → D → complex). ∀N:(D → A → complex).",
		Hypotheses: []string{
			"finite(E)",
			"finite(K)",
			"∀u:A. ∀v:D. u ∈ E ∧ v ∈ K ⇒ M(u, v) ∈ modular_base.carrier",
			"∀v:D. ∀u:A. v ∈ K ∧ u ∈ E ⇒ N(v, u) ∈ modular_base.carrier",
			"∀u w:A. " +
				"    u ∈ E ∧ w ∈ E ⇒ " +
				"    module_sum(complex_add, &0, K, λv:D. N(v, u) * M(w, v)) = " +
				"    COND(u = w, complex_of_real(&1), &0)",
		},
		Conclusion: "∃d q:num. ∃B₀:(A → D → int). ∃B₁:(D → A → int). " +
			"    0 < d ∧ " +
			"    0 < q ∧ " +
			"    (∀u:A. ∀v:D. u ∈ E ∧ v ∈ K ⇒ &d * M(u, v) = &real_of_int(B₀(u, v))) ∧ " +
			"    (∀u w:A. " +
			"        u ∈ E ∧ w ∈ E ⇒ " +
			"        module_sum(complex_add, " +
			"            &0, " +
			"            K, " +
			"            λv:D. complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = " +
			"        COND(u = w, complex_of_real(&q), &0))",
	},
		func(
			arg *Argument,
			E *Expr[Set[A]],
			K *Expr[Set[D]],
			M *Arrow2[A, D, Complex],
			N *Arrow2[D, A, Complex],
			finiteE, finiteK, rational, inverseRational, inverse Fact,
		) {
			complexRing := comm_ring.RingOn.Read(complex_field.CommRingOn)
			minorDenominator, minorInteger, minorClearing := arg.Obtain2As[Nat, Fun2[A, D, Int]](
				"a common denominator d₀ clears M to integers B₀",
				"∃d₀:num. ∃B₀:(A → D → int). "+
					"    0 < d₀ ∧ (∀u:A. ∀v:D. u ∈ E ∧ v ∈ K ⇒ &d₀ * M(u, v) = &real_of_int(B₀(u, v)))",
				By(finiteE, finiteK, rational, MatrixCommonDenominator.At(E, K, M)),
				Named("d₀", "B₀"),
			)
			minorCleared := arg.Conjuncts(
				minorClearing,
				"d₀ is positive",
				"d₀ clears M to B₀")
			_, inverseInteger, inverseClearing := arg.Obtain2As[Nat, Fun2[D, A, Int]](
				"and a common denominator d₁ clears N to integers B₁",
				"∃d₁:num. ∃B₁:(D → A → int). "+
					"    0 < d₁ ∧ (∀v:D. ∀u:A. v ∈ K ∧ u ∈ E ⇒ &d₁ * N(v, u) = &real_of_int(B₁(v, u)))",
				By(finiteK, finiteE, inverseRational, MatrixCommonDenominator.At(K, E, N)),
				Named("d₁", "B₁"),
			)
			inverseCleared := arg.Conjuncts(
				inverseClearing,
				"d₁ is positive",
				"d₁ clears N to B₁")
			scale, qDef := arg.LetAs[Nat]("q", "d₀ * d₁")
			qPositive := arg.Have(
				"the scalar q = d₀ d₁ is positive",
				"0 < q",
				ByArith(minorCleared[0], inverseCleared[0], qDef),
			)
			scalarQ := arg.Have(
				"and is the product of the denominators in ℂ",
				"complex_of_real(&q) = complex_of_real(&d₀) * &d₁",
				By(qDef, complex_field.OfRealMul, real_construction.OfNumMul),
			)
			clearedInverse := arg.Have(
				"so B₁ pairs with B₀ to q times the identity",
				Statement{
					Binders: "∀u w:A.",
					Hypotheses: []string{
						"u ∈ E",
						"w ∈ E",
					},
					Conclusion: "module_sum(complex_add, " +
						"    &0, " +
						"    K, " +
						"    λv:D. complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = " +
						"COND(u = w, complex_of_real(&q), &0)",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					w := b.FixAs[A]("w")
					inE := b.Conjuncts(
						b.Assume(),
						"u is a row index",
						"w is a row index")
					termwise := b.Have(
						"each term B₁(v, u) B₀(w, v) is q times N(v, u) M(w, v)",
						Statement{
							Binders: "∀v:D.",
							Hypotheses: []string{
								"v ∈ K",
							},
							Conclusion: "complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v)) = " +
								"&q * (N(v, u) * M(w, v))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[D]("v")
							inK := c.Assume()
							minorEntry := c.Have(
								"d₀ clears M(w, v) to B₀(w, v)",
								"complex_of_real(&d₀) * M(w, v) = complex_of_real(real_of_int(B₀(w, v)))",
								By(minorCleared[1].At(w, v), inE[1], inK),
							)
							inverseEntry := c.Have(
								"d₁ clears N(v, u) to B₁(v, u)",
								"&d₁ * N(v, u) = &real_of_int(B₁(v, u))",
								By(inverseCleared[1].At(v, u), inK, inE[0]),
							)
							c.Show(
								"multiply the two cleared entries",
								By(
									Normalized,
									scalarQ,
									minorEntry,
									inverseEntry,
									At(
										comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)),
										c.TermAs[Complex]("complex_of_real(&d₁)"),
										c.TermAs[Complex]("N(v, u)"),
										c.TermAs[Complex]("complex_of_real(&d₀)"),
										c.TermAs[Complex]("M(w, v)")),
									At(
										comm_monoid.Comm.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)),
										c.TermAs[Complex]("complex_of_real(&d₀)"),
										c.TermAs[Complex]("complex_of_real(&d₁)"))),
							)
						}),
					)
					rescaled := b.Have(
						"so the integer pairing is the sum of q times the terms of N M",
						"module_sum(complex_add, "+
							"    &0, "+
							"    K, "+
							"    λv:D. complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))) = "+
							"module_sum(complex_add, &0, K, λv:D. &q * (N(v, u) * M(w, v)))",
						By(
							termwise,
							At(
								finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[D]()),
								b.TermAs[Op[Complex]]("complex_add"),
								b.TermAs[Complex]("complex_of_real(&0)"),
								K,
								b.TermAs[Fun[D, Complex]]("λv:D. complex_of_real(real_of_int(B₁(v, u))) * &real_of_int(B₀(w, v))"),
								b.TermAs[Fun[D, Complex]]("λv:D. &q * (N(v, u) * M(w, v))"))),
					)
					pulled := b.Have(
						"q comes out of the sum",
						"module_sum(complex_add, &0, K, λv:D. &q * (N(v, u) * M(w, v))) = "+
							"&q * module_sum(complex_add, &0, K, λv:D. N(v, u) * M(w, v))",
						By(
							finiteK,
							ring.LeftDistribSumOn.Read(complexRing).AsFact().At(
								K,
								b.TermAs[Complex]("complex_of_real(&q)"),
								b.TermAs[Fun[D, Complex]]("λv:D. N(v, u) * M(w, v)")),
							set_basic.InUniv),
					)
					pairing := b.Have(
						"and N M is the identity",
						"module_sum(complex_add, &0, K, λv:D. N(v, u) * M(w, v)) = COND(u = w, complex_of_real(&1), &0)",
						By(inverse.At(u, w), inE[0], inE[1]),
					)
					b.Cases(b.TermAs[Bool]("u = w"))
					b.When(
						"on the diagonal the pairing is q",
						func(c *Argument, same Fact) {
							c.Show(
								"q times one",
								Simp(Fwd(rescaled), Fwd(pulled), Fwd(pairing)),
								ByArith(Normalized, same, complex_field.OfRealMul),
							)
						})
					b.Otherwise(
						"off the diagonal it is zero",
						func(c *Argument, different Fact) {
							c.Show(
								"q times zero",
								Simp(Fwd(rescaled), Fwd(pulled), Fwd(pairing)),
								ByArith(Normalized, different, complex_field.OfRealMul),
							)
						})
				}),
			)
			arg.Take(minorDenominator)
			arg.Take(scale)
			arg.Take(minorInteger)
			arg.Take(inverseInteger)
			arg.Show(
				"take d₀, q, B₀ and B₁",
				By(minorCleared[0], qPositive, minorCleared[1], clearedInverse),
			)
		}),
})}
