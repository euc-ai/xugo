package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitCutRank: the unit tensor splits across every cut into one separated term.
var UnitCutRank = unitCutRankThm{family.Add(registry.ProofEntry{
	Name: "UnitCutRank",
	Key:  "prop_2042ee4c39e7fa7f",
	Build: family.Theorem("∀S U:set(B). modular_cut(S, U, site_unit(complex_ring), 1)",
		func(a *Argument, S, U *Expr[Set[B]]) {
			one := a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
				"λi:num. λx:(B → num → num). complex_of_real(&1)")
			a.Do(Simp(Fwd(ModularCutDef)))
			a.Take(one)
			a.Take(one)
			a.FixAs[Fun2[B, Nat, Nat]]("x")
			index := a.Assume()

			unitLabel := a.Simplified(
				index,
				Fwd(tensor_local_price.ModularIndicesDef),
				Fwd(site_tensor.SiteUnitDef),
			)
			zeroAt := a.Have(
				"the unit tensor labels every site by zero alone",
				"∀s:B. x(s) = λk:num. 0",
				Derive(func(b *Argument) {
					b.FixAs[B]("s")
					b.Cases(b.TermAs[Bool]("s ∈ S"))
					b.When(
						"on S the unit's one label is zero",
						func(c *Argument, inS Fact) {
							c.Show(
								"x(s) is that label",
								BySets(Normalized, unitLabel, inS, indexed_functions.IndexedFunctionsCoordinate))
						})
					b.Otherwise(
						"off S an index is zero",
						func(c *Argument, outS Fact) {
							c.Show(
								"x(s) is the padding",
								By(unitLabel, outS, indexed_functions.IndexedFunctionsInactive))
						})
				}),
			)
			zeroWord := a.Have(
				"so x is the zero word",
				"x = λs:B. λk:num. 0",
				By(zeroAt),
			)
			oneTerm := a.Have(
				"the sum below one has the one term at 0",
				"module_sum(complex_add, &0, {i:num | i < suc(0)}, λi:num. complex_of_real(&1) * &1) = "+
					"complex_of_real(&0) + complex_of_real(&1) * &1",
				Derive(func(b *Argument) {
					single := b.Have(
						"the numbers below one are {0}",
						"{i:num | i < suc(0)} = {0}",
						BySets(Normalized, num_segment.BelowStrictClauses),
					)
					b.Do(Simp(Fwd(single)))
					atZero := b.Have(
						"a sum over {0} is its term at 0",
						"module_sum(complex_add, &0, {0}, λi:num. complex_of_real(&1) * &1) = complex_of_real(&1) * &1",
						BySets(
							Normalized,
							At(
								finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								a.TermAs[Set[Nat]]("{0}"),
								a.TermAs[Nat]("0"),
								a.TermAs[Fun[Nat, Complex]]("λi:num. complex_of_real(&1) * &1")),
							At(set_order.SubsetRefl.Inst[Nat](), a.TermAs[Set[Nat]]("{0}")),
							At(set_basic.InSing.Inst[Nat](), a.TermAs[Nat]("0"), a.TermAs[Nat]("0"))),
					)
					b.Show(
						"zero adds nothing",
						BySets(
							Normalized,
							atZero,
							At(
								comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								a.TermAs[Complex]("complex_of_real(&1) * &1"))),
					)
				}),
			)
			isOne := a.Have(
				"which is one",
				"module_sum(complex_add, &0, {i:num | i < 1}, λi:num. complex_of_real(&1) * &1) = &1",
				ByArith(Normalized, oneTerm, complex_field.OfRealAdd, complex_field.OfRealMul),
			)
			a.Show(
				"the coefficient of the unit at the zero word is one, a single separated term",
				By(zeroWord, isOne),
			)
		}),
})}

// ProductCutRank: cut ranks multiply under the tensor product — if V splits across the cut U into r separated
// terms and W into t, their product splits into the r · t products of a term of each, listed by the numbers
// below r · t.
var ProductCutRank = productCutRankThm{family.Add(registry.ProofEntry{
	Name: "ProductCutRank",
	Key:  "prop_c0881049a478405b",
	Build: family.Sections(Statement{
		Binders: "∀S U:set(B). ∀V W:site_tensor(complex, B). ∀r t:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, V)",
			"site_tensor_on(field_ring(modular_base), S, W)",
			"modular_cut(S, U, V, r)",
			"modular_cut(S, U, W, t)",
		},
		Conclusion: "modular_cut(S, U, site_product(complex_ring, V, W), r * t)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Reading the coordinates 2k + d of a word commutes with padding it by zero on either side of the cut.
			paddingCommutes := ctx.Lemma("∀U:set(B). ∀x:(B → num → num). ∀d:num. "+
				"    (λs:B. λk:num. COND(s ∈ U, x(s), λl:num. 0, 2 * k + d)) = "+
				"    (λs:B. COND(s ∈ U, λk:num. x(s, 2 * k + d), λl:num. 0)) ∧ "+
				"    (λs:B. λk:num. COND(s ∈ U, λl:num. 0, x(s), 2 * k + d)) = "+
				"    λs:B. COND(s ∈ U, λl:num. 0, λk:num. x(s, 2 * k + d))",
				func(a *Argument, U *Expr[Set[B]], x *Arrow2[B, Nat, Nat], d *Expr[Nat]) {
					a.Show(
						"both paddings commute with reading the coordinates 2k + d",
						SplitConj(
							Case(
								"on U the first padding keeps x(s), off U it is zero, before and after",
								Funext(),
								Derive(func(b *Argument) {
									b.FixAs[B]("s")
									b.Cases(b.TermAs[Bool]("s ∈ U"))
									b.When(
										"on U both sides read x(s, 2k + d)",
										func(c *Argument, inU Fact) {
											c.Show(
												"the condition holds",
												By(inU))
										})
									b.Otherwise(
										"off U both sides are zero",
										func(c *Argument, outU Fact) {
											c.Show(
												"the condition fails",
												By(outU))
										})
								}),
							),
							Case(
								"the second padding, zero on U, likewise",
								Funext(),
								Derive(func(b *Argument) {
									b.FixAs[B]("s")
									b.Cases(b.TermAs[Bool]("s ∈ U"))
									b.When(
										"on U both sides are zero",
										func(c *Argument, inU Fact) {
											c.Show(
												"the condition holds",
												By(inU))
										})
									b.Otherwise(
										"off U both sides read x(s, 2k + d)",
										func(c *Argument, outU Fact) {
											c.Show(
												"the condition fails",
												By(outU))
										})
								}),
							),
						),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					S, U *Expr[Set[B]],
					V, W *Expr[SiteTensor[Complex, B]],
					r, t *Expr[Nat],
					onV, onW, cutV, cutW Fact,
				) {
					_, _, firstSplit := a.Unpack2As[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						a.Simplified(cutV, Fwd(ModularCutDef)),
						"firstLeftFactor",
						"firstRightFactor",
					)
					_, _, secondSplit := a.Unpack2As[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						a.Simplified(cutW, Fwd(ModularCutDef)),
						"secondLeftFactor",
						"secondRightFactor",
					)
					rectangle := a.Have(
						"the pairs of term indices form a rectangle of r · t pairs",
						"has_size(set_cross({i:num | i < r}, {i:num | i < t}), r * t)",
						By(
							At(num_segment.HasSizeBelowStrict, r),
							At(num_segment.HasSizeBelowStrict, t),
							At(
								cardinality.HasSizeProduct.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								a.TermAs[Set[Nat]]("{i:num | i < r}"),
								a.TermAs[Set[Nat]]("{i:num | i < t}"),
								r,
								t)),
					)
					e, numbering := a.ObtainAs[Fun[Nat, Prod[Nat, Nat]]](
						"number the pairs one-to-one by the numbers below r · t",
						"∃e:(num → prod(num, num)). "+
							"    (∀i:num. i < r * t ⇒ e(i) ∈ set_cross({i:num | i < r}, {i:num | i < t})) ∧ "+
							"    (∀p:prod(num, num). "+
							"        p ∈ set_cross({i:num | i < r}, {i:num | i < t}) ⇒ ∃i:num. i < r * t ∧ e(i) = p) ∧ "+
							"    injective_on({i:num | i < r * t}, e)",
						By(
							rectangle,
							cardinality.HasSizeDef,
							num_segment.FiniteEnumeration.At(
								a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < r}, {i:num | i < t})"))),
					)
					listing := a.Have(
						"so e lists the pairs",
						"injective_on({i:num | i < r * t}, e) ∧ "+
							"image(e, {i:num | i < r * t}) = set_cross({i:num | i < r}, {i:num | i < t})",
						BySets(numbering),
					)
					ring := a.Have(
						"the modular scalars form a commutative ring",
						"comm_ring_on(field_ring(modular_base))",
						By(At(field.RingOn.Inst[Complex](), a.TermAs[FieldOps[Complex]]("modular_base")), ModularBaseField),
					)
					subring := a.Have(
						"the modular ring is the rational subring of ℂ",
						"field_ring(modular_base) = restrict_ring(complex_ring, rational_image(complex_field_ops))",
						By(
							ModularBaseDef,
							At(
								field.RestrictFieldRing.Inst[Complex](),
								a.TermAs[FieldOps[Complex]]("complex_field_ops"),
								a.TermAs[Set[Complex]]("rational_image(complex_field_ops)")),
							complex_field.ComplexFieldRing),
					)
					sameProduct := a.Have(
						"so the product over the modular ring is the product over ℂ",
						"site_product(field_ring(modular_base), V, W) = site_product(complex_ring, V, W)",
						Simp(Fwd(subring), Fwd(site_tensor.SiteProductDef), Fwd(module_record.RestrictRingDef)),
						Basic(),
					)
					onProduct := a.Have(
						"the product is a tensor on S over the modular ring",
						"site_tensor_on(field_ring(modular_base), S, site_product(complex_ring, V, W))",
						By(
							Normalized,
							ring,
							onV,
							onW,
							sameProduct,
							At(
								site_tensor.ProductOn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
								a.Term("field_ring(modular_base)"),
								S,
								V,
								W)),
					)
					a.Do(Simp(Fwd(ModularCutDef)))
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    firstLeftFactor(fst(e(i)), λs:B. λk:num. x(s, 2 * k)) * " +
							"    secondLeftFactor(snd(e(i)), λs:B. λk:num. x(s, 2 * k + 1))"))
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    firstRightFactor(fst(e(i)), λs:B. λk:num. x(s, 2 * k)) * " +
							"    secondRightFactor(snd(e(i)), λs:B. λk:num. x(s, 2 * k + 1))"))
					x := a.FixAs[Fun2[B, Nat, Nat]]("x")
					index := a.Assume()

					labelled := a.Have(
						"an index of the product takes a label of the product at every site",
						"∀s:B. x(s) ∈ site_product(complex_ring, V, W).labels(s)",
						By(
							onProduct,
							index,
							At(
								tensor_local_price.ModularIndexMembership.Inst[B](),
								a.Term("field_ring(modular_base)"),
								S,
								a.TermAs[SiteTensor[Complex, B]]("site_product(complex_ring, V, W)"),
								x)),
					)
					splitWord := a.Have(
						"so it splits into a word of V and a word of W, its coefficient their product",
						"(∀s:B. (λk:num. x(s, 2 * k)) ∈ V.labels(s)) ∧ "+
							"(∀s:B. (λk:num. x(s, 2 * k + 1)) ∈ W.labels(s)) ∧ "+
							"site_product(complex_ring, V, W).coeff(x) = "+
							"V.coeff(λs:B. λk:num. x(s, 2 * k)) * W.coeff(λs:B. λk:num. x(s, 2 * k + 1))",
						By(labelled, At(ProductLabelCoefficient.Inst[B](), V, W, x)),
					)
					split := a.Conjuncts(
						splitWord,
						"its even coordinates are labels of V",
						"its odd coordinates are labels of W",
						"its coefficient is the product of their coefficients")
					y, yDef := a.LetAs[Fun2[B, Nat, Nat]]("y", "λs:B. λk:num. x(s, 2 * k)")
					z, zDef := a.LetAs[Fun2[B, Nat, Nat]]("z", "λs:B. λk:num. x(s, 2 * k + 1)")
					yIndex := a.Have(
						"the even coordinates y are an index of V",
						"y ∈ modular_indices(S, V)",
						By(
							onV,
							yDef,
							split[0],
							At(
								tensor_local_price.ModularIndexMembership.Inst[B](), a.Term("field_ring(modular_base)"), S, V, y)),
					)
					zIndex := a.Have(
						"the odd coordinates z are an index of W",
						"z ∈ modular_indices(S, W)",
						By(
							onW,
							zDef,
							split[1],
							At(
								tensor_local_price.ModularIndexMembership.Inst[B](), a.Term("field_ring(modular_base)"), S, W, z)),
					)
					firstTerms := a.Have(
						"the coefficient of V at y is its sum of r separated terms",
						"V.coeff(y) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r}, "+
							"    λi:num. "+
							"        firstLeftFactor(i, λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
							"        firstRightFactor(i, λs:B. COND(s ∈ U, λk:num. 0, y(s))))",
						By(firstSplit.At(y), yIndex),
					)
					secondTerms := a.Have(
						"and that of W at z its sum of t",
						"W.coeff(z) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < t}, "+
							"    λi:num. "+
							"        secondLeftFactor(i, λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
							"        secondRightFactor(i, λs:B. COND(s ∈ U, λk:num. 0, z(s))))",
						By(secondSplit.At(z), zIndex),
					)
					overPairs := a.Have(
						"their product is the sum over pairs of terms",
						"site_product(complex_ring, V, W).coeff(x) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross({i:num | i < r}, {i:num | i < t}), "+
							"    λp:prod(num, num). "+
							"        firstLeftFactor(fst(p), λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
							"        firstRightFactor(fst(p), λs:B. COND(s ∈ U, λk:num. 0, y(s))) * "+
							"        (secondLeftFactor(snd(p), λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
							"            secondRightFactor(snd(p), λs:B. COND(s ∈ U, λk:num. 0, z(s)))))",
						By(
							split[2],
							firstTerms,
							secondTerms,
							At(num_segment.FiniteBelowStrict, r),
							At(num_segment.FiniteBelowStrict, t),
							complex_field.SumTimesSum.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()).At(
								a.TermAs[Set[Nat]]("{i:num | i < r}"),
								a.TermAs[Set[Nat]]("{i:num | i < t}"),
								a.TermAs[Fun[Nat, Complex]](
									"λi:num. "+
										"    firstLeftFactor(i, λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
										"    firstRightFactor(i, λs:B. COND(s ∈ U, λk:num. 0, y(s)))"),
								a.TermAs[Fun[Nat, Complex]](
									"λi:num. "+
										"    secondLeftFactor(i, λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
										"    secondRightFactor(i, λs:B. COND(s ∈ U, λk:num. 0, z(s)))"))),
					)
					listed := a.Have(
						"listed by the numbers below r · t",
						"module_sum(complex_add, "+
							"    &0, "+
							"    set_cross({i:num | i < r}, {i:num | i < t}), "+
							"    λp:prod(num, num). "+
							"        firstLeftFactor(fst(p), λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
							"        firstRightFactor(fst(p), λs:B. COND(s ∈ U, λk:num. 0, y(s))) * "+
							"        (secondLeftFactor(snd(p), λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
							"            secondRightFactor(snd(p), λs:B. COND(s ∈ U, λk:num. 0, z(s))))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r * t}, "+
							"    λi:num. "+
							"        firstLeftFactor(fst(e(i)), λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
							"        firstRightFactor(fst(e(i)), λs:B. COND(s ∈ U, λk:num. 0, y(s))) * "+
							"        (secondLeftFactor(snd(e(i)), λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
							"            secondRightFactor(snd(e(i)), λs:B. COND(s ∈ U, λk:num. 0, z(s)))))",
						BySets(
							Normalized,
							listing,
							At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("r * t")),
							At(
								finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
								a.TermAs[Set[Nat]]("{i:num | i < r * t}"),
								e,
								a.TermAs[Fun[Prod[Nat, Nat], Complex]](
									"λp:prod(num, num). "+
										"    firstLeftFactor(fst(p), λs:B. COND(s ∈ U, y(s), λk:num. 0)) * "+
										"    firstRightFactor(fst(p), λs:B. COND(s ∈ U, λk:num. 0, y(s))) * "+
										"    (secondLeftFactor(snd(p), λs:B. COND(s ∈ U, z(s), λk:num. 0)) * "+
										"        secondRightFactor(snd(p), λs:B. COND(s ∈ U, λk:num. 0, z(s))))"))),
					)
					evenPadding := a.Have(
						"padding commutes with reading the even coordinates",
						"(λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j)) = (λs:B. COND(s ∈ U, y(s), λl:num. 0)) ∧ "+
							"(λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j)) = λs:B. COND(s ∈ U, λl:num. 0, y(s))",
						By(yDef, At(paddingCommutes, U, x, a.TermAs[Nat]("0")), nat_arith.AddZero),
					)
					oddPadding := a.Have(
						"and the odd ones",
						"(λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j + 1)) = "+
							"(λs:B. COND(s ∈ U, z(s), λl:num. 0)) ∧ "+
							"(λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j + 1)) = λs:B. COND(s ∈ U, λl:num. 0, z(s))",
						By(zDef, At(paddingCommutes, U, x, a.TermAs[Nat]("1"))),
					)
					termwise := a.Have(
						"each term regroups into a left factor of the padded word times a right factor",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ {i:num | i < r * t}",
							},
							Conclusion: "(λi:num. " +
								"    firstLeftFactor(fst(e(i)), λs:B. COND(s ∈ U, y(s), λl:num. 0)) * " +
								"    firstRightFactor(fst(e(i)), λs:B. COND(s ∈ U, λl:num. 0, y(s))) * " +
								"    (secondLeftFactor(snd(e(i)), λs:B. COND(s ∈ U, z(s), λl:num. 0)) * " +
								"        secondRightFactor(snd(e(i)), λs:B. COND(s ∈ U, λl:num. 0, z(s)))))(i) = " +
								"(λi:num. " +
								"    firstLeftFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j)) * " +
								"    secondLeftFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j + 1)) * " +
								"    (firstRightFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j)) * " +
								"        secondRightFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j + 1))))(i)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"interchange the middle factors",
								By(
									evenPadding,
									oddPadding,
									comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
							)
						}),
					)
					regrouped := a.Have(
						"so the listed sum is the sum of the r · t separated terms at x",
						"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r * t}, "+
							"    λi:num. "+
							"        firstLeftFactor(fst(e(i)), λs:B. COND(s ∈ U, y(s), λl:num. 0)) * "+
							"        firstRightFactor(fst(e(i)), λs:B. COND(s ∈ U, λl:num. 0, y(s))) * "+
							"        (secondLeftFactor(snd(e(i)), λs:B. COND(s ∈ U, z(s), λl:num. 0)) * "+
							"            secondRightFactor(snd(e(i)), λs:B. COND(s ∈ U, λl:num. 0, z(s))))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    {i:num | i < r * t}, "+
							"    λi:num. "+
							"        firstLeftFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j)) * "+
							"        secondLeftFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j + 1)) * "+
							"        (firstRightFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j)) * "+
							"            secondRightFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j + 1))))",
						By(
							termwise,
							Where(finite_sum.ModuleSumCongruence, "s", a.TermAs[Set[Nat]]("{i:num | i < r * t}")).Where(
								"F",
								a.TermAs[Fun[Nat, Complex]]("λi:num. "+
									"    firstLeftFactor(fst(e(i)), λs:B. COND(s ∈ U, y(s), λl:num. 0)) * "+
									"    firstRightFactor(fst(e(i)), λs:B. COND(s ∈ U, λl:num. 0, y(s))) * "+
									"    (secondLeftFactor(snd(e(i)), λs:B. COND(s ∈ U, z(s), λl:num. 0)) * "+
									"        secondRightFactor(snd(e(i)), λs:B. COND(s ∈ U, λl:num. 0, z(s))))")).Where(
								"G",
								a.TermAs[Fun[Nat, Complex]]("λi:num. "+
									"    firstLeftFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j)) * "+
									"    secondLeftFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, x(s), λl:num. 0, 2 * j + 1)) * "+
									"    (firstRightFactor(fst(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j)) * "+
									"        secondRightFactor(snd(e(i)), λs:B. λj:num. COND(s ∈ U, λl:num. 0, x(s), 2 * j + 1)))"))),
					)
					a.Show(
						"the coefficient of the product at x is the sum of the r · t products of terms",
						Simp(Fwd(yDef), Fwd(zDef)),
						By(overPairs, regrouped, listed),
					)
				})
		}),
})}

// PowerCutRank: if Y splits across the cut U into r separated terms, its n-th power splits into r^n — by
// induction on n, from the unit and the product.
var PowerCutRank = powerCutRankThm{family.Add(registry.ProofEntry{
	Name: "PowerCutRank",
	Key:  "prop_b2c4612f87ea7fd2",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀Y:site_tensor(complex, B). ∀r n:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"modular_cut(S, U, Y, r)",
		},
		Conclusion: "modular_cut(S, U, modular_power(Y, n), r ^ n)",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			r *Expr[Nat],
			onY, cutY Fact,
		) {
			n := a.Binder("n")
			a.Induct(n)
			a.Base(
				"the zeroth power is the unit, of cut rank one",
				func(b *Argument) {
					b.Show(
						"a power of exponent zero is the unit",
						Simp(Fwd(ModularPowerDef), Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)),
						By(At(UnitCutRank.Inst[B](), S, U)),
					)
				})
			a.Step(
				"one more factor multiplies the cut rank by r",
				func(b *Argument, cutPower Fact) {
					onPower := b.Have(
						"the power is a tensor on S",
						"site_tensor_on(field_ring(modular_base), S, modular_power(Y, n))",
						By(onY, At(ModularPowerOn, S, Y, n)),
					)
					cutProduct := b.Have(
						"so its product with Y splits into r · r^n terms",
						"modular_cut(S, U, site_product(complex_ring, Y, modular_power(Y, n)), r * r ^ n)",
						By(
							onY,
							onPower,
							cutY,
							cutPower,
							At(
								ProductCutRank.Inst[B](),
								S,
								U,
								Y,
								b.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
								r,
								b.TermAs[Nat]("r ^ n"))),
					)
					b.Show(
						"the next power is that product",
						Simp(Fwd(ModularPowerDef), Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)),
						By(Normalized, cutProduct, At(ModularPowerDef.Inst[B](), Y, n)),
					)
				})
		}),
})}

// CutProductSplit: a product over the sites S of local factors, each reading x and the join of u on the cut U
// with v off it, is the product over U of the factors reading x restricted to U and u, times the product over
// S ∖ U of those reading x restricted off U and v.
var CutProductSplit = cutProductSplitThm{family.Add(registry.ProofEntry{
	Name: "CutProductSplit",
	Key:  "prop_b32b78713a8e651f",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀z:A. ∀L:(B → A → A → complex). ∀x u v:(B → A).",
		Hypotheses: []string{
			"finite(S)",
			"U ⊆ S",
		},
		Conclusion: "module_sum(complex_mul, &1, S, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))) = " +
			"module_sum(complex_mul, &1, U, λj:B. L(j, normalize_on(U, z, x, j), u(j))) * " +
			"module_sum(complex_mul, &1, S ∖ U, λj:B. L(j, normalize_on(S ∖ U, z, x, j), v(j)))",
	},
		func(
			a *Argument,
			S, U *Expr[Set[B]],
			z *Expr[A],
			L *Expr[Fun3[B, A, A, Complex]],
			x, u, v *Arrow[B, A],
			finiteS, UInS Fact,
		) {
			sides := a.Conjuncts(
				a.Have(
					"the cut and its complement are finite, disjoint, and make up S",
					"finite(U) ∧ finite(S ∖ U) ∧ disjoint(U, S ∖ U) ∧ U ∪ (S ∖ U) = S",
					BySets(Normalized, finiteS, UInS, finite_set.FiniteSubset, finite_set.FiniteDiff),
				),
				"U is finite",
				"S ∖ U is finite",
				"they are disjoint",
				"they make up S")
			split := a.Have(
				"so the product over S is the product over U times the product over S ∖ U",
				"module_sum(complex_mul, &1, S, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))) = "+
					"module_sum(complex_mul, &1, U, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))) * "+
					"module_sum(complex_mul, &1, S ∖ U, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j))))",
				BySets(
					Normalized,
					sides[0],
					sides[1],
					sides[3],
					At(
						finite_sum.ModuleSumDisjointUnion.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
						U,
						a.TermAs[Set[B]]("S ∖ U"),
						a.TermAs[Fun[B, Complex]]("λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))"))),
			)
			onCut := a.Have(
				"on U the factors read x restricted to U and u",
				Statement{
					Binders: "∀j:B.",
					Hypotheses: []string{
						"j ∈ U",
					},
					Conclusion: "(λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j))))(j) = " +
						"(λj:B. L(j, normalize_on(U, z, x, j), u(j)))(j)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[B]("j")
					jInU := b.Assume()
					b.Show(
						"the restriction to U keeps x(j) there",
						By(
							Normalized,
							jInU,
							At(functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()), U, z, x, j)),
					)
				}),
			)
			cutProduct := a.Have(
				"so does the product over U",
				"module_sum(complex_mul, &1, U, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))) = "+
					"module_sum(complex_mul, &1, U, λj:B. L(j, normalize_on(U, z, x, j), u(j)))",
				By(
					onCut,
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
						a.TermAs[Op[Complex]]("complex_mul"),
						a.TermAs[Complex]("complex_of_real(&1)"),
						U,
						a.TermAs[Fun[B, Complex]]("λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))"),
						a.TermAs[Fun[B, Complex]]("λj:B. L(j, normalize_on(U, z, x, j), u(j))"))),
			)
			offCut := a.Have(
				"off U the factors read x restricted off U and v",
				Statement{
					Binders: "∀j:B.",
					Hypotheses: []string{
						"j ∈ S ∖ U",
					},
					Conclusion: "(λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j))))(j) = " +
						"(λj:B. L(j, normalize_on(S ∖ U, z, x, j), v(j)))(j)",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[B]("j")
					jOff := b.Assume()
					outside := b.Have(
						"j is off the cut",
						"j ∉ U",
						BySets(jOff),
					)
					b.Show(
						"the restriction off U keeps x(j) there",
						By(
							Normalized,
							jOff,
							outside,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[B](), TypeBinder.BindB[A]()),
								a.TermAs[Set[B]]("S ∖ U"),
								z,
								x,
								j)),
					)
				}),
			)
			offProduct := a.Have(
				"so does the product over S ∖ U",
				"module_sum(complex_mul, &1, S ∖ U, λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))) = "+
					"module_sum(complex_mul, &1, S ∖ U, λj:B. L(j, normalize_on(S ∖ U, z, x, j), v(j)))",
				By(
					offCut,
					finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[B]()).At(
						a.TermAs[Op[Complex]]("complex_mul"),
						a.TermAs[Complex]("complex_of_real(&1)"),
						a.TermAs[Set[B]]("S ∖ U"),
						a.TermAs[Fun[B, Complex]]("λj:B. L(j, x(j), COND(j ∈ U, u(j), v(j)))"),
						a.TermAs[Fun[B, Complex]]("λj:B. L(j, normalize_on(S ∖ U, z, x, j), v(j))"))),
			)
			a.Show(
				"chain the three equations",
				By(split, cutProduct, offProduct),
			)
		}),
})}
