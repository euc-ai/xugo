package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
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
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/modular_base"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitCutRank: the unit tensor splits across every cut into one separated term.
var UnitCutRank = unitCutRankThm{family.Add(registry.ProofEntry{
	Name: "UnitCutRank",
	Key:  "prop_a082593ea2b96700",
	Build: family.Theorem("∀S U:set(B). "+
		"    site_cut_factorization(complex_ring, S, U, {i:num | i < 1}, site_unit(complex_ring))",
		func(a *Argument, S, U *Expr[Set[B]]) {
			one := a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
				"λi:num. λx:(B → num → num). complex_of_real(&1)")
			a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
			a.Take(one)
			a.Take(one)
			a.Show(
				"the factors are the constant one, and one times one is the unit's coefficient",
				SplitConj(
					Case(
						"one is a complex number",
						By(set_basic.InUniv)),
					Case(
						"the coefficient of the unit at its zero word is one, a single separated term",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[B, Nat, Nat]]("x")
							unitLabel := b.Assume()
							zeroAt := b.Have(
								"the unit tensor labels every site by zero alone",
								"∀s:B. x(s) = λk:num. 0",
								Derive(func(c *Argument) {
									c.FixAs[B]("s")
									c.Cases(c.TermAs[Bool]("s ∈ S"))
									c.When(
										"on S the unit's one label is zero",
										func(d *Argument, inS Fact) {
											d.Show(
												"x(s) is that label",
												BySets(Normalized, unitLabel, inS, indexed_functions.IndexedFunctionsCoordinate))
										})
									c.Otherwise(
										"off S an index is zero",
										func(d *Argument, outS Fact) {
											d.Show(
												"x(s) is the padding",
												By(unitLabel, outS, indexed_functions.IndexedFunctionsInactive))
										})
								}),
							)
							zeroWord := b.Have(
								"so x is the zero word",
								"x = λs:B. λk:num. 0",
								By(zeroAt),
							)
							oneTerm := b.Have(
								"the sum below one has the one term at 0",
								"module_sum(complex_add, &0, {i:num | i < suc(0)}, λi:num. complex_of_real(&1) * &1) = "+
									"complex_of_real(&0) + complex_of_real(&1) * &1",
								Derive(func(c *Argument) {
									single := c.Have(
										"the numbers below one are {0}",
										"{i:num | i < suc(0)} = {0}",
										BySets(Normalized, num_segment.BelowStrictClauses),
									)
									c.Do(Simp(Fwd(single)))
									atZero := c.Have(
										"a sum over {0} is its term at 0",
										"module_sum(complex_add, &0, {0}, λi:num. complex_of_real(&1) * &1) = complex_of_real(&1) * &1",
										BySets(
											Normalized,
											At(
												finite_sum.ModuleSumSingle.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
												c.TermAs[Set[Nat]]("{0}"),
												c.TermAs[Nat]("0"),
												c.TermAs[Fun[Nat, Complex]]("λi:num. complex_of_real(&1) * &1")),
											At(set_order.SubsetRefl.Inst[Nat](), c.TermAs[Set[Nat]]("{0}")),
											At(set_basic.InSing.Inst[Nat](), c.TermAs[Nat]("0"), c.TermAs[Nat]("0"))),
									)
									c.Show(
										"zero adds nothing",
										BySets(
											Normalized,
											atZero,
											At(
												comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
												c.TermAs[Complex]("complex_of_real(&1) * &1"))),
									)
								}),
							)
							isOne := b.Have(
								"which is one",
								"module_sum(complex_add, &0, {i:num | i < 1}, λi:num. complex_of_real(&1) * &1) = &1",
								ByArith(Normalized, oneTerm, complex_field.OfRealAdd, complex_field.OfRealMul),
							)
							b.Show(
								"the coefficient of the unit at the zero word is one",
								By(zeroWord, isOne),
							)
						}))))
		}),
})}

// ProductCutRank: cut ranks multiply under the tensor product — if V splits across the cut U into r separated
// terms and W into t, their product splits into the r · t products of a term of each, listed by the numbers
// below r · t.
var ProductCutRank = productCutRankThm{family.Add(registry.ProofEntry{
	Name: "ProductCutRank",
	Key:  "prop_6c9f42754c2a645b",
	Build: family.Sections(Statement{
		Binders: "∀R:ring_ops(complex). ∀S U:set(B). ∀V W:site_tensor(complex, B). ∀r t:num.",
		Hypotheses: []string{
			"site_tensor_on(R, S, V)",
			"site_tensor_on(R, S, W)",
			"site_cut_factorization(complex_ring, S, U, {i:num | i < r}, V)",
			"site_cut_factorization(complex_ring, S, U, {i:num | i < t}, W)",
		},
		Conclusion: "site_cut_factorization(complex_ring, " +
			"    S, " +
			"    U, " +
			"    {i:num | i < r * t}, " +
			"    site_product(complex_ring, V, W))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Reading the coordinates 2k + d of a word commutes with restricting it to a set of sites.
			restrictionCommutes := ctx.Lemma("∀C:set(B). ∀x:(B → num → num). ∀d:num. "+
				"    (λs:B. λk:num. normalize_on(C, λl:num. 0, x, s, 2 * k + d)) = "+
				"    normalize_on(C, λl:num. 0, λs:B. λk:num. x(s, 2 * k + d))",
				func(a *Argument, C *Expr[Set[B]], x *Arrow2[B, Nat, Nat], d *Expr[Nat]) {
					a.Show(
						"on C both sides read x(s, 2k + d), off C both are zero",
						Simp(Fwd(functions.NormalizeOnDef)),
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[B]("s")
							b.Cases(b.TermAs[Bool]("s ∈ C"))
							b.When(
								"on C both sides read x(s, 2k + d)",
								func(c *Argument, inC Fact) {
									c.Show(
										"the condition holds",
										By(inC))
								})
							b.Otherwise(
								"off C both sides are zero",
								func(c *Argument, outC Fact) {
									c.Show(
										"the condition fails",
										By(outC))
								})
						}),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					R *Expr[RingOps[Complex]],
					S, U *Expr[Set[B]],
					V, W *Expr[SiteTensor[Complex, B]],
					r, t *Expr[Nat],
					onV, onW, cutV, cutW Fact,
				) {
					_, _, firstFactorization := a.Unpack2As[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						a.Simplified(cutV, Fwd(site_tensor.SiteCutFactorizationDef)),
						"firstLeftFactor",
						"firstRightFactor",
					)
					_, _, secondFactorization := a.Unpack2As[Fun2[Nat, Fun2[B, Nat, Nat], Complex], Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						a.Simplified(cutW, Fwd(site_tensor.SiteCutFactorizationDef)),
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
					outsideV, outsideW := site_tensor.OnOutside.Read(onV), site_tensor.OnOutside.Read(onW)
					productOutside := a.Have(
						"off S both factors have the one label λk. 0, whose pair with itself is the product's one label",
						"∀s:B. s ∉ S ⇒ site_product(complex_ring, V, W).labels(s) = {λk:num. 0}",
						Simp(Fwd(site_tensor.SiteProductDef)),
						a.ForEach(func(s *Expr[B]) Action {
							return BySets(outsideV.At(s), outsideW.At(s), site_tensor.LabelPairZero)
						}),
					)
					a.Do(Simp(Fwd(site_tensor.SiteCutFactorizationDef)))
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    firstLeftFactor(fst(e(i)), λs:B. λk:num. x(s, 2 * k)) * " +
							"    secondLeftFactor(snd(e(i)), λs:B. λk:num. x(s, 2 * k + 1))"))
					a.Take(a.TermAs[Fun2[Nat, Fun2[B, Nat, Nat], Complex]](
						"λi:num. λx:(B → num → num). " +
							"    firstRightFactor(fst(e(i)), λs:B. λk:num. x(s, 2 * k)) * " +
							"    secondRightFactor(snd(e(i)), λs:B. λk:num. x(s, 2 * k + 1))"))
					a.Show(
						"the products of complex factors are complex, and they factor the product's coefficients",
						SplitConj(
							Case(
								"the new factors are complex numbers",
								By(set_basic.InUniv)),
							Case(
								"at a word of the product, the coefficient is the sum of the r · t products of terms",
								Derive(func(b *Argument) {
									x := b.FixAs[Fun2[B, Nat, Nat]]("x")
									index := b.Assume()

									labelled := b.Have(
										"a word of the product takes a label of the product at every site",
										"∀s:B. x(s) ∈ site_product(complex_ring, V, W).labels(s)",
										Derive(func(c *Argument) {
											s := c.FixAs[B]("s")
											c.Cases(c.TermAs[Bool]("s ∈ S"))
											c.When(
												"on S the word takes a label of the product",
												func(d *Argument, inS Fact) {
													d.Show(
														"read the word at s",
														By(inS, index, indexed_functions.IndexedFunctionsCoordinate))
												})
											c.Otherwise(
												"off S the word takes the zero label, the product's one label there",
												func(d *Argument, outS Fact) {
													d.Show(
														"the word is zero off S",
														By(outS, productOutside.At(s), index, indexed_functions.IndexedFunctionsInactive, set_basic.InSing))
												})
										}),
									)
									splitWord := b.Have(
										"so it splits into a word of V and a word of W, its coefficient their product",
										"(∀s:B. (λk:num. x(s, 2 * k)) ∈ V.labels(s)) ∧ "+
											"(∀s:B. (λk:num. x(s, 2 * k + 1)) ∈ W.labels(s)) ∧ "+
											"site_product(complex_ring, V, W).coeff(x) = "+
											"V.coeff(λs:B. λk:num. x(s, 2 * k)) * W.coeff(λs:B. λk:num. x(s, 2 * k + 1))",
										By(labelled, At(modular_base.ProductLabelCoefficient.Inst[B](), V, W, x)),
									)
									split := b.Conjuncts(
										splitWord,
										"its even coordinates are labels of V",
										"its odd coordinates are labels of W",
										"its coefficient is the product of their coefficients")
									y, yDef := b.LetAs[Fun2[B, Nat, Nat]]("y", "λs:B. λk:num. x(s, 2 * k)")
									z, zDef := b.LetAs[Fun2[B, Nat, Nat]]("z", "λs:B. λk:num. x(s, 2 * k + 1)")
									yIndex := b.Have(
										"the even coordinates y are a word of V on S",
										"y ∈ indexed_functions(S, λs:B. λk:num. 0, V.labels)",
										By(
											Normalized,
											onV,
											yDef,
											split[0],
											tensor_local_price.ModularIndicesDef.At(S, V),
											At(
												tensor_local_price.ModularIndexMembership.Inst[B](),
												R,
												S,
												V,
												y)),
									)
									zIndex := b.Have(
										"the odd coordinates z are a word of W on S",
										"z ∈ indexed_functions(S, λs:B. λk:num. 0, W.labels)",
										By(
											Normalized,
											onW,
											zDef,
											split[1],
											tensor_local_price.ModularIndicesDef.At(S, W),
											At(
												tensor_local_price.ModularIndexMembership.Inst[B](),
												R,
												S,
												W,
												z)),
									)
									firstTerms := b.Have(
										"the coefficient of V at y is its sum of r separated terms",
										"V.coeff(y) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    {i:num | i < r}, "+
											"    λi:num. "+
											"        firstLeftFactor(i, normalize_on(U, λk:num. 0, y)) * "+
											"        firstRightFactor(i, normalize_on(S ∖ U, λk:num. 0, y)))",
										By(firstFactorization, yIndex),
									)
									secondTerms := b.Have(
										"and that of W at z its sum of t",
										"W.coeff(z) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    {i:num | i < t}, "+
											"    λi:num. "+
											"        secondLeftFactor(i, normalize_on(U, λk:num. 0, z)) * "+
											"        secondRightFactor(i, normalize_on(S ∖ U, λk:num. 0, z)))",
										By(secondFactorization, zIndex),
									)
									overPairs := b.Have(
										"their product is the sum over pairs of terms",
										"site_product(complex_ring, V, W).coeff(x) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    set_cross({i:num | i < r}, {i:num | i < t}), "+
											"    λp:prod(num, num). "+
											"        firstLeftFactor(fst(p), normalize_on(U, λk:num. 0, y)) * "+
											"        firstRightFactor(fst(p), normalize_on(S ∖ U, λk:num. 0, y)) * "+
											"        (secondLeftFactor(snd(p), normalize_on(U, λk:num. 0, z)) * "+
											"            secondRightFactor(snd(p), normalize_on(S ∖ U, λk:num. 0, z))))",
										By(
											split[2],
											firstTerms,
											secondTerms,
											At(num_segment.FiniteBelowStrict, r),
											At(num_segment.FiniteBelowStrict, t),
											complex_field.SumTimesSum.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()).At(
												b.TermAs[Set[Nat]]("{i:num | i < r}"),
												b.TermAs[Set[Nat]]("{i:num | i < t}"),
												b.TermAs[Fun[Nat, Complex]](
													"λi:num. "+
														"    firstLeftFactor(i, normalize_on(U, λk:num. 0, y)) * "+
														"    firstRightFactor(i, normalize_on(S ∖ U, λk:num. 0, y))"),
												b.TermAs[Fun[Nat, Complex]](
													"λi:num. "+
														"    secondLeftFactor(i, normalize_on(U, λk:num. 0, z)) * "+
														"    secondRightFactor(i, normalize_on(S ∖ U, λk:num. 0, z))"))),
									)
									listed := b.Have(
										"listed by the numbers below r · t",
										"module_sum(complex_add, "+
											"    &0, "+
											"    set_cross({i:num | i < r}, {i:num | i < t}), "+
											"    λp:prod(num, num). "+
											"        firstLeftFactor(fst(p), normalize_on(U, λk:num. 0, y)) * "+
											"        firstRightFactor(fst(p), normalize_on(S ∖ U, λk:num. 0, y)) * "+
											"        (secondLeftFactor(snd(p), normalize_on(U, λk:num. 0, z)) * "+
											"            secondRightFactor(snd(p), normalize_on(S ∖ U, λk:num. 0, z)))) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    {i:num | i < r * t}, "+
											"    λi:num. "+
											"        firstLeftFactor(fst(e(i)), normalize_on(U, λk:num. 0, y)) * "+
											"        firstRightFactor(fst(e(i)), normalize_on(S ∖ U, λk:num. 0, y)) * "+
											"        (secondLeftFactor(snd(e(i)), normalize_on(U, λk:num. 0, z)) * "+
											"            secondRightFactor(snd(e(i)), normalize_on(S ∖ U, λk:num. 0, z))))",
										BySets(
											Normalized,
											listing,
											At(num_segment.FiniteBelowStrict, b.TermAs[Nat]("r * t")),
											At(
												finite_sum.ModuleSumImage.Read(comm_ring.AddMonoidOn.Read(complex_field.CommRingOn)),
												b.TermAs[Set[Nat]]("{i:num | i < r * t}"),
												e,
												b.TermAs[Fun[Prod[Nat, Nat], Complex]](
													"λp:prod(num, num). "+
														"    firstLeftFactor(fst(p), normalize_on(U, λk:num. 0, y)) * "+
														"    firstRightFactor(fst(p), normalize_on(S ∖ U, λk:num. 0, y)) * "+
														"    (secondLeftFactor(snd(p), normalize_on(U, λk:num. 0, z)) * "+
														"        secondRightFactor(snd(p), normalize_on(S ∖ U, λk:num. 0, z)))"))),
									)
									evenRestrictions := b.Have(
										"restricting x commutes with reading its even coordinates",
										"(λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j)) = normalize_on(U, λl:num. 0, y) ∧ "+
											"(λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j)) = normalize_on(S ∖ U, λl:num. 0, y)",
										By(
											yDef,
											At(restrictionCommutes, U, x, b.TermAs[Nat]("0")),
											At(restrictionCommutes, b.TermAs[Set[B]]("S ∖ U"), x, b.TermAs[Nat]("0")),
											nat_arith.AddZero),
									)
									oddRestrictions := b.Have(
										"and with reading the odd ones",
										"(λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j + 1)) = normalize_on(U, λl:num. 0, z) ∧ "+
											"(λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j + 1)) = "+
											"normalize_on(S ∖ U, λl:num. 0, z)",
										By(
											zDef,
											At(restrictionCommutes, U, x, b.TermAs[Nat]("1")),
											At(restrictionCommutes, b.TermAs[Set[B]]("S ∖ U"), x, b.TermAs[Nat]("1"))),
									)
									termwise := b.Have(
										"each term regroups into a left factor of the restricted word times a right factor",
										Statement{
											Binders: "∀i:num.",
											Hypotheses: []string{
												"i ∈ {i:num | i < r * t}",
											},
											Conclusion: "(λi:num. " +
												"    firstLeftFactor(fst(e(i)), normalize_on(U, λl:num. 0, y)) * " +
												"    firstRightFactor(fst(e(i)), normalize_on(S ∖ U, λl:num. 0, y)) * " +
												"    (secondLeftFactor(snd(e(i)), normalize_on(U, λl:num. 0, z)) * " +
												"        secondRightFactor(snd(e(i)), normalize_on(S ∖ U, λl:num. 0, z))))(i) = " +
												"(λi:num. " +
												"    firstLeftFactor(fst(e(i)), λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j)) * " +
												"    secondLeftFactor(snd(e(i)), λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j + 1)) * " +
												"    (firstRightFactor(fst(e(i)), λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j)) * " +
												"        secondRightFactor(snd(e(i)), " +
												"            λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j + 1))))(i)",
										},
										Derive(func(c *Argument) {
											c.FixAs[Nat]("i")
											c.Assume()
											c.Show(
												"interchange the middle factors",
												By(
													evenRestrictions,
													oddRestrictions,
													comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing))),
											)
										}),
									)
									regrouped := b.Have(
										"so the listed sum is the sum of the r · t separated terms at x",
										"module_sum(complex_add, "+
											"    &0, "+
											"    {i:num | i < r * t}, "+
											"    λi:num. "+
											"        firstLeftFactor(fst(e(i)), normalize_on(U, λl:num. 0, y)) * "+
											"        firstRightFactor(fst(e(i)), normalize_on(S ∖ U, λl:num. 0, y)) * "+
											"        (secondLeftFactor(snd(e(i)), normalize_on(U, λl:num. 0, z)) * "+
											"            secondRightFactor(snd(e(i)), normalize_on(S ∖ U, λl:num. 0, z)))) = "+
											"module_sum(complex_add, "+
											"    &0, "+
											"    {i:num | i < r * t}, "+
											"    λi:num. "+
											"        firstLeftFactor(fst(e(i)), λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j)) * "+
											"        secondLeftFactor(snd(e(i)), "+
											"            λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j + 1)) * "+
											"        (firstRightFactor(fst(e(i)), "+
											"                λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j)) * "+
											"            secondRightFactor(snd(e(i)), "+
											"                λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j + 1))))",
										By(
											termwise,
											Where(finite_sum.ModuleSumCongruence, "s", b.TermAs[Set[Nat]]("{i:num | i < r * t}")).Where(
												"F",
												b.TermAs[Fun[Nat, Complex]]("λi:num. "+
													"    firstLeftFactor(fst(e(i)), normalize_on(U, λl:num. 0, y)) * "+
													"    firstRightFactor(fst(e(i)), normalize_on(S ∖ U, λl:num. 0, y)) * "+
													"    (secondLeftFactor(snd(e(i)), normalize_on(U, λl:num. 0, z)) * "+
													"        secondRightFactor(snd(e(i)), normalize_on(S ∖ U, λl:num. 0, z)))")).Where(
												"G",
												b.TermAs[Fun[Nat, Complex]]("λi:num. "+
													"    firstLeftFactor(fst(e(i)), λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j)) * "+
													"    secondLeftFactor(snd(e(i)), λs:B. λj:num. normalize_on(U, λl:num. 0, x, s, 2 * j + 1)) * "+
													"    (firstRightFactor(fst(e(i)), λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j)) * "+
													"        secondRightFactor(snd(e(i)), "+
													"            λs:B. λj:num. normalize_on(S ∖ U, λl:num. 0, x, s, 2 * j + 1)))"))),
									)
									b.Show(
										"the coefficient of the product at x is the sum of the r · t products of terms",
										Simp(Fwd(yDef), Fwd(zDef)),
										By(overPairs, regrouped, listed),
									)
								}))))
				})
		}),
})}

// PowerCutRank: if Y splits across the cut U into r separated terms, its n-th power splits into r^n — by
// induction on n, from the unit and the product.
var PowerCutRank = powerCutRankThm{family.Add(registry.ProofEntry{
	Name: "PowerCutRank",
	Key:  "prop_37658782c5422aff",
	Build: family.Theorem(Statement{
		Binders: "∀S U:set(B). ∀Y:site_tensor(complex, B). ∀r n:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"site_cut_factorization(complex_ring, S, U, {i:num | i < r}, Y)",
		},
		Conclusion: "site_cut_factorization(complex_ring, S, U, {i:num | i < r ^ n}, modular_power(Y, n))",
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
						Simp(Fwd(modular_base.ModularPowerDef), Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)),
						By(At(UnitCutRank.Inst[B](), S, U)),
					)
				})
			a.Step(
				"one more factor multiplies the cut rank by r",
				func(b *Argument, cutPower Fact) {
					onPower := b.Have(
						"the power is a tensor on S",
						"site_tensor_on(field_ring(modular_base), S, modular_power(Y, n))",
						By(onY, At(modular_base.ModularPowerOn, S, Y, n)),
					)
					cutProduct := b.Have(
						"so its product with Y splits into r · r^n terms",
						"site_cut_factorization(complex_ring, "+
							"    S, "+
							"    U, "+
							"    {i:num | i < r * r ^ n}, "+
							"    site_product(complex_ring, Y, modular_power(Y, n)))",
						By(
							onY,
							onPower,
							cutY,
							cutPower,
							At(
								ProductCutRank.Inst[B](),
								b.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								U,
								Y,
								b.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
								r,
								b.TermAs[Nat]("r ^ n"))),
					)
					b.Show(
						"the next power is that product",
						Simp(Fwd(modular_base.ModularPowerDef), Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)),
						By(cutProduct, At(modular_base.ModularPowerDef.Inst[B](), Y, n)),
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
