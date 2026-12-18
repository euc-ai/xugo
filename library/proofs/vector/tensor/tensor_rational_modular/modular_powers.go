package tensor_rational_modular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_local_price"
	"github.com/euc-ai/xugo/library/registry"
)

// PowerWordEncoding: n indices of X, one for each factor of its n-th power, encode site by site an index of the
// power whose coefficient is the product of their coefficients — by induction on n, pairing the next index with
// the encoded prefix as the product of tensors pairs labels.
var PowerWordEncoding = powerWordEncodingThm{family.Add(registry.ProofEntry{
	Name: "PowerWordEncoding",
	Key:  "prop_8a71d4c1f026e7c8",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀X:site_tensor(complex, B). ∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, X)",
		},
		Conclusion: "∃E:((num → num → num) → num → num). ∀w:(num → B → num → num). " +
			"    (∀i:num. i < n ⇒ w(i) ∈ modular_indices(S, X)) ⇒ " +
			"    (λs:B. E(λk:num. w(k, s))) ∈ modular_indices(S, modular_power(X, n)) ∧ " +
			"    modular_power(X, n).coeff(λs:B. E(λk:num. w(k, s))) = " +
			"    module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))",
	},
		func(a *Argument, S *Expr[Set[B]], X *Expr[SiteTensor[Complex, B]], onX Fact) {
			a.Induct(a.Binder("n"))
			a.Base(
				"the zeroth power is the unit, whose one index the constant zero code reaches",
				func(b *Argument) {
					b.Take(b.TermAs[Fun2[Op[Nat], Nat, Nat]]("λw:(num → num → num). λk:num. 0"))
					b.FixAs[Fun3[Nat, B, Nat, Nat]]("w")
					b.Assume()
					b.Do(Simp(Fwd(ModularPowerDef), Fwd(comm_monoid.MonoidPowDef)))
					b.Show(
						"the zero word is the unit's index, and the empty product is one",
						SplitConj(
							Case(
								"the zero word labels the unit tensor at every site",
								Simp(
									Fwd(tensor_local_price.ModularIndicesDef),
									Fwd(site_tensor.SiteUnitDef),
									Fwd(indexed_functions.IndexedFunctionsDef)),
								BySets(Normalized),
							),
							Case(
								"the unit's coefficient there is the empty product",
								BySets(
									Normalized,
									At(
										finite_sum.ModuleSumBelowClauses.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
										b.TermAs[Fun[Nat, Complex]]("λi:num. X.coeff(w(i))"))),
							),
						),
					)
				})
			a.Step(
				"the next index pairs, site by site, with the code of the earlier ones",
				func(b *Argument, ih Fact) {
					n := b.TermAs[Nat]("n")
					_, encodes := b.Unpack(ih, "E")
					b.Take(b.TermAs[Fun2[Op[Nat], Nat, Nat]]("λw:(num → num → num). label_pair(w(n), E(w))"))
					b.FixAs[Fun3[Nat, B, Nat, Nat]]("w")
					indices := b.Assume()
					earlier := b.Have(
						"the earlier words are indices of X",
						"∀i:num. i < n ⇒ w(i) ∈ modular_indices(S, X)",
						ByArith(Normalized, indices),
					)
					last := b.Have(
						"and so is the last",
						"w(n) ∈ modular_indices(S, X)",
						ByArith(Normalized, indices.At(n)),
					)
					prefix := b.Conjuncts(
						b.Have(
							"the earlier words encode an index of the n-th power, its coefficient their product",
							"(λs:B. E(λk:num. w(k, s))) ∈ modular_indices(S, modular_power(X, n)) ∧ "+
								"modular_power(X, n).coeff(λs:B. E(λk:num. w(k, s))) = "+
								"module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))",
							By(encodes.At(b.TermAs[Fun3[Nat, B, Nat, Nat]]("w")), earlier),
						),
						"the code of the earlier words is an index of the n-th power",
						"its coefficient is the product of theirs")
					onPower := b.Have(
						"the n-th power is a tensor on S",
						"site_tensor_on(field_ring(modular_base), S, modular_power(X, n))",
						By(onX, ModularPowerOn.At(S, X, n)),
					)
					onNext := b.Have(
						"and so is the next power",
						"site_tensor_on(field_ring(modular_base), S, modular_power(X, suc(n)))",
						By(onX, ModularPowerOn.At(S, X, b.TermAs[Nat]("suc(n)"))),
					)
					lastLabels := b.Have(
						"the last word takes a label of X at every site",
						"∀s:B. w(n, s) ∈ X.labels(s)",
						By(
							last,
							onX,
							tensor_local_price.ModularIndexMembership.At(
								b.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								X,
								b.TermAs[Fun2[B, Nat, Nat]]("w(n)"))),
					)
					prefixLabels := b.Have(
						"the code takes a label of the n-th power at every site",
						"∀s:B. E(λk:num. w(k, s)) ∈ modular_power(X, n).labels(s)",
						By(
							prefix[0],
							onPower,
							tensor_local_price.ModularIndexMembership.At(
								b.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								b.TermAs[SiteTensor[Complex, B]]("modular_power(X, n)"),
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. E(λk:num. w(k, s))"))),
					)
					nextPower := b.Have(
						"the next power is X times the n-th power",
						"modular_power(X, suc(n)) = site_product(complex_ring, X, modular_power(X, n))",
						By(ModularPowerSucc.At(X, n)),
					)
					pairedCoefficient := b.Have(
						"the coefficient of the product at the paired labels is the product of the coefficients",
						"site_product(complex_ring, X, modular_power(X, n)).coeff( "+
							"    λs:B. label_pair(w(n, s), E(λk:num. w(k, s)))) = "+
							"X.coeff(w(n)) * modular_power(X, n).coeff(λs:B. E(λk:num. w(k, s)))",
						By(
							lastLabels,
							prefixLabels,
							site_tensor.ProductCoeffPairing.At(
								b.TermAs[RingOps[Complex]]("complex_ring"),
								X,
								b.TermAs[SiteTensor[Complex, B]]("modular_power(X, n)"),
								b.TermAs[Fun2[B, Nat, Nat]]("w(n)"),
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. E(λk:num. w(k, s))"))),
					)
					pairedLabels := b.Have(
						"the paired labels are labels of the product at every site",
						"∀s:B. "+
							"    (λs:B. label_pair(w(n, s), E(λk:num. w(k, s))))(s) ∈ "+
							"    site_product(complex_ring, X, modular_power(X, n)).labels(s)",
						Derive(func(c *Argument) {
							s := c.FixAs[B]("s")
							c.Do(Simp(Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef)))
							c.Show(
								"a pair of labels of the two factors labels the product",
								BySets(Normalized, lastLabels.At(s), prefixLabels.At(s)),
							)
						}),
					)
					pairedIndex := b.Have(
						"so they form an index of the next power",
						"(λs:B. label_pair(w(n, s), E(λk:num. w(k, s)))) ∈ modular_indices(S, modular_power(X, suc(n)))",
						By(
							Normalized,
							onNext,
							pairedLabels,
							nextPower,
							tensor_local_price.ModularIndexMembership.At(
								b.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								b.TermAs[SiteTensor[Complex, B]]("modular_power(X, suc(n))"),
								b.TermAs[Fun2[B, Nat, Nat]]("λs:B. label_pair(w(n, s), E(λk:num. w(k, s)))"))),
					)
					splitLast := b.Have(
						"the product of n + 1 coefficients is the product of the first n times the last",
						"module_sum(complex_mul, &1, {i:num | i < suc(n)}, λi:num. X.coeff(w(i))) = "+
							"module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i))) * X.coeff(w(n))",
						BySets(
							Normalized,
							At(
								finite_sum.ModuleSumBelowClauses.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
								b.TermAs[Fun[Nat, Complex]]("λi:num. X.coeff(w(i))"))),
					)
					lastFirst := b.Have(
						"which is the last coefficient times the product of the first n",
						"module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i))) * X.coeff(w(n)) = "+
							"X.coeff(w(n)) * module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))",
						By(
							At(
								comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
								b.TermAs[Complex]("module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))"),
								b.TermAs[Complex]("X.coeff(w(n))")),
							set_basic.InUniv.At(
								b.TermAs[Complex]("module_sum(complex_mul, &1, {i:num | i < n}, λi:num. X.coeff(w(i)))")),
							set_basic.InUniv.At(b.TermAs[Complex]("X.coeff(w(n))"))),
					)
					b.Show(
						"the paired code is an index of the next power, its coefficient the product of all n + 1",
						SplitConj(
							Case(
								"the paired labels form an index of the next power",
								By(pairedIndex),
							),
							Case(
								"its coefficient is the last coefficient times the product of the earlier ones",
								Simp(Fwd(nextPower)),
								By(lastFirst, prefix[1], pairedCoefficient, splitLast),
							),
						),
					)
				})
		}),
})}

// PowerIndexSplit: an index of the (n + 1)-st power of Y splits into its even coordinates, an index of Y, and its
// odd coordinates, an index of the n-th power, and its coefficient is the product of theirs — the next power is
// the product of Y with the n-th.
var PowerIndexSplit = powerIndexSplitThm{family.Add(registry.ProofEntry{
	Name: "PowerIndexSplit",
	Key:  "prop_c5c0d7b9165fe310",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). ∀Y:site_tensor(complex, B). ∀n:num. ∀x:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"x ∈ modular_indices(S, modular_power(Y, suc(n)))",
		},
		Conclusion: "(λs:B. λi:num. x(s, 2 * i)) ∈ modular_indices(S, Y) ∧ " +
			"(λs:B. λi:num. x(s, 2 * i + 1)) ∈ modular_indices(S, modular_power(Y, n)) ∧ " +
			"modular_power(Y, suc(n)).coeff(x) = " +
			"Y.coeff(λs:B. λi:num. x(s, 2 * i)) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))",
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			n *Expr[Nat],
			onY Fact,
			x *Arrow2[B, Nat, Nat],
			index Fact,
		) {
			onPower := a.Have(
				"the n-th power is a tensor on S",
				"site_tensor_on(field_ring(modular_base), S, modular_power(Y, n))",
				By(onY, ModularPowerOn.At(S, Y, n)),
			)
			onNext := a.Have(
				"and so is the next power",
				"site_tensor_on(field_ring(modular_base), S, modular_power(Y, suc(n)))",
				By(onY, ModularPowerOn.At(S, Y, a.TermAs[Nat]("suc(n)"))),
			)
			nextPower := a.Have(
				"the next power is Y times the n-th power",
				"modular_power(Y, suc(n)) = site_product(complex_ring, Y, modular_power(Y, n))",
				By(ModularPowerSucc.At(Y, n)),
			)
			productLabels := a.Have(
				"x takes a label of that product at every site",
				"∀s:B. x(s) ∈ site_product(complex_ring, Y, modular_power(Y, n)).labels(s)",
				By(
					Normalized,
					onNext,
					index,
					nextPower,
					tensor_local_price.ModularIndexMembership.At(
						a.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
						S,
						a.TermAs[SiteTensor[Complex, B]]("modular_power(Y, suc(n))"),
						x)),
			)
			split := a.Conjuncts(
				a.Have(
					"so its even coordinates are labels of Y, its odd "+
						"ones of the n-th power, its coefficient their product",
					"(∀s:B. (λi:num. x(s, 2 * i)) ∈ Y.labels(s)) ∧ "+
						"(∀s:B. (λi:num. x(s, 2 * i + 1)) ∈ modular_power(Y, n).labels(s)) ∧ "+
						"site_product(complex_ring, Y, modular_power(Y, n)).coeff(x) = "+
						"Y.coeff(λs:B. λi:num. x(s, 2 * i)) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))",
					By(
						productLabels,
						ProductLabelCoefficient.At(Y, a.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"), x)),
				),
				"the even coordinates are labels of Y",
				"the odd coordinates are labels of the n-th power",
				"the coefficient is the product of their coefficients")
			a.Show(
				"the two halves are indices, and the coefficient splits",
				SplitConj(
					Case(
						"the even coordinates form an index of Y and the odd ones an index of the n-th power",
						By(
							onY,
							onPower,
							split[0],
							split[1],
							tensor_local_price.ModularIndexMembership.At(
								a.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								Y,
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i)")),
							tensor_local_price.ModularIndexMembership.At(
								a.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
								S,
								a.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i + 1)"))),
					),
					Case(
						"the coefficient of the next power at x is the product",
						Simp(Fwd(nextPower)),
						By(split[2]),
					),
				),
			)
		}),
})}

// PowerIndexCount: the n-th power of a tensor on finitely many sites has finitely many indices, at most N^n of
// them for N the number of indices of the tensor — by induction on n, splitting an index of the next power into
// its halves is one-to-one into the pairs of an index of the tensor and one of the n-th power.
var PowerIndexCount = powerIndexCountThm{family.Add(registry.ProofEntry{
	Name: "PowerIndexCount",
	Key:  "prop_7f1052f35e5e0c74",
	Build: family.Sections(Statement{
		Binders: "∀S:set(B). ∀Y:site_tensor(complex, B). ∀n:num.",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
		},
		Conclusion: "finite(modular_indices(S, modular_power(Y, n))) ∧ " +
			"card(modular_indices(S, modular_power(Y, n))) ≤ card(modular_indices(S, Y)) ^ n",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A label of a product of tensors is the pair of its even and its odd coordinates.
			reassemble := ctx.Lemma(Statement{
				Binders: "∀V W:site_tensor(complex, B). ∀x:(B → num → num).",
				Hypotheses: []string{
					"∀s:B. x(s) ∈ site_product(complex_ring, V, W).labels(s)",
				},
				Conclusion: "x = λs:B. label_pair(λi:num. x(s, 2 * i), λi:num. x(s, 2 * i + 1))",
			},
				func(a *Argument, V, W *Expr[SiteTensor[Complex, B]], x *Arrow2[B, Nat, Nat], productLabels Fact) {
					a.Do(Funext())
					s := a.FixAs[B]("s")
					atS := a.Have(
						"x(s) is a label of the product at s",
						"x(s) ∈ site_product(complex_ring, V, W).labels(s)",
						By(productLabels.At(s)),
					)
					paired := a.Simplified(atS, Fwd(site_tensor.SiteProductDef), Fwd(site_tensor.SiteLabelsDef))
					a.Show(
						"x(s) is the pair of its even and odd coordinates",
						By(
							paired,
							site_tensor.PairLabelProjections.At(
								a.TermAs[Set[Fun[Nat, Nat]]]("V.labels(s)"),
								a.TermAs[Set[Fun[Nat, Nat]]]("W.labels(s)"),
								a.TermAs[Fun[Nat, Nat]]("x(s)"))),
					)
				})
			return ctx.Theorem(headline,
				func(a *Argument, S *Expr[Set[B]], Y *Expr[SiteTensor[Complex, B]], onY Fact) {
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
					finiteBase := a.Have(
						"so Y has finitely many indices",
						"finite(modular_indices(S, Y))",
						By(
							Normalized,
							finiteS,
							labelsFinite,
							tensor_local_price.ModularIndicesDef.At(S, Y),
							indexed_functions.IndexedFunctionsFinite.At(
								S,
								a.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. 0"),
								a.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("Y.labels"))),
					)
					a.Induct(a.Binder("n"))
					a.Base(
						"the zeroth power is the unit, whose one index is the zero word",
						func(b *Argument) {
							b.Do(Simp(Fwd(ModularPowerDef), Fwd(nat_arith.NatPow), Fwd(comm_monoid.MonoidPowDef)))
							onlyZero := b.Have(
								"every index of the unit is the zero word",
								"∀x:(B → num → num). x ∈ modular_indices(S, site_unit(complex_ring)) ⇒ x = λs:B. λk:num. 0",
								Derive(func(c *Argument) {
									c.FixAs[Fun2[B, Nat, Nat]]("x")
									unitLabels := c.Simplified(
										c.Assume(),
										Fwd(tensor_local_price.ModularIndicesDef),
										Fwd(site_tensor.SiteUnitDef),
										Fwd(site_tensor.SiteLabelsDef),
									)
									c.Do(Funext())
									c.FixAs[B]("s")
									c.FixAs[Nat]("k")
									c.Cases(c.TermAs[Bool]("s ∈ S"))
									c.When(
										"on S the unit's only label is zero",
										func(d *Argument, inS Fact) {
											d.Show(
												"x(s) is that label, zero at k",
												BySets(Normalized, unitLabels, inS, indexed_functions.IndexedFunctionsCoordinate),
											)
										})
									c.Otherwise(
										"off S an index is zero",
										func(d *Argument, outS Fact) {
											d.Show(
												"x(s) is the padding, zero at k",
												By(unitLabels, outS, indexed_functions.IndexedFunctionsInactive),
											)
										})
								}),
							)
							withinZero := b.Have(
								"so the indices of the unit lie in the singleton of the zero word",
								"modular_indices(S, site_unit(complex_ring)) ⊆ {λs:B. λk:num. 0}",
								BySets(onlyZero),
							)
							b.Show(
								"a subset of a singleton is finite, of size at most one",
								By(
									withinZero,
									finite_set.FiniteSubset,
									finite_set.FiniteSing.At(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0")),
									cardinality.CardSubset,
									cardinality.CardSing),
							)
						})
					a.Step(
						"splitting an index of the next power into its halves is one-to-one into pairs of indices",
						func(b *Argument, ih Fact) {
							n := b.TermAs[Nat]("n")
							previous := b.Conjuncts(
								ih,
								"the n-th power has finitely many indices",
								"at most card(modular_indices(S, Y))^n of them")
							onNext := b.Have(
								"the next power is a tensor on S",
								"site_tensor_on(field_ring(modular_base), S, modular_power(Y, suc(n)))",
								By(onY, ModularPowerOn.At(S, Y, b.TermAs[Nat]("suc(n)"))),
							)
							nextLabelsFinite := b.Have(
								"with finitely many labels at each site",
								"∀s:B. finite(modular_power(Y, suc(n)).labels(s))",
								By(
									onNext,
									At(
										site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[B]()),
										b.Term("field_ring(modular_base)"),
										S,
										b.TermAs[SiteTensor[Complex, B]]("modular_power(Y, suc(n))"))),
							)
							finiteNext := b.Have(
								"so with finitely many indices",
								"finite(modular_indices(S, modular_power(Y, suc(n))))",
								By(
									finiteS,
									nextLabelsFinite,
									tensor_local_price.ModularIndicesDef.At(
										S, b.TermAs[SiteTensor[Complex, B]]("modular_power(Y, suc(n))")),
									indexed_functions.IndexedFunctionsFinite.At(
										S,
										b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λk:num. 0"),
										b.TermAs[Fun2[B, Fun[Nat, Nat], Bool]]("modular_power(Y, suc(n)).labels"))),
							)
							I, IDef := b.LetAs[Set[Fun2[B, Nat, Nat]]]("I", "modular_indices(S, Y)")
							J, JDef := b.LetAs[Set[Fun2[B, Nat, Nat]]]("J", "modular_indices(S, modular_power(Y, n))")
							K, KDef := b.LetAs[Set[Fun2[B, Nat, Nat]]]("K", "modular_indices(S, modular_power(Y, suc(n)))")
							f, fDef := b.LetAs[Fun[Fun2[B, Nat, Nat], Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]](
								"f", "λx:(B → num → num). ((λs:B. λi:num. x(s, 2 * i)), (λs:B. λi:num. x(s, 2 * i + 1)))")
							intoPairs := b.Have(
								"f sends an index of the next power to a pair of an index of Y and one of the n-th power",
								"∀x:(B → num → num). x ∈ K ⇒ f(x) ∈ set_cross(I, J)",
								Derive(func(c *Argument) {
									x := c.FixAs[Fun2[B, Nat, Nat]]("x")
									inK := c.Assume()
									c.Do(Simp(Fwd(fDef)))
									c.Show(
										"its halves are such indices",
										By(
											inK,
											IDef,
											JDef,
											KDef,
											onY,
											PowerIndexSplit.At(S, Y, n, x),
											set_product.InCross.At(
												I,
												J,
												c.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i)"),
												c.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i + 1)"))),
									)
								}),
							)
							imageInPairs := b.Have(
								"so the image of K lies among the pairs",
								"image(f, K) ⊆ set_cross(I, J)",
								BySets(Normalized, intoPairs),
							)
							nextPower := b.Have(
								"the next power is Y times the n-th power",
								"modular_power(Y, suc(n)) = site_product(complex_ring, Y, modular_power(Y, n))",
								By(ModularPowerSucc.At(Y, n)),
							)
							leftInverse := b.Have(
								"pairing the halves back undoes f",
								"∃k:(prod(B → num → num, B → num → num) → B → num → num). ∀x:(B → num → num). x ∈ K ⇒ k(f(x)) = x",
								Derive(func(c *Argument) {
									c.Take(c.TermAs[Fun3[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]], B, Nat, Nat]](
										"λp:prod(B → num → num, B → num → num). λs:B. label_pair(fst(p, s), snd(p, s))"))
									x := c.FixAs[Fun2[B, Nat, Nat]]("x")
									inK := c.Assume()
									productLabels := c.Have(
										"x takes a label of the product at every site",
										"∀s:B. x(s) ∈ site_product(complex_ring, Y, modular_power(Y, n)).labels(s)",
										By(
											Normalized,
											inK,
											KDef,
											nextPower,
											onNext,
											tensor_local_price.ModularIndexMembership.At(
												c.TermAs[RingOps[Complex]]("field_ring(modular_base)"),
												S,
												c.TermAs[SiteTensor[Complex, B]]("modular_power(Y, suc(n))"),
												x)),
									)
									c.Do(Simp(Fwd(fDef), Fwd(pairs.Fst), Fwd(pairs.Snd)))
									c.Show(
										"a label of the product is the pair of its halves",
										By(
											productLabels,
											At(
												ctx.AtTypeVars(reassemble, TypeBinder.BindB[B]()),
												Y,
												c.TermAs[SiteTensor[Complex, B]]("modular_power(Y, n)"),
												x)),
									)
								}),
							)
							oneToOne := b.Have(
								"so f is one-to-one on K",
								"injective_on(K, f)",
								By(leftInverse, functions.InjectiveOnLeftInverse.At(f, K)),
							)
							sameSize := b.Have(
								"and the image of K has as many elements as K",
								"card(image(f, K)) = card(K)",
								By(finiteNext, oneToOne, cardinality.CardImageInj.At(f, K)),
							)
							pairsSize := b.Have(
								"the pairs are finitely many, card(I) · card(J) of them",
								"finite(set_cross(I, J)) ∧ card(set_cross(I, J)) = card(I) * card(J)",
								By(finiteBase, previous[0], finite_set.FiniteProduct.At(I, J), cardinality.CardProduct.At(I, J)),
							)
							bounded := b.Have(
								"so K has at most card(I) · card(J) elements",
								"card(K) ≤ card(I) * card(J)",
								By(
									Normalized,
									imageInPairs,
									sameSize,
									pairsSize,
									cardinality.CardSubset.At(
										b.TermAs[Set[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]]("image(f, K)"),
										b.TermAs[Set[Prod[Fun2[B, Nat, Nat], Fun2[B, Nat, Nat]]]]("set_cross(I, J)"))),
							)
							b.Do(Simp(Fwd(nat_arith.NatPow)))
							b.Show(
								"card(I) · card(J) is at most card(I) · card(I)^n",
								ByArith(Normalized, finiteNext, bounded, previous[1]),
							)
						})
				})
		}),
})}

// ScaledPowerCoefficients: a scalar d that clears the coefficients of Y to integers of ℂ of absolute value at most
// h clears those of its n-th power, d^n times each, to integers of absolute value at most h^n — by induction on
// n, an index of the next power splitting into an index of Y and one of the n-th power.
var ScaledPowerCoefficients = scaledPowerCoefficientsThm{family.Add(registry.ProofEntry{
	Name: "ScaledPowerCoefficients",
	Key:  "prop_8f97ee339049d350",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). " +
			"∀Y:site_tensor(complex, B). " +
			"∀d:complex. " +
			"∀h:real. " +
			"∀n:num. " +
			"∀x:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(field_ring(modular_base), S, Y)",
			"&0 ≤ h",
			"∀x:(B → num → num). " +
				"    x ∈ modular_indices(S, Y) ⇒ " +
				"    d * Y.coeff(x) ∈ integer_image(complex_ring) ∧ |d * Y.coeff(x)| ≤ h",
			"x ∈ modular_indices(S, modular_power(Y, n))",
		},
		Conclusion: "monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(x) ∈ " +
			"integer_image(complex_ring) ∧ " +
			"|monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(x)| ≤ h ^ n",
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			Y *Expr[SiteTensor[Complex, B]],
			d *Expr[Complex],
			h *Expr[Real],
			onY, hNonnegative, cleared Fact,
		) {
			a.Induct(a.Binder("n"))
			a.Base(
				"the zeroth power is the unit, whose coefficients are one and zero",
				func(b *Argument) {
					b.FixAs[Fun2[B, Nat, Nat]]("x")
					b.Assume()
					b.Do(Simp(Fwd(ModularPowerDef), Fwd(real_pow.PowExpZeroClause), Fwd(comm_monoid.MonoidPowDef)))
					zeroIntegral := b.Have(
						"zero is an integer of ℂ",
						"complex_of_real(&0) ∈ integer_image(complex_ring)",
						By(
							ComplexIntegerImage.At(b.TermAs[Complex]("complex_of_real(&0)")),
							b.Have(
								"it is the image of the integer 0",
								"∃k:int. complex_of_real(&0) = &real_of_int(k)",
								Derive(func(c *Argument) {
									c.Take(c.TermAs[Int]("0"))
									c.Show(
										"the real 0 is the integer 0",
										By(Normalized, real_int.OfNumBridge.At(c.TermAs[Nat]("0"))),
									)
								}),
							)),
					)
					oneIntegral := b.Have(
						"and so is one",
						"complex_of_real(&1) ∈ integer_image(complex_ring)",
						By(
							ComplexIntegerImage.At(b.TermAs[Complex]("complex_of_real(&1)")),
							b.Have(
								"it is the image of the integer 1",
								"∃k:int. complex_of_real(&1) = &real_of_int(k)",
								Derive(func(c *Argument) {
									c.Take(c.TermAs[Int]("1"))
									c.Show(
										"the real 1 is the integer 1",
										By(Normalized, real_int.OfNumBridge.At(c.TermAs[Nat]("1"))),
									)
								}),
							)),
					)
					b.Cases(b.TermAs[Bool]("x = λs:B. λk:num. 0"))
					b.When(
						"at the zero word the unit's coefficient is one",
						func(c *Argument, zeroWord Fact) {
							c.Show(
								"one is an integer of absolute value one",
								ByArith(Normalized, zeroWord, oneIntegral, complex_abs.AbsOfReal, complex_field.OfRealMul),
							)
						})
					b.Otherwise(
						"at any other word it is zero",
						func(c *Argument, otherWord Fact) {
							c.Show(
								"zero is an integer of absolute value zero",
								ByArith(Normalized, otherWord, zeroIntegral, complex_abs.AbsOfReal, complex_field.OfRealMul),
							)
						})
				})
			a.Step(
				"one more factor multiplies the scale by d and the bound by h",
				func(b *Argument, ih Fact) {
					x := b.FixAs[Fun2[B, Nat, Nat]]("x")
					index := b.Assume()
					split := b.Conjuncts(
						b.Have(
							"x splits into an index of Y and an index of the n-th power, its coefficient their product",
							"(λs:B. λi:num. x(s, 2 * i)) ∈ modular_indices(S, Y) ∧ "+
								"(λs:B. λi:num. x(s, 2 * i + 1)) ∈ modular_indices(S, modular_power(Y, n)) ∧ "+
								"modular_power(Y, suc(n)).coeff(x) = "+
								"Y.coeff(λs:B. λi:num. x(s, 2 * i)) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))",
							By(
								index,
								onY,
								At(
									b.Ctx().AtTypeVars(b.Ctx().Dep(PowerIndexSplit), TypeBinder.BindB[B]()),
									S,
									Y,
									b.TermAs[Nat]("n"),
									x)),
						),
						"the even coordinates form an index of Y",
						"the odd coordinates form an index of the n-th power",
						"the coefficient of the next power is the product of theirs")
					first := b.Have(
						"d clears the coefficient of Y at the even coordinates, within h",
						"d * Y.coeff(λs:B. λi:num. x(s, 2 * i)) ∈ integer_image(complex_ring) ∧ "+
							"|d * Y.coeff(λs:B. λi:num. x(s, 2 * i))| ≤ h",
						By(cleared.At(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i)")), split[0]),
					)
					rest := b.Have(
						"d^n clears the coefficient of the n-th power at the odd coordinates, within h^n",
						"monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1)) ∈ "+
							"integer_image(complex_ring) ∧ "+
							"|monoid_pow(complex_mul, &1, d, n) * "+
							"    modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))| ≤ "+
							"h ^ n",
						By(ih.At(b.TermAs[Fun2[B, Nat, Nat]]("λs:B. λi:num. x(s, 2 * i + 1)")), split[1]),
					)
					integers := b.Have(
						"the integers of ℂ form a commutative ring",
						"comm_ring_on(restrict_ring(complex_ring, integer_image(complex_ring)))",
						By(
							characteristic_zero.IntegerImageCommRing.At(b.TermAs[RingOps[Complex]]("complex_ring")),
							complex_field.CommRingOn),
					)
					productIntegral := b.Have(
						"so the product of the two cleared coefficients is an integer",
						"d * "+
							"Y.coeff(λs:B. λi:num. x(s, 2 * i)) * "+
							"(monoid_pow(complex_mul, &1, d, n) * "+
							"    modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))) ∈ "+
							"integer_image(complex_ring)",
						By(
							first,
							rest,
							At(
								comm_ring.MulIn.Read(integers),
								b.TermAs[Complex]("d * Y.coeff(λs:B. λi:num. x(s, 2 * i))"),
								b.TermAs[Complex](
									"monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))")),
							module_record.RestrictRingDef.Inst[Complex]().At(
								b.Term("complex_ring"),
								b.TermAs[Set[Complex]]("integer_image(complex_ring)"))),
					)
					regrouped := b.Have(
						"d^(n + 1) times the coefficient of the next power is that product",
						"monoid_pow(complex_mul, &1, d, suc(n)) * modular_power(Y, suc(n)).coeff(x) = "+
							"d * "+
							"Y.coeff(λs:B. λi:num. x(s, 2 * i)) * "+
							"(monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1)))",
						By(
							split[2],
							comm_monoid.MonoidPowDef,
							At(
								comm_monoid.Interchange.Read(comm_ring.MulMonoid.Read(complex_field.CommRing)),
								d,
								b.TermAs[Complex]("monoid_pow(complex_mul, &1, d, n)"),
								b.TermAs[Complex]("Y.coeff(λs:B. λi:num. x(s, 2 * i))"),
								b.TermAs[Complex]("modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))"))),
					)
					bounded := b.Have(
						"its absolute value is at most h · h^n",
						"|d * "+
							"    Y.coeff(λs:B. λi:num. x(s, 2 * i)) * "+
							"    (monoid_pow(complex_mul, &1, d, n) * "+
							"        modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1)))| ≤ "+
							"h * h ^ n",
						ByArith(
							Normalized,
							first,
							rest,
							hNonnegative,
							complex_abs.AbsMul.At(
								b.TermAs[Complex]("d * Y.coeff(λs:B. λi:num. x(s, 2 * i))"),
								b.TermAs[Complex](
									"monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))")),
							complex_abs.AbsNonneg.At(b.TermAs[Complex]("d * Y.coeff(λs:B. λi:num. x(s, 2 * i))")),
							complex_abs.AbsNonneg.At(
								b.TermAs[Complex](
									"monoid_pow(complex_mul, &1, d, n) * modular_power(Y, n).coeff(λs:B. λi:num. x(s, 2 * i + 1))"))),
					)
					b.Show(
						"d^(n + 1) clears the coefficient of the next power at x, within h^(n + 1)",
						Simp(Fwd(regrouped), Fwd(real_pow.PowExpSucClause)),
						By(productIntegral, bounded),
					)
				})
		}),
})}

// PoweredInverse: matrices F and G inverse to each other up to the scalar q on the letters E are, read on words
// over a finite set S of positions, inverse up to q^card(S) — the sum over the words in K of the products of
// their entries factors into one sum over K per position, each of which is q or zero.
var PoweredInverse = poweredInverseThm{family.Add(registry.ProofEntry{
	Name: "PoweredInverse",
	Key:  "prop_a8b460ea8df5a561",
	Build: family.Sections(Statement{
		Binders: "∀S:set(I). " +
			"∀E:set(A). " +
			"∀K:set(B). " +
			"∀z:(I → A). " +
			"∀w:(I → B). " +
			"∀F:(A → B → complex). " +
			"∀G:(B → A → complex). " +
			"∀q:complex. " +
			"∀x y:(I → A).",
		Hypotheses: []string{
			"finite(S)",
			"finite(K)",
			"∀a b:A. " +
				"    a ∈ E ∧ b ∈ E ⇒ module_sum(complex_add, &0, K, λk:B. F(a, k) * G(k, b)) = COND(a = b, q, &0)",
			"x ∈ indexed_functions(S, z, λi:I. E)",
			"y ∈ indexed_functions(S, z, λi:I. E)",
		},
		Conclusion: "module_sum(complex_add, " +
			"    &0, " +
			"    indexed_functions(S, w, λi:I. K), " +
			"    λv:(I → B). " +
			"        module_sum(complex_mul, &1, S, λi:I. F(x(i), v(i))) * " +
			"        module_sum(complex_mul, &1, S, λi:I. G(v(i), y(i)))) = " +
			"COND(x = y, monoid_pow(complex_mul, &1, q, card(S)), &0)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The product over S of the factors q where two words agree, zero where they differ, is q^card(S)
			// for equal words and zero otherwise.
			wordDiagonal := ctx.Lemma(Statement{
				Binders: "∀S:set(I). ∀z:(I → A). ∀X:(I → A → bool). ∀u v:(I → A). ∀q:complex.",
				Hypotheses: []string{
					"finite(S)",
					"u ∈ indexed_functions(S, z, X)",
					"v ∈ indexed_functions(S, z, X)",
				},
				Conclusion: "module_sum(complex_mul, &1, S, λi:I. COND(u(i) = v(i), q, &0)) = " +
					"COND(u = v, monoid_pow(complex_mul, &1, q, card(S)), &0)",
			},
				func(
					a *Argument,
					S *Expr[Set[I]],
					z *Arrow[I, A],
					X *Arrow2[I, A, Bool],
					u, v *Arrow[I, A],
					q *Expr[Complex],
					finiteS, uWord, vWord Fact,
				) {
					a.Cases(a.TermAs[Bool]("u = v"))
					a.When(
						"equal words agree everywhere, and the product is q to the card(S)",
						func(b *Argument, same Fact) {
							b.Show(
								"a product of a constant",
								Simp(Fwd(same)),
								By(
									finiteS,
									At(finite_sum.ModuleSumConstant.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)), S, q),
									At(set_basic.InUniv.Inst[Complex](), q)),
							)
						})
					a.Otherwise(
						"distinct words differ at some index, where the factor is zero",
						func(b *Argument, distinct Fact) {
							_, differ := b.Obtain(
								"distinct words differ at an index of S",
								"∃i:I. i ∈ S ∧ u(i) ≠ v(i)",
								By(
									distinct,
									uWord,
									vWord,
									indexed_functions.IndexedFunctionsExtensional.Inst(TypeBinder.BindI[I](), TypeBinder.BindA[A]()).At(
										S,
										z,
										X,
										u,
										v)),
							)
							differParts := b.Conjuncts(
								differ,
								"i is an index of S",
								"where u and v differ")
							zeroFactor := b.Have(
								"so the factor at i is zero",
								"(λi:I. COND(u(i) = v(i), q, complex_of_real(&0)))(i) = &0",
								By(differParts[1]),
							)
							absorbing := b.Have(
								"zero absorbs every product",
								"∀x:complex. x ∈ 𝕌 ⇒ &0 * x = &0",
								BySets(Normalized, comm_ring.MulLeftZeroOn.Read(complex_field.CommRingOn)),
							)
							vanishes := b.Have(
								"a product with a zero factor is zero",
								"module_sum(complex_mul, &1, S, λi:I. COND(u(i) = v(i), q, complex_of_real(&0))) = &0",
								BySets(
									Normalized,
									finiteS,
									differParts[0],
									zeroFactor,
									absorbing,
									At(
										finite_sum.ModuleSumAbsorbing.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
										S,
										b.TermAs[I]("i"),
										b.TermAs[Complex]("complex_of_real(&0)"),
										b.Term("λi:I. COND(u(i) = v(i), q, complex_of_real(&0))"))),
							)
							b.Show(
								"and so is the right side, the words being distinct",
								By(distinct, vanishes),
							)
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					S *Expr[Set[I]],
					E *Expr[Set[A]],
					K *Expr[Set[B]],
					z *Arrow[I, A],
					w *Arrow[I, B],
					F *Arrow2[A, B, Complex],
					G *Arrow2[B, A, Complex],
					q *Expr[Complex],
					finiteS, finiteK, inverse Fact,
					x, y *Arrow[I, A],
					xWord, yWord Fact,
				) {
					Z, ZDef := a.LetAs[Set[Fun[I, B]]]("Z", "indexed_functions(S, w, λi:I. K)")
					combined := a.Have(
						"the two products over S combine into one product of F times G at each position",
						Statement{
							Binders: "∀v:(I → B).",
							Hypotheses: []string{
								"v ∈ Z",
							},
							Conclusion: "(λv:(I → B). " +
								"    module_sum(complex_mul, &1, S, λi:I. F(x(i), v(i))) * " +
								"    module_sum(complex_mul, &1, S, λi:I. G(v(i), y(i))))(v) = " +
								"(λv:(I → B). " +
								"    module_sum(complex_mul, &1, S, λi:I. (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i, v(i))))(v)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Fun[I, B]]("v")
							b.Assume()
							b.Show(
								"a product of two finite products is the product of the termwise products",
								BySets(
									Normalized,
									finiteS,
									At(
										finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(complex_field.CommRingOn)),
										S,
										b.TermAs[Fun[I, Complex]]("λi:I. F(x(i), v(i))"),
										b.TermAs[Fun[I, Complex]]("λi:I. G(v(i), y(i))"))),
							)
						}),
					)
					combinedSum := a.Have(
						"so the sum over words is a sum of products of F times G",
						"module_sum(complex_add, "+
							"    &0, "+
							"    Z, "+
							"    λv:(I → B). "+
							"        module_sum(complex_mul, &1, S, λi:I. F(x(i), v(i))) * "+
							"        module_sum(complex_mul, &1, S, λi:I. G(v(i), y(i)))) = "+
							"module_sum(complex_add, "+
							"    &0, "+
							"    Z, "+
							"    λv:(I → B). "+
							"        module_sum(complex_mul, &1, S, λi:I. (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i, v(i))))",
						By(
							combined,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[Fun[I, B]]()).At(
								a.TermAs[Op[Complex]]("complex_add"),
								a.TermAs[Complex]("complex_of_real(&0)"),
								Z,
								a.TermAs[Fun[Fun[I, B], Complex]](
									"λv:(I → B). "+
										"    module_sum(complex_mul, &1, S, λi:I. F(x(i), v(i))) * "+
										"    module_sum(complex_mul, &1, S, λi:I. G(v(i), y(i)))"),
								a.TermAs[Fun[Fun[I, B], Complex]](
									"λv:(I → B). "+
										"    module_sum(complex_mul, &1, S, λi:I. (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i, v(i)))"))),
					)
					perPosition := a.Have(
						"the sum over words of products is the product over S of one sum over K per position",
						"module_sum(complex_add, "+
							"    &0, "+
							"    Z, "+
							"    λv:(I → B). "+
							"        module_sum(complex_mul, &1, S, λi:I. (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i, v(i)))) = "+
							"module_sum(complex_mul, "+
							"    &1, "+
							"    S, "+
							"    λi:I. module_sum(complex_add, &0, K, (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i)))",
						By(
							finiteS,
							finiteK,
							ZDef,
							comm_ring.ProductOfSumsOn.Read(complex_field.CommRingOn).At(
								S,
								w,
								a.TermAs[Fun2[I, B, Bool]]("λi:I. K"),
								a.TermAs[Fun2[I, B, Complex]]("λi:I. λk:B. F(x(i), k) * G(k, y(i))")),
							set_basic.InUniv),
					)
					positionInverse := a.Have(
						"at each position the sum over K is q or zero, as the letters of x and y agree or not",
						Statement{
							Binders: "∀i:I.",
							Hypotheses: []string{
								"i ∈ S",
							},
							Conclusion: "(λi:I. module_sum(complex_add, &0, K, (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i)))( " +
								"    i) = " +
								"(λi:I. COND(x(i) = y(i), q, complex_of_real(&0)))(i)",
						},
						Derive(func(b *Argument) {
							i := b.FixAs[I]("i")
							inS := b.Assume()
							letters := b.Have(
								"the letters of x and y at i lie in E",
								"x(i) ∈ E ∧ y(i) ∈ E",
								By(
									inS,
									xWord,
									yWord,
									At(
										indexed_functions.IndexedFunctionsCoordinate.Inst(TypeBinder.BindI[I](), TypeBinder.BindA[A]()),
										S,
										z,
										b.TermAs[Fun2[I, A, Bool]]("λi:I. E"),
										i)),
							)
							b.Show(
								"F and G are inverse up to q on E",
								By(letters, inverse.At(b.TermAs[A]("x(i)"), b.TermAs[A]("y(i)"))),
							)
						}),
					)
					diagonalProduct := a.Have(
						"so the product over S is the product of the diagonal factors",
						"module_sum(complex_mul, "+
							"    &1, "+
							"    S, "+
							"    λi:I. module_sum(complex_add, &0, K, (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i))) = "+
							"module_sum(complex_mul, &1, S, λi:I. COND(x(i) = y(i), q, complex_of_real(&0)))",
						By(
							positionInverse,
							finite_sum.ModuleSumCongruence.Inst(TypeBinder.BindB[Complex](), TypeBinder.BindD[I]()).At(
								a.TermAs[Op[Complex]]("complex_mul"),
								a.TermAs[Complex]("complex_of_real(&1)"),
								S,
								a.TermAs[Fun[I, Complex]](
									"λi:I. module_sum(complex_add, &0, K, (λi:I. λk:B. F(x(i), k) * G(k, y(i)))(i))"),
								a.TermAs[Fun[I, Complex]]("λi:I. COND(x(i) = y(i), q, complex_of_real(&0))"))),
					)
					diagonal := a.Have(
						"which is q^card(S) for equal words and zero for distinct ones",
						"module_sum(complex_mul, &1, S, λi:I. COND(x(i) = y(i), q, complex_of_real(&0))) = "+
							"COND(x = y, monoid_pow(complex_mul, &1, q, card(S)), &0)",
						By(
							finiteS,
							xWord,
							yWord,
							At(
								ctx.AtTypeVars(wordDiagonal, TypeBinder.BindI[I](), TypeBinder.BindA[A]()),
								S,
								z,
								a.TermAs[Fun2[I, A, Bool]]("λi:I. E"),
								x,
								y,
								q)),
					)
					a.Show(
						"chain the combination, the factorization by positions and the diagonal",
						By(diagonal, diagonalProduct, combinedSum, perPosition),
					)
				})
		}),
})}
