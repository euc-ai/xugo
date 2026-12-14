// Forms on an open set U of ℝⁿ. Being a form is local; the k-forms on U
// are a real module under the pointwise operations; a zero-form is its
// smooth scalar coefficient. At each point of U a form is its expansion in
// the minor determinants, so its value at a fixed frame is smooth in the
// point, also along a smooth map, and read along a smooth map on a moving
// frame it differentiates by the product rule, the frame held still plus
// one column differentiated at a time. A form is exactly an alternating
// function of the frame, zero off U, with smooth coefficients. A form on
// U restricts to a form on an open subset. The readings in top degree and
// above the dimension close the file.

package vec_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FormLocal — a function that is a form near each point of an open U,
// after normalization to zero off the neighbourhood, is a form on U after
// normalization to zero off U: near each point of U its coefficients are
// the local form's, so smooth, and at the point it is the local form's
// expansion.
var FormLocal = formLocalThm{family.Add(registry.ProofEntry{
	Name: "FormLocal",
	Key:  "prop_9a150db268bcd7f6",
	Reading: "Local tests constrain only values in U. The conclusion " +
		"explicitly normalizes the candidate outside U; without that " +
		"normalization arbitrary exterior values would violate FormOnDef.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀x:(num → real). " +
				"    x ∈ U ⇒ " +
				"    ∃V:set(num → real). " +
				"        x ∈ V ∧ V ⊆ U ∧ vec_form_on⟨n⟩(V, k, normalize_on(V, λP:(num → num → real). &0, ω))",
		},
		Conclusion: "vec_form_on⟨n⟩(U, k, normalize_on(U, λP:(num → num → real). &0, ω))",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		open, local Fact,
	) {
		zero := arg.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0")
		normalizedU := At(functions.NormalizeOnDef, U, zero, ω)
		agree := arg.Have(
			"on U the normalized form is ω",
			"∀x:(num → real). x ∈ U ⇒ normalize_on(U, λP:(num → num → real). &0, ω, x) = ω(x)",
			By(normalizedU))
		vanish := arg.Have(
			"off U it is zero",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∉ U"},
				Conclusion: "normalize_on(U, λP:(num → num → real). &0, ω, x) = (λP:(num → num → real). &0)",
			},
			By(normalizedU))
		nearby := arg.Have(
			"near each point x of U the normalized form is the local form: its "+
				"coefficients are smooth about x, and at x it is the local expansion",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∈ U"},
				Conclusion: "(∃V:set(num → real). " +
					"    x ∈ V ∧ " +
					"    (∀a:(num → num). " +
					"        a ∈ vec_form_indices(n, k) ⇒ " +
					"        vec_smooth_on⟨n⟩(V, " +
					"            λy:(num → real). " +
					"                normalize_on(U, λP:(num → num → real). &0, ω, y, vec_form_basis⟨n, k⟩(a))))) ∧ " +
					"(∀P:(num → num → real). " +
					"    ω(x, P) = " +
					"    Σ_{a∈vec_form_indices(n, k)} ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Real]]("x")
				inU := b.Assume()
				V, around := b.UnpackAs[Set[Fun[Nat, Real]]](GroupPremises(inU, local.At(x)), "V")
				parts := b.Conjuncts(
					around,
					"x lies in V",
					"V lies in U",
					"the local form is a form on V")
				localForm := b.Conjuncts(
					b.Unfolded(parts[2], FormOnDef),
					"V is open",
					"the local coefficients are smooth on V",
					"the local form is its expansion on V and zero off V")
				same := b.Have(
					"on V the local and the U-normalized forms are both ω",
					Statement{
						Binders:    "∀y:(num → real).",
						Hypotheses: []string{"y ∈ V"},
						Conclusion: "normalize_on(V, λP:(num → num → real). &0, ω, y) = " +
							"normalize_on(U, λP:(num → num → real). &0, ω, y)",
					},
					By(parts[1], agree, At(functions.NormalizeOnDef, V, zero, ω), set_basic.SubsetDef))
				b.Show(
					"on V the coefficients are the local form's, and at x the value is the local form's",
					SplitConjAll(
						Case(
							"on V each coefficient agrees with the local form's smooth one",
							Derive(func(c *Argument) {
								c.Take(V)
								c.Show(
									"x lies in V, where each coefficient is the local one",
									SplitConjAll(
										Case(
											"x lies in V",
											By(parts[0])),
										Case(
											"each coefficient is smooth on V",
											Derive(func(d *Argument) {
												d.FixAs[Fun[Nat, Nat]]("a")
												index := d.Assume()
												d.Show(
													"it agrees on V with the local form's smooth coefficient",
													By(
														localForm[0],
														index,
														localForm[1],
														same,
														vec_smooth.SmoothCongruence.At(
															n,
															V,
															d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). "+
																"    normalize_on(V, λP:(num → num → real). &0, ω, y, vec_form_basis⟨n, k⟩(a))"),
															d.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). "+
																"    normalize_on(U, λP:(num → num → real). &0, ω, y, vec_form_basis⟨n, k⟩(a))"))))
											}))))
							})),
						Case(
							"at x the value is the local form's expansion",
							b.ForEach(func(P *Expr[Fun2[Nat, Nat, Real]]) Action {
								return By(
									inU,
									parts[0],
									parts[2],
									same.At(x),
									agree.At(x),
									At(
										FormExpansion,
										n,
										k,
										V,
										b.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]](
											"normalize_on(V, λP:(num → num → real). &0, ω)"),
										x,
										P))
							}))))
			}))
		// Simp opens the goal alone; Unfold would also open the vec_form_on the local hypothesis spells.
		arg.Do(Simp(Fwd(FormOnDef)))
		arg.Show(
			"U is open, the coefficients are smooth on U, and the expansion holds on U",
			SplitConjAll(
				Case(
					"U is open",
					By(open)),
				Case(
					"each coefficient is smooth near every point of U, so on U",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("a")
						index := b.Assume()
						b.Show(
							"smooth near every point, so smooth on U",
							By(
								index,
								nearby,
								vec_smooth.SmoothLocal.At(n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). "+
									"    normalize_on(U, λP:(num → num → real). &0, ω, y, vec_form_basis⟨n, k⟩(a))"))))
					})),
				Case(
					"on U the normalized form is the local expansion, and off U it is zero",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"on U the value and the coefficients are ω's, whose expansion holds there",
							func(c *Argument, inU Fact) {
								c.Do(GroupPremises(inU, agree.At(x)).Rw())
								c.Show(
									"the local expansion at x, its real sum read as a module sum",
									By(
										inU,
										nearby.At(x),
										At(FormIndicesFinite, n, k),
										real_sum.RealModuleSum.At(
											c.TermAs[Fun[Fun[Nat, Nat], Real]](
												"λa:(num → num). ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)"),
											c.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"))))
							})
						b.Otherwise(
							"off U both sides are zero",
							func(c *Argument, offU Fact) {
								c.Do(GroupPremises(offU, vanish.At(x)).Rw())
								c.Show(
									"the right side vanishes off U too",
									By(offU))
							})
					}))))
	}),
})}

// FormModuleOperations — the module of k-forms on U has the k-forms for
// its vectors, and its zero, addition, negation and scaling are the
// pointwise ones: those of the function module it restricts.
var FormModuleOperations = formModuleOperationsThm{family.Add(registry.ProofEntry{
	Name: "FormModuleOperations",
	Key:  "prop_f0de2a12b50524f4",
	Build: family.Theorem(
		"∀n k:num. ∀U:set(num → real). "+
			"    vec_form_module⟨n⟩(U, k).carrier = "+
			"    {ω:((num → real) → (num → num → real) → real) | vec_form_on⟨n⟩(U, k, ω)} ∧ "+
			"    vec_form_module⟨n⟩(U, k).zero = «zero» ∧ "+
			"    (∀α β:((num → real) → (num → num → real) → real). "+
			"        vec_form_module⟨n⟩(U, k).add(α, β) = "+
			"        (λx:(num → real). λP:(num → num → real). α(x, P) + β(x, P))) ∧ "+
			"    (∀α:((num → real) → (num → num → real) → real). "+
			"        vec_form_module⟨n⟩(U, k).neg(α) = (λx:(num → real). λP:(num → num → real). -α(x, P))) ∧ "+
			"    (∀c:real. ∀α:((num → real) → (num → num → real) → real). "+
			"        vec_form_module⟨n⟩(U, k).smul(c, α) = "+
			"        (λx:(num → real). λP:(num → num → real). c * α(x, P)))",
		func(a *Argument, n, k *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]]) {
			a.Do(Simp(
				Fwd(FormModuleDef),
				Fwd(function_module.FunctionModuleDef),
				Fwd(module_record.RegularModuleDef),
				Fwd(real_ring.RealRingDef)))
			a.Show(
				"each operation is the pointwise one of the function module",
				SplitConjAll(
					Case(
						"the vectors are the k-forms",
						Basic()),
					Case(
						"the zero is the zero form",
						Funext(),
						Simp(Fwd(function_module.FunZeroDef)),
						Basic()),
					Case(
						"addition is pointwise",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("α")
							b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("β")
							b.Show(
								"at each point and frame",
								Funext(),
								Simp(Fwd(function_module.FunAddDef)),
								Basic())
						})),
					Case(
						"negation is pointwise",
						Derive(func(b *Argument) {
							b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("α")
							b.Show(
								"at each point and frame",
								Funext(),
								Simp(Fwd(function_module.FunNegDef)),
								Basic())
						})),
					Case(
						"scaling is pointwise",
						Derive(func(b *Argument) {
							b.FixAs[Real]("c")
							b.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("α")
							b.Show(
								"at each point and frame",
								Funext(),
								Simp(Fwd(function_module.FunSmulDef)),
								Basic())
						}))))
		}),
})}

// FormCombination — a linear combination c·α + β of two k-forms on U is
// a k-form on U: its coefficients are the same combination of smooth
// coefficients, and at each point of U its expansion is the same
// combination of the two expansions.
var FormCombination = formCombinationThm{family.Add(registry.ProofEntry{
	Name: "FormCombination",
	Key:  "prop_b6926ba292cf76f",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀α β:((num → real) → (num → num → real) → real). " +
			"∀c:real.",
		Hypotheses: []string{
			"vec_form_on⟨n⟩(U, k, α)",
			"vec_form_on⟨n⟩(U, k, β)",
		},
		Conclusion: "vec_form_on⟨n⟩(U, k, λx:(num → real). λP:(num → num → real). c * α(x, P) + β(x, P))",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		α, β *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		c *Expr[Real],
		formA, formB Fact,
	) {
		partsA := arg.Conjuncts(
			arg.Unfolded(formA, FormOnDef),
			"U is open",
			"α's coefficients are smooth",
			"α is its expansion on U and zero off U")
		partsB := arg.Conjuncts(
			arg.Unfolded(formB, FormOnDef),
			"U is open",
			"β's coefficients are smooth",
			"β is its expansion on U and zero off U")
		indices := arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)")
		arg.Do(Simp(Fwd(FormOnDef)))
		arg.Show(
			"U is open, the coefficients are smooth, and the expansion is the combination of the two",
			SplitConjAll(
				Case(
					"U is open",
					By(partsA[0])),
				Case(
					"each coefficient is the combination of two smooth coefficients",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("a")
						index := b.Assume()
						coefficientA := b.TermAs[Fun[Fun[Nat, Real], Real]](
							"λx:(num → real). α(x, vec_form_basis⟨n, k⟩(a))")
						scaled := b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). c * α(x, vec_form_basis⟨n, k⟩(a))")
						b.Show(
							"c times a smooth function, plus a smooth function",
							By(
								partsA[0],
								index,
								partsA[1],
								partsB[1],
								euclidean_topology.OpenSubsetSpace.At(n, U),
								vec_smooth.SmoothConst.At(n, U, c),
								vec_smooth.SmoothMul.At(
									n, U, b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). c"), coefficientA),
								vec_smooth.SmoothAdd.At(
									n,
									U,
									scaled,
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). β(x, vec_form_basis⟨n, k⟩(a))"))))
					})),
				Case(
					"on U the value is the combination of the two expansions, and off U it is zero",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"on U the sums combine term by term",
							func(d *Argument, inU Fact) {
								αTerms := d.TermAs[Fun[Fun[Nat, Nat], Real]](
									"λa:(num → num). α(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)")
								βTerms := d.TermAs[Fun[Fun[Nat, Nat], Real]](
									"λa:(num → num). β(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)")
								d.Show(
									"each sum is finite, and its terms combine",
									ByArith(
										inU,
										formA,
										formB,
										At(FormExpansion, n, k, U, α, x, P),
										At(FormExpansion, n, k, U, β, x, P),
										At(FormIndicesFinite, n, k),
										real_sum.RealModuleSum.At(
											d.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
												"    (c * α(x, vec_form_basis⟨n, k⟩(a)) + β(x, vec_form_basis⟨n, k⟩(a))) * "+
												"    «minor determinant»(a, P)"),
											indices),
										real_sum.Congruence.At(
											indices,
											d.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
												"    (c * α(x, vec_form_basis⟨n, k⟩(a)) + β(x, vec_form_basis⟨n, k⟩(a))) * "+
												"    «minor determinant»(a, P)"),
											d.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
												"    c * (α(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)) + "+
												"    β(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)")),
										real_sum.Add.At(
											d.TermAs[Fun[Fun[Nat, Nat], Real]](
												"λa:(num → num). c * (α(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P))"),
											βTerms,
											indices),
										real_sum.ScalarLeft.At(c, αTerms, indices)))
							})
						b.Otherwise(
							"off U both forms vanish",
							func(d *Argument, offU Fact) {
								d.Show(
									"so does their combination",
									ByArith(offU, partsA[2].At(x, P), partsB[2].At(x, P)))
							})
					}))))
	}),
})}

// FormModule — the k-forms on an open U are a module over ℝ: a submodule
// of the module of functions of a point into functions of a frame into ℝ,
// holding the zero form and closed under linear combinations.
var FormModule = formModuleThm{family.Add(registry.ProofEntry{
	Name: "FormModule",
	Key:  "prop_69469aa674193642",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "module_on(real_ring, vec_form_module⟨n⟩(U, k))",
		Abbrev: Abbrev{
			{Name: "functions", Text: "function_module( " +
				"    function_module(regular_module(real_ring), 𝕌⟨A:num → num → real⟩), 𝕌⟨A:num → real⟩)"},
			{Name: "forms", Text: "{ω:((num → real) → (num → num → real) → real) | vec_form_on⟨n⟩(U, k, ω)}"},
		},
	}, func(arg *Argument, n, k *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]], open Fact) {
		regular := arg.Have(
			"ℝ is a module over itself",
			"module_on(real_ring, regular_module(real_ring))",
			By(module.RegularModuleOn.Read(real_ring.CommRingOn)))
		frames := arg.Have(
			"so are the functions of a frame into ℝ",
			"module_on(real_ring, function_module(regular_module(real_ring), 𝕌⟨A:num → num → real⟩))",
			By(function_module.FunModuleOn.Read(regular)))
		ambient := arg.Have(
			"and the functions of a point into those",
			"module_on(real_ring, «functions»)",
			By(function_module.FunModuleOn.Read(frames)))
		pointwise := arg.Conjuncts(
			arg.Have(
				"its zero, sum and scaling are those of the module of k-forms, the pointwise ones",
				"«functions».zero = «zero» ∧ "+
					"(∀α β:((num → real) → (num → num → real) → real). "+
					"    «functions».add(α, β) = (λx:(num → real). λP:(num → num → real). α(x, P) + β(x, P))) ∧ "+
					"(∀c:real. ∀α:((num → real) → (num → num → real) → real). "+
					"    «functions».smul(c, α) = (λx:(num → real). λP:(num → num → real). c * α(x, P)))",
				By(FormModuleDef, module_record.RestrictModuleDef, At(FormModuleOperations, n, k, U))),
			"the zero is the zero form",
			"sums are pointwise",
			"multiples are pointwise")
		zeroForm := arg.Have(
			"the zero form is a k-form: its coefficients are 0 and so is its expansion",
			"vec_form_on⟨n⟩(U, k, «zero»)",
			Simp(Fwd(FormOnDef)),
			SplitConjAll(
				Case(
					"U is open",
					By(open)),
				Case(
					"its coefficients are the constant 0",
					By(
						open,
						euclidean_topology.OpenSubsetSpace.At(n, U),
						vec_smooth.SmoothConst.At(n, U, arg.TermAs[Real]("&0")))),
				Case(
					"its expansion is a sum of zeros",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Show(
							"a module sum of zeros is zero",
							ByArith(
								At(FormIndicesFinite, n, k),
								real_sum.RealModuleSum.At(
									b.TermAs[Fun[Fun[Nat, Nat], Real]](
										"λa:(num → num). "+
											"    &0 * determinant(real_ring, k, λi:num. λj:num. COND(i < k ∧ j < k, P(a(i), j), &0))"),
									b.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)")),
								real_sum.Zero.At(b.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"))))
					}))))
		closed := arg.Have(
			"the k-forms are a submodule of it",
			"submodule(real_ring, «functions», «forms»)",
			Derive(func(b *Argument) {
				within := b.Have(
					"every function of a point into functions of a frame is a vector of it",
					"«forms» ⊆ «functions».carrier",
					Simp(
						Fwd(function_module.FunctionModuleDef),
						Fwd(function_module.FunModuleDef),
						Fwd(module_record.RegularModuleDef),
						Fwd(real_ring.RealRingDef)),
					BySets())
				hasZero := b.Have(
					"the k-forms hold its zero",
					"«functions».zero ∈ «forms»",
					By(Normalized, pointwise[0], zeroForm))
				sums := b.Have(
					"the k-forms are closed under its sum",
					Statement{
						Binders:    "∀u v:((num → real) → (num → num → real) → real).",
						Hypotheses: []string{"u ∈ «forms»", "v ∈ «forms»"},
						Conclusion: "«functions».add(u, v) ∈ «forms»",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("u")
						v := c.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("v")
						both := c.Assume()
						c.Show(
							"u + v is the combination 1·u + v",
							ByArith(both, pointwise[1].At(u, v), At(FormCombination, n, k, U, u, v, c.TermAs[Real]("&1"))))
					}))
				scaled := b.Have(
					"the k-forms are closed under its scaling",
					Statement{
						Binders:    "∀t:real. ∀u:((num → real) → (num → num → real) → real).",
						Hypotheses: []string{"t ∈ real_ring.carrier", "u ∈ «forms»"},
						Conclusion: "«functions».smul(t, u) ∈ «forms»",
					},
					Derive(func(c *Argument) {
						t := c.FixAs[Real]("t")
						u := c.FixAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("u")
						given := c.Assume()
						c.Show(
							"t·u is the combination t·u + 0",
							ByArith(
								given,
								zeroForm,
								pointwise[2].At(t, u),
								At(
									FormCombination,
									n,
									k,
									U,
									u,
									c.TermAs[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]("«zero»"),
									t)))
					}))
				b.Show(
					"a set of vectors holding the zero and closed under sums and scaling is a submodule",
					By(
						within,
						hasZero,
						sums,
						scaled,
						submodule.SubmoduleCriterion.Read(ambient).At(
							b.TermAs[Set[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]]("«forms»"))))
			}))
		arg.Show(
			"a submodule is a module under the restricted operations",
			Simp(Fwd(FormModuleDef)),
			By(
				closed,
				submodule.SubmoduleModuleOn.Read(ambient).At(
					arg.TermAs[Set[Fun2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real]]]("«forms»"))))
	}),
})}

// FormZeroDegree — a zero-form is its smooth scalar coefficient on the
// open set, with the same value on every frame and zero off the set.
var FormZeroDegree = formZeroDegreeThm{family.Add(registry.ProofEntry{
	Name: "FormZeroDegree",
	Key:  "prop_86ffc03e6e4991c4",
	Reading: "A degree-zero form is independent of every matrix argument. The coefficient " +
		"is smooth only on U; zero extension is not asserted smooth across the boundary of U.",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "vec_form_on⟨n⟩(U, 0, ω) ⇔ " +
			"vec_smooth_on⟨n⟩(U, λx:(num → real). ω(x, «empty frame»)) ∧ " +
			"ω = (λx:(num → real). λP:(num → num → real). COND(x ∈ U, ω(x, «empty frame»), &0))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		singleIndex := ctx.Lemma("∀n:num. vec_form_indices(n, 0) = {λj:num. 0}",
			func(a *Argument, n *Expr[Nat]) {
				a.Show(
					"at degree zero the tail condition makes every index entry zero",
					Simp(Fwd(FormIndicesDef), Fwd(nat_order.LessThanZeroClause), Fwd(nat_order.ZeroLessEq)),
					BySets())
			})
		emptyBasis := ctx.Lemma(
			"∀n:num. ∀a:(num → num). vec_form_basis⟨n, 0⟩(a) = «empty frame»",
			func(arg *Argument, n *Expr[Nat], a *Arrow[Nat, Nat]) {
				arg.Show(
					"every column of the frame lies outside the active block",
					Funext(),
					Simp(Fwd(formBasisDef), Fwd(nat_order.LessThanZeroClause)),
					Basic())
			})
		emptyMinor := ctx.Lemma(
			"∀P:(num → num → real). ∀a:(num → num). "+
				"    (λi:num. λj:num. COND(i < 0 ∧ j < 0, P(a(i), j), &0)) = «empty frame»",
			func(arg *Argument, P *Arrow2[Nat, Nat, Real], a *Arrow[Nat, Nat]) {
				arg.Show(
					"no entry lies in the active block of a zero minor",
					Funext(),
					Simp(Fwd(nat_order.LessThanZeroClause)),
					Basic())
			})
		emptyDeterminant := ctx.Lemma("determinant(real_ring, 0, «empty frame») = &1",
			func(a *Argument) {
				identity := a.Have(
					"every entry of the identity in dimension zero is outside its active block",
					"matrix_identity(real_ring, 0) = «empty frame»",
					Funext(),
					Simp(Fwd(matrix.MatrixIdentityDef), Fwd(nat_order.LessThanZeroClause), Fwd(real_ring.RealRingDef)),
					Basic())
				a.Show(
					"the empty frame has determinant one",
					identity.RwRev(),
					Simp(Fwd(determinant.DeterminantIdentity.Read(real_ring.CommRingOn))),
					Refl())
			})
		expansion := ctx.Lemma(
			"∀n:num. ∀ω:((num → real) → (num → num → real) → real). ∀x:(num → real). ∀P:(num → num → real). "+
				"    module_sum(real_ring.add, "+
				"        &0, "+
				"        vec_form_indices(n, 0), "+
				"        λa:(num → num). "+
				"            ω(x, vec_form_basis⟨n, 0⟩(a)) * "+
				"            determinant(real_ring, 0, λi:num. λj:num. COND(i < 0 ∧ j < 0, P(a(i), j), &0))) = "+
				"    ω(x, «empty frame»)",
			func(a *Argument, n *Expr[Nat], ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
				x *Arrow[Nat, Real], P *Arrow2[Nat, Nat, Real]) {
				addition := comm_ring.AddMonoidOn.Read(real_ring.CommRingOn)
				a.Show(
					"the single term is the coefficient times the empty minor's unit determinant",
					Simp(Fwd(singleIndex), Fwd(emptyBasis), Fwd(emptyMinor)),
					Simp(Fwd(emptyDeterminant), Fwd(real_ring.MulRightId)),
					BySets(finite_sum.ModuleSumSingle.Read(addition).At(
						a.TermAs[Set[Fun[Nat, Nat]]]("{λj:num. 0}"),
						a.TermAs[Fun[Nat, Nat]]("λj:num. 0"),
						a.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). ω(x, «empty frame»)"))))
			})
		return ctx.Theorem(headline,
			func(a *Argument, n *Expr[Nat], U *Expr[Set[Fun[Nat, Real]]],
				ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real], open Fact) {
				a.Do(Simp(Fwd(FormOnDef)))
				a.Iff()
				a.Forward(
					"the coordinate expansion reads one smooth coefficient",
					func(b *Argument, form Fact) {
						b.Show(
							"smoothness and normalized evaluation",
							SplitConj(
								Case(
									"the coefficient at the sole index is smooth",
									Derive(func(c *Argument) {
										inIndex := c.Have(
											"the zero sequence is the degree-zero index",
											"(λj:num. 0) ∈ vec_form_indices(n, 0)",
											BySets(At(singleIndex, n)))
										zeroIndex := c.TermAs[Fun[Nat, Nat]]("λj:num. 0")
										c.Show(
											"its basis is the empty frame",
											By(inIndex, form, At(emptyBasis, n, zeroIndex)))
									})),
								Case(
									"the form's value is the normalized scalar coefficient",
									Funext(),
									Derive(func(c *Argument) {
										x := c.FixAs[Fun[Nat, Real]]()
										P := c.FixAs[Fun2[Nat, Nat, Real]]()
										c.Show(
											"collapse the degree-zero expansion",
											By(form, At(expansion, n, ω, x, P)))
									}))))
					})
				a.Backward(
					"the smooth normalized coefficient satisfies the form conditions",
					func(b *Argument, scalar Fact) {
						parts := b.Conjuncts(
							scalar,
							"the scalar coefficient is smooth",
							"the form has normalized values")
						b.Show(
							"the domain, coefficients and expansion satisfy the definition",
							SplitConjAll(
								Case(
									"the domain is open",
									By(open)),
								Case(
									"each basis coefficient is the given smooth function",
									Derive(func(c *Argument) {
										index := c.FixAs[Fun[Nat, Nat]]()
										c.Show(
											"degree-zero bases are empty",
											By(Normalized, parts[0], At(emptyBasis, n, index)))
									})),
								Case(
									"the normalized value agrees with the coordinate expansion",
									Derive(func(c *Argument) {
										x := c.FixAs[Fun[Nat, Real]]()
										P := c.FixAs[Fun2[Nat, Nat, Real]]()
										c.Show(
											"the single term recovers the coefficient",
											By(parts[1], At(expansion, n, ω, x, P)))
									}))))
					})
			})
	}),
})}

// FormExpansion — at a point of its domain a form is the real sum, over
// the increasing index lists, of its coefficients times the determinants
// of the minors of the frame: the expansion FormOnDef states.
var FormExpansion = formExpansionThm{family.Add(registry.ProofEntry{
	Name: "FormExpansion",
	Key:  "prop_8fd2fd425755573d",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{
			"vec_form_on⟨n⟩(U, k, ω)",
			"x ∈ U",
		},
		Conclusion: "ω(x, P) = " +
			"Σ_{a∈vec_form_indices(n, k)} ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Arrow[Nat, Real],
		P *Arrow2[Nat, Nat, Real],
		form, inU Fact,
	) {
		expansion := arg.Conjuncts(
			arg.Unfolded(form, FormOnDef),
			"U is open",
			"the coefficients are smooth",
			"ω is its expansion on U and zero off U")[2]
		arg.Show(
			"the module sum over the finitely many index lists is the real sum",
			By(
				inU,
				expansion.At(x, P),
				At(FormIndicesFinite, n, k),
				real_sum.RealModuleSum.At(
					arg.TermAs[Fun[Fun[Nat, Nat], Real]](
						"λa:(num → num). ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)"),
					arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"))))
	}),
})}

// FormValueSmooth — at any fixed frame a form's value is a smooth function
// of the point on its open domain: there it is a finite sum of smooth
// coefficients times constant minor determinants.
var FormValueSmooth = formValueSmoothThm{family.Add(registry.ProofEntry{
	Name: "FormValueSmooth",
	Key:  "prop_e51bec5d81aa039f",
	Reading: "P is arbitrary: its entries outside the n×k block are ignored " +
		"by the form, and the frame need not be one of the coordinate frames.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "vec_smooth_on⟨n⟩(U, λx:(num → real). ω(x, P))",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		P *Arrow2[Nat, Nat, Real],
		form Fact,
	) {
		parts := arg.Conjuncts(
			arg.Unfolded(form, FormOnDef),
			"U is open",
			"the coefficients at the coordinate frames are smooth",
			"ω is its expansion on U and zero off U")
		terms := arg.Have(
			"each term of the expansion is a smooth coefficient times a constant",
			Statement{
				Binders:    "∀a:(num → num).",
				Hypotheses: []string{"a ∈ vec_form_indices(n, k)"},
				Conclusion: "vec_smooth_on⟨n⟩(U, " +
					"    λx:(num → real). ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("a")
				index := b.Assume()
				b.Show(
					"a product of smooth functions is smooth",
					By(
						parts[0],
						index,
						parts[1],
						euclidean_topology.OpenSubsetSpace.At(n, U),
						vec_smooth.SmoothConst.At(n, U, b.TermAs[Real]("«minor determinant»(a, P)")),
						vec_smooth.SmoothMul.At(
							n,
							U,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). ω(x, vec_form_basis⟨n, k⟩(a))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). «minor determinant»(a, P)"))))
			}))
		total := arg.Have(
			"so is their sum over the finitely many index lists",
			"vec_smooth_on⟨n⟩(U, "+
				"    λx:(num → real). "+
				"        Σ_{a∈vec_form_indices(n, k)} ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P))",
			By(
				parts[0],
				terms,
				At(FormIndicesFinite, n, k),
				vec_smooth.SmoothSetSum.At(
					n,
					U,
					arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"),
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Real]]("λa:(num → num). λx:(num → real). "+
						"    ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)"))))
		arg.Show(
			"on U, ω(·, P) is that sum",
			By(
				parts[0],
				total,
				form,
				FormExpansion,
				vec_smooth.SmoothCongruence.At(
					n,
					U,
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). "+
						"    Σ_{a∈vec_form_indices(n, k)} ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). ω(x, P)"))))
	}),
})}

// FormAlongSmoothMap — a form read along a smooth map, on a frame whose
// entries are smooth, is smooth. At a point x of U the form at f(x) is its
// expansion in the minors of the frame: a finite sum of its coefficients
// composed with f, smooth by the chain rule, times determinants of minors whose
// entries are entries of the frame.
var FormAlongSmoothMap = formAlongSmoothMapThm{family.Add(registry.ProofEntry{
	Name: "FormAlongSmoothMap",
	Key:  "prop_240aa4a9fd6da4a8",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀M:((num → real) → num → num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀x:(num → real). x ∈ U ⇒ f(x) ∈ V",
			"vec_form_on⟨m⟩(V, k, ω)",
			"∀i l:num. i < m ∧ l < k ⇒ vec_smooth_on⟨n⟩(U, λy:(num → real). M(y, i, l))",
		},
		Conclusion: "vec_smooth_on⟨n⟩(U, λy:(num → real). ω(f(y), M(y)))",
	}, func(
		arg *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		M *Arrow[Fun[Nat, Real], Fun2[Nat, Nat, Real]],
		open, smooth, maps, form, entries Fact,
	) {
		openV := arg.Have(
			"V is open, ω being a form on it",
			"V ∈ euclidean_topology(m)",
			By(form, FormOnDef))
		coefficients := arg.Have(
			"at a fixed frame, ω along f is smooth on U",
			"∀P:(num → num → real). vec_smooth_on⟨n⟩(U, λy:(num → real). ω(f(y), P))",
			Derive(func(b *Argument) {
				P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
				b.Show(
					"ω(·, P) is smooth on V and f is a smooth map of U into V",
					By(
						maps,
						open,
						openV,
						form,
						smooth,
						FormValueSmooth.At(m, k, V, ω, P),
						vec_smooth.SmoothCompose.At(U, V, f,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). ω(z, P)"))))
			}))
		terms := arg.Have(
			"each term of the expansion at f(y) is smooth on U",
			Statement{
				Binders:    "∀a:(num → num).",
				Hypotheses: []string{"a ∈ vec_form_indices(m, k)"},
				Conclusion: "vec_smooth_on⟨n⟩(U, " +
					"    λy:(num → real). ω(f(y), vec_form_basis⟨m, k⟩(a)) * «minor determinant»(a, M(y)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("a")
				inIndices := b.Assume()
				minorEntries := b.Have(
					"the entries of the minor at a are entries of M, at the rows a(r) below m",
					Statement{
						Binders:    "∀r s:num.",
						Hypotheses: []string{"r < k", "s < k"},
						Conclusion: "vec_smooth_on⟨n⟩(U, λy:(num → real). COND(r < k ∧ s < k, M(y, a(r), s), &0))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("r")
						s := c.FixAs[Nat]("s")
						bounds := c.Conjuncts(
							c.Assume(),
							"r is below k",
							"s is below k")
						row := c.Have(
							"the row a(r) lies below m",
							"a(r) < m",
							BySets(inIndices, bounds[0], FormIndicesDef.At(m, k)))
						c.Show(
							"inside the k×k block the entry is M's",
							By(bounds[0], bounds[1], row, entries.At(c.TermAs[Nat]("a(r)"), s)))
					}))
				minor := b.Have(
					"so the determinant of the minor is smooth on U",
					"vec_smooth_on⟨n⟩(U, λy:(num → real). «minor determinant»(a, M(y)))",
					By(
						open,
						minorEntries,
						vec_smooth.SmoothDeterminant.At(n, k, U,
							b.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]](
								"λy:(num → real). λi:num. λj:num. COND(i < k ∧ j < k, M(y, a(i), j), &0)"))))
				b.Show(
					"a product of smooth functions is smooth",
					By(
						open,
						coefficients.At(b.TermAs[Fun2[Nat, Nat, Real]]("vec_form_basis⟨m, k⟩(a)")),
						minor,
						vec_smooth.SmoothMul.At(n, U,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ω(f(y), vec_form_basis⟨m, k⟩(a))"),
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). «minor determinant»(a, M(y))"))))
			}))
		total := arg.Have(
			"so is their sum over the finitely many index lists",
			"vec_smooth_on⟨n⟩(U, "+
				"    λy:(num → real). "+
				"        Σ_{a∈vec_form_indices(m, k)} ω(f(y), vec_form_basis⟨m, k⟩(a)) * "+
				"        «minor determinant»(a, M(y)))",
			By(
				open,
				terms,
				FormIndicesFinite.At(m, k),
				vec_smooth.SmoothSetSum.At(n, U,
					arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(m, k)"),
					arg.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Real], Real]]("λa:(num → num). λy:(num → real). "+
						"    ω(f(y), vec_form_basis⟨m, k⟩(a)) * «minor determinant»(a, M(y))"))))
		expansion := arg.Have(
			"on U, ω at f(y) is that sum, f(y) lying in V",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ U"},
				Conclusion: "Σ_{a∈vec_form_indices(m, k)} ω(f(y), vec_form_basis⟨m, k⟩(a)) * " +
					"«minor determinant»(a, M(y)) = " +
					"ω(f(y), M(y))",
			},
			Derive(func(b *Argument) {
				y := b.VecFixAs[Real, DimN]("y")
				inU := b.Assume()
				b.Show(
					"the expansion of ω at f(y)",
					By(form, inU, maps.At(y), FormExpansion.At(m, k, V, ω, f.Apply(y), M.Apply(y))))
			}))
		arg.Show(
			"smoothness passes to a function agreeing with it on the open set U",
			By(
				open,
				expansion,
				total,
				vec_smooth.SmoothCongruence.At(n, U,
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). "+
						"    Σ_{a∈vec_form_indices(m, k)} ω(f(y), vec_form_basis⟨m, k⟩(a)) * «minor determinant»(a, M(y))"),
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). ω(f(y), M(y))"))))
	}),
})}

// FormPartialDerivative — the partial derivative of a form read along a
// smooth map on a moving frame is its derivative with the frame held
// still, plus, for each column, the form at the frame with that column
// replaced by its derivative. On U the form is the sum over the increasing
// index lists of its coefficients composed with the map times the minors of
// the frame (FormExpansion); the product rule differentiates each term, the coefficient
// part being the derivative with the frame held still and the minor part a
// sum over the columns (vec_smooth.PartialDerivativeDeterminant), which
// regroups by column into the form at the column-replaced frames.
var FormPartialDerivative = formPartialDerivativeThm{family.Add(registry.ProofEntry{
	Name: "FormPartialDerivative",
	Key:  "prop_12672617980d477a",
	Build: family.Theorem(Statement{
		Binders: "∀n m k:num. " +
			"∀U V:set(num → real). " +
			"∀f:((num → real) → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀M:((num → real) → num → num → real). " +
			"∀D:(num → num → real). " +
			"∀r:num. " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
			"∀y:(num → real). y ∈ U ⇒ f(y) ∈ V",
			"vec_form_on⟨m⟩(V, k, ω)",
			"x ∈ U",
			"r < n",
			"∀i l:num. i < m ∧ l < k ⇒ partial_derivative_at(λy:(num → real). M(y, i, l), r, x, D(i, l))",
		},
		Conclusion: "partial_derivative_at(λy:(num → real). ω(f(y), M(y)), " +
			"    r, " +
			"    x, " +
			"    partial_derivative(λy:(num → real). ω(f(y), M(x)), r, x) + " +
			"    Σ_{l<k} ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c))))",
		Abbrev: Abbrev{
			{Name: "minor", Text: "λP:(num → num → real). λa:(num → num). λi:num. λj:num. " +
				"    COND(i < k ∧ j < k, P(a(i), j), &0)"},
			{Name: "coefficient", Text: "λa:(num → num). λy:(num → real). ω(f(y), vec_form_basis⟨m, k⟩(a))"},
			{Name: "differentiated", Text: "λa:(num → num). λl:num. λi:num. λj:num. " +
				"    COND(j = l, COND(i < k ∧ j < k, D(a(i), j), &0), «minor»(M(x), a, i, j))"},
		},
	}, func(
		arg *Argument,
		n, m, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		f *VecFun[Real, DimN, DimM],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		M *Arrow[Fun[Nat, Real], Fun2[Nat, Nat, Real]],
		D *Arrow2[Nat, Nat, Real],
		r *Expr[Nat],
		x *Arrow[Nat, Real],
		open, smooth, maps, form, inU, below, entries Fact,
	) {
		parts := arg.Conjuncts(
			arg.Unfolded(form, FormOnDef),
			"V is open",
			"the coefficients of ω are smooth on V",
			"ω is its coordinate expansion")
		indices := arg.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(m, k)")
		finite := arg.Have(
			"there are finitely many increasing index lists",
			"finite(vec_form_indices(m, k))",
			Cite(FormIndicesFinite))
		coefficients := arg.Have(
			"each coefficient composed with f has a partial derivative along r at x",
			Statement{
				Binders: "∀a:(num → num).",
				Hypotheses: []string{
					"a ∈ vec_form_indices(m, k)",
				},
				Conclusion: "partial_derivative_at(«coefficient»(a), " +
					"    r, " +
					"    x, " +
					"    partial_derivative(«coefficient»(a), r, x))",
			},
			Derive(func(b *Argument) {
				index := b.FixAs[Fun[Nat, Nat]]("a")
				inIndices := b.Assume()
				b.Show(
					"the coefficient is smooth on V, so its composite with f is smooth on U",
					By(
						parts[0],
						parts[1].At(index),
						maps,
						below,
						open,
						inIndices,
						inU,
						smooth,
						vec_smooth.SmoothCompose.At(U, V, f,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("λw:(num → real). ω(w, vec_form_basis⟨m, k⟩(a))")),
						vec_smooth.SmoothPartial.At(n, U,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("«coefficient»(a)"), r)))
			}))
		minorEntries := arg.Have(
			"each entry of a minor of M has its partial derivative along r at x",
			Statement{
				Binders: "∀a:(num → num). ∀i j:num.",
				Hypotheses: []string{
					"a ∈ vec_form_indices(m, k)",
					"i < k",
					"j < k",
				},
				Conclusion: "partial_derivative_at(λy:(num → real). «minor»(M(y), a, i, j), " +
					"    r, " +
					"    x, " +
					"    COND(i < k ∧ j < k, D(a(i), j), &0))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("a")
				b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"a is an increasing index list",
					"i is below k",
					"j is below k")
				row := b.Have(
					"the row a(i) of M lies below m",
					"a(i) < m",
					BySets(given[0], given[1], FormIndicesDef.At(m, k)))
				b.Show(
					"inside the k×k block the entry is M's",
					CondRewrite(),
					By(given[1], given[2], row, entries.At(b.TermAs[Nat]("a(i)"), j)))
			}))
		minors := arg.Have(
			"each minor of M has its partial derivative: one column differentiated at a time",
			Statement{
				Binders: "∀a:(num → num).",
				Hypotheses: []string{
					"a ∈ vec_form_indices(m, k)",
				},
				Conclusion: "partial_derivative_at(λy:(num → real). «minor determinant»(a, M(y)), " +
					"    r, " +
					"    x, " +
					"    Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l)))",
			},
			Derive(func(b *Argument) {
				index := b.FixAs[Fun[Nat, Nat]]("a")
				inIndices := b.Assume()
				b.Show(
					"the derivative of a determinant",
					By(
						inIndices,
						minorEntries.At(index),
						vec_smooth.PartialDerivativeDeterminant.At(k, r,
							b.TermAs[Fun3[Fun[Nat, Real], Nat, Nat, Real]]("λy:(num → real). «minor»(M(y), a)"),
							b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λj:num. COND(i < k ∧ j < k, D(a(i), j), &0)"),
							x)))
			}))
		terms := arg.Have(
			"each term of the expansion along the moving frame, by the product rule",
			Statement{
				Binders: "∀a:(num → num).",
				Hypotheses: []string{
					"a ∈ vec_form_indices(m, k)",
				},
				Conclusion: "partial_derivative_at( " +
					"    λy:(num → real). «coefficient»(a, y) * «minor determinant»(a, M(y)), " +
					"    r, " +
					"    x, " +
					"    partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x)) + " +
					"    «coefficient»(a, x) * Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l)))",
			},
			Derive(func(b *Argument) {
				index := b.FixAs[Fun[Nat, Nat]]("a")
				inIndices := b.Assume()
				b.Show(
					"product rule",
					By(inIndices, coefficients.At(index), minors.At(index), vec_smooth.PartialDerivativeMul))
			}))
		moving := arg.Have(
			"so the form along the moving frame has the derivative of its expansion",
			"partial_derivative_at(λy:(num → real). ω(f(y), M(y)), "+
				"    r, "+
				"    x, "+
				"    Σ_{a∈vec_form_indices(m, k)} (partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x)) + «coefficient»(a, x) * Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l))))",
			By(
				finite,
				terms,
				form,
				At(FormExpansion, m, k, V, ω),
				maps,
				below,
				open,
				inU,
				At(vec_smooth.PartialDerivativeSetSum,
					indices,
					arg.Term("λa:(num → num). λy:(num → real). «coefficient»(a, y) * «minor determinant»(a, M(y))"),
					arg.Term("λa:(num → num). "+
						"    partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x)) + "+
						"    «coefficient»(a, x) * Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l))"),
					r, x),
				At(vec_smooth.PartialDerivativeOpenLocal, n, U,
					arg.Term("λy:(num → real). ω(f(y), M(y))"),
					arg.Term("λy:(num → real). "+
						"    Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, y) * «minor determinant»(a, M(y))"),
					r, x)))
		frozenTerms := arg.Have(
			"each term of the expansion along the frame held at x",
			Statement{
				Binders: "∀a:(num → num).",
				Hypotheses: []string{
					"a ∈ vec_form_indices(m, k)",
				},
				Conclusion: "partial_derivative_at( " +
					"    λy:(num → real). «coefficient»(a, y) * «minor determinant»(a, M(x)), " +
					"    r, " +
					"    x, " +
					"    partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x)))",
			},
			Derive(func(b *Argument) {
				index := b.FixAs[Fun[Nat, Nat]]("a")
				inIndices := b.Assume()
				b.Show(
					"the minor is a constant factor",
					ByArith(
						inIndices,
						coefficients.At(index),
						vec_smooth.PartialDerivativeScale.At(
							b.TermAs[Fun[Fun[Nat, Real], Real]]("«coefficient»(a)"),
							r, x,
							b.TermAs[Real]("«minor determinant»(a, M(x))"),
							b.TermAs[Real]("partial_derivative(«coefficient»(a), r, x)"))))
			}))
		frozen := arg.Have(
			"the derivative with the frame held at x is the coefficient part",
			"partial_derivative(λy:(num → real). ω(f(y), M(x)), r, x) = "+
				"Σ_{a∈vec_form_indices(m, k)} partial_derivative(«coefficient»(a), r, x) * "+
				"«minor determinant»(a, M(x))",
			By(
				finite,
				frozenTerms,
				form,
				At(FormExpansion, m, k, V, ω),
				maps,
				below,
				open,
				inU,
				At(vec_smooth.PartialDerivativeSetSum,
					indices,
					arg.Term("λa:(num → num). λy:(num → real). «coefficient»(a, y) * «minor determinant»(a, M(x))"),
					arg.Term("λa:(num → num). "+
						"    partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x))"),
					r, x),
				At(vec_smooth.PartialDerivativeOpenLocal, n, U,
					arg.Term("λy:(num → real). ω(f(y), M(x))"),
					arg.Term("λy:(num → real). "+
						"    Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, y) * «minor determinant»(a, M(x))"),
					r, x),
				vec_smooth.PartialDerivativeValue))
		replacedMinors := arg.Have(
			"a minor of the frame with column l replaced is the minor with column l differentiated",
			Statement{
				Binders: "∀a:(num → num). ∀l:num.",
				Hypotheses: []string{
					"l < k",
				},
				Conclusion: "«minor»(λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c)), a) = «differentiated»(a, l)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("a")
				b.FixAs[Nat]("l")
				column := b.Assume()
				b.Show(
					"entry by entry",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.FixAs[Nat]("j")
						c.Show(
							"the two agree in and out of the block",
							ByArith(column))
					}))
			}))
		columns := arg.Have(
			"the form at the frame with column l replaced, expanded",
			Statement{
				Binders: "∀l:num.",
				Hypotheses: []string{
					"l < k",
				},
				Conclusion: "ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c))) = " +
					"Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, x) * " +
					"determinant(real_ring, k, «differentiated»(a, l))",
			},
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				column := b.Assume()
				replaced := b.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c))")
				expanded := b.Have(
					"the expansion at f(x)",
					"ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c))) = "+
						"Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, x) * "+
						"«minor determinant»(a, λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c)))",
					By(form, maps.At(x), inU, FormExpansion.At(m, k, V, ω, b.TermAs[Fun[Nat, Real]]("f(x)"), replaced)))
				termwise := b.Have(
					"term by term",
					"∀a:(num → num). "+
						"    «coefficient»(a, x) * "+
						"    «minor determinant»(a, λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c))) = "+
						"    «coefficient»(a, x) * determinant(real_ring, k, «differentiated»(a, l))",
					Derive(func(c *Argument) {
						index := c.FixAs[Fun[Nat, Nat]]("a")
						c.Show(
							"the minors agree",
							By(column, replacedMinors.At(index, l)))
					}))
				b.Show(
					"so the sums agree",
					By(termwise, expanded, real_sum.CongruenceEverywhere))
			}))
		regrouped := arg.Have(
			"the minor part regroups by column into the form at the column-replaced frames",
			"Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, x) * "+
				"Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l)) = "+
				"Σ_{l<k} ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c)))",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(real_sum.ScalarLeft)))
				entries := b.TermAs[Fun2[Fun[Nat, Nat], Nat, Real]](
					"λa:(num → num). λl:num. «coefficient»(a, x) * determinant(real_ring, k, «differentiated»(a, l))")
				columnsBelow := b.TermAs[Set[Nat]]("{l:num | l < k}")
				exchanged := b.Have(
					"the two finite sums exchange",
					"Σ_{a∈vec_form_indices(m, k)} Σ_{l<k} «coefficient»(a, x) * "+
						"determinant(real_ring, k, «differentiated»(a, l)) = "+
						"Σ_{l<k} Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, x) * "+
						"determinant(real_ring, k, «differentiated»(a, l))",
					By(finite, num_segment.FiniteBelowStrict.At(k), real_sum.Swap.At(indices, columnsBelow, entries)))
				b.Show(
					"each column sums to the form at its replaced frame",
					exchanged.Rw(),
					By(
						columns,
						real_sum.Congruence.At(columnsBelow,
							b.TermAs[Fun[Nat, Real]]("λl:num. "+
								"    Σ_{a∈vec_form_indices(m, k)} «coefficient»(a, x) * "+
								"    determinant(real_ring, k, «differentiated»(a, l))"),
							b.TermAs[Fun[Nat, Real]]("λl:num. ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c)))"))))
			}))
		split := arg.Have(
			"the derivative splits into the coefficient part and the minor part",
			"Σ_{a∈vec_form_indices(m, k)} (partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x)) + «coefficient»(a, x) * Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l))) = "+
				"partial_derivative(λy:(num → real). ω(f(y), M(x)), r, x) + "+
				"Σ_{l<k} ω(f(x), λi:num. λc:num. COND(c = l, D(i, l), M(x, i, c)))",
			By(
				finite,
				frozen,
				regrouped,
				real_sum.Add.At(
					arg.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
						"    partial_derivative(«coefficient»(a), r, x) * «minor determinant»(a, M(x))"),
					arg.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
						"    «coefficient»(a, x) * Σ_{l<k} determinant(real_ring, k, «differentiated»(a, l))"),
					indices)))
		arg.Show(
			"so the derivative is the frozen one plus the column-replaced forms",
			By(split, moving))
	}),
})}

// FormAlternating — at each point a form reads only the n×k block of its
// frame, is linear in each of the k columns, and vanishes when two of
// them are equal: on U it is its expansion, a combination of the minor
// determinants weighted by its coefficients at the point, which has the
// three properties, and off U it is 0.
var FormAlternating = formAlternatingThm{family.Add(registry.ProofEntry{
	Name: "FormAlternating",
	Key:  "prop_b01d75f64bc07ac",
	Reading: "The point x is arbitrary: off U every value is zero and all three " +
		"clauses hold trivially. Equal columns need agree only in the n rows the form reads.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)"},
		Conclusion: "«reads the block»(ω(x)) ∧ " +
			"«column linear»(ω(x)) ∧ " +
			"(∀P:(num → num → real). ∀i j:num. " +
			"    i < j ∧ j < k ∧ (∀r:num. r < n ⇒ P(r, i) = P(r, j)) ⇒ ω(x, P) = &0)",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		x *Arrow[Nat, Real],
		form Fact,
	) {
		arg.Cases(arg.Term("x ∈ U"))
		arg.When(
			"on U, ω(x, ·) is the combination of the minor determinants weighted by its coefficients at x",
			func(b *Argument, inU Fact) {
				sum := b.Have(
					"on U, ω(x, P) is its expansion in the minor determinants",
					"∀P:(num → num → real). "+
						"    ω(x, P) = "+
						"    Σ_{a∈vec_form_indices(n, k)} ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)",
					b.ForEach(func(P *Expr[Fun2[Nat, Nat, Real]]) Action {
						return By(form, inU, At(FormExpansion, n, k, U, ω, x, P))
					}))
				expansion := b.Conjuncts(
					At(
						MinorCombinationAlternating,
						n,
						k,
						b.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). ω(x, vec_form_basis⟨n, k⟩(a))")),
					"the expansion reads only the block",
					"the expansion is linear in each column",
					"the expansion vanishes on two columns equal below row n")
				b.Show(
					"so ω(x, ·) has the three properties of its expansion",
					SplitConjAll(
						Case(
							"ω(x, ·) reads only the block",
							Derive(func(d *Argument) {
								P := d.FixAs[Fun2[Nat, Nat, Real]]("P")
								Q := d.FixAs[Fun2[Nat, Nat, Real]]("Q")
								agree := d.Assume()
								d.Show(
									"as its expansion does",
									By(agree, sum.At(P), sum.At(Q), expansion[0].At(P, Q)))
							})),
						Case(
							"ω(x, ·) is linear in each column",
							Derive(func(d *Argument) {
								P := d.FixAs[Fun2[Nat, Nat, Real]]("P")
								j := d.FixAs[Nat]("j")
								u := d.FixAs[Fun[Nat, Real]]("u")
								v := d.FixAs[Fun[Nat, Real]]("v")
								c := d.FixAs[Real]("c")
								inside := d.Assume()
								d.Show(
									"as its expansion is",
									By(
										inside,
										sum.At(d.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = j, c * u(i) + v(i), P(i, l))")),
										sum.At(d.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = j, u(i), P(i, l))")),
										sum.At(d.TermAs[Fun2[Nat, Nat, Real]]("λi:num. λl:num. COND(l = j, v(i), P(i, l))")),
										expansion[1].At(P, j, u, v, c)))
							})),
						Case(
							"ω(x, ·) vanishes on two columns equal below row n",
							Derive(func(d *Argument) {
								P := d.FixAs[Fun2[Nat, Nat, Real]]("P")
								i := d.FixAs[Nat]("i")
								j := d.FixAs[Nat]("j")
								equal := d.Assume()
								d.Show(
									"as its expansion does",
									By(equal, sum.At(P), expansion[2].At(P, i, j)))
							}))))
			})
		arg.Otherwise(
			"off U, ω(x, ·) is zero and the three properties hold trivially",
			func(b *Argument, offU Fact) {
				zero := b.Have(
					"off U every value of ω at x is zero",
					"∀P:(num → num → real). ω(x, P) = &0",
					b.ForEach(func(P *Expr[Fun2[Nat, Nat, Real]]) Action {
						return By(offU, form, FormOnDef)
					}))
				b.Show(
					"each property reads 0 = 0",
					By(zero, real_ring.MulRightZero, real_ring.AddRightId))
			})
	}),
})}

// FormFromAlternating — a function of a point and a frame, zero off an
// open set, that on the set reads only the n×k block, is linear in each
// column and vanishes on two equal adjacent columns, is a k-form as soon
// as its coefficients at the coordinate frames are smooth: at each point
// of the set it is its alternating expansion in the minors.
var FormFromAlternating = formFromAlternatingThm{family.Add(registry.ProofEntry{
	Name: "FormFromAlternating",
	Key:  "prop_d95c4e9626949b92",
	Reading: "Alternation is asked only of adjacent columns equal in every " +
		"row, the weakest form of it; FormAlternating gives back the strongest. " +
		"The coordinate expansion of FormOnDef is the conclusion, not a hypothesis.",
	Build: family.Theorem(Statement{
		Binders: "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"∀a:(num → num). " +
				"    a ∈ vec_form_indices(n, k) ⇒ " +
				"    vec_smooth_on⟨n⟩(U, λx:(num → real). ω(x, vec_form_basis⟨n, k⟩(a)))",
			"∀x:(num → real). ∀P:(num → num → real). x ∉ U ⇒ ω(x, P) = &0",
			"∀x:(num → real). ∀P Q:(num → num → real). " +
				"    x ∈ U ∧ (∀i j:num. i < n ∧ j < k ⇒ P(i, j) = Q(i, j)) ⇒ ω(x, P) = ω(x, Q)",
			"∀x:(num → real). ∀P:(num → num → real). ∀j:num. ∀u v:(num → real). ∀c:real. " +
				"    x ∈ U ∧ j < k ⇒ " +
				"    ω(x, λi:num. λl:num. COND(l = j, c * u(i) + v(i), P(i, l))) = " +
				"    c * ω(x, λi:num. λl:num. COND(l = j, u(i), P(i, l))) + " +
				"    ω(x, λi:num. λl:num. COND(l = j, v(i), P(i, l)))",
			"∀x:(num → real). ∀P:(num → num → real). ∀j:num. " +
				"    x ∈ U ∧ j + 1 < k ∧ (∀i:num. P(i, j) = P(i, j + 1)) ⇒ ω(x, P) = &0",
		},
		Conclusion: "vec_form_on⟨n⟩(U, k, ω)",
	}, func(
		a *Argument,
		n, k *Expr[Nat],
		U *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		open, smooth, outside, block, linear, alternating Fact,
	) {
		a.Do(Simp(Fwd(FormOnDef)))
		a.Show(
			"the domain is open, the coefficients smooth, and ω is its expansion on U and zero off U",
			SplitConjAll(
				Case(
					"the domain is open",
					By(open)),
				Case(
					"the coefficients at the coordinate frames are smooth",
					By(smooth)),
				Case(
					"each value is the expansion on U and zero off U",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Cases(b.Term("x ∈ U"))
						b.When(
							"on U, ω(x, ·) is its alternating expansion",
							func(c *Argument, inU Fact) {
								indices := c.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)")
								c.Show(
									"alternating at x, ω(x, ·) is the sum of its values at the coordinate "+
										"frames times the minor determinants, a real sum read as the module sum",
									By(
										inU,
										block,
										linear,
										alternating,
										At(FormIndicesFinite, n, k),
										real_sum.RealModuleSum.At(
											c.TermAs[Fun[Fun[Nat, Nat], Real]]("λa:(num → num). "+
												"    ω(x, vec_form_basis⟨n, k⟩(a)) * "+
												"    determinant(real_ring, k, λi:num. λj:num. COND(i < k ∧ j < k, P(a(i), j), &0))"),
											indices),
										At(
											AlternatingExpansion,
											n,
											k,
											c.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λQ:(num → num → real). ω(x, Q)"),
											P)))
							})
						b.Otherwise(
							"off U, ω vanishes",
							func(c *Argument, offU Fact) {
								c.Show(
									"ω(x, P) is 0 off U, as assumed",
									By(offU, outside.At(x, P)))
							})
					}))))
	}),
})}

// FormAboveDimension — a form of degree greater than the ambient dimension
// vanishes. Its coordinate expansion is empty, and the form is zero off U.
var FormAboveDimension = formAboveDimensionThm{family.Add(registry.ProofEntry{
	Name: "FormAboveDimension",
	Key:  "prop_5d9061fb368aaaad",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀U:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)", "n < k"},
		Conclusion: "ω = «zero»",
	},
		func(
			a *Argument,
			n, k *Expr[Nat],
			U *Expr[Set[Fun[Nat, Real]]],
			ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
			form, above Fact,
		) {
			empty := a.Have(
				"there are no increasing index lists of degree k",
				"vec_form_indices(n, k) = ∅",
				Derive(func(b *Argument) {
					noList := b.Have(
						"an active entry at position n cannot satisfy both index bounds",
						"∀a:(num → num). a ∈ vec_form_indices(n, k) ⇒ ⊥",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Nat, Nat]]("a")
							list := c.Assume()
							conditions := c.Conjuncts(
								c.Unfolded(list, FormIndicesDef),
								"the entries are below n",
								"the entries are strictly increasing",
								"the entries from k onward are zero")
							lower := c.Have(
								"an entry is at least its position",
								"∀j:num. j < k ⇒ j ≤ a(j)",
								Derive(func(d *Argument) {
									d.Induct("j")
									d.Base(
										"the first entry is nonnegative",
										By(nat_order.ZeroLessEq.At(d.TermAs[Nat]("a(0)"))))
									d.Step(
										"the next entry is strictly greater than the preceding one",
										func(e *Argument, ih Fact) {
											j := e.TermAs[Nat]("j")
											next := e.TermAs[Nat]("suc(j)")
											e.Show(
												"the entry at the successor also bounds its position",
												ByArith(ih, conditions[1].At(j, next)))
										})
								}))
							c.Show(
								"the entry at position n would be both below and at least n",
								ByArith(above, conditions[0].At(n), lower.At(n)))
						}))
					b.Show(
						"the index set has no members",
						BySets(noList))
				}))
			a.Do(Funext())
			x := a.FixAs[Fun[Nat, Real]]("x")
			P := a.FixAs[Fun2[Nat, Nat, Real]]("P")
			a.Cases(a.Term("x ∈ U"))
			a.When(
				"on U the expansion sums over the empty index set",
				func(b *Argument, inU Fact) {
					b.Show(
						"the empty sum is zero",
						By(Normalized, empty, inU, form, FormExpansion.At(n, k, U, ω, x, P), real_sum.Clauses))
				})
			a.Otherwise(
				"off U the form vanishes by definition",
				func(b *Argument, offU Fact) {
					expansion := b.Conjuncts(
						b.Unfolded(form, FormOnDef),
						"U is open",
						"the coefficients are smooth",
						"the form is its expansion on U and zero off U")[2]
					b.Show(
						"the normalization gives the value zero",
						By(offU, expansion.At(x, P)))
				})
		}),
})}

var TopDegreeDeterminant = topDegreeDeterminantThm{family.Add(registry.ProofEntry{
	Name: "TopDegreeDeterminant",
	Key:  "prop_3826a24d833144c9",
	Reading: "P may have arbitrary entries outside its n×n block; the determinant and " +
		"the form both ignore them. The equation also holds off U and in dimension zero.",
	Deps: []registry.EntryLike{FormOnDef, FormIndicesDef, determinant.DeterminantDef},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀ω:((num → real) → (num → num → real) → real). " +
			"∀x:(num → real). " +
			"∀P:(num → num → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, n, ω)"},
		Conclusion: "ω(x, P) = ω(x, matrix_identity(real_ring, n)) * determinant(real_ring, n, P)",
	},
		"The only increasing n-list below n is the identity list with a zero tail. Its "+
			"frame is the identity matrix and its minor is P's active block; FormOnDef "+
			"therefore has one term, while off U its coefficient and the form both vanish."),
})}

// FormRestrict — a form on U, normalized to zero off an open V ⊆ U, is a
// form on V: on V it is ω, whose coefficients stay smooth on the smaller
// set and whose expansion holds there, and off V it is zero.
var FormRestrict = formRestrictThm{family.Add(registry.ProofEntry{
	Name: "FormRestrict",
	Key:  "prop_a62caec7aec75534",
	Build: family.Theorem(Statement{
		Binders:    "∀n k:num. ∀U V:set(num → real). ∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{"vec_form_on⟨n⟩(U, k, ω)", "V ∈ euclidean_topology(n)", "V ⊆ U"},
		Conclusion: "vec_form_on⟨n⟩(V, k, normalize_on(V, λP:(num → num → real). &0, ω))",
	}, func(
		arg *Argument,
		n, k *Expr[Nat],
		U, V *Expr[Set[Fun[Nat, Real]]],
		ω *Arrow2[Fun[Nat, Real], Fun2[Nat, Nat, Real], Real],
		form, open, inside Fact,
	) {
		coefficients := arg.Conjuncts(
			arg.Unfolded(form, FormOnDef),
			"U is open",
			"ω's coefficients are smooth on U",
			"ω is its expansion on U and zero off U")[1]
		normalized := At(
			functions.NormalizeOnDef,
			V,
			arg.TermAs[Fun[Fun2[Nat, Nat, Real], Real]]("λP:(num → num → real). &0"),
			ω)
		agree := arg.Have(
			"on V the normalized form is ω",
			"∀x:(num → real). x ∈ V ⇒ normalize_on(V, λP:(num → num → real). &0, ω, x) = ω(x)",
			By(normalized))
		vanish := arg.Have(
			"off V it is zero",
			Statement{
				Binders:    "∀x:(num → real).",
				Hypotheses: []string{"x ∉ V"},
				Conclusion: "normalize_on(V, λP:(num → num → real). &0, ω, x) = (λP:(num → num → real). &0)",
			},
			By(normalized))
		arg.Do(Simp(Fwd(FormOnDef)))
		arg.Show(
			"V is open, the coefficients are smooth on V, and the expansion holds on V",
			SplitConjAll(
				Case(
					"V is open",
					By(open)),
				Case(
					"each coefficient of the normalized form is smooth on V",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Nat]]("a")
						index := b.Assume()
						omegaCoefficient := b.TermAs[Fun[Fun[Nat, Real], Real]](
							"λx:(num → real). ω(x, vec_form_basis⟨n, k⟩(a))")
						onV := b.Have(
							"ω's coefficient is smooth on U, so on V",
							"vec_smooth_on⟨n⟩(V, λx:(num → real). ω(x, vec_form_basis⟨n, k⟩(a)))",
							By(index, inside, coefficients, vec_smooth.SmoothSubset.At(n, U, V, omegaCoefficient)))
						b.Show(
							"the normalized coefficient agrees with it on V",
							By(
								open,
								onV,
								agree,
								vec_smooth.SmoothCongruence.At(
									n,
									V,
									omegaCoefficient,
									b.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). "+
										"    normalize_on(V, λP:(num → num → real). &0, ω, x, vec_form_basis⟨n, k⟩(a))"))))
					})),
				Case(
					"on V the normalized form is ω's expansion, and off V it is zero",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Real]]("x")
						P := b.FixAs[Fun2[Nat, Nat, Real]]("P")
						b.Cases(b.Term("x ∈ V"))
						b.When(
							"on V the value and the coefficients are ω's",
							func(c *Argument, inV Fact) {
								inU := c.Have(
									"x lies in U",
									"x ∈ U",
									BySets(inside, inV))
								c.Do(GroupPremises(inV, agree.At(x)).Rw())
								c.Show(
									"ω's expansion at x, its real sum read as a module sum",
									By(
										inV,
										inU,
										form,
										At(FormExpansion, n, k, U, ω, x, P),
										At(FormIndicesFinite, n, k),
										real_sum.RealModuleSum.At(
											c.TermAs[Fun[Fun[Nat, Nat], Real]](
												"λa:(num → num). ω(x, vec_form_basis⟨n, k⟩(a)) * «minor determinant»(a, P)"),
											c.TermAs[Set[Fun[Nat, Nat]]]("vec_form_indices(n, k)"))))
							})
						b.Otherwise(
							"off V both sides are zero",
							func(c *Argument, offV Fact) {
								c.Do(GroupPremises(offV, vanish.At(x)).Rw())
								c.Show(
									"the right side vanishes off V too",
									By(offV))
							})
					}))))
	}),
})}
