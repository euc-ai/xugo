// unit_strip.go — the unit strips of an archimedean chart: the logarithmic
// shifts of the units are countably many and closed under quotients and
// negation, a unit strip meets the orbit of each point of ℝⁿ under them
// exactly once, its reflection is again a unit strip, and its transverse
// section is a Borel set of finite positive measure that detects membership
// in the strip.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/euclidean_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/real_valued"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// UnitLogShiftsCountable — the logarithmic shifts of the units, the vectors
// log|u(j, a)| read through an archimedean chart, are countably many: each is
// an integer combination of the logarithms of a basis of the units, and the
// integer coefficient vectors are countable.
var UnitLogShiftsCountable = unitLogShiftsCountableThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftsCountable",
	Key:  "prop_51fd418c7f94c36a",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)"},
		Conclusion: "countable(«unitShiftRange»)",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "coefficients", Text: "λm:num. " +
				"    indexed_functions({j:num | j < m - 1}, λj:num. int_of_num(0), λj:num. 𝕌⟨A:int⟩)"},
			{Name: "combination", Text: "λm:num. λε:(num → complex). λk:(num → int). λj:num. " +
				"    COND(j < n, Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|), &0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		host, chart Fact,
	) {
		m, v, ε, basis := a.Obtain3As[Nat, Fun2[Nat, Complex, Complex], Fun[Nat, Complex]](
			"choose a basis ε of the unit logarithms, read through a chart v of the m places",
			"∃m:num. ∃v:(num → complex → complex). ∃ε:(num → complex). nf_unit_basis(K, m, v, ε)",
			By(host, UnitLogBasis),
			Named("m", "v", "ε"))
		uPlaces := a.Have(
			"u enumerates the archimedean places",
			"image(u, {i:num | i < n}) = nf_arch(K)",
			By(chart, NfArchChartDef))
		vPlaces := a.Have(
			"so does v",
			"image(v, {i:num | i < m}) = nf_arch(K)",
			By(basis, NfUnitBasisDef, NfArchChartDef))
		combinations := a.TermAs[Fun2[Fun[Nat, Int], Nat, Real]](
			"λk:(num → int). λj:num. «combination»(m, ε, k, j)")
		lattice := a.Have(
			"the integer combinations of the basis logarithms are countably many",
			"countable(image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m)))",
			By(
				linear_change.LatticeCountable.At(a.TermAs[Nat]("m - 1")),
				cardinal.CountableImage.At(combinations, a.TermAs[Set[Fun[Nat, Int]]]("«coefficients»(m)"))))
		eachUnit := a.Have(
			"each unit's shift is an integer combination of the basis logarithms",
			Statement{
				Binders:    "∀a:complex.",
				Hypotheses: []string{"a ∈ nf_units(K)"},
				Conclusion: "∃k:(num → int). " +
					"    k ∈ «coefficients»(m) ∧ " +
					"    (λj:num. «unitShift»(a, j)) = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Complex]("a")
				unit := b.Assume()
				_, combination := b.ObtainAs[Fun[Nat, Int]](
					"at each of v's places the unit's logarithm is an integer combination k of the basis logarithms",
					"∃k:(num → int). ∀i:num. "+
						"    i < m ⇒ log(|v(i, a)|) = Σ_{j<m - 1} real_of_int(k(j)) * log(|v(i, ε(j))|)",
					By(unit, basis, NfUnitBasisDef.At(K, m, v, ε)),
					Named("k"))
				padded := b.TermAs[Fun[Nat, Int]]("λi:num. COND(i < m - 1, k(i), 0)")
				inLattice := b.Have(
					"k padded with zeros from m − 1 on is an integer coefficient vector",
					"(λi:num. COND(i < m - 1, k(i), 0)) ∈ «coefficients»(m)",
					Derive(func(c *Argument) {
						vanish := c.Have(
							"the padding vanishes from m − 1 on",
							"∀j:num. m - 1 ≤ j ⇒ COND(j < m - 1, k(j), 0) = 0",
							ByArith())
						c.Show(
							"and the coefficients below m − 1 are integers",
							BySets(
								vanish,
								indexed_functions.IndexedFunctionsDef.At(
									c.TermAs[Set[Nat]]("{j:num | j < m - 1}"),
									c.TermAs[Fun[Nat, Int]]("λj:num. 0"),
									c.TermAs[Fun2[Nat, Int, Bool]]("λj:num. 𝕌"))))
					}))
				shift := b.Have(
					"and the combination with these coefficients is the unit's shift",
					"(λj:num. «unitShift»(a, j)) = "+
						"(λk:(num → int). λj:num. «combination»(m, ε, k, j))(λi:num. COND(i < m - 1, k(i), 0))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Cases(c.TermAs[Bool]("j < n"))
						c.When(
							"at a place index j < n, u(j) is v at some index l",
							func(d *Argument, below Fact) {
								inPlaces := d.Have(
									"u(j) is an archimedean place",
									"u(j) ∈ nf_arch(K)",
									BySets(below, uPlaces))
								l, atL := d.ObtainAs[Nat](
									"so u(j) is v(l) for some l < m",
									"∃l:num. l < m ∧ v(l) = u(j)",
									BySets(inPlaces, vPlaces),
									Named("l"))
								atPlace := d.Have(
									"so the unit's logarithm at u(j) is the combination with coefficients k",
									"log(|u(j, a)|) = Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|)",
									By(combination.At(l), atL))
								termwise := d.Have(
									"below m − 1 padding leaves each coefficient as it is",
									Statement{
										Binders:    "∀i:num.",
										Hypotheses: []string{"i ∈ {i:num | i < m - 1}"},
										Conclusion: "real_of_int(k(i)) * log(|u(j, ε(i))|) = " +
											"real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)",
									},
									BySets())
								samePadded := d.Have(
									"so padding does not change the combination",
									"Σ_{i<m - 1} real_of_int(k(i)) * log(|u(j, ε(i))|) = "+
										"Σ_{i<m - 1} real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)",
									By(
										termwise,
										real_sum.Congruence.At(
											d.TermAs[Set[Nat]]("{i:num | i < m - 1}"),
											d.TermAs[Fun[Nat, Real]]("λi:num. real_of_int(k(i)) * log(|u(j, ε(i))|)"),
											d.TermAs[Fun[Nat, Real]](
												"λi:num. real_of_int(COND(i < m - 1, k(i), 0)) * log(|u(j, ε(i))|)"))))
								d.Show(
									"so the shift at j is the padded combination",
									By(below, atPlace, samePadded))
							})
						c.Otherwise(
							"beyond n both vanish",
							func(d *Argument, beyond Fact) {
								d.Show(
									"both are zero there",
									By(beyond))
							})
					}))
				b.Take(padded)
				b.Show(
					"so the padded k serves",
					By(inLattice, shift))
			}))
		inImage := a.Have(
			"so every unit shift is one of those combinations",
			Statement{
				Binders:    "∀y:(num → real).",
				Hypotheses: []string{"y ∈ «unitShiftRange»"},
				Conclusion: "y ∈ image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("y")
				yIn := b.Assume()
				_, shiftOf := b.ObtainAs[Complex](
					"y is the shift of a unit a",
					"∃a:complex. a ∈ nf_units(K) ∧ y = λj:num. «unitShift»(a, j)",
					BySets(yIn),
					Named("a"))
				_, combination := b.ObtainAs[Fun[Nat, Int]](
					"which is an integer combination with coefficients k",
					"∃k:(num → int). "+
						"    k ∈ «coefficients»(m) ∧ "+
						"    (λj:num. «unitShift»(a, j)) = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
					By(shiftOf, eachUnit),
					Named("k"))
				equal := b.Have(
					"so y is that combination",
					"y = (λk:(num → int). λj:num. «combination»(m, ε, k, j))(k)",
					By(shiftOf, combination))
				b.Show(
					"and lies in the image",
					BySets(equal, combination))
			}))
		contained := a.Have(
			"so the unit shifts lie among those combinations",
			"«unitShiftRange» ⊆ image(λk:(num → int). λj:num. «combination»(m, ε, k, j), «coefficients»(m))",
			BySets(inImage))
		a.Show(
			"a subset of a countable set is countable",
			By(lattice, contained, cardinal.CountableSubset))
	}),
})}

// UnitLogShiftQuotient — for units a and b, a·b⁻¹ is a unit whose logarithmic
// shift is the shift of a minus that of b: at an archimedean place the
// logarithm of a product is the sum of the logarithms, and that of an inverse
// unit is the negative.
var UnitLogShiftQuotient = unitLogShiftQuotientThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftQuotient",
	Key:  "prop_3d5ad460cab822cf",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀a b:complex.",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)", "a ∈ nf_units(K)", "b ∈ nf_units(K)"},
		Conclusion: "a * K.inv(b) ∈ nf_units(K) ∧ " +
			"(λj:num. «unitShift»(a * K.inv(b), j)) = " +
			"vec_sub(real_sub, λj:num. «unitShift»(a, j), λj:num. «unitShift»(b, j))",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		a, b *Expr[Complex],
		host, chart, aUnit, bUnit Fact,
	) {
		inverse := arg.TermAs[Complex]("K.inv(b)")
		shiftA := arg.TermAs[Fun[Nat, Real]]("λj:num. «unitShift»(a, j)")
		shiftB := arg.TermAs[Fun[Nat, Real]]("λj:num. «unitShift»(b, j)")
		aNonzero := arg.Have(
			"a is a nonzero element of K, and the inverse of b is a unit",
			"a ∈ K.carrier ∧ a ≠ complex_of_real(&0) ∧ K.inv(b) ∈ nf_units(K)",
			By(host, aUnit, bUnit, UnitInverseIn.At(K, a), UnitInverseIn.At(K, b)))
		inverseNonzero := arg.Have(
			"the inverse of b is a nonzero element of K",
			"K.inv(b) ∈ K.carrier ∧ K.inv(b) ≠ complex_of_real(&0)",
			By(host, aNonzero, UnitInverseIn.At(K, inverse)))
		quotientUnit := arg.Have(
			"a·b⁻¹ is a unit",
			"a * K.inv(b) ∈ nf_units(K)",
			By(host, aUnit, aNonzero, UnitProduct.At(K, a, inverse)))
		places := arg.Have(
			"u enumerates the archimedean places",
			"image(u, {j:num | j < n}) = nf_arch(K)",
			By(chart, NfArchChartDef))
		shift := arg.Have(
			"its shift is the shift of a minus that of b",
			"(λj:num. «unitShift»(a * K.inv(b), j)) = "+
				"vec_sub(real_sub, λj:num. «unitShift»(a, j), λj:num. «unitShift»(b, j))",
			Funext(),
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Cases(c.TermAs[Bool]("i < n"))
				c.When(
					"at a place index i < n the logarithm turns the quotient into a difference",
					func(d *Argument, below Fact) {
						embedding := d.Have(
							"u(i) is an archimedean embedding",
							"u(i) ∈ nf_embeddings(K)",
							BySets(below, places, number_field_lattice.ArchPlaces.At(K)))
						product := d.Have(
							"the logarithm of |u(i, a·b⁻¹)| is the sum of those of a and b⁻¹",
							"log(|u(i, a * K.inv(b))|) = log(|u(i, a)|) + log(|u(i, K.inv(b))|)",
							By(
								host,
								aNonzero,
								inverseNonzero,
								embedding,
								number_field_places.EmbeddingLogMul.At(K, d.TermAs[Fun[Complex, Complex]]("u(i)"), a, inverse)))
						inverted := d.Have(
							"and that of b⁻¹ is the negative of that of b",
							"log(|u(i, K.inv(b))|) = -log(|u(i, b)|)",
							By(host, bUnit, embedding, UnitLogInverse.At(K, d.TermAs[Fun[Complex, Complex]]("u(i)"), b)))
						d.Show(
							"so the shift at i is the difference",
							ByArith(
								below,
								product,
								inverted,
								vec_space.VecSubDef.At(d.TermAs[Op[Real]]("real_sub"), shiftA, shiftB, i)))
					})
				c.Otherwise(
					"beyond n all three shifts vanish",
					func(d *Argument, beyond Fact) {
						d.Show(
							"so the shift is zero, as is the difference",
							ByArith(beyond, vec_space.VecSubDef.At(d.TermAs[Op[Real]]("real_sub"), shiftA, shiftB, i)))
					})
			}))
		arg.Show(
			"so a·b⁻¹ is a unit with that shift",
			By(quotientUnit, shift))
	}),
})}

// UnitLogShiftNegative — a logarithmic unit shift vanishes from n on, and its
// negative is the shift of the inverse unit.
var UnitLogShiftNegative = unitLogShiftNegativeThm{family.Add(registry.ProofEntry{
	Name: "UnitLogShiftNegative",
	Key:  "prop_7ec6ed0d2f610312",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀d:(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_arch_chart(K, n, u)", "d ∈ «unitShiftRange»"},
		Conclusion: "vec⟨n⟩(&0, d) ∧ (λi:num. -d(i)) ∈ «unitShiftRange»",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		d *Arrow[Nat, Real],
		host, chart, dIn Fact,
	) {
		unit, shiftOf := a.ObtainAs[Complex](
			"d is the shift of a unit a",
			"∃a:complex. a ∈ nf_units(K) ∧ d = λj:num. «unitShift»(a, j)",
			BySets(dIn),
			Named("a"))
		padded := a.Have(
			"a unit shift vanishes from n on",
			"vec⟨n⟩(&0, λj:num. «unitShift»(a, j))",
			ByArith(vec_space.VecDef))
		inverseUnit := a.Have(
			"the inverse of a is a unit",
			"K.inv(a) ∈ nf_units(K)",
			By(host, shiftOf, UnitInverseIn.At(K, unit)))
		places := a.Have(
			"u enumerates the archimedean places",
			"image(u, {i:num | i < n}) = nf_arch(K)",
			By(chart, NfArchChartDef))
		negated := a.Have(
			"the shift of the inverse of a is the negative of the shift of a",
			"(λj:num. «unitShift»(K.inv(a), j)) = λi:num. -«unitShift»(a, i)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Cases(b.TermAs[Bool]("j < n"))
				b.When(
					"at a place index j < n the logarithm of an inverse unit is the negative",
					func(c *Argument, below Fact) {
						embedding := c.Have(
							"u(j) is an archimedean embedding",
							"u(j) ∈ nf_embeddings(K)",
							BySets(below, places, number_field_lattice.ArchPlaces.At(K)))
						c.Show(
							"so the shifts at j are negatives",
							By(
								host,
								shiftOf,
								embedding,
								below,
								UnitLogInverse.At(K, c.TermAs[Fun[Complex, Complex]]("u(j)"), unit)))
					})
				b.Otherwise(
					"beyond n both vanish",
					func(c *Argument, beyond Fact) {
						c.Show(
							"both are zero there",
							ByArith(beyond))
					})
			}))
		negatedD := a.Have(
			"so −d is the shift of the inverse of a",
			"(λi:num. -d(i)) = λj:num. «unitShift»(K.inv(a), j)",
			By(negated, shiftOf))
		negatedIn := a.Have(
			"so −d is a unit shift",
			"(λi:num. -d(i)) ∈ «unitShiftRange»",
			BySets(negatedD, inverseUnit))
		a.Show(
			"and d, a unit shift, vanishes from n on",
			By(shiftOf, padded, negatedIn))
	}),
})}

// UnitStripOrbitRepresentative — a unit strip B meets the orbit of each point
// of ℝⁿ under the logarithmic unit shifts exactly once: some unit shifts x
// into B, and two shifts of x into B differ by the shift of a unit, which the
// strip's uniqueness clause rules out unless they agree.
var UnitStripOrbitRepresentative = unitStripOrbitRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "UnitStripOrbitRepresentative",
	Key:  "prop_a1a832cb17714c6b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀n:num. " +
			"∀u:(num → complex → complex). " +
			"∀B:set(num → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_unit_strip(K, n, u, nf_units(K), B)",
			"x ∈ {x:num → real | vec⟨n⟩(real_of_num(0), x)}",
		},
		Conclusion: "∃d:(num → real). " +
			"    d ∈ «unitShiftRange» ∧ " +
			"    (∀e:(num → real). e ∈ «unitShiftRange» ⇒ (vec_add(real_add, x, e) ∈ B ⇔ e = d))",
		Abbrev: Abbrev{
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		B *Expr[Set[Fun[Nat, Real]]],
		x *Arrow[Nat, Real],
		host, strip, xIn Fact,
	) {
		type point = Fun[Nat, Real]
		units := a.TermAs[Set[Complex]]("nf_units(K)")
		stripLaws := NfUnitStripDef.At(K, n, u, units, B)
		unit, intoB := a.ObtainAs[Complex](
			"some unit a shifts x into B",
			"∃a:complex. a ∈ nf_units(K) ∧ (λj:num. COND(j < n, x(j) + log(|u(j, a)|), &0)) ∈ B",
			By(strip, stripLaws),
			Named("a"))
		shiftA := a.TermAs[point]("λj:num. «unitShift»(a, j)")
		paddedX := a.Have(
			"x vanishes from n on",
			"vec⟨n⟩(&0, x)",
			BySets(xIn))
		aShift := a.Have(
			"the shift of a is a unit shift",
			"(λj:num. «unitShift»(a, j)) ∈ «unitShiftRange»",
			BySets(intoB))
		translate := a.Have(
			"x translated by the shift of a is that point of B",
			"vec_add(real_add, x, λj:num. «unitShift»(a, j)) = λj:num. COND(j < n, x(j) + log(|u(j, a)|), &0)",
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				translateAt := vec_space.VecAddDef.At(b.TermAs[Op[Real]]("real_add"), x, shiftA, i)
				b.Cases(b.TermAs[Bool]("i < n"))
				b.When(
					"below n the coordinates add",
					func(c *Argument, below Fact) {
						c.Show(
							"so the coordinate at i is x(i) + log|u(i, a)|",
							ByArith(below, translateAt))
					})
				b.Otherwise(
					"from n on both vanish",
					func(c *Argument, beyond Fact) {
						c.Show(
							"since x vanishes there",
							ByArith(
								beyond,
								paddedX,
								translateAt,
								vec_space.VecDef.At(c.TermAs[Real]("&0"), c.VecAt[Real](n, "x"))))
					})
			}))
		translateIn := a.Have(
			"so x translated by the shift of a lies in B",
			"vec_add(real_add, x, λj:num. «unitShift»(a, j)) ∈ B",
			By(translate, intoB))
		onlyShift := a.Have(
			"and no other unit shift translates x into B",
			Statement{
				Binders:    "∀e:(num → real).",
				Hypotheses: []string{"e ∈ «unitShiftRange»"},
				Conclusion: "vec_add(real_add, x, e) ∈ B ⇔ e = λj:num. «unitShift»(a, j)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[point]("e")
				eIn := b.Assume()
				b.Iff()
				b.Forward(
					"a unit shift e translating x into B is the shift of a",
					func(c *Argument, eIntoB Fact) {
						other, shiftOf := c.ObtainAs[Complex](
							"e is the shift of a unit b",
							"∃b:complex. b ∈ nf_units(K) ∧ e = λj:num. «unitShift»(b, j)",
							BySets(eIn),
							Named("b"))
						chart := c.Have(
							"u is an archimedean chart",
							"nf_arch_chart(K, n, u)",
							By(strip, NfUnitStripDef))
						quotient := c.Have(
							"b·a⁻¹ is a unit whose shift is e minus the shift of a",
							"b * K.inv(a) ∈ nf_units(K) ∧ "+
								"(λj:num. «unitShift»(b * K.inv(a), j)) = vec_sub(real_sub, e, λj:num. «unitShift»(a, j))",
							By(host, chart, intoB, shiftOf, UnitLogShiftQuotient.At(K, n, u, other, unit)))
						quotientAt := c.Have(
							"so at each index the shift of b·a⁻¹ is e minus the shift of a",
							"∀j:num. «unitShift»(b * K.inv(a), j) = vec_sub(real_sub, e, λj:num. «unitShift»(a, j), j)",
							By(quotient))
						differ := c.Have(
							"so below n the two translates of x differ by the logarithms of b·a⁻¹",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j < n"},
								Conclusion: "vec_add(real_add, x, e, j) = " +
									"vec_add(real_add, x, λj:num. «unitShift»(a, j), j) + log(|u(j, b * K.inv(a))|)",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								below := d.Assume()
								d.Show(
									"adding coordinatewise",
									ByArith(
										below,
										quotientAt.At(j),
										vec_space.VecSubDef.At(d.TermAs[Op[Real]]("real_sub"), e, shiftA, j),
										vec_space.VecAddDef.At(d.TermAs[Op[Real]]("real_add"), x, e, j),
										vec_space.VecAddDef.At(d.TermAs[Op[Real]]("real_add"), x, shiftA, j)))
							}))
						same := c.Have(
							"so the strip, meeting each orbit once, holds them as one point",
							"vec_add(real_add, x, e) = vec_add(real_add, x, λj:num. «unitShift»(a, j))",
							By(differ, eIntoB, translateIn, strip, quotient, stripLaws))
						pointwise := c.Have(
							"so the two translates agree at every index",
							"∀j:num. vec_add(real_add, x, e, j) = vec_add(real_add, x, λj:num. «unitShift»(a, j), j)",
							By(same))
						c.Show(
							"so e is the shift of a",
							Funext(),
							c.ForEach(func(j *Expr[Nat]) Action {
								return ByArith(
									pointwise.At(j),
									vec_space.VecAddDef.At(c.TermAs[Op[Real]]("real_add"), x, e, j),
									vec_space.VecAddDef.At(c.TermAs[Op[Real]]("real_add"), x, shiftA, j))
							}))
					})
				b.Backward(
					"the shift of a translates x into B",
					func(c *Argument, eIsShift Fact) {
						c.Show(
							"as found",
							By(eIsShift, translateIn))
					})
			}))
		a.Take(shiftA)
		a.Show(
			"so the shift of a is the one unit shift of x into B",
			By(aShift, onlyShift))
	}),
})}

// UnitStripReflection — the reflection −B of a unit strip B is again a unit
// strip for the same chart. It is the preimage of B under x ↦ −x, so Borel; x
// moves into −B by the unit whose shift moves −x into B, as the negative of a
// unit shift is the shift of the inverse unit; two unit shifts of one point
// into −B agree, as their reflections do in B; and −B inherits the width bound
// and the radial invariance of B through the reflection.
var UnitStripReflection = unitStripReflectionThm{family.Add(registry.ProofEntry{
	Name: "UnitStripReflection",
	Key:  "prop_4d4b7f9371a3d72e",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(complex). ∀n:num. ∀u:(num → complex → complex). ∀B:set(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_unit_strip(K, n, u, nf_units(K), B)"},
		Conclusion: "nf_unit_strip(K, n, u, nf_units(K), «reflected»)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "negativeVector", Text: "λx:(num → real). λi:num. -x(i)"},
			{Name: "reflected", Text: "{x:num → real | x ∈ «space» ∧ «negativeVector»(x) ∈ B}"},
			{Name: "unitShift", Text: "λa:complex. λj:num. COND(j < n, log(|u(j, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		n *Expr[Nat],
		u *Arrow2[Nat, Complex, Complex],
		B *Expr[Set[Fun[Nat, Real]]],
		host, strip Fact,
	) {
		type point = Fun[Nat, Real]
		stripDef := NfUnitStripDef.At(K, n, u, a.TermAs[Set[Complex]]("nf_units(K)"), B)
		parts := a.Have(
			"B is a Borel set for the chart u",
			"nf_arch_chart(K, n, u) ∧ B ∈ borel_sets(euclidean_topology(n))",
			By(strip, stripDef))
		negationPadded := a.Have(
			"negation keeps ℝⁿ",
			"∀x:(num → real). x ∈ «space» ⇒ «negativeVector»(x) ∈ «space»",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				xIn := b.Assume()
				paddedX := b.Have(
					"x vanishes from n on",
					"vec⟨n⟩(&0, x)",
					BySets(xIn))
				paddedNegation := b.Have(
					"so is −x",
					"vec⟨n⟩(&0, vec_neg(real_neg, x))",
					By(vec_space.VecNeg.Read(real_ring.CommRing).At(proof.Inhabit(b.VecAt[Real](n, "x"), paddedX))))
				negation := b.Have(
					"−x is the vector of the negated coordinates",
					"vec_neg(real_neg, x) = «negativeVector»(x)",
					Funext(),
					b.ForEach(func(i *Expr[Nat]) Action { return By(vec_space.VecNegDef) }))
				negated := b.Have(
					"so the negated coordinates vanish from n on",
					"vec⟨n⟩(&0, «negativeVector»(x))",
					By(Normalized, negation, paddedX, paddedNegation))
				b.Show(
					"a point of ℝⁿ",
					BySets(Normalized, negated))
			}))
		negatedShifts := a.Have(
			"a unit shift vanishes from n on, and its negative is again a unit shift",
			"∀d:(num → real). d ∈ «unitShiftRange» ⇒ vec⟨n⟩(&0, d) ∧ «negativeVector»(d) ∈ «unitShiftRange»",
			By(host, parts, At(UnitLogShiftNegative, K, n, u)))
		negationMap := a.Have(
			"negation is the affine map x ↦ (−1)·x + 0",
			"(λx:(num → real). λi:num. -&1 * x(i) + &0) = «negativeVector»",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[Nat]("i")
				b.Show(
					"(−1)·x(i) + 0 = −x(i)",
					ByArith())
			}))
		zeroPadded := a.Have(
			"the zero vector vanishes from n on",
			"vec⟨n⟩(&0, λi:num. &0)",
			By(vec_space.VecDef))
		negatedPreimage := a.Have(
			"so B pulls back along negation to a Borel set",
			"preimage_on(«space», λx:(num → real). λi:num. -&1 * x(i) + &0, B) ∈ "+
				"borel_sets(euclidean_topology(n))",
			By(
				parts,
				euclidean_integral.AffinePreimageBorel.At(
					a.TermAs[Real]("-&1"),
					proof.Inhabit(a.VecAt[Real](n, "λi:num. &0"), zeroPadded),
					B)))
		reflectedBorel := a.Have(
			"which is the reflected set",
			"«reflected» ∈ borel_sets(euclidean_topology(n))",
			By(
				negationMap,
				negatedPreimage,
				functions.PreimageOnDef.At(
					a.TermAs[Set[point]]("«space»"),
					a.TermAs[Fun2[point, Nat, Real]]("«negativeVector»"),
					B)))
		representatives := a.Have(
			"a unit shifts each x into the reflected set",
			"∀x:(num → real). ∃a:complex. "+
				"    a ∈ nf_units(K) ∧ (λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ «reflected»",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				cut := b.Have(
					"x cut off at n is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i), &0)) ∈ «space»",
					BySets(Normalized, vec_space.VecDef, nat_order.NotLessThan))
				negatedCut := b.Have(
					"and so is its negative",
					"(λi:num. -COND(i < n, x(i), &0)) ∈ «space»",
					By(negationPadded, cut))
				_, shift := b.Obtain(
					"a unit shift d moves the negated cut into B",
					"∃d:(num → real). d ∈ «unitShiftRange» ∧ «plusShift»(d, λi:num. -COND(i < n, x(i), &0)) ∈ B",
					By(
						host,
						strip,
						negatedCut,
						UnitStripOrbitRepresentative.At(K, u, B, b.VecAt[Real](n, "λi:num. -COND(i < n, x(i), &0)"))))
				unit, inverseShift := b.Obtain(
					"−d is the shift of a unit a",
					"∃a:complex. a ∈ nf_units(K) ∧ (λj:num. COND(j < n, log(|u(j, a)|), &0)) = «negativeVector»(d)",
					BySets(Normalized, negatedShifts, shift))
				b.Take(unit)
				coordinates := b.Have(
					"coordinate by coordinate, x shifted by a is the negative of the negated cut shifted by d",
					"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) = "+
						"«negativeVector»(«plusShift»(d, λi:num. -COND(i < n, x(i), &0)))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"below n, log|u(i, a)| is −d(i)",
							func(e *Argument, below Fact) {
								logarithm := e.Have(
									"the shift of a is −d at i",
									"log(|u(i, a)|) = «negativeVector»(d, i)",
									By(below, inverseShift))
								e.Show(
									"so both sides are x(i) + log|u(i, a)|",
									ByArith(Normalized, below, logarithm, vec_space.VecAddDef))
							})
						c.Otherwise(
							"from n on d vanishes and both sides are 0",
							func(e *Argument, beyond Fact) {
								paddedD := e.Have(
									"d vanishes from n on",
									"vec⟨n⟩(&0, d)",
									By(negatedShifts, shift))
								vanishes := e.Have(
									"so d(i) = 0",
									"d(i) = &0",
									By(beyond, paddedD, vec_space.VecDef, nat_order.NotLessThan))
								e.Show(
									"and both sides are 0",
									ByArith(Normalized, beyond, vanishes, vec_space.VecAddDef))
							})
					}))
				padded := b.Have(
					"x shifted by a and cut off at n vanishes from n on",
					"vec⟨n⟩(&0, λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				negated := b.Have(
					"its negative is the negated cut shifted by d",
					"(λi:num. -COND(i < n, x(i) + log(|u(i, a)|), &0)) = "+
						"«plusShift»(d, λi:num. -COND(i < n, x(i), &0))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						coordinate := c.Have(
							"at j, by the coordinates above",
							"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0))(j) = "+
								"«negativeVector»(«plusShift»(d, λi:num. -COND(i < n, x(i), &0)), j)",
							By(coordinates))
						c.Show(
							"negating both sides",
							ByArith(Normalized, coordinate))
					}))
				reflection := b.Have(
					"so it lies in B",
					"(λi:num. -COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ B",
					By(negated, shift))
				inSpace := b.Have(
					"and the shifted x is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i) + log(|u(i, a)|), &0)) ∈ «space»",
					BySets(padded))
				b.Show(
					"so a is a unit moving x into the reflected set",
					BySets(Normalized, reflection, inSpace, inverseShift))
			}))
		stripUnique := a.Have(
			"two unit shifts of one point into B coincide",
			Statement{
				Binders: "∀x y:(num → real). ∀a:complex.",
				Hypotheses: []string{
					"x ∈ B",
					"y ∈ B",
					"a ∈ nf_units(K)",
					"∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, a)|)",
				},
				Conclusion: "x = y",
			},
			By(strip, stripDef))
		reflectedUnique := a.Have(
			"and so do two unit shifts of one point into the reflected set",
			Statement{
				Binders: "∀x y:(num → real). ∀a:complex.",
				Hypotheses: []string{
					"x ∈ «reflected»",
					"y ∈ «reflected»",
					"a ∈ nf_units(K)",
					"∀i:num. i < n ⇒ x(i) = y(i) + log(|u(i, a)|)",
				},
				Conclusion: "x = y",
			},
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[point]("y")
				b.FixAs[Complex]("a")
				given := b.Assume()
				reflections := b.Have(
					"−x and −y lie in B",
					"«negativeVector»(x) ∈ B ∧ «negativeVector»(y) ∈ B",
					BySets(given))
				shiftOfA := b.Have(
					"the shift of a is a unit shift",
					"(λj:num. COND(j < n, log(|u(j, a)|), &0)) ∈ «unitShiftRange»",
					BySets(given))
				negatedShift := b.Have(
					"and so is its negative",
					"(λi:num. -COND(i < n, log(|u(i, a)|), &0)) ∈ «unitShiftRange»",
					By(negatedShifts, shiftOfA))
				_, inverseUnit := b.Obtain(
					"the negative is the shift of a unit b",
					"∃b:complex. "+
						"    b ∈ nf_units(K) ∧ "+
						"    (λj:num. COND(j < n, log(|u(j, b)|), &0)) = λi:num. -COND(i < n, log(|u(i, a)|), &0)",
					BySets(Normalized, negatedShift))
				negatedRelation := b.Have(
					"−x is −y shifted by the unit b",
					"∀i:num. i < n ⇒ «negativeVector»(x, i) = «negativeVector»(y, i) + log(|u(i, b)|)",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						logarithm := c.Have(
							"log|u(i, b)| is −log|u(i, a)|",
							"log(|u(i, b)|) = -log(|u(i, a)|)",
							By(below, inverseUnit))
						c.Show(
							"negating x(i) = y(i) + log|u(i, a)|",
							ByArith(Normalized, below, logarithm, given))
					}))
				reflectedEqual := b.Have(
					"so −x = −y, by uniqueness in B",
					"«negativeVector»(x) = «negativeVector»(y)",
					By(stripUnique, negatedRelation, inverseUnit, reflections))
				b.Do(Funext())
				b.FixAs[Nat]("i")
				coordinate := b.Have(
					"at each coordinate −x(i) = −y(i)",
					"«negativeVector»(x, i) = «negativeVector»(y, i)",
					By(Normalized, reflectedEqual))
				b.Show(
					"so x(i) = y(i)",
					ByArith(Normalized, coordinate))
			}))
		radius, bounded := a.Obtain(
			"B has width at most some R",
			"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			By(strip, stripDef))
		reflectedBounded := a.Have(
			"the reflected set has the same width bound",
			"∀x:(num → real). ∀i j:num. x ∈ «reflected» ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				i := b.FixAs[Nat]("i")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				reflection := b.Have(
					"−x lies in B",
					"«negativeVector»(x) ∈ B",
					BySets(given))
				negated := b.Have(
					"so the coordinates of −x differ by at most R",
					"|«negativeVector»(x, i) - «negativeVector»(x, j)| ≤ R",
					By(reflection, given, bounded.At(b.TermAs[point]("«negativeVector»(x)"), i, j)))
				b.Show(
					"and |−x(i) + x(j)| = |x(i) − x(j)|",
					ByArith(Normalized, negated, real_sgn_abs.AbsEven))
			}))
		width := a.Have(
			"so the reflected set has bounded width",
			"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ «reflected» ∧ i < n ∧ j < n ⇒ |x(i) - x(j)| ≤ R",
			Derive(func(b *Argument) {
				b.Take(radius)
				b.Show(
					"R bounds it",
					By(reflectedBounded))
			}))
		radialB := a.Have(
			"B is invariant under a common radial shift",
			"∀x:(num → real). ∀r:real. x ∈ B ⇒ (λi:num. COND(i < n, x(i) + r, &0)) ∈ B",
			By(strip, stripDef))
		radial := a.Have(
			"and so is the reflected set",
			"∀x:(num → real). ∀r:real. x ∈ «reflected» ⇒ (λi:num. COND(i < n, x(i) + r, &0)) ∈ «reflected»",
			Derive(func(b *Argument) {
				b.FixAs[point]("x")
				b.FixAs[Real]("r")
				xIn := b.Assume()
				reflection := b.Have(
					"−x lies in B",
					"«negativeVector»(x) ∈ B",
					BySets(xIn))
				shifted := b.Have(
					"so does −x shifted by −r",
					"(λi:num. COND(i < n, «negativeVector»(x, i) + -r, &0)) ∈ B",
					By(reflection, radialB.At(b.TermAs[point]("«negativeVector»(x)"), b.TermAs[Real]("-r"))))
				negation := b.Have(
					"which is the negative of x shifted by r",
					"(λi:num. -COND(i < n, x(i) + r, &0)) = λi:num. COND(i < n, «negativeVector»(x, i) + -r, &0)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Cases(c.Term("i < n"))
						c.When(
							"below n, −(x(i) + r) = −x(i) − r",
							func(d *Argument, below Fact) {
								d.Show(
									"negating the sum",
									ByArith(Normalized, below))
							})
						c.Otherwise(
							"from n on both sides are 0",
							func(d *Argument, beyond Fact) {
								d.Show(
									"both cut off",
									ByArith(Normalized, beyond))
							})
					}))
				padded := b.Have(
					"x shifted by r and cut off at n vanishes from n on",
					"vec⟨n⟩(&0, λi:num. COND(i < n, x(i) + r, &0))",
					By(vec_space.VecDef, nat_order.NotLessThan))
				reflected := b.Have(
					"its negative lies in B",
					"(λi:num. -COND(i < n, x(i) + r, &0)) ∈ B",
					By(negation, shifted))
				inSpace := b.Have(
					"and it is a point of ℝⁿ",
					"(λi:num. COND(i < n, x(i) + r, &0)) ∈ «space»",
					BySets(padded))
				b.Show(
					"so it lies in the reflected set",
					BySets(reflected, inSpace))
			}))
		a.Show(
			"so the reflected set meets every clause of a unit strip for the chart u",
			Simp(Fwd(NfUnitStripDef)),
			By(parts, reflectedBorel, representatives, reflectedUnique, width, radial))
	}),
})}

// UnitStripTransverseSection — the transverse section of a unit strip B ⊆ ℝ^{k+1},
// the y ∈ ℝᵏ with (0, y) ∈ B, is a Borel set of finite positive measure, and a
// point x of ℝ^{k+1} lies in B exactly when its transverse coordinates
// x(i + 1) − x(0) lie in the section. B is invariant under adding a constant to
// every coordinate, which gives the membership; it is bounded across, which bounds
// the section; and the transverse projections of the unit logarithm shifts are
// countably many translates covering ℝᵏ, which makes its measure positive.
var UnitStripTransverseSection = unitStripTransverseSectionThm{family.Add(registry.ProofEntry{
	Name: "UnitStripTransverseSection",
	Key:  "prop_928ea14253f49546",
	Build: family.Sections(Statement{
		Binders:    "∀K:field_ops(complex). ∀k:num. ∀u:(num → complex → complex). ∀B:set(num → real).",
		Hypotheses: []string{"nf_host(K)", "nf_unit_strip(K, suc(k), u, nf_units(K), B)"},
		Conclusion: "«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ " +
			"product_lebesgue(k, «transverseSection») ≠ extended_infinity ∧ " +
			"&0 < extended_to_real(product_lebesgue(k, «transverseSection»)) ∧ " +
			"(∀x:(num → real). " +
			"    x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)} ⇒ " +
			"    (x ∈ B ⇔ (λi:num. «transverseProject»(x, i)) ∈ «transverseSection»))",
		Abbrev: Abbrev{
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "transverseEmbed", Text: "λy:(num → real). λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, y(i-1))"},
			{Name: "transverseSection", Text: "preimage_on({x:num → real | vec⟨k⟩(&0,x)}, " +
				"    «transverseEmbed», " +
				"    B)"},
			{Name: "transverseProject", Text: "λx:(num → real). λi:num. COND(i < k, x(suc(i)) - x(0), &0)"},
			{Name: "unitShift", Text: "λa:complex. λi:num. COND(i < suc(k), log(|u(i, a)|), &0)"},
			{Name: "unitShiftRange", Text: "image(«unitShift», nf_units(K))"},
			{Name: "projectedShifts", Text: "image(«transverseProject», «unitShiftRange»)"},
			{Name: "box", Text: "euclidean_box⟨k⟩(λi:num. -(|R| + &1), λi:num. |R| + &1)"},
			{Name: "boxVolume", Text: "Π_{i<k} ((λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A Borel set of ℝ^{k+1} bounded across by R has a Borel transverse section of
		// finite measure: the embedding y ↦ (0, y) is continuous, and the section lies
		// in the box of half-width |R| + 1.
		sectionFinite := ctx.Lemma(Statement{
			Binders: "∀k:num. ∀B:set(num → real). ∀R:real.",
			Hypotheses: []string{
				"B ∈ borel_sets(euclidean_topology(suc(k)))",
				"∀x:(num → real). ∀i j:num. x ∈ B ∧ i < suc(k) ∧ j < suc(k) ⇒ |x(i) - x(j)| ≤ R",
			},
			Conclusion: "«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ " +
				"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
		}, func(
			a *Argument,
			k *Expr[Nat],
			B *Expr[Set[Fun[Nat, Real]]],
			R *Expr[Real],
			borelB, spread Fact,
		) {
			type point = Fun[Nat, Real]
			size := a.TermAs[Nat]("suc(k)")
			topology := a.TermAs[Set[Set[point]]]("euclidean_topology(k)")
			sizeTopology := a.TermAs[Set[Set[point]]]("euclidean_topology(suc(k))")
			embed := a.TermAs[Fun2[point, Nat, Real]]("«transverseEmbed»")
			space := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
			borel := a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(k))")
			isTopology := a.Have(
				"the Euclidean topology on ℝᵏ is a topology",
				"is_topology(euclidean_topology(k))",
				By(euclidean_topology.EuclideanTopology.At(k)))
			whole := a.Have(
				"whose points are ℝᵏ",
				"⋃euclidean_topology(k) = {x:num → real | vec⟨k⟩(&0, x)}",
				By(euclidean_topology.EuclideanSpace.At(k)))
			sizeIsTopology := a.Have(
				"and so on ℝ^{k+1}",
				"is_topology(euclidean_topology(suc(k)))",
				By(euclidean_topology.EuclideanTopology.At(size)))
			sizeWhole := a.Have(
				"whose points are ℝ^{k+1}",
				"⋃euclidean_topology(suc(k)) = {x:num → real | vec⟨suc(k)⟩(&0, x)}",
				By(euclidean_topology.EuclideanSpace.At(size)))
			embedded := a.Have(
				"the embedding sends ℝᵏ into ℝ^{k+1}",
				"∀x:(num → real). x ∈ ⋃euclidean_topology(k) ⇒ vec⟨suc(k)⟩(&0, «transverseEmbed»(x))",
				Derive(func(b *Argument) {
					b.FixAs[point]("x")
					b.Assume()
					b.Show(
						"its coordinates vanish from k + 1 on",
						By(vec_space.VecDef))
				}))
			coordinates := a.Have(
				"each coordinate of the embedding is continuous",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < suc(k)"},
					Conclusion: "continuous_map(euclidean_topology(k), " +
						"    real_topology, " +
						"    λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1)))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					iBelow := b.Assume()
					b.Cases(b.Term("i = 0"))
					b.When(
						"coordinate 0 is the constant 0",
						func(c *Argument, iZero Fact) {
							constant := c.Have(
								"the coordinate is the constant function 0",
								"(λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1))) = λy:(num → real). &0",
								By(iBelow, iZero, nat_order.NotLessThan))
							c.Show(
								"a constant is continuous",
								By(isTopology, constant, real_valued.ContinuousRealConstant.At(topology, c.TermAs[Real]("&0"))))
						})
					b.Otherwise(
						"coordinate i > 0 below k + 1 is the coordinate i − 1 of ℝᵏ",
						func(c *Argument, iNonzero Fact) {
							projection := c.Have(
								"the coordinate is the projection to coordinate i − 1",
								"(λy:(num → real). COND(i = 0 ∨ suc(k) ≤ i, &0, y(i - 1))) = λy:(num → real). y(i - 1)",
								By(iNonzero, iBelow, nat_order.NotLessThan))
							c.Show(
								"a coordinate projection is continuous",
								By(isTopology, projection, euclidean_topology.CoordinateContinuous.At(k, c.TermAs[Nat]("i - 1"))))
						})
				}))
			continuous := a.Have(
				"so the embedding is continuous",
				"continuous_map(euclidean_topology(k), euclidean_topology(suc(k)), «transverseEmbed»)",
				By(
					isTopology,
					embedded,
					coordinates,
					euclidean_topology.ContinuousIffCoordinates.At(size, topology, embed)))
			borelMap := a.Have(
				"and Borel measurable",
				"borel_map(euclidean_topology(k), euclidean_topology(suc(k)), «transverseEmbed»)",
				By(
					isTopology,
					sizeIsTopology,
					continuous,
					borel_space.ContinuousMapBorel.At(topology, sizeTopology, embed)))
			sectionBorel := a.Have(
				"so the section, the preimage of B, is Borel",
				"«transverseSection» ∈ borel_sets(euclidean_topology(k))",
				By(
					whole,
					sizeWhole,
					borelB,
					borelMap,
					borel_space.BorelMapDef.At(topology, sizeTopology, embed),
					measurable_space.MeasurableMapDef.At(
						space,
						borel,
						a.TermAs[Set[point]]("{x:num → real | vec⟨suc(k)⟩(&0, x)}"),
						a.TermAs[Set[Set[point]]]("borel_sets(euclidean_topology(suc(k)))"),
						embed)))
			ordered := a.Have(
				"the box of half-width |R| + 1 has its lower corner below its upper one",
				"∀i:num. i < k ⇒ (λi:num. -(|R| + &1))(i) ≤ (λi:num. |R| + &1)(i)",
				ByArith(Normalized, real_sgn_abs.AbsNonneg))
			box := a.Have(
				"so the box is Borel with measure its volume",
				"«box» ∈ borel_sets(euclidean_topology(k)) ∧ "+
					"product_lebesgue(k, «box») = extended_of_real(«boxVolume»)",
				By(
					ordered,
					product_coordinates.BoxMeasure.At(
						a.VecAt[Real](k, "λi:num. -(|R| + &1)"),
						a.VecAt[Real](k, "λi:num. |R| + &1"))))
			pointsInBox := a.Have(
				"every point of the section lies in the box",
				"∀y:(num → real). y ∈ «transverseSection» ⇒ y ∈ «box»",
				Derive(func(b *Argument) {
					b.FixAs[point]("y")
					inSection := b.Assume()
					membership := b.Have(
						"y is a vector of ℝᵏ whose embedding lies in B",
						"vec⟨k⟩(&0, y) ∧ «transverseEmbed»(y) ∈ B",
						BySets(Normalized, inSection))
					bounds := b.Have(
						"each coordinate y(i) lies within |R| + 1 of 0",
						"∀i:num. i < k ⇒ (λi:num. -(|R| + &1))(i) ≤ y(i) ∧ y(i) < (λi:num. |R| + &1)(i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							iBelow := c.Assume()
							indices := c.Have(
								"coordinates suc(i) and 0 of the embedding lie below k + 1",
								"suc(i) < suc(k) ∧ 0 < suc(k) ∧ suc(i) ≠ 0 ∧ suc(i) - 1 = i",
								ByArith(Normalized, iBelow, nat_monus.SucSubOne))
							spreadAtI := c.Have(
								"so the embedding's coordinates suc(i) and 0 lie within R",
								"|COND(suc(i) = 0 ∨ suc(k) ≤ suc(i), &0, y(suc(i) - 1)) - "+
									"    COND(0 = 0 ∨ suc(k) ≤ 0, &0, y(0 - 1))| ≤ "+
									"R",
								By(spread, indices, membership))
							coordinate := c.Have(
								"they are y(i) and 0, so |y(i)| ≤ R",
								"|y(i)| ≤ R",
								ByArith(Normalized, spreadAtI, indices, nat_order.NotLessThan))
							c.Show(
								"which puts y(i) strictly inside the box",
								ByArith(Normalized, coordinate, real_sgn_abs.AbsBounds, real_sgn_abs.AbsDominates))
						}))
					b.Show(
						"so y lies in the box",
						Simp(Fwd(euclidean_topology.BoxDef)),
						BySets(bounds, membership))
				}))
			sectionInBox := a.Have(
				"so the section lies in the box",
				"«transverseSection» ⊆ «box»",
				BySets(pointsInBox))
			monotone := a.Have(
				"so its measure is at most that of the box",
				"product_lebesgue(k, «transverseSection») ≤ product_lebesgue(k, «box»)",
				By(
					sectionBorel,
					sectionInBox,
					box,
					product_coordinates.ProductLebesgueMeasureOn.At(k),
					measure_space.MeasureMono.At(
						space,
						borel,
						a.TermAs[Fun[Set[point], extended_nonneg_real.ExtendedNonnegReal]]("product_lebesgue(k)"),
						a.TermAs[Set[point]]("«transverseSection»"),
						a.TermAs[Set[point]]("«box»"))))
			sides := a.Have(
				"the sides of the box are nonnegative",
				"∀i:num. i ∈ {i:num | i < k} ⇒ &0 ≤ (λi:num. (λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i))(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Assume()
					b.Show(
						"each side is 2(|R| + 1)",
						ByArith(Normalized, real_sgn_abs.AbsNonneg))
				}))
			volume := a.Have(
				"so the volume of the box is nonnegative",
				"&0 ≤ «boxVolume»",
				By(
					sides,
					real_product.Nonneg.At(
						a.TermAs[Set[Nat]]("{i:num | i < k}"),
						a.TermAs[Fun[Nat, Real]]("λi:num. (λi:num. |R| + &1)(i) - (λi:num. -(|R| + &1))(i)"))))
			boundedMeasure := a.Have(
				"the measure of the section is at most the volume of the box",
				"product_lebesgue(k, «transverseSection») ≤ extended_of_real(«boxVolume»)",
				By(monotone, box))
			finite := a.Have(
				"so it is finite",
				"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
				By(
					boundedMeasure,
					monotone,
					volume,
					extended_nonneg_real.LeOfRealFinite.At(
						a.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(k, «transverseSection»)"),
						a.TermAs[Real]("«boxVolume»"))))
			a.Show(
				"the section is Borel of finite measure",
				By(finite, sectionBorel))
		})

		// The transverse coordinates of x are x(i + 1) − x(0); they are additive, they undo the
		// embedding y ↦ (0, y), and embedding them returns x less x(0) in every coordinate.
		transverseProjection := ctx.Lemma("∀k:num. ∀x y:(num → real). "+
			"    vec⟨k⟩(&0, λi:num. «transverseProject»(x, i)) ∧ "+
			"    (λi:num. «transverseProject»(«plusShift»(y, x), i)) = "+
			"    «plusShift»(λi:num. «transverseProject»(y, i), λi:num. «transverseProject»(x, i)) ∧ "+
			"    (vec⟨k⟩(&0, y) ⇒ "+
			"        (λi:num. COND(i < k, «transverseEmbed»(y, suc(i)) - «transverseEmbed»(y, 0), &0)) = "+
			"        y) ∧ "+
			"    (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1))) = "+
			"    (λi:num. COND(i < suc(k), x(i) + -x(0), &0)) ∧ "+
			"    (vec⟨suc(k)⟩(&0, x) ⇒ "+
			"        (λi:num. "+
			"            COND(i < suc(k), "+
			"                (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1)))(i) + "+
			"                x(0), "+
			"                &0)) = "+
			"        x)", func(
			a *Argument,
			k *Expr[Nat],
			x, y *Arrow[Nat, Real],
		) {
			padded := a.Have(
				"the transverse coordinates vanish from k on",
				"vec⟨k⟩(&0, λi:num. «transverseProject»(x, i))",
				By(vec_space.VecDef, nat_order.NotLessThan))
			additive := a.Have(
				"they are additive",
				"(λi:num. «transverseProject»(«plusShift»(y, x), i)) = "+
					"«plusShift»(λi:num. «transverseProject»(y, i), λi:num. «transverseProject»(x, i))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < k"))
					b.When(
						"below k both sides are differences of sums",
						func(c *Argument, iBelow Fact) {
							c.Show(
								"which agree",
								ByArith(Normalized, iBelow, vec_space.VecAddDef))
						})
					b.Otherwise(
						"from k on both sides are 0",
						func(c *Argument, iBeyond Fact) {
							c.Show(
								"which agree",
								ByArith(Normalized, iBeyond, vec_space.VecAddDef))
						})
				}))
			undoEmbedding := a.Have(
				"they undo the embedding of a vector of ℝᵏ",
				Statement{
					Hypotheses: []string{"vec⟨k⟩(&0, y)"},
					Conclusion: "(λi:num. COND(i < k, «transverseEmbed»(y, suc(i)) - «transverseEmbed»(y, 0), &0)) = y",
				},
				Derive(func(b *Argument) {
					yPadded := b.Assume()
					b.Show(
						"coordinate by coordinate",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < k"))
							c.When(
								"below k the coordinate is y(i) − 0",
								func(d *Argument, iBelow Fact) {
									indices := d.Have(
										"suc(i) is a nonzero index below k + 1, one past i",
										"suc(i) ≠ 0 ∧ suc(i) < suc(k) ∧ ¬(suc(k) ≤ suc(i)) ∧ suc(i) - 1 = i",
										ByArith(Normalized, iBelow, nat_monus.SucSubOne))
									d.Show(
										"so it is y(i)",
										ByArith(Normalized, iBelow, indices))
								})
							c.Otherwise(
								"from k on both sides are 0",
								func(d *Argument, iBeyond Fact) {
									past := d.Have(
										"i is at least k",
										"k ≤ i",
										By(iBeyond, nat_order.NotLessThan))
									vanishing := d.Have(
										"so y(i) is 0",
										"y(i) = &0",
										By(past, yPadded, vec_space.VecDef))
									d.Show(
										"as is the cut coordinate",
										ByArith(Normalized, iBeyond, past, vanishing))
								})
						}))
				}))
			embedded := a.Have(
				"embedding them subtracts x(0) from every coordinate below k + 1",
				"(λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1))) = "+
					"λi:num. COND(i < suc(k), x(i) + -x(0), &0)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					b.Cases(b.Term("i < suc(k)"))
					b.When(
						"below k + 1",
						func(c *Argument, iBelow Fact) {
							c.Cases(c.Term("i = 0"))
							c.When(
								"at 0 both sides are 0",
								func(d *Argument, iZero Fact) {
									d.Show(
										"x(0) less itself",
										ByArith(Normalized, iBelow, iZero))
								})
							c.Otherwise(
								"at i > 0 the embedded coordinate i − 1 is x(i) − x(0)",
								func(d *Argument, iNonzero Fact) {
									indices := d.Have(
										"i is suc(i − 1), with i − 1 below k",
										"suc(i - 1) = i ∧ i - 1 < k ∧ ¬(suc(k) ≤ i)",
										ByArith(Normalized, iNonzero, iBelow, nat_monus.SucOfSubOne))
									d.Show(
										"so both sides are x(i) − x(0)",
										ByArith(Normalized, iNonzero, iBelow, indices))
								})
						})
					b.Otherwise(
						"from k + 1 on both sides are 0",
						func(c *Argument, iBeyond Fact) {
							c.Show(
								"both cuts vanish",
								By(iBeyond, nat_order.NotLessThan))
						})
				}))
			recovered := a.Have(
				"adding x(0) back recovers a vector of ℝ^{k+1}",
				Statement{
					Hypotheses: []string{"vec⟨suc(k)⟩(&0, x)"},
					Conclusion: "(λi:num. " +
						"    COND(i < suc(k), " +
						"        (λi:num. COND(i = 0 ∨ suc(k) ≤ i, &0, «transverseProject»(x, i - 1)))(i) + x(0), " +
						"        &0)) = " +
						"x",
				},
				Derive(func(b *Argument) {
					xPadded := b.Assume()
					b.Show(
						"coordinate by coordinate",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < suc(k)"))
							c.When(
								"below k + 1 the coordinate is x(i) − x(0) + x(0)",
								func(d *Argument, iBelow Fact) {
									difference := d.Have(
										"the embedded transverse coordinate is x(i) − x(0)",
										"COND(i = 0 ∨ suc(k) ≤ i, &0, COND(i - 1 < k, x(suc(i - 1)) - x(0), &0)) = x(i) + -x(0)",
										By(Normalized, iBelow, embedded))
									d.Show(
										"so it is x(i)",
										ByArith(Normalized, iBelow, difference))
								})
							c.Otherwise(
								"from k + 1 on both sides are 0",
								func(d *Argument, iBeyond Fact) {
									vanishing := d.Have(
										"x vanishes there",
										"x(i) = &0",
										By(iBeyond, xPadded, vec_space.VecDef, nat_order.NotLessThan))
									d.Show(
										"as does the cut",
										By(iBeyond, vanishing))
								})
						}))
				}))
			a.Show(
				"the five identities",
				By(additive, embedded, undoEmbedding, recovered, padded))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			k *Expr[Nat],
			u *Arrow2[Nat, Complex, Complex],
			B *Expr[Set[Fun[Nat, Real]]],
			host, strip Fact,
		) {
			type point = Fun[Nat, Real]
			size := a.TermAs[Nat]("suc(k)")
			units := a.TermAs[Set[Complex]]("nf_units(K)")
			zero := a.TermAs[point]("λi:num. &0")
			project := a.TermAs[Fun2[point, Nat, Real]]("«transverseProject»")
			shifts := a.TermAs[Set[point]]("«unitShiftRange»")
			projected := a.TermAs[Set[point]]("«projectedShifts»")
			section := a.TermAs[Set[point]]("«transverseSection»")
			space := a.TermAs[Set[point]]("{x:num → real | vec⟨k⟩(&0, x)}")
			stripFacts := a.Have(
				"u is a chart of the places, B is Borel, and B is invariant under adding a constant below k + 1",
				"nf_arch_chart(K, suc(k), u) ∧ "+
					"B ∈ borel_sets(euclidean_topology(suc(k))) ∧ "+
					"(∀x:(num → real). ∀r:real. x ∈ B ⇒ (λi:num. COND(i < suc(k), x(i) + r, &0)) ∈ B)",
				By(strip, NfUnitStripDef.At(K, size, u, units, B)))
			R, spread := a.ObtainAs[Real](
				"B is bounded across: its coordinates lie within some R of each other",
				"∃R:real. ∀x:(num → real). ∀i j:num. x ∈ B ∧ i < suc(k) ∧ j < suc(k) ⇒ |x(i) - x(j)| ≤ R",
				By(strip, NfUnitStripDef.At(K, size, u, units, B)),
				Named("R"))
			finiteSection := a.Have(
				"so the section is Borel of finite measure",
				"«transverseSection» ∈ borel_sets(euclidean_topology(k)) ∧ "+
					"product_lebesgue(k, «transverseSection») ≠ extended_infinity",
				By(spread, stripFacts, At(sectionFinite, k, B, R)))
			unitTranslates := a.Have(
				"every point has a unit translate in B",
				"∀x:(num → real). ∃a:complex. "+
					"    a ∈ nf_units(K) ∧ (λi:num. COND(i < suc(k), x(i) + log(|u(i, a)|), &0)) ∈ B",
				By(strip, NfUnitStripDef.At(K, size, u, units, B)))
			countableShifts := a.Have(
				"the logarithmic unit shifts are countable",
				"countable(«unitShiftRange»)",
				By(host, stripFacts, UnitLogShiftsCountable.At(K, size, u)))
			countableProjected := a.Have(
				"and so are their transverse projections",
				"countable(«projectedShifts»)",
				By(countableShifts, cardinal.CountableImage.At(project, shifts)))
			projectedPadded := a.Have(
				"each projected shift is a vector of ℝᵏ",
				"∀x:(num → real). x ∈ «unitShiftRange» ⇒ «transverseProject»(x) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					b.Assume()
					padded := b.Have(
						"the transverse coordinates of x vanish from k on",
						"vec⟨k⟩(&0, «transverseProject»(x))",
						By(At(transverseProjection, k, x, zero)))
					b.Show(
						"so they form a vector of ℝᵏ",
						BySets(padded))
				}))
			projectedInSpace := a.Have(
				"so the projected shifts lie in ℝᵏ",
				"«projectedShifts» ⊆ {x:num → real | vec⟨k⟩(&0, x)}",
				By(projectedPadded, set_image.ImageSubsetIff.At(project, shifts, space)))
			projectEmbed := a.Have(
				"the transverse coordinates of the embedding of a vector of ℝᵏ are the vector",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨k⟩(&0, x)}"},
					Conclusion: "«transverseProject»(«transverseEmbed»(x)) = x",
				},
				BySets(Normalized, At(transverseProjection, k, zero)))
			embedProject := a.Have(
				"embedding the transverse coordinates of x subtracts x(0) below k + 1",
				"∀x:(num → real). "+
					"    «transverseEmbed»(«transverseProject»(x)) = λi:num. COND(i < suc(k), x(i) + -x(0), &0)",
				By(Where(transverseProjection, "k", k).Where("y", zero)))
			restore := a.Have(
				"and adding x(0) back recovers a vector of ℝ^{k+1}",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "(λi:num. " +
						"    COND(i < suc(k), «transverseEmbed»(«transverseProject»(x), i) + x(0), &0)) = " +
						"x",
				},
				BySets(Normalized, Where(transverseProjection, "k", k).Where("y", zero)))
			membership := a.Have(
				"a point of ℝ^{k+1} lies in B exactly when its transverse coordinates lie in the section",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨suc(k)⟩(&0, x)}"},
					Conclusion: "x ∈ B ⇔ «transverseProject»(x) ∈ «transverseSection»",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					preimage := b.Have(
						"the transverse coordinates lie in the section exactly when their embedding lies in B",
						"«transverseProject»(x) ∈ «transverseSection» ⇔ «transverseEmbed»(«transverseProject»(x)) ∈ B",
						Derive(func(c *Argument) {
							padded := c.Have(
								"the transverse coordinates form a vector of ℝᵏ",
								"«transverseProject»(x) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
								BySets(Normalized, At(transverseProjection, k, x, zero)))
							c.Do(Unfold(functions.PreimageOnDef))
							c.Iff()
							c.Forward(
								"a point of the section has its embedding in B",
								func(d *Argument, inSection Fact) {
									d.Show(
										"by the definition of the preimage",
										BySets(Normalized, inSection))
								})
							c.Backward(
								"a vector of ℝᵏ whose embedding lies in B is in the section",
								func(d *Argument, embeddedIn Fact) {
									d.Show(
										"by the definition of the preimage",
										BySets(Normalized, padded, embeddedIn))
								})
						}))
					forward := b.Have(
						"if x lies in B, so does x less x(0)",
						"x ∈ B ⇒ «transverseEmbed»(«transverseProject»(x)) ∈ B",
						By(Normalized, embedProject, stripFacts))
					backward := b.Have(
						"if x less x(0) lies in B, so does x",
						"«transverseEmbed»(«transverseProject»(x)) ∈ B ⇒ x ∈ B",
						Derive(func(c *Argument) {
							embeddedIn := c.Assume()
							shiftedBack := c.Have(
								"adding x(0) back stays in B",
								"(λi:num. COND(i < suc(k), «transverseEmbed»(«transverseProject»(x), i) + x(0), &0)) ∈ B",
								By(embeddedIn, stripFacts))
							c.Show(
								"and recovers x",
								By(projectEmbed, restore, xIn, shiftedBack, forward))
						}))
					b.Show(
						"both directions",
						By(preimage, forward, backward))
				}))
			covering := a.Have(
				"the projected shifts translate every vector of ℝᵏ into the section",
				Statement{
					Binders:    "∀x:(num → real).",
					Hypotheses: []string{"x ∈ {x:num → real | vec⟨k⟩(&0, x)}"},
					Conclusion: "∃d:(num → real). d ∈ «projectedShifts» ∧ «plusShift»(d, x) ∈ «transverseSection»",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					xIn := b.Assume()
					_, unitStep := b.Obtain(
						"some unit a translates the embedding of x into B",
						"∃a:complex. "+
							"    a ∈ nf_units(K) ∧ "+
							"    (λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ B",
						By(unitTranslates),
						Named("a"))
					translatedPadded := b.Have(
						"the translate vanishes from k + 1 on",
						"vec⟨suc(k)⟩(&0, λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0))",
						By(vec_space.VecDef, nat_order.NotLessThan))
					translatedIn := b.Have(
						"so it is a vector of ℝ^{k+1}",
						"(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ "+
							"{x:num → real | vec⟨suc(k)⟩(&0, x)}",
						BySets(translatedPadded))
					projectedIn := b.Have(
						"and its transverse coordinates lie in the section",
						"«transverseProject»(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) ∈ "+
							"«transverseSection»",
						By(projectEmbed, membership, restore, translatedIn, unitStep))
					translated := b.Have(
						"the translate is the embedding of x plus the logarithmic shift of a",
						"(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) = "+
							"«plusShift»(«unitShift»(a), «transverseEmbed»(x))",
						Funext(),
						Derive(func(c *Argument) {
							c.FixAs[Nat]("i")
							c.Cases(c.Term("i < suc(k)"))
							c.When(
								"below k + 1 both are the coordinate plus log|u(i, a)|",
								func(d *Argument, iBelow Fact) {
									d.Show(
										"by the definition of the sum",
										ByArith(Normalized, iBelow, vec_space.VecAddDef, nat_order.NotLessThan))
								})
							c.Otherwise(
								"from k + 1 on both are 0",
								func(d *Argument, iBeyond Fact) {
									d.Show(
										"by the definition of the sum",
										ByArith(Normalized, iBeyond, vec_space.VecAddDef, nat_order.NotLessThan))
								})
						}))
					shiftProjected := b.Have(
						"the projected shift of a is one of the projected shifts",
						"«transverseProject»(«unitShift»(a)) ∈ «projectedShifts»",
						BySets(Normalized, unitStep))
					decomposed := b.Have(
						"the transverse coordinates of the translate are x plus the projected shift",
						"«transverseProject»(λi:num. COND(i < suc(k), «transverseEmbed»(x, i) + log(|u(i, a)|), &0)) = "+
							"«plusShift»(«transverseProject»(«unitShift»(a)), x)",
						Derive(func(c *Argument) {
							additive := c.Have(
								"the transverse coordinates are additive",
								"«transverseProject»(«plusShift»(«unitShift»(a), «transverseEmbed»(x))) = "+
									"«plusShift»(«transverseProject»(«unitShift»(a)), «transverseProject»(«transverseEmbed»(x)))",
								By(
									At(
										transverseProjection,
										k,
										c.TermAs[point]("«transverseEmbed»(x)"),
										c.TermAs[point]("«unitShift»(a)"))))
							undone := c.Have(
								"and undo the embedding of x",
								"«transverseProject»(«transverseEmbed»(x)) = x",
								BySets(Normalized, xIn, At(transverseProjection, k, zero, x)))
							c.Show(
								"so they are x plus the projected shift",
								By(Normalized, undone, additive, translated))
						}))
					b.Take(b.TermAs[point]("«transverseProject»(«unitShift»(a))"))
					b.Show(
						"the projected shift of a does",
						By(Normalized, decomposed, shiftProjected, projectedIn))
				}))
			origin := a.Have(
				"0 is a vector of ℝᵏ",
				"(λi:num. &0) ∈ {x:num → real | vec⟨k⟩(&0, x)}",
				Derive(func(b *Argument) {
					padded := b.Have(
						"0 vanishes from k on",
						"vec⟨k⟩(&0, λi:num. &0)",
						By(vec_space.VecDef))
					b.Show(
						"so it is a vector of ℝᵏ",
						BySets(padded))
				}))
			someShift := a.Have(
				"so some projected shift translates 0 into the section",
				"∃d:(num → real). d ∈ «projectedShifts» ∧ «plusShift»(d, λi:num. &0) ∈ «transverseSection»",
				By(covering, origin))
			nonempty := a.Have(
				"so there are projected shifts",
				"«projectedShifts» ≠ ∅",
				BySets(Normalized, someShift))
			positive := a.Have(
				"countably many translates of the section cover ℝᵏ, so its measure is positive",
				"&0 < extended_to_real(product_lebesgue(k, «transverseSection»))",
				By(
					countableProjected,
					nonempty,
					projectedInSpace,
					finiteSection,
					covering,
					euclidean_integral.CoveringTranslatesPositiveMeasure.At(k, projected, section)))
			a.Show(
				"the section is Borel of finite positive measure and detects membership in B",
				By(membership, positive, finiteSection))
		})
	}),
})}
