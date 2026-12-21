// unit_cover.go — relative density of the unit logarithms: every target in the
// weighted zero-sum hyperplane lies within a fixed distance of the logarithms of
// some unit.

package unit_theorem

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/integral_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitCover — the logarithms of the units are relatively dense in the weighted
// zero-sum hyperplane: some R bounds the distance, place by place, from every
// target t there to the logarithms of a unit. Minkowski gives a nonzero integer
// α with |u(α)| ≤ d·exp(t(u)) (BalancedInteger), so α𝒪 has norm at most
// d^M, M = Σ m_u, and α is a unit e times one of finitely many integers y
// (BoundedNormAssociates). So log|u(e)| − t(u) is at most |log d| + E, E bounding
// the |log|u(y)||; these deviations have weighted sum 0, so they are at least
// −M(|log d| + E) as well (real_sum.WeightedDeviationBound).
var UnitCover = unitCoverThm{family.Add(registry.ProofEntry{
	Name: "UnitCover",
	Key:  "prop_a4337f3de8aab3d4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "∃R:real. nf_cover(K, R)",
		Abbrev: Abbrev{
			{Name: "O", Text: "ring_of_integers(field_ring(K))"},
		},
	}, func(a *Argument, K *Expr[FieldOps[Complex]], host Fact) {
		places := a.TermAs[Set[Fun[Complex, Complex]]]("nf_arch(K)")
		weight := a.TermAs[Fun[Fun[Complex, Complex], Real]](
			"λu:(complex → complex). real_of_num(nf_mult(u))")

		numberField := a.Have(
			"the host field is a number field",
			"number_field(K)",
			By(host, number_field_places.NfHostDef))
		fieldK := a.Have(
			"a number field is a field",
			"field_on(K)",
			By(numberField, number_field.NumberFieldDef))
		subring := a.Have(
			"the algebraic integers form a subring of K",
			"subring(field_ring(K), «O»)",
			By(numberField, integral_closure.IntegralClosureSubring.Read(fieldK)))
		integersInField := a.Have(
			"𝒪 lies in K",
			"«O» ⊆ K.carrier",
			By(subring, comm_ring.SubringSubset, field.FieldRingDef))
		placesAreEmbeddings := a.Have(
			"every place is an embedding",
			"nf_arch(K) ⊆ nf_embeddings(K)",
			By(number_field_lattice.ArchPlaces.At(K)))
		finite := a.Conjuncts(
			GroupPremises(host, number_field_lattice.ArchPlacesFiniteNonempty.At(K)),
			"there are finitely many places",
			"there is a place",
			"K has positive degree")[0]
		heavy := a.Have(
			"every place has weight at least 1",
			"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &1 ≤ real_of_num(nf_mult(u))",
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Complex, Complex]]("u")
				c.Assume()
				c.Show(
					"the weight is 1 or 2",
					ByArith(number_field_lattice.NfMultBounds.At(u)))
			}))

		_, mDef := a.LetAs[Real]("M", "Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u))")
		mNonneg := a.Have(
			"M ≥ 0",
			"&0 ≤ M",
			Derive(func(c *Argument) {
				nonneg := c.Have(
					"the weights are nonnegative",
					"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ &0 ≤ real_of_num(nf_mult(u))",
					Derive(func(e *Argument) {
						u := e.FixAs[Fun[Complex, Complex]]("u")
						place := e.Assume()
						e.Show(
							"weights are at least 1",
							ByArith(heavy.At(u), place))
					}))
				c.Show(
					"a sum of nonnegative reals",
					By(Normalized, mDef, nonneg, real_sum.Nonneg.At(places, weight)))
			}))
		zero := a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). &0")
		zeroTarget := a.Have(
			"the zero target lies in the hyperplane",
			"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * &0 = &0",
			ByArith(real_sum.ScalarRight.At(a.TermAs[Real]("&0"), weight, places)))
		d, dDef := a.LetAs[Real](
			"d",
			"&1 + "+
				"nf_volume(K, «O») * "+
				"&2 ^ nf_degree(K) / "+
				"(Π_{u∈nf_arch(K)} COND(nf_mult(u) = 1, real_of_num(2), &2 * π))")
		dAtLeastOne := a.Have(
			"d ≥ 1",
			"&1 ≤ d",
			By(Normalized, dDef, host, zeroTarget, BalancedInteger.At(K, zero)))

		B, bound := a.ObtainAs[Nat](
			"a natural number B above d^M",
			"∃B:num. exp(M * log(d)) < real_of_num(B)",
			By(real_archimedean.ExistsNumStrictlyAbove.At(a.TermAs[Real]("exp(M * log(d))"))))
		logB := a.Have(
			"so log B exceeds M log d",
			"M * log(d) < log(real_of_num(B))",
			ByArith(
				bound,
				real_exp_log.LogExp.At(a.TermAs[Real]("M * log(d)")),
				real_exp_log.ExpPositive.At(a.TermAs[Real]("M * log(d)")),
				real_exp_log.LogLessIff.At(a.TermAs[Real]("exp(M * log(d))"), a.TermAs[Real]("real_of_num(B)"))))
		G, associates := a.UnpackAs[Set[Complex]](
			GroupPremises(host, BoundedNormAssociates.At(K, B)), "G")
		representatives := a.Conjuncts(
			associates,
			"finitely many representatives",
			"they are integers",
			"an integer of norm at most B is a unit times one of them")

		E, eDef := a.LetAs[Real]("E", "Σ_{y∈G} Σ_{u∈nf_arch(K)} |log(|u(y)|)|")
		row := a.TermAs[Fun[Complex, Real]]("λy:complex. Σ_{u∈nf_arch(K)} |log(|u(y)|)|")
		rowsNonneg := a.Have(
			"each row of the double sum is nonnegative",
			"∀y:complex. y ∈ G ⇒ &0 ≤ Σ_{u∈nf_arch(K)} |log(|u(y)|)|",
			Derive(func(c *Argument) {
				c.FixAs[Complex]("y")
				c.Assume()
				c.Show(
					"a sum of absolute values",
					By(
						real_sgn_abs.AbsNonneg,
						real_sum.Nonneg.At(
							places,
							c.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |log(|u(y)|)|"))))
			}))
		eNonneg := a.Have(
			"E ≥ 0",
			"&0 ≤ E",
			By(eDef, rowsNonneg, real_sum.Nonneg.At(G, row)))
		representativesBounded := a.Have(
			"every |log|u(y)|| with y ∈ G is at most E",
			"∀y:complex. ∀u:(complex → complex). y ∈ G ∧ u ∈ nf_arch(K) ⇒ |log(|u(y)|)| ≤ E",
			Derive(func(c *Argument) {
				y := c.FixAs[Complex]("y")
				u := c.FixAs[Fun[Complex, Complex]]("u")
				parts := c.Conjuncts(
					c.Assume(),
					"y is a representative",
					"u is a place")
				column := c.TermAs[Fun[Fun[Complex, Complex], Real]]("λv:(complex → complex). |log(|v(y)|)|")
				rowSum := c.TermAs[Real]("Σ_{v∈nf_arch(K)} |log(|v(y)|)|")
				columnNonneg := c.Have(
					"the terms of the row are nonnegative",
					"∀v:(complex → complex). v ∈ nf_arch(K) ⇒ &0 ≤ |log(|v(y)|)|",
					By(real_sgn_abs.AbsNonneg))
				inRow := c.Have(
					"a term of the row is at most the row",
					"|log(|u(y)|)| ≤ Σ_{v∈nf_arch(K)} |log(|v(y)|)|",
					By(
						finite,
						parts[1],
						columnNonneg,
						real_order_ring.LessEqRefl,
						real_sum.TermBound.At(places, column, rowSum, u)))
				rowInTotal := c.Have(
					"and the row is at most the double sum",
					"Σ_{v∈nf_arch(K)} |log(|v(y)|)| ≤ E",
					By(
						eDef,
						representatives[0],
						parts[0],
						rowsNonneg,
						real_order_ring.LessEqRefl,
						real_sum.TermBound.At(G, row, E, y)))
				c.Show(
					"so the term is at most E",
					ByArith(inRow, rowInTotal))
			}))

		c, cDef := a.LetAs[Real]("c", "|log(d)| + E")
		cNonneg := a.Have(
			"c ≥ 0",
			"&0 ≤ c",
			ByArith(cDef, eNonneg, real_sgn_abs.AbsNonneg.At(a.TermAs[Real]("log(d)"))))
		radius := a.Have(
			"M·c ≥ 0",
			"&0 ≤ M * c",
			ByArith(mNonneg, cNonneg))

		approximation := a.Have(
			"every target t is within M·c of the logarithms of a unit",
			Statement{
				Binders: "∀t:((complex → complex) → real).",
				Hypotheses: []string{
					"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * t(u) = &0",
				},
				Conclusion: "∃x:complex. " +
					"    x ∈ nf_units(K) ∧ (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|) - t(u)| ≤ M * c)",
			},
			Derive(func(e *Argument) {
				t := e.FixAs[Fun[Fun[Complex, Complex], Real]]("t")
				zeroSum := e.Assume()
				minkowski := e.Conjuncts(
					GroupPremises(host, zeroSum, BalancedInteger.At(K, t)),
					"D ≥ 1",
					"a nonzero integer in the box of radius D·exp(t(u))")
				alpha, small := e.UnpackAs[Complex](minkowski[1], "α")
				smallParts := e.Conjuncts(
					small,
					"α is an integer",
					"α is not zero",
					"α lies in the box")
				alphaInField := e.Have(
					"α lies in K",
					"α ∈ K.carrier",
					BySets(integersInField, smallParts[0]))
				logBound := e.Have(
					"log|u(α)| ≤ log d + t(u) at every place",
					"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ log(|u(α)|) ≤ log(d) + t(u)",
					Derive(func(f *Argument) {
						u := f.FixAs[Fun[Complex, Complex]]("u")
						place := f.Assume()
						embedding := f.Have(
							"u is an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(place, placesAreEmbeddings))
						positive := f.Have(
							"|u(α)| > 0",
							"&0 < |u(α)|",
							By(
								host,
								embedding,
								alphaInField,
								smallParts[1],
								number_field_places.EmbeddingAbsPositive.At(K, u, alpha)))
						box := f.Have(
							"|u(α)| ≤ d·exp(t(u))",
							"|u(α)| ≤ d * exp(t(u))",
							By(Normalized, dDef, place, smallParts[2].At(u)))
						tu := f.TermAs[Real]("t(u)")
						growth := f.TermAs[Real]("exp(t(u))")
						f.Show(
							"the logarithm is increasing, and log(d·exp(t)) = log d + t",
							ByArith(
								positive,
								box,
								dAtLeastOne,
								real_exp_log.ExpPositive.At(tu),
								real_exp_log.LogMul.At(d, growth),
								real_exp_log.LogExp.At(tu),
								real_exp_log.LogLessIff.At(f.TermAs[Real]("d * exp(t(u))"), f.TermAs[Real]("|u(α)|"))))
					}))
				termwise := e.Have(
					"so m_u log|u(α)| ≤ m_u (log d + t(u))",
					Statement{
						Binders: "∀u:(complex → complex).",
						Hypotheses: []string{
							"u ∈ nf_arch(K)",
						},
						Conclusion: "real_of_num(nf_mult(u)) * log(|u(α)|) ≤ real_of_num(nf_mult(u)) * (log(d) + t(u))",
					},
					Derive(func(f *Argument) {
						u := f.FixAs[Fun[Complex, Complex]]("u")
						place := f.Assume()
						f.Show(
							"a nonnegative weight keeps the order",
							ByArith(logBound.At(u), heavy.At(u), place))
					}))
				sumBound := e.Have(
					"Σ m_u log|u(α)| ≤ M log d, the target summing to 0",
					"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(α)|) ≤ M * log(d)",
					ByArith(
						mDef,
						zeroSum,
						finite,
						termwise,
						real_sum.Monotone.At(
							places,
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * log(|u(α)|)"),
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * (log(d) + t(u))")),
						real_sum.CongruenceEverywhere.At(
							places,
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * (log(d) + t(u))"),
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * log(d) + real_of_num(nf_mult(u)) * t(u)")),
						real_sum.Add.At(
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * log(d)"),
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * t(u)"),
							places),
						real_sum.ScalarRight.At(e.TermAs[Real]("log(d)"), weight, places)))
				normLog := e.Have(
					"log N(α𝒪) = Σ m_u log|u(α)|",
					"log(real_of_num(number_ideal_norm(field_ring(K), image(K.mul(α), «O»)))) = "+
						"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * log(|u(α)|)",
					By(
						host,
						smallParts[0],
						smallParts[1],
						number_field_places.IntegerRingProjections.At(K),
						PrincipalNormLog.At(K, alpha)))
				norm := e.TermAs[Nat]("number_ideal_norm(field_ring(K), image(K.mul(α), «O»))")
				normBound := e.Have(
					"so N(α𝒪) ≤ B: a larger norm would have a larger logarithm",
					"number_ideal_norm(field_ring(K), image(K.mul(α), «O»)) ≤ B",
					Derive(func(f *Argument) {
						larger := f.SupposeNot()
						f.Show(
							"log N(α𝒪) ≤ M log d < log B",
							ByArith(
								larger,
								normLog,
								sumBound,
								logB,
								bound,
								real_exp_log.ExpPositive.At(f.TermAs[Real]("M * log(d)")),
								real_construction.OfNumLessEq.At(norm, B),
								real_exp_log.LogLessIff.At(
									f.TermAs[Real]("real_of_num(B)"),
									f.TermAs[Real]("real_of_num(number_ideal_norm(field_ring(K), image(K.mul(α), «O»)))"))))
					}))
				yv, ev, rep := e.Unpack2As[Complex, Complex](
					GroupPremises(smallParts[0], smallParts[1], normBound, representatives[2].At(alpha)), "y", "e")
				repParts := e.Conjuncts(
					rep,
					"y is a representative",
					"e is a unit",
					"α = e·y")
				unitFacts := e.Conjuncts(
					GroupPremises(host, repParts[1], UnitInverse.At(K, ev)),
					"e is an integer",
					"e has an inverse in 𝒪")
				_, inverse := e.UnpackAs[Complex](unitFacts[1], "f")
				inverseParts := e.Conjuncts(
					inverse,
					"f is an integer",
					"e·f = 1")
				eInField := e.Have(
					"e lies in K",
					"e ∈ K.carrier",
					BySets(integersInField, unitFacts[0]))
				eNonzero := e.Have(
					"e ≠ 0",
					"e ≠ &0",
					ByArith(inverseParts[1]))
				yInField := e.Have(
					"y lies in K",
					"y ∈ K.carrier",
					BySets(integersInField, representatives[1], repParts[0]))
				yNonzero := e.Have(
					"y ≠ 0, as α = e·y is not",
					"y ≠ &0",
					ByArith(repParts[2], smallParts[1]))
				deviation := e.Have(
					"log|u(e)| − t(u) = log|u(α)| − t(u) − log|u(y)| ≤ |log d| + E",
					"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ log(|u(e)|) - t(u) ≤ c",
					Derive(func(f *Argument) {
						u := f.FixAs[Fun[Complex, Complex]]("u")
						place := f.Assume()
						embedding := f.Have(
							"u is an embedding",
							"u ∈ nf_embeddings(K)",
							BySets(place, placesAreEmbeddings))
						split := f.Have(
							"log|u(α)| = log|u(e)| + log|u(y)|",
							"log(|u(α)|) = log(|u(e)|) + log(|u(y)|)",
							By(
								repParts[2],
								host,
								embedding,
								eInField,
								eNonzero,
								yInField,
								yNonzero,
								number_field_places.EmbeddingLogMul.At(K, u, ev, yv)))
						logY := f.TermAs[Real]("log(|u(y)|)")
						f.Show(
							"log d ≤ |log d| and −log|u(y)| ≤ |log|u(y)|| ≤ E",
							ByArith(
								split,
								logBound.At(u),
								place,
								representativesBounded.At(yv, u),
								repParts[0],
								cDef,
								real_sgn_abs.AbsDominates.At(f.TermAs[Real]("log(d)")),
								real_sgn_abs.AbsDominates.At(f.TermAs[Real]("-log(|u(y)|)")),
								real_sgn_abs.AbsEven.At(logY)))
					}))
				deviations := e.TermAs[Fun[Fun[Complex, Complex], Real]](
					"λu:(complex → complex). log(|u(e)|) - t(u)")
				balanced := e.Have(
					"the deviations have weighted sum Σ m_u log|u(e)| − Σ m_u t(u) = 0",
					"Σ_{u∈nf_arch(K)} real_of_num(nf_mult(u)) * (log(|u(e)|) - t(u)) = &0",
					ByArith(
						zeroSum,
						finite,
						host,
						repParts[1],
						UnitLogSum.At(K, ev),
						real_sum.CongruenceEverywhere.At(
							places,
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * (log(|u(e)|) - t(u))"),
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * log(|u(e)|) - real_of_num(nf_mult(u)) * t(u)")),
						real_sum.Sub.At(
							places,
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * log(|u(e)|)"),
							e.TermAs[Fun[Fun[Complex, Complex], Real]](
								"λu:(complex → complex). real_of_num(nf_mult(u)) * t(u)"))))
				near := e.Have(
					"so every deviation is at most M·c in absolute value",
					"∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(e)|) - t(u)| ≤ M * c",
					Derive(func(f *Argument) {
						u := f.FixAs[Fun[Complex, Complex]]("u")
						place := f.Assume()
						f.Show(
							"a one-sided bound on deviations of weighted sum 0 is two-sided",
							By(
								mDef,
								finite,
								heavy,
								balanced,
								deviation,
								cNonneg,
								place,
								real_sum.WeightedDeviationBound.At(places, weight, deviations, c, u)))
					}))
				e.Take(ev)
				e.Show(
					"e is a unit within M·c of the target",
					By(repParts[1], near))
			}))
		a.Take(a.TermAs[Real]("M * c"))
		a.Show(
			"M·c is a covering radius",
			By(NfCoverDef, radius, approximation))
	}),
})}
