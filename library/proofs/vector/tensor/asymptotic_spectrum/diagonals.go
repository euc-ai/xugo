// diagonals.go — the values of a spectral point at the unit, on sums and
// finite sums, and on the diagonal tensors, which share one label among a set
// of sites, and the bounds the diagonals give at every tensor.

package asymptotic_spectrum

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SpectralOneNotZero — a spectral point on a finite set of sites J lives over a
// nonzero ring. The point is one at the unit, a tensor on J, and zero at a
// tensor on J whose coefficients all vanish, so some coefficient of the unit is
// not zero. The unit's coefficient is one at its one choice of labels and zero
// at every other, so were one zero, every coefficient of the unit would be.
var SpectralOneNotZero = spectralOneNotZeroThm{family.Add(registry.ProofEntry{
	Name: "SpectralOneNotZero",
	Key:  "prop_a681aeee4dc0670a",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"asymptotic_spectrum(R, J, φ)",
			"finite(J)",
		},
		Conclusion: "site_nonzero⟨B:B⟩(R, site_unit(R)) ∧ R.one ≠ R.zero",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		spectrum, finiteJ Fact,
	) {
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		nonzero := a.Have(
			"the unit is a tensor on J where φ is one, not zero: so its coefficients do not all vanish",
			"site_nonzero⟨B:B⟩(R, site_unit(R))",
			ByArith(
				Normalized,
				finiteJ,
				Read(site_tensor.UnitOn, R).At(J),
				spectrum,
				SpectralUnit.Read(spectrum),
				site_tensor.SiteNonzeroDef,
				Read(SpectralZero, R).At(J, φ, unit)))
		unitCoefficients := a.Have(
			"the unit's coefficient is one at its one choice of "+
				"labels, λk. 0 at every site, and zero at every other",
			"∀y:(B → num → num). site_unit(R).coeff(y) = COND(y = (λs:B. λk:num. 0), R.one, R.zero)",
			Simp(Fwd(site_tensor.SiteUnitDef), Fwd(site_tensor.SiteCoeffDef)),
			Basic())
		a.Show(
			"were one zero, every coefficient of the unit would be zero",
			By(nonzero, unitCoefficients, site_tensor.SiteNonzeroDef))
	}),
})}

// SpectralSum — a spectral point is subadditive on sums: at the sum of two
// tensors on J with the same labels it is at most its value at the one plus
// its value at the other. The sum is a restriction of the direct sum
// (site_tensor.SumBelowDirectSum), under which the point can only decrease,
// and at the direct sum the point adds.
var SpectralSum = spectralSumThm{family.Add(registry.ProofEntry{
	Name: "SpectralSum",
	Key:  "prop_28dfe12891e609f6",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). ∀T U:site_tensor(A, B).",
		Hypotheses: []string{
			"asymptotic_spectrum(R, J, φ)",
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"T.labels = U.labels",
			"J ≠ ∅",
		},
		Conclusion: "φ(site_sum(R, T, U)) ≤ φ(T) + φ(U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		T, U *Expr[SiteTensor[A, B]],
		point, onT, onU, sameLabels, nonempty Fact,
	) {
		monotone := SpectralMonotone.Read(point)
		additive := SpectralDirectSum.Read(point)
		sum := a.TermAs[SiteTensor[A, B]]("site_sum(R, T, U)")
		directSum := a.TermAs[SiteTensor[A, B]]("site_direct_sum(R, J, T, U)")
		a.Show(
			"the sum is a restriction of the direct sum: φ(T + U) ≤ φ(T ⊕ U) = φ(T) + φ(U)",
			By(
				Normalized,
				Read(site_tensor.SumBelowDirectSum, R).At(J, T, U),
				onT,
				onU,
				sameLabels,
				nonempty,
				monotone.At(sum, directSum),
				additive.At(T, U)))
	}),
})}

// SpectralFiniteSumBound — a spectral point at the coefficientwise sum of finitely many tensors of
// one format, each of value at most a, is at most the number of summands times a: by induction on
// the summands, each adjoined summand adds at most a by subadditivity, and the empty sum is the zero
// tensor, of value zero.
var SpectralFiniteSumBound = spectralFiniteSumBoundThm{family.Add(registry.ProofEntry{
	Name: "SpectralFiniteSumBound",
	Key:  "prop_178e587613d85296",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T:site_tensor(A, B). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀a:real. " +
			"∀S:set(D). " +
			"∀G:(D → site_tensor(A, B)).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"asymptotic_spectrum(R, J, f)",
			"J ≠ ∅",
			"finite(S)",
			"∀i:D. i ∈ S ⇒ site_tensor_on(R, J, G(i)) ∧ G(i).labels = T.labels ∧ f(G(i)) ≤ a",
		},
		Conclusion: "f(site_tensor_of(T.labels, " +
			"        λy:(B → num → num). module_sum(R.add, R.zero, S, λi:D. G(i).coeff(y)))) ≤ " +
			"&card(S) * a",
		Abbrev: Abbrev{
			{Name: "partialSum", Text: "λX:set(D). " +
				"    site_tensor_of(T.labels, " +
				"        λy:(B → num → num). module_sum(R.add, R.zero, X, λi:D. G(i).coeff(y)))"},
		},
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T *Expr[SiteTensor[A, B]],
		f *Arrow[SiteTensor[A, B], Real],
		a *Expr[Real],
		S *Expr[Set[D]],
		G *Arrow[D, SiteTensor[A, B]],
		onT, spectrum, nonempty, finiteS, summands Fact,
	) {
		ringOps := arg.TermAs[RingOps[A]]("R")
		finiteJ := arg.Have(
			"there are finitely many sites",
			"finite(J)",
			By(onT, site_tensor.OnFinite.At(ringOps, J, T)))
		finiteLabels := arg.Have(
			"T has finitely many labels at each site",
			"∀s:B. finite(T.labels(s))",
			By(
				onT,
				At(site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, T)))
		padded := arg.Have(
			"off the sites the labels of T are the padding label",
			"∀s:B. s ∉ J ⇒ T.labels(s) = {λk:num. 0}",
			By(
				onT,
				At(site_tensor.OnOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, T)))
		coefficientsIn := arg.Have(
			"every coefficient of a summand lies in the ring",
			"∀i:D. ∀y:(B → num → num). i ∈ S ⇒ G(i).coeff(y) ∈ R.carrier",
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				inS := b.Assume()
				b.Show(
					"a summand is a tensor over the ring",
					By(summands.At(i), inS, R, site_tensor.OnCoeffIn.At(ringOps, J, G.Apply(i), y)))
			}))
		offWords := arg.Have(
			"every summand vanishes off the words of T",
			Statement{
				Binders: "∀i:D. ∀y:(B → num → num).",
				Hypotheses: []string{
					"i ∈ S",
					"y ∉ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
				},
				Conclusion: "G(i).coeff(y) = R.zero",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				y := b.FixAs[Fun2[B, Nat, Nat]]("y")
				off := b.Assume()
				b.Show(
					"a summand is a tensor with the labels of T",
					By(Normalized, summands.At(i), off, site_tensor.OnOffChoiceZero.At(ringOps, J, G.Apply(i), y)))
			}))
		partialOn := arg.Have(
			"a finite partial sum of the summands is a tensor in the format of T",
			"∀X:set(D). finite(X) ∧ X ⊆ S ⇒ site_tensor_on(R, J, «partialSum»(X))",
			Derive(func(b *Argument) {
				X := b.FixAs[Set[D]]("X")
				given := b.Conjuncts(
					b.Assume(),
					"X is finite",
					"X lies in S")
				finiteX, inS := given[0], given[1]
				sumIn := b.Have(
					"each summed coefficient lies in the ring",
					"∀y:(B → num → num). module_sum(R.add, R.zero, X, λi:D. G(i).coeff(y)) ∈ R.carrier",
					Derive(func(c *Argument) {
						c.FixAs[Fun2[B, Nat, Nat]]("y")
						termsIn := c.Have(
							"each of its terms does",
							"∀i:D. i ∈ X ⇒ G(i).coeff(y) ∈ R.carrier",
							BySets(Normalized, inS, coefficientsIn))
						c.Show(
							"so does the finite sum",
							By(
								finiteX,
								termsIn,
								finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).At(
									X,
									c.TermAs[Fun[D, A]]("λi:D. G(i).coeff(y)"))))
					}))
				sumVanishes := b.Have(
					"and it vanishes off the words of T",
					Statement{
						Binders: "∀y:(B → num → num).",
						Hypotheses: []string{
							"y ∉ indexed_functions(J, λs:B. λk:num. 0, T.labels)",
						},
						Conclusion: "module_sum(R.add, R.zero, X, λi:D. G(i).coeff(y)) = R.zero",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun2[B, Nat, Nat]]("y")
						off := c.Assume()
						termsVanish := c.Have(
							"each of its terms does",
							"∀i:D. i ∈ X ⇒ G(i).coeff(y) = R.zero",
							BySets(Normalized, inS, offWords, off))
						c.Show(
							"so does the finite sum",
							By(
								finiteX,
								termsVanish,
								finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(R)).At(
									X,
									c.TermAs[Fun[D, A]]("λi:D. G(i).coeff(y)"))))
					}))
				b.Show(
					"so the partial sum meets the conditions of a tensor on J",
					Simp(
						Fwd(site_tensor.SiteTensorOnDef),
						Fwd(site_tensor.SiteLabelsDef),
						Fwd(site_tensor.SiteCoeffDef)),
					By(finiteJ, finiteLabels, padded, sumIn, sumVanishes))
			}))
		arg.Show(
			"by induction over the finite sets of summands, adjoining one summand at a time",
			ByInduction(
				At(
					finite_set.FiniteInductFresh.Inst[D](),
					arg.TermAs[Set[Set[D]]]("λX:set(D). X ⊆ S ⇒ f(«partialSum»(X)) ≤ &card(X) * a"),
					S),
				finiteS,
				set_order.SubsetRefl.At(S),
				Case(
					"the empty sum is the zero tensor, whose value is zero",
					Derive(func(b *Argument) {
						b.Assume()
						none := b.TermAs[Set[D]]("∅⟨A:D⟩")
						finiteNone := b.Have(
							"the empty set of summands is finite",
							"finite(∅⟨A:D⟩)",
							By(finite_set.FiniteRules.Inst[D]()))
						zeroOn := b.Have(
							"the empty sum is a tensor in the format of T",
							"site_tensor_on(R, J, «partialSum»(∅⟨A:D⟩))",
							By(partialOn.At(none), finiteNone, set_order.EmptySubset.At(S)))
						zeroCoefficients := b.Have(
							"all its coefficients are zero",
							"∀y:(B → num → num). «partialSum»(∅⟨A:D⟩).coeff(y) = R.zero",
							Simp(Fwd(site_tensor.SiteCoeffDef), Fwd(finite_sum.ModuleSumEmpty)),
							Basic())
						zeroValue := b.Have(
							"so its value is zero",
							"f(«partialSum»(∅⟨A:D⟩)) = &0",
							By(
								R,
								spectrum,
								zeroOn,
								zeroCoefficients,
								SpectralZero.At(
									ringOps,
									J,
									f,
									b.TermAs[SiteTensor[A, B]]("«partialSum»(∅⟨A:D⟩)"))))
						b.Show(
							"no summands contribute zero",
							ByArith(Normalized, zeroValue, finiteNone, cardinality.CardEqZero.At(none)))
					})),
				Case(
					"adjoining a summand adds at most a, by subadditivity",
					Derive(func(b *Argument) {
						x := b.FixAs[D]("x")
						X := b.FixAs[Set[D]]("X")
						step := b.Conjuncts(
							b.Assume(),
							"the bound holds for X when X lies in S",
							"x is not in X",
							"X is finite")
						earlier, fresh, finiteX := step[0], step[1], step[2]
						contained := b.Assume()
						earlierIn := b.Have(
							"X lies in S",
							"X ⊆ S",
							BySets(Normalized, contained))
						xIn := b.Have(
							"x is a summand",
							"x ∈ S",
							BySets(Normalized, contained))
						partialX := b.TermAs[SiteTensor[A, B]]("«partialSum»(X)")
						earlierOn := b.Have(
							"the partial sum over X is a tensor in the format of T",
							"site_tensor_on(R, J, «partialSum»(X))",
							By(earlierIn, finiteX, partialOn.At(X)))
						newIn := b.Have(
							"the coefficients of the new summand lie in the ring",
							"∀y:(B → num → num). G(x).coeff(y) ∈ R.carrier",
							By(xIn, coefficientsIn.At(x)))
						earlierCoefficientsIn := b.Have(
							"so do those of the summands in X",
							"∀y:(B → num → num). ∀i:D. i ∈ X ⇒ G(i).coeff(y) ∈ R.carrier",
							BySets(Normalized, earlierIn, coefficientsIn))
						coefficients := b.Have(
							"each coefficient of the larger partial sum adds that of the new summand",
							"∀y:(B → num → num). "+
								"    module_sum(R.add, R.zero, insert(x, X), λi:D. G(i).coeff(y)) = "+
								"    G(x).coeff(y) + module_sum(R.add, R.zero, X, λi:D. G(i).coeff(y))",
							Derive(func(c *Argument) {
								y := c.FixAs[Fun2[B, Nat, Nat]]("y")
								c.Show(
									"split off the term of the new summand",
									By(
										finiteX,
										fresh,
										newIn.At(y),
										earlierCoefficientsIn.At(y),
										finite_sum.ModuleSumInsert.Read(comm_ring.AddMonoidOn.Read(R)).At(
											X,
											x,
											c.TermAs[Fun[D, A]]("λi:D. G(i).coeff(y)"))))
							}))
						sameLabels := b.Have(
							"the new summand has the labels of T",
							"G(x).labels = T.labels",
							By(xIn, summands.At(x)))
						enlarged := b.Have(
							"so the larger partial sum is the site sum of the new summand and the partial sum over X",
							"«partialSum»(insert(x, X)) = site_sum(R, G(x), «partialSum»(X))",
							Simp(
								Fwd(site_tensor.SiteSumDef),
								Fwd(site_tensor.SiteTensorData.Ext),
								Fwd(site_tensor.SiteLabelsDef),
								Fwd(site_tensor.SiteCoeffDef),
								Fwd(function_module.FunAddDef)),
							By(Normalized, coefficients, sameLabels))
						subadditive := b.Have(
							"subadditivity bounds the larger partial sum",
							"f(«partialSum»(insert(x, X))) ≤ f(G(x)) + f(«partialSum»(X))",
							By(
								enlarged,
								earlierOn,
								nonempty,
								spectrum,
								xIn,
								summands.At(x),
								R,
								SpectralSum.At(ringOps, J, f, G.Apply(x), partialX),
								site_tensor.SiteLabelsDef))
						count := b.Have(
							"the larger set has one more summand",
							"real_of_num(card(insert(x, X))) = real_of_num(card(X)) + &1",
							By(
								Normalized,
								finiteX,
								fresh,
								cardinality.InsertCountsOneMore.At(X, x),
								real_ring.OfNumSuc.At(b.TermAs[Nat]("card(X)"))))
						b.Show(
							"so the bound passes to the larger set",
							ByArith(Normalized, count, subadditive, xIn, summands.At(x), earlierIn, earlier))
					}))))
	}),
})}

// SpectralDiagonalPower — a spectral point takes the diagonal on the sites S
// with k labels to a fixed power of k, whose exponent is the base-2 logarithm
// of its value at the diagonal with two labels. Write f(k) for its value
// «onDiagonal»(k) at the diagonal on the k numbers below k. Two diagonals with
// equally many labels are restrictions of each other, so the point, monotone
// under restriction, agrees on them: its value at a diagonal is f of the
// number of labels. So f is nondecreasing, a diagonal with fewer labels
// restricting to one with more; multiplicative, the product of the diagonals
// below m and below n being the diagonal on their m·n pairs of labels; and one
// at 1, the diagonal with one label restricting to the unit and back. A
// nondecreasing multiplicative function on the positive integers that is one
// at 1 is a power.
var SpectralDiagonalPower = spectralDiagonalPowerThm{family.Add(registry.ProofEntry{
	Name: "SpectralDiagonalPower",
	Key:  "prop_2218f4fce62219e9",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀φ:(site_tensor(A, B) → real). ∀L:set(num → num).",
		Hypotheses: []string{
			"asymptotic_spectrum(R, J, φ)",
			"finite(J)",
			"S ⊆ J",
			"finite(L)",
			"L ≠ ∅",
		},
		Conclusion: "φ(site_diagonal(R, S, L)) = real_rpow(&(card(L)), log(«onDiagonal»(2)) / log(&2))",
		Abbrev: Abbrev{
			{Name: "onDiagonal", Text: "λk:num. φ(site_diagonal(R, S, number_labels(k)))"},
			{Name: "pairs", Text: "λm:num. λn:num. " +
				"    {label_pair(u, v) | u, v | u ∈ number_labels(m) ∧ v ∈ number_labels(n)}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J, S *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		L *Expr[Set[Fun[Nat, Nat]]],
		spectrum, finiteJ, inside, finiteL, nonempty Fact,
	) {
		atUnit := SpectralUnit.Read(spectrum)
		monotone := SpectralMonotone.Read(spectrum)
		onProducts := SpectralProduct.Read(spectrum)

		labels := a.Have(
			"the numbers below a positive k, read as labels, are finitely many labels, and some",
			"∀k:num. 0 < k ⇒ finite(number_labels(k)) ∧ number_labels(k) ≠ ∅",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]()
				positive := b.Assume()
				b.Show(
					"they are finitely many, and there are k of them",
					ByArith(
						positive,
						site_tensor.NumberLabelsCard.At(k),
						cardinality.CardEqZero.At(b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(k)"))))
			}))

		byCount := a.Have(
			"φ at a diagonal is f of its number of labels: the diagonal on K and "+
				"the diagonal on the card(K) numbers below card(K) restrict to each other",
			"∀K:set(num → num). finite(K) ∧ K ≠ ∅ ⇒ φ(site_diagonal(R, S, K)) = «onDiagonal»(card(K))",
			Derive(func(b *Argument) {
				K := b.FixAs[Set[Fun[Nat, Nat]]]()
				given := b.Conjuncts(
					b.Assume(),
					"K is finite",
					"K is not empty")
				count := b.TermAs[Nat]("card(K)")
				below := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(card(K))")
				positive := b.Have(
					"K, finite and not empty, has a positive number of labels",
					"0 < card(K)",
					ByArith(given[0], given[1], cardinality.CardEqZero.At(K)))
				both := b.Have(
					"each diagonal has no more labels than the other, so each restricts to the other",
					"site_restriction(R, J, site_diagonal(R, S, K), site_diagonal(R, S, number_labels(card(K)))) ∧ "+
						"site_restriction(R, J, site_diagonal(R, S, number_labels(card(K))), site_diagonal(R, S, K))",
					ByArith(
						finiteJ,
						inside,
						given[0],
						given[1],
						positive,
						labels.At(count),
						site_tensor.NumberLabelsCard.At(count),
						Read(site_tensor.DiagonalBelow, R).At(J, S, K, below),
						Read(site_tensor.DiagonalBelow, R).At(J, S, below, K)))
				onK := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, K)")
				onBelow := b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(card(K)))")
				b.Show(
					"φ, monotone under restriction, agrees on the two",
					ByArith(both, monotone.At(onK, onBelow), monotone.At(onBelow, onK)))
			}))

		nondecreasing := a.Have(
			"f is nondecreasing: the diagonal below m restricts to the diagonal below n when m ≤ n",
			"∀m n:num. 0 < m ∧ m ≤ n ⇒ «onDiagonal»(m) ≤ «onDiagonal»(n)",
			Derive(func(b *Argument) {
				m, n := b.FixAs[Nat](), b.FixAs[Nat]()
				given := b.Conjuncts(
					b.Assume(),
					"m is positive",
					"m is at most n")
				belowM := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
				belowN := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)")
				b.Show(
					"the m labels below m are no more than the n labels below n, and φ is monotone under restriction",
					ByArith(
						finiteJ,
						inside,
						given[0],
						given[1],
						labels.At(m),
						labels.At(n),
						site_tensor.NumberLabelsCard.At(m),
						site_tensor.NumberLabelsCard.At(n),
						Read(site_tensor.DiagonalBelow, R).At(J, S, belowM, belowN),
						monotone.At(
							b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(m))"),
							b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(n))"))))
			}))

		multiplicative := a.Have(
			"f is multiplicative: the diagonals below m and below "+
				"n multiply to the diagonal on their m·n pairs of labels",
			"∀m n:num. 0 < m ∧ 0 < n ⇒ «onDiagonal»(m * n) = «onDiagonal»(m) * «onDiagonal»(n)",
			Derive(func(b *Argument) {
				m, n := b.FixAs[Nat](), b.FixAs[Nat]()
				given := b.Conjuncts(
					b.Assume(),
					"m is positive",
					"n is positive")
				belowM := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(m)")
				belowN := b.TermAs[Set[Fun[Nat, Nat]]]("number_labels(n)")
				pairs := b.TermAs[Set[Fun[Nat, Nat]]]("«pairs»(m, n)")
				counted := b.Have(
					"a label below m paired with a label below n: m·n labels, finitely many and some",
					"finite(«pairs»(m, n)) ∧ «pairs»(m, n) ≠ ∅ ∧ card(«pairs»(m, n)) = m * n",
					ByArith(
						given[0],
						given[1],
						labels.At(m),
						labels.At(n),
						site_tensor.NumberLabelsCard.At(m),
						site_tensor.NumberLabelsCard.At(n),
						site_tensor.LabelPairsCard.At(belowM, belowN),
						finite_set.FiniteProductDependent.At(
							b.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]]]("label_pair"),
							belowM,
							b.TermAs[Fun[Fun[Nat, Nat], Set[Fun[Nat, Nat]]]]("λu:(num → num). number_labels(n)")),
						cardinality.CardEqZero.At(pairs)))
				b.Show(
					"f(m·n) is φ at the diagonal on the pairs, the product of the two diagonals, where φ is f(m)·f(n)",
					CalcEq(
						Leg(
							b.TermAs[Real]("φ(site_diagonal(R, S, «pairs»(m, n)))"),
							"the diagonal on the m·n pairs",
							By(counted, byCount.At(pairs))),
						Leg(
							b.TermAs[Real]("φ(site_product(R, "+
								"        site_diagonal(R, S, number_labels(m)), "+
								"        site_diagonal(R, S, number_labels(n))))"),
							"is the product of the diagonals below m and below n",
							By(Read(site_tensor.DiagonalProduct, R).At(S, belowM, belowN))),
						FinalLeg(
							"both tensors on J, where φ is multiplicative",
							By(
								finiteJ,
								inside,
								given[0],
								given[1],
								labels.At(m),
								labels.At(n),
								Read(site_tensor.DiagonalOn, R).At(J, S, belowM),
								Read(site_tensor.DiagonalOn, R).At(J, S, belowN),
								onProducts.At(
									b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(m))"),
									b.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, number_labels(n))"))))))
			}))

		labelZero := a.TermAs[Fun[Nat, Nat]]("number_label(0)")
		oneLabel := a.TermAs[Set[Fun[Nat, Nat]]]("{number_label(0)}")
		oneDiagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, S, {number_label(0)})")
		unit := a.TermAs[SiteTensor[A, B]]("site_unit(R)")
		atOne := a.Have(
			"f is one at 1",
			"«onDiagonal»(1) = &1",
			CalcEq(
				Leg(
					a.TermAs[Real]("φ(site_diagonal(R, S, {number_label(0)}))"),
					"the diagonal with the one label number_label(0)",
					ByArith(
						finite_set.FiniteSing.At(labelZero),
						cardinality.CardSing.At(labelZero),
						cardinality.CardEqZero.At(oneLabel),
						byCount.At(oneLabel))),
				Leg(
					a.TermAs[Real]("φ(site_unit(R))"),
					"restricts to the unit and back, and φ is monotone under restriction",
					ByArith(
						finiteJ,
						inside,
						Read(site_tensor.DiagonalSingletonUnit, R).At(J, S, labelZero),
						monotone.At(oneDiagonal, unit),
						monotone.At(unit, oneDiagonal))),
				FinalLeg(
					"and φ is one at the unit",
					By(atUnit))))

		positive := a.Have(
			"L, finite and not empty, has a positive number of labels",
			"0 < card(L)",
			ByArith(finiteL, nonempty, cardinality.CardEqZero.At(L)))
		a.Show(
			"φ at the diagonal on L is f(card(L)), and f is a power",
			CalcEq(
				Leg(
					a.TermAs[Real]("«onDiagonal»(card(L))"),
					"the diagonal on L has card(L) labels",
					By(finiteL, nonempty, byCount.At(L))),
				FinalLeg(
					"f is nondecreasing, multiplicative and one at 1 on the positive integers",
					By(
						nondecreasing,
						multiplicative,
						atOne,
						positive,
						real_rpow.MonotoneMultiplicativePower.At(
							a.TermAs[Fun[Nat, Real]]("«onDiagonal»"), a.TermAs[Nat]("card(L)"))))))
	}),
})}

// SpectralDiagonal — a spectral point on a nonempty finite set of sites takes
// the diagonal on all of them with k labels, Strassen's ⟨k⟩, to k. With no
// labels no choice of labels is diagonal, so every coefficient of the diagonal
// vanishes and the point is zero there. Otherwise
// the point is a power of the number of labels (SpectralDiagonalPower) whose
// exponent is the base-2 logarithm of its value at the diagonal with two
// labels, and that value is 2: the label 0 tagged 0 and tagged 1 are the labels
// 0 and 1, so the diagonal with two labels is the direct sum of two copies of
// the diagonal with one label, and that diagonal restricts to the unit and
// back, where the point is one. The exponent is then one.
var SpectralDiagonal = spectralDiagonalThm{family.Add(registry.ProofEntry{
	Name: "SpectralDiagonal",
	Key:  "prop_15dc95d6bb063f91",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). ∀L:set(num → num).",
		Hypotheses: []string{
			"asymptotic_spectrum(R, J, φ)",
			"finite(J)",
			"J ≠ ∅",
			"finite(L)",
		},
		Conclusion: "φ(site_diagonal(R, J, L)) = &(card(L))",
		Abbrev: Abbrev{
			{Name: "single", Text: "site_diagonal(R, J, {number_label(0)})"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		L *Expr[Set[Fun[Nat, Nat]]],
		spectrum, finiteJ, nonemptyJ, finiteL Fact,
	) {
		atUnit := SpectralUnit.Read(spectrum)
		vanishing := Read(SpectralZero, R)
		monotone := SpectralMonotone.Read(spectrum)
		additive := SpectralDirectSum.Read(spectrum)
		allOfJ := set_order.SubsetRefl.At(J)

		a.Cases(a.Term("L = ∅"))
		a.When(
			"L has no labels: no choice of labels is diagonal",
			func(b *Argument, empty Fact) {
				zero := b.Have(
					"with no label to share, every coefficient of the diagonal is zero",
					"∀y:(B → num → num). site_diagonal(R, J, L).coeff(y) = R.zero",
					Derive(func(c *Argument) {
						c.FixAs[Fun[B, Fun[Nat, Nat]]]()
						c.Show(
							"the coefficient is one only at the diagonal choice of a label of L, and L is empty",
							Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef), Fwd(empty)),
							By(set_basic.NotInEmpty))
					}))
				b.Show(
					"φ is zero at the diagonal, a tensor on J whose "+
						"coefficients all vanish, and L has no labels to count",
					By(
						Normalized,
						finiteJ,
						finiteL,
						allOfJ,
						Read(site_tensor.DiagonalOn, R).At(J, J, L),
						zero,
						spectrum,
						vanishing.At(J, φ, b.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, L)")),
						empty,
						cardinality.CardEqZero.At(L)))
			})
		a.Otherwise(
			"L has labels: φ is a power of their number, its exponent read off the diagonal with two labels",
			func(b *Argument, nonempty Fact) {
				labelZero := b.TermAs[Fun[Nat, Nat]]("number_label(0)")
				oneLabel := b.TermAs[Set[Fun[Nat, Nat]]]("{number_label(0)}")
				single := b.TermAs[SiteTensor[A, B]]("«single»")
				unit := b.TermAs[SiteTensor[A, B]]("site_unit(R)")
				tagged := b.Have(
					"the label 0 tagged 0 and tagged 1 are the labels 0 and 1, the two labels below 2",
					"{label_pair(number_label(0), u) | u:num → num | u ∈ {number_label(0)}} ∪ "+
						"{label_pair(number_label(1), v) | v:num → num | v ∈ {number_label(0)}} = "+
						"number_labels(2)",
					Derive(func(c *Argument) {
						tagZero := c.Have(
							"the label 0 tagged i is the label i",
							"∀i:num. label_pair(number_label(i), number_label(0)) = number_label(i)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]()
								d.Show(
									"the pair holds the tag's entries at its even places and "+
										"the label 0's at its odd ones: i at place 0, 0 elsewhere",
									Funext(),
									Simp(Fwd(site_tensor.LabelPairDef), Fwd(site_tensor.NumberLabelDef)),
									ByArith())
							}))
						belowTwo := c.Have(
							"the numbers below 2 are 0 and 1",
							"{i:num | i < 2} = {0, 1}",
							Simp(Fwd(set_basic.Extension), Fwd(set_basic.InInsert), Fwd(set_basic.NotInEmpty)),
							ByArith())
						c.Show(
							"both sides are images, of the label 0 under the two taggings "+
								"and of 0 and 1 under number_label: the labels 0 and 1",
							Simp(
								Fwd(site_tensor.NumberLabelsDef),
								Fwd(set_image.SimpleImage),
								Fwd(set_image.SimpleImageGen),
								Fwd(belowTwo),
								Fwd(set_image.ImageClauses),
								Fwd(tagZero)),
							BySets())
					}))
				atTwo := b.Have(
					"φ is 2 at the diagonal with two labels",
					"φ(site_diagonal(R, J, number_labels(2))) = &2",
					CalcEq(
						Leg(
							b.TermAs[Real]("φ(site_direct_sum(R, J, «single», «single»))"),
							"the diagonal with two labels is the direct sum of two copies of the diagonal with one",
							By(
								nonemptyJ,
								tagged,
								site_tensor.DiagonalDirectSum.At(b.TermAs[RingOps[A]]("R"), J, oneLabel, oneLabel))),
						Leg(
							b.TermAs[Real]("φ(«single») + φ(«single»)"),
							"φ adds over the direct sum of two tensors on J",
							By(
								finiteJ,
								allOfJ,
								finite_set.FiniteSing.At(labelZero),
								Read(site_tensor.DiagonalOn, R).At(J, J, oneLabel),
								additive.At(single, single))),
						FinalLeg(
							"the diagonal with one label restricts to the unit and back, where φ is one",
							ByArith(
								finiteJ,
								allOfJ,
								Read(site_tensor.DiagonalSingletonUnit, R).At(J, J, labelZero),
								monotone.At(single, unit),
								monotone.At(unit, single),
								atUnit))))
				exponent := b.Have(
					"so the exponent is log 2 / log 2 = 1, log 2 being positive",
					"log(φ(site_diagonal(R, J, number_labels(2)))) / log(&2) = &1",
					ByArith(atTwo, real_exp_log.LogPos.At(b.TermAs[Real]("&2"))))
				b.Show(
					"φ at the diagonal on L is card(L) to that exponent, the first power",
					By(
						spectrum,
						finiteJ,
						allOfJ,
						finiteL,
						nonempty,
						Read(SpectralDiagonalPower, R).At(J, J, φ, L),
						exponent,
						real_order_ring.NumNonneg.At(b.TermAs[Nat]("card(L)")),
						real_rpow.RpowOneExponent.At(b.TermAs[Real]("&(card(L))"))))
			})
	}),
})}

// SpectralPriceBounds — a spectral point prices a tensor on finitely many
// sites, at least one, between zero and the number of its words: the tensor
// restricts from the diagonal with one label for each word, which the point
// prices at that number, and spectral points are nonnegative and monotone
// under restriction.
var SpectralPriceBounds = spectralPriceBoundsThm{family.Add(registry.ProofEntry{
	Name: "SpectralPriceBounds",
	Key:  "prop_45f53d6b7756cc2f",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀φ:(site_tensor(A, B) → real). ∀T:site_tensor(A, B).",
		Hypotheses: []string{
			"J ≠ ∅",
			"site_tensor_on(R, J, T)",
			"asymptotic_spectrum(R, J, φ)",
		},
		Conclusion: "&0 ≤ φ(T) ∧ φ(T) ≤ &card(«words»(T))",
		Abbrev: Abbrev{
			{Name: "words", Text: "λX:site_tensor(A, B). indexed_functions(J, λs:B. λk:num. 0, X.labels)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		φ *Arrow[SiteTensor[A, B], Real],
		T *Expr[SiteTensor[A, B]],
		nonempty, onT, spectral Fact,
	) {
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(card(«words»(T)))")
		diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(card(«words»(T))))")
		diagonalPrice := a.Have(
			"φ prices the word diagonal at its number of labels, which is the number of words of T",
			"φ(site_diagonal(R, J, number_labels(card(«words»(T))))) = &card(«words»(T))",
			By(
				nonempty,
				spectral,
				onT,
				At(
					site_tensor.OnFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()),
					a.TermAs[RingOps[A]]("R"),
					J,
					T),
				At(site_tensor.NumberLabelsCard, a.TermAs[Nat]("card(«words»(T))")),
				SpectralDiagonal.Read(R).At(J, φ, labels)))
		a.Show(
			"T restricts from the word diagonal, and φ is nonnegative and monotone",
			By(
				nonempty,
				onT,
				diagonalPrice,
				site_tensor.RestrictsFromWordDiagonal.Read(R).At(J, T),
				SpectralNonneg.Read(spectral).At(T),
				SpectralMonotone.Read(spectral).At(T, diagonal)))
	}),
})}
