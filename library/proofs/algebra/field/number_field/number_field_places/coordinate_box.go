// coordinate_box.go — the embedding box against the coordinate box: the trace-
// dual basis turns coordinates into traces, the triangle inequality bounds
// each by the other, and the coordinates count the box.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/trace_dual"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_pairing"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_abs"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

func symmetricIntegerIntervalSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n:num. "+
		"    finite({z:int | -n ≤ z ∧ z ≤ n}) ∧ card({z:int | -n ≤ z ∧ z ≤ n}) = 2 * n + 1",
		func(a *Argument, n *Expr[Nat]) {
			intervalLength := a.Have(
				"The finite integer interval has its endpoint difference plus one elements",
				"finite({z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
					"card({z:int | -n ≤ z ∧ z ≤ n}) = max(int_of_num(n) - -n + 1, 0)",
				By(At(int_embed.IntIntervalSize, a.TermAs[Int]("-n"), a.TermAs[Int]("n"))),
			)
			intervalSize := a.Have(
				"The symmetric endpoints give twice n plus one",
				"int_of_num(card({z:int | -n ≤ z ∧ z ≤ n})) = 2 * n + 1",
				ByArith(
					intervalLength,
					At(int_embed.OfNumAdd, a.TermAs[Nat]("2 * n"), a.TermAs[Nat]("1")),
					At(int_embed.OfNumMul, a.TermAs[Nat]("2"), n)),
			)
			a.Show(
				"so the interval [−n, n] has 2n + 1 elements",
				By(
					intervalSize,
					intervalLength,
					At(int_embed.OfNumEq, a.TermAs[Nat]("card({z:int | -n ≤ z ∧ z ≤ n})"), a.TermAs[Nat]("2 * n + 1"))))

		})
}

func integerDiscretenessSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀z:int.",
		Hypotheses: []string{
			"|real_of_int(z)| < &suc(n)",
		},
		Conclusion: "-n ≤ z ∧ z ≤ n",
	},
		func(a *Argument, n *Expr[Nat], z *Expr[Int], given Fact) {
			realEndpoints := a.Have(
				"The strict absolute bound places the integer between the real endpoints",
				"-&suc(n) < real_of_int(z) ∧ real_of_int(z) < &suc(n)",
				ByArith(
					given,
					At(real_sgn_abs.AbsBounds, a.TermAs[Real]("real_of_int(z)"), a.TermAs[Real]("|real_of_int(z)|"))),
			)
			integerEndpoints := a.Have(
				"Transport the strict inequalities back to the integer order",
				"-suc(n) < z ∧ z < suc(n)",
				By(
					Normalized,
					realEndpoints,
					At(real_int.OfNumBridge, a.TermAs[Nat]("suc(n)")),
					At(real_int.NegBridge, a.TermAs[Int]("suc(n)")),
					At(real_int.LessThanBridge, a.TermAs[Int]("-suc(n)"), z),
					At(real_int.LessThanBridge, z, a.TermAs[Int]("suc(n)"))),
			)
			a.Show(
				"an integer strictly between −(n + 1) and n + 1 lies in [−n, n]",
				ByArith(
					integerEndpoints,
					At(int_embed.Discrete, a.TermAs[Int]("-suc(n)"), z),
					At(int_embed.Discrete, z, a.TermAs[Int]("suc(n)")),
					At(int_embed.OfNumSuc, n)))

		})
}

func countPaddedCoordinatesSection(
	ctx *Script,
	symmetricIntegerInterval, integerDiscreteness *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀d n:num. ∀B:set(complex). ∀f:(complex → num → int).",
		Hypotheses: []string{
			"injective_on(B, f)",
			"∀x:complex. " +
				"    x ∈ B ⇒ (∀i:num. i < d ⇒ |real_of_int(f(x, i))| < &suc(n)) ∧ (∀i:num. d ≤ i ⇒ f(x, i) = 0)",
		},
		Conclusion: "finite(B) ∧ card(B) ≤ (2 * n + 1) ^ d",
	},
		func(
			a *Argument,
			d, n *Expr[Nat],
			B *Expr[Set[Complex]],
			f *Arrow2[Complex, Nat, Int],
			coordinateData Fact,
		) {

			indexSetSize := a.Have(
				"There are exactly d indices below d",
				"finite({i:num | i < d}) ∧ card({i:num | i < d}) = d",
				By(num_segment.FiniteBelowStrict.At(d), num_segment.CardBelowStrict.At(d)),
			)
			alphabetSize := a.Have(
				"The symmetric integer alphabet has twice n plus one entries",
				"finite({z:int | -n ≤ z ∧ z ≤ n}) ∧ card({z:int | -n ≤ z ∧ z ≤ n}) = 2 * n + 1",
				By(At(symmetricIntegerInterval, n)),
			)
			finiteCodeSpace := a.Have(
				"the functions with values in that alphabet below d and 0 from d on form a finite set",
				"finite({h:num → int | "+
					"        (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
					"        (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)})",
				By(
					indexSetSize,
					alphabetSize,
					At(
						cardinality.FiniteFunspace.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
						a.TermAs[Set[Nat]]("{i:num | i < d}"),
						a.TermAs[Set[Int]]("{z:int | -n ≤ z ∧ z ≤ n}"),
						a.TermAs[Int]("0"))),
			)
			codeSpaceSize := a.Have(
				"with (2n + 1)^d elements",
				"card({h:num → int | "+
					"        (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
					"        (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)}) = "+
					"(2 * n + 1) ^ d",
				By(
					indexSetSize,
					alphabetSize,
					At(
						cardinality.CardFunspace.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
						a.TermAs[Set[Nat]]("{i:num | i < d}"),
						a.TermAs[Set[Int]]("{z:int | -n ≤ z ∧ z ≤ n}"),
						a.TermAs[Int]("0")),
				),
			)
			activeCoordinates := a.Have(
				"every coordinate below d is an integer in [−n, n]",
				"∀x:complex. ∀i:num. x ∈ B ∧ i ∈ {i:num | i < d} ⇒ f(x, i) ∈ {z:int | -n ≤ z ∧ z ≤ n}",
				Derive(func(a *Argument) {
					a.FixAs[Complex]("x")
					a.FixAs[Nat]("i")
					membership := a.Assume()

					activeIndex := a.Have(
						"i < d",
						"i < d",
						BySets(membership),
					)
					coordinateStrictBound := a.Have(
						"|f(x, i)| < n + 1",
						"|real_of_int(f(x, i))| < &suc(n)",
						By(coordinateData, activeIndex, membership),
					)
					a.Show(
						"an integer of absolute value below n + 1 lies in [−n, n]",
						BySets(coordinateStrictBound, At(integerDiscreteness, n, a.TermAs[Int]("f(x, i)"))))
				}),
			)
			paddedCoordinates := a.Have(
				"every coordinate from d on is zero",
				"∀x:complex. ∀i:num. x ∈ B ∧ i ∉ {i:num | i < d} ⇒ f(x, i) = 0",
				Derive(func(a *Argument) {
					a.FixAs[Complex]("x")
					a.FixAs[Nat]("i")
					membership := a.Assume()
					outside := a.Have(
						"i is not below d",
						"¬(i < d)",
						BySets(membership))
					a.Show(
						"so d ≤ i, where the coordinate vanishes",
						ByArith(coordinateData, outside, membership))
				}),
			)
			imageInCodeSpace := a.Have(
				"so f maps B into that finite set",
				"image(f, B) ⊆ "+
					"{h:num → int | "+
					"    (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
					"    (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)}",
				BySets(activeCoordinates, paddedCoordinates),
			)
			finiteImage := a.Have(
				"the image of B is finite",
				"finite(image(f, B))",
				By(
					imageInCodeSpace,
					finiteCodeSpace,
					At(
						finite_set.FiniteSubset.Inst[Fun[Nat, Int]](),
						a.TermAs[Set[Fun[Nat, Int]]]("image(f, B)"),
						a.TermAs[Set[Fun[Nat, Int]]](
							"{h:num → int | "+
								"    (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
								"    (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)}"))),
			)
			finiteDomain := a.Have(
				"f is injective on B, so B is finite",
				"finite(B)",
				By(
					coordinateData,
					finiteImage,
					At(
						finite_set.FiniteImageInjEq.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Nat, Int]]()),
						f,
						B)),
			)
			imageCardinality := a.Have(
				"and has as many elements as its image",
				"card(image(f, B)) = card(B)",
				By(
					coordinateData,
					finiteDomain,
					At(
						cardinality.CardImageInj.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Nat, Int]]()),
						f,
						B)),
			)
			imageBound := a.Have(
				"the image has at most (2n + 1)^d elements",
				"card(image(f, B)) ≤ "+
					"card({h:num → int | "+
					"        (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
					"        (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)})",
				By(
					imageInCodeSpace,
					finiteCodeSpace,
					At(
						cardinality.CardSubset.Inst[Fun[Nat, Int]](),
						a.TermAs[Set[Fun[Nat, Int]]]("image(f, B)"),
						a.TermAs[Set[Fun[Nat, Int]]](
							"{h:num → int | "+
								"    (∀i:num. i ∈ {i:num | i < d} ⇒ h(i) ∈ {z:int | -n ≤ z ∧ z ≤ n}) ∧ "+
								"    (∀i:num. i ∉ {i:num | i < d} ⇒ h(i) = 0)}"))),
			)
			a.Show(
				"so B has at most (2n + 1)^d elements",
				By(finiteDomain, imageBound, codeSpaceSize, imageCardinality))

		})
}

// BoxCountFromCoordinates — coordinates bounded by Cr on the embedding box of
// radius r leave at most (2n+1)^d points in the box when Cr < n+1: the
// coordinates inject the box into a finite integer box.
var BoxCountFromCoordinates = boxCountFromCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "BoxCountFromCoordinates",
	Key:  "prop_2a3b1d4b3736a368",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀r C:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"∀x:complex. x ∈ nf_box(K, r) ⇒ ∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ C * r",
		},
		Conclusion: "finite(nf_box(K, r)) ∧ " +
			"(∀n:num. C * r < &suc(n) ⇒ card(nf_box(K, r)) ≤ (2 * n + 1) ^ nf_degree(K))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		symmetricIntegerInterval := symmetricIntegerIntervalSection(ctx)
		integerDiscreteness := integerDiscretenessSection(ctx)
		countPaddedCoordinates := countPaddedCoordinatesSection(
			ctx, symmetricIntegerInterval, integerDiscreteness)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			r, C *Expr[Real],
			given Fact,
		) {
			boxInIntegers := a.Have(
				"Every element of the embedding box is integral",
				"nf_box(K, r) ⊆ nf_integers(K).carrier",
				BySets(NfBoxDef.At(K, r)),
			)
			boxCoordinateInjection := a.Have(
				"Restrict the coordinate injection to the box",
				"injective_on(nf_box(K, r), nf_coordinates(K, b))",
				By(
					given,
					boxInIntegers,
					CoordinateInjective.At(K, b),
					At(
						functions.InjectiveOnSubset.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Fun[Nat, Int]]()),
						a.TermAs[Fun2[Complex, Nat, Int]]("nf_coordinates(K, b)"),
						a.TermAs[Set[Complex]]("nf_box(K, r)"),
						a.TermAs[Set[Complex]]("nf_integers(K).carrier"))),
			)
			boxBounds := a.Have(
				"A sufficiently large integer bound makes the box finite and bounds its cardinality",
				"∀n:num. C * r < &suc(n) ⇒ finite(nf_box(K, r)) ∧ card(nf_box(K, r)) ≤ (2 * n + 1) ^ nf_degree(K)",
				Derive(func(a *Argument) {
					limit := a.FixAs[Nat]("limit")
					condition := a.Assume()
					coordinateBound := a.Have(
						"on the box the coordinates are below limit+1 up to the degree and zero past it",
						Statement{
							Binders:    "∀x:complex.",
							Hypotheses: []string{"x ∈ nf_box(K, r)"},
							Conclusion: "(∀i:num. " +
								"    i < nf_degree(K) ⇒ |real_of_int(nf_coordinates(K, b, x, i))| < &suc(limit)) ∧ " +
								"(∀i:num. nf_degree(K) ≤ i ⇒ nf_coordinates(K, b, x, i) = 0)",
						},
						Derive(func(a *Argument) {
							x := a.FixAs[Complex]("x")
							boxBound := a.Assume()
							integral := a.Have(
								"x is an algebraic integer",
								"x ∈ nf_integers(K).carrier",
								BySets(boxBound, boxInIntegers))
							a.Show(
								"the coordinate bound is below limit+1, and coordinates vanish past the degree",
								ByArith(integral, boxBound, condition, given, CoordinateExpansion.At(K, b, x)))
						}))
					a.Show(
						"the coordinates inject the box into the integer box of side 2·limit+1",
						By(
							boxCoordinateInjection,
							coordinateBound,
							At(
								countPaddedCoordinates,
								a.TermAs[Nat]("nf_degree(K)"),
								limit,
								a.TermAs[Set[Complex]]("nf_box(K, r)"),
								a.TermAs[Fun2[Complex, Nat, Int]]("nf_coordinates(K, b)"))))
				}),
			)
			n, archimedeanBound := a.ObtainAs[Nat](
				"by the Archimedean property some natural number exceeds C·r",
				"∃n:num. C * r < &n * &1",
				ByArith(At(real_archimedean.Archimedean, a.TermAs[Real]("&1"), a.TermAs[Real]("C * r"))))

			existsIntegerBound := a.Have(
				"so does its successor",
				"∃n:num. C * r < &suc(n)",
				Derive(func(a *Argument) {
					a.Take(n)
					a.Show(
						"The successor also exceeds the bound",
						ByArith(archimedeanBound, At(real_ring.OfNumSuc, n)))
				}),
			)
			a.Show(
				"some such bound exists, so the box is finite",
				By(boxBounds, existsIntegerBound))

		})
	}),
})}

// IntegralBasisTraceDual — an integral basis b of a host has a trace-dual
// family δ in the host, the trace of δᵢ·bⱼ being 1 when i = j and 0
// otherwise: the basis is a basis over the rationals and the trace pairing is
// nondegenerate in characteristic zero, so the basis has a trace-dual basis
// indexed alike (TraceDualIndexedBasis).
var IntegralBasisTraceDual = integralBasisTraceDualThm{family.Add(registry.ProofEntry{
	Name: "IntegralBasisTraceDual",
	Key:  "prop_6b2ce7b66555f48b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "∃δ:(num → complex). " +
			"    (∀i:num. i < nf_degree(K) ⇒ δ(i) ∈ K.carrier) ∧ " +
			"    (∀i j:num. " +
			"        i < nf_degree(K) ∧ j < nf_degree(K) ⇒ " +
			"        field_trace(K, rational_image(K), δ(i) * b(j)) = COND(i = j, complex_of_real(&1), &0))",
	},
		func(a *Argument, K *Expr[FieldOps[Complex]], b *Arrow[Nat, Complex], host, basis Fact) {
			extension := a.Have(
				"a host is a number field, finite of characteristic zero over its rational image",
				"number_field(K) ∧ "+
					"field_on(K) ∧ "+
					"characteristic_zero(field_ring(K)) ∧ "+
					"subfield(K, rational_image(K)) ∧ "+
					"finite_extension(K, rational_image(K), K.carrier)",
				By(host, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			basisSet := a.Have(
				"the basis vectors form a finite basis of the integers, indexed injectively",
				"finite({b(j):complex | j:num | j < nf_degree(K)}) ∧ "+
					"module_basis(restrict_ring(field_ring(K), integer_image(field_ring(K))), "+
					"    restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K))), "+
					"    {b(j):complex | j:num | j < nf_degree(K)}) ∧ "+
					"injective_on({j:num | j < nf_degree(K)}, b)",
				By(
					basis,
					At(
						ring_of_integers.IntegralBasisDef.Inst[Complex](),
						a.Term("field_ring(K)"),
						a.TermAs[Nat]("nf_degree(K)"),
						b),
					At(
						linear_independence.IndexedBasisImage.Inst(
							TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						a.Term("restrict_ring(field_ring(K), integer_image(field_ring(K)))"),
						a.Term("restrict_module(regular_module(field_ring(K)), ring_of_integers(field_ring(K)))"),
						a.TermAs[Nat]("nf_degree(K)"),
						b)),
			)
			fullLattice := a.Have(
				"the integers are a full lattice in the host",
				"full_integer_lattice(K, ring_of_integers(field_ring(K)))",
				By(extension, At(ring_of_integers.RingOfIntegersFreeRankN.Inst[Complex](), K)),
			)
			rationalBasis := a.Have(
				"a basis of a full lattice is a basis of the host over the rationals",
				"module_basis(restrict_ring(field_ring(K), rational_image(K)), "+
					"    regular_module(field_ring(K)), "+
					"    {b(j):complex | j:num | j < nf_degree(K)})",
				By(
					extension,
					basisSet,
					fullLattice,
					At(
						int_lattice.FullLatticeBasisRational.Inst[Complex](),
						K,
						a.TermAs[Set[Complex]]("ring_of_integers(field_ring(K))"),
						a.TermAs[Set[Complex]]("{b(j):complex | j:num | j < nf_degree(K)}"))),
			)
			rationalSubring := a.Have(
				"the rational image is a subring of the host",
				"subring(field_ring(K), rational_image(K))",
				By(
					extension,
					At(field.SubfieldSubring.Inst[Complex](), K, a.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			nondegenerate := a.Have(
				"in characteristic zero the trace pairing is nondegenerate",
				Statement{
					Binders: "∀x:complex.",
					Hypotheses: []string{
						"x ∈ K.carrier",
						"x ≠ K.zero",
					},
					Conclusion: "∃y:complex. y ∈ K.carrier ∧ field_trace(K, rational_image(K), K.mul(x, y)) ≠ K.zero",
				},
				By(
					extension,
					At(
						field_trace.CharZeroTraceNondegenerate.Inst[Complex](),
						K,
						a.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			reflexive := a.Have(
				"the rational image lies in itself",
				"rational_image(K) ⊆ rational_image(K)",
				By(set_order.SubsetRefl),
			)
			indexedQ := a.Have(
				"listed by b without repetition, the basis is an indexed rational basis of the host",
				"indexed_module_basis(restrict_ring(field_ring(K), rational_image(K)), "+
					"    regular_module(field_ring(K)), "+
					"    nf_degree(K), "+
					"    b)",
				By(rationalBasis, basisSet, linear_independence.IndexedModuleBasisDef),
			)
			fieldK := a.Have(
				"the host is a field",
				"field_on(K)",
				By(extension))
			Q := a.TermAs[Set[Complex]]("rational_image(K)")
			δ, dual := a.UnpackAs[Fun[Nat, Complex]](
				GroupPremises(
					extension,
					reflexive,
					rationalSubring,
					indexedQ,
					nondegenerate,
					trace_dual.TraceDualIndexedBasis.Read(fieldK).At(Q, Q, a.TermAs[Nat]("nf_degree(K)"), b)),
				"δ")
			parts := a.Conjuncts(
				dual,
				"each δ_j lies in the trace dual of the rational span of the basis",
				"Tr(b_i·δ_j) is 1 when i = j and 0 otherwise",
				"δ is a basis of that trace dual")
			inHost := a.Have(
				"each δ_i lies in the host",
				"∀i:num. i < nf_degree(K) ⇒ δ(i) ∈ K.carrier",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					below := c.Assume()
					c.Show(
						"the trace dual is a set of elements of the host",
						BySets(below, parts[0], trace_dual.TraceDualDef))
				}),
			)
			delta := a.Have(
				"δ_i pairs with b_j to the Kronecker delta",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < nf_degree(K) ∧ j < nf_degree(K)",
					},
					Conclusion: "field_trace(K, rational_image(K), δ(i) * b(j)) = COND(i = j, complex_of_real(&1), &0)",
				},
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					bounds := c.Assume()
					c.Show(
						"Tr(b_j·δ_i) is the delta, ℂ multiplies commutatively, and the host's operations are ℂ's",
						By(
							bounds,
							parts[1].At(j, i),
							c.Have(
								"δ_i·b_j = b_j·δ_i",
								"δ(i) * b(j) = b(j) * δ(i)",
								ByArith()),
							host,
							HostComplexOperations.At(K)))
				}),
			)
			a.Take(δ)
			a.Show(
				"δ is the trace-dual family",
				By(inHost, delta))
		}),
})}

func singleCoordinateBoundSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀s:set(A). ∀t:set(B). ∀f:(A → real). ∀g:(B → real).",
		Hypotheses: []string{
			"finite(s)",
			"finite(t)",
			"∀x:A. x ∈ s ⇒ &0 ≤ f(x)",
			"∀y:B. y ∈ t ⇒ &0 ≤ g(y)",
		},
		Conclusion: "∃C:real. &1 ≤ C ∧ (∀x:A. x ∈ s ⇒ f(x) ≤ C) ∧ (∀y:B. y ∈ t ⇒ g(y) ≤ C)",
	},
		func(
			a *Argument,
			s *Expr[Set[A]],
			t *Expr[Set[B]],
			f *Arrow[A, Real],
			g *Arrow[B, Real],
			given Fact,
		) {
			bound := a.TermAs[Real]("&1 + real_sum(s, f) + real_sum(t, g)")
			sums := a.Have(
				"both sums are nonnegative",
				"&0 ≤ real_sum(s, f) ∧ &0 ≤ real_sum(t, g)",
				By(given, At(real_sum.Nonneg.Inst[A](), s, f), At(real_sum.Nonneg.Inst[B](), t, g)))
			a.Take(bound)
			a.Show(
				"C = 1 + Σ f + Σ g is at least 1 and bounds every term",
				SplitConj(
					Case(
						"C ≥ 1 and C bounds f",
						SplitConj(
							Case(
								"C ≥ 1, the sums being nonnegative",
								ByArith(sums)),
							Case(
								"each f(x) is at most Σ f ≤ C",
								Derive(func(b *Argument) {
									x := b.FixAs[A]("x")
									inS := b.Assume()
									sumF := b.Have(
										"Σ f ≤ C",
										"real_sum(s, f) ≤ &1 + real_sum(s, f) + real_sum(t, g)",
										ByArith(sums))
									b.Show(
										"a nonnegative term is at most the sum",
										By(given, inS, sumF, At(real_sum.TermBound.Inst[A](), s, f, bound, x)))
								}),
							),
						),
					),
					Case(
						"each g(y) is at most Σ g ≤ C",
						Derive(func(b *Argument) {
							y := b.FixAs[B]("y")
							inT := b.Assume()
							sumG := b.Have(
								"Σ g ≤ C",
								"real_sum(t, g) ≤ &1 + real_sum(s, f) + real_sum(t, g)",
								ByArith(sums))
							b.Show(
								"a nonnegative term is at most the sum",
								By(given, inT, sumG, At(real_sum.TermBound.Inst[B](), t, g, bound, y)))
						}),
					),
				))
		})
}

func weightedTriangleBoundSection(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀s:set(A). ∀f:(A → complex). ∀g:(A → real). ∀r:real.",
		Hypotheses: []string{
			"finite(s)",
			"∀x:A. x ∈ s ⇒ |f(x)| ≤ r * g(x)",
		},
		Conclusion: "|module_sum(complex_add, &0, s, f)| ≤ r * sum(s, g)",
	},
		func(
			a *Argument,
			s *Expr[Set[A]],
			f *Arrow[A, Complex],
			g *Arrow[A, Real],
			r *Expr[Real],
			given Fact,
		) {
			finiteSum := a.Have(
				"the modulus of the sum is at most the sum of the bounds",
				"|module_sum(complex_add, &0, s, f)| ≤ Σ_{x∈s} r * g(x)",
				By(
					given,
					At(complex_abs.AbsSumDominated.Inst[A](), s, f, a.TermAs[Fun[A, Real]]("λx:A. r * g(x)"))))
			a.Show(
				"pull r out of the sum",
				By(finiteSum, At(real_sum.ScalarLeft.Inst[A](), r, g, s)))

		})
}

// CoordinateToEmbeddingBound — coordinates bounded by r bound each embedded
// value by r times the sum of the embedded basis sizes: expand in the basis and
// apply the triangle inequality.
var CoordinateToEmbeddingBound = coordinateToEmbeddingBoundThm{family.Add(registry.ProofEntry{
	Name: "CoordinateToEmbeddingBound",
	Key:  "prop_7492039bbc6a83ac",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀b:(num → complex). " +
			"∀x:complex. " +
			"∀u:(complex → complex). " +
			"∀r:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
			"u ∈ nf_embeddings(K)",
			"∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ r",
		},
		Conclusion: "|u(x)| ≤ r * Σ_{i<nf_degree(K)} |u(b(i))|",
	}, func(ctx *Script, headline string) *GoalStackNode {
		triangle := weightedTriangleBoundSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			x *Expr[Complex],
			u *Arrow[Complex, Complex],
			r *Expr[Real],
			given Fact,
		) {
			embeddingExpansion := a.Have(
				"The image has the basis expansion with embedded vectors",
				"u(x) = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j)))",
				By(given, EmbedBasisExpansion.At(K, b, x, u)),
			)
			finiteIndices := a.Have(
				"The basis index set is finite",
				"finite({j:num | j < nf_degree(K)})",
				By(At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("nf_degree(K)"))),
			)
			summandEstimate := a.Have(
				"The absolute value of an embedded summand is bounded by the coordinate bound times its weight",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "|complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))| ≤ r * |u(b(j))|",
				},
				Derive(func(a *Argument) {
					a.FixAs[Nat]("j")
					a.Assume()
					coordinateBound := a.Have(
						"the modulus is multiplicative and |z| of an integer z is its absolute value",
						"|complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))| = "+
							"|real_of_int(nf_coordinates(K, b, x, j))| * |u(b(j))|",

						By(
							At(
								complex_abs.AbsMul,
								a.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								a.TermAs[Complex]("u(b(j))")),
							At(complex_abs.AbsOfReal, a.TermAs[Real]("real_of_int(nf_coordinates(K, b, x, j))"))))
					a.Show(
						"and the coordinate is at most r",
						ByArith(given, coordinateBound, At(complex_abs.AbsNonneg, a.TermAs[Complex]("u(b(j))"))))
				}),
			)
			a.Show(
				"the triangle inequality over the finitely many summands",
				By(
					finiteIndices,
					embeddingExpansion,
					summandEstimate,
					At(
						ctx.AtTypeVars(triangle, TypeBinder.BindA[Nat]()),
						a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						a.TermAs[Fun[Nat, Complex]](
							"λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * u(b(j))"),
						a.TermAs[Fun[Nat, Real]]("λj:num. |u(b(j))|"),
						r),
				))

		})
	}),
})}

// CoordinateAsTrace — the i-th coordinate of an algebraic integer is the trace
// of its product with the i-th trace-dual element.
var CoordinateAsTrace = coordinateAsTraceThm{family.Add(registry.ProofEntry{
	Name: "CoordinateAsTrace",
	Key:  "prop_9bab9664f606e480",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x a:complex. ∀i:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_integers(K).carrier",
			"a ∈ K.carrier",
			"i < nf_degree(K)",
			"∀j:num. " +
				"    j < nf_degree(K) ⇒ " +
				"    field_trace(K, rational_image(K), a * b(j)) = COND(i = j, complex_of_real(&1), &0)",
		},
		Conclusion: "field_trace(K, rational_image(K), a * x) = &real_of_int(nf_coordinates(K, b, x, i))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			x, a *Expr[Complex],
			i *Expr[Nat],
			given Fact,
		) {
			rationalExtension := arg.Have(
				"The rational subfield makes the host a finite extension",
				"field_on(K) ∧ subfield(K, rational_image(K)) ∧ finite_extension(K, rational_image(K), K.carrier)",
				By(given, NfHostDef.At(K), HostRationalExtension.At(K)),
			)
			nativeFieldRing := arg.Have(
				"the field ring of the host computes as ℂ does",
				"field_ring(K).add = complex_add ∧ "+
					"field_ring(K).zero = complex_of_real(&0) ∧ "+
					"field_ring(K).mul = complex_mul ∧ "+
					"field_ring(K).carrier = K.carrier",
				By(given, FieldRingProjections.At(K)),
			)
			arg.Have(
				"rational_image(K) ⊆ K.carrier",
				"rational_image(K) ⊆ K.carrier",
				By(
					rationalExtension,
					At(field.SubfieldSubset.Inst[Complex](), K, arg.TermAs[Set[Complex]]("rational_image(K)"))),
			)
			regularModuleOperations := arg.Have(
				"The regular module uses the field ring operations",
				"regular_module(field_ring(K)).add = field_ring(K).add ∧ "+
					"regular_module(field_ring(K)).zero = field_ring(K).zero ∧ "+
					"regular_module(field_ring(K)).smul = field_ring(K).mul ∧ "+
					"regular_module(field_ring(K)).carrier = field_ring(K).carrier ∧ "+
					"regular_module(restrict_ring(field_ring(K), rational_image(K))).add = field_ring(K).add ∧ "+
					"regular_module(restrict_ring(field_ring(K), rational_image(K))).zero = field_ring(K).zero ∧ "+
					"regular_module(restrict_ring(field_ring(K), rational_image(K))).smul = field_ring(K).mul ∧ "+
					"restrict_ring(field_ring(K), rational_image(K)).carrier = rational_image(K)",
				Simp(
					Fwd(module_record.RestrictRingDef),
					Fwd(module_record.RegularModuleDef),
					Fwd(module_record.ModAddDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.ModZeroDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.ModSmulDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]())),
					Fwd(module_record.ModCarrierDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef),
					Fwd(module_record.RingMulDef),
					Fwd(module_record.RingCarrierDef)),
				Basic(),
			)
			tracePairing := arg.Have(
				"The trace of a product is a bilinear pairing over the rational scalars",
				"bilinear_pairing(restrict_ring(field_ring(K), rational_image(K)), "+
					"    regular_module(field_ring(K)), "+
					"    λy:complex. λz:complex. field_trace(K, rational_image(K), y * z))",
				By(
					rationalExtension,
					nativeFieldRing,
					At(
						field_trace.TracePairingBilinear.Inst[Complex](),
						K,
						arg.TermAs[Set[Complex]]("rational_image(K)")),
				),
			)
			dualVectorInModule := arg.Have(
				"The chosen dual vector lies in the regular module",
				"a ∈ regular_module(field_ring(K)).carrier",
				By(regularModuleOperations, nativeFieldRing, given),
			)
			linearTrace := arg.Have(
				"Pairing with the dual vector is a linear map",
				"module_homomorphism(restrict_ring(field_ring(K), rational_image(K)), "+
					"    regular_module(field_ring(K)), "+
					"    regular_module(restrict_ring(field_ring(K), rational_image(K))), "+
					"    λy:complex. field_trace(K, rational_image(K), a * y))",
				By(
					dualVectorInModule,
					tracePairing,
					At(
						linear_pairing.BilinearPairingDef.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
						arg.Term("restrict_ring(field_ring(K), rational_image(K))"),
						arg.Term("regular_module(field_ring(K))"),
						arg.TermAs[Op[Complex]]("λy:complex. λz:complex. field_trace(K, rational_image(K), y * z)")),
				),
			)
			integralExpansion := arg.Have(
				"Write x as its integral basis expansion",
				"x = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))",
				By(given, CoordinateExpansion.At(K, b, x)),
			)
			finiteIndices := arg.Have(
				"The set of active indices is finite",
				"finite({j:num | j < nf_degree(K)})",
				By(At(num_segment.FiniteBelowStrict, arg.TermAs[Nat]("nf_degree(K)"))),
			)
			formedSummands := arg.Have(
				"Each coefficient lies in the base and its vector lies in the regular module",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) ∈ " +
						"restrict_ring(field_ring(K), rational_image(K)).carrier ∧ " +
						"b(j) ∈ regular_module(field_ring(K)).carrier",
				},
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					basisIndex := arg.Assume()

					activeIndex := arg.Have(
						"The index belongs to the active basis range",
						"j < nf_degree(K)",
						BySets(basisIndex),
					)
					basisVectorInField := arg.Have(
						"The corresponding basis vector belongs to the field",
						"b(j) ∈ K.carrier",
						By(activeIndex, given, BasisInField.At(K, b, j)),
					)
					arg.Show(
						"an integer is a rational scalar, and b(j) a vector of the regular module",
						By(
							basisVectorInField,
							nativeFieldRing,
							regularModuleOperations,
							given,
							IntegerInRationalScalars.At(K, arg.TermAs[Int]("nf_coordinates(K, b, x, j)")),
						))
				}),
			)
			rationalModule := arg.Have(
				"The regular module has the rational scalars as coefficient ring",
				"module_on(restrict_ring(field_ring(K), rational_image(K)), regular_module(field_ring(K)))",
				By(
					rationalExtension,
					given,
					NfHostDef.At(K),
					At(number_field.NumberFieldScalars.Inst[Complex](), K)),
			)
			summandsInModule := arg.Have(
				"The products in the expansion belong to the regular module",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j) ∈ " +
						"regular_module(field_ring(K)).carrier",
				},
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					basisIndex := arg.Assume()
					arg.Show(
						"a scalar multiple of a vector is a vector",
						By(
							Normalized,
							basisIndex,
							formedSummands.At(j),
							rationalModule,
							regularModuleOperations,
							nativeFieldRing,
							At(
								module.SmulIn.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								arg.Term("restrict_ring(field_ring(K), rational_image(K))"),
								arg.Term("regular_module(field_ring(K))"),
								arg.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								arg.TermAs[Complex]("b(j)"))))
				}),
			)
			traceOfBasisExpansion := arg.Have(
				"Linearity makes the trace a sum of the traced basis terms",
				"field_trace(K, rational_image(K), a * x) = "+
					"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. "+
					"        field_trace(K, "+
					"            rational_image(K), "+
					"            a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))))",
				By(
					integralExpansion,
					regularModuleOperations,
					nativeFieldRing,
					finiteIndices,
					linearTrace,
					summandsInModule,
					At(
						module_homomorphism.HomSum.Inst(
							TypeBinder.BindA[Complex](),
							TypeBinder.BindB[Complex](),
							TypeBinder.BindC[Complex](),
							TypeBinder.BindD[Nat]()),
						arg.Term("restrict_ring(field_ring(K), rational_image(K))"),
						arg.Term("regular_module(field_ring(K))"),
						arg.Term("regular_module(restrict_ring(field_ring(K), rational_image(K)))"),
						arg.TermAs[Fun[Complex, Complex]]("λy:complex. field_trace(K, rational_image(K), a * y)"),
						arg.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						arg.TermAs[Fun[Nat, Complex]](
							"λj:num. complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)")),
				),
			)
			traceOfSummands := arg.Have(
				"Take the rational coefficient out of each trace term",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
					},
					Conclusion: "field_trace(K, " +
						"    rational_image(K), " +
						"    a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))) = " +
						"&real_of_int(nf_coordinates(K, b, x, j)) * COND(i = j, complex_of_real(&1), &0)",
				},
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					basisIndex := arg.Assume()

					activeTraceIndex := arg.Have(
						"j < d",
						"j < nf_degree(K)",
						BySets(basisIndex),
					)
					dualTrace := arg.Have(
						"The trace against the dual vector is the Kronecker delta",
						"field_trace(K, rational_image(K), a * b(j)) = COND(i = j, complex_of_real(&1), &0)",
						By(given, activeTraceIndex),
					)
					arg.Show(
						"the trace is linear: the coordinate times δ_ij",
						By(
							basisIndex,
							formedSummands.At(j),
							linearTrace,
							regularModuleOperations,
							nativeFieldRing,
							dualTrace,
							At(
								module_homomorphism.HomSmul.Inst(
									TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex](), TypeBinder.BindC[Complex]()),
								arg.Term("restrict_ring(field_ring(K), rational_image(K))"),
								arg.Term("regular_module(field_ring(K))"),
								arg.Term("regular_module(restrict_ring(field_ring(K), rational_image(K)))"),
								arg.TermAs[Fun[Complex, Complex]]("λy:complex. field_trace(K, rational_image(K), a * y)"),
								arg.TermAs[Complex]("complex_of_real(real_of_int(nf_coordinates(K, b, x, j)))"),
								arg.TermAs[Complex]("b(j)")),
						))
				}),
			)
			selectedIndex := arg.Have(
				"The chosen dual index belongs to the active index set",
				"i ∈ {j:num | j < nf_degree(K)}",
				BySets(given),
			)
			complexRingAddition := arg.Have(
				"The complex ring has the ambient additive structure",
				"complex_ring.carrier = 𝕌 ∧ "+
					"complex_ring.add = complex_add ∧ "+
					"complex_ring.zero = complex_of_real(&0)",
				Simp(
					Fwd(complex_field.ComplexRingDef),
					Fwd(module_record.RingCarrierDef),
					Fwd(module_record.RingAddDef),
					Fwd(module_record.RingZeroDef)),
				Basic(),
			)
			additiveMonoid := arg.Have(
				"Complex addition and zero form a commutative monoid",
				"comm_monoid_on(𝕌, complex_add, &0)",
				By(
					complexRingAddition,
					complex_field.CommRingOn,
					At(comm_ring.AddMonoidOn.Inst[Complex](), arg.Term("complex_ring")),
				),
			)
			offDiagonalZero := arg.Have(
				"Every trace term at a different index vanishes",
				Statement{
					Binders: "∀j:num.",
					Hypotheses: []string{
						"j ∈ {j:num | j < nf_degree(K)}",
						"j ≠ i",
					},
					Conclusion: "field_trace(K, " +
						"    rational_image(K), " +
						"    a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j))) = " +
						"complex_of_real(&0)",
				},
				Derive(func(arg *Argument) {
					j := arg.FixAs[Nat]("j")
					offDiagonalIndex := arg.Assume()
					arg.Show(
						"the Kronecker delta is zero off the diagonal",
						ByArith(offDiagonalIndex, traceOfSummands.At(j)))
				}),
			)
			diagonalCoordinate := arg.Have(
				"The trace term at the chosen index equals its coordinate",
				"field_trace(K, "+
					"    rational_image(K), "+
					"    a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, i))) * b(i))) = "+
					"complex_of_real(real_of_int(nf_coordinates(K, b, x, i)))",
				ByArith(selectedIndex, traceOfSummands.At(i)),
			)
			singleSurvivor := arg.Have(
				"The finite trace sum is the one surviving term",
				"module_sum(complex_add, "+
					"    &0, "+
					"    {j:num | j < nf_degree(K)}, "+
					"    λj:num. "+
					"        field_trace(K, "+
					"            rational_image(K), "+
					"            a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)))) = "+
					"field_trace(K, "+
					"    rational_image(K), "+
					"    a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, i))) * b(i)))",
				By(
					finiteIndices,
					selectedIndex,
					additiveMonoid,
					offDiagonalZero,
					At(
						finite_sum.ModuleSumAtOneIndex.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindD[Nat]()),
						arg.TermAs[Set[Complex]]("𝕌"),
						arg.TermAs[Op[Complex]]("complex_add"),
						arg.TermAs[Complex]("complex_of_real(&0)"),
						arg.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						i,
						arg.TermAs[Fun[Nat, Complex]](
							"λj:num. "+
								"    field_trace(K, "+
								"        rational_image(K), "+
								"        a * (complex_of_real(real_of_int(nf_coordinates(K, b, x, j))) * b(j)))")),
					set_basic.InUniv),
			)
			arg.Show(
				"so the trace of a·x is the i-th coordinate",
				By(singleSurvivor, traceOfBasisExpansion, diagonalCoordinate))

		})
	}),
})}

// EmbeddingToCoordinateBound — on the embedding box of radius r the i-th
// coordinate is bounded by r times the sum of the embedded sizes of the i-th
// dual element: write the coordinate as a trace, the trace as the sum of
// embedded values.
var EmbeddingToCoordinateBound = embeddingToCoordinateBoundThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingToCoordinateBound",
	Key:  "prop_8174e992c6d286d7",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex). ∀x a:complex. ∀i:num. ∀r:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
			"x ∈ nf_box(K, r)",
			"a ∈ K.carrier",
			"i < nf_degree(K)",
			"∀j:num. " +
				"    j < nf_degree(K) ⇒ " +
				"    field_trace(K, rational_image(K), a * b(j)) = COND(i = j, complex_of_real(&1), &0)",
		},
		Conclusion: "|real_of_int(nf_coordinates(K, b, x, i))| ≤ r * Σ_{u∈nf_embeddings(K)} |u(a)|",
	}, func(ctx *Script, headline string) *GoalStackNode {
		weightedTriangleBound := weightedTriangleBoundSection(ctx)
		return ctx.Theorem(headline, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			x, a *Expr[Complex],
			i *Expr[Nat],
			r *Expr[Real],
			given Fact,
		) {
			boxMembership := arg.Have(
				"x is an integer with every embedded value at most r",
				"x ∈ nf_integers(K).carrier ∧ (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(x)| ≤ r)",
				BySets(given, NfBoxDef.At(K, r)),
			)
			elementInField := arg.Have(
				"x lies in K",
				"x ∈ K.carrier",
				BySets(given, boxMembership, FieldRingProjections.At(K)),
			)
			nativeProduct := arg.Have(
				"the field ring of K multiplies as ℂ does",
				"field_ring(K).carrier = K.carrier ∧ field_ring(K).mul = complex_mul",
				By(given, FieldRingProjections.At(K)),
			)
			productInField := arg.Have(
				"a · x lies in K",
				"a * x ∈ K.carrier",
				By(
					Normalized,
					given,
					elementInField,
					nativeProduct,
					NfHostDef.At(K),
					HostRationalExtension.At(K),
					At(field.RingOn.Inst[Complex](), K),
					At(comm_ring.MulIn.Inst[Complex](), arg.Term("field_ring(K)"), a, x)),
			)
			traceIsCoordinate := arg.Have(
				"the i-th coordinate of x is the trace of a · x",
				"field_trace(K, rational_image(K), a * x) = "+
					"complex_of_real(real_of_int(nf_coordinates(K, b, x, i)))",
				By(given, boxMembership, CoordinateAsTrace.At(K, b, x, a, i)),
			)
			traceIsEmbeddingSum := arg.Have(
				"the trace is the sum of the embedded values",
				"field_trace(K, rational_image(K), a * x) = "+
					"module_sum(complex_add, &0, nf_embeddings(K), λu:(complex → complex). u(a * x))",
				By(given, productInField, TraceEmbeddingSum.At(K, arg.TermAs[Complex]("a * x"))),
			)
			finiteEmbeddings := arg.Have(
				"there are finitely many embeddings",
				"finite(nf_embeddings(K))",
				By(given, EmbeddingCount.At(K)),
			)
			nativeComplexProduct := arg.Have(
				"the ring ℂ multiplies as ℂ does",
				"complex_ring.mul = complex_mul",
				Simp(Fwd(complex_field.ComplexRingDef), Fwd(module_record.RingMulDef)),
				Basic(),
			)
			embeddingTermBound := arg.Have(
				"each |u(a · x)| is at most r · |u(a)|",
				"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(a * x)| ≤ r * |u(a)|",
				Derive(func(arg *Argument) {
					u := arg.FixAs[Fun[Complex, Complex]]("u")
					embeddingFamily := arg.Assume()
					embeddingMap := arg.Have(
						"u is a ring homomorphism",
						"ring_homomorphism(field_ring(K), complex_ring, u)",
						By(given, embeddingFamily, EmbeddingsFixIntegers.At(K, u)),
					)
					embeddingProduct := arg.Have(
						"u(a · x) = u(a) · u(x)",
						"u(a * x) = u(a) * u(x)",
						By(
							Normalized,
							given,
							elementInField,
							nativeProduct,
							embeddingMap,
							nativeComplexProduct,
							At(
								ring_homomorphism.MapMul.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Complex]()),
								arg.Term("field_ring(K)"),
								arg.Term("complex_ring"),
								u,
								a,
								x)),
					)
					absoluteProduct := arg.Have(
						"|u(a · x)| = |u(a)| · |u(x)|",
						"|u(a * x)| = |u(a)| * |u(x)|",
						By(
							Normalized,
							embeddingProduct,
							At(complex_abs.AbsMul, arg.TermAs[Complex]("u(a)"), arg.TermAs[Complex]("u(x)"))),
					)
					arg.Show(
						"with |u(x)| ≤ r",
						ByArith(
							embeddingFamily,
							boxMembership,
							absoluteProduct,
							At(complex_abs.AbsNonneg, arg.TermAs[Complex]("u(a)"))))
				}),
			)
			arg.Show(
				"the triangle inequality over the embeddings",
				By(
					finiteEmbeddings,
					embeddingTermBound,
					traceIsCoordinate,
					traceIsEmbeddingSum,
					At(
						ctx.AtTypeVars(weightedTriangleBound, TypeBinder.BindA[Fun[Complex, Complex]]()),
						arg.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)"),
						arg.TermAs[Fun[Fun[Complex, Complex], Complex]]("λu:(complex → complex). u(a * x)"),
						arg.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). |u(a)|"),
						r),
					At(complex_abs.AbsOfReal, arg.TermAs[Real]("real_of_int(nf_coordinates(K, b, x, i))")),
				))

		})
	}),
})}

// CoordinateBox — one constant C ≥ 1 serves both directions: an element of the
// embedding box of radius r ≥ 0 has coordinates at most C·r, an algebraic
// integer with coordinates at most r lies in the box of radius C·r, and the box
// of radius r has at most (2n+1)^d points when C·r < n+1. C bounds the sizes of
// the embedded basis vectors and of the embedded trace-dual vectors.
var CoordinateBox = coordinateBoxThm{family.Add(registry.ProofEntry{
	Name: "CoordinateBox",
	Key:  "prop_5afd76358d597efb",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀b:(num → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"integral_basis(field_ring(K), nf_degree(K), b)",
		},
		Conclusion: "∃C:real. " +
			"    &1 ≤ C ∧ " +
			"    (∀r:real. " +
			"        &0 ≤ r ⇒ " +
			"        finite(nf_box(K, r)) ∧ " +
			"        (∀n:num. C * r < &suc(n) ⇒ card(nf_box(K, r)) ≤ (2 * n + 1) ^ nf_degree(K)) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_box(K, r) ⇒ ∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ C * r) ∧ " +
			"        (∀x:complex. " +
			"            x ∈ nf_integers(K).carrier ∧ " +
			"            (∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ r) ⇒ " +
			"            x ∈ nf_box(K, C * r)))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		commonBoundOfTwoFamilies := singleCoordinateBoundSection(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			b *Arrow[Nat, Complex],
			given Fact,
		) {
			_, dualBasis := a.Obtain(
				"the integral basis has a trace-dual family δ",
				"∃δ:(num → complex). "+
					"    (∀i:num. i < nf_degree(K) ⇒ δ(i) ∈ K.carrier) ∧ "+
					"    (∀i j:num. "+
					"        i < nf_degree(K) ∧ j < nf_degree(K) ⇒ "+
					"        field_trace(K, rational_image(K), δ(i) * b(j)) = COND(i = j, complex_of_real(&1), &0))",
				Cite(IntegralBasisTraceDual),
				Named("δ"),
			)
			finiteIndices := a.Have(
				"there are finitely many embeddings and basis indices",
				"finite(nf_embeddings(K)) ∧ finite({j:num | j < nf_degree(K)})",
				By(given, EmbeddingCount.At(K), At(num_segment.FiniteBelowStrict, a.TermAs[Nat]("nf_degree(K)"))),
			)
			basisSizes := a.Have(
				"the size Σⱼ|u(bⱼ)| of the embedded basis is nonnegative",
				"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ &0 ≤ Σ_{j<nf_degree(K)} |u(b(j))|",
				By(real_sum.Nonneg, complex_abs.AbsNonneg),
			)
			dualSizes := a.Have(
				"the size Σᵤ|u(δᵢ)| of an embedded dual vector is nonnegative",
				"∀i:num. i ∈ {j:num | j < nf_degree(K)} ⇒ &0 ≤ Σ_{u∈nf_embeddings(K)} |u(δ(i))|",
				By(real_sum.Nonneg, complex_abs.AbsNonneg),
			)
			C, commonBound := a.ObtainAs[Real](
				"finitely many nonnegative sizes have a common bound C ≥ 1",
				"∃C:real. "+
					"    &1 ≤ C ∧ "+
					"    (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ Σ_{j<nf_degree(K)} |u(b(j))| ≤ C) ∧ "+
					"    (∀i:num. i ∈ {j:num | j < nf_degree(K)} ⇒ Σ_{u∈nf_embeddings(K)} |u(δ(i))| ≤ C)",
				By(
					finiteIndices,
					basisSizes,
					dualSizes,
					At(
						ctx.AtTypeVars(
							commonBoundOfTwoFamilies, TypeBinder.BindA[Fun[Complex, Complex]](), TypeBinder.BindB[Nat]()),
						a.TermAs[Set[Fun[Complex, Complex]]]("nf_embeddings(K)"),
						a.TermAs[Set[Nat]]("{j:num | j < nf_degree(K)}"),
						a.TermAs[Fun[Fun[Complex, Complex], Real]]("λu:(complex → complex). Σ_{j<nf_degree(K)} |u(b(j))|"),
						a.TermAs[Fun[Nat, Real]]("λi:num. Σ_{u∈nf_embeddings(K)} |u(δ(i))|"))),
				Named("C"),
			)
			a.Show(
				"C is the constant",
				Witness(C),
				SplitConj(
					Case(
						"C is at least one",
						By(commonBound)),
					Case(
						"at a radius r ≥ 0 the box is counted and the two bounds hold",
						Derive(func(d *Argument) {
							r := d.FixAs[Real]("r")
							nonnegative := d.Assume()
							boxToCoordinates := d.Have(
								"an element of the box of radius r has coordinates at most C·r",
								"∀x:complex. x ∈ nf_box(K, r) ⇒ ∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ C * r",
								Derive(func(e *Argument) {
									x := e.FixAs[Complex]("x")
									inBox := e.Assume()
									i := e.FixAs[Nat]("i")
									e.Show(
										"a coordinate is a trace below the degree and zero past it",
										ByCaseStep(e.TermAs[Bool]("i < nf_degree(K)"),
											Case(
												"below the degree the coordinate is bounded through the dual vector δᵢ",
												Given(func(o *Argument, below Fact) {
													index := o.Have(
														"i is a basis index",
														"i ∈ {j:num | j < nf_degree(K)}",
														BySets(below),
													)
													dualSize := o.Have(
														"C bounds the size of δᵢ",
														"Σ_{u∈nf_embeddings(K)} |u(δ(i))| ≤ C",
														By(index, commonBound),
													)
													dual := o.Have(
														"δᵢ lies in the host and is trace-dual to the basis at i",
														"δ(i) ∈ K.carrier ∧ "+
															"(∀j:num. "+
															"    j < nf_degree(K) ⇒ "+
															"    field_trace(K, rational_image(K), δ(i) * b(j)) = COND(i = j, complex_of_real(&1), &0))",
														By(below, dualBasis),
													)
													estimate := o.Have(
														"the coordinate is at most r times the size of δᵢ",
														"|real_of_int(nf_coordinates(K, b, x, i))| ≤ r * Σ_{u∈nf_embeddings(K)} |u(δ(i))|",
														By(
															given,
															inBox,
															below,
															dual,
															EmbeddingToCoordinateBound.At(K, b, x, o.TermAs[Complex]("δ(i)"), i, r)),
													)
													o.Show(
														"so at most C·r",
														ByArith(nonnegative, estimate, dualSize))
												}),
											),
											Case(
												"past the degree the coordinate is zero",
												Given(func(o *Argument, past Fact) {
													integral := o.Have(
														"an element of the box is an algebraic integer",
														"x ∈ nf_integers(K).carrier",
														BySets(inBox, NfBoxDef.At(K, r)),
													)
													atOrAbove := o.Have(
														"i is at least the degree",
														"nf_degree(K) ≤ i",
														ByArith(past),
													)
													zero := o.Have(
														"coordinates vanish past the degree",
														"nf_coordinates(K, b, x, i) = 0",
														By(atOrAbove, integral, given, CoordinateExpansion.At(K, b, x)),
													)
													o.Show(
														"and 0 ≤ C·r",
														ByArith(
															nonnegative,
															commonBound,
															zero,
															At(real_int.OfNumBridge, o.TermAs[Nat]("0")),
															At(real_sgn_abs.AbsOfNum, o.TermAs[Nat]("0"))))
												}),
											),
										))
								}),
							)
							coordinatesToBox := d.Have(
								"an algebraic integer with coordinates at most r lies in the box of radius C·r",
								Statement{
									Binders: "∀x:complex.",
									Hypotheses: []string{
										"x ∈ nf_integers(K).carrier",
										"∀i:num. |real_of_int(nf_coordinates(K, b, x, i))| ≤ r",
									},
									Conclusion: "x ∈ nf_box(K, C * r)",
								},
								Derive(func(e *Argument) {
									x := e.FixAs[Complex]("x")
									small := e.Assume()
									embedded := e.Have(
										"every embedding sends x to size at most C·r",
										"∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(x)| ≤ C * r",
										Derive(func(o *Argument) {
											u := o.FixAs[Fun[Complex, Complex]]("u")
											embedding := o.Assume()
											estimate := o.Have(
												"|u(x)| is at most r times the size of the embedded basis",
												"|u(x)| ≤ r * Σ_{j<nf_degree(K)} |u(b(j))|",
												By(given, small, embedding, CoordinateToEmbeddingBound.At(K, b, x, u, r)),
											)
											basisSize := o.Have(
												"C bounds the size of the embedded basis",
												"Σ_{j<nf_degree(K)} |u(b(j))| ≤ C",
												By(embedding, commonBound),
											)
											o.Show(
												"so at most C·r",
												ByArith(nonnegative, estimate, basisSize))
										}))
									e.Show(
										"which is the box of radius C·r",
										BySets(small, embedded, NfBoxDef.At(K, e.TermAs[Real]("C * r"))))
								}),
							)
							d.Show(
								"the coordinate bound on the box counts it",
								By(given, boxToCoordinates, coordinatesToBox, BoxCountFromCoordinates.At(K, b, r, C)))
						}),
					),
				))
		})
	}),
})}
