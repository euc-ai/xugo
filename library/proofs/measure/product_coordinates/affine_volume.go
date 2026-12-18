package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/measure/measure_space"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/measurable_space"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/sigma_algebra"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// BoxBorel — a half-open box of ℝⁿ is a Borel set: the Borel sets of ℝⁿ are
// the σ-algebra the half-open boxes generate, which contains every box.
var BoxBorel = boxBorelThm{family.Add(registry.ProofEntry{
	Name: "BoxBorel",
	Key:  "prop_4e2e18df5a8f43e0",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀a b:(num → real).",
		Conclusion: "euclidean_box⟨n⟩(a, b) ∈ borel_sets(euclidean_topology(n))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "boxes", Text: "{s:set(num → real) | ∃c d:(num → real). s = euclidean_box⟨n⟩(c, d)}"},
		},
	}, func(arg *Argument, n *Expr[Nat], a, b *Arrow[Nat, Real]) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		boxes := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«boxes»")
		generated := arg.Conjuncts(
			GroupPremises(
				arg.Have(
					"every box lies in ℝⁿ",
					"«boxes» ⊆ {s:set(num → real) | s ⊆ «space»}",
					Simp(Fwd(euclidean_topology.BoxDef)),
					SetTac()),
				sigma_algebra.GeneratedSigmaAlgebra.At(space, boxes)),
			"the boxes generate a σ-algebra on ℝⁿ",
			"which contains them")
		arg.Have(
			"so it lies in the σ-algebra the boxes generate",
			"euclidean_box⟨n⟩(a, b) ∈ generated_sigma(«space», «boxes»)",
			By(
				generated[1],
				arg.Have(
					"this box is one of the boxes",
					"euclidean_box⟨n⟩(a, b) ∈ «boxes»",
					By(set_basic.ComprehensionSpecDef)),
				set_basic.SubsetDef.At(
					boxes, arg.TermAs[Set[Set[Fun[Nat, Real]]]]("generated_sigma(«space», «boxes»)"))))
		arg.Show(
			"which is the σ-algebra of the Borel sets",
			Cite(BorelBoxes))
	}),
})}

// CubeTruncation — a measure of a Borel set of ℝⁿ that exceeds z is already
// exceeded by the part of the set in some cube [−N, N)ⁿ. The parts of E in
// the cubes are Borel, increase with N and exhaust E, so their measures
// increase to the measure of E, and a supremum above z has a member above z.
var CubeTruncation = cubeTruncationThm{family.Add(registry.ProofEntry{
	Name: "CubeTruncation",
	Key:  "prop_6c1cabe76e9b27a5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀E:set(num → real). ∀z:extended_nonneg_real.",
		Hypotheses: []string{
			"E ∈ borel_sets(euclidean_topology(n))",
			"z < product_lebesgue(n, E)",
		},
		Conclusion: "∃N:num. z < product_lebesgue(n, E ∩ «cube»(N))",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "cube", Text: "λN:num. euclidean_box⟨n⟩(λi:num. -&N, λi:num. &N)"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		E *Expr[Set[Fun[Nat, Real]]],
		z *Expr[extended_nonneg_real.ExtendedNonnegReal],
		borelE, below Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		lebesgue := arg.Term("product_lebesgue(n)")
		measure := ProductLebesgueMeasureOn.At(n)
		sigma := At(measure_space.MeasureSigmaAlgebra.Inst[Fun[Nat, Real]](), space, borel, lebesgue)
		borelPieces := arg.Have(
			"the parts of E in the cubes are Borel",
			"∀N:num. E ∩ «cube»(N) ∈ «borel»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("N")
				b.Show(
					"a cube is a box",
					By(
						borelE,
						measure,
						sigma,
						At(
							BoxBorel,
							n,
							b.TermAs[Fun[Nat, Real]]("λi:num. -&N"),
							b.TermAs[Fun[Nat, Real]]("λi:num. &N")),
						At(sigma_algebra.SigmaFiniteOperations.Inst[Fun[Nat, Real]](), space, borel)))
			}))
		growing := arg.Have(
			"and increase with the cubes",
			"∀N:num. E ∩ «cube»(N) ⊆ E ∩ «cube»(N + 1)",
			BySets(At(CubesExhaust, n)))
		exhaust := arg.Have(
			"they exhaust E, a subset of ℝⁿ that the cubes exhaust",
			"⋃image(λN:num. E ∩ «cube»(N), 𝕌) = E",
			BySets(
				arg.Have(
					"a Borel set lies in ℝⁿ",
					"E ⊆ «space»",
					BySets(
						borelE,
						measure,
						sigma,
						At(sigma_algebra.SigmaAlgebraOnDef.Inst[Fun[Nat, Real]](), space, borel))),
				At(CubesExhaust, n)))
		_, approach := arg.ObtainAs[extended_nonneg_real.ExtendedNonnegReal](
			"so their measures increase to the measure of E, and one of them exceeds z",
			"∃y:extended_nonneg_real. y ∈ image(λN:num. product_lebesgue(n, E ∩ «cube»(N)), 𝕌) ∧ z < y",
			By(
				borelPieces,
				growing,
				exhaust,
				below,
				measure,
				At(
					measure_space.MeasureContinuousIncreasing.Inst[Fun[Nat, Real]](),
					space,
					borel,
					lebesgue,
					arg.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("λN:num. E ∩ «cube»(N)")),
				extended_nonneg_real.SupApprox.At(
					arg.TermAs[Set[extended_nonneg_real.ExtendedNonnegReal]](
						"image(λN:num. product_lebesgue(n, E ∩ «cube»(N)), 𝕌)"),
					z)))
		arg.Show(
			"that measure is the measure of the part of E in some cube",
			By(approach, set_basic.InImage))
	}),
})}

// TranslateVolume — a translate of a Borel set of ℝⁿ is a Borel set of the
// same measure: the points x with x + a in E are the preimage of E under the
// affine map with the identity matrix, whose determinant is 1.
var TranslateVolume = translateVolumeThm{family.Add(registry.ProofEntry{
	Name: "TranslateVolume",
	Key:  "prop_41552fa8acb359b5",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀a:(num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"vec⟨n⟩(real_of_num(0), a)",
			"E ∈ «borel»",
		},
		Conclusion: "«shifted» ∈ «borel» ∧ product_lebesgue(n, «shifted») = product_lebesgue(n, E)",
		Abbrev: Abbrev{
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "shifted", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x) ∧ vec_add(real_add, x, a) ∈ E}"},
			{Name: "preimage", Text: "{x:num → real | " +
				"    vec⟨n⟩(real_of_num(0), x) ∧ " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, matrix_identity(real_ring, n), x), a) ∈ " +
				"    E}"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		a *Arrow[Nat, Real],
		E *Expr[Set[Fun[Nat, Real]]],
		vector, borelE Fact,
	) {
		identity := arg.Have(
			"the identity matrix is a real matrix of determinant 1",
			"matrix_over(real_ring, n, matrix_identity(real_ring, n)) ∧ "+
				"determinant(real_ring, n, matrix_identity(real_ring, n)) = &1",
			By(
				matrix.MatrixIdentityOver.Read(real_ring.CommRingOn).At(n),
				determinant.DeterminantIdentity.Read(real_ring.CommRingOn).At(n)))
		preimage := arg.Have(
			"the identity moves no vector, so the translate is the preimage under x ↦ Ix + a",
			"«preimage» = «shifted»",
			BySets(matrix.MatrixActIdentity.Read(real_ring.CommRing)))
		volume := arg.Have(
			"the preimage is Borel, and |det I| times its measure is the measure of E",
			"«preimage» ∈ «borel» ∧ "+
				"extended_of_real(|determinant(real_ring, n, matrix_identity(real_ring, n))|) * "+
				"product_lebesgue(n, «preimage») = "+
				"product_lebesgue(n, E)",
			ByArith(
				vector,
				borelE,
				identity,
				At(
					AffinePreimageVolume, n, arg.TermAs[Fun2[Nat, Nat, Real]]("matrix_identity(real_ring, n)"), a, E)))
		shifted := arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("product_lebesgue(n, «shifted»)")
		arg.Show(
			"|det I| is 1",
			preimage.Rw(),
			ByArith(
				volume,
				identity,
				extended_nonneg_real.MulComm.At(
					arg.TermAs[extended_nonneg_real.ExtendedNonnegReal]("extended_of_real(&1)"),
					shifted),
				extended_nonneg_real.MulOne.At(shifted)))
	}),
})}

// AffinePreimageVolume — an invertible affine map x ↦ Mx + a of ℝⁿ pulls a
// Borel set E back to a Borel set P, and |det M| times the measure of P is the
// measure of E. P is the preimage of E under the map, which is Borel
// measurable and weights the preimage of every Borel set by |det M|
// (AffinePreimageMeasure).
var AffinePreimageVolume = affinePreimageVolumeThm{family.Add(registry.ProofEntry{
	Name: "AffinePreimageVolume",
	Key:  "prop_11cc5f3b0688c293",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀M:(num → num → real). ∀a:(num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"matrix_over(real_ring, n, M)",
			"determinant(real_ring, n, M) ≠ &0",
			"vec⟨n⟩(real_of_num(0), a)",
			"E ∈ «borel»",
		},
		Conclusion: "«P» ∈ «borel» ∧ " +
			"extended_of_real(|determinant(real_ring, n, M)|) * product_lebesgue(n, «P») = " +
			"product_lebesgue(n, E)",
		Abbrev: Abbrev{
			{Name: "space", Text: "{x:num → real | vec⟨n⟩(real_of_num(0), x)}"},
			{Name: "borel", Text: "borel_sets(euclidean_topology(n))"},
			{Name: "affine", Text: "λx:num → real. " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a)"},
			{Name: "P", Text: "{x:num → real | " +
				"    vec⟨n⟩(real_of_num(0), x) ∧ " +
				"    vec_add(real_add, matrix_act⟨n⟩(real_add, real_mul, M, x), a) ∈ E}"},
		},
	}, func(
		arg *Argument,
		n *Expr[Nat],
		M *Arrow2[Nat, Nat, Real],
		a *Vec[Real, DimN],
		E *Expr[Set[Fun[Nat, Real]]],
		matrix, nonsingular, vector, borelE Fact,
	) {
		space := arg.TermAs[Set[Fun[Nat, Real]]]("«space»")
		borel := arg.TermAs[Set[Set[Fun[Nat, Real]]]]("«borel»")
		affine := arg.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("«affine»")
		measure := arg.Conjuncts(
			GroupPremises(matrix, nonsingular, AffinePreimageMeasure.At(M, proof.Inhabit(a, vector))),
			"the affine map is Borel measurable",
			"and |det M| times the measure of the preimage of a Borel set is the measure of the set")
		preimage := arg.Have(
			"P is the preimage of E under the affine map",
			"«P» = preimage_on(«space», «affine», E)",
			BySets())
		arg.Show(
			"so both claims are about the preimage of E under the map",
			preimage.Rw(),
			SplitConj(
				Case(
					"a measurable map pulls the Borel set E back to a Borel set",
					By(borelE, measure[0], measurable_space.MeasurableMapDef.At(space, borel, space, borel, affine))),
				Case(
					"and |det M| times the measure of that preimage is the measure of E",
					By(borelE, measure[1]))))
	}),
})}
