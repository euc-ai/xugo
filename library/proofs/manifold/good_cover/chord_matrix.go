package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// MatrixKernelDeterminantNonzero — a real square matrix with trivial kernel
// has nonzero determinant. Its image has full dimension, so the coordinate
// action is onto and admits a right inverse.
var MatrixKernelDeterminantNonzero = matrixKernelDeterminantNonzeroThm{family.Add(registry.ProofEntry{
	Name: "MatrixKernelDeterminantNonzero",
	Key:  "prop_286a54962b459545",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀P:(num → num → real).",
		Hypotheses: []string{
			"matrix⟨n, n⟩(P)",
			"∀v:(num → real). vec⟨n⟩(v) ∧ matrix_act⟨n⟩(P, v) = «zero vector» ⇒ v = «zero vector»",
		},
		Conclusion: "determinant(real_ring, n, P) ≠ &0",
		Abbrev: Abbrev{
			{Name: "zero vector", Text: "λi:num. &0"},
			{Name: "indices", Text: "{i:num | i < n}"},
			{Name: "space", Text: "free_module_record(real_ring, «indices»)"},
			{Name: "column map", Text: "λw:(num → real). λr:num. " +
				"    module_sum(real_ring.add, real_ring.zero, «indices», λk:num. P(r, k) * w(k))"},
			{Name: "image", Text: "image(«column map», «space».carrier)"},
		},
	}, func(a *Argument, n *Expr[Nat], P *Mat[Real, DimN, DimN], square, trivialKernel Fact) {
		R := a.TermAs[module_record.RingOps[Real]]("real_ring")
		indices := a.TermAs[Set[Nat]]("«indices»")
		space := a.TermAs[module_record.ModuleOps[Real, Fun[Nat, Real]]]("«space»")
		carrier := a.TermAs[Set[Fun[Nat, Real]]]("«space».carrier")
		columnMap := a.TermAs[Fun[Fun[Nat, Real], Fun[Nat, Real]]]("«column map»")
		image := a.TermAs[Set[Fun[Nat, Real]]]("«image»")
		inv := a.TermAs[Fun[Real, Real]]("real_field_ops.inv")

		reals := a.Have(
			"all real numbers lie in the scalar ring",
			"real_ring.carrier = 𝕌",
			Simp(Fwd(real_ring.RealRingDef), Fwd(module_record.RingCarrierDef)),
			Refl())
		matrixOver := a.Have(
			"every entry of a real matrix lies in the scalar ring",
			"∀Q:(num → num → real). matrix⟨n, n⟩(Q) ⇒ matrix_over(real_ring, n, Q)",
			Derive(func(b *Argument) {
				Q := b.MatFixAs[Real, DimN, DimN]("Q")
				square := b.Assume()
				b.Show(
					"the padded matrix has its entries in the whole real carrier",
					By(
						reals,
						square,
						matrix.MatrixOverDef.At(R, Q),
						real_ring.RealRingDef,
						module_record.RingZeroDef,
						set_basic.InUniv))
			}))
		overP := a.Have(
			"P is a matrix over the real scalar ring",
			"matrix_over(real_ring, n, P)",
			By(square, matrixOver.At(P)))
		coordinates := a.Have(
			"the coordinate module consists of vectors that vanish from n onward",
			"∀v:(num → real). vec⟨n⟩(v) ⇔ v ∈ «space».carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("v")
				b.Show(
					"both membership predicates prescribe the same zero padding",
					Simp(
						Fwd(real_ring.RealRingDef),
						Fwd(vec_space.VecDef.Inst[Real]()),
						Fwd(matrix.CoordinateVectorMember.Inst[Real]()),
						Fwd(module_record.RingCarrierDef),
						Fwd(module_record.RingZeroDef),
						Fwd(set_basic.InUniv.Inst[Real]())),
					Basic())
			}))
		zero := a.Have(
			"the zero of the coordinate module is the constant zero vector",
			"«space».zero = «zero vector»",
			Simp(
				Fwd(real_ring.RealRingDef),
				Fwd(free_module.FreeModuleRecordDef),
				Fwd(module_record.ModZeroDef.Inst(TypeBinder.BindA[Real](), TypeBinder.BindB[Fun[Nat, Real]]())),
				Fwd(module_record.RingZeroDef),
				Fwd(function_module.FunZeroDef)),
			Refl())
		action := a.Have(
			"the column map is the coordinate action of P",
			"«column map» = matrix_act⟨n⟩(P)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, Real]]("w")
				b.FixAs[Nat]("r")
				summand := b.TermAs[Fun[Nat, Real]]("λk:num. P(r, k) * w(k)")
				b.Show(
					"the row sum in the module is the real dot product",
					Simp(
						Fwd(real_ring.RealRingDef),
						Fwd(matrix.MatrixActDef),
						Fwd(module_record.RingAddDef),
						Fwd(module_record.RingZeroDef),
						Fwd(dot.DotDef),
						Rev(real_sum.RealSumDef)),
					By(num_segment.FiniteBelowStrict.At(n), real_sum.RealModuleSum.At(summand, indices)))
			}))
		linear := a.Have(
			"the column sums define an endomorphism of the coordinate module",
			"module_homomorphism(real_ring, «space», «space», «column map»)",
			By(overP, matrix.MatrixColumnMapLinear.Read(real_ring.CommRingOn).At(n, P)))
		zeroKernel := a.Have(
			"the column map has trivial kernel in the coordinate module",
			"∀v:(num → real). v ∈ «space».carrier ∧ «column map»(v) = «space».zero ⇒ v = «space».zero",
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Real]]("v")
				inKernel := b.Assume()
				b.Show(
					"the assumed kernel condition for P applies to v",
					By(coordinates.At(v), trivialKernel.At(v), action, zero, inKernel))
			}))
		injective := a.Have(
			"the linear map with trivial kernel is injective",
			"injective_on(«space».carrier, «column map»)",
			By(zeroKernel, linear, module_homomorphism.ZeroKernelInjective.At(R, space, space, columnMap)))
		scalars := a.Have(
			"the real scalars form a field",
			"ring_subfield(real_ring, real_field_ops.inv, real_ring.carrier)",
			By(Normalized, field.FieldRingSubfield.Read(real_field.FieldOn), real_field.RealFieldRing))
		finite := a.Have(
			"the coordinate module on the indices below n has finite dimension",
			"finite_dimensional(real_ring, «space»)",
			By(
				scalars,
				num_segment.FiniteBelowStrict.At(n),
				module_dimension.FreeModuleFiniteDim.At(R, inv, indices)))
		imageDimension := a.Have(
			"injectivity gives the image the full dimension of the coordinate module",
			"module_dim(real_ring, restrict_module(«space», «image»)) = module_dim(real_ring, «space»)",
			By(
				scalars,
				linear,
				injective,
				finite,
				module_dimension.InjectiveImageDim.At(R, inv, space, space, columnMap)))
		fullImage := a.Have(
			"a submodule of full dimension is the whole coordinate module",
			"«image» = «space».carrier",
			By(
				scalars,
				module_homomorphism.ImageSubmodule.Read(linear),
				imageDimension,
				finite,
				module_dimension.SubmoduleDimEq.At(R, space, inv, image),
				free_module.FreeModuleOn.Read(real_ring.CommRingOn).At(indices)))
		onto := a.Have(
			"every padded vector has a preimage under P",
			"∀y:(num → real). vec⟨n⟩(y) ⇒ ∃x:(num → real). vec⟨n⟩(x) ∧ matrix_act⟨n⟩(P, x) = y",
			Derive(func(b *Argument) {
				y := b.FixAs[Fun[Nat, Real]]("y")
				vector := b.Assume()
				x, preimage := b.ObtainAs[Fun[Nat, Real]](
					"choose a preimage of y in the coordinate module",
					"∃x:(num → real). y = «column map»(x) ∧ x ∈ «space».carrier",
					By(coordinates.At(y), fullImage, vector, set_basic.InImage.At(columnMap, carrier, y)))
				b.Show(
					"the chosen vector maps to y under matrix action",
					Witness(x),
					By(coordinates.At(x), action, preimage))
			}))
		Q, rightInverse := a.ObtainAs[Fun2[Nat, Nat, Real]](
			"surjectivity supplies a right inverse Q",
			"∃Q:(num → num → real). matrix⟨n, n⟩(Q) ∧ matrix_mul(n, P, Q) = matrix_identity(real_ring, n)",
			By(
				onto,
				matrix.SurjectiveMatrixRightInverse.Read(real_ring.CommRing).At(proof.InhabitMat(P, square))))
		product := a.Have(
			"the product in the scalar ring is the identity",
			"matrix_product(real_ring, n, P, Q) = matrix_identity(real_ring, n)",
			By(
				Normalized,
				reals,
				rightInverse,
				matrix.MatrixProductAgrees.Read(real_ring.CommRingOn).At(n, P, Q)))
		domain := a.Have(
			"the real field is an integral domain",
			"integral_domain_on(real_ring)",
			By(field.FieldIntegralDomain.Read(real_field.FieldOn), real_field.RealFieldRing))
		a.Show(
			"a square matrix over the reals with a right inverse has nonzero determinant",
			By(
				overP,
				rightInverse,
				matrixOver.At(Q),
				product,
				At(determinant.RightInverseDeterminantNonzero.Read(domain), n, P, Q),
				real_ring.RealRingDef))
	}),
})}
