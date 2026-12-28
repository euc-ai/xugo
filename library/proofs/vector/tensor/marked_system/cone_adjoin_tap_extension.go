package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAdjoinTapExtension — when the prefix alphabets agree, the coordinates
// of C fill the prefix of T. Adjoining the remaining variables and tapping
// f at depth h both preserve the original variable indices.
var ConeAdjoinTapExtension = coneAdjoinTapExtensionThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinTapExtension",
	Key:  "prop_f2cad21abbe04c9e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀f:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"m ≤ C.arity",
			"∀j:num. j < m ⇒ C.alphabet(j) = T.alphabet(j)",
		},
		Conclusion: "cone_context_on(K, ν, «adjoined») ∧ cone_extension(K, ν, C, «tapped», λi:num. i)",
		Abbrev: Abbrev{
			{Name: "read", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, «read»)"},
			{Name: "tapped", Text: "cone_tap(K, «adjoined», f, depth_site(h))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		T *Expr[WindowTest],
		m *Expr[Nat],
		f *Arrow[Fun[Nat, Nat], Nat],
		h *Expr[Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		source, frame cone_context.ConeContextFact[on.K],
		fitsWindow, fitsSource, sameAlphabet Fact,
	) {
		values := a.Have(
			"Each prefix coordinate of an assignment of C lies in the corresponding alphabet of T",
			"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ x(i) ∈ T.alphabet(i)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(sameAlphabet, fitsSource, nat_order.LessThanLessEqTrans))
		read := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»")
		extension := a.Have(
			"Adjoin the remaining variables of T along the shared prefix",
			"cone_extension(K, ν, C, «adjoined», λi:num. i)",
			By(valuation, source, frame, fitsWindow, values, ConeAdjoinExtension.At(K, ν, C, T, m, read)))
		scalar := ultrametric_log_abs.LogAbsField.Read(valuation)
		adjoined := a.TermAs[ConeContext[A]]("«adjoined»")
		tapped := a.TermAs[ConeContext[A]]("«tapped»")
		site := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
		id := a.TermAs[Fun[Nat, Nat]]("λi:num. i")
		a.Show(
			"The adjoined context admits the tap and both extensions act by the identity",
			By(
				extension,
				cone_context.ConeExtensionContext.Read(extension),
				plane_sector.DepthSiteInPlane,
				cone_tap.ConeTapContext.Read(scalar).At(ν, adjoined, f, site),
				cone_context.ConeExtensionCompose.Read(scalar).At(ν, C, adjoined, tapped, id, id)))
	}),
})}
