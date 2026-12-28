package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeBaseValue — an identity extension of the same arity preserves the cone value
// when the two bodies restrict to each other through truncations. The extension
// identifies the alphabets and sectors on every variable, so each restriction
// gives a bound for the value of its target.
var ProbeBaseValue = probeBaseValueThm{family.Add(registry.ProofEntry{
	Name: "ProbeBaseValue",
	Key:  "prop_a4436f48794a9d70",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"D.arity = C.arity",
			"cone_extension(K, ν, C, D, λj:num. j)",
			"∃S:set(num → real). " +
				"    finite(S) ∧ " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        cone_assignments(C), " +
				"        λx:(num → num). D.body(x), " +
				"        D.site, " +
				"        λx:(num → num). C.body(x), " +
				"        C.site)",
			"∃T:set(num → real). " +
				"    finite(T) ∧ " +
				"    T ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T, " +
				"        cone_assignments(D), " +
				"        λx:(num → num). C.body(x), " +
				"        C.site, " +
				"        λx:(num → num). D.body(x), " +
				"        D.site)",
		},
		Conclusion: "cone_value(K, p, C) = cone_value(K, p, D)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, D *Expr[ConeContext[A]],
			functional tensor_functional.TensorFunctionalFact[on.K],
			sameArity, extension, restrictToD, restrictToC Fact,
		) {
			contextC := cone_context.ConeExtensionSource.Read(extension)
			contextD := cone_context.ConeExtensionContext.Read(extension)
			variables := cone_context.ConeExtensionVariables.Read(extension)
			S, toD := a.UnpackAs[Set[Fun[Nat, Real]]](restrictToD, "S")
			T, toC := a.UnpackAs[Set[Fun[Nat, Real]]](restrictToC, "T")
			boundD := a.Have(
				"the restriction on S bounds the extension by the base",
				"cone_value(K, p, D) ≤ cone_value(K, p, C)",
				By(
					functional,
					contextC,
					contextD,
					sameArity,
					variables,
					toD,
					cone_restriction.ConeValueRestriction.At(K, ν, p, C, D, S)))
			boundC := a.Have(
				"the restriction on T bounds the base by the extension",
				"cone_value(K, p, C) ≤ cone_value(K, p, D)",
				By(
					functional,
					contextD,
					contextC,
					sameArity,
					variables,
					toC,
					cone_restriction.ConeValueRestriction.At(K, ν, p, D, C, T)))
			a.Show(
				"the two bounds give equality",
				By(boundC, boundD, real_construction.LessEqAntisym))
		}),
})}
