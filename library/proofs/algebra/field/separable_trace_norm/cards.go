package separable_trace_norm

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_trace"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/separable_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

var EmbeddingFibres = embeddingFibresThm{family.Add(registry.ProofEntry{
	Name: "EmbeddingFibres",
	Key:  "prop_7ec645d9341998b4",
	Reading: "A specified embedding of the base field into an algebraically " +
		"closed field has [E:F] extensions in characteristic zero. Restriction " +
		"through an intermediate field has fibers of the corresponding relative degree.",
	Deps: []registry.EntryLike{
		algebraic_closure.PrimitiveElement,
		algebraic_closure.FiniteExtensionEmbedding,
		algebraic_closure.AlgebraicClosureInHost,
		algebraic_closure.ClosedFieldSplits,
		separable_polynomial.CharZeroIrreducibleSeparable,
		field_extension.TowerLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B).",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"algebraically_closed_field_on(O)",
			"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
		},
		Conclusion: "finite(separable_embeddings(L, O, T, u)) ∧ " +
			"card(separable_embeddings(L, O, T, u)) = extension_degree(L, T, L.carrier) ∧ " +
			"(∀S:set(A). ∀v:(A → B). " +
			"    subfield(L, S) ∧ T ⊆ S ∧ v ∈ separable_embeddings(restrict_field(L, S), O, T, u) ⇒ " +
			"    card(separable_embeddings(L, O, S, v)) = extension_degree(L, S, L.carrier))",
	},
		"Z16 · §3.1 · Arith/Place/LocalGlobal. Fix default values off the carrier. "+
			"Use a primitive element and identify extensions with distinct roots of "+
			"the transported minimal polynomial. Verify multiplication on the power "+
			"basis for each root and repeat over every intermediate embedding."),
})}

var TraceNormEmbeddings = traceNormEmbeddingsThm{family.Add(registry.ProofEntry{
	Name: "TraceNormEmbeddings",
	Key:  "prop_d51d9801d9ebefef",
	Reading: "Under a fixed base embedding, the trace of x becomes the sum " +
		"and the norm the product of all extended images of x, including x = 0.",
	Deps: []registry.EntryLike{
		EmbeddingFibres,
		polynomial_roots.RootBound,
		field_trace.FieldTraceFromBasis,
		field_norm.FieldNormFromBasis,
		matrix.MatrixTraceDef,
		determinant.DeterminantRingMap,
		determinant.DeterminantMultiplicative,
		determinant.DeterminantTriangular,
		determinant.DeterminantZeroIffDependent,
		determinant.MatrixInverse,
		finite_sum.ModuleSumSwap,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(A). ∀O:field_ops(B). ∀T:set(A). ∀u:(A → B). ∀x:A.",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"algebraically_closed_field_on(O)",
			"ring_homomorphism(restrict_ring(field_ring(L), T), field_ring(O), u)",
			"x ∈ L.carrier",
		},
		Conclusion: "u(field_trace(L, T, x)) = " +
			"module_sum(O.add, O.zero, separable_embeddings(L, O, T, u), λf:(A → B). f(x)) ∧ " +
			"u(field_norm(field_ring(L), T, x)) = " +
			"module_sum(O.mul, O.one, separable_embeddings(L, O, T, u), λf:(A → B). f(x))",
	},
		"Z17 · §3.1 · Arith/Place/LocalGlobal. In a power basis form the evaluation matrix V. The "+
			"root count gives invertibility and columnwise evaluation gives Vσ(Mₓ) = diag(τx)V. Use "+
			"cyclicity of trace and multiplicativity of the determinant, then change bases by similarity."),
})}

var TraceNormTower = traceNormTowerThm{family.Add(registry.ProofEntry{
	Name: "TraceNormTower",
	Key:  "prop_3386f7820b358997",
	Reading: "Trace and norm compose in finite towers of characteristic " +
		"zero. On an intermediate element the upper trace multiplies by the " +
		"relative degree and the upper norm raises to that power.",
	Deps: []registry.EntryLike{
		EmbeddingFibres,
		TraceNormEmbeddings,
		field_extension.TowerLaw,
		algebraic_closure.AlgebraicClosureInHost,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(A). ∀T S:set(A). ∀x:A.",
		Hypotheses: []string{
			"field_on(L)",
			"characteristic_zero(field_ring(L))",
			"subfield(L, T)",
			"finite_extension(L, T, L.carrier)",
			"subfield(L, S)",
			"T ⊆ S",
			"x ∈ L.carrier",
		},
		Conclusion: "field_trace(L, T, x) = field_trace(restrict_field(L, S), T, field_trace(L, S, x)) ∧ " +
			"field_norm(field_ring(L), T, x) = " +
			"field_norm(restrict_ring(field_ring(L), S), T, field_norm(field_ring(L), S, x)) ∧ " +
			"(x ∈ S ⇒ " +
			"    field_trace(L, S, x) = monoid_pow(L.add, L.zero, x, extension_degree(L, S, L.carrier)) ∧ " +
			"    field_norm(field_ring(L), S, x) = " +
			"    monoid_pow(L.mul, L.one, x, extension_degree(L, S, L.carrier)))",
	},
		"Z18 · §3.1 · Arith/Place/LocalGlobal. Take an algebraic closure of the top field "+
			"internally. Group the embedding sum and product by restriction to the intermediate "+
			"field. Cancel the injective base embedding to return to the original tower."),
})}

var TraceNormTransport = traceNormTransportThm{family.Add(registry.ProofEntry{
	Name: "TraceNormTransport",
	Key:  "prop_68abece2785cafc1",
	Reading: "For finite extensions represented by embeddings, degree, trace and norm transport " +
		"through commuting isomorphisms. Pulled-back traces and norms compose along towers.",
	Deps: []registry.EntryLike{
		TraceNormTower,
		algebraic_element.FieldEmbeddingFiniteDegree,
		algebraic_element.FieldEmbeddingSubfieldsAdjoin,
		field_norm.FieldNormFromBasis,
		field_trace.FieldTraceFromBasis,
		determinant.DeterminantRingMap,
		ring_transport.TransportFieldOn,
		ring_transport.TransportFieldHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀E:field_ops(B). ∀L:field_ops(C). ∀u:(A → B). ∀v:(B → C). ∀x:C.",
		Hypotheses: []string{
			"trace_base_map(F, E, u)",
			"trace_base_map(E, L, v)",
			"characteristic_zero(field_ring(F))",
			"x ∈ L.carrier",
		},
		Conclusion: "trace_base_map(F, L, λa:A. v(u(a))) ∧ " +
			"extension_degree(L, image(λa:A. v(u(a)), F.carrier), L.carrier) = " +
			"extension_degree(E, image(u, F.carrier), E.carrier) * " +
			"extension_degree(L, image(v, E.carrier), L.carrier) ∧ " +
			"relative_trace(F, L, λa:A. v(u(a)), x) = relative_trace(F, E, u, relative_trace(E, L, v, x)) ∧ " +
			"relative_norm(F, L, λa:A. v(u(a)), x) = relative_norm(F, E, u, relative_norm(E, L, v, x)) ∧ " +
			"(∀K:field_ops(C). ∀M:field_ops(D). ∀i:(A → C). ∀j:(B → D). ∀t:(C → D). " +
			"    field_on(K) ∧ " +
			"    field_on(M) ∧ " +
			"    ring_isomorphism(field_ring(F), field_ring(K), i) ∧ " +
			"    ring_isomorphism(field_ring(E), field_ring(M), j) ∧ " +
			"    (∀a:A. a ∈ F.carrier ⇒ j(u(a)) = t(i(a))) ⇒ " +
			"    trace_base_map(K, M, t) ∧ " +
			"    extension_degree(M, image(t, K.carrier), M.carrier) = " +
			"    extension_degree(E, image(u, F.carrier), E.carrier) ∧ " +
			"    (∀a:B. " +
			"        a ∈ E.carrier ⇒ " +
			"        relative_trace(K, M, t, j(a)) = i(relative_trace(F, E, u, a)) ∧ " +
			"        relative_norm(K, M, t, j(a)) = i(relative_norm(F, E, u, a))) ∧ " +
			"    (∀g:permutation(B). " +
			"        g ∈ field_automorphisms(E, image(u, F.carrier), E.carrier) ⇒ " +
			"        ∃h:permutation(D). " +
			"            h ∈ field_automorphisms(M, image(t, K.carrier), M.carrier) ∧ " +
			"            (∀a:B. a ∈ E.carrier ⇒ j(permutation_map(g, a)) = permutation_map(h, j(a)))))",
	},
		"Z19 · §3.1 · Arith/Place/LocalGlobal. Use the image subfield to transport "+
			"bases and multiplication matrices. Pull trace and determinant back along "+
			"the inverse on the image and transport actions by conjugation. Embed both "+
			"lower fields in the top field and apply the tower laws."),
})}
