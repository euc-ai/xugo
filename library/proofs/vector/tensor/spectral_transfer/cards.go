package spectral_transfer

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_transport"
	"github.com/euc-ai/xugo/library/proofs/analysis/pl_profiles"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/representative_host"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_compact"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_masks"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_tag"
	"github.com/euc-ai/xugo/library/registry"
)

var SmallTestHost = smallTestHostThm{family.Add(registry.ProofEntry{
	Name: "SmallTestHost",
	Key:  "prop_eee7a858989510b8",
	Reading: "Represent the subalgebra evaluated by a host-sized table of " +
		"terms using one host representative per value. The embedding intertwines " +
		"scalars, labels, both sides of every cut and all spectral layers.",
	Deps: []registry.EntryLike{
		momentum_compact.MomentumClosure,
		representative_host.RepresentativeHost,
	},
	Build: family.Card(Statement{
		Binders: "∀E:set(num). " +
			"∀k:field_ops(num → real). " +
			"∀B:ring_ops(B). " +
			"∀e:((num → real) → B). " +
			"∀Ψ:(num → B → set((num → real) → real)). " +
			"∀T:set(num → real). " +
			"∀d:((num → real) → B). " +
			"∀L R:((num → real) → real → B → B). " +
			"∀f:((num → num → real) → B).",
		Hypotheses: []string{
			"field_on(k)",
			"ring_homomorphism(field_ring(k), B, e)",
			"subring(B, image(d, T))",
			"image(e, k.carrier) ⊆ image(d, T)",
			"∀u x:(num → real). ∀b:real. x ∈ T ⇒ L(u, b, d(x)) ∈ image(d, T) ∧ R(u, b, d(x)) ∈ image(d, T)",
			"∀z:(num → num → real). image(z, E) ⊆ k.carrier ⇒ f(z) ∈ image(d, T)",
		},
		Conclusion: "∃A:ring_ops(num → real). " +
			"∃ι:((num → real) → num → real). " +
			"∃S:(num → (num → real) → set((num → real) → real)). " +
			"∃φ:((num → num → real) → num → real). " +
			"∃l r:((num → real) → real → (num → real) → num → real). " +
			"∃q:((num → real) → num → real). " +
			"∃i:((num → real) → B). " +
			"    A.carrier ⊆ T ∧ " +
			"    image(q, T) = A.carrier ∧ " +
			"    ring_homomorphism(A, B, i) ∧ " +
			"    image(i, A.carrier) = image(d, T) ∧ " +
			"    ring_homomorphism(field_ring(k), A, ι) ∧ " +
			"    (∀x y:(num → real). " +
			"        x ∈ T ∧ y ∈ T ⇒ i(q(x)) = d(x) ∧ d(q(x)) = d(x) ∧ (q(x) = q(y) ⇔ d(x) = d(y))) ∧ " +
			"    (∀a:(num → real). a ∈ k.carrier ⇒ i(ι(a)) = e(a)) ∧ " +
			"    (∀z:(num → num → real). image(z, E) ⊆ k.carrier ⇒ φ(z) ∈ A.carrier ∧ i(φ(z)) = f(z)) ∧ " +
			"    (∀x u:(num → real). ∀b:real. ∀j:num. " +
			"        x ∈ A.carrier ⇒ " +
			"        S(j, x) = Ψ(j, i(x)) ∧ " +
			"        l(u, b, x) ∈ A.carrier ∧ " +
			"        r(u, b, x) ∈ A.carrier ∧ " +
			"        i(l(u, b, x)) = L(u, b, i(x)) ∧ " +
			"        i(r(u, b, x)) = R(u, b, i(x)))",
	},
		"U18 · §10 · Activation/Transfer/Raw. Choose one term in each nonempty "+
			"evaluation fiber and transport the operations by evaluation followed by this "+
			"choice. The injective evaluation on representatives reflects all finite "+
			"relations and preserves both membership and failure at each spectral point."),
})}

var GapQuotient = gapQuotientThm{family.Add(registry.ProofEntry{
	Name: "GapQuotient",
	Key:  "prop_f56d91931b55cb93",
	Reading: "At an unramified place the empty failure sets define ideals. " +
		"The quotient at the last layer, its finite residue field, the label map " +
		"and every failure layer admit compatible realizations on the fixed host.",
	Deps: []registry.EntryLike{
		momentum_compact.MomentumClosure,
		tensor_tag.CertificateRules,
		pl_profiles.ProfileConvolution,
		momentum_compact.CompactProfiles,
		number_field_places.LocalizedIntegerModule,
		num_segment.FiniteEnumeration,
		ring_transport.TransportFieldOn,
		ring_transport.TransportFieldHomomorphism,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀G:real. " +
			"∀R:ring_ops(num → (num → num) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"nf_e(K, v) = 1",
			"&0 < G",
			"R = " +
				"restrict_ring(tag_signals(tensor_valuation_ring(K, v), E, tag_rows(T)), " +
				"    {x:num → (num → num) → complex | " +
				"        tag_at(tensor_valuation_ring(K, v), E, V, T, x, λi:num. real_of_num(0))})",
		},
		Conclusion: "comm_ring_on(R) ∧ " +
			"(∀j:num. " +
			"    ring_ideal(R, " +
			"        {x:num → (num → num) → complex | " +
			"            x ∈ R.carrier ∧ tag_fail(K, v, m, p, E, V, T, G, j, x) = ∅})) ∧ " +
			"(∃k:field_ops(num → real). " +
			"∃A:ring_ops(num → real). " +
			"∃ι:((num → real) → num → real). " +
			"∃S:(num → (num → real) → set((num → real) → real)). " +
			"∃ρ:(complex → num → real). " +
			"∃φ:((num → num → real) → num → real). " +
			"∃q:((num → (num → num) → complex) → num → real). " +
			"    tag_residue_field(K, v, p, k, ρ) ∧ " +
			"    tag_layers(m, k, A, ι, S) ∧ " +
			"    test_map(E, k, A, ι, φ) ∧ " +
			"    ring_homomorphism(R, A, q) ∧ " +
			"    image(q, R.carrier) = A.carrier ∧ " +
			"    (∀x:(num → (num → num) → complex). ∀j:num. " +
			"        x ∈ R.carrier ⇒ S(j, q(x)) = tag_fail(K, v, m, p, E, V, T, G, j, x)) ∧ " +
			"    (∀w:(num → complex). " +
			"        image(w, E) ⊆ tensor_valuation_ring(K, v).carrier ⇒ " +
			"        q(tag_label(E, w)) = φ(λe:num. ρ(w(e)))))",
	},
		"U25 · §10 · Activation/Transfer/Gap. Compactness turns empty failure into a single "+
			"constant certificate above the gap. Use the one-sided rule for the ideal property and "+
			"additivity in both directions for independence of representatives. Reduce modulo p before "+
			"adjoining the phase root and transport the finite field and the quotient to the host."),
})}

var AffineCuts = affineCutsThm{family.Add(registry.ProofEntry{
	Name: "AffineCuts",
	Key:  "prop_2659b0cc7162b57a",
	Reading: "One mask of uniformly small cost splits a tapped signal across " +
		"finitely many affine cuts avoiding zero. Each piece has a nonnegative " +
		"tap read above the gap off its strict cell, even after further additions.",
	Deps: []registry.EntryLike{
		tensor_masks.MaskBound,
		momentum_compact.MomentumClosure,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		pl_profiles.LatticeProfile,
		momentum_compact.CompactProfiles,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀C:set(prod(num → real, real)). " +
			"∀x:(num → (num → num) → complex). " +
			"∀G ε:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"nf_e(K, v) = 1",
			"tag_cuts(C)",
			"tag_at(tensor_valuation_ring(K, v), E, V, T, x, λi:num. real_of_num(0))",
			"&0 < G",
			"&0 < ε",
		},
		Conclusion: "∃U:prod(set(prod(num, num → real)), " +
			"        set(prod(num → (num → num) → complex, num → real))). " +
			"∃d:real. " +
			"∃Y:(set(prod(num → real, real)) → num → (num → num) → complex). " +
			"∃L:(set(prod(num → real, real)) → (num → real) → real). " +
			"    tag_path(tensor_valuation_ring(K, v), E, V, T, U, d) ∧ " +
			"    d ≤ ε ∧ " +
			"    tag_partition(K, v, E, V, U, C, x, G, Y, L) ∧ " +
			"    (∃I J:set(num). ∃a:(num → num). ∃u:(num → num → real). ∃f:((num → real) → real). " +
			"        tag_mask(E, T, x, I, J, a, u, U, f) ∧ " +
			"        (∀t:real. &0 < t ⇒ scaled_bose(t, λX:(num → real). max(f(X), real_of_num(0))) ≤ ε)) ∧ " +
			"    (∀W:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"    ∀g:real. " +
			"    ∀j:num. " +
			"    ∀B:set(prod(num → real, real)). " +
			"    ∀Q:((num → real) → real). " +
			"        tag_included(U, W) ∧ " +
			"        tag_system(tensor_valuation_ring(K, v), E, V, W) ∧ " +
			"        &0 < g ∧ " +
			"        g ≤ G ∧ " +
			"        B ⊆ C ∧ " +
			"        Q ∈ tag_fail(K, v, m, p, E, V, W, g, j, Y(B)) ⇒ " +
			"        Q ∈ tag_fail(K, v, m, p, E, V, W, g, j, x) ∧ tag_cell(C, B, Q))",
	},
		"U05 · Lemma 10.2 · Activation/Transfer/Cell. Give each sign pattern a clause of large "+
			"slope and perturb the intercepts to break ties. Add the zero piece outside the central "+
			"cell and recover the central tap by subtraction. Bound the positive part by thin "+
			"triangles away from zero. Subadditivity confines each failure to the parent spectrum."),
})}

var LimitCuts = limitCutsThm{family.Add(registry.ProofEntry{
	Name: "LimitCuts",
	Key:  "prop_e8dd8a000cc8d6d6",
	Reading: "Failure of uniform certification yields a limiting algebra on " +
		"the host with linear cuts, the initial constraints and a failing target. " +
		"All pairs admit common finite cell refinements along the same ultrafilter.",
	Deps: []registry.EntryLike{
		GapQuotient,
		AffineCuts,
		SmallTestHost,
		tensor_tag.ProgramJoin,
		ultrafilter.CompactLimit,
		momentum_compact.MomentumClosure,
		pl_profiles.ProfileConvolution,
		momentum_compact.CompactProfiles,
		ultrafilter.FilterExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀D:set((num → real) → real). " +
			"∀g:(((num → real) → real) → real). " +
			"∀j:num. " +
			"∀z:(num → complex). " +
			"∀ε:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"nf_e(K, v) = 1",
			"tag_target(D, g)",
			"1 ≤ j",
			"j ≤ m",
			"image(z, E) ⊆ tensor_valuation_ring(K, v).carrier",
			"&0 < ε",
			"¬tag_success(K, v, m, p, E, V, T, D, g, j, z, ε)",
		},
		Conclusion: "∃k:field_ops(num → real). " +
			"∃A:ring_ops(num → real). " +
			"∃ι:((num → real) → num → real). " +
			"∃S:(num → (num → real) → set((num → real) → real)). " +
			"∃ρ:(complex → num → real). " +
			"∃φ:((num → num → real) → num → real). " +
			"∃U:set(set(prod(set(num → real), prod(set(prod(num → real, real)), num)))). " +
			"∃W:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → " +
			"        prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real)))). " +
			"∃G:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → real). " +
			"∃X:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → " +
			"        (num → real) → " +
			"        num → " +
			"        (num → num) → " +
			"        complex). " +
			"∃P:((num → real) → real). " +
			"∃Z:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → (num → real) → real). " +
			"    tag_layers(m, k, A, ι, S) ∧ " +
			"    tag_initial(K, v, m, p, E, V, T, k, A, ι, S, ρ, φ, g(P)) ∧ " +
			"    (∀u:(num → real). ∀b:real. ∃L R:((num → real) → num → real). " +
			"        tag_split(k, A, ι, S, u, b, L, R)) ∧ " +
			"    tag_limit(K, v, m, p, E, V, T, A, S, U, W, G, X) ∧ " +
			"    P ∈ D ∧ " +
			"    P ∈ S(j, φ(λe:num. ρ(z(e)))) ∧ " +
			"    {i:prod(set(num → real), prod(set(prod(num → real, real)), num)) | " +
			"        Z(i) ∈ D ∧ " +
			"        G(i) = g(Z(i)) ∧ " +
			"        Z(i) ∈ tag_fail(K, v, m, p, E, V, W(i), G(i), j, tag_label(E, z)) ∧ " +
			"        (∃d:real. d ≤ ε ∧ tag_path(tensor_valuation_ring(K, v), E, V, T, W(i), d))} ∈ " +
			"    U ∧ " +
			"    (∀δ:real. ∀a:(num → real). " +
			"        &0 < δ ⇒ " +
			"        {i:prod(set(num → real), prod(set(prod(num → real, real)), num)) | " +
			"            |Z(i, a) - P(a)| " +
			"            < δ ∧ |G(i) - g(P)| " +
			"            < δ} ∈ " +
			"        U)",
	},
		"U26 · §10 · Activation/Transfer/Ulim. Order finite subterm and cut tables by inclusion and "+
			"increase the mesh denominator. Shift origin cuts consistently, split each input once and "+
			"then refine every term by the common cuts. Disjoint failures imply that finite linear "+
			"relations descend. Take a tail ultrafilter and use compactness to retain the target failure."),
})}

var ProductFailure = productFailureThm{family.Add(registry.ProofEntry{
	Name: "ProductFailure",
	Key:  "prop_27bc6ded3394cd9f",
	Reading: "Every product failure in the limiting layers has a single pair of " +
		"summand momenta realizing both closed addition and the required tag bounds.",
	Deps: []registry.EntryLike{
		LimitCuts,
		tensor_tag.CertificateRules,
		ultrafilter.CompactLimit,
		momentum_compact.MomentumClosure,
		pl_profiles.ProfileConvolution,
		momentum_compact.CompactProfiles,
		ultrafilter.FilterExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀A:ring_ops(num → real). " +
			"∀S:(num → (num → real) → set((num → real) → real)). " +
			"∀U:set(set(prod(set(num → real), prod(set(prod(num → real, real)), num)))). " +
			"∀W:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → " +
			"        prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real)))). " +
			"∀G:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → real). " +
			"∀X:(prod(set(num → real), prod(set(prod(num → real, real)), num)) → " +
			"        (num → real) → " +
			"        num → " +
			"        (num → num) → " +
			"        complex). " +
			"∀x y:(num → real). " +
			"∀a:num. " +
			"∀Q:((num → real) → real).",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"nf_e(K, v) = 1",
			"tag_limit(K, v, m, p, E, V, T, A, S, U, W, G, X)",
			"x ∈ A.carrier",
			"y ∈ A.carrier",
			"Q ∈ S(a, A.mul(x, y))",
		},
		Conclusion: "tag_factor(S, x, y, a, Q)",
	},
		"U27 · §10 · Activation/Transfer/SpectralAlgebra. Refine the ultrafilter "+
			"around the specified failure. Choose a failing pair in the common split and "+
			"stabilize its two maximal passed tags. Put a noncentral cell first for the "+
			"two-sided rule. Near minimizers of convolution give addition in the same "+
			"cells. A separating cut forces their limits to agree with the tag witnesses."),
})}

var Transfer = transferThm{family.Add(registry.ProofEntry{
	Name: "Transfer",
	Key:  "prop_f1f63e81deddf0e4",
	Reading: "If the fixed-gap initial constraints force passage at every target in " +
		"every virtual spectral algebra, a single finite program of arbitrarily small " +
		"cost yields a certificate strictly above the varying gap on the compact target.",
	Deps: []registry.EntryLike{
		AffineCuts,
		SmallTestHost,
		ultrafilter.CompactLimit,
		momentum_compact.MomentumClosure,
		tensor_tag.CertificateRules,
		tensor_tag.ProgramJoin,
		GapQuotient,
		LimitCuts,
		ProductFailure,
		ultrafilter.FilterExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀v:set(complex). " +
			"∀m p:num. " +
			"∀E:set(num). " +
			"∀V:((num → real) → num → num → num). " +
			"∀T:prod(set(prod(num, num → real)), set(prod(num → (num → num) → complex, num → real))). " +
			"∀D:set((num → real) → real). " +
			"∀g:(((num → real) → real) → real). " +
			"∀j:num. " +
			"∀z:(num → complex). " +
			"∀ε:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
			"v ∈ nf_above(K, p)",
			"1 ≤ m",
			"m < p",
			"tag_system(tensor_valuation_ring(K, v), E, V, T)",
			"nf_e(K, v) = 1",
			"tag_target(D, g)",
			"1 ≤ j",
			"j ≤ m",
			"image(z, E) ⊆ tensor_valuation_ring(K, v).carrier",
			"∀k:field_ops(num → real). " +
				"∀A:ring_ops(num → real). " +
				"∀ι:((num → real) → num → real). " +
				"∀S:(num → (num → real) → set((num → real) → real)). " +
				"∀ρ:(complex → num → real). " +
				"∀φ:((num → num → real) → num → real). " +
				"∀P:((num → real) → real). " +
				"    P ∈ D ∧ " +
				"    virtual_spectral_algebra(m, k, A, ι, S) ∧ " +
				"    tag_initial(K, v, m, p, E, V, T, k, A, ι, S, ρ, φ, g(P)) ⇒ " +
				"    P ∉ S(j, φ(λe:num. ρ(z(e))))",
			"&0 < ε",
		},
		Conclusion: "tag_success(K, v, m, p, E, V, T, D, g, j, z, ε)",
	},
		"U06 · Theorem 10.1 · Activation/Transfer/Main. Otherwise finite maxima "+
			"leave a failing point after every cheap program. Take the common-cut "+
			"limit, recover the product axiom and use continuity of the gap to preserve "+
			"the strict initial constraints. The surviving failure contradicts forcing."),
})}
