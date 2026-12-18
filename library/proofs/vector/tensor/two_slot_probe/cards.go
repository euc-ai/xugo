package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/witt_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/witt_vectors"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

var ArithmeticModulusExists = arithmeticModulusExistsThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticModulusExists",
	Key:  "prop_7c2602ddc70e7dfe",
	Reading: "The codings exist. In a rescaled limit system, for a number field " +
		"Galois over the rationals and unramified at p, the integers of the field modulo " +
		"p^L have a coding on letters in the sense of the arithmetic jets, and the " +
		"integers modulo any positive integer N have one in the sense of this chapter.",
	Deps: []registry.EntryLike{
		tensor_window.RescaledSystemOn,
		probe_limit.UltraIterateOn,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀L N:num. " +
			"∀E:field_ops(complex).",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"nf_galois(E)",
			"nf_unramified(E, p)",
			"0 < N",
		},
		Conclusion: "(∃Q:(prod(num, D) → ring_ops(num)). ∃ρ:(prod(num, D) → complex → num). " +
			"    arithmetic_quotient(rescaled_system(V, Z).filter, E, p, L, Q, ρ)) ∧ " +
			"(∃R:(prod(num, D) → ring_ops(num)). ∃χ:(prod(num, D) → complex → num). " +
			"    arithmetic_modulus(rescaled_system(V, Z).filter, E, N, R, χ))",
	},
		"The integers of a number field are a free abelian group of finite rank, so their "+
			"quotient by the multiples of a positive integer is a finite commutative ring. "+
			"Number its classes, carry the ring to those letters, and take the same ring and the "+
			"same class map at every index: the conditions then hold at every index, and the set "+
			"of all indices is large, the filter of the rescaled system being an ultrafilter."),
})}

var ArithmeticJetModulus = arithmeticJetModulusThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetModulus",
	Key:  "prop_7d574df422fe0ce4",
	Reading: "A jet is read on the integers modulo any multiple of p^L. For a coding of the " +
		"integers of E modulo N, with N a multiple of p^L, and a coding modulo p^L, the reduction " +
		"between them is a homomorphism of rings onto that sends the letter of an integer to its " +
		"letter, and the arithmetic jet formed on the coding modulo N is a probe on its additive " +
		"group, the pull along the reduction of the jet on the integers modulo p^L.",
	Deps: []registry.EntryLike{
		arithmetic_jet.ArithmeticJetProbe,
		arithmetic_jet.WittCoefficientRealized,
		witt_evaluation.WittCoefficientEmbeddings,
		probe_lattice.ProbePullOn,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j N:num. " +
			"∀Q R:(prod(num, D) → ring_ops(num)). " +
			"∀ρ χ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
		},
		Conclusion: "{z:prod(num, D) | " +
			"    ring_homomorphism(R(z), Q(z), arithmetic_reduction(𝒥.field, χ(z), ρ(z))) ∧ " +
			"    image(arithmetic_reduction(𝒥.field, χ(z), ρ(z)), R(z).carrier) = Q(z).carrier ∧ " +
			"    (∀t:complex. " +
			"        t ∈ nf_integers(𝒥.field).carrier ⇒ " +
			"        arithmetic_reduction(𝒥.field, χ(z), ρ(z), χ(z, t)) = ρ(z, t))} ∈ " +
			"jet_system(𝒥).filter ∧ " +
			"probe_limit_on(jet_system(𝒥).filter, " +
			"    window_field(jet_system(𝒥)), " +
			"    window_valuation(jet_system(𝒥)), " +
			"    λz:prod(num, D). additive_group(R(z)), " +
			"    λz:prod(num, D). I, " +
			"    arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f)) ∧ " +
			"window_equal(jet_system(𝒥), " +
			"    arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            arithmetic_reduction(𝒥.field, χ(z), ρ(z)), " +
			"            additive_group(R(z)), " +
			"            depth_site(a), " +
			"            arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f, z)))",
	},
		"Two integers with one letter modulo N differ by a multiple of N, hence of p^L, so the "+
			"reduction is well defined on letters and inherits the laws of a homomorphism of rings from "+
			"the two codings, each of which is onto. The first L coordinates of a Witt coefficient "+
			"depend on the integer modulo p^L only, so on the large set where the coefficients are "+
			"realized the map to the frame formed with the coding modulo N is the map formed with the "+
			"coding modulo p^L after the reduction. The pull along a composite is, on arguments tapped "+
			"at the floor, the pull of the pull, and both probes contain the tap at the floor."),
})}

var ArithmeticTupleGroup = arithmeticTupleGroupThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticTupleGroup",
	Key:  "prop_4ee6b616c45d9e36",
	Reading: "The tuples of r letters of a finite commutative ring on letters are a finite " +
		"abelian group on letters. Each coordinate is a homomorphism to the additive group of " +
		"the ring, and a tuple is determined by its coordinates, which may be prescribed freely.",
	Deps: []registry.EntryLike{
		arithmetic_jet.SequenceLetterInjective,
	},
	Build: family.Card(Statement{
		Binders: "∀R:ring_ops(num). ∀r:num.",
		Hypotheses: []string{
			"comm_ring_on(R)",
			"finite(R.carrier)",
		},
		Conclusion: "abelian_group_on(arithmetic_tuple_group(R, r)) ∧ " +
			"finite(arithmetic_tuple_group(R, r).carrier) ∧ " +
			"(∀k:num. " +
			"    k < r ⇒ " +
			"    group_homomorphism(arithmetic_tuple_group(R, r), " +
			"        additive_group(R), " +
			"        arithmetic_tuple_coordinate(R, r, k))) ∧ " +
			"(∀v:(num → num). " +
			"    (∀k:num. k < r ⇒ v(k) ∈ R.carrier) ⇒ " +
			"    (∃y:num. " +
			"        y ∈ arithmetic_tuple_group(R, r).carrier ∧ " +
			"        (∀k:num. k < r ⇒ arithmetic_tuple_coordinate(R, r, k, y) = v(k)))) ∧ " +
			"(∀y w:num. " +
			"    y ∈ arithmetic_tuple_group(R, r).carrier ∧ " +
			"    w ∈ arithmetic_tuple_group(R, r).carrier ∧ " +
			"    (∀k:num. " +
			"        k < r ⇒ " +
			"        arithmetic_tuple_coordinate(R, r, k, y) = arithmetic_tuple_coordinate(R, r, k, w)) ⇒ " +
			"    y = w)",
	},
		"The sequences of letters of the ring that are its zero from the index r on are a finite "+
			"abelian group under the addition of coordinates, and each is constant from the index r on, "+
			"so the chosen letters of sequences are injective on them and carry the group to letters. "+
			"The coordinate k of a letter is the term k of its sequence, additive by construction, and "+
			"a sequence that is zero from r on is the one with its first r terms prescribed."),
})}

var TuplePairReadingCapacity = tuplePairReadingCapacityThm{family.Add(registry.ProofEntry{
	Name: "TuplePairReadingCapacity",
	Key:  "prop_e3c500b983906fc8",
	Reading: "Two probes on the additive group of a finite commutative ring on " +
		"letters, each above the tap at a floor, read on the first two coordinates of the " +
		"triples, are a probe on the triples above the tap at the floor whose capacity is " +
		"the sum of the two capacities: the coordinates of a fresh triple are independent.",
	Deps: []registry.EntryLike{
		ArithmeticTupleGroup,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbeJoinOn,
		probe_lattice.ProbePullReading,
		probe_lattice.ProbeCapacityFresh,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀R:ring_ops(num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀F₁ F₂:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"comm_ring_on(R)",
			"finite(R.carrier)",
			"probe_on(K, ν, additive_group(R), I, F₁)",
			"probe_on(K, ν, additive_group(R), I, F₂)",
			"probe_below(K, p, probe_tap(K, additive_group(R), I, depth_site(a)), F₁)",
			"probe_below(K, p, probe_tap(K, additive_group(R), I, depth_site(a)), F₂)",
		},
		Conclusion: "probe_on(K, " +
			"    ν, " +
			"    arithmetic_tuple_group(R, 3), " +
			"    I, " +
			"    tuple_pair_reading(K, R, a, F₁, F₂)) ∧ " +
			"probe_below(K, " +
			"    p, " +
			"    probe_tap(K, arithmetic_tuple_group(R, 3), I, depth_site(a)), " +
			"    tuple_pair_reading(K, R, a, F₁, F₂)) ∧ " +
			"probe_capacity(K, p, tuple_pair_reading(K, R, a, F₁, F₂), depth_site(a)) = " +
			"probe_capacity(K, p, F₁, depth_site(a)) + probe_capacity(K, p, F₂, depth_site(a))",
	},
		"The coordinates are homomorphisms of a finite abelian group, so the two pulls and "+
			"their join are probes on the triples above the tap at the floor. The capacity is "+
			"the cost of the join on a fresh triple tapped at the floor. A fresh triple is "+
			"three fresh letters of the ring, each tapped at the floor, and the pulls read the "+
			"two probes on the first two: the context is a product, cone values add on "+
			"products, and each factor costs the capacity of its probe on a fresh letter."),
})}

var PrefixQuotientGroup = prefixQuotientGroupThm{family.Add(registry.ProofEntry{
	Name: "PrefixQuotientGroup",
	Key:  "prop_758acd02d9a51346",
	Reading: "The quotient of a finite abelian group on letters by its " +
		"multiples of n is a finite abelian group on letters, and the projection " +
		"is a homomorphism onto it whose kernel is the set of those multiples.",
	Build: family.Card(Statement{
		Binders: "∀X:group_ops(num). ∀n:num.",
		Hypotheses: []string{
			"abelian_group_on(X)",
			"finite(X.carrier)",
		},
		Conclusion: "abelian_group_on(prefix_quotient(X, n)) ∧ " +
			"finite(prefix_quotient(X, n).carrier) ∧ " +
			"group_homomorphism(X, prefix_quotient(X, n), prefix_quotient_map(X, n)) ∧ " +
			"image(prefix_quotient_map(X, n), X.carrier) = prefix_quotient(X, n).carrier ∧ " +
			"(∀y:num. " +
			"    y ∈ X.carrier ⇒ " +
			"    (prefix_quotient_map(X, n, y) = prefix_quotient(X, n).one ⇔ " +
			"        (∃w:num. w ∈ X.carrier ∧ y = monoid_pow(X.mul, X.one, w, n))))",
	},
		"The multiples of n are a subgroup, the group being abelian. Two elements of one class "+
			"modulo it define the same set of candidates for the chosen representative, so the "+
			"projection is constant on classes, and it sends an element to an element of its own "+
			"class. The representatives, multiplied in the group and projected, are therefore the "+
			"quotient group, the projection is a homomorphism onto it, and an element is sent to "+
			"the representative of the identity exactly when it lies in the class of the identity."),
})}

var PrefixRemoval = prefixRemovalThm{family.Add(registry.ProofEntry{
	Name: "PrefixRemoval",
	Key:  "prop_d0b8cf80c79edcee",
	Reading: "Removal of a prefix. In a limit system let finite abelian groups W, X and Y form " +
		"short exact sequences, W included in X and X projected onto Y, and let the prefix be the " +
		"pull to X of the tap at a height h on Y. The pull to W carries the probes between the " +
		"prefix and the tap at h on X onto the probes between the tap at the floor and the tap at h " +
		"on W, preserving directed defects and meets: the pull of the prefix is the floor, a probe " +
		"joined with the prefix has the pull of the probe, the pull of the meet of two such joins is " +
		"the meet of the pulls, and every probe on W in that range is the pull of its transfer. The " +
		"meet of a probe with the prefix has the capacity of the probe less that of its pull to W.",
	Deps: []registry.EntryLike{
		probe_lattice.ProbePullInterval,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeTransferGreatest,
		probe_limit.ProbeLimitMeetLattice,
		probe_limit.ProbeLimitTransferGreatest,
		probe_limit.ProbeLimitPullReading,
	},
	Build: family.Card(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀W X Y:(D → group_ops(num)). " +
			"∀ι π:(D → num → num). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀F G:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"fst(I) < snd(I)",
			"a ≤ h",
			"{i:D | " +
				"    abelian_group_on(W(i)) ∧ " +
				"    finite(W(i).carrier) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    group_homomorphism(W(i), X(i), ι(i)) ∧ " +
				"    injective_on(W(i).carrier, ι(i)) ∧ " +
				"    group_homomorphism(X(i), Y(i), π(i)) ∧ " +
				"    image(π(i), X(i).carrier) = Y(i).carrier ∧ " +
				"    image(ι(i), W(i).carrier) = {y:num | y ∈ X(i).carrier ∧ π(i, y) = Y(i).one}} ∈ " +
				"U",
			"«between»(F)",
			"«between»(G)",
		},
		Conclusion: "probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    «pull»(«prefix»), " +
			"    λi:D. probe_tap(K(i), W(i), I, depth_site(a))) ∧ " +
			"probe_limit_below(U, K, p, «pull»(«above»(F)), «pull»(F)) ∧ " +
			"probe_limit_below(U, K, p, «pull»(F), «pull»(«above»(F))) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_defect(K(i), p(i), «pull»(G, i), «pull»(F, i)), " +
			"    λi:D. probe_defect(K(i), p(i), «above»(G, i), «above»(F, i))) ∧ " +
			"probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    «pull»(λi:D. probe_meet(K(i), «above»(F, i), «above»(G, i))), " +
			"    λi:D. probe_meet(K(i), «pull»(F, i), «pull»(G, i))) ∧ " +
			"probe_limit_below(U, " +
			"    K, " +
			"    p, " +
			"    λi:D. probe_meet(K(i), «pull»(F, i), «pull»(G, i)), " +
			"    «pull»(λi:D. probe_meet(K(i), «above»(F, i), «above»(G, i)))) ∧ " +
			"ultra_equal(U, " +
			"    λi:D. probe_capacity(K(i), p(i), probe_meet(K(i), «prefix»(i), F(i)), depth_site(a)), " +
			"    λi:D. " +
			"        probe_capacity(K(i), p(i), F(i), depth_site(a)) - " +
			"        probe_capacity(K(i), p(i), «pull»(F, i), depth_site(a))) ∧ " +
			"(∀B:(D → cone_probe(A)). " +
			"    probe_limit_on(U, K, ν, W, λi:D. I, B) ∧ " +
			"    probe_limit_below(U, K, p, λi:D. probe_tap(K(i), W(i), I, depth_site(a)), B) ∧ " +
			"    probe_limit_below(U, K, p, B, λi:D. probe_tap(K(i), W(i), I, depth_site(h))) ⇒ " +
			"    probe_limit_on(U, K, ν, X, λi:D. I, «lift»(B)) ∧ " +
			"    probe_limit_below(U, K, p, «prefix», «lift»(B)) ∧ " +
			"    probe_limit_below(U, K, p, «lift»(B), λi:D. probe_tap(K(i), X(i), I, depth_site(h))) ∧ " +
			"    probe_limit_below(U, K, p, «pull»(«lift»(B)), B) ∧ " +
			"    probe_limit_below(U, K, p, B, «pull»(«lift»(B))))",
		Abbrev: Abbrev{
			{Name: "between", Text: "λB:(D → cone_probe(A)). " +
				"    probe_limit_on(U, K, ν, X, λi:D. I, B) ∧ " +
				"    probe_limit_below(U, K, p, λi:D. probe_tap(K(i), X(i), I, depth_site(a)), B) ∧ " +
				"    probe_limit_below(U, K, p, B, λi:D. probe_tap(K(i), X(i), I, depth_site(h)))"},
			{Name: "prefix", Text: "λi:D. " +
				"    probe_pull(K(i), π(i), X(i), depth_site(a), probe_tap(K(i), Y(i), I, depth_site(h)))"},
			{Name: "pull", Text: "λB:(D → cone_probe(A)). λi:D. " +
				"    probe_pull(K(i), ι(i), W(i), depth_site(a), B(i))"},
			{Name: "above", Text: "λB:(D → cone_probe(A)). λi:D. probe_join(K(i), «prefix»(i), B(i))"},
			{Name: "lift", Text: "λB:(D → cone_probe(A)). λi:D. " +
				"    probe_transfer(K(i), ι(i), B(i), probe_tap(K(i), X(i), I, depth_site(h)))"},
		},
	},
		"The projection after the inclusion is trivial and the inclusion is injective, so the pull of "+
			"the prefix to W is the floor and the pull of the tap at h is the tap at h. The projection is "+
			"onto, so the capacity of the prefix is the depth times the angular mass times the logarithm "+
			"of the order of Y, and the capacity between the prefix and the tap at h on X is that between "+
			"the two taps on W, the orders being multiplicative. A pull that preserves the increment "+
			"between the ends of an interval preserves every directed defect in it and maps it onto the "+
			"interval of the pulls, each probe there being the pull of its transfer; a bijection that "+
			"preserves the order both ways preserves meets. For a probe F below the tap at h the pull of "+
			"its join with the prefix is the pull of F, whose capacity is therefore the increase from the "+
			"prefix to the join, and the valuation identity for the meet gives the last formula."),
})}

var SlotBandCapacity = slotBandCapacityThm{family.Add(registry.ProofEntry{
	Name: "SlotBandCapacity",
	Key:  "prop_3f7932bd5085d314",
	Reading: "One window at an unramified place has no contact with itself. A band of relative " +
		"frequencies whose ends differ by a factor of at most p is simple for p, and on an input " +
		"modulo a multiple of p^L the jets of a list of distinct labels on that band, joined, are " +
		"a probe above the tap at the floor whose capacity is the whole sum of the capacities of " +
		"the jets: the sum of the orders times the depth times the logarithmic width of the band.",
	Deps: []registry.EntryLike{
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		arithmetic_jet.ArithmeticJetProbe,
		arithmetic_jet.WittFrameJetCapacity,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittColumnPieces,
		probe_lattice.ProbePullJoin,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbeCapacityFresh,
		momentum_profile.WindowFrequencyMasses,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h l u:real.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"nf_galois(𝒥.field)",
			"nf_unramified(𝒥.field, 𝒥.prime)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"fst(I) < snd(I)",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"injective_on({i:num | i < r}, e)",
			"&0 < l",
			"l < u",
			"u ≤ &𝒥.prime * l",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, «band»)",
		},
		Conclusion: "momentum_orbit_simple(𝒥.prime, I, a, «band») ∧ " +
			"probe_limit_on(jet_system(𝒥).filter, " +
			"    window_field(jet_system(𝒥)), " +
			"    window_valuation(jet_system(𝒥)), " +
			"    λz:prod(num, D). additive_group(R(z)), " +
			"    λz:prod(num, D). I, " +
			"    «jets») ∧ " +
			"window_below(jet_system(𝒥), " +
			"    λz:prod(num, D). " +
			"        probe_tap(window_field(jet_system(𝒥), z), additive_group(R(z)), I, depth_site(a)), " +
			"    «jets») ∧ " +
			"ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), «jets», depth_site(a)), " +
			"    λz:prod(num, D). (Σ_{i<r} &k(i)) * (h * sector_width(I, {depth_site(&1)}) * log(u / l)))",
		Abbrev: Abbrev{
			{Name: "band", Text: "window_rectangle(a, a + h, momentum_range(I, 𝒥.scale * l, 𝒥.scale * u))"},
			{Name: "jets", Text: "slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, «band»)"},
		},
	},
		"A momentum of the band has radius at least κ · l, so its dilations by positive powers of p "+
			"have radius at least κ · u and leave the band. Each jet is the pull along the reduction "+
			"modulo p^L, which is onto and keeps capacities, of a jet whose capacity on a window simple "+
			"for p is its order times the integral of the height, the depth times the angular mass times "+
			"log(u / l). The labels are distinct, so the jets are the pulls, along the map to the tuples "+
			"of the frame at these labels, of corrected windows on different coordinates; the join of "+
			"probes on different coordinates of a fresh tuple costs the sum of their capacities, and "+
			"that map keeps the capacity of every probe below the master on a window simple for p."),
})}

var SlotPrefixOverlap = slotPrefixOverlapThm{family.Add(registry.ProofEntry{
	Name: "SlotPrefixOverlap",
	Key:  "prop_d407438c48956371",
	Reading: "One slot above a prefix. For the jets of a list of distinct labels on a " +
		"simple band at an unramified place, a prefix of modulus P at the height of the jets, " +
		"and a depth beyond the value of P times the sum of the orders over the lowest " +
		"frequency: the meet of the jets with the prefix has capacity the value of P at the " +
		"place times the sum of the orders times the mass of reciprocal frequency of the band, " +
		"and the pull of the jets by multiplication by P has the capacity of the jets less that " +
		"overlap. The window has no contact with itself, but its overlap with the prefix remains.",
	Deps: []registry.EntryLike{
		SlotBandCapacity,
		PrefixRemoval,
		PrefixQuotientGroup,
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		two_slot_length.SlotPrefixLength,
		witt_evaluation.TiltLengthAdditive,
		witt_evaluation.TiltLengthBounds,
		arithmetic_jet.WittColumnCapacity,
		arithmetic_jet.WittColumnPull,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittColumnPieces,
		arithmetic_jet.WittColumnMonotone,
		arithmetic_jet.ArithmeticJetProbe,
		probe_lattice.ProbePullSurjective,
		momentum_profile.WindowFrequencyMasses,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h l u:real.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"nf_galois(𝒥.field)",
			"nf_unramified(𝒥.field, 𝒥.prime)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"0 < P",
			"fst(I) < snd(I)",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"injective_on({i:num | i < r}, e)",
			"&0 < l",
			"l < u",
			"u ≤ &𝒥.prime * l",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, «band»)",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * (Σ_{i<r} &k(i)) < l * h",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        window_meet(jet_system(𝒥), «jets», «prefix»), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
			"        (Σ_{i<r} &k(i)) * " +
			"        (sector_width(I, {depth_site(&1)}) * (&1 / l - &1 / u))) ∧ " +
			"ultra_equal(jet_system(𝒥).filter, " +
			"    window_capacity(jet_system(𝒥), " +
			"        λz:prod(num, D). " +
			"            probe_pull(window_field(jet_system(𝒥), z), " +
			"                λy:num. monoid_pow(R(z).add, R(z).zero, y, P), " +
			"                additive_group(R(z)), " +
			"                depth_site(a), " +
			"                «jets»(z)), " +
			"        depth_site(a)), " +
			"    λz:prod(num, D). " +
			"        (Σ_{i<r} &k(i)) * " +
			"        (sector_width(I, {depth_site(&1)}) * " +
			"            (h * log(u / l) - " +
			"                place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * (&1 / l - &1 / u))))",
		Abbrev: Abbrev{
			{Name: "band", Text: "window_rectangle(a, a + h, momentum_range(I, 𝒥.scale * l, 𝒥.scale * u))"},
			{Name: "jets", Text: "slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, «band»)"},
			{Name: "prefix", Text: "λz:prod(num, D). " +
				"    prefix_probe(window_field(jet_system(𝒥), z), additive_group(R(z)), P, I, a, a + h)"},
		},
	},
		"Multiplication by P commutes with the reduction modulo p^L, which is onto, so the pull is "+
			"computed on the integers modulo p^L, where the jets are corrected windows on the components "+
			"of the labels pulled by P. At a constant energy x of the value group the capacity lost is "+
			"the length of the sum over the labels of the slots of orders k(i) cut by P and by a bracket "+
			"of value x; once x exceeds the value of P times the sum of the orders the bracket lies in "+
			"the ideal of P and each power, and the length is the order times the value of P, by the "+
			"length of one slot cut by the prefix element. Steps of constant energy, the additivity over "+
			"disjoint ranges and the continuity in the window integrate this against du / u², the depth "+
			"exceeding the bound at the lowest frequency of the band. The jets lie below the tap at "+
			"their height, and multiplication by P maps onto the kernel of the reduction modulo P, so "+
			"the removal of the prefix gives the capacity of the meet as the difference."),
})}

var SlotPrefixSupply = slotPrefixSupplyThm{family.Add(registry.ProofEntry{
	Name: "SlotPrefixSupply",
	Key:  "prop_662c7604200fb6d7",
	Reading: "Jets read on the product by P supply the jets of a smaller depth. For the jets of " +
		"a list of labels on a band at an unramified place, the pull by multiplication by a positive " +
		"integer P of the jets of depth h is above the jets of depth U as soon as h exceeds U by " +
		"each order times the value of P at the place over the lowest frequency of the band.",
	Deps: []registry.EntryLike{
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.ArithmeticJetProbe,
		valuation_tilt.AlgebraicValuationPowers,
		probe_lattice.ProbePullJoin,
		probe_limit.ProbeLimitOrderSupply,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U l u:real.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"nf_galois(𝒥.field)",
			"nf_unramified(𝒥.field, 𝒥.prime)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"0 < P",
			"fst(I) < snd(I)",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"&0 < l",
			"l < u",
			"&0 ≤ U",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, «band»(h))",
			"∀i:num. i < r ⇒ U + &k(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / l ≤ h",
		},
		Conclusion: "window_below(jet_system(𝒥), " +
			"    slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, «band»(U)), " +
			"    λz:prod(num, D). " +
			"        probe_pull(window_field(jet_system(𝒥), z), " +
			"            λy:num. monoid_pow(R(z).add, R(z).zero, y, P), " +
			"            additive_group(R(z)), " +
			"            depth_site(a), " +
			"            slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, «band»(h), z)))",
		Abbrev: Abbrev{
			{Name: "band", Text: "λd:real. " +
				"    window_rectangle(a, a + d, momentum_range(I, 𝒥.scale * l, 𝒥.scale * u))"},
		},
	},
		"The pull preserves joins, so it is enough to compare the jets of one label, and a "+
			"label of order zero gives the tap at the floor on both sides. An integer prime to p "+
			"acts on the jets as a unit and preserves them. Otherwise its value v at the place "+
			"is at least log p, and a jet of order j read on the product supplies on the value "+
			"the jet of the window lowered by the energy κ · (v + (j − 1) · log p), at most κ · "+
			"j · v: on the band the rectangle of depth h so lowered is still above the rectangle "+
			"of depth U, the radius being at least κ · l, and jets increase with the window."),
})}

var CommonProbeDigits = commonProbeDigitsThm{family.Add(registry.ProofEntry{
	Name: "CommonProbeDigits",
	Key:  "prop_605b4487f5b4b3f7",
	Reading: "A fixed number of extra digits recovers what two slots share above a prefix. " +
		"For the double window at an unramified place and a depth U of the difference taps " +
		"there is a number d₀ of digits, depending on these data alone, such that for every " +
		"prefix modulus P, every depth h ≥ U of the jets and of the prefix, every depth of the " +
		"tap on the common input up to U, every admissible frame and every limit system read " +
		"from the place through conjugations over E, the common probe within the prefix of " +
		"modulus P · p^d at the depth U is, for d ≥ d₀, the whole overlap of the jets and the " +
		"taps above the prefix. The number does not grow with the prefix nor with the depth h.",
	Deps: []registry.EntryLike{
		PrefixRemoval,
		PrefixQuotientGroup,
		ArithmeticTupleGroup,
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		arithmetic_jet.ArithmeticJetProbe,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.WittColumnLattice,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittFrameBracket,
		witt_evaluation.WittEnergyTruncation,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbePullInterval,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀p:num. " +
			"∀O:set(complex). " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀U:real.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(𝒲.host)",
			"nf_unramified(𝒲.host, p)",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒲.host).carrier",
		},
		Conclusion: "∃d₀:num. " +
			"    0 < d₀ ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀κ:real. " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(D)). " +
			"    ∀L m n N:num. " +
			"    ∀R:(prod(num, D) → ring_ops(num)). " +
			"    ∀χ:(prod(num, D) → complex → num). " +
			"    ∀σ:(prod(num, D) → permutation(complex)). " +
			"    ∀I:prod(real, real). " +
			"    ∀a h t:real. " +
			"    ∀P d:num. " +
			"        jet_frame_on(H, jet_frame_of(Z, V, κ, p, O, 𝒲.host, σ)) ∧ " +
			"        arithmetic_modulus(rescaled_system(V, Z).filter, 𝒲.host, N, R, χ) ∧ " +
			"        0 < P ∧ " +
			"        P * p ^ L ∣ N ∧ " +
			"        P * p ^ d ∣ N ∧ " +
			"        d₀ ≤ d ∧ " +
			"        &0 ≤ t ∧ " +
			"        t ≤ U ∧ " +
			"        U ≤ h ∧ " +
			"        arithmetic_jet_window(p, " +
			"            κ, " +
			"            L, " +
			"            m, " +
			"            1, " +
			"            n, " +
			"            I, " +
			"            a, " +
			"            window_rectangle(a, a + h, momentum_range(I, κ, κ * exp(𝒲.width)))) ∧ " +
			"        arithmetic_jet_window(p, " +
			"            κ, " +
			"            L, " +
			"            m, " +
			"            window_far_leaves(𝒲.offset), " +
			"            n, " +
			"            I, " +
			"            a, " +
			"            window_rectangle(a, " +
			"                a + h, " +
			"                momentum_range(I, κ * exp(𝒲.offset), κ * exp(𝒲.offset + 𝒲.width)))) ⇒ " +
			"        window_equal(rescaled_system(V, Z), " +
			"            λz:prod(num, D). " +
			"                prefix_common_probe(window_field(rescaled_system(V, Z), z), " +
			"                    arithmetic_tuple_group(R(z), 3), " +
			"                    P, " +
			"                    P * p ^ d, " +
			"                    I, " +
			"                    a, " +
			"                    a + h, " +
			"                    a + U, " +
			"                    window_pair_jets(jet_frame_of(Z, V, κ, p, O, 𝒲.host, σ), " +
			"                        L, " +
			"                        m, " +
			"                        R, " +
			"                        χ, " +
			"                        𝒲, " +
			"                        r, " +
			"                        e, " +
			"                        I, " +
			"                        a, " +
			"                        a + h, " +
			"                        z), " +
			"                    tuple_difference_taps(window_field(rescaled_system(V, Z), z), " +
			"                        R(z), " +
			"                        I, " +
			"                        a, " +
			"                        a + U, " +
			"                        a + t)), " +
			"            λz:prod(num, D). " +
			"                prefix_overlap_probe(window_field(rescaled_system(V, Z), z), " +
			"                    arithmetic_tuple_group(R(z), 3), " +
			"                    P, " +
			"                    I, " +
			"                    a, " +
			"                    a + h, " +
			"                    window_pair_jets(jet_frame_of(Z, V, κ, p, O, 𝒲.host, σ), " +
			"                        L, " +
			"                        m, " +
			"                        R, " +
			"                        χ, " +
			"                        𝒲, " +
			"                        r, " +
			"                        e, " +
			"                        I, " +
			"                        a, " +
			"                        a + h, " +
			"                        z), " +
			"                    tuple_difference_taps(window_field(rescaled_system(V, Z), z), " +
			"                        R(z), " +
			"                        I, " +
			"                        a, " +
			"                        a + U, " +
			"                        a + t))))",
	},
		"Multiplication by P maps the triples onto the kernel of the reduction modulo P, so by the "+
			"removal of the prefix it is enough to show that the meet of the jets pulled by P with the "+
			"taps lies below the prefix of modulus p^d at the depth U. That meet is below the meet of "+
			"the jets with the tap at the depth U, jets being stable under scalars. In the frame the "+
			"product of the powers of the generators of all the slots the bands meet kills the jets, "+
			"and a bracket of value U times the highest base frequency kills the tap; by the truncation "+
			"of an energy a power of p lies in the ideal of each power and the bracket, with an "+
			"exponent that involves only the order, the shift and that value, and the product of these "+
			"ideals lies in the ideal of the product and the bracket. So p^d kills the meet once d is "+
			"the sum of the exponents, which involves neither P nor h; restriction to the integers "+
			"keeps the meet, and multiplication by p^d maps onto the kernel of the reduction modulo p^d."),
})}

var SlotPairCorrectionImage = slotPairCorrectionImageThm{family.Add(registry.ProofEntry{
	Name: "SlotPairCorrectionImage",
	Key:  "prop_450a6c2c0869b656",
	Reading: "The corrections of the constraint rows are the module of the two-slot colength. " +
		"Let the two differences be corrected by multiples of the bracket of z·w and the common " +
		"input by multiples of the bracket of z, and read the first input modulo ξ_0 and the " +
		"second modulo ξ_j^m, both multiplied by the integer P. The pairs of classes obtained are " +
		"exactly the submodule h·(D + b·N) of the module N of two slots, with h = P·[z] and b = [w].",
	Deps: []registry.EntryLike{
		witt_vectors.WittTeichmuller,
		valuation_tilt.TiltRingPerfect,
	},
	Build: family.Card(Statement{
		Binders: "∀p:num. ∀O:set(complex). ∀j m P:num. ∀z w:(num → set(complex)).",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"z ∈ tilt_ring(p, O).carrier",
			"w ∈ tilt_ring(p, O).carrier",
		},
		Conclusion: "{slot_pair_class(p, O, j, m, «row»(c₁, c₃), «row»(c₂, c₃)) | " +
			"    c₁:(num → num → set(complex)), " +
			"    c₂:(num → num → set(complex)), " +
			"    c₃:(num → num → set(complex)) | " +
			"    c₁ ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    c₂ ∈ tilt_witt_ring(p, O).carrier ∧ " +
			"    c₃ ∈ tilt_witt_ring(p, O).carrier} = " +
			"slot_pair_corrections(p, " +
			"    O, " +
			"    j, " +
			"    m, " +
			"    tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
			"        witt_teichmuller(tilt_ring(p, O), z)), " +
			"    witt_teichmuller(tilt_ring(p, O), w))",
		Abbrev: Abbrev{
			{Name: "row", Text: "λd:(num → num → set(complex)). λf:(num → num → set(complex)). " +
				"    tilt_witt_ring(p, O).mul(integer_map(tilt_witt_ring(p, O), int_of_num(P)), " +
				"        tilt_witt_ring(p, O).add(tilt_witt_ring(p, O).mul( " +
				"                witt_teichmuller(tilt_ring(p, O), tilt_ring(p, O).mul(z, w)), d), " +
				"            tilt_witt_ring(p, O).mul(witt_teichmuller(tilt_ring(p, O), z), f)))"},
		},
	},
		"The bracket is multiplicative, so the bracket of z·w is the product of those of z and "+
			"w, and the row of a correction (c₁, c₂, c₃) is h times c₃ plus b times c₁ in the first "+
			"slot and h times c₃ plus b times c₂ in the second: h times the sum of the diagonal "+
			"class of c₃ and of b times the class of (c₁, c₂). Every element of the diagonal and "+
			"every element of the module has such representatives, which gives the other inclusion."),
})}

var SlotPairConditionalCost = slotPairConditionalCostThm{family.Add(registry.ProofEntry{
	Name: "SlotPairConditionalCost",
	Key:  "prop_88857183d8d0dde1",
	Reading: "The cost of adding the jets of two aligned bands to the taps of the constraint " +
		"rows. On triples of integers modulo a multiple of p^L, at an unramified place, read on " +
		"the first input jets of orders at most one on a simple band and on the second jets of " +
		"any orders on the band p^j times higher, j ≥ 1, both multiplied by P, at a depth h; tap " +
		"the two differences with the third input at the depth U and the third input at the depth " +
		"t. Beyond the saturation of the contact and for h large against the value of P, the " +
		"capacity the jets add to the taps is (h − t) times the logarithmic width for each order, " +
		"less the overlap of each slot with P, less the full contact log p / p^j times the mass " +
		"of reciprocal frequency for each pair of a label of the first input and a label of the " +
		"second on one component, the second being the first followed by the power j of the " +
		"Frobenius. Labels on different components, and a band read alone, contribute no contact.",
	Deps: []registry.EntryLike{
		SlotPairCorrectionImage,
		SlotBandCapacity,
		ArithmeticTupleGroup,
		ArithmeticJetModulus,
		ArithmeticModulusExists,
		two_slot_length.SlotPairColength,
		two_slot_length.SlotPairSaturated,
		two_slot_length.SlotPairEqualDepth,
		two_slot_length.SlotPairDistinctComponents,
		two_slot_length.SlotPairTruncation,
		two_slot_length.SlotPairEnergyLength,
		two_slot_length.SlotPrefixLength,
		arithmetic_jet.WittColumnCapacity,
		arithmetic_jet.WittColumnLattice,
		arithmetic_jet.WittColumnPull,
		arithmetic_jet.WittColumnLiteral,
		arithmetic_jet.WittColumnPieces,
		arithmetic_jet.WittColumnMonotone,
		arithmetic_jet.ArithmeticJetAlignment,
		arithmetic_jet.WittCoefficientRealized,
		witt_evaluation.WittCoefficientEmbeddings,
		momentum_profile.WindowFrequencyMasses,
	},
	Build: family.Card(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r j P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k₁ k₂:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U t l u:real.",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"nf_galois(𝒥.field)",
			"nf_unramified(𝒥.field, 𝒥.prime)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"fst(I) < snd(I)",
			"0 < P",
			"0 < j",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"injective_on({i:num | i < r}, e)",
			"∀i:num. i < r ⇒ k₁(i) ≤ 1",
			"&0 < l",
			"l < u",
			"u ≤ &𝒥.prime * l",
			"&0 ≤ t",
			"t ≤ U",
			"U ≤ h",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₁(i), n, I, a, «near»)",
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k₂(i), n, I, a, «far»)",
			"∀i s:num. " +
				"    i < r ∧ " +
				"    s < r ∧ " +
				"    0 < k₁(i) ∧ " +
				"    e(s) = permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), j) * e(i) ⇒ " +
				"    &k₂(s) * log(&𝒥.prime) ≤ &𝒥.prime ^ j * (l * (U - t))",
			"place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
				"(Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) < " +
				"l * (h - U)",
		},
		Conclusion: "ultra_equal(jet_system(𝒥).filter, " +
			"    λz:prod(num, D). " +
			"        window_capacity(jet_system(𝒥), " +
			"            window_join(jet_system(𝒥), «taps», «scaled»), " +
			"            depth_site(a), " +
			"            z) - " +
			"        window_capacity(jet_system(𝒥), «taps», depth_site(a), z), " +
			"    λz:prod(num, D). " +
			"        sector_width(I, {depth_site(&1)}) * " +
			"        ((h - t) * log(u / l) * (Σ_{i<r} (&k₁(i) + &k₂(i))) - " +
			"            place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) * " +
			"            (&1 / l - &1 / u) * " +
			"            (Σ_{i<r} (&k₁(i) + &k₂(i) / &𝒥.prime ^ j)) - " +
			"            log(&𝒥.prime) / " +
			"            &𝒥.prime ^ j * " +
			"            (&1 / l - &1 / u) * " +
			"            (Σ_{i<r} (Σ_{s<r} COND(e(s) = permutation_pow(place_frobenius(𝒥.prime, 𝒥.place, 𝒥.field), j) * e(i), &k₁(i) * &k₂(s), &0)))))",
		Abbrev: Abbrev{
			{Name: "near", Text: "window_rectangle(a, a + h, momentum_range(I, 𝒥.scale * l, 𝒥.scale * u))"},
			{Name: "far", Text: "window_rectangle(a, " +
				"    a + h, " +
				"    momentum_range(I, 𝒥.scale * (&𝒥.prime ^ j * l), 𝒥.scale * (&𝒥.prime ^ j * u)))"},
			{Name: "taps", Text: "λz:prod(num, D). " +
				"    tuple_difference_taps(window_field(jet_system(𝒥), z), R(z), I, a, a + U, a + t)"},
			{Name: "scaled", Text: "λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        λy:num. " +
				"            monoid_pow(arithmetic_tuple_group(R(z), 3).mul, " +
				"                arithmetic_tuple_group(R(z), 3).one, " +
				"                y, " +
				"                P), " +
				"        arithmetic_tuple_group(R(z), 3), " +
				"        depth_site(a), " +
				"        tuple_pair_reading(window_field(jet_system(𝒥), z), " +
				"            R(z), " +
				"            a, " +
				"            slot_jet_join(𝒥, L, m, R, χ, r, e, k₁, I, a, «near», z), " +
				"            slot_jet_join(𝒥, L, m, R, χ, r, e, k₂, I, a, «far», z)))"},
		},
	},
		"The taps on residues prime to p add the same capacity with and without the jets, and in the "+
			"coordinates of the two differences and the common input the taps are masters of constant "+
			"depth whose corrections, at a base frequency v, are the multiples of brackets of values v · "+
			"U, v · U and v · t. A jet of the far band is the jet at the shift j of the band divided by "+
			"p^j, on the component of its label preceded by the inverse power of the Frobenius, the "+
			"Frobenius of the reference place in the group of E, which is that of the place of every "+
			"index, the conjugations fixing E. The frame splits over the components: on a component that "+
			"carries a slot of each input the image of the corrections is the module of the two-slot "+
			"colength, of length the sum of the two slots cut by P and the bracket of v · t plus the "+
			"contact cut at v · (U − t); on the others it is that of single slots, with no contact. The "+
			"capacity from columns at constant energies, the additivity over ranges and the continuity "+
			"in the window turn the lengths into capacities, the truncation at the energy of the jets "+
			"being without effect beyond the depth of the hypothesis; divided by v and integrated "+
			"against dv / v the terms in t are widths and the others masses of reciprocal frequency."),
})}

var WindowCommonProbe = windowCommonProbeThm{family.Add(registry.ProofEntry{
	Name: "WindowCommonProbe",
	Key:  "prop_f0255de212e40886",
	Reading: "The common probe of the two slots of the double window. At a place above a " +
		"prime unramified in E, for a width below log 2 and a height above the width, there is " +
		"a number d₀ of extra digits, depending on the double window, the place and the depth U " +
		"alone, such that for every prefix modulus P, every d ≥ d₀, every depth t of the tap on " +
		"the common input up to U at which the contact is saturated, every depth h of the jets " +
		"beyond U by a bound linear in the value of P, every admissible frame and modulus, and " +
		"every limit system read from the place through conjugations over E, the common probe " +
		"above the prefix has capacity, over that of the prefix, the angular mass times t times " +
		"the logarithmic width of the order profile plus the cross term of the two windows at " +
		"the place. The prefix cancels, and the number of digits does not grow with it.",
	Deps: []registry.EntryLike{
		CommonProbeDigits,
		SlotPairConditionalCost,
		SlotPrefixOverlap,
		SlotBandCapacity,
		PrefixRemoval,
		PrefixQuotientGroup,
		ArithmeticTupleGroup,
		TuplePairReadingCapacity,
		double_window.WindowBandsDisjoint,
		lebesgue_riemann.LebesgueIntegralInterval,
		arithmetic_jet.ArithmeticJetProbe,
		arithmetic_jet.WittColumnPieces,
		probe_lattice.ProbeModularLaw,
		probe_limit.ProbeLimitMeetLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀p:num. " +
			"∀O:set(complex). " +
			"∀r:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀U:real.",
		Hypotheses: []string{
			"algebraic_valuation_ring(p, O)",
			"nf_galois(𝒲.host)",
			"nf_unramified(𝒲.host, p)",
			"𝒲.width < log(&2)",
			"𝒲.width < 𝒲.offset",
			"injective_on({i:num | i < r}, e)",
			"image(e, {i:num | i < r}) = nf_group(𝒲.host).carrier",
		},
		Conclusion: "∃d₀:num. " +
			"    0 < d₀ ∧ " +
			"    (∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀κ:real. " +
			"    ∀V:set(set(num)). " +
			"    ∀Z:(num → window_system(D)). " +
			"    ∀L m n N:num. " +
			"    ∀R:(prod(num, D) → ring_ops(num)). " +
			"    ∀χ:(prod(num, D) → complex → num). " +
			"    ∀σ:(prod(num, D) → permutation(complex)). " +
			"    ∀I:prod(real, real). " +
			"    ∀a h t:real. " +
			"    ∀P d:num. " +
			"        jet_frame_on(H, jet_frame_of(Z, V, κ, p, O, 𝒲.host, σ)) ∧ " +
			"        arithmetic_modulus(rescaled_system(V, Z).filter, 𝒲.host, N, R, χ) ∧ " +
			"        0 < P ∧ " +
			"        P * p ^ L ∣ N ∧ " +
			"        P * p ^ d ∣ N ∧ " +
			"        d₀ ≤ d ∧ " +
			"        &0 ≤ t ∧ " +
			"        t ≤ U ∧ " +
			"        &window_far_leaves(𝒲.offset) * log(&p) ≤ &p * (U - t) ∧ " +
			"        &r * (&1 + &window_far_leaves(𝒲.offset)) * place_value(p, O, complex_of_real(&P)) < " +
			"        h - U ∧ " +
			"        arithmetic_jet_window(p, " +
			"            κ, " +
			"            L, " +
			"            m, " +
			"            1, " +
			"            n, " +
			"            I, " +
			"            a, " +
			"            window_rectangle(a, a + h, momentum_range(I, κ, κ * exp(𝒲.width)))) ∧ " +
			"        arithmetic_jet_window(p, " +
			"            κ, " +
			"            L, " +
			"            m, " +
			"            window_far_leaves(𝒲.offset), " +
			"            n, " +
			"            I, " +
			"            a, " +
			"            window_rectangle(a, " +
			"                a + h, " +
			"                momentum_range(I, κ * exp(𝒲.offset), κ * exp(𝒲.offset + 𝒲.width)))) ⇒ " +
			"        ultra_equal(rescaled_system(V, Z).filter, " +
			"            λz:prod(num, D). " +
			"                window_capacity(rescaled_system(V, Z), " +
			"                    λy:prod(num, D). " +
			"                        prefix_common_probe(window_field(rescaled_system(V, Z), y), " +
			"                            arithmetic_tuple_group(R(y), 3), " +
			"                            P, " +
			"                            P * p ^ d, " +
			"                            I, " +
			"                            a, " +
			"                            a + h, " +
			"                            a + U, " +
			"                            window_pair_jets(jet_frame_of(Z, V, κ, p, O, 𝒲.host, σ), " +
			"                                L, " +
			"                                m, " +
			"                                R, " +
			"                                χ, " +
			"                                𝒲, " +
			"                                r, " +
			"                                e, " +
			"                                I, " +
			"                                a, " +
			"                                a + h, " +
			"                                y), " +
			"                            tuple_difference_taps(window_field(rescaled_system(V, Z), y), " +
			"                                R(y), " +
			"                                I, " +
			"                                a, " +
			"                                a + U, " +
			"                                a + t)), " +
			"                    depth_site(a), " +
			"                    z) - " +
			"                window_capacity(rescaled_system(V, Z), " +
			"                    λy:prod(num, D). " +
			"                        prefix_probe(window_field(rescaled_system(V, Z), y), " +
			"                            arithmetic_tuple_group(R(y), 3), " +
			"                            P, " +
			"                            I, " +
			"                            a, " +
			"                            a + h), " +
			"                    depth_site(a), " +
			"                    z), " +
			"            λz:prod(num, D). " +
			"                sector_width(I, {depth_site(&1)}) * " +
			"                (t * window_order_width(𝒲) + window_cross_term(𝒲, p, O))))",
	},
		"Take the number of digits of CommonProbeDigits, for which the common probe is the overlap of "+
			"the jets and the taps above the prefix. By the removal of the prefix and the modular law the "+
			"capacity of the overlap over the prefix is the capacity of the jets pulled by P less what the "+
			"pulled jets add to the taps. The two inputs being independent coordinates, the first is the "+
			"sum of the capacities of the two windows less their overlaps with P. For the second cut the "+
			"near band where a power p^j carries it into the far band, and the far band accordingly: the "+
			"jets of a band are the join of the jets of its pieces, and on each pair of aligned pieces the "+
			"cost is that of two aligned bands, the height exceeding the width so that only powers j ≥ 1 "+
			"occur and the width being below log 2 so that every piece is simple. A piece of the far band "+
			"that no power carries the near band into is read as the band p^j times a band below 1, with "+
			"no near orders: its contact is zero and its depth condition, with the far orders over p^j, is "+
			"met because the far band lies above 1. The terms in h and in the value of P cancel in the "+
			"difference; the terms in t add up to t times the width of the order profile, and the contacts "+
			"to the cross term, in which the labels of the near band followed by the power j of the "+
			"Frobenius of O, which is that of the place of every index, are those of the far band."),
})}
