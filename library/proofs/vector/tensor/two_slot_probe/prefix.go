// prefix.go — the prefix of a value modulo an integer, read as a probe: a
// representative of each class and what is left of an element beside it; the
// prefix probe as a probe above the floor tap, its capacity on the integers
// of a number field modulo a multiple of its modulus, and the capacity one
// prefix adds to another whose modulus divides its own; the taps a supplied
// prefix gives, and the quotient of a value by a known prefix as a value of
// its own; and the prefix of a larger modulus on a difference, which costs
// what the new digits of the difference of the quotients cost, with the ring
// algebra behind it.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/mellin_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// PrefixRepresentativeSplit — an element x of an abelian group is its
// representative modulo the multiples of n times a multiple of n: x is a
// candidate for its own representative, so the chosen representative is an
// element whose quotient by x is the multiple of some w by n, and x, the
// representative times the inverse of that quotient, is the representative
// times the multiple of the inverse of w.
var PrefixRepresentativeSplit = prefixRepresentativeSplitThm{family.Add(registry.ProofEntry{
	Name: "PrefixRepresentativeSplit",
	Key:  "prop_549736039eebcb17",
	Build: family.Theorem(Statement{
		Binders: "∀X:group_ops(num). ∀n x:num.",
		Hypotheses: []string{
			"abelian_group_on(X)",
			"x ∈ X.carrier",
		},
		Conclusion: "prefix_quotient_map(X, n, x) ∈ X.carrier ∧ " +
			"(∃q:num. q ∈ X.carrier ∧ x = X.mul(prefix_quotient_map(X, n, x), monoid_pow(X.mul, X.one, q, n)))",
	}, func(a *Argument, X *Expr[GroupOps[Nat]], n, x *Expr[Nat], abelian, xIn Fact) {
		groupX := a.Have(
			"an abelian group is a group",
			"group_on(X)",
			By(abelian_group.GroupOn.Read(abelian)))
		a.Have(
			"x is a candidate for its own representative: x times its inverse is the multiple of the identity",
			"∃y:num. "+
				"    y ∈ X.carrier ∧ (∃w:num. w ∈ X.carrier ∧ X.mul(y, X.inv(x)) = monoid_pow(X.mul, X.one, w, n))",
			Witness(x),
			By(
				xIn,
				group.OneIn.Read(groupX),
				At(group.RightInverseOn.Read(groupX), x),
				At(group.OnePow.Read(groupX), n)))
		chosen := a.Conjuncts(
			a.Have(
				"so the chosen representative is an element whose quotient by x is a multiple of n",
				"prefix_quotient_map(X, n, x) ∈ X.carrier ∧ "+
					"(∃w:num. "+
					"    w ∈ X.carrier ∧ "+
					"    X.mul(prefix_quotient_map(X, n, x), X.inv(x)) = monoid_pow(X.mul, X.one, w, n))",
				Unfold(PrefixQuotientMapDef)),
			"the representative is an element",
			"its quotient by x is a multiple of n")
		representative, multiple := chosen[0], chosen[1]
		π, _ := a.LetAs[Nat]("π", "prefix_quotient_map(X, n, x)")
		w, quotient := a.UnpackAs[Nat](multiple, "w")
		parts := a.Conjuncts(
			quotient,
			"w is an element",
			"the representative divided by x is the multiple of w")
		wIn, divided := parts[0], parts[1]
		inverse := a.Have(
			"the multiple of the inverse of w is the inverse of the multiple of w",
			"monoid_pow(X.mul, X.one, X.inv(w), n) = X.inv(monoid_pow(X.mul, X.one, w, n))",
			By(
				wIn,
				group_homomorphism.PowerHomomorphism.Read(abelian).At(n),
				group_homomorphism.MapInv.At(
					X, X, a.TermAs[Fun[Nat, Nat]]("λy:num. monoid_pow(X.mul, X.one, y, n)"), w)))
		expansion := a.Have(
			"x is the representative times the multiple of the inverse of w",
			"x = X.mul(π, monoid_pow(X.mul, X.one, X.inv(w), n))",
			CalcEq(
				Leg(
					a.TermAs[Nat]("X.mul(π, X.inv(X.mul(π, X.inv(x))))"),
					"x is the representative times the inverse of its quotient "+
						"by x, that inverse being the representative's inverse times x",
					By(
						xIn,
						representative,
						At(group.InvIn.Read(groupX), x),
						At(abelian_group.NegAddOn.Read(abelian), π, a.TermAs[Nat]("X.inv(x)")),
						At(group.InvInvOn.Read(groupX), x),
						At(group.MulInvCancelLeftOn.Read(groupX), π, x))),
				Leg(
					a.TermAs[Nat]("X.mul(π, X.inv(monoid_pow(X.mul, X.one, w, n)))"),
					"the quotient is the multiple of w",
					divided.Rw()),
				FinalLeg(
					"and the inverse of the multiple of w is the multiple of the inverse of w",
					By(inverse))))
		a.Show(
			"the representative is an element, and x is it times the multiple of an element",
			SplitConj(
				Case(
					"the representative is an element",
					By(representative)),
				Case(
					"the element is the inverse of w",
					Witness(a.TermAs[Nat]("X.inv(w)")),
					By(wIn, At(group.InvIn.Read(groupX), w), expansion))))
	}),
})}

// windowCell is the type of the cells of the window systems: pairs of maps
// from assignments to the complex numbers.
type windowCell = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]

// PrefixProbeOn — the prefix of a finite abelian group is a probe above the
// tap at its floor: it is the pull, along the projection onto the quotient
// by the multiples of n, of the tap at the height h on the quotient, a finite
// abelian group onto which the projection is a homomorphism, and a pull is a
// probe above the tap at its site.
var PrefixProbeOn = prefixProbeOnThm{family.Add(registry.ProofEntry{
	Name: "PrefixProbeOn",
	Key:  "prop_cc90a8438c9247f6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X:group_ops(num). " +
			"∀n:num. " +
			"∀I:prod(real, real). " +
			"∀a h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"fst(I) < snd(I)",
		},
		Conclusion: "probe_on(K, ν, X, I, prefix_probe(K, X, n, I, a, h)) ∧ " +
			"probe_below(K, p, probe_tap(K, X, I, depth_site(a)), prefix_probe(K, X, n, I, a, h))",
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X *Expr[GroupOps[Nat]],
		n *Expr[Nat],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		functional, abelian, finiteX, sector Fact,
	) {
		quotient := arg.Have(
			"the quotient by the multiples of n is a finite abelian "+
				"group, onto which the projection is a homomorphism",
			"abelian_group_on(prefix_quotient(X, n)) ∧ "+
				"finite(prefix_quotient(X, n).carrier) ∧ "+
				"group_homomorphism(X, prefix_quotient(X, n), prefix_quotient_map(X, n))",
			By(abelian, finiteX, PrefixQuotientGroup.At(X, n)))
		tap := arg.Have(
			"the tap at the height h is a probe on the quotient",
			"probe_on(K, ν, prefix_quotient(X, n), I, probe_tap(K, prefix_quotient(X, n), I, depth_site(h)))",
			By(
				functional,
				quotient,
				sector,
				plane_sector.DepthSiteInPlane.At(h),
				At(
					cone_probe.ProbeTapOn,
					K,
					ν,
					p,
					arg.Term("prefix_quotient(X, n)"),
					I,
					arg.Term("depth_site(h)"))))
		arg.Show(
			"the prefix is the pull of that tap along the projection, a probe above the tap at its site",
			By(
				functional,
				abelian,
				finiteX,
				quotient,
				tap,
				plane_sector.DepthSiteInPlane.At(a),
				At(
					probe_lattice.ProbePullOn,
					K,
					ν,
					p,
					X,
					arg.Term("prefix_quotient(X, n)"),
					I,
					arg.Term("prefix_quotient_map(X, n)"),
					arg.Term("depth_site(a)"),
					arg.Term("probe_tap(K, prefix_quotient(X, n), I, depth_site(h))")),
				PrefixProbeDef,
				At(
					probe_lattice.ProbeAboveFloorDef,
					K,
					p,
					X,
					I,
					arg.Term("depth_site(a)"),
					arg.Term("prefix_probe(K, X, n, I, a, h)"))))
	}),
})}

var PrefixProbeCapacity = prefixProbeCapacityThm{family.Add(registry.ProofEntry{
	Name: "PrefixProbeCapacity",
	Key:  "prop_107767ff9839808e",
	Reading: "One prefix over another. On the additive group of a finite ring that codes the " +
		"integers of a number field E modulo N, the prefix of a modulus P that divides N is a probe " +
		"above the tap at the floor whose capacity is the height above the floor times the angular " +
		"mass times the degree of E times log P. For a multiple P · Q that still divides N, the " +
		"prefix of modulus P · Q is above the prefix of modulus P at the same height, and read at a " +
		"height u no higher than the prefix of modulus P it adds to that prefix exactly u less the " +
		"floor times the angular mass times the degree times log Q: the residue modulo P · Q costs " +
		"that much on a fresh input whose residue modulo P is known, and at most that much in every " +
		"context that supplies the prefix of modulus P at the argument. The order u ≤ h is needed: " +
		"above the known prefix the reading pays for the digits modulo P as well. With P = 1 it is " +
		"the capacity of a prefix, and with Q = 1 or u at the floor nothing is added. The " +
		"divisibility of N by P · Q is what gives the quotient modulo P as many elements as P to the " +
		"degree and the kernel of the projection onto it as many as Q to the degree. The modulus N " +
		"is not zero, the ring being finite and the kernel of the coding the multiples of N.",
	Deps: []registry.EntryLike{
		PrefixQuotientGroup,
		number_field_places.HostIntegralBasis,
		cone_probe.ProbeTapOn,
		probe_lattice.ProbeTapDefect,
		probe_lattice.ProbeHighTapSupplies,
		probe_lattice.ProbePullOn,
		probe_lattice.ProbePullSurjective,
		probe_lattice.ProbeCapacityDefect,
		probe_lattice.ProbeDefectBound,
		probe_limit.ProbeTapFunctionFree,
		cone_translation.ConeLabelValue,
		cone_product.ConeValueProduct,
		cone_reindex.ConeValueReindex,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀N P Q:num. " +
			"∀R:ring_ops(num). " +
			"∀σ:(complex → num). " +
			"∀I:prod(real, real). " +
			"∀a h u:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"nf_host(E)",
			"ring_homomorphism(nf_integers(E), R, σ)",
			"finite(R.carrier)",
			"image(σ, nf_integers(E).carrier) = R.carrier",
			"∀t:complex. " +
				"    t ∈ nf_integers(E).carrier ⇒ " +
				"    (σ(t) = R.zero ⇔ (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&N) * s))",
			"0 < P",
			"0 < Q",
			"P * Q ∣ N",
			"fst(I) < snd(I)",
			"a ≤ u",
			"u ≤ h",
		},
		Conclusion: "probe_on(K, ν, additive_group(R), I, «prefix probe»(P, h)) ∧ " +
			"probe_below(K, p, probe_tap(K, additive_group(R), I, depth_site(a)), «prefix probe»(P, h)) ∧ " +
			"probe_capacity(K, p, «prefix probe»(P, h), depth_site(a)) = " +
			"(h - a) * sector_width(I, {depth_site(&1)}) * (&nf_degree(E) * log(&P)) ∧ " +
			"probe_below(K, p, «prefix probe»(P, u), «prefix probe»(P * Q, u)) ∧ " +
			"probe_defect(K, p, «prefix probe»(P * Q, u), «prefix probe»(P, h)) = " +
			"(u - a) * sector_width(I, {depth_site(&1)}) * (&nf_degree(E) * log(&Q)) ∧ " +
			"(∀C:cone_context(A). ∀f:((num → num) → num). " +
			"    cone_context_on(K, ν, C) ∧ " +
			"    probe_argument(C, additive_group(R), I, f) ∧ " +
			"    probe_supplied(K, ν, p, C, «prefix probe»(P, h), f) ⇒ " +
			"    probe_cost(K, p, C, «prefix probe»(P * Q, u), f) ≤ " +
			"    (u - a) * sector_width(I, {depth_site(&1)}) * (&nf_degree(E) * log(&Q)))",
		Abbrev: Abbrev{
			{Name: "prefix probe", Text: "λn:num. λt:real. prefix_probe(K, additive_group(R), n, I, a, t)"},
		},
	},
		"The integers of E are a free abelian group of rank the degree, so their quotient by the "+
			"multiples of a divisor n of N, which is the quotient of the additive group of the ring by "+
			"its multiples of n, has n to the degree elements. A prefix is the pull along the "+
			"projection onto that quotient, a homomorphism onto, of the tap at its height; a pull along "+
			"a homomorphism onto keeps the capacity above the floor, and the tap at a height above the "+
			"floor has the capacity of the height times the angular mass times the logarithm of the "+
			"order. The residue modulo P is a function of the residue modulo P · Q, so tapped where "+
			"that one is it costs nothing, which is the order of the two prefixes. For the defect write "+
			"a fresh letter of the quotient modulo P · Q as a letter of the kernel of its projection to "+
			"the quotient modulo P, of order Q to the degree, and a letter of that quotient: the join "+
			"taps the first at the floor and at u and the second at the floor and at h, the cone value "+
			"of the product is the sum, and the prefix of modulus P taps the first at the floor alone. "+
			"The bound on a cost is the defect bound in a context that supplies the smaller prefix."),
})}

// PrefixSuppliedTaps — a value on which contexts supply the prefix of
// modulus P through the depth h is tapped at the floor, and its residue
// modulo P is tapped at the height a + h. The prefix is a probe above the tap
// at the floor, so the tap is supplied with it; the prefix is the pull of the
// tap of the quotient, so the residue is tapped there in the quotient, and a
// function of one value tapped at a site is tapped there in the ring.
var PrefixSuppliedTaps = prefixSuppliedTapsThm{family.Add(registry.ProofEntry{
	Name: "PrefixSuppliedTaps",
	Key:  "prop_6e6b7a4152e77953",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀N P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀I:prod(real, real). " +
			"∀a h:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"fst(I) < snd(I)",
			"window_context(jet_system(𝒥), C)",
			"probe_limit_argument(jet_system(𝒥).filter, " +
				"    C, " +
				"    λz:prod(num, D). additive_group(R(z)), " +
				"    λz:prod(num, D). I, " +
				"    v)",
			"window_supplied(jet_system(𝒥), C, «prefix»(P, h), v)",
		},
		Conclusion: "window_supplied(jet_system(𝒥), C, «tap»(a), v) ∧ " +
			"window_supplied(jet_system(𝒥), C, «tap»(a + h), «residue»)",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λz:prod(num, D). λw:(num → num). " +
				"    prefix_quotient_map(additive_group(R(z)), P, v(z, w))"},
			{Name: "quotient", Text: "λz:prod(num, D). prefix_quotient(additive_group(R(z)), P)"},
			{Name: "high tap", Text: "λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), «quotient»(z), I, depth_site(a + h))"},
			{Name: "large", Text: "{z:prod(num, D) | " +
				"    tensor_functional(window_field(jet_system(𝒥), z), " +
				"        window_valuation(jet_system(𝒥), z), " +
				"        window_price(jet_system(𝒥), z))} ∩ " +
				"{z:prod(num, D) | " +
				"    comm_ring_on(R(z)) ∧ " +
				"    finite(R(z).carrier) ∧ " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier)} ∩ " +
				"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))}"},
			{Name: "good", Text: "λz:prod(num, D). " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(z)), " +
				"        «quotient»(z), " +
				"        prefix_quotient_map(additive_group(R(z)), P)) ∧ " +
				"    abelian_group_on(«quotient»(z)) ∧ " +
				"    finite(«quotient»(z).carrier) ∧ " +
				"    probe_on(window_field(jet_system(𝒥), z), " +
				"        window_valuation(jet_system(𝒥), z), " +
				"        «quotient»(z), " +
				"        I, " +
				"        «high tap»(z)) ∧ " +
				"    probe_on(window_field(jet_system(𝒥), z), " +
				"        window_valuation(jet_system(𝒥), z), " +
				"        additive_group(R(z)), " +
				"        I, " +
				"        «prefix»(P, h, z)) ∧ " +
				"    probe_on(window_field(jet_system(𝒥), z), " +
				"        window_valuation(jet_system(𝒥), z), " +
				"        additive_group(R(z)), " +
				"        I, " +
				"        «tap»(a, z)) ∧ " +
				"    probe_below(window_field(jet_system(𝒥), z), " +
				"        window_price(jet_system(𝒥), z), " +
				"        «tap»(a, z), " +
				"        «prefix»(P, h, z)) ∧ " +
				"    probe_argument(C(z), «quotient»(z), I, «residue»(z)) ∧ " +
				"    (∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ «residue»(z, w) ∈ additive_group(R(z)).carrier)"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		N, P *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		I *Expr[Prod[Real, Real]],
		a, h *Expr[Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, modulus, sector, context, value, prefix Fact,
	) {
		system := arg.Have(
			"the jet frame is a limit system",
			"probe_limit_system(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)))",
			By(frame, arithmetic_jet.JetFrameLimitSystem))
		ultra := arg.Have(
			"its indices carry an ultrafilter",
			"ultra_on(jet_system(𝒥).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		filter := arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter")
		large := arg.Have(
			"almost every index carries a tensor functional, a finite ring "+
				"with a finite abelian additive group, and the value as an argument",
			"«large» ∈ jet_system(𝒥).filter",
			By(
				ultra,
				system,
				modulus,
				value,
				ArithmeticModulusGroups.At(filter, arg.TermAs[FieldOps[Complex]]("𝒥.field"), N, R, χ),
				probe_limit.ProbeLimitSystemDef,
				probe_limit.ProbeLimitArgumentDef,
				ultrafilter.UltraOnDef))
		pointwise := arg.Have(
			"at such an index the prefix is a probe above the tap "+
				"at the floor and the residue an argument of the quotient",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"tensor_functional(window_field(jet_system(𝒥), z), " +
						"    window_valuation(jet_system(𝒥), z), " +
						"    window_price(jet_system(𝒥), z))",
					"abelian_group_on(additive_group(R(z)))",
					"finite(additive_group(R(z)).carrier)",
					"probe_argument(C(z), additive_group(R(z)), I, v(z))",
				},
				Conclusion: "«good»(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"a tensor functional",
					"the additive group of the ring an abelian group",
					"on a finite carrier",
					"the value an argument")
				functional, abelian, finiteX, argument := facts[0], facts[1], facts[2], facts[3]
				group := b.Term("additive_group(R(z))")
				field := b.Term("window_field(jet_system(𝒥), z)")
				valuation := b.Term("window_valuation(jet_system(𝒥), z)")
				price := b.Term("window_price(jet_system(𝒥), z)")
				quotient := b.Have(
					"the quotient by the multiples of P is a finite abelian "+
						"group, onto which the projection is a homomorphism",
					"abelian_group_on(«quotient»(z)) ∧ "+
						"finite(«quotient»(z).carrier) ∧ "+
						"group_homomorphism(additive_group(R(z)), "+
						"    «quotient»(z), "+
						"    prefix_quotient_map(additive_group(R(z)), P))",
					By(abelian, finiteX, At(PrefixQuotientGroup, group, P)))
				highTap := b.Have(
					"the tap at the height a + h is a probe on the quotient",
					"probe_on(window_field(jet_system(𝒥), z), "+
						"    window_valuation(jet_system(𝒥), z), "+
						"    «quotient»(z), "+
						"    I, "+
						"    «high tap»(z))",
					By(
						functional,
						quotient,
						sector,
						plane_sector.DepthSiteInPlane.At(b.TermAs[Real]("a + h")),
						At(
							cone_probe.ProbeTapOn,
							field,
							valuation,
							price,
							b.Term("«quotient»(z)"),
							I,
							b.Term("depth_site(a + h)"))))
				floorTap := b.Have(
					"the tap at the floor is a probe on the additive group",
					"probe_on(window_field(jet_system(𝒥), z), "+
						"    window_valuation(jet_system(𝒥), z), "+
						"    additive_group(R(z)), "+
						"    I, "+
						"    «tap»(a, z))",
					By(
						functional,
						abelian,
						finiteX,
						sector,
						plane_sector.DepthSiteInPlane.At(a),
						At(cone_probe.ProbeTapOn, field, valuation, price, group, I, b.Term("depth_site(a)"))))
				prefixOn := b.Have(
					"the prefix is a probe above it",
					"probe_on(window_field(jet_system(𝒥), z), "+
						"    window_valuation(jet_system(𝒥), z), "+
						"    additive_group(R(z)), "+
						"    I, "+
						"    «prefix»(P, h, z)) ∧ "+
						"probe_below(window_field(jet_system(𝒥), z), "+
						"    window_price(jet_system(𝒥), z), "+
						"    «tap»(a, z), "+
						"    «prefix»(P, h, z))",
					By(
						functional,
						abelian,
						finiteX,
						sector,
						At(PrefixProbeOn, field, valuation, price, group, P, I, a, b.Term("a + h"))))
				read := b.Conjuncts(
					b.Unfolded(argument, cone_probe.ProbeArgumentDef),
					"the value is read on the coordinates within the sector",
					"its values are elements of the ring")
				typed, inRing := read[0], read[1]
				residueIn := b.Have(
					"so is its residue",
					"∀w:(num → num). w ∈ cone_assignments(C(z)) ⇒ «residue»(z, w) ∈ additive_group(R(z)).carrier",
					Derive(func(c *Argument) {
						w := c.FixAs[Fun[Nat, Nat]]("w")
						assigned := c.Assume()
						c.Show(
							"the residue of an element is an element",
							By(
								abelian,
								inRing.At(w),
								assigned,
								module_record.AdditiveGroupDef,
								At(PrefixRepresentativeSplit, group, P, c.Term("v(z, w)"))))
					}))
				residueArgument := b.Have(
					"the residue is an argument of the quotient",
					"probe_argument(C(z), «quotient»(z), I, «residue»(z))",
					Unfold(cone_probe.ProbeArgumentDef),
					SplitConj(
						Case(
							"read on the coordinates the value is read on",
							By(typed, cone_context.ConeTypeDef)),
						Case(
							"with its values in the quotient",
							By(inRing, set_basic.InImage, PrefixQuotientDef, module_record.AdditiveGroupDef))))
				b.Show(
					"these are the conditions",
					By(abelian, finiteX, quotient, highTap, floorTap, prefixOn, residueArgument, residueIn))
			}))
		inside := arg.Have(
			"so the large set consists of good indices",
			"«large» ⊆ {z:prod(num, D) | «good»(z)}",
			BySets(pointwise))
		good := arg.Have(
			"which form a large set",
			"{z:prod(num, D) | «good»(z)} ∈ jet_system(𝒥).filter",
			By(ultra, large, inside, ultrafilter.UltraOnDef))
		containsGood := arg.Have(
			"so every set of indices that contains the good ones is large",
			"∀S:set(prod(num, D)). {z:prod(num, D) | «good»(z)} ⊆ S ⇒ S ∈ jet_system(𝒥).filter",
			By(ultra, good, ultrafilter.UltraOnDef))
		onPrefix := arg.Have(
			"at almost every index the prefix is a probe",
			"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        additive_group(R(z)), "+
				"        I, "+
				"        «prefix»(P, h, z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		onFloor := arg.Have(
			"at almost every index the tap at the floor is a probe",
			"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        additive_group(R(z)), "+
				"        I, "+
				"        «tap»(a, z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		abovePointwise := arg.Have(
			"at almost every index the prefix is above the tap at the floor",
			"{z:prod(num, D) | "+
				"    probe_below(window_field(jet_system(𝒥), z), "+
				"        window_price(jet_system(𝒥), z), "+
				"        «tap»(a, z), "+
				"        «prefix»(P, h, z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		projection := arg.Have(
			"at almost every index the projection onto the quotient is a homomorphism "+
				"of a finite abelian group, and the floor is a site of the plane",
			"{z:prod(num, D) | "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    group_homomorphism(additive_group(R(z)), "+
				"        «quotient»(z), "+
				"        prefix_quotient_map(additive_group(R(z)), P)) ∧ "+
				"    depth_site(a) ∈ vec_plane} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood, plane_sector.DepthSiteInPlane.At(a)))
		onHigh := arg.Have(
			"at almost every index the tap of the quotient at the height a + h is a probe",
			"{z:prod(num, D) | "+
				"    probe_on(window_field(jet_system(𝒥), z), "+
				"        window_valuation(jet_system(𝒥), z), "+
				"        «quotient»(z), "+
				"        I, "+
				"        «high tap»(z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		residueLarge := arg.Have(
			"at almost every index the residue is an argument of the quotient",
			"{z:prod(num, D) | probe_argument(C(z), «quotient»(z), I, «residue»(z))} ∈ jet_system(𝒥).filter",
			BySets(containsGood))
		residueImage := arg.Have(
			"at almost every index the residue has its values in the additive group, "+
				"finite abelian like the quotient, and a + h is a site of the plane",
			"{z:prod(num, D) | "+
				"    fst(I) < snd(I) ∧ "+
				"    abelian_group_on(«quotient»(z)) ∧ "+
				"    finite(«quotient»(z).carrier) ∧ "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    depth_site(a + h) ∈ vec_plane ∧ "+
				"    (∀x:(num → num). "+
				"        x ∈ cone_assignments(C(z)) ⇒ «residue»(z, x) ∈ additive_group(R(z)).carrier) ∧ "+
				"    (∀x y:(num → num). "+
				"        x ∈ cone_assignments(C(z)) ∧ "+
				"        y ∈ cone_assignments(C(z)) ∧ "+
				"        «residue»(z, x) = «residue»(z, y) ⇒ "+
				"        «residue»(z, x) = «residue»(z, y))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood, sector, plane_sector.DepthSiteInPlane.At(arg.TermAs[Real]("a + h"))))
		suppliedPrefix := arg.Have(
			"the contexts supply the prefix on the value in the limit",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «prefix»(P, h), "+
				"    v)",
			By(prefix, tensor_window.WindowSuppliedDef))
		above := arg.Have(
			"in the limit the prefix is above the tap at the floor",
			"probe_limit_below(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    «tap»(a), "+
				"    «prefix»(P, h))",
			By(ultra, abovePointwise, probe_limit.ProbeLimitBelowPointwise))
		floor := arg.Have(
			"so the tap at the floor is supplied with the prefix",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «tap»(a), "+
				"    v)",
			By(
				system,
				arg.Have(
					"the prefix is a probe of the limit",
					"probe_limit_on(jet_system(𝒥).filter, "+
						"    window_field(jet_system(𝒥)), "+
						"    window_valuation(jet_system(𝒥)), "+
						"    λz:prod(num, D). additive_group(R(z)), "+
						"    λz:prod(num, D). I, "+
						"    «prefix»(P, h))",
					By(onPrefix, probe_limit.ProbeLimitOnDef)),
				arg.Have(
					"and so is the tap at the floor",
					"probe_limit_on(jet_system(𝒥).filter, "+
						"    window_field(jet_system(𝒥)), "+
						"    window_valuation(jet_system(𝒥)), "+
						"    λz:prod(num, D). additive_group(R(z)), "+
						"    λz:prod(num, D). I, "+
						"    «tap»(a))",
					By(onFloor, probe_limit.ProbeLimitOnDef)),
				above,
				contexts,
				value,
				suppliedPrefix,
				At(
					probe_limit.ProbeLimitOrderSupply,
					arg.Term("jet_system(𝒥).filter"),
					arg.Term("window_field(jet_system(𝒥))"),
					arg.Term("window_valuation(jet_system(𝒥))"),
					arg.Term("window_price(jet_system(𝒥))"),
					arg.Term("λz:prod(num, D). additive_group(R(z))"),
					arg.Term("λz:prod(num, D). I"),
					arg.Term("«prefix»(P, h)"),
					arg.Term("«tap»(a)"))))
		pull := arg.Have(
			"the prefix is the pull of the tap of the quotient along the projection",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    λz:prod(num, D). "+
				"        probe_pull(window_field(jet_system(𝒥), z), "+
				"            prefix_quotient_map(additive_group(R(z)), P), "+
				"            additive_group(R(z)), "+
				"            depth_site(a), "+
				"            «high tap»(z)), "+
				"    v)",
			Simp(Rev(PrefixProbeDef)),
			By(suppliedPrefix))
		inQuotient := arg.Have(
			"so the residue is tapped at a + h in the quotient",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «high tap», "+
				"    «residue»)",
			By(
				system,
				contexts,
				projection,
				arg.Have(
					"the tap of the quotient is a probe of the limit",
					"probe_limit_on(jet_system(𝒥).filter, "+
						"    window_field(jet_system(𝒥)), "+
						"    window_valuation(jet_system(𝒥)), "+
						"    «quotient», "+
						"    λz:prod(num, D). I, "+
						"    «high tap»)",
					By(onHigh, probe_limit.ProbeLimitOnDef)),
				value,
				floor,
				pull,
				At(
					probe_limit.ProbeLimitPullReading,
					arg.Term("jet_system(𝒥).filter"),
					arg.Term("window_field(jet_system(𝒥))"),
					arg.Term("window_valuation(jet_system(𝒥))"),
					arg.Term("window_price(jet_system(𝒥))"),
					arg.Term("λz:prod(num, D). additive_group(R(z))"),
					arg.Term("«quotient»"),
					arg.Term("λz:prod(num, D). I"),
					arg.Term("λz:prod(num, D). prefix_quotient_map(additive_group(R(z)), P)"),
					arg.Term("λz:prod(num, D). depth_site(a)"),
					C,
					arg.Term("«high tap»"),
					v)))
		residueArgument := arg.Have(
			"the residue is an argument of the quotient in the limit",
			"probe_limit_argument(jet_system(𝒥).filter, C, «quotient», λz:prod(num, D). I, «residue»)",
			By(residueLarge, probe_limit.ProbeLimitArgumentDef))
		residue := arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«residue»")
		arg.Show(
			"the tap at the floor is supplied, and the residue is tapped at a + h in the ring",
			By(
				floor,
				arg.Have(
					"the residue, tapped at a + h in the quotient, is tapped there in the ring, a function of itself",
					"window_supplied(jet_system(𝒥), C, «tap»(a + h), «residue»)",
					By(
						system,
						contexts,
						residueImage,
						residueArgument,
						inQuotient,
						tensor_window.WindowSuppliedDef,
						probe_limit.ProbeLimitTapImageSupplied.At(
							filter,
							arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
							arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
							arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
								"window_price(jet_system(𝒥))"),
							C,
							arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("«quotient»"),
							arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
							arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
							arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a + h)"),
							residue,
							residue))),
				tensor_window.WindowSuppliedDef))
	}),
})}

// PrefixQuotientExists — a value on which contexts supply the prefix of
// modulus P and the jets of depth h of a band is its residue modulo P plus P
// times a quotient tapped at the floor that carries the jets of depth U. The
// quotient is chosen at each assignment, a function of the value read where
// the value is read; the residue is tapped at a + h and the quotient at the
// floor, the jets of the value are those of the expansion, and the jets of
// the quotient follow (SlotPrefixQuotientJets). It gives
// SlotPrefixDifferenceDiscount the quotients of its two values.
var PrefixQuotientExists = prefixQuotientExistsThm{family.Add(registry.ProofEntry{
	Name: "PrefixQuotientExists",
	Key:  "prop_94de01342ddb7e6e",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n N r P:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a h U l u:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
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
			"∀i:num. i < r ⇒ arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, «near»(h))",
			"∀i:num. i < r ⇒ U + &k(i) * place_value(𝒥.prime, 𝒥.place, complex_of_real(&P)) / l ≤ h",
			"window_context(jet_system(𝒥), C)",
			"«value»(v)",
			"window_supplied(jet_system(𝒥), C, «prefix»(P, h), v)",
			"window_supplied(jet_system(𝒥), C, «jets»(h), v)",
		},
		Conclusion: "∃q:(prod(num, D) → (num → num) → num). " +
			"    «value»(q) ∧ " +
			"    window_supplied(jet_system(𝒥), C, «tap»(a), q) ∧ " +
			"    «expansion»(q) ∈ jet_system(𝒥).filter ∧ " +
			"    window_supplied(jet_system(𝒥), C, «jets»(U), q)",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λz:prod(num, D). λw:(num → num). " +
				"    prefix_quotient_map(additive_group(R(z)), P, v(z, w))"},
			{Name: "expansion", Text: "λf:(prod(num, D) → (num → num) → num). " +
				"    {z:prod(num, D) | " +
				"        ∀w:(num → num). " +
				"            w ∈ cone_assignments(C(z)) ⇒ " +
				"            v(z, w) = R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, f(z, w), P))}"},
			{Name: "chosen", Text: "λz:prod(num, D). λw:(num → num). εq:num. " +
				"    q ∈ R(z).carrier ∧ " +
				"    v(z, w) = R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, q, P))"},
			{Name: "large", Text: "{z:prod(num, D) | " +
				"    comm_ring_on(R(z)) ∧ " +
				"    finite(R(z).carrier) ∧ " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier)} ∩ " +
				"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))}"},
			{Name: "good", Text: "λz:prod(num, D). " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier) ∧ " +
				"    (∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ " +
				"        «chosen»(z, w) ∈ R(z).carrier ∧ " +
				"        v(z, w) = " +
				"        R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, «chosen»(z, w), P))) ∧ " +
				"    probe_argument(C(z), additive_group(R(z)), I, «chosen»(z)) ∧ " +
				"    probe_argument(C(z), additive_group(R(z)), I, «residue»(z))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, N, r, P *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a, h, U, l, u *Expr[Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, galois, unramified, modulus, divides, positive, sector, labels, lPositive, lu, depthNonneg, windows, deep,
		context, value, prefix, jets Fact,
	) {
		taps := arg.Conjuncts(
			arg.Have(
				"the value is tapped at the floor and its residue at a + h",
				"window_supplied(jet_system(𝒥), C, «tap»(a), v) ∧ "+
					"window_supplied(jet_system(𝒥), C, «tap»(a + h), «residue»)",
				By(
					frame,
					modulus,
					sector,
					context,
					value,
					prefix,
					At(PrefixSuppliedTaps, H, 𝒥, N, P, R, χ, I, a, h, C, v))),
			"the value is tapped at the floor",
			"its residue at a + h")
		floor, high := taps[0], taps[1]
		system := arg.Have(
			"the jet frame is a limit system",
			"probe_limit_system(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)))",
			By(frame, arithmetic_jet.JetFrameLimitSystem))
		ultra := arg.Have(
			"its indices carry an ultrafilter",
			"ultra_on(jet_system(𝒥).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		t, rescaled := arg.UnpackAs[Fun[Nat, Real]](
			arg.Have(
				"the frame is a rescaled limit system",
				"∃t:(num → real). rescaled_limit_system(H, 𝒥.prime, t, 𝒥.filter, 𝒥.system)",
				By(frame, arithmetic_jet.JetFrameOnDef)),
			"t")
		Q, ρ, coding := arg.Obtain2As[Fun[Prod[Nat, D], RingOps[Nat]], Fun2[Prod[Nat, D], Complex, Nat]](
			"the integers of the field have a coding modulo p^L; it comes with "+
				"a coding modulo any positive integer, here 1, which is not read",
			"∃Q:(prod(num, D) → ring_ops(num)). ∃ρ:(prod(num, D) → complex → num). "+
				"    arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			By(
				rescaled,
				galois,
				unramified,
				arithmetic_jet.JetSystemDef,
				At(
					ArithmeticModulusExists,
					H,
					arg.Term("𝒥.prime"),
					t,
					arg.Term("𝒥.filter"),
					arg.Term("𝒥.system"),
					L,
					arg.Term("1"),
					arg.Term("𝒥.field"))))
		jetOn := arg.Have(
			"each jet on the coding modulo N is a probe of the limit",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < r"},
				Conclusion: "probe_limit_on(jet_system(𝒥).filter, " +
					"    window_field(jet_system(𝒥)), " +
					"    window_valuation(jet_system(𝒥)), " +
					"    λz:prod(num, D). additive_group(R(z)), " +
					"    λz:prod(num, D). I, " +
					"    arithmetic_jet(𝒥, L, m, R, χ, e(i), 0, k(i), I, a, «near»(h)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"it is the pull of the jet modulo p^L along the reduction",
					By(
						frame,
						coding,
						modulus,
						divides,
						below,
						labels.At(i),
						windows.At(i),
						At(
							ArithmeticJetModulus,
							H,
							𝒥,
							L,
							m,
							n,
							b.Term("k(i)"),
							N,
							Q,
							R,
							ρ,
							χ,
							b.Term("e(i)"),
							I,
							a,
							b.Term("«near»(h)"))))
			}))
		jetsOn := arg.Have(
			"so the jets of the labels are a probe of the limit",
			"probe_limit_on(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    λz:prod(num, D). additive_group(R(z)), "+
				"    λz:prod(num, D). I, "+
				"    «jets»(h))",
			By(
				frame,
				modulus,
				sector,
				jetOn,
				At(SlotJetJoinSupply, H, 𝒥, L, m, N, r, R, χ, e, k, I, a, arg.Term("«near»(h)"))))
		chosen := arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«chosen»")
		arg.Take(chosen)
		filter := arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter")
		large := arg.Have(
			"almost every index carries a finite ring of the coding whose "+
				"additive group is a finite abelian group, with the value an argument",
			"«large» ∈ jet_system(𝒥).filter",
			By(
				ultra,
				modulus,
				value,
				ArithmeticModulusGroups.At(filter, arg.TermAs[FieldOps[Complex]]("𝒥.field"), N, R, χ),
				probe_limit.ProbeLimitArgumentDef,
				ultrafilter.UltraOnDef))
		pointwise := arg.Have(
			"at such an index the chosen quotient expands the "+
				"value, and the quotient and the residue are arguments",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"abelian_group_on(additive_group(R(z)))",
					"finite(additive_group(R(z)).carrier)",
					"probe_argument(C(z), additive_group(R(z)), I, v(z))",
				},
				Conclusion: "«good»(z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				given := b.Conjuncts(
					b.Assume(),
					"the additive group of the ring an abelian group",
					"on a finite carrier",
					"the value an argument")
				abelian, finiteX, argument := given[0], given[1], given[2]
				read := b.Conjuncts(
					b.Unfolded(argument, cone_probe.ProbeArgumentDef),
					"the value is read on the coordinates within the sector",
					"its values are elements of the ring")
				typed, inRing := read[0], read[1]
				expands := b.Have(
					"at every assignment the chosen quotient expands the value",
					Statement{
						Binders:    "∀w:(num → num).",
						Hypotheses: []string{"w ∈ cone_assignments(C(z))"},
						Conclusion: "«chosen»(z, w) ∈ R(z).carrier ∧ " +
							"v(z, w) = R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, «chosen»(z, w), P))",
					},
					Derive(func(c *Argument) {
						w := c.FixAs[Fun[Nat, Nat]]("w")
						assigned := c.Assume()
						split := c.Have(
							"the value is its residue plus P times an element",
							"∃q:num. "+
								"    q ∈ R(z).carrier ∧ v(z, w) = R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, q, P))",
							By(
								abelian,
								inRing.At(w),
								assigned,
								module_record.AdditiveGroupDef,
								At(PrefixRepresentativeSplit, c.Term("additive_group(R(z))"), P, c.Term("v(z, w)"))))
						c.Show(
							"so the chosen quotient is such an element",
							By(split))
					}))
				quotientArgument := b.Have(
					"the chosen quotient is an argument",
					"probe_argument(C(z), additive_group(R(z)), I, «chosen»(z))",
					Unfold(cone_probe.ProbeArgumentDef),
					SplitConj(
						Case(
							"read where the value is read",
							Unfold(cone_context.ConeTypeDef),
							Derive(func(c *Argument) {
								c.FixAs[Fun[Nat, Nat]]("x")
								c.FixAs[Fun[Nat, Nat]]("y")
								agree := c.Assume()
								same := c.Have(
									"the value agrees at two assignments that agree within the sector",
									"v(z, x) = v(z, y)",
									By(typed, agree, cone_context.ConeTypeDef))
								c.Show(
									"so does the quotient chosen from it",
									same.Rw(),
									Basic())
							})),
						Case(
							"with its values in the ring",
							By(expands, module_record.AdditiveGroupDef))))
				residueArgument := b.Have(
					"and so is the residue",
					"probe_argument(C(z), additive_group(R(z)), I, «residue»(z))",
					Unfold(cone_probe.ProbeArgumentDef),
					SplitConj(
						Case(
							"read where the value is read",
							By(typed, cone_context.ConeTypeDef)),
						Case(
							"with its values in the ring",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								assigned := c.Assume()
								c.Show(
									"the residue of an element is an element",
									By(
										abelian,
										inRing.At(x),
										assigned,
										module_record.AdditiveGroupDef,
										At(PrefixRepresentativeSplit, c.Term("additive_group(R(z))"), P, c.Term("v(z, x)"))))
							}))))
				b.Show(
					"these are the conditions",
					By(abelian, finiteX, expands, quotientArgument, residueArgument))
			}))
		good := arg.Have(
			"so they hold on a large set",
			"{z:prod(num, D) | «good»(z)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				large,
				arg.Have(
					"which the large set lies in",
					"«large» ⊆ {z:prod(num, D) | «good»(z)}",
					BySets(pointwise)),
				ultrafilter.UltraOnDef))
		containsGood := arg.Have(
			"so every set of indices that contains the good ones is large",
			"∀S:set(prod(num, D)). {z:prod(num, D) | «good»(z)} ⊆ S ⇒ S ∈ jet_system(𝒥).filter",
			By(ultra, good, ultrafilter.UltraOnDef))
		function := arg.Have(
			"the quotient is chosen from the value: at two "+
				"assignments where the value is one, so is the quotient",
			"∀z:prod(num, D). ∀x y:(num → num). v(z, x) = v(z, y) ⇒ «chosen»(z, x) = «chosen»(z, y)",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				same := b.Assume()
				b.Show(
					"the choice reads an assignment through the value alone",
					same.Rw(),
					Basic())
			}))
		quotientLarge := arg.Have(
			"at almost every index the chosen quotient is an argument",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «chosen»(z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		expansionLarge := arg.Have(
			"at almost every index the value is its residue plus P times the chosen quotient",
			"«expansion»(«chosen») ∈ jet_system(𝒥).filter",
			BySets(containsGood))
		residueLarge := arg.Have(
			"at almost every index the residue is an argument",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «residue»(z))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		quotientImage := arg.Have(
			"at almost every index the chosen quotient is a function of the value "+
				"into the finite abelian additive group, the floor a site of the plane",
			"{z:prod(num, D) | "+
				"    fst(I) < snd(I) ∧ "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    depth_site(a) ∈ vec_plane ∧ "+
				"    (∀x:(num → num). "+
				"        x ∈ cone_assignments(C(z)) ⇒ «chosen»(z, x) ∈ additive_group(R(z)).carrier) ∧ "+
				"    (∀x y:(num → num). "+
				"        x ∈ cone_assignments(C(z)) ∧ y ∈ cone_assignments(C(z)) ∧ v(z, x) = v(z, y) ⇒ "+
				"        «chosen»(z, x) = «chosen»(z, y))} ∈ "+
				"jet_system(𝒥).filter",
			BySets(
				containsGood,
				sector,
				function,
				plane_sector.DepthSiteInPlane.At(a),
				module_record.AdditiveGroupDef))
		agrees := arg.Have(
			"at almost every index the residue plus P times the chosen quotient takes the values of the value",
			"{z:prod(num, D) | "+
				"    ∀x:(num → num). "+
				"        x ∈ cone_assignments(C(z)) ⇒ "+
				"        R(z).add(«residue»(z, x), monoid_pow(R(z).add, R(z).zero, «chosen»(z, x), P)) = "+
				"        v(z, x)} ∈ "+
				"jet_system(𝒥).filter",
			BySets(containsGood))
		quotientValue := arg.Have(
			"the quotient is a value",
			"«value»(«chosen»)",
			By(quotientLarge, probe_limit.ProbeLimitArgumentDef))
		additive := arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))")
		quotientFloor := arg.Have(
			"the quotient, a function of the value tapped at the floor, is tapped there",
			"window_supplied(jet_system(𝒥), C, «tap»(a), «chosen»)",
			By(
				system,
				contexts,
				quotientImage,
				value,
				floor,
				tensor_window.WindowSuppliedDef,
				probe_limit.ProbeLimitTapImageSupplied.At(
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					additive,
					additive,
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					v,
					chosen)))
		sum := arg.Have(
			"the jets of the value are supplied on its expansion",
			"window_supplied(jet_system(𝒥), "+
				"    C, "+
				"    «jets»(h), "+
				"    λz:prod(num, D). λw:(num → num). "+
				"        R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, «chosen»(z, w), P)))",
			By(
				system,
				jetsOn,
				value,
				agrees,
				jets,
				tensor_window.WindowSuppliedDef,
				At(
					probe_limit.ProbeLimitSuppliedCongruence,
					arg.Term("jet_system(𝒥).filter"),
					arg.Term("window_field(jet_system(𝒥))"),
					arg.Term("window_valuation(jet_system(𝒥))"),
					arg.Term("window_price(jet_system(𝒥))"),
					arg.Term("λz:prod(num, D). additive_group(R(z))"),
					arg.Term("λz:prod(num, D). I"),
					C,
					arg.Term("«jets»(h)"),
					v,
					arg.Term("λz:prod(num, D). λw:(num → num). "+
						"    R(z).add(«residue»(z, w), monoid_pow(R(z).add, R(z).zero, «chosen»(z, w), P))"))))
		arg.Show(
			"the quotient is a value tapped at the floor that "+
				"expands the value, and it carries the jets of depth U",
			By(
				quotientValue,
				quotientFloor,
				expansionLarge,
				arg.Have(
					"the jets pass from the expansion to the quotient",
					"window_supplied(jet_system(𝒥), C, «jets»(U), «chosen»)",
					By(
						frame,
						galois,
						unramified,
						modulus,
						divides,
						positive,
						sector,
						labels,
						lPositive,
						lu,
						depthNonneg,
						windows,
						deep,
						context,
						arg.Have(
							"the residue is a value",
							"«value»(«residue»)",
							By(residueLarge, probe_limit.ProbeLimitArgumentDef)),
						quotientValue,
						high,
						quotientFloor,
						sum,
						At(
							SlotPrefixQuotientJets,
							H,
							𝒥,
							L,
							m,
							n,
							N,
							r,
							P,
							R,
							χ,
							e,
							k,
							I,
							a,
							h,
							U,
							l,
							u,
							C,
							arg.Term("«residue»"),
							arg.Term("«chosen»"))))))
	}),
})}

// PrefixDifferenceDetermined — on a ring R coding the integers of a host
// field E, with a second coding Q whose kernel is the multiples of p^d, two
// elements x and y and two elements u and v with the same residues modulo P,
// each its residue plus P times a quotient, have the same residue of their
// differences modulo P · p^d as soon as the quotients have the same
// difference of reductions. The lifts of the quotients to the integers form a
// combination that ρ kills, so it is p^d times an integer s, and χ carries it
// to the difference of the differences of the quotients, which is therefore
// the p^d-fold multiple of z = χ(s). The residues cancel out of the
// difference of x − y and u − v, which is P times that of the quotients: the
// P · p^d-fold multiple of z. And the kernel of the projection onto the
// quotient by the multiples of P · p^d contains it.
var PrefixDifferenceDetermined = prefixDifferenceDeterminedThm{family.Add(registry.ProofEntry{
	Name: "PrefixDifferenceDetermined",
	Key:  "prop_bbaeb106b6c1370d",
	Reading: "The residue modulo P · p^d of a difference of two elements of R is a function " +
		"of the residues modulo P of the two elements and of the difference of the reductions " +
		"modulo p^d of their quotients by P: two pairs of elements with the same residues and " +
		"the same difference of reductions have differences with one residue. A quotient is any " +
		"element whose P-fold multiple, added to the residue, gives the element; none is chosen. " +
		"Nothing relates R to p^d: R is any finite ring onto which the homomorphism χ carries " +
		"the integers of E, and ρ any homomorphism of rings from those integers whose kernel is " +
		"the multiples of p^d, not asked to be onto Q. The reduction of a quotient is ρ at the " +
		"integer lift its definition chooses, and the kernel of ρ alone decides the residue. The " +
		"finiteness of R is what the quotient group by the multiples of P · p^d asks.",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P p d:num. " +
			"∀R Q:ring_ops(num). " +
			"∀χ ρ:(complex → num). " +
			"∀x y u v q₁ q₂ r₁ r₂:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"ring_homomorphism(nf_integers(E), R, χ)",
			"image(χ, nf_integers(E).carrier) = R.carrier",
			"finite(R.carrier)",
			"ring_homomorphism(nf_integers(E), Q, ρ)",
			"∀t:complex. " +
				"    t ∈ nf_integers(E).carrier ⇒ " +
				"    (ρ(t) = Q.zero ⇔ ∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&p ^ d) * s)",
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"u ∈ R.carrier",
			"v ∈ R.carrier",
			"q₁ ∈ R.carrier",
			"q₂ ∈ R.carrier",
			"r₁ ∈ R.carrier",
			"r₂ ∈ R.carrier",
			"x = R.add(«residue»(x), «multiple»(q₁))",
			"y = R.add(«residue»(y), «multiple»(q₂))",
			"u = R.add(«residue»(u), «multiple»(r₁))",
			"v = R.add(«residue»(v), «multiple»(r₂))",
			"«residue»(x) = «residue»(u)",
			"«residue»(y) = «residue»(v)",
			"Q.sub(«reduction»(q₁), «reduction»(q₂)) = Q.sub(«reduction»(r₁), «reduction»(r₂))",
		},
		Conclusion: "«class»(R.sub(x, y)) = «class»(R.sub(u, v))",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λw:num. prefix_quotient_map(additive_group(R), P, w)"},
			{Name: "multiple", Text: "λw:num. monoid_pow(R.add, R.zero, w, P)"},
			{Name: "reduction", Text: "λw:num. arithmetic_reduction(E, χ, ρ, w)"},
			{Name: "class", Text: "λw:num. prefix_quotient_map(additive_group(R), P * p ^ d, w)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The shared parts of two split sums cancel out of the difference of
		// their differences: a ring identity, stated over a type letter because
		// the ring closer reads no ring whose letters are natural numbers.
		sharedParts := ctx.Lemma(Statement{
			Binders: "∀R:ring_ops(A). ∀r s m₁ m₂ m₃ m₄:A.",
			Hypotheses: []string{
				"comm_ring_on(R)",
				"r ∈ R.carrier",
				"s ∈ R.carrier",
				"m₁ ∈ R.carrier",
				"m₂ ∈ R.carrier",
				"m₃ ∈ R.carrier",
				"m₄ ∈ R.carrier",
			},
			Conclusion: "R.sub(R.sub(R.add(r, m₁), R.add(s, m₂)), R.sub(R.add(r, m₃), R.add(s, m₄))) = " +
				"R.sub(R.sub(m₁, m₂), R.sub(m₃, m₄))",
		}, func(
			a *Argument,
			R *Expr[RingOps[A]],
			r, s, m1, m2, m3, m4 *Expr[A],
			commutative, rIn, sIn, m1In, m2In, m3In, m4In Fact,
		) {
			a.Show(
				"r and s cancel out of the difference of the two differences",
				ByArith(commutative, rIn, sIn, m1In, m2In, m3In, m4In))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P, p, d *Expr[Nat],
			R, Q *Expr[RingOps[Nat]],
			χ, ρ *Arrow[Complex, Nat],
			x, y, u, v, q1, q2, r1, r2 *Expr[Nat],
			host, coding, onto, finiteR, reducing, kernel Fact,
			xIn, yIn, uIn, vIn, q1In, q2In, r1In, r2In Fact,
			xSplit, ySplit, uSplit, vSplit Fact,
			sameResidueX, sameResidueY, sameDigits Fact,
		) {
			rings := a.Conjuncts(
				a.Have(
					"R, Q and the integers of E are commutative rings, χ and ρ being homomorphisms of rings",
					"comm_ring_on(R) ∧ comm_ring_on(Q) ∧ comm_ring_on(nf_integers(E))",
					By(coding, reducing, ring_homomorphism.RingHomomorphism)),
				"R is a commutative ring",
				"Q is a commutative ring",
				"the integers of E are a commutative ring")
			ringR, ringQ, integers := rings[0], rings[1], rings[2]
			groupR := a.Conjuncts(
				a.Have(
					"the additive group of R is an abelian group",
					"abelian_group_on(additive_group(R)) ∧ group_on(additive_group(R))",
					By(comm_ring.AddGroupOn.Read(ringR), abelian_group.GroupOn)),
				"the additive group of R is abelian",
				"the additive group of R is a group")
			abelianR, groupOnR := groupR[0], groupR[1]
			z, quotients := a.ObtainAs[Nat](
				"the difference of q₁ − q₂ and r₁ − r₂ is the p^d-fold multiple of an element z of R",
				"∃z:num. z ∈ R.carrier ∧ R.sub(R.sub(q₁, q₂), R.sub(r₁, r₂)) = monoid_pow(R.add, R.zero, z, p ^ d)",
				Derive(func(b *Argument) {
					operations := b.Conjuncts(
						b.Have(
							"the integers of a host add and multiply as complex numbers",
							"nf_integers(E).add = complex_add ∧ "+
								"nf_integers(E).zero = complex_of_real(&0) ∧ "+
								"nf_integers(E).mul = complex_mul",
							By(
								host,
								At(number_field_places.IntegerRingProjections.Inst[Complex](), E),
								At(number_field_places.HostOperations, E))),
						"their addition is the complex one",
						"their zero is the complex zero",
						"their multiplication is the complex one")
					integerAdd, integerZero := operations[0], operations[1]
					a1, a1Lift := b.UnpackAs[Complex](
						GroupPremises(onto, q1In, ArithmeticReductionLift.At(E, R, χ, ρ, q1)), "a₁")
					a1Parts := b.Conjuncts(
						a1Lift,
						"a₁ is an integer of E",
						"its letter is q₁",
						"the reduction of q₁ is ρ(a₁)")
					a1In, a1Letter, a1Reduced := a1Parts[0], a1Parts[1], a1Parts[2]
					a2, a2Lift := b.UnpackAs[Complex](
						GroupPremises(onto, q2In, ArithmeticReductionLift.At(E, R, χ, ρ, q2)), "a₂")
					a2Parts := b.Conjuncts(
						a2Lift,
						"a₂ is an integer of E",
						"its letter is q₂",
						"the reduction of q₂ is ρ(a₂)")
					a2In, a2Letter, a2Reduced := a2Parts[0], a2Parts[1], a2Parts[2]
					b1, b1Lift := b.UnpackAs[Complex](
						GroupPremises(onto, r1In, ArithmeticReductionLift.At(E, R, χ, ρ, r1)), "b₁")
					b1Parts := b.Conjuncts(
						b1Lift,
						"b₁ is an integer of E",
						"its letter is r₁",
						"the reduction of r₁ is ρ(b₁)")
					b1In, b1Letter, b1Reduced := b1Parts[0], b1Parts[1], b1Parts[2]
					b2, b2Lift := b.UnpackAs[Complex](
						GroupPremises(onto, r2In, ArithmeticReductionLift.At(E, R, χ, ρ, r2)), "b₂")
					b2Parts := b.Conjuncts(
						b2Lift,
						"b₂ is an integer of E",
						"its letter is r₂",
						"the reduction of r₂ is ρ(b₂)")
					b2In, b2Letter, b2Reduced := b2Parts[0], b2Parts[1], b2Parts[2]
					T, TDef := b.LetAs[Complex](
						"T", "nf_integers(E).sub(nf_integers(E).sub(a₁, a₂), nf_integers(E).sub(b₁, b₂))")
					combination := b.Conjuncts(
						b.Have(
							"the combination T of the lifts is an integer, and ρ carries it to the combination of the images",
							"T ∈ nf_integers(E).carrier ∧ ρ(T) = Q.sub(Q.sub(ρ(a₁), ρ(a₂)), Q.sub(ρ(b₁), ρ(b₂)))",
							By(
								Normalized,
								TDef,
								a1In,
								a2In,
								b1In,
								b2In,
								At(comm_ring.SubIn.Read(integers), a1, a2),
								At(comm_ring.SubIn.Read(integers), b1, b2),
								At(
									comm_ring.SubIn.Read(integers),
									b.TermAs[Complex]("nf_integers(E).sub(a₁, a₂)"),
									b.TermAs[Complex]("nf_integers(E).sub(b₁, b₂)")),
								At(ring_homomorphism.MapSub.Read(reducing), a1, a2),
								At(ring_homomorphism.MapSub.Read(reducing), b1, b2),
								At(
									ring_homomorphism.MapSub.Read(reducing),
									b.TermAs[Complex]("nf_integers(E).sub(a₁, a₂)"),
									b.TermAs[Complex]("nf_integers(E).sub(b₁, b₂)")))),
						"T is an integer",
						"ρ(T) is the combination of the images")
					TIn, TImage := combination[0], combination[1]
					sameImages := b.Have(
						"the images of the lifts have one difference, as the reductions do",
						"Q.sub(ρ(a₁), ρ(a₂)) = Q.sub(ρ(b₁), ρ(b₂))",
						By(Normalized, sameDigits, a1Reduced, a2Reduced, b1Reduced, b2Reduced))
					killed := b.Have(
						"so ρ kills T",
						"ρ(T) = Q.zero",
						By(
							TImage,
							sameImages,
							a1In,
							a2In,
							b1In,
							b2In,
							At(ring_homomorphism.MapIn.Read(reducing), a1),
							At(ring_homomorphism.MapIn.Read(reducing), a2),
							At(ring_homomorphism.MapIn.Read(reducing), b1),
							At(ring_homomorphism.MapIn.Read(reducing), b2),
							At(comm_ring.SubIn.Read(ringQ), b.TermAs[Nat]("ρ(a₁)"), b.TermAs[Nat]("ρ(a₂)")),
							At(comm_ring.SubIn.Read(ringQ), b.TermAs[Nat]("ρ(b₁)"), b.TermAs[Nat]("ρ(b₂)")),
							At(
								comm_ring.SubEqZeroIffOn.Read(ringQ),
								b.TermAs[Nat]("Q.sub(ρ(a₁), ρ(a₂))"),
								b.TermAs[Nat]("Q.sub(ρ(b₁), ρ(b₂))"))))
					s, scaled := b.ObtainAs[Complex](
						"T is p^d times an integer s",
						"∃s:complex. s ∈ nf_integers(E).carrier ∧ T = complex_of_real(&p ^ d) * s",
						By(kernel.At(T), TIn, killed))
					delta := b.Have(
						"χ carries T to the difference of the differences of the quotients",
						"χ(T) = R.sub(R.sub(q₁, q₂), R.sub(r₁, r₂))",
						By(
							Normalized,
							TDef,
							a1Letter,
							a2Letter,
							b1Letter,
							b2Letter,
							a1In,
							a2In,
							b1In,
							b2In,
							At(comm_ring.SubIn.Read(integers), a1, a2),
							At(comm_ring.SubIn.Read(integers), b1, b2),
							At(ring_homomorphism.MapSub.Read(coding), a1, a2),
							At(ring_homomorphism.MapSub.Read(coding), b1, b2),
							At(
								ring_homomorphism.MapSub.Read(coding),
								b.TermAs[Complex]("nf_integers(E).sub(a₁, a₂)"),
								b.TermAs[Complex]("nf_integers(E).sub(b₁, b₂)"))))
					additivePower := b.Have(
						"p^d times s is the p^d-fold sum of s in the integers",
						"complex_of_real(&p ^ d) * s = monoid_pow(nf_integers(E).add, nf_integers(E).zero, s, p ^ d)",
						By(
							integerAdd,
							integerZero,
							At(real_pow.OfNumPow, p, d),
							At(mellin_integral.ComplexAddPow, b.TermAs[Nat]("p ^ d"), s)))
					additive := b.Have(
						"χ is a homomorphism of the additive groups",
						"group_homomorphism(additive_group(nf_integers(E)), additive_group(R), χ)",
						By(ring_homomorphism.AdditiveHomomorphism.Read(coding)))
					deltaPower := b.Have(
						"so the difference of the differences of the quotients is the p^d-fold multiple of χ(s)",
						"R.sub(R.sub(q₁, q₂), R.sub(r₁, r₂)) = monoid_pow(R.add, R.zero, χ(s), p ^ d)",
						By(
							delta,
							scaled,
							additivePower,
							additive,
							At(
								group_homomorphism.MapPow.Inst(TypeBinder.BindA[Complex](), TypeBinder.BindB[Nat]()),
								b.TermAs[GroupOps[Complex]]("additive_group(nf_integers(E))"),
								b.TermAs[GroupOps[Nat]]("additive_group(R)"),
								χ,
								s,
								b.TermAs[Nat]("p ^ d")),
							module_record.AdditiveGroupDef))
					b.Take(b.TermAs[Nat]("χ(s)"))
					b.Show(
						"χ(s) is that element: χ carries the integer s into R",
						By(deltaPower, scaled, At(ring_homomorphism.MapIn.Read(coding), s)))
				}))
			zParts := a.Conjuncts(
				quotients,
				"z is an element of R",
				"the difference of the differences of the quotients is the p^d-fold multiple of z")
			zIn, quotientsDiffer := zParts[0], zParts[1]
			atModulus := a.Have(
				"the residues cancel, so the difference of x − y and u − v is "+
					"P times that of the quotients: the P · p^d-fold multiple of z",
				"R.sub(R.sub(x, y), R.sub(u, v)) = monoid_pow(R.add, R.zero, z, P * p ^ d)",
				Derive(func(b *Argument) {
					powerOfQuotient := b.Have(
						"in the additive group of R the P-th power of a quotient is the quotient of the P-th powers",
						Statement{
							Binders: "∀g h:num.",
							Hypotheses: []string{
								"g ∈ additive_group(R).carrier",
								"h ∈ additive_group(R).carrier",
							},
							Conclusion: "monoid_pow(additive_group(R).mul, " +
								"    additive_group(R).one, " +
								"    additive_group(R).mul(g, additive_group(R).inv(h)), " +
								"    P) = " +
								"additive_group(R).mul(monoid_pow(additive_group(R).mul, additive_group(R).one, g, P), " +
								"    additive_group(R).inv(monoid_pow(additive_group(R).mul, additive_group(R).one, h, P)))",
						},
						Derive(func(c *Argument) {
							g, h := c.FixAs[Nat]("g"), c.FixAs[Nat]("h")
							members := c.Assume()
							power := c.TermAs[Fun[Nat, Nat]](
								"λw:num. monoid_pow(additive_group(R).mul, additive_group(R).one, w, P)")
							c.Show(
								"the P-th power is a homomorphism of an abelian "+
									"group to itself: it keeps the product and the inverse",
								By(
									members,
									At(group.InvIn.Read(groupOnR), h),
									At(group_homomorphism.PowerHomomorphism.Read(abelianR), P),
									At(
										group_homomorphism.MapMul.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
										c.TermAs[GroupOps[Nat]]("additive_group(R)"),
										c.TermAs[GroupOps[Nat]]("additive_group(R)"),
										power,
										g,
										c.TermAs[Nat]("additive_group(R).inv(h)")),
									At(
										group_homomorphism.MapInv.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
										c.TermAs[GroupOps[Nat]]("additive_group(R)"),
										c.TermAs[GroupOps[Nat]]("additive_group(R)"),
										power,
										h)))
						}))
					multipleOfDifference := b.Have(
						"read in R, the P-fold multiple of a difference is the difference of the P-fold multiples",
						Statement{
							Binders:    "∀g h:num.",
							Hypotheses: []string{"g ∈ R.carrier", "h ∈ R.carrier"},
							Conclusion: "«multiple»(R.sub(g, h)) = R.sub(«multiple»(g), «multiple»(h))",
						},
						Derive(func(c *Argument) {
							g, h := c.FixAs[Nat]("g"), c.FixAs[Nat]("h")
							members := c.Assume()
							c.Show(
								"the group's product, inverse and identity are R's sum, "+
									"negation and zero, and a difference is a sum with a negation",
								By(
									members,
									powerOfQuotient.At(g, h),
									At(comm_ring.SubAddNegOn.Read(ringR), g, h),
									At(
										comm_ring.SubAddNegOn.Read(ringR),
										c.TermAs[Nat]("«multiple»(g)"),
										c.TermAs[Nat]("«multiple»(h)")),
									At(group.PowIn.Read(groupOnR), g, P),
									At(group.PowIn.Read(groupOnR), h, P),
									module_record.AdditiveGroupDef))
						}))
					parts := b.Have(
						"the residues and the P-fold multiples lie in R",
						"«residue»(x) ∈ R.carrier ∧ "+
							"«residue»(y) ∈ R.carrier ∧ "+
							"«multiple»(q₁) ∈ R.carrier ∧ "+
							"«multiple»(q₂) ∈ R.carrier ∧ "+
							"«multiple»(r₁) ∈ R.carrier ∧ "+
							"«multiple»(r₂) ∈ R.carrier",
						By(
							abelianR,
							xIn,
							yIn,
							q1In,
							q2In,
							r1In,
							r2In,
							At(PrefixRepresentativeSplit, b.TermAs[GroupOps[Nat]]("additive_group(R)"), P, x),
							At(PrefixRepresentativeSplit, b.TermAs[GroupOps[Nat]]("additive_group(R)"), P, y),
							At(group.PowIn.Read(groupOnR), q1, P),
							At(group.PowIn.Read(groupOnR), q2, P),
							At(group.PowIn.Read(groupOnR), r1, P),
							At(group.PowIn.Read(groupOnR), r2, P),
							module_record.AdditiveGroupDef))
					difference := b.Have(
						"the residues cancel out of the difference of the two differences",
						"R.sub(R.sub(x, y), R.sub(u, v)) = "+
							"R.sub(R.sub(«multiple»(q₁), «multiple»(q₂)), R.sub(«multiple»(r₁), «multiple»(r₂)))",
						By(
							ringR,
							parts,
							xSplit,
							ySplit,
							uSplit,
							vSplit,
							sameResidueX,
							sameResidueY,
							At(
								ctx.AtTypeVars(sharedParts, TypeBinder.BindA[Nat]()),
								R,
								b.TermAs[Nat]("«residue»(x)"),
								b.TermAs[Nat]("«residue»(y)"),
								b.TermAs[Nat]("«multiple»(q₁)"),
								b.TermAs[Nat]("«multiple»(q₂)"),
								b.TermAs[Nat]("«multiple»(r₁)"),
								b.TermAs[Nat]("«multiple»(r₂)"))))
					multipleOfDelta := b.Have(
						"which is P times the difference of the differences of the quotients",
						"R.sub(R.sub(x, y), R.sub(u, v)) = «multiple»(R.sub(R.sub(q₁, q₂), R.sub(r₁, r₂)))",
						By(
							difference,
							multipleOfDifference.At(q1, q2),
							multipleOfDifference.At(r1, r2),
							multipleOfDifference.At(b.TermAs[Nat]("R.sub(q₁, q₂)"), b.TermAs[Nat]("R.sub(r₁, r₂)")),
							q1In,
							q2In,
							r1In,
							r2In,
							At(comm_ring.SubIn.Read(ringR), q1, q2),
							At(comm_ring.SubIn.Read(ringR), r1, r2)))
					multipleOfPower := b.Have(
						"P times the p^d-fold multiple of z is its P · p^d-fold multiple",
						"«multiple»(monoid_pow(R.add, R.zero, z, p ^ d)) = monoid_pow(R.add, R.zero, z, P * p ^ d)",
						By(
							zIn,
							At(group.PowPow.Read(groupOnR), z, b.TermAs[Nat]("p ^ d"), P),
							At(nat_arith.MulSym, b.TermAs[Nat]("p ^ d"), P),
							module_record.AdditiveGroupDef))
					b.Show(
						"P times the difference of the differences of the quotients, "+
							"the p^d-fold multiple of z, is the P · p^d-fold multiple of z",
						By(multipleOfDelta, quotientsDiffer, multipleOfPower))
				}))
			a.Show(
				"and two elements of R whose difference is a P · p^d-fold multiple have one class modulo P · p^d",
				Derive(func(b *Argument) {
					quotient := b.Conjuncts(
						b.Have(
							"the projection onto the quotient by the multiples of P "+
								"· p^d is a homomorphism whose kernel is those multiples",
							"group_homomorphism(additive_group(R), "+
								"    prefix_quotient(additive_group(R), P * p ^ d), "+
								"    prefix_quotient_map(additive_group(R), P * p ^ d)) ∧ "+
								"(∀t:num. "+
								"    t ∈ R.carrier ⇒ "+
								"    («class»(t) = prefix_quotient(additive_group(R), P * p ^ d).one ⇔ "+
								"        ∃w:num. w ∈ R.carrier ∧ t = monoid_pow(R.add, R.zero, w, P * p ^ d)))",
							By(
								abelianR,
								finiteR,
								At(
									PrefixQuotientGroup,
									b.TermAs[GroupOps[Nat]]("additive_group(R)"),
									b.TermAs[Nat]("P * p ^ d")),
								module_record.AdditiveGroupDef)),
						"the projection is a homomorphism",
						"its kernel is the multiples of P · p^d")
					projection, kernelOfProjection := quotient[0], quotient[1]
					kernelElement := b.Have(
						"the inverse of u − v times x − y is that multiple",
						"R.add(R.neg(R.sub(u, v)), R.sub(x, y)) = monoid_pow(R.add, R.zero, z, P * p ^ d)",
						By(
							atModulus,
							xIn,
							yIn,
							uIn,
							vIn,
							At(comm_ring.SubIn.Read(ringR), x, y),
							At(comm_ring.SubIn.Read(ringR), u, v),
							At(comm_ring.NegIn.Read(ringR), b.TermAs[Nat]("R.sub(u, v)")),
							At(
								comm_ring.SubAddNegOn.Read(ringR),
								b.TermAs[Nat]("R.sub(x, y)"),
								b.TermAs[Nat]("R.sub(u, v)")),
							At(
								abelian_group.CommOn.Read(abelianR),
								b.TermAs[Nat]("R.neg(R.sub(u, v))"),
								b.TermAs[Nat]("R.sub(x, y)")),
							module_record.AdditiveGroupDef))
					b.Show(
						"two elements have one image exactly when the inverse of one times the other lies in the kernel",
						By(
							projection,
							kernelOfProjection.At(b.TermAs[Nat]("R.add(R.neg(R.sub(u, v)), R.sub(x, y))")),
							kernelElement,
							zIn,
							xIn,
							yIn,
							uIn,
							vIn,
							At(comm_ring.SubIn.Read(ringR), x, y),
							At(comm_ring.SubIn.Read(ringR), u, v),
							At(comm_ring.NegIn.Read(ringR), b.TermAs[Nat]("R.sub(u, v)")),
							At(
								comm_ring.AddIn.Read(ringR),
								b.TermAs[Nat]("R.neg(R.sub(u, v))"),
								b.TermAs[Nat]("R.sub(x, y)")),
							At(
								group_homomorphism.EqIffInKernel.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								b.TermAs[GroupOps[Nat]]("additive_group(R)"),
								b.TermAs[GroupOps[Nat]]("prefix_quotient(additive_group(R), P * p ^ d)"),
								b.TermAs[Fun[Nat, Nat]]("prefix_quotient_map(additive_group(R), P * p ^ d)"),
								b.TermAs[Nat]("R.sub(u, v)"),
								b.TermAs[Nat]("R.sub(x, y)")),
							At(
								group_homomorphism.InKernel.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
								b.TermAs[Nat]("prefix_quotient(additive_group(R), P * p ^ d).one"),
								b.TermAs[Set[Nat]]("additive_group(R).carrier"),
								b.TermAs[Fun[Nat, Nat]]("prefix_quotient_map(additive_group(R), P * p ^ d)"),
								b.TermAs[Nat]("R.add(R.neg(R.sub(u, v)), R.sub(x, y))")),
							module_record.AdditiveGroupDef))
				}))
		})
	}),
})}

// PrefixModulusCost — the prefix of a larger modulus on a difference costs
// what the new digits cost. The prefix of modulus P · p^d on x − y is the
// pull of the tap at the depth U of the quotient by the multiples of
// P · p^d along the quotient map, read above the tap at the floor; the
// difference is tapped at the floor with x and y, so its cost is the cost of
// that tap on the class of x − y (ProbeLimitPullReading). The class is, at
// each index of a large set, a function of the residues of x and y modulo P
// and of the difference of the reductions of the quotients
// (PrefixDifferenceDetermined); the residues, tapped at the depth h, are
// tapped at the depth U, which is at most h (ProbeLimitTapShallower), so the
// tap of the class costs at most the tap of the digits
// (ProbeLimitTapFunctionCost), and the class order carries the bound across
// the equality (UltraEqualBelow). On the large set the rings of the two
// codings are finite commutative rings (ArithmeticModulusGroups), and the
// difference, the residues and the digits, functions of two values of the
// sector type, are arguments (cone_probe.ProbeArgumentFunction).
var PrefixModulusCost = prefixModulusCostThm{family.Add(registry.ProofEntry{
	Name: "PrefixModulusCost",
	Key:  "prop_f598b1c24acbdab8",
	Reading: "The prefix of a larger modulus costs what the new digits cost. Let contexts " +
		"supply on two arithmetic values modulo N their taps at the floor and the taps of their " +
		"residues modulo P at the depth h, and let each value be its residue plus P times a " +
		"quotient. Then the cost of the prefix of modulus P · p^d at a depth U at most h on the " +
		"difference of the values is at most, as a class, the cost of the tap at the depth U on " +
		"the difference of the reductions of the two quotients modulo p^d. No condition ties N " +
		"to P · p^d: the values are those of any coding of the integers modulo N. The order U ≤ " +
		"h is what lets the known residues pay for nothing; with d = 0 the new digits are the " +
		"one letter of the integers modulo 1 and the prefix of modulus P costs nothing.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀N P d:num. " +
			"∀R Q:(prod(num, D) → ring_ops(num)). " +
			"∀χ ρ:(prod(num, D) → complex → num). " +
			"∀I:prod(real, real). " +
			"∀a h U:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀x y q₁ q₂:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, d, Q, ρ)",
			"fst(I) < snd(I)",
			"U ≤ h",
			"window_context(jet_system(𝒥), C)",
			"«value»(x)",
			"«value»(y)",
			"«value»(q₁)",
			"«value»(q₂)",
			"window_supplied(jet_system(𝒥), C, «tap»(a), x)",
			"window_supplied(jet_system(𝒥), C, «tap»(a), y)",
			"window_supplied(jet_system(𝒥), C, «tap»(a + h), «residue»(x))",
			"window_supplied(jet_system(𝒥), C, «tap»(a + h), «residue»(y))",
			"«split»(x, q₁) ∈ jet_system(𝒥).filter",
			"«split»(y, q₂) ∈ jet_system(𝒥).filter",
		},
		Conclusion: "ultra_below(jet_system(𝒥).filter, " +
			"    window_cost(jet_system(𝒥), " +
			"        C, " +
			"        λz:prod(num, D). " +
			"            prefix_probe(window_field(jet_system(𝒥), z), " +
			"                additive_group(R(z)), " +
			"                P * 𝒥.prime ^ d, " +
			"                I, " +
			"                a, " +
			"                a + U), " +
			"        λz:prod(num, D). λw:(num → num). R(z).sub(x(z, w), y(z, w))), " +
			"    window_cost(jet_system(𝒥), " +
			"        C, " +
			"        λz:prod(num, D). " +
			"            probe_tap(window_field(jet_system(𝒥), z), " +
			"                additive_group(Q(z)), " +
			"                I, " +
			"                depth_site(a + U)), " +
			"        «digits»))",
		Abbrev: Abbrev{
			{Name: "residue", Text: "λv:(prod(num, D) → (num → num) → num). λz:prod(num, D). λw:(num → num). " +
				"    prefix_quotient_map(additive_group(R(z)), P, v(z, w))"},
			{Name: "split", Text: "λv s:(prod(num, D) → (num → num) → num). " +
				"    {z:prod(num, D) | " +
				"        ∀w:(num → num). " +
				"            w ∈ cone_assignments(C(z)) ⇒ " +
				"            v(z, w) = " +
				"            R(z).add(prefix_quotient_map(additive_group(R(z)), P, v(z, w)), " +
				"                monoid_pow(R(z).add, R(z).zero, s(z, w), P))}"},
			{Name: "digits", Text: "λz:prod(num, D). λw:(num → num). " +
				"    Q(z).sub(arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₁(z, w)), " +
				"        arithmetic_reduction(𝒥.field, χ(z), ρ(z), q₂(z, w)))"},
			{Name: "modular", Text: "{z:prod(num, D) | " +
				"    ring_homomorphism(nf_integers(𝒥.field), R(z), χ(z)) ∧ " +
				"    finite(R(z).carrier) ∧ " +
				"    image(χ(z), nf_integers(𝒥.field).carrier) = R(z).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(𝒥.field).carrier ⇒ " +
				"        (χ(z, t) = R(z).zero ⇔ " +
				"            (∃s:complex. s ∈ nf_integers(𝒥.field).carrier ∧ t = complex_of_real(&N) * s)))}"},
			{Name: "reduced", Text: "{z:prod(num, D) | " +
				"    ring_homomorphism(nf_integers(𝒥.field), Q(z), ρ(z)) ∧ " +
				"    finite(Q(z).carrier) ∧ " +
				"    image(ρ(z), nf_integers(𝒥.field).carrier) = Q(z).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(𝒥.field).carrier ⇒ " +
				"        (ρ(z, t) = Q(z).zero ⇔ " +
				"            (∃s:complex. " +
				"                s ∈ nf_integers(𝒥.field).carrier ∧ t = complex_of_real(&𝒥.prime ^ d) * s)))}"},
			{Name: "finite rings", Text: "λS:(prod(num, D) → ring_ops(num)). " +
				"    {z:prod(num, D) | " +
				"        comm_ring_on(S(z)) ∧ " +
				"        finite(S(z).carrier) ∧ " +
				"        abelian_group_on(additive_group(S(z))) ∧ " +
				"        finite(additive_group(S(z)).carrier)}"},
			{Name: "argument", Text: "λv:(prod(num, D) → (num → num) → num). " +
				"    {z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))}"},
			{Name: "meet", Text: "«modular» ∩ " +
				"«reduced» ∩ " +
				"«finite rings»(R) ∩ " +
				"«finite rings»(Q) ∩ " +
				"«argument»(x) ∩ " +
				"«argument»(y) ∩ " +
				"«argument»(q₁) ∩ " +
				"«argument»(q₂)"},
			{Name: "sector and group", Text: "{z:prod(num, D) | " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier)}"},
			{Name: "quotient", Text: "λz:prod(num, D). prefix_quotient(additive_group(R(z)), P * 𝒥.prime ^ d)"},
			{Name: "projection", Text: "λz:prod(num, D). " +
				"    prefix_quotient_map(additive_group(R(z)), P * 𝒥.prime ^ d)"},
			{Name: "quotient tap", Text: "λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), «quotient»(z), I, depth_site(a + U))"},
			{Name: "digits tap", Text: "λz:prod(num, D). " +
				"    probe_tap(window_field(jet_system(𝒥), z), additive_group(Q(z)), I, depth_site(a + U))"},
			{Name: "quotient fit", Text: "{z:prod(num, D) | " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(«quotient»(z)) ∧ " +
				"    finite(«quotient»(z).carrier) ∧ " +
				"    depth_site(a + U) ∈ vec_plane}"},
			{Name: "difference", Text: "λz:prod(num, D). λw:(num → num). R(z).sub(x(z, w), y(z, w))"},
			{Name: "class", Text: "λz:prod(num, D). λw:(num → num). " +
				"    «projection»(z, R(z).sub(x(z, w), y(z, w)))"},
			{Name: "prefix pull", Text: "λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        «projection»(z), " +
				"        additive_group(R(z)), " +
				"        depth_site(a), " +
				"        «quotient tap»(z))"},
			{Name: "cost", Text: "λF:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λf:(prod(num, D) → (num → num) → num). " +
				"λz:prod(num, D). " +
				"    probe_cost(window_field(jet_system(𝒥), z), window_price(jet_system(𝒥), z), C(z), F(z), f(z))"},
			{Name: "pair", Text: "λs t:(prod(num, D) → (num → num) → num). " +
				"λj:num. " +
				"λz:prod(num, D). " +
				"λw:(num → num). " +
				"    COND(j = 0, s(z, w), t(z, w))"},
			{Name: "readings", Text: "λj:num. λz:prod(num, D). λw:(num → num). " +
				"    COND(j = 0, «residue»(x, z, w), COND(j = 1, «residue»(y, z, w), «digits»(z, w)))"},
			{Name: "groups", Text: "λj:num. λz:prod(num, D). " +
				"    COND(j = 2, additive_group(Q(z)), additive_group(R(z)))"},
			{Name: "fits pair", Text: "λz:prod(num, D). " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(R(z).carrier) ∧ " +
				"    depth_site(a) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < 2 ⇒ " +
				"        abelian_group_on(additive_group(R(z))) ∧ " +
				"        finite(R(z).carrier) ∧ " +
				"        depth_site(a) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(a, k) - depth_site(a, k)) ∈ sector_rear_cone(I)) ∧ " +
				"    (∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ «difference»(z, u) ∈ R(z).carrier) ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(C(z)) ∧ " +
				"        v ∈ cone_assignments(C(z)) ∧ " +
				"        (∀j:num. j < 2 ⇒ «pair»(x, y, j, z, u) = «pair»(x, y, j, z, v)) ⇒ " +
				"        «difference»(z, u) = «difference»(z, v))"},
			{Name: "fits class", Text: "λz:prod(num, D). " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(«quotient»(z)) ∧ " +
				"    finite(«quotient»(z).carrier) ∧ " +
				"    depth_site(a + U) ∈ vec_plane ∧ " +
				"    (∀j:num. " +
				"        j < suc(2) ⇒ " +
				"        abelian_group_on(«groups»(j, z)) ∧ " +
				"        finite(«groups»(j, z).carrier) ∧ " +
				"        depth_site(a + U) ∈ vec_plane ∧ " +
				"        (λk:num. depth_site(a + U, k) - depth_site(a + U, k)) ∈ sector_rear_cone(I)) ∧ " +
				"    (∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ «class»(z, u) ∈ «quotient»(z).carrier) ∧ " +
				"    (∀u v:(num → num). " +
				"        u ∈ cone_assignments(C(z)) ∧ " +
				"        v ∈ cone_assignments(C(z)) ∧ " +
				"        (∀j:num. j < suc(2) ⇒ «readings»(j, z, u) = «readings»(j, z, v)) ⇒ " +
				"        «class»(z, u) = «class»(z, v))"},
			{Name: "splits", Text: "λz:prod(num, D). " +
				"    (∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ " +
				"        x(z, w) = " +
				"        R(z).add(prefix_quotient_map(additive_group(R(z)), P, x(z, w)), " +
				"            monoid_pow(R(z).add, R(z).zero, q₁(z, w), P))) ∧ " +
				"    (∀w:(num → num). " +
				"        w ∈ cone_assignments(C(z)) ⇒ " +
				"        y(z, w) = " +
				"        R(z).add(prefix_quotient_map(additive_group(R(z)), P, y(z, w)), " +
				"            monoid_pow(R(z).add, R(z).zero, q₂(z, w), P)))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		N, P, d *Expr[Nat],
		R, Q *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ, ρ *Arrow2[Prod[Nat, D], Complex, Nat],
		I *Expr[Prod[Real, Real]],
		a, h, U *Expr[Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		x, y, q1, q2 *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, modulus, quotientCoding, sector, atMost, context,
		valueX, valueY, valueQ1, valueQ2,
		floorX, floorY, residueX, residueY, splitX, splitY Fact,
	) {
		system := arg.Have(
			"the jet frame is a limit system",
			"probe_limit_system(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)))",
			By(frame, arithmetic_jet.JetFrameLimitSystem))
		ultra := arg.Have(
			"its indices carry an ultrafilter",
			"ultra_on(jet_system(𝒥).filter)",
			By(system, probe_limit.ProbeLimitSystemDef))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		host := arg.Have(
			"the field of the frame is a host",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		filter := arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter")
		superset := At(ultrafilter.UltraOnDef.Inst[Prod[Nat, D]](), filter)
		field := arg.TermAs[FieldOps[Complex]]("𝒥.field")
		codings := arg.Have(
			"almost every index carries the two codings, of the integers modulo N and modulo p^d",
			"«modular» ∈ jet_system(𝒥).filter ∧ «reduced» ∈ jet_system(𝒥).filter",
			By(modulus, quotientCoding, ArithmeticModulusDef, arithmetic_jet.ArithmeticQuotientDef))
		rings := arg.Have(
			"and, for each coding, a finite commutative ring with a finite abelian additive group",
			"«finite rings»(R) ∈ jet_system(𝒥).filter ∧ «finite rings»(Q) ∈ jet_system(𝒥).filter",
			By(
				ultra,
				modulus,
				arg.Have(
					"the coding of the quotients is a coding modulo the integer p^d",
					"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ d, Q, ρ)",
					By(quotientCoding, ArithmeticQuotientModulus)),
				ArithmeticModulusGroups.At(filter, field, N, R, χ),
				ArithmeticModulusGroups.At(filter, field, arg.TermAs[Nat]("𝒥.prime ^ d"), Q, ρ)))
		arguments := arg.Have(
			"and has the four values as arguments",
			"«argument»(x) ∈ jet_system(𝒥).filter ∧ "+
				"«argument»(y) ∈ jet_system(𝒥).filter ∧ "+
				"«argument»(q₁) ∈ jet_system(𝒥).filter ∧ "+
				"«argument»(q₂) ∈ jet_system(𝒥).filter",
			By(valueX, valueY, valueQ1, valueQ2, probe_limit.ProbeLimitArgumentDef))
		meetLarge := arg.Have(
			"so the indices with all of these form a large set",
			"«meet» ∈ jet_system(𝒥).filter",
			By(
				ultra,
				arg.Have(
					"the two codings and their finite rings hold together on a large set",
					"«modular» ∩ «reduced» ∩ «finite rings»(R) ∩ «finite rings»(Q) ∈ jet_system(𝒥).filter",
					By(ultra, codings, rings, ultrafilter.UltraOnDef)),
				arguments,
				ultrafilter.UltraOnDef))
		quotientGroup := arg.Have(
			"the quotient of a finite abelian additive group of R by the "+
				"multiples of P · p^d is a finite abelian group under the quotient map",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"abelian_group_on(additive_group(R(z)))",
					"finite(additive_group(R(z)).carrier)",
				},
				Conclusion: "group_homomorphism(additive_group(R(z)), «quotient»(z), «projection»(z)) ∧ " +
					"abelian_group_on(«quotient»(z)) ∧ " +
					"finite(«quotient»(z).carrier)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				finiteAbelian := b.Assume()
				b.Show(
					"it is the quotient of a finite abelian group on letters by its multiples of an integer",
					By(
						finiteAbelian,
						PrefixQuotientGroup.At(
							b.TermAs[GroupOps[Nat]]("additive_group(R(z))"),
							b.TermAs[Nat]("P * 𝒥.prime ^ d"))))
			}))
		pairTypes := arg.Have(
			"the list of two values of the sector type has each of its entries of the sector type",
			Statement{
				Binders: "∀z:prod(num, D). ∀s t:(prod(num, D) → (num → num) → num).",
				Hypotheses: []string{
					"cone_type(C(z), I, s(z))",
					"cone_type(C(z), I, t(z))",
				},
				Conclusion: "∀j:num. j < 2 ⇒ cone_type(C(z), I, «pair»(s, t, j, z))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.FixAs[Fun[Prod[Nat, D], Fun[Fun[Nat, Nat], Nat]]]("s")
				b.FixAs[Fun[Prod[Nat, D], Fun[Fun[Nat, Nat], Nat]]]("t")
				types := b.Conjuncts(
					b.Assume(),
					"s is of the sector type",
					"t is of the sector type")
				b.FixAs[Nat]("j")
				b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first of the list is s",
					func(c *Argument, first Fact) {
						c.Show(
							"which is of the sector type",
							By(first, types[0]))
					})
				b.Otherwise(
					"the other is t",
					func(c *Argument, second Fact) {
						c.Show(
							"which is of the sector type",
							By(second, types[1]))
					})
			}))
		pairValued := arg.Have(
			"where R is a finite commutative ring and x, y are arguments, their "+
				"difference and residues are arguments and the pair fits a function tap",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"abelian_group_on(additive_group(R(z)))",
					"finite(R(z).carrier)",
					"comm_ring_on(R(z))",
					"probe_argument(C(z), additive_group(R(z)), I, x(z))",
					"probe_argument(C(z), additive_group(R(z)), I, y(z))",
				},
				Conclusion: "probe_argument(C(z), additive_group(R(z)), I, «difference»(z)) ∧ " +
					"probe_argument(C(z), additive_group(R(z)), I, «residue»(x, z)) ∧ " +
					"probe_argument(C(z), additive_group(R(z)), I, «residue»(y, z)) ∧ " +
					"«fits pair»(z)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Prod[Nat, D]]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"the additive group is abelian",
					"R is finite",
					"R is a commutative ring",
					"x is an argument",
					"y is an argument")
				abelian, finite, ring, argX, argY := facts[0], facts[1], facts[2], facts[3], facts[4]
				read := b.Conjuncts(
					b.Have(
						"x and y are of the sector type and read in R",
						"cone_type(C(z), I, x(z)) ∧ "+
							"(∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ x(z, u) ∈ R(z).carrier) ∧ "+
							"cone_type(C(z), I, y(z)) ∧ "+
							"(∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ y(z, u) ∈ R(z).carrier)",
						By(argX, argY, cone_probe.ProbeArgumentDef, module_record.AdditiveGroupDef)),
					"x is of the sector type",
					"x reads in R",
					"y is of the sector type",
					"y reads in R")
				typeX, inX, typeY, inY := read[0], read[1], read[2], read[3]
				types := b.Have(
					"x and y, listed, are each of the sector type",
					"∀j:num. j < 2 ⇒ cone_type(C(z), I, «pair»(x, y, j, z))",
					By(typeX, typeY, pairTypes.At(z, x, y)))
				differenceIn := b.Have(
					"the difference reads in R",
					"∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ «difference»(z, u) ∈ R(z).carrier",
					By(inX, inY, ring, comm_ring.SubIn.Read(ring)))
				residuesIn := b.Have(
					"and so do the residues, representatives of the classes modulo the multiples of P",
					Statement{
						Binders:    "∀u:(num → num).",
						Hypotheses: []string{"u ∈ cone_assignments(C(z))"},
						Conclusion: "«residue»(x, z, u) ∈ R(z).carrier ∧ «residue»(y, z, u) ∈ R(z).carrier",
					},
					By(inX, inY, abelian, PrefixRepresentativeSplit, module_record.AdditiveGroupDef))
				function := b.Have(
					"the difference and the residues take one value at two assignments where x and y do",
					Statement{
						Binders: "∀u v:(num → num).",
						Hypotheses: []string{
							"u ∈ cone_assignments(C(z))",
							"v ∈ cone_assignments(C(z))",
							"∀j:num. j < 2 ⇒ «pair»(x, y, j, z, u) = «pair»(x, y, j, z, v)",
						},
						Conclusion: "«difference»(z, u) = «difference»(z, v) ∧ " +
							"«residue»(x, z, u) = «residue»(x, z, v) ∧ " +
							"«residue»(y, z, u) = «residue»(y, z, v)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("u")
						c.FixAs[Fun[Nat, Nat]]("v")
						agree := c.Conjuncts(
							c.Assume(),
							"u is an assignment",
							"v is an assignment",
							"the listed values agree")
						c.Show(
							"the list reads x at 0 and y at 1",
							ByArith(Normalized, agree[2].At(c.TermAs[Nat]("0")), agree[2].At(c.TermAs[Nat]("1"))))
					}))
				cone := b.TermAs[ConeContext[windowCell]]("C(z)")
				group := b.TermAs[GroupOps[Nat]]("additive_group(R(z))")
				pair := b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «pair»(x, y, j, z)")
				pairArguments := b.Have(
					"so the three, functions of two values of the sector type with values in R, are arguments",
					"probe_argument(C(z), additive_group(R(z)), I, «difference»(z)) ∧ "+
						"probe_argument(C(z), additive_group(R(z)), I, «residue»(x, z)) ∧ "+
						"probe_argument(C(z), additive_group(R(z)), I, «residue»(y, z))",
					By(
						types,
						differenceIn,
						residuesIn,
						function,
						module_record.AdditiveGroupDef,
						cone_probe.ProbeArgumentFunction.At(
							cone,
							b.TermAs[Nat]("2"),
							group,
							I,
							pair,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«difference»(z)")),
						cone_probe.ProbeArgumentFunction.At(
							cone,
							b.TermAs[Nat]("2"),
							group,
							I,
							pair,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«residue»(x, z)")),
						cone_probe.ProbeArgumentFunction.At(
							cone,
							b.TermAs[Nat]("2"),
							group,
							I,
							pair,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«residue»(y, z)"))))
				groups := b.Have(
					"both listed values lie in the finite abelian group, at the floor, which is its own rear drop",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < 2"},
						Conclusion: "abelian_group_on(additive_group(R(z))) ∧ " +
							"finite(R(z).carrier) ∧ " +
							"depth_site(a) ∈ vec_plane ∧ " +
							"(λk:num. depth_site(a, k) - depth_site(a, k)) ∈ sector_rear_cone(I)",
					},
					By(
						abelian,
						finite,
						plane_sector.SectorRearConeSelf.At(I, b.TermAs[Fun[Nat, Real]]("depth_site(a)")),
						plane_sector.DepthSiteInPlane.At(a)))
				b.Show(
					"and the pair fits: a sector of positive length, the group of R "+
						"at the floor, and x − y a function of the pair with values in R",
					By(
						pairArguments,
						sector,
						abelian,
						finite,
						groups,
						differenceIn,
						function,
						plane_sector.DepthSiteInPlane.At(a)))
			}))
		digitsValued := arg.Have(
			"where χ is onto R, ρ a homomorphism of rings into the commutative "+
				"ring Q and the quotients are arguments, the digits are an argument",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"image(χ(z), nf_integers(𝒥.field).carrier) = R(z).carrier",
					"ring_homomorphism(nf_integers(𝒥.field), Q(z), ρ(z))",
					"comm_ring_on(Q(z))",
					"probe_argument(C(z), additive_group(R(z)), I, q₁(z))",
					"probe_argument(C(z), additive_group(R(z)), I, q₂(z))",
				},
				Conclusion: "probe_argument(C(z), additive_group(Q(z)), I, «digits»(z))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Prod[Nat, D]]("z")
				facts := b.Conjuncts(
					b.Assume(),
					"χ is onto R",
					"ρ is a ring homomorphism",
					"Q is a commutative ring",
					"q₁ is an argument",
					"q₂ is an argument")
				ontoR, homQ, ringQ, argQ1, argQ2 := facts[0], facts[1], facts[2], facts[3], facts[4]
				read := b.Conjuncts(
					b.Have(
						"the quotients are of the sector type and read in R",
						"cone_type(C(z), I, q₁(z)) ∧ "+
							"(∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ q₁(z, u) ∈ R(z).carrier) ∧ "+
							"cone_type(C(z), I, q₂(z)) ∧ "+
							"(∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ q₂(z, u) ∈ R(z).carrier)",
						By(argQ1, argQ2, cone_probe.ProbeArgumentDef, module_record.AdditiveGroupDef)),
					"q₁ is of the sector type",
					"q₁ reads in R",
					"q₂ is of the sector type",
					"q₂ reads in R")
				typeQ1, inQ1, typeQ2, inQ2 := read[0], read[1], read[2], read[3]
				types := b.Have(
					"q₁ and q₂, listed, are each of the sector type",
					"∀j:num. j < 2 ⇒ cone_type(C(z), I, «pair»(q₁, q₂, j, z))",
					By(typeQ1, typeQ2, pairTypes.At(z, q1, q2)))
				reductions := b.Have(
					"the reduction modulo p^d of a letter of R is a letter of Q",
					"∀q:num. q ∈ R(z).carrier ⇒ arithmetic_reduction(𝒥.field, χ(z), ρ(z), q) ∈ Q(z).carrier",
					Derive(func(c *Argument) {
						q := c.FixAs[Nat]("q")
						letter := c.Assume()
						t, lift := c.UnpackAs[Complex](
							GroupPremises(
								ontoR,
								letter,
								ArithmeticReductionLift.At(
									field,
									c.TermAs[RingOps[Nat]]("R(z)"),
									c.TermAs[Fun[Complex, Nat]]("χ(z)"),
									c.TermAs[Fun[Complex, Nat]]("ρ(z)"),
									q)),
							"t")
						c.Show(
							"it is ρ at an integer t with the letter, and ρ carries the integers into Q",
							By(lift, ring_homomorphism.MapIn.Read(homQ).AsFact().At(t)))
					}))
				digitsIn := b.Have(
					"so the digits, differences in Q of reductions, read in Q",
					"∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ «digits»(z, u) ∈ Q(z).carrier",
					By(inQ1, inQ2, reductions, ringQ, comm_ring.SubIn.Read(ringQ)))
				function := b.Have(
					"and take one value at two assignments where q₁ and q₂ do",
					Statement{
						Binders: "∀u v:(num → num).",
						Hypotheses: []string{
							"u ∈ cone_assignments(C(z))",
							"v ∈ cone_assignments(C(z))",
							"∀j:num. j < 2 ⇒ «pair»(q₁, q₂, j, z, u) = «pair»(q₁, q₂, j, z, v)",
						},
						Conclusion: "«digits»(z, u) = «digits»(z, v)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("u")
						c.FixAs[Fun[Nat, Nat]]("v")
						agree := c.Conjuncts(
							c.Assume(),
							"u is an assignment",
							"v is an assignment",
							"the listed values agree")
						c.Show(
							"the list reads q₁ at 0 and q₂ at 1",
							ByArith(Normalized, agree[2].At(c.TermAs[Nat]("0")), agree[2].At(c.TermAs[Nat]("1"))))
					}))
				b.Show(
					"a function of two values of the sector type with values in the additive group of Q is an argument",
					By(
						types,
						digitsIn,
						function,
						module_record.AdditiveGroupDef,
						cone_probe.ProbeArgumentFunction.At(
							b.TermAs[ConeContext[windowCell]]("C(z)"),
							b.TermAs[Nat]("2"),
							b.TermAs[GroupOps[Nat]]("additive_group(Q(z))"),
							I,
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «pair»(q₁, q₂, j, z)"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«digits»(z)"))))
			}))
		pairIncluded := arg.Conjuncts(
			arg.Have(
				"so, on the large set, the difference and the residues are arguments",
				"«meet» ⊆ {z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «difference»(z))} ∧ "+
					"«meet» ⊆ {z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «residue»(x, z))} ∧ "+
					"«meet» ⊆ {z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «residue»(y, z))}",
				BySets(pairValued)),
			"the difference is an argument",
			"the residue of x is an argument",
			"the residue of y is an argument")
		digitsIncluded := arg.Have(
			"and so are the digits",
			"«meet» ⊆ {z:prod(num, D) | probe_argument(C(z), additive_group(Q(z)), I, «digits»(z))}",
			BySets(digitsValued))
		fitsIncluded := arg.Conjuncts(
			arg.Have(
				"the sector has positive length and the group is finite "+
					"abelian, and the quotient map and the floor fit a pull",
				"«meet» ⊆ «sector and group» ∧ "+
					"«meet» ⊆ "+
					"{z:prod(num, D) | "+
					"    abelian_group_on(additive_group(R(z))) ∧ "+
					"    finite(additive_group(R(z)).carrier) ∧ "+
					"    group_homomorphism(additive_group(R(z)), «quotient»(z), «projection»(z)) ∧ "+
					"    depth_site(a) ∈ vec_plane}",
				BySets(quotientGroup, sector, plane_sector.DepthSiteInPlane.At(a))),
			"the sector and the group fit a tap",
			"the group and the quotient map fit a pull")
		quotientIncluded := arg.Have(
			"and the sector, the finite abelian quotient and the depth U fit a tap",
			"«meet» ⊆ «quotient fit»",
			BySets(quotientGroup, sector, plane_sector.DepthSiteInPlane.At(arg.TermAs[Real]("a + U"))))
		differenceLarge := arg.Have(
			"the difference is an argument on a large set",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «difference»(z))} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, meetLarge, pairIncluded[0], superset))
		residueXLarge := arg.Have(
			"and so is the residue of x",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «residue»(x, z))} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, meetLarge, pairIncluded[1], superset))
		residueYLarge := arg.Have(
			"and the residue of y",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, «residue»(y, z))} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, meetLarge, pairIncluded[2], superset))
		digitsLarge := arg.Have(
			"and the digits",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(Q(z)), I, «digits»(z))} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, meetLarge, digitsIncluded, superset))
		sectorGroup := arg.Have(
			"the sector has positive length and the group is finite abelian on a large set",
			"«sector and group» ∈ jet_system(𝒥).filter",
			By(ultra, meetLarge, fitsIncluded[0], superset))
		pullFit := arg.Have(
			"and the group, the quotient map and the floor fit a pull on a large set",
			"{z:prod(num, D) | "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    group_homomorphism(additive_group(R(z)), «quotient»(z), «projection»(z)) ∧ "+
				"    depth_site(a) ∈ vec_plane} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, meetLarge, fitsIncluded[1], superset))
		quotientTapOn := arg.Have(
			"so the tap of the quotient at the depth U is a probe of the limit",
			"probe_limit_on(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    «quotient», "+
				"    λz:prod(num, D). I, "+
				"    «quotient tap»)",
			By(
				system,
				arg.Have(
					"the sector, the quotient and the depth U fit a tap on a large set",
					"«quotient fit» ∈ jet_system(𝒥).filter",
					By(ultra, meetLarge, quotientIncluded, superset)),
				probe_limit.ProbeLimitTapOn.At(
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("«quotient»"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a + U)"))))
		values := arg.Conjuncts(
			arg.Have(
				"and the difference, the residues and the digits are arguments of the limit",
				"«value»(«difference») ∧ "+
					"«value»(«residue»(x)) ∧ "+
					"«value»(«residue»(y)) ∧ "+
					"probe_limit_argument(jet_system(𝒥).filter, "+
					"    C, "+
					"    λz:prod(num, D). additive_group(Q(z)), "+
					"    λz:prod(num, D). I, "+
					"    «digits»)",
				By(differenceLarge, residueXLarge, residueYLarge, digitsLarge, probe_limit.ProbeLimitArgumentDef)),
			"the difference",
			"the residue of x",
			"the residue of y",
			"the digits")
		supplies := arg.Conjuncts(
			arg.Have(
				"the supplies of the window are supplies of the limit",
				"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a), "+
					"    x) ∧ "+
					"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a), "+
					"    y) ∧ "+
					"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a + h), "+
					"    «residue»(x)) ∧ "+
					"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a + h), "+
					"    «residue»(y))",
				By(floorX, floorY, residueX, residueY, tensor_window.WindowSuppliedDef)),
			"x at the floor",
			"y at the floor",
			"the residue of x at the depth h",
			"the residue of y at the depth h")
		pairList := arg.Have(
			"x and y, listed, are arguments whose taps at the floor are supplied",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2"},
				Conclusion: "«value»(«pair»(x, y, j)) ∧ " +
					"probe_limit_supplied(jet_system(𝒥).filter, " +
					"    window_field(jet_system(𝒥)), " +
					"    window_valuation(jet_system(𝒥)), " +
					"    window_price(jet_system(𝒥)), " +
					"    C, " +
					"    «tap»(a), " +
					"    «pair»(x, y, j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first of the list is x",
					func(c *Argument, first Fact) {
						c.Show(
							"x is an argument tapped at the floor",
							By(first, valueX, supplies[0]))
					})
				b.Otherwise(
					"the other is y",
					func(c *Argument, second Fact) {
						c.Show(
							"y is an argument tapped at the floor",
							By(second, valueY, supplies[1]))
					})
			}))
		pairFit := arg.Have(
			"so the pair fits on a large set",
			"{z:prod(num, D) | «fits pair»(z)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				meetLarge,
				arg.Have(
					"the large set lies in the fit: its clauses are quantified, so it is taken whole at one index",
					"«meet» ⊆ {z:prod(num, D) | «fits pair»(z)}",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(set_basic.SubsetDef)))
						z := b.FixAs[Prod[Nat, D]]("z")
						inMeet := b.Assume()
						clauses := b.Have(
							"the index carries a finite commutative ring and x and y as arguments",
							"abelian_group_on(additive_group(R(z))) ∧ "+
								"finite(R(z).carrier) ∧ "+
								"comm_ring_on(R(z)) ∧ "+
								"probe_argument(C(z), additive_group(R(z)), I, x(z)) ∧ "+
								"probe_argument(C(z), additive_group(R(z)), I, y(z))",
							BySets(inMeet))
						fit := b.Have(
							"so the pair fits there",
							"«fits pair»(z)",
							By(pairValued.At(z), clauses))
						b.Show(
							"which puts the index in the set of the indices where the pair fits",
							BySets(fit))
					})),
				superset))
		differenceFloor := arg.Have(
			"the difference x − y is tapped at the floor: it is a function of two values tapped there",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «tap»(a), "+
				"    «difference»)",
			By(
				system,
				contexts,
				pairFit,
				pairList,
				At(
					probe_limit.ProbeLimitTapFunctionSupplied,
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("λz:prod(num, D). λj:num. additive_group(R(z))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun3[Prod[Nat, D], Nat, Nat, Real]]("λz:prod(num, D). λj:num. depth_site(a)"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					arg.TermAs[Fun3[Prod[Nat, D], Nat, Fun[Nat, Nat], Nat]](
						"λz:prod(num, D). λj:num. «pair»(x, y, j, z)"),
					arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«difference»"))))
		heightAtMost := arg.Have(
			"U being at most h, the height a + U is at most the height a + h",
			"a + U ≤ a + h",
			ByArith(atMost))
		residueTaps := arg.Conjuncts(
			arg.Have(
				"the residues, tapped at the depth h, are tapped at the depth U, which is at most h",
				"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a + U), "+
					"    «residue»(x)) ∧ "+
					"probe_limit_supplied(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    C, "+
					"    «tap»(a + U), "+
					"    «residue»(y))",
				By(
					system,
					contexts,
					sectorGroup,
					heightAtMost,
					values[1],
					values[2],
					supplies[2],
					supplies[3],
					At(
						probe_limit.ProbeLimitTapShallower,
						filter,
						arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
						arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
						arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
							"window_price(jet_system(𝒥))"),
						C,
						arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
						arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
						arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«residue»(x)"),
						arg.TermAs[Real]("a + U"),
						arg.TermAs[Real]("a + h")),
					At(
						probe_limit.ProbeLimitTapShallower,
						filter,
						arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
						arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
						arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
							"window_price(jet_system(𝒥))"),
						C,
						arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
						arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
						arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«residue»(y)"),
						arg.TermAs[Real]("a + U"),
						arg.TermAs[Real]("a + h")))),
			"the residue of x at the depth U",
			"the residue of y at the depth U")
		classIncluded := arg.Have(
			"where x and y split, the large set lies in the fit of the class: "+
				"its clauses are quantified, so it is taken whole at one index",
			"«meet» ∩ «split»(x, q₁) ∩ «split»(y, q₂) ⊆ {z:prod(num, D) | «fits class»(z)}",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(set_basic.SubsetDef)))
				z := b.FixAs[Prod[Nat, D]]("z")
				inside := b.Assume()
				facts := b.Conjuncts(
					b.Have(
						"the index carries the two codings, finite rings, the four arguments and the two splittings",
						"ring_homomorphism(nf_integers(𝒥.field), R(z), χ(z)) ∧ "+
							"finite(R(z).carrier) ∧ "+
							"image(χ(z), nf_integers(𝒥.field).carrier) = R(z).carrier ∧ "+
							"ring_homomorphism(nf_integers(𝒥.field), Q(z), ρ(z)) ∧ "+
							"(∀t:complex. "+
							"    t ∈ nf_integers(𝒥.field).carrier ⇒ "+
							"    (ρ(z, t) = Q(z).zero ⇔ "+
							"        (∃s:complex. "+
							"            s ∈ nf_integers(𝒥.field).carrier ∧ t = complex_of_real(&𝒥.prime ^ d) * s))) ∧ "+
							"comm_ring_on(R(z)) ∧ "+
							"abelian_group_on(additive_group(R(z))) ∧ "+
							"finite(additive_group(R(z)).carrier) ∧ "+
							"abelian_group_on(additive_group(Q(z))) ∧ "+
							"finite(additive_group(Q(z)).carrier) ∧ "+
							"probe_argument(C(z), additive_group(R(z)), I, x(z)) ∧ "+
							"probe_argument(C(z), additive_group(R(z)), I, y(z)) ∧ "+
							"probe_argument(C(z), additive_group(R(z)), I, q₁(z)) ∧ "+
							"probe_argument(C(z), additive_group(R(z)), I, q₂(z)) ∧ "+
							"«splits»(z)",
						BySets(inside)),
					"χ is a ring homomorphism",
					"R is finite",
					"χ is onto R",
					"ρ is a ring homomorphism",
					"with kernel the multiples of p^d",
					"R is a commutative ring",
					"the additive group of R is abelian",
					"the additive group of R is finite",
					"the additive group of Q is abelian",
					"the additive group of Q is finite",
					"x is an argument",
					"y is an argument",
					"q₁ is an argument",
					"q₂ is an argument",
					"x splits",
					"y splits")
				homR, finiteR, ontoR, homQ, kernelQ := facts[0], facts[1], facts[2], facts[3], facts[4]
				ring, abelianR, finiteGroupR, abelianQ, finiteGroupQ :=
					facts[5], facts[6], facts[7], facts[8], facts[9]
				argX, argY, argQ1, argQ2, splitsX, splitsY :=
					facts[10], facts[11], facts[12], facts[13], facts[14], facts[15]
				quotient := b.Conjuncts(
					b.Have(
						"the quotient by the multiples of P · p^d is a finite abelian group under the quotient map",
						"group_homomorphism(additive_group(R(z)), «quotient»(z), «projection»(z)) ∧ "+
							"abelian_group_on(«quotient»(z)) ∧ "+
							"finite(«quotient»(z).carrier)",
						By(abelianR, finiteGroupR, quotientGroup.At(z))),
					"the quotient map is a homomorphism",
					"the quotient is abelian",
					"the quotient is finite")
				projection, abelianQuotient, finiteQuotient := quotient[0], quotient[1], quotient[2]
				depthSelf := plane_sector.SectorRearConeSelf.At(I, b.TermAs[Fun[Nat, Real]]("depth_site(a + U)"))
				depthInPlane := plane_sector.DepthSiteInPlane.At(b.TermAs[Real]("a + U"))
				groups := b.Have(
					"the suc(2) listed groups are finite abelian at the depth U, its own rear drop",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"j < suc(2)"},
						Conclusion: "abelian_group_on(«groups»(j, z)) ∧ " +
							"finite(«groups»(j, z).carrier) ∧ " +
							"depth_site(a + U) ∈ vec_plane ∧ " +
							"(λk:num. depth_site(a + U, k) - depth_site(a + U, k)) ∈ sector_rear_cone(I)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						c.Assume()
						c.Cases(c.Term("j = 2"))
						c.When(
							"the last listed group is the additive group of Q",
							func(e *Argument, last Fact) {
								e.Do(last.Rw())
								e.Show(
									"which is finite abelian",
									By(abelianQ, finiteGroupQ, depthSelf, depthInPlane))
							})
						c.Otherwise(
							"the first two are the additive group of R",
							func(e *Argument, notLast Fact) {
								e.Show(
									"which is finite abelian",
									By(notLast, abelianR, finiteGroupR, depthSelf, depthInPlane))
							})
					}))
				read := b.Have(
					"the four values read in R",
					Statement{
						Binders:    "∀u:(num → num).",
						Hypotheses: []string{"u ∈ cone_assignments(C(z))"},
						Conclusion: "x(z, u) ∈ R(z).carrier ∧ " +
							"y(z, u) ∈ R(z).carrier ∧ " +
							"q₁(z, u) ∈ R(z).carrier ∧ " +
							"q₂(z, u) ∈ R(z).carrier",
					},
					By(argX, argY, argQ1, argQ2, cone_probe.ProbeArgumentDef, module_record.AdditiveGroupDef))
				class := b.Have(
					"so the difference reads in R and its class in the quotient",
					"∀u:(num → num). u ∈ cone_assignments(C(z)) ⇒ «class»(z, u) ∈ «quotient»(z).carrier",
					By(
						read,
						ring,
						projection,
						comm_ring.SubIn.Read(ring),
						At(
							group_homomorphism.MapIn.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()),
							b.TermAs[GroupOps[Nat]]("additive_group(R(z))"),
							b.TermAs[GroupOps[Nat]]("«quotient»(z)"),
							b.TermAs[Fun[Nat, Nat]]("«projection»(z)")),
						module_record.AdditiveGroupDef))
				function := b.Have(
					"and the class is a function of the residues and the digits",
					Statement{
						Binders: "∀u v:(num → num).",
						Hypotheses: []string{
							"u ∈ cone_assignments(C(z))",
							"v ∈ cone_assignments(C(z))",
							"∀j:num. j < suc(2) ⇒ «readings»(j, z, u) = «readings»(j, z, v)",
						},
						Conclusion: "«class»(z, u) = «class»(z, v)",
					},
					Derive(func(c *Argument) {
						u := c.FixAs[Fun[Nat, Nat]]("u")
						v := c.FixAs[Fun[Nat, Nat]]("v")
						agree := c.Conjuncts(
							c.Assume(),
							"u is an assignment",
							"v is an assignment",
							"the listed values agree")
						uIn, vIn, listed := agree[0], agree[1], agree[2]
						agreements := c.Have(
							"so the residues of x, the residues of y and the digits agree at u and v",
							"«residue»(x, z, u) = «residue»(x, z, v) ∧ "+
								"«residue»(y, z, u) = «residue»(y, z, v) ∧ "+
								"«digits»(z, u) = «digits»(z, v)",
							ByArith(
								Normalized,
								listed.At(c.TermAs[Nat]("0")),
								listed.At(c.TermAs[Nat]("1")),
								listed.At(c.TermAs[Nat]("2"))))
						c.Show(
							"and two differences with the same residues and the same difference "+
								"of reductions of the quotients have the same residue modulo P · p^d",
							By(
								host,
								homR,
								ontoR,
								finiteR,
								homQ,
								kernelQ,
								read.At(u),
								read.At(v),
								uIn,
								vIn,
								splitsX.At(u),
								splitsX.At(v),
								splitsY.At(u),
								splitsY.At(v),
								agreements,
								At(
									PrefixDifferenceDetermined,
									field,
									P,
									arg.TermAs[Nat]("𝒥.prime"),
									d,
									c.TermAs[RingOps[Nat]]("R(z)"),
									c.TermAs[RingOps[Nat]]("Q(z)"),
									c.TermAs[Fun[Complex, Nat]]("χ(z)"),
									c.TermAs[Fun[Complex, Nat]]("ρ(z)"),
									c.TermAs[Nat]("x(z, u)"),
									c.TermAs[Nat]("y(z, u)"),
									c.TermAs[Nat]("x(z, v)"),
									c.TermAs[Nat]("y(z, v)"),
									c.TermAs[Nat]("q₁(z, u)"),
									c.TermAs[Nat]("q₂(z, u)"),
									c.TermAs[Nat]("q₁(z, v)"),
									c.TermAs[Nat]("q₂(z, v)"))))
					}))
				fit := b.Have(
					"so the class fits a function tap of suc(2) values there: "+
						"two residues, supplied, and then the digits, paid for",
					"«fits class»(z)",
					By(sector, abelianQuotient, finiteQuotient, groups, class, function, depthInPlane))
				b.Show(
					"which puts the index in the set of the indices where the class fits",
					BySets(fit))
			}))
		classFit := arg.Have(
			"so the residues, the digits and the class fit the tap of "+
				"a function of three values at the depth U on a large set",
			"{z:prod(num, D) | «fits class»(z)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				arg.Have(
					"the indices of the large set where x and y split are large",
					"«meet» ∩ «split»(x, q₁) ∩ «split»(y, q₂) ∈ jet_system(𝒥).filter",
					By(ultra, meetLarge, splitX, splitY, superset)),
				classIncluded,
				superset))
		readingsList := arg.Have(
			"the list has suc(2) values, two supplied residues and "+
				"then the digits that are paid for, each an argument",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < suc(2)"},
				Conclusion: "probe_limit_argument(jet_system(𝒥).filter, " +
					"    C, " +
					"    «groups»(j), " +
					"    λz:prod(num, D). I, " +
					"    «readings»(j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first is the residue of x in R",
					func(c *Argument, first Fact) {
						notLast := c.Have(
							"and not the last",
							"j ≠ 2",
							ByArith(first))
						c.Show(
							"the residue of x is an argument",
							By(first, notLast, values[1]))
					})
				b.Otherwise(
					"the others are the residue of y in R and the digits in Q",
					func(c *Argument, notFirst Fact) {
						c.Cases(c.Term("j = 1"))
						c.When(
							"the second is the residue of y",
							func(e *Argument, second Fact) {
								notLast := e.Have(
									"and not the last",
									"j ≠ 2",
									ByArith(second))
								e.Show(
									"the residue of y is an argument",
									By(notFirst, second, notLast, values[2]))
							})
						c.Otherwise(
							"the last is the digits",
							func(e *Argument, notSecond Fact) {
								last := e.Have(
									"the index is 2",
									"j = 2",
									ByArith(below, notFirst, notSecond))
								e.Show(
									"the digits are an argument",
									By(last, notFirst, notSecond, values[3]))
							})
					})
			}))
		suppliedList := arg.Have(
			"and the taps of the first two, the residues at the depth U, are supplied",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 2"},
				Conclusion: "probe_limit_supplied(jet_system(𝒥).filter, " +
					"    window_field(jet_system(𝒥)), " +
					"    window_valuation(jet_system(𝒥)), " +
					"    window_price(jet_system(𝒥)), " +
					"    C, " +
					"    λz:prod(num, D). " +
					"        probe_tap(window_field(jet_system(𝒥), z), «groups»(j, z), I, depth_site(a + U)), " +
					"    «readings»(j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				b.Cases(b.Term("j = 0"))
				b.When(
					"the first is the residue of x",
					func(c *Argument, first Fact) {
						notLast := c.Have(
							"and not the last",
							"j ≠ 2",
							ByArith(first))
						c.Show(
							"its tap at the depth U is supplied",
							By(first, notLast, residueTaps[0]))
					})
				b.Otherwise(
					"the second is the residue of y",
					func(c *Argument, notFirst Fact) {
						second := c.Have(
							"the index is 1",
							"j = 1",
							ByArith(below, notFirst))
						notLast := c.Have(
							"and not the last",
							"j ≠ 2",
							ByArith(second))
						c.Show(
							"its tap at the depth U is supplied",
							By(notFirst, second, notLast, residueTaps[1]))
					})
			}))
		classCost := arg.Have(
			"so the tap of the class at the depth U costs at most the tap of the digits",
			"ultra_below(jet_system(𝒥).filter, "+
				"    «cost»(«quotient tap», «class»), "+
				"    «cost»(«digits tap», «digits»))",
			By(
				system,
				contexts,
				classFit,
				readingsList,
				suppliedList,
				At(
					probe_limit.ProbeLimitTapFunctionCost,
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, GroupOps[Nat]]]("λz:prod(num, D). λj:num. «groups»(j, z)"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("«quotient»"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun3[Prod[Nat, D], Nat, Nat, Real]]("λz:prod(num, D). λj:num. depth_site(a + U)"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a + U)"),
					arg.TermAs[Fun3[Prod[Nat, D], Nat, Fun[Nat, Nat], Nat]](
						"λz:prod(num, D). λj:num. «readings»(j, z)"),
					arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«class»"))))
		pullReading := arg.Have(
			"the cost of the prefix on the difference is the cost of the tap of the quotient on its class",
			"ultra_equal(jet_system(𝒥).filter, "+
				"    «cost»(«prefix pull», «difference»), "+
				"    «cost»(«quotient tap», «class»))",
			By(
				system,
				contexts,
				pullFit,
				quotientTapOn,
				values[0],
				differenceFloor,
				At(
					probe_limit.ProbeLimitPullReading,
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("«quotient»"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Nat]]("«projection»"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					C,
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]]("«quotient tap»"),
					arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«difference»"))))
		arg.Show(
			"window costs are probe costs, the prefix is the pull of the tap of "+
				"the quotient, and the class order carries the bound across the equality",
			Simp(Fwd(tensor_window.WindowCostDef), Fwd(PrefixProbeDef)),
			By(
				ultra,
				pullReading,
				classCost,
				At(
					probe_limit.UltraEqualBelow,
					filter,
					arg.TermAs[Fun[Prod[Nat, D], Real]]("«cost»(«prefix pull», «difference»)"),
					arg.TermAs[Fun[Prod[Nat, D], Real]]("«cost»(«quotient tap», «class»)"),
					arg.TermAs[Fun[Prod[Nat, D], Real]]("«cost»(«digits tap», «digits»)"))))
	}),
})}
