// coding.go — what a proof reads off a coding of the integers of a number
// field: on a large set of indices its rings are commutative rings with
// finite abelian additive groups, the quotient of a frame is a coding modulo
// the power of its prime, and on a coding the join of the jets of a list of
// labels is a probe of the limit, supplied on a value exactly when the floor
// tap and each jet are.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// ArithmeticModulusGroups — what a coding gives on a large set: the rings of a
// coding of the integers of E modulo m along an ultrafilter are, on a large
// set of indices, finite commutative rings whose additive groups are finite
// abelian groups. An index of the coding carries a homomorphism of rings into
// a finite ring, which is then a commutative ring with its additive group
// abelian on the same carrier, and a set that contains a large set is large.
var ArithmeticModulusGroups = arithmeticModulusGroupsThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticModulusGroups",
	Key:  "prop_8b227675c1f0d3a2",
	Reading: "What a coding gives on a large set. Along an ultrafilter, the rings of a coding of " +
		"the integers of E modulo m are, on a large set of indices, finite commutative rings whose " +
		"additive groups are finite abelian groups; the finiteness is stated of the carrier of the " +
		"ring and again of the carrier of its additive group, the same set of letters. Only the " +
		"homomorphism of rings and the finiteness of its target are read off the coding, so neither m " +
		"nor E is constrained, and the ultrafilter is what makes a set that contains a large set large.",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀E:field_ops(complex). " +
			"∀m:num. " +
			"∀R:(D → ring_ops(num)). " +
			"∀σ:(D → complex → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"arithmetic_modulus(U, E, m, R, σ)",
		},
		Conclusion: "{i:D | «finite ring»(i)} ∈ U",
		Abbrev: Abbrev{
			{Name: "coded", Text: "λi:D. " +
				"    ring_homomorphism(nf_integers(E), R(i), σ(i)) ∧ " +
				"    finite(R(i).carrier) ∧ " +
				"    image(σ(i), nf_integers(E).carrier) = R(i).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(E).carrier ⇒ " +
				"        (σ(i, t) = R(i).zero ⇔ " +
				"            (∃s:complex. s ∈ nf_integers(E).carrier ∧ t = complex_of_real(&m) * s)))"},
			{Name: "finite ring", Text: "λi:D. " +
				"    comm_ring_on(R(i)) ∧ " +
				"    finite(R(i).carrier) ∧ " +
				"    abelian_group_on(additive_group(R(i))) ∧ " +
				"    finite(additive_group(R(i)).carrier)"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		E *Expr[FieldOps[Complex]],
		m *Expr[Nat],
		R *Arrow[D, RingOps[Nat]],
		σ *Arrow2[D, Complex, Nat],
		ultra, modulus Fact,
	) {
		coding := a.Have(
			"almost every index carries the coding of the integers modulo m",
			"{i:D | «coded»(i)} ∈ U",
			By(modulus, ArithmeticModulusDef))
		pointwise := a.Have(
			"the ring of a coding is a finite commutative ring with a finite abelian additive group",
			"∀i:D. ring_homomorphism(nf_integers(E), R(i), σ(i)) ∧ finite(R(i).carrier) ⇒ «finite ring»(i)",
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				given := b.Conjuncts(
					b.Assume(),
					"a homomorphism of rings",
					"into a finite ring")
				ring := b.Have(
					"the ring is a commutative ring",
					"comm_ring_on(R(i))",
					By(given[0], ring_homomorphism.RingHomomorphism))
				b.Show(
					"on a finite carrier, with its additive group abelian on the same carrier",
					By(ring, given[1], comm_ring.AddGroupOn.Read(ring), module_record.AdditiveGroupDef))
			}))
		a.Show(
			"so the indices that carry such a ring form a large set",
			By(
				ultra,
				coding,
				a.Have(
					"an index of the coding carries a finite commutative ring with a finite abelian additive group",
					"{i:D | «coded»(i)} ⊆ {i:D | «finite ring»(i)}",
					BySets(pointwise)),
				ultrafilter.UltraOnDef))
	}),
})}

// ArithmeticQuotientModulus — a coding of the integers of E modulo p^L in the
// sense of the arithmetic jets is a coding modulo the integer p^L in the sense
// of this chapter: the two definitions ask the same of a large set of indices,
// the embedding of p^L being the power of the embedded p.
var ArithmeticQuotientModulus = arithmeticQuotientModulusThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticQuotientModulus",
	Key:  "prop_4c542e7ec60c7408",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀E:field_ops(complex). " +
			"∀p L:num. " +
			"∀Q:(D → ring_ops(num)). " +
			"∀ρ:(D → complex → num).",
		Hypotheses: []string{
			"arithmetic_quotient(U, E, p, L, Q, ρ)",
		},
		Conclusion: "arithmetic_modulus(U, E, p ^ L, Q, ρ)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		E *Expr[FieldOps[Complex]],
		p, L *Expr[Nat],
		Q *Arrow[D, RingOps[Nat]],
		ρ *Arrow2[D, Complex, Nat],
		quotient Fact,
	) {
		a.Show(
			"the multiples of the integer p^L are the multiples of the power of the embedded p",
			Unfold(ArithmeticModulusDef),
			Simp(Rev(real_pow.OfNumPow)),
			By(quotient, arithmetic_jet.ArithmeticQuotientDef))
	}),
})}

// SlotJetJoinSupply — the jets of a list of labels on a coding of the
// integers modulo N are a probe of the limit when each jet is one, and
// contexts supply them on a value exactly when they supply the tap at the
// floor and each jet: their join over the labels, read in the field of the
// rescaled system, is a list join of probes.
var SlotJetJoinSupply = slotJetJoinSupplyThm{family.Add(registry.ProofEntry{
	Name: "SlotJetJoinSupply",
	Key:  "prop_4c91598a26be3a00",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m N r:num. " +
			"∀R:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"fst(I) < snd(I)",
			"∀i:num. i < r ⇒ «on»(R, «jet»(i))",
		},
		Conclusion: "«on»(R, slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, f)) ∧ " +
			"(∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num). " +
			"    window_context(jet_system(𝒥), C) ∧ " +
			"    probe_limit_argument(jet_system(𝒥).filter, " +
			"        C, " +
			"        λz:prod(num, D). additive_group(R(z)), " +
			"        λz:prod(num, D). I, " +
			"        v) ⇒ " +
			"    (window_supplied(jet_system(𝒥), C, slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, f), v) ⇔ " +
			"        window_supplied(jet_system(𝒥), C, «tap»(a), v) ∧ " +
			"        (∀i:num. i < r ⇒ window_supplied(jet_system(𝒥), C, «jet»(i), v))))",
		Abbrev: Abbrev{
			{Name: "jet", Text: "λi:num. arithmetic_jet(𝒥, L, m, R, χ, e(i), 0, k(i), I, a, f)"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, N, r *Expr[Nat],
		R *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f *Arrow[Fun[Nat, Real], Real],
		frame, modulus, sector, jets Fact,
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
		groups := arg.Have(
			"on a coding, almost every index carries a finite abelian group with the sector and the floor",
			"{z:prod(num, D) | "+
				"    abelian_group_on(additive_group(R(z))) ∧ "+
				"    finite(additive_group(R(z)).carrier) ∧ "+
				"    fst(I) < snd(I) ∧ "+
				"    depth_site(a) ∈ vec_plane} ∈ "+
				"jet_system(𝒥).filter",
			By(
				ultra,
				modulus,
				ArithmeticModulusGroups.At(
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[FieldOps[Complex]]("𝒥.field"),
					N,
					R,
					χ),
				arg.Have(
					"an index whose ring has a finite abelian additive group carries it with the sector and the floor",
					"{z:prod(num, D) | "+
						"    comm_ring_on(R(z)) ∧ "+
						"    finite(R(z).carrier) ∧ "+
						"    abelian_group_on(additive_group(R(z))) ∧ "+
						"    finite(additive_group(R(z)).carrier)} ⊆ "+
						"{z:prod(num, D) | "+
						"    abelian_group_on(additive_group(R(z))) ∧ "+
						"    finite(additive_group(R(z)).carrier) ∧ "+
						"    fst(I) < snd(I) ∧ "+
						"    depth_site(a) ∈ vec_plane}",
					BySets(sector, plane_sector.DepthSiteInPlane.At(a))),
				ultrafilter.UltraOnDef))
		fields := arg.Have(
			"the jets read the field of the rescaled system",
			"∀z:prod(num, D). window_field(𝒥.system(fst(z)), snd(z)) = window_field(jet_system(𝒥), z)",
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				b.Show(
					"both are the rational field of the system at fst(z) at its point snd(z)",
					Simp(
						Fwd(tensor_window.WindowFieldDef),
						Fwd(arithmetic_jet.JetSystemDef),
						Fwd(tensor_window.RescaledSystemDef)),
					Refl())
			}))
		join := arg.Have(
			"so the jets of the labels are the list join of the jets",
			"slot_jet_join(𝒥, L, m, R, χ, r, e, k, I, a, f) = "+
				"λz:prod(num, D). "+
				"    probe_list_join(window_field(jet_system(𝒥), z), "+
				"        additive_group(R(z)), "+
				"        I, "+
				"        depth_site(a), "+
				"        λi:num. «jet»(i, z), "+
				"        r)",
			Unfold(SlotJetJoinDef),
			Simp(Fwd(fields)),
			Refl())
		list := arg.Conjuncts(
			arg.Have(
				"a list join of probes of the limit is a probe, supplied exactly with the tap and its terms",
				"probe_limit_on(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_valuation(jet_system(𝒥)), "+
					"    λz:prod(num, D). additive_group(R(z)), "+
					"    λz:prod(num, D). I, "+
					"    λz:prod(num, D). "+
					"        probe_list_join(window_field(jet_system(𝒥), z), "+
					"            additive_group(R(z)), "+
					"            I, "+
					"            depth_site(a), "+
					"            λi:num. «jet»(i, z), "+
					"            r)) ∧ "+
					"(∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). "+
					"∀v:(prod(num, D) → (num → num) → num). "+
					"    probe_limit_context(jet_system(𝒥).filter, "+
					"        window_field(jet_system(𝒥)), "+
					"        window_valuation(jet_system(𝒥)), "+
					"        C) ∧ "+
					"    probe_limit_argument(jet_system(𝒥).filter, "+
					"        C, "+
					"        λz:prod(num, D). additive_group(R(z)), "+
					"        λz:prod(num, D). I, "+
					"        v) ⇒ "+
					"    (probe_limit_supplied(jet_system(𝒥).filter, "+
					"            window_field(jet_system(𝒥)), "+
					"            window_valuation(jet_system(𝒥)), "+
					"            window_price(jet_system(𝒥)), "+
					"            C, "+
					"            λz:prod(num, D). "+
					"                probe_list_join(window_field(jet_system(𝒥), z), "+
					"                    additive_group(R(z)), "+
					"                    I, "+
					"                    depth_site(a), "+
					"                    λi:num. «jet»(i, z), "+
					"                    r), "+
					"            v) ⇔ "+
					"        probe_limit_supplied(jet_system(𝒥).filter, "+
					"            window_field(jet_system(𝒥)), "+
					"            window_valuation(jet_system(𝒥)), "+
					"            window_price(jet_system(𝒥)), "+
					"            C, "+
					"            «tap»(a), "+
					"            v) ∧ "+
					"        (∀j:num. "+
					"            j < r ⇒ "+
					"            probe_limit_supplied(jet_system(𝒥).filter, "+
					"                window_field(jet_system(𝒥)), "+
					"                window_valuation(jet_system(𝒥)), "+
					"                window_price(jet_system(𝒥)), "+
					"                C, "+
					"                «jet»(j), "+
					"                v))))",
				By(
					system,
					groups,
					jets,
					At(
						probe_limit.ProbeLimitListJoin,
						arg.Term("jet_system(𝒥).filter"),
						arg.Term("window_field(jet_system(𝒥))"),
						arg.Term("window_valuation(jet_system(𝒥))"),
						arg.Term("window_price(jet_system(𝒥))"),
						arg.Term("λz:prod(num, D). additive_group(R(z))"),
						arg.Term("λz:prod(num, D). I"),
						arg.Term("λz:prod(num, D). depth_site(a)"),
						arg.Term("λz:prod(num, D). λi:num. «jet»(i, z)"),
						r))),
			"the list join is a probe of the limit",
			"supplied exactly with the tap and its terms")
		arg.Show(
			"so the jets of the labels are a probe, supplied exactly with the tap and each jet",
			join.Rw(),
			SplitConj(
				Case(
					"a probe of the limit",
					By(list[0])),
				Case(
					"supplied exactly with the tap and each jet",
					Derive(func(b *Argument) {
						C := b.FixAs[Fun[Prod[Nat, D], ConeContext[windowCell]]]("C")
						v := b.FixAs[Fun[Prod[Nat, D], Fun[Fun[Nat, Nat], Nat]]]("v")
						given := b.Conjuncts(
							b.Assume(),
							"C is a window context",
							"v is a value")
						b.Show(
							"supply in the window system is supply in the limit",
							By(
								list[1].At(C, v),
								given[0],
								given[1],
								tensor_window.WindowContextDef,
								tensor_window.WindowSuppliedDef))
					}))))
	}),
})}
