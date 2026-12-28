// jet_reduction.go — the jets of a working frame on a value are the jets of
// a short frame on its reduction modulo a power of the prime: the reduction
// between two codings of the integers as a homomorphism of rings onto, at
// one index and on a large set, the integer lift of a letter at which it is
// read, and its composition; a window of smaller depth admitted in a longer
// frame; the supply of a jet read on a coding modulo a multiple of p^L and at
// a greater length; the reduction of a value tapped at the floor; and the jets
// of one label and of a list of labels passed to the reduction.

package two_slot_probe

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// PrefixJetsReduction — the jets of a working frame on a value are the jets of
// a short frame on its reduction. The joined jets are read label by label
// (SlotJetJoinSupply): the contexts supply the tap of the value at the floor
// and the jet of each label in the working frame; the reduction modulo p^d is a
// value on Q tapped at the floor (ArithmeticReductionTapped); and for each
// label the jet of the short frame on Q is a probe of the limit supplied on
// the reduction (ArithmeticJetReduction), so the joined jets of the short
// frame are supplied on it.
var PrefixJetsReduction = prefixJetsReductionThm{family.Add(registry.ProofEntry{
	Name: "PrefixJetsReduction",
	Key:  "prop_a37dc287aa0a8a23",
	Reading: "The jets of a working frame on a value are the jets of a short frame on its reduction. " +
		"Let contexts supply on an arithmetic value modulo N the jets of depth t, in a frame of length " +
		"L', of a list of labels whose windows of depth h ≥ t are admissible there. If p^d and p^L' " +
		"divide N and the windows of depth t are admissible in a frame of length L at most d and at most " +
		"L', then the reduction of the value modulo p^d is a value on the integers modulo p^d, and the " +
		"contexts supply on it the jets of depth t of the short frame. The window of depth h only gives " +
		"the working frame its frame bound; the order bound, the radial condition and the energy bound n " +
		"come from the short frame. With no label the conclusion is the tap of the reduction at the floor.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n L' m' n' N d r:num. " +
			"∀R Q:(prod(num, D) → ring_ops(num)). " +
			"∀χ ρ:(prod(num, D) → complex → num). " +
			"∀e:(num → permutation(complex)). " +
			"∀k:(num → num). " +
			"∀I:prod(real, real). " +
			"∀a t h:real. " +
			"∀B:set(num → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, d, Q, ρ)",
			"𝒥.prime ^ d ∣ N",
			"𝒥.prime ^ L' ∣ N",
			"L ≤ d",
			"L ≤ L'",
			"fst(I) < snd(I)",
			"t ≤ h",
			"∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒥.field).carrier",
			"∀i:num. " +
				"    i < r ⇒ " +
				"    arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, k(i), n, I, a, window_rectangle(a, a + t, B))",
			"∀i:num. " +
				"    i < r ⇒ " +
				"    arithmetic_jet_window(𝒥.prime, " +
				"        𝒥.scale, " +
				"        L', " +
				"        m', " +
				"        k(i), " +
				"        n', " +
				"        I, " +
				"        a, " +
				"        window_rectangle(a, a + h, B))",
			"window_context(jet_system(𝒥), C)",
			"probe_limit_argument(jet_system(𝒥).filter, " +
				"    C, " +
				"    λz:prod(num, D). additive_group(R(z)), " +
				"    λz:prod(num, D). I, " +
				"    v)",
			"window_supplied(jet_system(𝒥), " +
				"    C, " +
				"    slot_jet_join(𝒥, L', m', R, χ, r, e, k, I, a, window_rectangle(a, a + t, B)), " +
				"    v)",
		},
		Conclusion: "probe_limit_argument(jet_system(𝒥).filter, " +
			"    C, " +
			"    λz:prod(num, D). additive_group(Q(z)), " +
			"    λz:prod(num, D). I, " +
			"    «reduction») ∧ " +
			"window_supplied(jet_system(𝒥), " +
			"    C, " +
			"    slot_jet_join(𝒥, L, m, Q, ρ, r, e, k, I, a, window_rectangle(a, a + t, B)), " +
			"    «reduction»)",
		Abbrev: Abbrev{
			{Name: "reduction", Text: "λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, χ(z), ρ(z), v(z, w))"},
			{Name: "working jet", Text: "λi:num. " +
				"    arithmetic_jet(𝒥, L', m', R, χ, e(i), 0, k(i), I, a, window_rectangle(a, a + t, B))"},
			{Name: "short jet", Text: "λi:num. " +
				"    arithmetic_jet(𝒥, L, m, Q, ρ, e(i), 0, k(i), I, a, window_rectangle(a, a + t, B))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, LPrime, mPrime, nPrime, N, d, r *Expr[Nat],
		R, Q *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ, ρ *Arrow2[Prod[Nat, D], Complex, Nat],
		e *Arrow[Nat, Permutation[Complex]],
		k *Arrow[Nat, Nat],
		I *Expr[Prod[Real, Real]],
		a, t, h *Expr[Real],
		B *Expr[Set[Fun[Nat, Real]]],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, modulus, quotient, dividesD, dividesLong, shorter, longer, sector, lower, labels,
		shortWindows, longWindows, context, value, supplied Fact,
	) {
		coding := arg.Have(
			"Q codes the integers modulo the integer p^d",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ d, Q, ρ)",
			By(quotient, ArithmeticQuotientModulus))
		s, rescaled := arg.ObtainAs[Fun[Nat, Real]](
			"the systems of the frame are a rescaled limit system",
			"∃s:(num → real). rescaled_limit_system(H, 𝒥.prime, s, 𝒥.filter, 𝒥.system)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		galois := arg.Have(
			"the field is Galois over the rationals and unramified at p",
			"nf_galois(𝒥.field) ∧ nf_unramified(𝒥.field, 𝒥.prime)",
			By(quotient, arithmetic_jet.ArithmeticQuotientDef))
		Q2, ρ2, longQuotient := arg.Obtain2As[Fun[Prod[Nat, D], RingOps[Nat]], Fun2[Prod[Nat, D], Complex, Nat]](
			"the integers modulo p^L' have a coding; the other coding "+
				"ArithmeticModulusExists gives, taken modulo 1, is not read",
			"∃Q₂:(prod(num, D) → ring_ops(num)). ∃ρ₂:(prod(num, D) → complex → num). "+
				"    arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L', Q₂, ρ₂)",
			By(
				rescaled,
				galois,
				arithmetic_jet.JetSystemDef,
				At(
					ArithmeticModulusExists,
					H,
					arg.TermAs[Nat]("𝒥.prime"),
					s,
					arg.TermAs[Set[Set[Nat]]]("𝒥.filter"),
					arg.TermAs[Fun[Nat, WindowSystem[D]]]("𝒥.system"),
					LPrime,
					arg.TermAs[Nat]("1"),
					arg.TermAs[FieldOps[Complex]]("𝒥.field"))))
		windows := arg.Have(
			"the window of depth t of each label is admissible in the "+
				"working frame with the energy bound of the short frame",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < r"},
				Conclusion: "arithmetic_jet_window(𝒥.prime, " +
					"    𝒥.scale, " +
					"    L', " +
					"    m', " +
					"    k(i), " +
					"    n, " +
					"    I, " +
					"    a, " +
					"    window_rectangle(a, a + t, B))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inList := b.Assume()
				b.Show(
					"it lies below the window of depth h, whose frame bound it "+
						"takes; its order bound and energy bound n are the short frame's",
					By(
						longer,
						lower,
						shortWindows.At(i),
						longWindows.At(i),
						inList,
						At(
							JetWindowLongerFrame,
							b.TermAs[Nat]("𝒥.prime"),
							b.TermAs[Real]("𝒥.scale"),
							L,
							m,
							n,
							LPrime,
							mPrime,
							nPrime,
							k.Apply(i),
							I,
							a,
							t,
							h,
							B)))
			}))
		probes := arg.Have(
			"the jet of each label in the working frame is a probe of the limit",
			"∀i:num. i < r ⇒ «on»(R, «working jet»(i))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inList := b.Assume()
				b.Show(
					"it is the pull of the jet modulo p^L' along the reduction",
					By(
						frame,
						longQuotient,
						modulus,
						dividesLong,
						labels.At(i),
						windows.At(i),
						inList,
						At(
							ArithmeticJetModulus,
							H,
							𝒥,
							LPrime,
							mPrime,
							n,
							k.Apply(i),
							N,
							Q2,
							R,
							ρ2,
							χ,
							e.Apply(i),
							I,
							a,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("window_rectangle(a, a + t, B)"))))
			}))
		readWorking := arg.Have(
			"the joined jets of the working frame are supplied on the "+
				"value exactly when the tap at the floor and each jet are",
			"window_supplied(jet_system(𝒥), "+
				"    C, "+
				"    slot_jet_join(𝒥, L', m', R, χ, r, e, k, I, a, window_rectangle(a, a + t, B)), "+
				"    v) ⇔ "+
				"window_supplied(jet_system(𝒥), C, «floor»(R), v) ∧ "+
				"(∀i:num. i < r ⇒ window_supplied(jet_system(𝒥), C, «working jet»(i), v))",
			By(
				frame,
				modulus,
				sector,
				probes,
				context,
				value,
				At(
					SlotJetJoinSupply,
					H,
					𝒥,
					LPrime,
					mPrime,
					N,
					r,
					R,
					χ,
					e,
					k,
					I,
					a,
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("window_rectangle(a, a + t, B)"))))
		parts := arg.Conjuncts(
			arg.Have(
				"so the contexts supply the tap of the value at the floor and the jet of each label",
				"window_supplied(jet_system(𝒥), C, «floor»(R), v) ∧ "+
					"(∀i:num. i < r ⇒ window_supplied(jet_system(𝒥), C, «working jet»(i), v))",
				By(readWorking, supplied)),
			"the tap at the floor",
			"the jet of each label")
		tapped, jets := parts[0], parts[1]
		reduced := arg.Conjuncts(
			arg.Have(
				"the reduction modulo p^d of the value is a value on Q, tapped at the floor",
				"probe_limit_argument(jet_system(𝒥).filter, "+
					"    C, "+
					"    λz:prod(num, D). additive_group(Q(z)), "+
					"    λz:prod(num, D). I, "+
					"    «reduction») ∧ "+
					"window_supplied(jet_system(𝒥), C, «floor»(Q), «reduction»)",
				By(
					frame,
					modulus,
					coding,
					dividesD,
					sector,
					context,
					value,
					tapped,
					ArithmeticReductionTapped.At(H, 𝒥, N, arg.TermAs[Nat]("𝒥.prime ^ d"), R, Q, χ, ρ, I, a, C, v))),
			"the reduction is a value on Q",
			"tapped at the floor")
		argument, reductionTapped := reduced[0], reduced[1]
		shortJets := arg.Have(
			"for each label the jet of the short frame on Q is a probe of the limit, supplied on the reduction",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < r"},
				Conclusion: "«on»(Q, «short jet»(i)) ∧ " +
					"window_supplied(jet_system(𝒥), C, «short jet»(i), «reduction»)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inList := b.Assume()
				b.Show(
					"the jet of the working frame on the value is the jet of the short frame on its reduction",
					By(
						frame,
						modulus,
						quotient,
						dividesD,
						dividesLong,
						shorter,
						longer,
						labels.At(i),
						shortWindows.At(i),
						windows.At(i),
						context,
						value,
						tapped,
						jets.At(i),
						inList,
						ArithmeticJetReduction.At(
							H, 𝒥, L, m, n, LPrime, mPrime, N, d, k.Apply(i), R, Q, χ, ρ, e.Apply(i), I, a, t, B, C, v)))
			}))
		probesQ := arg.Have(
			"in particular each is a probe of the limit",
			"∀i:num. i < r ⇒ «on»(Q, «short jet»(i))",
			By(shortJets))
		readShort := arg.Have(
			"so the joined jets of the short frame are supplied on the "+
				"reduction exactly when the tap at the floor and each jet are",
			"window_supplied(jet_system(𝒥), "+
				"    C, "+
				"    slot_jet_join(𝒥, L, m, Q, ρ, r, e, k, I, a, window_rectangle(a, a + t, B)), "+
				"    «reduction») ⇔ "+
				"window_supplied(jet_system(𝒥), C, «floor»(Q), «reduction») ∧ "+
				"(∀i:num. i < r ⇒ window_supplied(jet_system(𝒥), C, «short jet»(i), «reduction»))",
			By(
				frame,
				coding,
				sector,
				probesQ,
				context,
				argument,
				At(
					SlotJetJoinSupply,
					H,
					𝒥,
					L,
					m,
					arg.TermAs[Nat]("𝒥.prime ^ d"),
					r,
					Q,
					ρ,
					e,
					k,
					I,
					a,
					arg.TermAs[Fun[Fun[Nat, Real], Real]]("window_rectangle(a, a + t, B)"))))
		arg.Show(
			"the reduction is a value on Q on which the contexts supply the jets of the short frame",
			By(argument, readShort, reductionTapped, shortJets))
	}),
})}

// ArithmeticReductionHomomorphism — between a coding σ of the integers of E
// modulo N and a coding ρ modulo a divisor M of N, the reduction is a
// homomorphism of rings onto that carries the letter of an integer under σ
// to its letter under ρ. Two integers with one letter under σ differ by a
// multiple of N, hence of M, so ρ factors through σ; the reduction reads ρ at
// an integer with the given letter (ArithmeticReductionLift), so it is the
// factor on the letters of R.
var ArithmeticReductionHomomorphism = arithmeticReductionHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticReductionHomomorphism",
	Key:  "prop_872910bd6f72d4eb",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀N M:num. ∀R Q:ring_ops(num). ∀σ ρ:(complex → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"M ∣ N",
			"ring_homomorphism(nf_integers(E), R, σ)",
			"image(σ, nf_integers(E).carrier) = R.carrier",
			"∀t:complex. " +
				"    t ∈ nf_integers(E).carrier ⇒ " +
				"    (σ(t) = R.zero ⇔ ∃s:complex. s ∈ nf_integers(E).carrier ∧ t = &N * s)",
			"ring_homomorphism(nf_integers(E), Q, ρ)",
			"image(ρ, nf_integers(E).carrier) = Q.carrier",
			"∀t:complex. " +
				"    t ∈ nf_integers(E).carrier ⇒ " +
				"    (ρ(t) = Q.zero ⇔ ∃s:complex. s ∈ nf_integers(E).carrier ∧ t = &M * s)",
		},
		Conclusion: "ring_homomorphism(R, Q, arithmetic_reduction(E, σ, ρ)) ∧ " +
			"image(arithmetic_reduction(E, σ, ρ), R.carrier) = Q.carrier ∧ " +
			"(∀t:complex. t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, σ, ρ, σ(t)) = ρ(t))",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		N, M *Expr[Nat],
		R, Q *Expr[RingOps[Nat]],
		σ, ρ *Arrow[Complex, Nat],
		host, divides, homσ, ontoσ, kernelσ, homρ, ontoρ, kernelρ Fact,
	) {
		kernel := a.Have(
			"an integer whose letter under σ is zero has the letter zero under ρ",
			"∀x:complex. x ∈ nf_integers(E).carrier ∧ σ(x) = R.zero ⇒ ρ(x) = Q.zero",
			Derive(func(b *Argument) {
				x := b.FixAs[Complex]("x")
				given := b.Conjuncts(
					b.Assume(),
					"x is an integer",
					"its letter under σ is zero")
				integer, killed := given[0], given[1]
				k, factor := b.ObtainAs[Nat](
					"N is a multiple of M",
					"∃k:num. N = M * k",
					By(divides, nat_divides.DividesFactor))
				s, multiple := b.ObtainAs[Complex](
					"x is N times an integer",
					"∃s:complex. s ∈ nf_integers(E).carrier ∧ x = &N * s",
					By(kernelσ.At(x), integer, killed))
				ring := b.Have(
					"the integers of E form a commutative ring",
					"comm_ring_on(nf_integers(E))",
					By(host, number_field_places.IntegersCommRing))
				scaled := b.Have(
					"k times that integer is an integer",
					"&k * s ∈ nf_integers(E).carrier",
					By(
						Normalized,
						host,
						multiple,
						At(number_field_places.NaturalScalarInIntegers, E, k),
						At(comm_ring.MulIn.Read(ring), b.TermAs[Complex]("&k"), s),
						At(number_field_places.IntegerRingProjections, E),
						At(number_field_places.HostOperations, E)))
				split := b.Have(
					"and x is M times it",
					"x = &M * (&k * s)",
					ByArith(
						factor,
						multiple,
						At(real_construction.OfNumMul, M, k),
						At(complex_field.OfRealMul, b.TermAs[Real]("&M"), b.TermAs[Real]("&k"))))
				b.Show(
					"so ρ sends x to zero",
					By(kernelρ.At(x), integer, scaled, split))
			}))
		h, through := a.ObtainAs[Fun[Nat, Nat]](
			"ρ factors through σ by a homomorphism of rings",
			"∃h:(num → num). "+
				"    ring_homomorphism(R, Q, h) ∧ (∀x:complex. x ∈ nf_integers(E).carrier ⇒ h(σ(x)) = ρ(x))",
			By(
				homσ,
				homρ,
				ontoσ,
				kernel,
				At(ring_homomorphism.FactorsThroughOnto, a.TermAs[RingOps[Complex]]("nf_integers(E)"), R, Q, σ, ρ)))
		parts := a.Conjuncts(
			through,
			"the factor is a homomorphism of rings",
			"the factor after σ is ρ")
		homH, factors := parts[0], parts[1]
		agree := a.Have(
			"on the letters of R the reduction is the factor",
			"∀q:num. q ∈ R.carrier ⇒ arithmetic_reduction(E, σ, ρ, q) = h(q)",
			Derive(func(b *Argument) {
				q := b.FixAs[Nat]("q")
				letter := b.Assume()
				t, lift := b.UnpackAs[Complex](
					GroupPremises(ontoσ, letter, ArithmeticReductionLift.At(E, R, σ, ρ, q)),
					"t")
				b.Show(
					"the reduction reads ρ at an integer with the letter q, and there the factor after σ is ρ",
					By(Normalized, lift, factors.At(t)))
			}))
		hom := a.Have(
			"so the reduction is a homomorphism of rings",
			"ring_homomorphism(R, Q, arithmetic_reduction(E, σ, ρ))",
			By(
				homH,
				agree,
				At(
					ring_homomorphism.RingHomCongruence,
					R,
					Q,
					h,
					a.TermAs[Fun[Nat, Nat]]("arithmetic_reduction(E, σ, ρ)"))))
		letters := a.Have(
			"it carries the letter of an integer under σ to its letter under ρ",
			"∀t:complex. t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, σ, ρ, σ(t)) = ρ(t)",
			Derive(func(b *Argument) {
				t := b.FixAs[Complex]("t")
				integer := b.Assume()
				letter := b.Have(
					"the letter of t under σ lies in R",
					"σ(t) ∈ R.carrier",
					By(integer, At(ring_homomorphism.MapIn.Read(homσ), t)))
				b.Show(
					"the reduction is the factor there, and the factor after σ is ρ",
					By(Normalized, agree.At(b.TermAs[Nat]("σ(t)")), factors.At(t), integer, letter))
			}))
		onto := a.Have(
			"it is onto Q",
			"image(arithmetic_reduction(E, σ, ρ), R.carrier) = Q.carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				y := b.FixAs[Nat]("y")
				b.Iff()
				b.Forward(
					"the reduction of a letter of R is a letter of Q",
					func(c *Argument, inImage Fact) {
						q, preimage := c.ObtainAs[Nat](
							"y is the reduction of a letter of R",
							"∃q:num. q ∈ R.carrier ∧ arithmetic_reduction(E, σ, ρ, q) = y",
							By(inImage, set_basic.InImage))
						c.Show(
							"which the homomorphism carries into Q",
							By(Normalized, preimage, At(ring_homomorphism.MapIn.Read(hom), q)))
					})
				b.Backward(
					"a letter of Q is the reduction of the letter of an integer",
					func(c *Argument, inQ Fact) {
						t, integer := c.ObtainAs[Complex](
							"y is the letter under ρ of an integer",
							"∃t:complex. t ∈ nf_integers(E).carrier ∧ ρ(t) = y",
							By(inQ, ontoρ, set_basic.InImage))
						c.Show(
							"the letter of that integer under σ reduces to y",
							By(
								integer,
								letters.At(t),
								At(ring_homomorphism.MapIn.Read(homσ), t),
								At(
									set_basic.InImage,
									c.TermAs[Fun[Nat, Nat]]("arithmetic_reduction(E, σ, ρ)"),
									c.TermAs[Set[Nat]]("R.carrier"),
									y)))
					})
			}))
		a.Show(
			"a homomorphism onto that carries letters to letters",
			By(hom, onto, letters))
	}),
})}

// ArithmeticReductionLift — a letter of a coding σ onto R has an integer lift
// at which the reduction to a second coding ρ reads ρ: σ is onto R, so some
// integer of E has the letter, and the reduction is by definition ρ at the
// integer chosen with that letter.
var ArithmeticReductionLift = arithmeticReductionLiftThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticReductionLift",
	Key:  "prop_6da6ad614ecfed3d",
	Reading: "A letter of a coding has an integer lift at which the reduction reads the " +
		"second coding. Only that σ is onto R is asked: ρ is any map on the integers, and " +
		"nothing relates the two codings. The lift is the integer the definition of the " +
		"reduction chooses, so the statement does not say that the reduction reads ρ at every " +
		"integer with the letter q; that needs the modulus of ρ to divide the modulus of σ.",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀R:ring_ops(num). ∀σ ρ:(complex → num). ∀q:num.",
		Hypotheses: []string{
			"image(σ, nf_integers(E).carrier) = R.carrier",
			"q ∈ R.carrier",
		},
		Conclusion: "∃t:complex. " +
			"    t ∈ nf_integers(E).carrier ∧ σ(t) = q ∧ arithmetic_reduction(E, σ, ρ, q) = ρ(t)",
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		R *Expr[RingOps[Nat]],
		σ, ρ *Arrow[Complex, Nat],
		q *Expr[Nat],
		onto, letter Fact,
	) {
		some := a.Have(
			"some integer has the letter q, since σ is onto R",
			"∃t:complex. t ∈ nf_integers(E).carrier ∧ σ(t) = q",
			By(letter, onto, set_basic.InImage))
		lift, chosen := a.ObtainChosen(
			"so the integer the reduction chooses for q is an integer with the letter q",
			"∃t:complex. t ∈ nf_integers(E).carrier ∧ σ(t) = q",
			some)
		a.Take(lift)
		a.Show(
			"and the reduction of q is by definition ρ at that integer",
			Simp(Fwd(ArithmeticReductionDef)),
			By(chosen))
	}),
})}

// ArithmeticModulusReduction — between a coding of the integers of E modulo N
// and a coding modulo a divisor M of N along the filter of a limit system, the
// reduction is, on a large set of indices, a homomorphism of rings onto that
// carries the letter of an integer to its letter, and a homomorphism of the
// finite abelian additive groups of the two rings: at an index carrying both
// codings it is a homomorphism of rings by ArithmeticReductionHomomorphism,
// hence of the additive groups; these are finite abelian groups on a large set
// (ArithmeticModulusGroups), and such indices form a large set.
var ArithmeticModulusReduction = arithmeticModulusReductionThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticModulusReduction",
	Key:  "prop_c3fb561ae39a0166",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀E:field_ops(complex). " +
			"∀N M:num. " +
			"∀R Q:(D → ring_ops(num)). " +
			"∀χ ρ:(D → complex → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"nf_host(E)",
			"M ∣ N",
			"arithmetic_modulus(U, E, N, R, χ)",
			"arithmetic_modulus(U, E, M, Q, ρ)",
		},
		Conclusion: "{i:D | «reduced»(i)} ∈ U",
		Abbrev: Abbrev{
			{Name: "coded", Text: "λm:num. λS:(D → ring_ops(num)). λσ:(D → complex → num). λi:D. " +
				"    ring_homomorphism(nf_integers(E), S(i), σ(i)) ∧ " +
				"    finite(S(i).carrier) ∧ " +
				"    image(σ(i), nf_integers(E).carrier) = S(i).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(E).carrier ⇒ " +
				"        (σ(i, t) = S(i).zero ⇔ ∃s:complex. s ∈ nf_integers(E).carrier ∧ t = &m * s))"},
			{Name: "finite ring", Text: "λS:(D → ring_ops(num)). λi:D. " +
				"    comm_ring_on(S(i)) ∧ " +
				"    finite(S(i).carrier) ∧ " +
				"    abelian_group_on(additive_group(S(i))) ∧ " +
				"    finite(additive_group(S(i)).carrier)"},
			{Name: "reduced", Text: "λi:D. " +
				"    ring_homomorphism(R(i), Q(i), arithmetic_reduction(E, χ(i), ρ(i))) ∧ " +
				"    image(arithmetic_reduction(E, χ(i), ρ(i)), R(i).carrier) = Q(i).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, χ(i), ρ(i), χ(i, t)) = ρ(i, t)) ∧ " +
				"    abelian_group_on(additive_group(R(i))) ∧ " +
				"    finite(additive_group(R(i)).carrier) ∧ " +
				"    abelian_group_on(additive_group(Q(i))) ∧ " +
				"    finite(additive_group(Q(i)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(i)), " +
				"        additive_group(Q(i)), " +
				"        arithmetic_reduction(E, χ(i), ρ(i)))"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		E *Expr[FieldOps[Complex]],
		N, M *Expr[Nat],
		R, Q *Arrow[D, RingOps[Nat]],
		χ, ρ *Arrow2[D, Complex, Nat],
		ultra, host, divides, modulusN, modulusM Fact,
	) {
		codingN := a.Have(
			"almost every index carries the coding modulo N",
			"{i:D | «coded»(N, R, χ, i)} ∈ U",
			By(modulusN, ArithmeticModulusDef))
		codingM := a.Have(
			"and almost every index the coding modulo M",
			"{i:D | «coded»(M, Q, ρ, i)} ∈ U",
			By(modulusM, ArithmeticModulusDef))
		pointwise := a.Have(
			"at an index carrying both codings the reduction is a homomorphism of "+
				"rings onto that carries letters to letters, and of the additive groups",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"«coded»(N, R, χ, i)",
					"«coded»(M, Q, ρ, i)",
				},
				Conclusion: "ring_homomorphism(R(i), Q(i), arithmetic_reduction(E, χ(i), ρ(i))) ∧ " +
					"image(arithmetic_reduction(E, χ(i), ρ(i)), R(i).carrier) = Q(i).carrier ∧ " +
					"(∀t:complex. " +
					"    t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, χ(i), ρ(i), χ(i, t)) = ρ(i, t)) ∧ " +
					"group_homomorphism(additive_group(R(i)), " +
					"    additive_group(Q(i)), " +
					"    arithmetic_reduction(E, χ(i), ρ(i)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				index := b.Assume()
				reduces := b.Have(
					"the reduction is a homomorphism of rings onto that carries letters to letters",
					"ring_homomorphism(R(i), Q(i), arithmetic_reduction(E, χ(i), ρ(i))) ∧ "+
						"image(arithmetic_reduction(E, χ(i), ρ(i)), R(i).carrier) = Q(i).carrier ∧ "+
						"(∀t:complex. t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, χ(i), ρ(i), χ(i, t)) = ρ(i, t))",
					By(
						host,
						divides,
						index,
						At(
							ArithmeticReductionHomomorphism,
							E,
							N,
							M,
							b.TermAs[RingOps[Nat]]("R(i)"),
							b.TermAs[RingOps[Nat]]("Q(i)"),
							b.TermAs[Fun[Complex, Nat]]("χ(i)"),
							b.TermAs[Fun[Complex, Nat]]("ρ(i)"))))
				homomorphism := b.Conjuncts(
					reduces,
					"a homomorphism of rings",
					"onto Q(i)",
					"carrying letters to letters")[0]
				b.Show(
					"and a homomorphism of rings is one of the additive groups",
					By(reduces, ring_homomorphism.AdditiveHomomorphism.Read(homomorphism)))
			}))
		finiteN := a.Have(
			"at almost every index the ring of the coding modulo N is a "+
				"finite commutative ring with a finite abelian additive group",
			"{i:D | «finite ring»(R, i)} ∈ U",
			By(ultra, modulusN, ArithmeticModulusGroups.At(U, E, N, R, χ)))
		finiteM := a.Have(
			"and so is the ring of the coding modulo M",
			"{i:D | «finite ring»(Q, i)} ∈ U",
			By(ultra, modulusM, ArithmeticModulusGroups.At(U, E, M, Q, ρ)))
		meet := a.Have(
			"almost every index carries both codings and both finite rings",
			"{i:D | «coded»(N, R, χ, i)} ∩ "+
				"{i:D | «coded»(M, Q, ρ, i)} ∩ "+
				"{i:D | «finite ring»(R, i)} ∩ "+
				"{i:D | «finite ring»(Q, i)} ∈ "+
				"U",
			By(ultra, codingN, codingM, finiteN, finiteM, ultrafilter.UltraOnDef))
		inside := a.Have(
			"and at such an index the reduction is as claimed",
			"{i:D | «coded»(N, R, χ, i)} ∩ "+
				"{i:D | «coded»(M, Q, ρ, i)} ∩ "+
				"{i:D | «finite ring»(R, i)} ∩ "+
				"{i:D | «finite ring»(Q, i)} ⊆ "+
				"{i:D | «reduced»(i)}",
			BySets(pointwise))
		a.Show(
			"so the indices where it is form a large set",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
	}),
})}

// JetWindowLongerFrame — the window of depth t ≤ h is admissible in the
// longer frame of a window of depth h on the same band, with the order and
// the energy bound of a shorter frame that admits it: the frame bound of the
// longer frame carries over since the window of depth t lies below the window
// of depth h, and the order bound j + n ≤ L + 1 ≤ L' + 1, the radial
// condition and the energy bound n are those of the shorter frame.
var JetWindowLongerFrame = jetWindowLongerFrameThm{family.Add(registry.ProofEntry{
	Name: "JetWindowLongerFrame",
	Key:  "prop_c921975c3ccac816",
	Build: family.Theorem(Statement{
		Binders: "∀p:num. " +
			"∀κ:real. " +
			"∀L m n L' m' n' j:num. " +
			"∀I:prod(real, real). " +
			"∀a t h:real. " +
			"∀B:set(num → real).",
		Hypotheses: []string{
			"L ≤ L'",
			"t ≤ h",
			"arithmetic_jet_window(p, κ, L, m, j, n, I, a, window_rectangle(a, a + t, B))",
			"arithmetic_jet_window(p, κ, L', m', j, n', I, a, window_rectangle(a, a + h, B))",
		},
		Conclusion: "arithmetic_jet_window(p, κ, L', m', j, n, I, a, window_rectangle(a, a + t, B))",
	}, func(
		arg *Argument,
		p *Expr[Nat],
		κ *Expr[Real],
		L, m, n, LPrime, mPrime, nPrime, j *Expr[Nat],
		I *Expr[Prod[Real, Real]],
		a, t, h *Expr[Real],
		B *Expr[Set[Fun[Nat, Real]]],
		longer, lower, short, long Fact,
	) {
		shortParts := arg.Conjuncts(
			arg.Unfolded(short, arithmetic_jet.ArithmeticJetWindowDef),
			"the window of depth t descends to the shorter frame",
			"the order bound is positive",
			"the order and the bound fit the shorter frame",
			"the window of depth t depends on the radius only",
			"its energy is at most n units")
		shortBound, positive, fits, radial, energy :=
			shortParts[0], shortParts[1], shortParts[2], shortParts[3], shortParts[4]
		longFrame := arg.Conjuncts(
			arg.Have(
				"the window of depth h descends to the longer frame: a proper sector, "+
					"a positive length below the root index, the energy the frame allows",
				"fst(I) < snd(I) ∧ "+
					"0 < L' ∧ "+
					"L' < m' ∧ "+
					"(∀ξ:(num → real). "+
					"    ξ ∈ momentum_cone(I) ∧ &0 < ξ(1) ⇒ "+
					"    ξ(1) * (window_rectangle(a, a + h, B, ξ) - a) ≤ &p ^ (m' - L') * (κ * log(&p)))",
				By(
					arg.Unfolded(
						arg.Unfolded(long, arithmetic_jet.ArithmeticJetWindowDef),
						arithmetic_jet.WittFrameBoundDef))),
			"the sector is proper",
			"the longer frame has positive length",
			"below its root index",
			"and the window of depth h has the energy the longer frame allows")
		sector, longPositive, longRoot, longEnergy := longFrame[0], longFrame[1], longFrame[2], longFrame[3]
		below := arg.Have(
			"the window of depth t lies below the window of depth h",
			"∀ξ:(num → real). window_rectangle(a, a + t, B, ξ) ≤ window_rectangle(a, a + h, B, ξ)",
			ByArith(lower, tensor_window.WindowRectangleDef))
		bound := arg.Have(
			"so the window of depth t descends to the longer frame",
			"witt_frame_bound(p, κ, L', m', I, a, window_rectangle(a, a + t, B))",
			Simp(Fwd(arithmetic_jet.WittFrameBoundDef)),
			Derive(func(b *Argument) {
				window := b.Have(
					"the window of depth t is a window on the sector, as it descends to the shorter frame",
					"momentum_window(I, a, window_rectangle(a, a + t, B))",
					By(shortBound, arithmetic_jet.WittFrameBoundDef))
				allowed := b.Have(
					"its energy is at most what the longer frame allows",
					Statement{
						Binders: "∀ξ:(num → real).",
						Hypotheses: []string{
							"ξ ∈ momentum_cone(I)",
							"&0 < ξ(1)",
						},
						Conclusion: "ξ(1) * (window_rectangle(a, a + t, B, ξ) - a) ≤ &p ^ (m' - L') * (κ * log(&p))",
					},
					Derive(func(c *Argument) {
						ξ := c.FixAs[Fun[Nat, Real]]("ξ")
						momentum := c.Assume()
						c.Show(
							"the energy of the window of depth h bounds it",
							ByArith(momentum, below.At(ξ), longEnergy.At(ξ)))
					}))
				b.Show(
					"the sector, the window and the frame are those given",
					By(sector, window, longPositive, longRoot, allowed))
			}))
		fitsLonger := arg.Have(
			"the order and the bound fit the longer frame",
			"j + n ≤ L' + 1",
			ByArith(fits, longer))
		arg.Show(
			"the frame bound of the longer frame with the order, "+
				"the radial condition and the energy of the shorter",
			Simp(Fwd(arithmetic_jet.ArithmeticJetWindowDef)),
			By(bound, positive, fitsLonger, radial, energy))
	}),
})}

// ArithmeticJetModulusSupply — the supply of a jet read on a coding of the
// integers modulo a multiple N of p^L: the jet on the coding modulo N and the
// jet on the coding modulo p^L are probes of the limit, and contexts supply
// the first on a value tapped at the floor exactly when they supply the second
// on the reduction of the value. The jet modulo N is the pull of the jet
// modulo p^L along the reduction (ArithmeticJetModulus), which at almost every
// index is a homomorphism out of a finite abelian group, and supply passes
// through such a pull.
var ArithmeticJetModulusSupply = arithmeticJetModulusSupplyThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetModulusSupply",
	Key:  "prop_1126083519a95aef",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n j N:num. " +
			"∀Q R:(prod(num, D) → ring_ops(num)). " +
			"∀ρ χ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"𝒥.prime ^ L ∣ N",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"window_context(jet_system(𝒥), C)",
			"«value»(v)",
			"window_supplied(jet_system(𝒥), C, «floor»(R), v)",
		},
		Conclusion: "«on»(R, arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f)) ∧ " +
			"«on»(Q, arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f)) ∧ " +
			"(window_supplied(jet_system(𝒥), C, arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f), v) ⇔ " +
			"    window_supplied(jet_system(𝒥), " +
			"        C, " +
			"        arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f), " +
			"        «reduction»))",
		Abbrev: Abbrev{
			{Name: "reduction", Text: "λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, χ(z), ρ(z), v(z, w))"},
			{Name: "reduce", Text: "λz:prod(num, D). arithmetic_reduction(𝒥.field, χ(z), ρ(z))"},
			{Name: "groups", Text: "λz:prod(num, D). " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(z)), additive_group(Q(z)), «reduce»(z)) ∧ " +
				"    depth_site(a) ∈ vec_plane"},
			{Name: "reduced", Text: "λi:prod(num, D). " +
				"    ring_homomorphism(R(i), Q(i), «reduce»(i)) ∧ " +
				"    image(«reduce»(i), R(i).carrier) = Q(i).carrier ∧ " +
				"    (∀t:complex. t ∈ nf_integers(𝒥.field).carrier ⇒ «reduce»(i, χ(i, t)) = ρ(i, t)) ∧ " +
				"    abelian_group_on(additive_group(R(i))) ∧ " +
				"    finite(additive_group(R(i)).carrier) ∧ " +
				"    abelian_group_on(additive_group(Q(i))) ∧ " +
				"    finite(additive_group(Q(i)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(i)), additive_group(Q(i)), «reduce»(i))"},
			{Name: "pulled", Text: "λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        «reduce»(z), " +
				"        additive_group(R(z)), " +
				"        depth_site(a), " +
				"        arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f, z))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, j, N *Expr[Nat],
		Q, R *Arrow[Prod[Nat, D], RingOps[Nat]],
		ρ, χ *Arrow2[Prod[Nat, D], Complex, Nat],
		g *Expr[Permutation[Complex]],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f *Arrow[Fun[Nat, Real], Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, quotient, modulus, divides, label, window, context, value, tapped Fact,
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
		host := arg.Have(
			"its field is a number field",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		coding := arg.Have(
			"the quotient modulo p^L is a coding modulo the integer p^L",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ L, Q, ρ)",
			By(quotient, ArithmeticQuotientModulus))
		reduced := arg.Have(
			"at almost every index the reduction is a homomorphism "+
				"of rings onto, and of the finite abelian additive groups",
			"{i:prod(num, D) | «reduced»(i)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				host,
				divides,
				modulus,
				coding,
				At(
					ArithmeticModulusReduction,
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[FieldOps[Complex]]("𝒥.field"),
					N,
					arg.TermAs[Nat]("𝒥.prime ^ L"),
					R,
					Q,
					χ,
					ρ)))
		groups := arg.Have(
			"so at almost every index it is a homomorphism out of a "+
				"finite abelian group, and the floor is a site of the plane",
			"{z:prod(num, D) | «groups»(z)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				reduced,
				arg.Have(
					"a homomorphism of the finite abelian additive groups leaves a finite "+
						"abelian group, and the floor is a site of the plane at every index",
					"{i:prod(num, D) | «reduced»(i)} ⊆ {z:prod(num, D) | «groups»(z)}",
					BySets(At(plane_sector.DepthSiteInPlane, a))),
				ultrafilter.UltraOnDef))
		tappedLimit := arg.Have(
			"the value is tapped at the floor in the limit",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «floor»(R), "+
				"    v)",
			By(tapped, tensor_window.WindowSuppliedDef))
		onR := arg.Conjuncts(
			arg.Have(
				"the jet on R is a probe of the limit, the pull along the reduction of the jet on Q",
				"«on»(R, arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f)) ∧ "+
					"window_equal(jet_system(𝒥), arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f), «pulled»)",
				By(
					frame,
					quotient,
					modulus,
					divides,
					label,
					window,
					At(ArithmeticJetModulus, H, 𝒥, L, m, n, j, N, Q, R, ρ, χ, g, I, a, f))),
			"the jet on R is a probe of the limit",
			"and the pull of the jet on Q")
		onQ := arg.Have(
			"the jet on Q is a probe of the limit: a jet read on a coding modulo "+
				"a multiple N of p^L is one, and Q is such a coding with N = p^L",
			"«on»(Q, arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f))",
			By(
				frame,
				quotient,
				coding,
				label,
				window,
				nat_divides.DividesRefl,
				At(ArithmeticJetModulus, H, 𝒥, L, m, n, j, arg.TermAs[Nat]("𝒥.prime ^ L"), Q, Q, ρ, ρ, g, I, a, f)))
		orders := arg.Conjuncts(
			arg.Have(
				"in the order of the limit the jet on R and the pull lie below each other",
				"probe_limit_below(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f), "+
					"    «pulled») ∧ "+
					"probe_limit_below(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    «pulled», "+
					"    arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f))",
				By(onR[1], tensor_window.WindowEqualDef, tensor_window.WindowBelowDef)),
			"the jet on R lies below the pull",
			"and the pull below the jet on R")
		together := arg.Have(
			"so the jet on R is supplied on the value exactly when the jet on Q is supplied on the reduction",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f), "+
				"    v) ⇔ "+
				"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f), "+
				"    «reduction»)",
			By(
				system,
				contexts,
				groups,
				onQ,
				onR[0],
				orders[0],
				orders[1],
				value,
				tappedLimit,
				At(
					probe_limit.ProbeLimitPullEqualSupply,
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(Q(z))"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Nat]]("«reduce»"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]](
						"arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f)"),
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]](
						"arithmetic_jet(𝒥, L, m, R, χ, g, 0, j, I, a, f)"),
					v)))
		arg.Show(
			"both jets are probes of the limit, and supply in the window system is supply in the limit",
			By(onR[0], onQ, together, tensor_window.WindowSuppliedDef))
	}),
})}

// ArithmeticJetPrecisionSupply — the supply of a jet read at a greater length:
// for quotients of the integers modulo p^L and modulo p^L', L ≤ L', and a
// window admissible in both frames, contexts supply the jet of the longer
// frame on a value modulo p^L' tapped at the floor exactly when they supply
// the jet of the shorter frame on the reduction of the value. The longer jet
// is the pull of the shorter along the reduction (ArithmeticJetPrecision), at
// almost every index a homomorphism out of a finite abelian group, and supply
// passes through such a pull.
var ArithmeticJetPrecisionSupply = arithmeticJetPrecisionSupplyThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetPrecisionSupply",
	Key:  "prop_f0d32c4356128d24",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m L' m' n j:num. " +
			"∀Q Q':(prod(num, D) → ring_ops(num)). " +
			"∀ρ ρ':(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀f:((num → real) → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q, ρ)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L', Q', ρ')",
			"L ≤ L'",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, f)",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L', m', j, n, I, a, f)",
			"window_context(jet_system(𝒥), C)",
			"probe_limit_argument(jet_system(𝒥).filter, " +
				"    C, " +
				"    λz:prod(num, D). additive_group(Q'(z)), " +
				"    λz:prod(num, D). I, " +
				"    v)",
			"window_supplied(jet_system(𝒥), C, «floor»(Q'), v)",
		},
		Conclusion: "window_supplied(jet_system(𝒥), " +
			"    C, " +
			"    arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f), " +
			"    v) ⇔ " +
			"window_supplied(jet_system(𝒥), C, arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f), «reduction»)",
		Abbrev: Abbrev{
			{Name: "reduction", Text: "λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, ρ'(z), ρ(z), v(z, w))"},
			{Name: "reduce", Text: "λz:prod(num, D). arithmetic_reduction(𝒥.field, ρ'(z), ρ(z))"},
			{Name: "groups", Text: "λz:prod(num, D). " +
				"    abelian_group_on(additive_group(Q'(z))) ∧ " +
				"    finite(additive_group(Q'(z)).carrier) ∧ " +
				"    group_homomorphism(additive_group(Q'(z)), additive_group(Q(z)), «reduce»(z)) ∧ " +
				"    depth_site(a) ∈ vec_plane"},
			{Name: "reduced", Text: "λi:prod(num, D). " +
				"    ring_homomorphism(Q'(i), Q(i), «reduce»(i)) ∧ " +
				"    image(«reduce»(i), Q'(i).carrier) = Q(i).carrier ∧ " +
				"    (∀t:complex. t ∈ nf_integers(𝒥.field).carrier ⇒ «reduce»(i, ρ'(i, t)) = ρ(i, t)) ∧ " +
				"    abelian_group_on(additive_group(Q'(i))) ∧ " +
				"    finite(additive_group(Q'(i)).carrier) ∧ " +
				"    abelian_group_on(additive_group(Q(i))) ∧ " +
				"    finite(additive_group(Q(i)).carrier) ∧ " +
				"    group_homomorphism(additive_group(Q'(i)), additive_group(Q(i)), «reduce»(i))"},
			{Name: "pulled", Text: "λz:prod(num, D). " +
				"    probe_pull(window_field(jet_system(𝒥), z), " +
				"        «reduce»(z), " +
				"        additive_group(Q'(z)), " +
				"        depth_site(a), " +
				"        arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f, z))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, LPrime, mPrime, n, j *Expr[Nat],
		Q, QPrime *Arrow[Prod[Nat, D], RingOps[Nat]],
		ρ, ρPrime *Arrow2[Prod[Nat, D], Complex, Nat],
		g *Expr[Permutation[Complex]],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		f *Arrow[Fun[Nat, Real], Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, short, long, longer, label, shortWindow, longWindow, context, value, tapped Fact,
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
		host := arg.Have(
			"its field is a number field",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		codings := arg.Conjuncts(
			arg.Have(
				"the two quotients are codings modulo the integers p^L and p^L'",
				"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ L, Q, ρ) ∧ "+
					"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ L', Q', ρ')",
				By(short, long, ArithmeticQuotientModulus)),
			"the coding modulo p^L",
			"the coding modulo p^L'")
		shortCoding, longCoding := codings[0], codings[1]
		divides := arg.Have(
			"p^L divides p^L'",
			"𝒥.prime ^ L ∣ 𝒥.prime ^ L'",
			By(longer, nat_divides.PowDividesPow))
		reduced := arg.Have(
			"at almost every index the reduction is a homomorphism "+
				"of rings onto, and of the finite abelian additive groups",
			"{i:prod(num, D) | «reduced»(i)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				host,
				divides,
				longCoding,
				shortCoding,
				At(
					ArithmeticModulusReduction,
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[FieldOps[Complex]]("𝒥.field"),
					arg.TermAs[Nat]("𝒥.prime ^ L'"),
					arg.TermAs[Nat]("𝒥.prime ^ L"),
					QPrime,
					Q,
					ρPrime,
					ρ)))
		groups := arg.Have(
			"so at almost every index it is a homomorphism out of a "+
				"finite abelian group, and the floor is a site of the plane",
			"{z:prod(num, D) | «groups»(z)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				reduced,
				arg.Have(
					"a homomorphism of the finite abelian additive groups leaves a finite "+
						"abelian group, and the floor is a site of the plane at every index",
					"{i:prod(num, D) | «reduced»(i)} ⊆ {z:prod(num, D) | «groups»(z)}",
					BySets(At(plane_sector.DepthSiteInPlane, a))),
				ultrafilter.UltraOnDef))
		tappedLimit := arg.Have(
			"the value is tapped at the floor in the limit",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «floor»(Q'), "+
				"    v)",
			By(tapped, tensor_window.WindowSuppliedDef))
		// The common precision spells the map its pull is taken along as a letter
		// sent to ρ at an integer with that letter under ρ': the reduction, by its
		// definition, at which the claim is opened to meet it.
		equal := arg.Have(
			"the longer jet is the pull of the shorter along the reduction: the "+
				"second clause of the common precision, its first read at one root index m",
			"window_equal(jet_system(𝒥), arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f), «pulled»)",
			Simp(Fwd(ArithmeticReductionDef)),
			By(
				frame,
				short,
				long,
				label,
				longer,
				shortWindow,
				longWindow,
				At(
					arithmetic_jet.ArithmeticJetPrecision,
					H,
					𝒥,
					L,
					m,
					m,
					LPrime,
					mPrime,
					n,
					j,
					Q,
					QPrime,
					ρ,
					ρPrime,
					g,
					I,
					a,
					f)))
		probes := arg.Conjuncts(
			arg.Have(
				"both jets are probes of the limit: a jet on a coding modulo a multiple "+
					"N of the power of p of its frame is one, here with N that power",
				"«on»(Q', arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f)) ∧ "+
					"«on»(Q, arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f))",
				By(
					frame,
					short,
					long,
					longCoding,
					shortCoding,
					label,
					shortWindow,
					longWindow,
					nat_divides.DividesRefl,
					At(
						ArithmeticJetModulus,
						H,
						𝒥,
						LPrime,
						mPrime,
						n,
						j,
						arg.TermAs[Nat]("𝒥.prime ^ L'"),
						QPrime,
						QPrime,
						ρPrime,
						ρPrime,
						g,
						I,
						a,
						f),
					At(
						ArithmeticJetModulus,
						H,
						𝒥,
						L,
						m,
						n,
						j,
						arg.TermAs[Nat]("𝒥.prime ^ L"),
						Q,
						Q,
						ρ,
						ρ,
						g,
						I,
						a,
						f))),
			"the jet of the longer frame",
			"the jet of the shorter frame")
		onLong, onShort := probes[0], probes[1]
		orders := arg.Conjuncts(
			arg.Have(
				"in the order of the limit the longer jet and the pull lie below each other",
				"probe_limit_below(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f), "+
					"    «pulled») ∧ "+
					"probe_limit_below(jet_system(𝒥).filter, "+
					"    window_field(jet_system(𝒥)), "+
					"    window_price(jet_system(𝒥)), "+
					"    «pulled», "+
					"    arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f))",
				By(equal, tensor_window.WindowEqualDef, tensor_window.WindowBelowDef)),
			"the longer jet lies below the pull",
			"and the pull below the longer jet")
		together := arg.Have(
			"so the longer jet is supplied on the value exactly when the shorter is supplied on the reduction",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f), "+
				"    v) ⇔ "+
				"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f), "+
				"    «reduction»)",
			By(
				system,
				contexts,
				groups,
				onShort,
				onLong,
				orders[0],
				orders[1],
				value,
				tappedLimit,
				At(
					probe_limit.ProbeLimitPullEqualSupply,
					arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter"),
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(Q'(z))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(Q(z))"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Nat]]("«reduce»"),
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]](
						"arithmetic_jet(𝒥, L, m, Q, ρ, g, 0, j, I, a, f)"),
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]](
						"arithmetic_jet(𝒥, L', m', Q', ρ', g, 0, j, I, a, f)"),
					v)))
		arg.Show(
			"supply in the window system is supply in the limit",
			By(together, tensor_window.WindowSuppliedDef))
	}),
})}

// ArithmeticReductionCompose — the reductions between codings of the integers
// compose: for codings modulo N, modulo a divisor M₁ of N and modulo a divisor
// M₂ of M₁, the reduction from the first to the third is, on a large set of
// indices and on the letters of the first, the reduction from the second to
// the third after the reduction from the first to the second. Each reduction
// carries the letter of an integer to its letter, and every letter of the first
// coding is the letter of an integer.
var ArithmeticReductionCompose = arithmeticReductionComposeThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticReductionCompose",
	Key:  "prop_7e1eb22cb60acbda",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀E:field_ops(complex). " +
			"∀N M₁ M₂:num. " +
			"∀R Q₁ Q₂:(D → ring_ops(num)). " +
			"∀σ ρ₁ ρ₂:(D → complex → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"nf_host(E)",
			"M₁ ∣ N",
			"M₂ ∣ M₁",
			"arithmetic_modulus(U, E, N, R, σ)",
			"arithmetic_modulus(U, E, M₁, Q₁, ρ₁)",
			"arithmetic_modulus(U, E, M₂, Q₂, ρ₂)",
		},
		Conclusion: "{i:D | «composed»(i)} ∈ U",
		Abbrev: Abbrev{
			{Name: "composed", Text: "λi:D. ∀q:num. " +
				"    q ∈ R(i).carrier ⇒ " +
				"    arithmetic_reduction(E, ρ₁(i), ρ₂(i), arithmetic_reduction(E, σ(i), ρ₁(i), q)) = " +
				"    arithmetic_reduction(E, σ(i), ρ₂(i), q)"},
			{Name: "reduced", Text: "λS T:(D → ring_ops(num)). λχ τ:(D → complex → num). λi:D. " +
				"    ring_homomorphism(S(i), T(i), arithmetic_reduction(E, χ(i), τ(i))) ∧ " +
				"    image(arithmetic_reduction(E, χ(i), τ(i)), S(i).carrier) = T(i).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, χ(i), τ(i), χ(i, t)) = τ(i, t)) ∧ " +
				"    abelian_group_on(additive_group(S(i))) ∧ " +
				"    finite(additive_group(S(i)).carrier) ∧ " +
				"    abelian_group_on(additive_group(T(i))) ∧ " +
				"    finite(additive_group(T(i)).carrier) ∧ " +
				"    group_homomorphism(additive_group(S(i)), " +
				"        additive_group(T(i)), " +
				"        arithmetic_reduction(E, χ(i), τ(i)))"},
			{Name: "coded", Text: "λi:D. " +
				"    ring_homomorphism(nf_integers(E), R(i), σ(i)) ∧ " +
				"    finite(R(i).carrier) ∧ " +
				"    image(σ(i), nf_integers(E).carrier) = R(i).carrier ∧ " +
				"    (∀t:complex. " +
				"        t ∈ nf_integers(E).carrier ⇒ " +
				"        (σ(i, t) = R(i).zero ⇔ ∃s:complex. s ∈ nf_integers(E).carrier ∧ t = &N * s))"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		E *Expr[FieldOps[Complex]],
		N, M1, M2 *Expr[Nat],
		R, Q1, Q2 *Arrow[D, RingOps[Nat]],
		σ, ρ1, ρ2 *Arrow2[D, Complex, Nat],
		ultra, host, first, second, codingN, codingM1, codingM2 Fact,
	) {
		divides := a.Have(
			"M₂ divides N",
			"M₂ ∣ N",
			By(first, second, nat_divides.DividesTrans))
		firstReduction := a.Have(
			"almost every index carries the reduction from the first coding to the second",
			"{i:D | «reduced»(R, Q₁, σ, ρ₁, i)} ∈ U",
			By(
				ultra,
				host,
				first,
				codingN,
				codingM1,
				At(ArithmeticModulusReduction, U, E, N, M1, R, Q1, σ, ρ1)))
		secondReduction := a.Have(
			"from the second to the third",
			"{i:D | «reduced»(Q₁, Q₂, ρ₁, ρ₂, i)} ∈ U",
			By(
				ultra,
				host,
				second,
				codingM1,
				codingM2,
				At(ArithmeticModulusReduction, U, E, M1, M2, Q1, Q2, ρ1, ρ2)))
		direct := a.Have(
			"and from the first to the third",
			"{i:D | «reduced»(R, Q₂, σ, ρ₂, i)} ∈ U",
			By(
				ultra,
				host,
				divides,
				codingN,
				codingM2,
				At(ArithmeticModulusReduction, U, E, N, M2, R, Q2, σ, ρ2)))
		coded := a.Have(
			"and the first coding itself",
			"{i:D | «coded»(i)} ∈ U",
			By(codingN, ArithmeticModulusDef))
		meet := a.Have(
			"almost every index carries all four",
			"{i:D | «reduced»(R, Q₁, σ, ρ₁, i)} ∩ "+
				"{i:D | «reduced»(Q₁, Q₂, ρ₁, ρ₂, i)} ∩ "+
				"{i:D | «reduced»(R, Q₂, σ, ρ₂, i)} ∩ "+
				"{i:D | «coded»(i)} ∈ "+
				"U",
			By(ultra, firstReduction, secondReduction, direct, coded, ultrafilter.UltraOnDef))
		pointwise := a.Have(
			"where the three reductions carry letters to letters and every letter "+
				"of the first coding is the letter of an integer, the reductions compose",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"∀t:complex. t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, σ(i), ρ₁(i), σ(i, t)) = ρ₁(i, t)",
					"∀t:complex. " +
						"    t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, ρ₁(i), ρ₂(i), ρ₁(i, t)) = ρ₂(i, t)",
					"∀t:complex. t ∈ nf_integers(E).carrier ⇒ arithmetic_reduction(E, σ(i), ρ₂(i), σ(i, t)) = ρ₂(i, t)",
					"image(σ(i), nf_integers(E).carrier) = R(i).carrier",
				},
				Conclusion: "«composed»(i)",
			},
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				letters := b.Conjuncts(
					b.Assume(),
					"the first reduction carries letters to letters",
					"so does the second",
					"and the direct one",
					"and every letter of the first coding is the letter of an integer")
				firstLetters, secondLetters, directLetters, onto := letters[0], letters[1], letters[2], letters[3]
				b.FixAs[Nat]("q")
				letter := b.Assume()
				t, integer := b.ObtainAs[Complex](
					"q is the letter of an integer",
					"∃t:complex. t ∈ nf_integers(E).carrier ∧ σ(i, t) = q",
					By(letter, onto, set_basic.InImage))
				b.Show(
					"both reductions of q read the letter of that integer under the third coding",
					By(Normalized, integer, firstLetters.At(t), secondLetters.At(t), directLetters.At(t)))
			}))
		inside := a.Have(
			"so at an index carrying all four the reductions compose",
			"{i:D | «reduced»(R, Q₁, σ, ρ₁, i)} ∩ "+
				"{i:D | «reduced»(Q₁, Q₂, ρ₁, ρ₂, i)} ∩ "+
				"{i:D | «reduced»(R, Q₂, σ, ρ₂, i)} ∩ "+
				"{i:D | «coded»(i)} ⊆ "+
				"{i:D | «composed»(i)}",
			BySets(pointwise))
		a.Show(
			"and those indices form a large set",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
	}),
})}

// ArithmeticReductionTapped — the reduction of a value tapped at the floor is
// a value of the coarser coding, tapped at the floor: for codings of the
// integers of the field of a frame modulo N and modulo a divisor M of N, the
// reduction of a value of the contexts in the additive groups of the first,
// tapped at the floor, is a value in the additive groups of the second, tapped
// at the floor. At almost every index the reduction is a homomorphism of
// finite abelian groups (ArithmeticModulusReduction); the image of a value
// under such homomorphisms is a value, and the image of a value tapped at a
// site of the plane is tapped there.
var ArithmeticReductionTapped = arithmeticReductionTappedThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticReductionTapped",
	Key:  "prop_29d47a992b9d9b5",
	Reading: "The reduction of a value tapped at the floor is a value of the coarser " +
		"coding, tapped at the floor. Both codings are codings of the integers modulo an " +
		"integer, M a divisor of N, so the statement serves the reduction from a coding modulo " +
		"N to a quotient modulo a power of the prime and the reduction between two such " +
		"quotients alike. The tap of the value at the floor and the proper sector are read for " +
		"the tap of the reduction alone: the reduction of a value is a value without them.",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀N M:num. " +
			"∀R Q:(prod(num, D) → ring_ops(num)). " +
			"∀χ ρ:(prod(num, D) → complex → num). " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, M, Q, ρ)",
			"M ∣ N",
			"fst(I) < snd(I)",
			"window_context(jet_system(𝒥), C)",
			"«value»(v)",
			"window_supplied(jet_system(𝒥), C, «floor»(R), v)",
		},
		Conclusion: "probe_limit_argument(jet_system(𝒥).filter, " +
			"    C, " +
			"    λz:prod(num, D). additive_group(Q(z)), " +
			"    λz:prod(num, D). I, " +
			"    «reduction») ∧ " +
			"window_supplied(jet_system(𝒥), C, «floor»(Q), «reduction»)",
		Abbrev: Abbrev{
			{Name: "reduction", Text: "λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, χ(z), ρ(z), v(z, w))"},
			{Name: "reduce", Text: "λz:prod(num, D). arithmetic_reduction(𝒥.field, χ(z), ρ(z))"},
			{Name: "reduced", Text: "λi:prod(num, D). " +
				"    ring_homomorphism(R(i), Q(i), «reduce»(i)) ∧ " +
				"    image(«reduce»(i), R(i).carrier) = Q(i).carrier ∧ " +
				"    (∀t:complex. t ∈ nf_integers(𝒥.field).carrier ⇒ «reduce»(i, χ(i, t)) = ρ(i, t)) ∧ " +
				"    abelian_group_on(additive_group(R(i))) ∧ " +
				"    finite(additive_group(R(i)).carrier) ∧ " +
				"    abelian_group_on(additive_group(Q(i))) ∧ " +
				"    finite(additive_group(Q(i)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(i)), additive_group(Q(i)), «reduce»(i))"},
			{Name: "finite groups", Text: "λz:prod(num, D). " +
				"    fst(I) < snd(I) ∧ " +
				"    abelian_group_on(additive_group(R(z))) ∧ " +
				"    finite(additive_group(R(z)).carrier) ∧ " +
				"    abelian_group_on(additive_group(Q(z))) ∧ " +
				"    finite(additive_group(Q(z)).carrier) ∧ " +
				"    group_homomorphism(additive_group(R(z)), additive_group(Q(z)), «reduce»(z)) ∧ " +
				"    depth_site(a) ∈ vec_plane"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		N, M *Expr[Nat],
		R, Q *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ, ρ *Arrow2[Prod[Nat, D], Complex, Nat],
		I *Expr[Prod[Real, Real]],
		a *Expr[Real],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, modulus, coarser, divides, sector, context, value, tapped Fact,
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
		host := arg.Have(
			"its field is a number field",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		filter := arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter")
		reduced := arg.Have(
			"at almost every index the reduction is a homomorphism "+
				"of rings onto, and of the finite abelian additive groups",
			"{i:prod(num, D) | «reduced»(i)} ∈ jet_system(𝒥).filter",
			By(
				ultra,
				host,
				divides,
				modulus,
				coarser,
				ArithmeticModulusReduction.At(filter, arg.TermAs[FieldOps[Complex]]("𝒥.field"), N, M, R, Q, χ, ρ)))
		large := arg.Conjuncts(
			arg.Have(
				"so it is a homomorphism of the additive groups at almost every index, "+
					"and of finite abelian groups beside the proper sector and the floor",
				"{z:prod(num, D) | "+
					"    group_homomorphism(additive_group(R(z)), additive_group(Q(z)), «reduce»(z))} ∈ "+
					"jet_system(𝒥).filter ∧ "+
					"{z:prod(num, D) | «finite groups»(z)} ∈ jet_system(𝒥).filter",
				By(
					ultra,
					reduced,
					arg.Have(
						"where the reduction is such a homomorphism it is one of either kind: "+
							"the sector is proper and the floor a site of the plane at every index",
						"{i:prod(num, D) | «reduced»(i)} ⊆ "+
							"{z:prod(num, D) | "+
							"    group_homomorphism(additive_group(R(z)), additive_group(Q(z)), «reduce»(z))} ∧ "+
							"{i:prod(num, D) | «reduced»(i)} ⊆ {z:prod(num, D) | «finite groups»(z)}",
						BySets(sector, plane_sector.DepthSiteInPlane.At(a))),
					ultrafilter.UltraOnDef)),
			"a homomorphism of the additive groups at almost every index",
			"a homomorphism of finite abelian groups, with the sector and the floor, at almost every index")
		homomorphisms, finiteGroups := large[0], large[1]
		additiveR := arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(R(z))")
		additiveQ := arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(Q(z))")
		sectors := arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I")
		reduce := arg.TermAs[Fun2[Prod[Nat, D], Nat, Nat]]("«reduce»")
		argument := arg.Have(
			"the image of a value under homomorphisms is a value: the reduction "+
				"of the value is a value of the contexts in the additive groups of Q",
			"probe_limit_argument(jet_system(𝒥).filter, "+
				"    C, "+
				"    λz:prod(num, D). additive_group(Q(z)), "+
				"    λz:prod(num, D). I, "+
				"    «reduction»)",
			By(
				ultra,
				homomorphisms,
				value,
				probe_limit.ProbeLimitArgumentHomomorphism.At(filter, C, additiveR, additiveQ, sectors, reduce, v)))
		contexts := arg.Have(
			"the contexts are contexts of the limit system",
			"probe_limit_context(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    C)",
			By(context, tensor_window.WindowContextDef))
		tappedLimit := arg.Have(
			"the value is tapped at the floor in the limit",
			"probe_limit_supplied(jet_system(𝒥).filter, "+
				"    window_field(jet_system(𝒥)), "+
				"    window_valuation(jet_system(𝒥)), "+
				"    window_price(jet_system(𝒥)), "+
				"    C, "+
				"    «floor»(R), "+
				"    v)",
			By(tapped, tensor_window.WindowSuppliedDef))
		reductionTapped := arg.Have(
			"a value tapped at a site of the plane has its image under such "+
				"homomorphisms tapped there: the reduction is tapped at the floor on Q",
			"window_supplied(jet_system(𝒥), C, «floor»(Q), «reduction»)",
			By(
				system,
				contexts,
				finiteGroups,
				value,
				tappedLimit,
				tensor_window.WindowSuppliedDef,
				probe_limit.ProbeLimitTapHomomorphism.At(
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					C,
					additiveR,
					additiveQ,
					sectors,
					reduce,
					arg.TermAs[Fun2[Prod[Nat, D], Nat, Real]]("λz:prod(num, D). depth_site(a)"),
					v)))
		arg.Show(
			"so the reduction is a value on Q tapped at the floor",
			By(argument, reductionTapped))
	}),
})}

// ArithmeticJetReduction — the jet of a working frame on a value is the jet of
// a short frame on its reduction: let contexts supply, on a value of a coding
// modulo N tapped at the floor, the jet of depth t of a label in a frame of
// length L' that admits the window of depth t; if p^d and p^L' divide N and
// the window of depth t is admissible, with the same energy bound, in a frame
// of length L at most d and at most L', then the jet of depth t of the short
// frame on the quotient modulo p^d is a probe of the limit, and the contexts
// supply it on the reduction of the value. The reduction of a value tapped at
// the floor is a value tapped at the floor (ArithmeticReductionTapped).
// Through codings modulo p^L' and modulo p^L the jet of the working frame is
// the jet modulo p^L read on the value reduced modulo p^L' and then modulo
// p^L (ArithmeticJetModulusSupply and ArithmeticJetPrecisionSupply), which is
// the value reduced modulo p^d and then modulo p^L since the reductions
// compose (ArithmeticReductionCompose); the jet of the short frame on Q is the
// jet modulo p^L read on that reduction (ArithmeticJetModulusSupply again).
var ArithmeticJetReduction = arithmeticJetReductionThm{family.Add(registry.ProofEntry{
	Name: "ArithmeticJetReduction",
	Key:  "prop_9837f6677ce8021d",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀𝒥:jet_frame(D). " +
			"∀L m n L' m' N d j:num. " +
			"∀R Q:(prod(num, D) → ring_ops(num)). " +
			"∀χ ρ:(prod(num, D) → complex → num). " +
			"∀g:permutation(complex). " +
			"∀I:prod(real, real). " +
			"∀a t:real. " +
			"∀B:set(num → real). " +
			"∀C:(prod(num, D) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀v:(prod(num, D) → (num → num) → num).",
		Hypotheses: []string{
			"jet_frame_on(H, 𝒥)",
			"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, N, R, χ)",
			"arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, d, Q, ρ)",
			"𝒥.prime ^ d ∣ N",
			"𝒥.prime ^ L' ∣ N",
			"L ≤ d",
			"L ≤ L'",
			"g ∈ nf_group(𝒥.field).carrier",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L, m, j, n, I, a, window_rectangle(a, a + t, B))",
			"arithmetic_jet_window(𝒥.prime, 𝒥.scale, L', m', j, n, I, a, window_rectangle(a, a + t, B))",
			"window_context(jet_system(𝒥), C)",
			"«value»(v)",
			"window_supplied(jet_system(𝒥), C, «floor»(R), v)",
			"window_supplied(jet_system(𝒥), C, «jet»(L', m', R, χ), v)",
		},
		Conclusion: "«on»(Q, «jet»(L, m, Q, ρ)) ∧ " +
			"window_supplied(jet_system(𝒥), C, «jet»(L, m, Q, ρ), «reduced»(ρ))",
		Abbrev: Abbrev{
			{Name: "jet", Text: "λl b:num. " +
				"λS:(prod(num, D) → ring_ops(num)). " +
				"λσ:(prod(num, D) → complex → num). " +
				"    arithmetic_jet(𝒥, l, b, S, σ, g, 0, j, I, a, window_rectangle(a, a + t, B))"},
			{Name: "reduced", Text: "λσ:(prod(num, D) → complex → num). λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, χ(z), σ(z), v(z, w))"},
			{Name: "twice", Text: "λσ τ:(prod(num, D) → complex → num). λz:prod(num, D). λw:(num → num). " +
				"    arithmetic_reduction(𝒥.field, σ(z), τ(z), «reduced»(σ, z, w))"},
			{Name: "composed", Text: "λσ τ:(prod(num, D) → complex → num). λi:prod(num, D). ∀q:num. " +
				"    q ∈ R(i).carrier ⇒ " +
				"    arithmetic_reduction(𝒥.field, σ(i), τ(i), arithmetic_reduction(𝒥.field, χ(i), σ(i), q)) = " +
				"    arithmetic_reduction(𝒥.field, χ(i), τ(i), q)"},
			{Name: "argument", Text: "λS:(prod(num, D) → ring_ops(num)). " +
				"λx:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_argument(jet_system(𝒥).filter, " +
				"        C, " +
				"        λz:prod(num, D). additive_group(S(z)), " +
				"        λz:prod(num, D). I, " +
				"        x)"},
			{Name: "supplied", Text: "λF:(prod(num, D) → " +
				"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λx:(prod(num, D) → (num → num) → num). " +
				"    probe_limit_supplied(jet_system(𝒥).filter, " +
				"        window_field(jet_system(𝒥)), " +
				"        window_valuation(jet_system(𝒥)), " +
				"        window_price(jet_system(𝒥)), " +
				"        C, " +
				"        F, " +
				"        x)"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		𝒥 *Expr[JetFrame[D]],
		L, m, n, LPrime, mPrime, N, d, j *Expr[Nat],
		R, Q *Arrow[Prod[Nat, D], RingOps[Nat]],
		χ, ρ *Arrow2[Prod[Nat, D], Complex, Nat],
		g *Expr[Permutation[Complex]],
		I *Expr[Prod[Real, Real]],
		a, t *Expr[Real],
		B *Expr[Set[Fun[Nat, Real]]],
		C *Arrow[Prod[Nat, D], ConeContext[windowCell]],
		v *Arrow2[Prod[Nat, D], Fun[Nat, Nat], Nat],
		frame, modulus, quotient, dividesD, dividesLong, shorter, longer, label,
		shortWindow, longWindow, context, value, tapped, jetSupplied Fact,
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
		host := arg.Have(
			"its field is a number field",
			"nf_host(𝒥.field)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		filter := arg.TermAs[Set[Set[Prod[Nat, D]]]]("jet_system(𝒥).filter")
		field := arg.TermAs[FieldOps[Complex]]("𝒥.field")
		powerD := arg.TermAs[Nat]("𝒥.prime ^ d")
		powerShort := arg.TermAs[Nat]("𝒥.prime ^ L")
		powerLong := arg.TermAs[Nat]("𝒥.prime ^ L'")
		rectangle := arg.TermAs[Fun[Fun[Nat, Real], Real]]("window_rectangle(a, a + t, B)")
		s, rescaled := arg.ObtainAs[Fun[Nat, Real]](
			"the systems of the frame are a rescaled limit system",
			"∃s:(num → real). rescaled_limit_system(H, 𝒥.prime, s, 𝒥.filter, 𝒥.system)",
			By(frame, arithmetic_jet.JetFrameOnDef))
		galois := arg.Have(
			"the field is Galois over the rationals and unramified at p",
			"nf_galois(𝒥.field) ∧ nf_unramified(𝒥.field, 𝒥.prime)",
			By(quotient, arithmetic_jet.ArithmeticQuotientDef))
		prime := arg.TermAs[Nat]("𝒥.prime")
		indices := arg.TermAs[Set[Set[Nat]]]("𝒥.filter")
		systems := arg.TermAs[Fun[Nat, WindowSystem[D]]]("𝒥.system")
		one := arg.TermAs[Nat]("1")
		Q1, ρ1, shortQuotient := arg.Obtain2As[Fun[Prod[Nat, D], RingOps[Nat]], Fun2[Prod[Nat, D], Complex, Nat]](
			"the integers modulo p^L have a coding; the other coding "+
				"ArithmeticModulusExists gives, taken modulo 1, is not read",
			"∃Q₁:(prod(num, D) → ring_ops(num)). ∃ρ₁:(prod(num, D) → complex → num). "+
				"    arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L, Q₁, ρ₁)",
			By(
				rescaled,
				galois,
				arithmetic_jet.JetSystemDef,
				ArithmeticModulusExists.At(H, prime, s, indices, systems, L, one, field)))
		Q2, ρ2, longQuotient := arg.Obtain2As[Fun[Prod[Nat, D], RingOps[Nat]], Fun2[Prod[Nat, D], Complex, Nat]](
			"and so have the integers modulo p^L'; the other coding, taken modulo 1, is again not read",
			"∃Q₂:(prod(num, D) → ring_ops(num)). ∃ρ₂:(prod(num, D) → complex → num). "+
				"    arithmetic_quotient(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime, L', Q₂, ρ₂)",
			By(
				rescaled,
				galois,
				arithmetic_jet.JetSystemDef,
				ArithmeticModulusExists.At(H, prime, s, indices, systems, LPrime, one, field)))
		codings := arg.Conjuncts(
			arg.Have(
				"the three quotients are codings modulo the integers "+
					"p^d, p^L and p^L', and p^L divides the other two",
				"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ d, Q, ρ) ∧ "+
					"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ L, Q₁, ρ₁) ∧ "+
					"arithmetic_modulus(jet_system(𝒥).filter, 𝒥.field, 𝒥.prime ^ L', Q₂, ρ₂) ∧ "+
					"𝒥.prime ^ L ∣ 𝒥.prime ^ d ∧ "+
					"𝒥.prime ^ L ∣ 𝒥.prime ^ L'",
				By(
					quotient,
					shortQuotient,
					longQuotient,
					shorter,
					longer,
					ArithmeticQuotientModulus,
					nat_divides.PowDividesPow)),
			"Q codes the integers modulo p^d",
			"Q₁ modulo p^L",
			"Q₂ modulo p^L'",
			"p^L divides p^d",
			"and p^L divides p^L'")
		coding, shortCoding, longCoding, dividesPow, dividesLongPow :=
			codings[0], codings[1], codings[2], codings[3], codings[4]
		sector := arg.Have(
			"the sector of an admissible window is proper",
			"fst(I) < snd(I)",
			By(
				arg.Unfolded(
					arg.Unfolded(shortWindow, arithmetic_jet.ArithmeticJetWindowDef),
					arithmetic_jet.WittFrameBoundDef)))
		reducedLong := arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«reduced»(ρ₂)")
		valueLong := arg.Have(
			"the value reduced modulo p^L' is a value on Q₂, tapped at the floor",
			"«argument»(Q₂, «reduced»(ρ₂)) ∧ window_supplied(jet_system(𝒥), C, «floor»(Q₂), «reduced»(ρ₂))",
			By(
				frame,
				modulus,
				longCoding,
				dividesLong,
				sector,
				context,
				value,
				tapped,
				ArithmeticReductionTapped.At(H, 𝒥, N, powerLong, R, Q2, χ, ρ2, I, a, C, v)))
		working := arg.Have(
			"in the working frame the jet on R is supplied on the value exactly "+
				"when the jet modulo p^L' is on the value reduced modulo p^L'",
			"window_supplied(jet_system(𝒥), C, «jet»(L', m', R, χ), v) ⇔ "+
				"window_supplied(jet_system(𝒥), C, «jet»(L', m', Q₂, ρ₂), «reduced»(ρ₂))",
			By(
				frame,
				longQuotient,
				modulus,
				dividesLong,
				label,
				longWindow,
				context,
				value,
				tapped,
				ArithmeticJetModulusSupply.At(
					H, 𝒥, LPrime, mPrime, n, j, N, Q2, R, ρ2, χ, g, I, a, rectangle, C, v)))
		suppliedLong := arg.Have(
			"so the contexts supply the jet modulo p^L' on the value reduced modulo p^L'",
			"window_supplied(jet_system(𝒥), C, «jet»(L', m', Q₂, ρ₂), «reduced»(ρ₂))",
			By(working, jetSupplied))
		precision := arg.Have(
			"the jet modulo p^L' is supplied on that reduced value exactly when "+
				"the jet modulo p^L of the short frame is on its reduction modulo p^L",
			"window_supplied(jet_system(𝒥), C, «jet»(L', m', Q₂, ρ₂), «reduced»(ρ₂)) ⇔ "+
				"window_supplied(jet_system(𝒥), C, «jet»(L, m, Q₁, ρ₁), «twice»(ρ₂, ρ₁))",
			By(
				frame,
				shortQuotient,
				longQuotient,
				longer,
				label,
				shortWindow,
				longWindow,
				context,
				valueLong,
				ArithmeticJetPrecisionSupply.At(
					H, 𝒥, L, m, LPrime, mPrime, n, j, Q1, Q2, ρ1, ρ2, g, I, a, rectangle, C, reducedLong)))
		suppliedTwice := arg.Have(
			"so the contexts supply the jet modulo p^L on the value reduced modulo p^L' and then modulo p^L",
			"window_supplied(jet_system(𝒥), C, «jet»(L, m, Q₁, ρ₁), «twice»(ρ₂, ρ₁))",
			By(precision, suppliedLong))
		valueTwice := arg.Have(
			"and that twice reduced value is a value on Q₁",
			"«argument»(Q₁, «twice»(ρ₂, ρ₁))",
			By(
				frame,
				longCoding,
				shortCoding,
				dividesLongPow,
				sector,
				context,
				valueLong,
				ArithmeticReductionTapped.At(H, 𝒥, powerLong, powerShort, Q2, Q1, ρ2, ρ1, I, a, C, reducedLong)))
		reducedShort := arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«reduced»(ρ)")
		valueShort := arg.Have(
			"the value reduced modulo p^d is a value on Q, tapped at the floor",
			"«argument»(Q, «reduced»(ρ)) ∧ window_supplied(jet_system(𝒥), C, «floor»(Q), «reduced»(ρ))",
			By(
				frame,
				modulus,
				coding,
				dividesD,
				sector,
				context,
				value,
				tapped,
				ArithmeticReductionTapped.At(H, 𝒥, N, powerD, R, Q, χ, ρ, I, a, C, v)))
		short := arg.Conjuncts(
			arg.Have(
				"the jet of the short frame on Q is the jet modulo "+
					"p^L read on the reduction reduced further modulo p^L",
				"«on»(Q, «jet»(L, m, Q, ρ)) ∧ "+
					"«on»(Q₁, «jet»(L, m, Q₁, ρ₁)) ∧ "+
					"(window_supplied(jet_system(𝒥), C, «jet»(L, m, Q, ρ), «reduced»(ρ)) ⇔ "+
					"    window_supplied(jet_system(𝒥), C, «jet»(L, m, Q₁, ρ₁), «twice»(ρ, ρ₁)))",
				By(
					frame,
					shortQuotient,
					coding,
					dividesPow,
					label,
					shortWindow,
					context,
					valueShort,
					ArithmeticJetModulusSupply.At(
						H, 𝒥, L, m, n, j, powerD, Q1, Q, ρ1, ρ, g, I, a, rectangle, C, reducedShort))),
			"the jet of the short frame on Q is a probe of the limit",
			"so is the jet modulo p^L",
			"and the two are supplied together")
		onShort, onCoded, together := short[0], short[1], short[2]
		compositions := arg.Conjuncts(
			arg.Have(
				"on the letters of R the reductions compose: through the coding "+
					"modulo p^L' and through Q, each is the reduction modulo p^L",
				"{i:prod(num, D) | «composed»(ρ₂, ρ₁, i)} ∈ jet_system(𝒥).filter ∧ "+
					"{i:prod(num, D) | «composed»(ρ, ρ₁, i)} ∈ jet_system(𝒥).filter",
				By(
					ultra,
					host,
					dividesLong,
					dividesD,
					dividesLongPow,
					dividesPow,
					modulus,
					coding,
					shortCoding,
					longCoding,
					ArithmeticReductionCompose.At(filter, field, N, powerLong, powerShort, R, Q2, Q1, χ, ρ2, ρ1),
					ArithmeticReductionCompose.At(filter, field, N, powerD, powerShort, R, Q, Q1, χ, ρ, ρ1))),
			"through the coding modulo p^L'",
			"through Q")
		arguments := arg.Have(
			"almost every index carries the value as an argument",
			"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))} ∈ jet_system(𝒥).filter",
			By(value, probe_limit.ProbeLimitArgumentDef))
		meet := arg.Have(
			"almost every index carries both compositions and the argument",
			"{i:prod(num, D) | «composed»(ρ₂, ρ₁, i)} ∩ "+
				"{i:prod(num, D) | «composed»(ρ, ρ₁, i)} ∩ "+
				"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))} ∈ "+
				"jet_system(𝒥).filter",
			By(ultra, compositions[0], compositions[1], arguments, ultrafilter.UltraOnDef))
		pointwise := arg.Have(
			"where both compositions are the reduction modulo p^L and the value is "+
				"an argument, the two reductions of the value agree at every assignment",
			Statement{
				Binders: "∀z:prod(num, D).",
				Hypotheses: []string{
					"«composed»(ρ₂, ρ₁, z)",
					"«composed»(ρ, ρ₁, z)",
					"probe_argument(C(z), additive_group(R(z)), I, v(z))",
				},
				Conclusion: "∀w:(num → num). " +
					"    w ∈ cone_assignments(C(z)) ⇒ «twice»(ρ, ρ₁, z, w) = «twice»(ρ₂, ρ₁, z, w)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Prod[Nat, D]]("z")
				given := b.Conjuncts(
					b.Assume(),
					"the composition through the coding modulo p^L'",
					"the composition through Q",
					"the value is an argument")
				throughLong, throughQ, argumentAt := given[0], given[1], given[2]
				w := b.FixAs[Fun[Nat, Nat]]("w")
				assigned := b.Assume()
				letter := b.Have(
					"the value at the assignment is a letter of R",
					"v(z, w) ∈ R(z).carrier",
					By(assigned, argumentAt, cone_probe.ProbeArgumentDef, module_record.AdditiveGroupDef))
				b.Show(
					"both compositions read the reduction modulo p^L at that letter",
					By(letter, throughLong.At(v.Apply(z, w)), throughQ.At(v.Apply(z, w))))
			}))
		agree := arg.Have(
			"so the two reductions of the value agree on the assignments at almost every index",
			"{z:prod(num, D) | "+
				"    ∀w:(num → num). "+
				"        w ∈ cone_assignments(C(z)) ⇒ «twice»(ρ, ρ₁, z, w) = «twice»(ρ₂, ρ₁, z, w)} ∈ "+
				"jet_system(𝒥).filter",
			By(
				ultra,
				meet,
				arg.Have(
					"the large set lies in the set where they agree",
					"{i:prod(num, D) | «composed»(ρ₂, ρ₁, i)} ∩ "+
						"{i:prod(num, D) | «composed»(ρ, ρ₁, i)} ∩ "+
						"{z:prod(num, D) | probe_argument(C(z), additive_group(R(z)), I, v(z))} ⊆ "+
						"{z:prod(num, D) | "+
						"    ∀w:(num → num). w ∈ cone_assignments(C(z)) ⇒ «twice»(ρ, ρ₁, z, w) = «twice»(ρ₂, ρ₁, z, w)}",
					BySets(pointwise)),
				ultrafilter.UltraOnDef))
		congruent := arg.Have(
			"so the contexts supply the jet modulo p^L on the reduction modulo p^d reduced further as well",
			"«supplied»(«jet»(L, m, Q₁, ρ₁), «twice»(ρ, ρ₁))",
			By(
				system,
				onCoded,
				valueTwice,
				agree,
				arg.Have(
					"the supply on the value reduced modulo p^L' and then modulo p^L, in the limit",
					"«supplied»(«jet»(L, m, Q₁, ρ₁), «twice»(ρ₂, ρ₁))",
					By(suppliedTwice, tensor_window.WindowSuppliedDef)),
				probe_limit.ProbeLimitSuppliedCongruence.At(
					filter,
					arg.TermAs[Fun[Prod[Nat, D], FieldOps[windowCell]]]("window_field(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], windowCell, Real]]("window_valuation(jet_system(𝒥))"),
					arg.TermAs[Fun2[Prod[Nat, D], SiteTensor[windowCell, Fun[Nat, Real]], Real]](
						"window_price(jet_system(𝒥))"),
					arg.TermAs[Fun[Prod[Nat, D], GroupOps[Nat]]]("λz:prod(num, D). additive_group(Q₁(z))"),
					arg.TermAs[Fun[Prod[Nat, D], Prod[Real, Real]]]("λz:prod(num, D). I"),
					C,
					arg.TermAs[Fun[Prod[Nat, D], ConeProbe[windowCell]]]("«jet»(L, m, Q₁, ρ₁)"),
					arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«twice»(ρ₂, ρ₁)"),
					arg.TermAs[Fun2[Prod[Nat, D], Fun[Nat, Nat], Nat]]("«twice»(ρ, ρ₁)"))))
		arg.Show(
			"the jet of the short frame on Q is a probe of the limit, supplied on the reduction",
			By(
				onShort,
				together,
				arg.Have(
					"the contexts supply the jet modulo p^L on the reduction reduced further, in the window system",
					"window_supplied(jet_system(𝒥), C, «jet»(L, m, Q₁, ρ₁), «twice»(ρ, ρ₁))",
					By(congruent, tensor_window.WindowSuppliedDef))))
	}),
})}
