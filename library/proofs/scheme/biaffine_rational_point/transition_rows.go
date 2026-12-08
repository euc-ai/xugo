package biaffine_rational_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	cr "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	dom "github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// TransitionCoordinateRows — one denominator exponent for each function
// on the second chart suffices for all first-chart characters. Its residue
// on the overlap is a power of the inverse coordinate times the value of
// the numerator's parameter polynomial.
var TransitionCoordinateRows = transitionCoordinateRowsThm{family.Add(registry.ProofEntry{
	Name: "TransitionCoordinateRows",
	Key:  "prop_10c41bfa639e18f1",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "powR", Text: "λc:A. λm:num. monoid_pow(R.mul,R.one,c,m)"},
			{Name: "clear", Text: "λm:num. λz:A. R.mul(«powR»(t,m),z)"},
			{Name: "fixes", Text: "λa:(A → A). ∀c:A. c ∈ k ⇒ a(c)=c"},
			{Name: "pointIdeal", Text: "λa:(A → A). V ∩ ideal_span(R,ring_kernel(R.zero,U,a))"},
			{Name: "valueAt", Text: "λρ:(num → A). λz:A. polynomial_value(restrict_ring(R,k),Q(z),ρ)"},
		},
		Binders: "∀R:ring_ops(A). " +
			"∀U V:set(A). " +
			"∀t s:A. " +
			"∀k:set(A). " +
			"∀inv:(A → A). " +
			"∀S:set(num). " +
			"∀i:num. " +
			"∀Q:(A → (num → num) → A).",
		Hypotheses: []string{
			"biaffine(R,U,V,t,s)",
			"integral_domain_on(R)",
			"ring_subfield(R,inv,k)",
			"k ⊆ U",
			"k ⊆ V",
			"i ∈ S",
			"∀u:A. u ∈ U ⇒ Q(u) ∈ polynomial_algebra(restrict_ring(R,k),S)",
		},
		Conclusion: "∃n:(A → num). " +
			"    (∀z:A. " +
			"        z ∈ V ⇒ " +
			"        «clear»(n(z),z) ∈ U ∧ Q(«clear»(n(z),z)) ∈ polynomial_algebra(restrict_ring(R,k),S)) ∧ " +
			"    (∀a:(A → A). ∀ρ:(num → A). " +
			"        ring_homomorphism(restrict_ring(R,U),restrict_ring(R,k),a) ∧ " +
			"        «fixes»(a) ∧ " +
			"        (∀j:num. j ∈ S ⇒ ρ(j) ∈ k) ∧ " +
			"        (∀u:A. u ∈ U ⇒ a(u)=«valueAt»(ρ,u)) ⇒ " +
			"        (a(t)=R.zero ⇒ «pointIdeal»(a)=V) ∧ " +
			"        (a(t)≠R.zero ∧ R.mul(a(t),ρ(i))=R.one ⇒ " +
			"            ∃b:(A → A). " +
			"                ring_homomorphism(restrict_ring(R,V),restrict_ring(R,k),b) ∧ " +
			"                «fixes»(b) ∧ " +
			"                «pointIdeal»(a)=ring_kernel(R.zero,V,b) ∧ " +
			"                (∀z:A. z ∈ V ⇒ b(z)=R.mul(«powR»(ρ(i),n(z)),«valueAt»(ρ,«clear»(n(z),z))))))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		U, V *Expr[Set[A]],
		t, s *Expr[A],
		k *Expr[Set[A]],
		inv *Arrow[A, A],
		S *Expr[Set[Nat]],
		i *Expr[Nat],
		Q *Arrow[A, Fun[Fun[Nat, Nat], A]],
		datum, domain, kField, kU, kV, slot, polys Fact,
	) {
		K := a.TermAs[RingOps[A]]("restrict_ring(R,k)")
		C := a.TermAs[RingOps[A]]("restrict_ring(R,U)")
		charts := a.Unfolded(datum, lattice_pair.BiaffineDef)
		fields := a.Have(
			"both charts and the constants lie in the overlap",
			"U ⊆ R.carrier ∧ V ⊆ R.carrier ∧ k ⊆ R.carrier ∧ t ∈ U ∧ s ∈ V",
			BySets(charts, kU, cr.SubringSubset.At(R, U), cr.SubringSubset.At(R, V)))
		each := a.Have(
			"every function of the opposite chart has a numerator on the first",
			"∀z:A. z ∈ V ⇒ ∃m:num. «clear»(m,z) ∈ U",
			a.ForEach(func(z *Expr[A]) Action {
				return BySets(charts, fields, ring_away.RingAwayMember.At(R, U, t, z))
			}))
		n, cleared := a.ObtainAs[Fun[A, Nat]](
			"choose a denominator exponent independent of all characters",
			"∃n:(A → num). ∀z:A. z ∈ V ⇒ «clear»(n(z),z) ∈ U",
			By(
				each,
				functions.ChooseOn.At(a.TermAs[Fun[A, Fun[Nat, Bool]]]("λz:A. λm:num. «clear»(m,z) ∈ U"), V)),
			Named("n"))
		a.Take(n)
		inputs := a.Have(
			"all numerator polynomials are available on the first chart",
			"∀z:A. z ∈ V ⇒ «clear»(n(z),z) ∈ U ∧ Q(«clear»(n(z),z)) ∈ polynomial_algebra(restrict_ring(R,k),S)",
			By(cleared, polys))
		charValues := a.Have(
			"the same denominators work for all affine characters",
			Statement{
				Binders: "∀a:(A → A). ∀ρ:(num → A).",
				Hypotheses: []string{
					"ring_homomorphism(restrict_ring(R, U), restrict_ring(R, k), a)",
					"«fixes»(a)",
					"∀j:num. j ∈ S ⇒ ρ(j) ∈ k",
					"∀u:A. u ∈ U ⇒ a(u) = «valueAt»(ρ, u)",
				},
				Conclusion: "(a(t) = R.zero ⇒ «pointIdeal»(a) = V) ∧ " +
					"(a(t) ≠ R.zero ∧ R.mul(a(t), ρ(i)) = R.one ⇒ " +
					"    ∃b:(A → A). " +
					"        ring_homomorphism(restrict_ring(R, V), restrict_ring(R, k), b) ∧ " +
					"        «fixes»(b) ∧ " +
					"        «pointIdeal»(a) = ring_kernel(R.zero, V, b) ∧ " +
					"        (∀z:A. z ∈ V ⇒ b(z) = R.mul(«powR»(ρ(i), n(z)), «valueAt»(ρ, «clear»(n(z), z)))))",
			},
			Derive(func(a *Argument) {
				alpha := a.FixAs[Fun[A, A]]("a")
				a.FixAs[Fun[Nat, A]]("ρ")
				given := a.Assume()
				transition := GroupPremises(
					datum, kField, kU, kV, given, At(AffineCharacterTransition, R, U, V, t, s, k, inv, alpha))
				zero := a.Have(
					"above zero the point misses the second chart",
					"a(t)=R.zero ⇒ «pointIdeal»(a)=V",
					By(transition))
				offZero := a.Have(
					"away from zero the numerators compute the second character",
					Statement{
						Hypotheses: []string{
							"a(t) ≠ R.zero",
							"R.mul(a(t), ρ(i)) = R.one",
						},
						Conclusion: "∃b:(A → A). " +
							"    ring_homomorphism(restrict_ring(R, V), restrict_ring(R, k), b) ∧ " +
							"    «fixes»(b) ∧ " +
							"    «pointIdeal»(a) = ring_kernel(R.zero, V, b) ∧ " +
							"    (∀z:A. z ∈ V ⇒ b(z) = R.mul(«powR»(ρ(i), n(z)), «valueAt»(ρ, «clear»(n(z), z))))",
					},
					Derive(func(a *Argument) {
						nz := a.Assume()
						beta, lift := a.ObtainAs[Fun[A, A]](
							"extend the first character to the overlap where t is invertible",
							"∃b:(A → A). "+
								"    ring_homomorphism(R,restrict_ring(R,k),b) ∧ "+
								"    (∀z:A. z ∈ U ⇒ b(z)=a(z)) ∧ "+
								"    «fixes»(b) ∧ "+
								"    R.mul(a(t),b(s))=R.one ∧ "+
								"    «pointIdeal»(a)=ring_kernel(R.zero,V,b) ∧ "+
								"    (∀z:A. ∀m:num. z ∈ V ∧ «clear»(m,z) ∈ U ⇒ b(z)=R.mul(«powR»(b(s),m),a(«clear»(m,z))))",
							By(nz, transition),
							Named("b"))
						ops := a.Have(
							"the chart and constant rings use the given carriers",
							"restrict_ring(R,U).carrier=U ∧ restrict_ring(R,k).carrier=k",
							By(mr.RestrictRingDef.At(R, U), mr.RestrictRingDef.At(R, k)))
						legal := a.Have(
							"the coordinate, its inverse residue and the specified inverse value lie in the overlap",
							"a(t) ∈ R.carrier ∧ b(s) ∈ R.carrier ∧ ρ(i) ∈ R.carrier",
							BySets(given, slot, lift, fields, ops, rh.MapIn.At(C, K, alpha, t), rh.MapIn.At(R, K, beta, s)))
						same := a.Have(
							"the supplied inverse coordinate is the residue of s",
							"b(s)=ρ(i)",
							By(
								nz,
								lift,
								domain,
								legal,
								dom.MulCancelLeft.At(R, a.TermAs[A]("a(t)"), a.TermAs[A]("b(s)"), a.TermAs[A]("ρ(i)"))))
						restricted := a.Have(
							"the overlap character restricts to the second chart",
							"ring_homomorphism(restrict_ring(R,V),restrict_ring(R,k),b)",
							By(charts, lift, rh.RingHomRestrictSource.At(R, K, beta, V)))
						values := a.Have(
							"the numerator polynomial computes the residue on the second chart",
							"∀z:A. z ∈ V ⇒ b(z)=R.mul(«powR»(ρ(i),n(z)),«valueAt»(ρ,«clear»(n(z),z)))",
							Derive(func(d *Argument) {
								z := d.FixAs[A]("z")
								member := d.Assume()
								num := d.Have(
									"the first character evaluates the chosen numerator",
									"a(«clear»(n(z),z))=«valueAt»(ρ,«clear»(n(z),z))",
									By(member, cleared.At(z), given))
								law := d.Have(
									"the overlap character evaluates the fraction using its chosen denominator exponent",
									"b(z)=R.mul(«powR»(b(s),n(z)),a(«clear»(n(z),z)))",
									By(member, cleared.At(z), lift))
								d.Show(
									"substitute the inverse coordinate and the numerator value",
									By(law, num, same))
							}))
						a.Take(beta)
						a.Show(
							"the restricted character has the required kernel and residue polynomials",
							By(restricted, lift, values))
					}))
				a.Show(
					"the two cases give the opposite chart ideal",
					By(zero, offZero))
			}))
		a.Show(
			"the exponent choice and character laws hold together",
			By(inputs, charValues))
	}),
})}
