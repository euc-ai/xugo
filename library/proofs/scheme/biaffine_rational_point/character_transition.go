package biaffine_rational_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	cm "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	rh "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AffineCharacterTransition — above zero the second chart ideal is the whole
// chart. Else the first character extends to the overlap, where every function
// with a cleared denominator is evaluated from its numerator and the inverse coordinate.
var AffineCharacterTransition = affineCharacterTransitionThm{family.Add(registry.ProofEntry{
	Name: "AffineCharacterTransition",
	Key:  "prop_d8c61643c9a31437",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "otherIdeal", Text: "V ∩ ideal_span(R,ring_kernel(R.zero,U,a))"},
			{Name: "P", Text: "(ring_kernel(R.zero,U,a),«otherIdeal»)"},
			{Name: "pow", Text: "λx:A. λn:num. monoid_pow(R.mul,R.one,x,n)"},
		},
		Binders: "∀R:ring_ops(A). ∀U V:set(A). ∀t s:A. ∀k:set(A). ∀inv a:(A → A).",
		Hypotheses: []string{
			"biaffine(R,U,V,t,s)",
			"ring_subfield(R,inv,k)",
			"k ⊆ U",
			"k ⊆ V",
			"ring_homomorphism(restrict_ring(R,U),restrict_ring(R,k),a)",
			"∀x:A. x ∈ k ⇒ a(x)=x",
		},
		Conclusion: "biaffine_rational_point(R,k,U,V,«P») ∧ " +
			"ring_kernel(R.zero,U,a) ≠ U ∧ " +
			"(a(t)=R.zero ⇒ «otherIdeal»=V) ∧ " +
			"(a(t) ≠ R.zero ⇒ " +
			"    ∃b:(A → A). " +
			"        ring_homomorphism(R,restrict_ring(R,k),b) ∧ " +
			"        (∀z:A. z ∈ U ⇒ b(z)=a(z)) ∧ " +
			"        (∀z:A. z ∈ k ⇒ b(z)=z) ∧ " +
			"        R.mul(a(t),b(s))=R.one ∧ " +
			"        «otherIdeal»=ring_kernel(R.zero,V,b) ∧ " +
			"        (∀z:A. ∀n:num. " +
			"            z ∈ V ∧ R.mul(«pow»(t,n),z) ∈ U ⇒ b(z)=R.mul(«pow»(b(s),n),a(R.mul(«pow»(t,n),z)))))",
	}, func(
		p *Argument,
		R *Expr[RingOps[A]],
		U, V *Expr[Set[A]],
		t, s *Expr[A],
		k *Expr[Set[A]],
		inv, a *Arrow[A, A],
		affine, kField, kU, kV, hom, fix Fact,
	) {
		K := p.TermAs[RingOps[A]]("restrict_ring(R,k)")
		P := p.TermAs[Prod[Set[A], Set[A]]]("«P»")
		data := p.Unfolded(affine, lattice_pair.BiaffineDef)
		ring := p.Have(
			"the overlap is a commutative ring",
			"comm_ring_on(R)",
			By(data))
		fields := p.Have(
			"both charts and both coordinates lie in the overlap",
			"U ⊆ R.carrier ∧ V ⊆ R.carrier ∧ t ∈ R.carrier ∧ s ∈ R.carrier",
			BySets(data, comm_ring.SubringSubset.At(R, U), comm_ring.SubringSubset.At(R, V)))
		coord := p.Have(
			"the components of the rational point are its two ideals",
			"fst(«P»)=ring_kernel(R.zero,U,a) ∧ snd(«P»)=«otherIdeal»",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			Basic())
		point := p.Have(
			"the chart character gives a rational point on the first chart",
			"biaffine_rational_point(R,k,U,V,«P») ∧ ring_kernel(R.zero,U,a)≠U",
			Derive(func(d *Argument) {
				rep := d.Have(
					"the given character is a witness for this pair",
					"∃φ:(A → A). "+
						"    ring_homomorphism(restrict_ring(R,U),restrict_ring(R,k),φ) ∧ "+
						"    (∀x:A. x ∈ k ⇒ φ(x)=x) ∧ "+
						"    «P»=(ring_kernel(R.zero,U,φ),V ∩ ideal_span(R,ring_kernel(R.zero,U,φ)))",
					Derive(func(z *Argument) {
						z.Take(a)
						z.Show(
							"its point pair has the prescribed two components",
							By(hom, fix))
					}))
				d.Show(
					"the character describes a first-chart rational point",
					By(coord, affine, kField, kU, kV, rep, RationalPointHomomorphism.At(R, U, V, t, s, k, inv, P)))
			}))
		atZero := p.Have(
			"the zero coordinate puts the point off the second chart",
			"a(t)=R.zero ⇒ «otherIdeal»=V",
			Derive(func(d *Argument) {
				zero := d.Assume()
				member := d.Have(
					"the first ideal contains the chart coordinate",
					"t ∈ ring_kernel(R.zero,U,a)",
					BySets(data, zero, rh.RingKernelDef.At(d.TermAs[A]("R.zero"), U, a)))
				d.Show(
					"the overlap criterion forces the second component to be the full chart",
					By(point, affine, kField, kU, kV, coord, member, RationalPointOverlap.At(R, U, V, t, s, k, inv, P)))
			}))
		nonzero := p.Have(
			"at a nonzero coordinate the extension computes all second-chart values",
			Statement{
				Hypotheses: []string{
					"a(t) ≠ R.zero",
				},
				Conclusion: "∃b:(A → A). " +
					"    ring_homomorphism(R, restrict_ring(R, k), b) ∧ " +
					"    (∀z:A. z ∈ U ⇒ b(z) = a(z)) ∧ " +
					"    (∀z:A. z ∈ k ⇒ b(z) = z) ∧ " +
					"    R.mul(a(t), b(s)) = R.one ∧ " +
					"    «otherIdeal» = ring_kernel(R.zero, V, b) ∧ " +
					"    (∀z:A. ∀n:num. " +
					"        z ∈ V ∧ R.mul(«pow»(t, n), z) ∈ U ⇒ " +
					"        b(z) = R.mul(«pow»(b(s), n), a(R.mul(«pow»(t, n), z))))",
			},
			Derive(func(d *Argument) {
				nz := d.Assume()
				b, lift := d.ObtainAs[Fun[A, A]](
					"extend the character to the overlap",
					"∃b:(A → A). "+
						"    ring_homomorphism(R,restrict_ring(R,k),b) ∧ "+
						"    (∀z:A. z ∈ U ⇒ b(z)=a(z)) ∧ "+
						"    (∀z:A. z ∈ k ⇒ b(z)=z) ∧ "+
						"    ideal_span(R,ring_kernel(R.zero,U,a))=ring_kernel(R.zero,R.carrier,b)",
					By(
						data,
						fields,
						kField,
						kU,
						hom,
						fix,
						nz,
						ring_away.HomomorphismExtendsAway.At(R, k, inv, U, t, s, a)),
					Named("b"))
				ops := d.Have(
					"restriction keeps multiplication and one",
					"restrict_ring(R,k).mul=R.mul ∧ restrict_ring(R,k).one=R.one",
					Simp(Fwd(module_record.RestrictRingDef)),
					Basic())
				inverse := d.Have(
					"the value at s inverts the value at t",
					"R.mul(a(t),b(s))=R.one",
					By(lift, fields, data, ops, rh.MapOne.At(R, K, b), rh.MapMul.At(R, K, b, t, s)))
				kernel := d.Have(
					"the second ideal is the restricted kernel",
					"«otherIdeal»=ring_kernel(R.zero,V,b)",
					Simp(Fwd(set_basic.Extension)),
					BySets(
						lift,
						fields,
						rh.RingKernelDef.At(d.TermAs[A]("R.zero"), V, b),
						rh.RingKernelDef.At(d.TermAs[A]("R.zero"), d.TermAs[Set[A]]("R.carrier"), b)))
				values := d.Have(
					"multiplying by the inverse coordinate power recovers the value",
					"∀z:A. ∀n:num. z ∈ V ∧ R.mul(«pow»(t,n),z) ∈ U ⇒ b(z)=R.mul(«pow»(b(s),n),a(R.mul(«pow»(t,n),z)))",
					Derive(func(e *Argument) {
						z := e.FixAs[A]("z")
						n := e.FixAs[Nat]("n")
						given := e.Assume()
						sp := e.TermAs[A]("«pow»(s,n)")
						numer := e.TermAs[A]("R.mul(«pow»(t,n),z)")
						mon := comm_ring.MulMonoidOn.Read(ring)
						powers := e.Have(
							"the two powers are inverse elements of the overlap",
							"«pow»(s,n) ∈ R.carrier ∧ «pow»(t,n) ∈ R.carrier ∧ R.mul(«pow»(t,n),«pow»(s,n))=R.one",
							By(
								fields,
								data,
								cm.PowIn.Read(mon).AsFact().At(s, n),
								cm.PowIn.Read(mon).AsFact().At(t, n),
								cm.PowInverseOn.Read(mon).AsFact().At(t, s, n)))
						placed := e.Have(
							"the function and its numerator belong to the overlap",
							"z ∈ R.carrier ∧ R.mul(«pow»(t,n),z) ∈ R.carrier",
							BySets(given, fields))
						cancels := e.Have(
							"multiply the numerator by the inverse power",
							"R.mul(«pow»(s,n),R.mul(«pow»(t,n),z))=z",
							By(
								placed,
								powers,
								cm.AssocOn.Read(mon).AsFact().At(sp, e.TermAs[A]("«pow»(t,n)"), z),
								cm.CommOn.Read(mon).AsFact().At(sp, e.TermAs[A]("«pow»(t,n)")),
								cm.LeftIdentityOn.Read(mon).AsFact().At(z)))
						e.Show(
							"apply the character and its agreement on the numerator",
							By(
								lift,
								fields,
								ops,
								powers,
								placed,
								given,
								cancels,
								rh.RingMapPower.At(R, K, b, n, s),
								rh.MapMul.At(R, K, b, sp, numer)))
					}))
				d.Take(b)
				d.Show(
					"the extension restricts to both chart ideals with the indicated values",
					By(lift, inverse, kernel, values))
			}))
		p.Show(
			"the coordinate determines whether and how the character crosses the overlap",
			By(point, atZero, nonzero))
	}),
})}
