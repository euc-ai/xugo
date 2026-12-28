// juxtapose.go — a restriction through truncations of a family of tensors on numbered legs lifts to
// the juxtapositions of the family with a common left factor.

package truncation_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationRestrictionLeftFactor — a restriction through truncations from U to V, the legs at the
// sites v, lifts to the juxtapositions with a common left factor L on l legs at the sites s, U and V
// read at φ(e): the juxtaposition with U is of the factor form over U on the legs l + j, j < m, the
// factor being L's coefficient where the labels past l + m are zero and zero elsewhere, and the
// juxtaposition with V is of the form over V with the same factor, a coefficient of U or V vanishing
// where a label past m is not zero (index_placement.SiteFactorFormJuxtaposeSecond); so
// TruncationRestrictionFactor lifts the restriction, on any finite set of sites holding S and the
// sites of the legs.
var TruncationRestrictionLeftFactor = truncationRestrictionLeftFactorThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionLeftFactor",
	Key:  "prop_ce9177295fc4093c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(B). " +
			"∀E:set(D). " +
			"∀P:set(C). " +
			"∀U V:(D → site_tensor(A, num)). " +
			"∀L:(C → site_tensor(A, num)). " +
			"∀s v:(num → B). " +
			"∀φ:(C → D). " +
			"∀l m:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"truncation_restriction(K, ν, S, E, V, v, U, v)",
			"∀e:C. e ∈ P ⇒ φ(e) ∈ E",
			"∀d e:C. d ∈ P ∧ e ∈ P ⇒ L(d).labels = L(e).labels",
			"∀d e:D. d ∈ E ∧ e ∈ E ⇒ U(d).labels = U(e).labels",
			"∀e:D. ∀j:num. e ∈ E ∧ m ≤ j ⇒ U(e).labels(j) = {λk:num. 0} ∧ V(e).labels(j) = {λk:num. 0}",
			"∀e:D. ∀y:(num → num → num). e ∈ E ⇒ U(e).coeff(y) ∈ K.carrier ∧ V(e).coeff(y) ∈ K.carrier",
			"∀e:D. ∀y:(num → num → num). ∀j:num. " +
				"    e ∈ E ∧ m ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ U(e).coeff(y) = K.zero ∧ V(e).coeff(y) = K.zero",
			"∀e:C. ∀y:(num → num → num). e ∈ P ⇒ L(e).coeff(y) ∈ K.carrier",
			"finite(T)",
			"S ⊆ T",
			"∀j:num. j < l ⇒ s(j) ∈ T",
			"∀j:num. j < m ⇒ v(j) ∈ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, P, «target», «joinedSites», «source», «joinedSites»)",
		Abbrev: Abbrev{
			// L beside U, and L beside V, read at φ(e).
			{Name: "source", Text: "λe:C. site_juxtapose(field_ring(K), l, L(e), U(φ(e)))"},
			{Name: "target", Text: "λe:C. site_juxtapose(field_ring(K), l, L(e), V(φ(e)))"},
			// The legs of L at the sites s, then the legs of U and V at the sites v.
			{Name: "joinedSites", Text: "λj:num. COND(j < l, s(j), v(j - l))"},
			// L's coefficient on the legs below l where the labels past l + m are zero, zero elsewhere.
			{Name: "factor", Text: "λe:C. λy:(num → num → num). " +
				"    COND(∀i:num. l + m ≤ i ⇒ y(i) = (λk:num. 0), " +
				"        L(e).coeff(λj:num. COND(j < l, y(j), λk:num. 0)), " +
				"        field_ring(K).zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S, T *Expr[Set[B]],
		E *Expr[Set[D]],
		P *Expr[Set[C]],
		U, V *Arrow[D, SiteTensor[A, Nat]],
		L *Arrow[C, SiteTensor[A, Nat]],
		s, v *Arrow[Nat, B],
		φ *Arrow[C, D],
		l, m *Expr[Nat],
		isField field.FieldFact[on.K],
		unitIntegral, restricted, into, formatL, formatU, labelsOff, coeffIn, coeffOff, coeffL, finiteT, inT, sitesL, sitesV Fact,
	) {
		labels := a.Have(
			"a juxtaposition carries the left factor's labels below l and the right factor's from l on",
			"∀X Y:site_tensor(A, num). ∀j:num. "+
				"    site_juxtapose(field_ring(K), l, X, Y).labels(j) = COND(j < l, X.labels(j), Y.labels(j - l))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		newLegs := a.Have(
			"a leg l + j is past the left factor's legs and is the right factor's leg j",
			"∀j:num. ¬(l + j < l) ∧ l + j - l = j",
			ByArith())
		format := a.Have(
			"the juxtapositions with U share one format",
			"∀d e:C. d ∈ P ∧ e ∈ P ⇒ «source»(d).labels = «source»(e).labels",
			By(labels, formatL, formatU, into))
		pastLegs := a.Have(
			"past l + m the juxtaposition with U carries the one label of zero",
			"∀e:C. ∀k:num. e ∈ P ∧ l + m ≤ k ⇒ «source»(e).labels(k) = {λi:num. 0}",
			Derive(func(b *Argument) {
				e := b.FixAs[C]("e")
				k := b.FixAs[Nat]("k")
				given := b.Assume()
				beyond := b.Have(
					"k is past the legs of L, and k - l past m",
					"¬(k < l) ∧ m ≤ k - l",
					ByArith(given))
				b.Show(
					"where U carries the label of zero",
					By(
						given,
						beyond,
						into.At(e),
						labels.At(L.Apply(e), U.Apply(φ.Apply(e)), k),
						labelsOff.At(φ.Apply(e), b.TermAs[Nat]("k - l"))))
			}))
		offLegs := a.Have(
			"off those legs the two juxtapositions carry the same labels",
			"∀e:C. ∀k:num. e ∈ P ∧ (∀j:num. j < m ⇒ k ≠ l + j) ⇒ «target»(e).labels(k) = «source»(e).labels(k)",
			Derive(func(b *Argument) {
				e := b.FixAs[C]("e")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Assume(),
					"e lies in P",
					"k is no leg l + j")
				inP, noLeg := given[0], given[1]
				side := b.Have(
					"so k is a leg of L or lies past l + m",
					"k < l ∨ m ≤ k - l",
					ByArith(noLeg.At(b.TermAs[Nat]("k - l"))))
				b.Show(
					"where both carry L's labels or the label of zero",
					By(
						inP,
						side,
						into.At(e),
						labels.At(L.Apply(e), U.Apply(φ.Apply(e)), k),
						labels.At(L.Apply(e), V.Apply(φ.Apply(e)), k),
						labelsOff.At(φ.Apply(e), b.TermAs[Nat]("k - l"))))
			}))
		placed := a.Have(
			"the leg l + j, j < m, lies below l + m and stands at v(j)",
			"∀j:num. j < m ⇒ l + j < l + m ∧ «joinedSites»(l + j) = v(j)",
			ByArith(newLegs))
		sitesIn := a.Have(
			"every leg of the juxtapositions stands at a site of T",
			"∀k:num. k < l + m ⇒ «joinedSites»(k) ∈ T",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("k < l"))
				b.When(
					"a leg of L stands at a site s(k)",
					func(c *Argument, left Fact) {
						c.Show(
							"which lies in T",
							By(left, sitesL.At(k)))
					})
				b.Otherwise(
					"a leg of U stands at a site v(k - l)",
					func(c *Argument, right Fact) {
						leg := c.Have(
							"k - l is a leg of U",
							"k - l < m",
							ByArith(right, below))
						c.Show(
							"which lies in T",
							By(right, leg, sitesV.At(c.TermAs[Nat]("k - l"))))
					})
			}))
		ring := field.RingOn.Read(isField)
		factorIn := a.Have(
			"the factor lies in K",
			"∀e:C. ∀y:(num → num → num). e ∈ P ⇒ «factor»(e, y) ∈ K.carrier",
			By(coeffL, comm_ring.ZeroIn.Read(ring)))
		besideU := a.Have(
			"beside L(e), U(φ(e)) is read on the legs l + j, with L's coefficient as the factor",
			Statement{
				Binders:    "∀e:C.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "site_factor_form(field_ring(K), «source»(e), U(φ(e)), λj:num. l + j, m, «factor»(e))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[C]("e")
				inP := b.Assume()
				member := b.Have(
					"φ(e) is an index of E",
					"φ(e) ∈ E",
					By(inP, into.At(e)))
				leftIn := b.Have(
					"L(e)'s coefficients lie in K",
					"∀y:(num → num → num). L(e).coeff(y) ∈ K.carrier",
					By(inP, coeffL.At(e)))
				pastLegs := b.Have(
					"U(φ(e)) carries only the label of zero from the leg m on",
					"∀j:num. m ≤ j ⇒ U(φ(e)).labels(j) = {λk:num. 0}",
					By(member, labelsOff.At(φ.Apply(e))))
				rightIn := b.Have(
					"its coefficients lie in K",
					"∀y:(num → num → num). U(φ(e)).coeff(y) ∈ K.carrier",
					By(member, coeffIn.At(φ.Apply(e))))
				rightOff := b.Have(
					"and vanish where a label from the leg m on is not zero",
					"∀y:(num → num → num). ∀j:num. m ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ U(φ(e)).coeff(y) = K.zero",
					By(member, coeffOff.At(φ.Apply(e))))
				b.Show(
					"a juxtaposition is of the factor form over its second block",
					By(
						pastLegs,
						leftIn,
						rightIn,
						rightOff,
						index_placement.SiteFactorFormJuxtaposeSecond.Read(ring).At(l, m, L.Apply(e), U.Apply(φ.Apply(e)))))
			}))
		besideV := a.Have(
			"and so is V(φ(e)), with the same factor",
			Statement{
				Binders:    "∀e:C.",
				Hypotheses: []string{"e ∈ P"},
				Conclusion: "site_factor_form(field_ring(K), «target»(e), V(φ(e)), λj:num. l + j, m, «factor»(e))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[C]("e")
				inP := b.Assume()
				member := b.Have(
					"φ(e) is an index of E",
					"φ(e) ∈ E",
					By(inP, into.At(e)))
				leftIn := b.Have(
					"L(e)'s coefficients lie in K",
					"∀y:(num → num → num). L(e).coeff(y) ∈ K.carrier",
					By(inP, coeffL.At(e)))
				pastLegs := b.Have(
					"V(φ(e)) carries only the label of zero from the leg m on",
					"∀j:num. m ≤ j ⇒ V(φ(e)).labels(j) = {λk:num. 0}",
					By(member, labelsOff.At(φ.Apply(e))))
				rightIn := b.Have(
					"its coefficients lie in K",
					"∀y:(num → num → num). V(φ(e)).coeff(y) ∈ K.carrier",
					By(member, coeffIn.At(φ.Apply(e))))
				rightOff := b.Have(
					"and vanish where a label from the leg m on is not zero",
					"∀y:(num → num → num). ∀j:num. m ≤ j ∧ y(j) ≠ (λk:num. 0) ⇒ V(φ(e)).coeff(y) = K.zero",
					By(member, coeffOff.At(φ.Apply(e))))
				b.Show(
					"a juxtaposition is of the factor form over its second block",
					By(
						pastLegs,
						leftIn,
						rightIn,
						rightOff,
						index_placement.SiteFactorFormJuxtaposeSecond.Read(ring).At(l, m, L.Apply(e), V.Apply(φ.Apply(e)))))
			}))
		a.Show(
			"so the restriction from U to V lifts to the juxtapositions",
			By(
				isField,
				unitIntegral,
				restricted,
				into,
				besideU,
				besideV,
				format,
				coeffIn,
				placed,
				pastLegs,
				offLegs,
				factorIn,
				finiteT,
				inT,
				sitesIn,
				At(
					TruncationRestrictionFactor,
					K,
					ν,
					S,
					T,
					E,
					P,
					U,
					V,
					a.TermAs[Fun[C, SiteTensor[A, Nat]]]("«source»"),
					a.TermAs[Fun[C, SiteTensor[A, Nat]]]("«target»"),
					v,
					a.TermAs[Fun[Nat, B]]("«joinedSites»"),
					φ,
					a.TermAs[Fun[Nat, Nat]]("λj:num. l + j"),
					m,
					a.TermAs[Nat]("l + m"),
					a.TermAs[Fun2[C, Op[Nat], A]]("«factor»"))))
	}),
})}

// TruncationRestrictionJuxtapose — two restrictions through truncations, of families on m and on n
// numbered legs, read along maps f and g of a third index set, give one of their juxtapositions: the
// first family's members placed on the legs below m at the sites v, the second's after them at the
// sites w. The first restriction lifts to the juxtapositions with the second family's source beside
// it, each of the factor form over its first block with the second source's coefficient on the legs
// past m as the factor (index_placement.SiteFactorFormJuxtaposeFirst, TruncationRestrictionFactor);
// then the second, read along g, lifts to the juxtapositions with the
// first family's target as a common left factor (TruncationRestrictionLeftFactor), the second
// families' coefficients vanishing where a label past their n legs is not zero. The two lifts
// compose (TruncationRestrictionCompose).
var TruncationRestrictionJuxtapose = truncationRestrictionJuxtaposeThm{family.Add(registry.ProofEntry{
	Name: "TruncationRestrictionJuxtapose",
	Key:  "prop_5e5e3102e3de13e4",
	Reading: "Each family is read along its own map, so an index of E stands for a pair " +
		"of indices of the two families. The second families' coefficients vanish past " +
		"their n legs, as those of a tensor on the legs do; the first families' need not.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S₁ S₂ T:set(B). " +
			"∀E₁:set(C). " +
			"∀E₂:set(D). " +
			"∀E:set(Z). " +
			"∀X₁ Y₁:(C → site_tensor(A, num)). " +
			"∀X₂ Y₂:(D → site_tensor(A, num)). " +
			"∀f:(Z → C). " +
			"∀g:(Z → D). " +
			"∀v w:(num → B). " +
			"∀m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"truncation_restriction(K, ν, S₁, E₁, X₁, v, Y₁, v)",
			"truncation_restriction(K, ν, S₂, E₂, X₂, w, Y₂, w)",
			"∀e:Z. e ∈ E ⇒ f(e) ∈ E₁ ∧ g(e) ∈ E₂",
			"∀d e:Z. " +
				"    d ∈ E ∧ e ∈ E ⇒ " +
				"    X₁(f(d)).labels = X₁(f(e)).labels ∧ " +
				"    Y₁(f(d)).labels = Y₁(f(e)).labels ∧ " +
				"    Y₂(g(d)).labels = Y₂(g(e)).labels",
			"∀e:C. ∀j:num. e ∈ E₁ ∧ m ≤ j ⇒ X₁(e).labels(j) = {λk:num. 0} ∧ Y₁(e).labels(j) = {λk:num. 0}",
			"∀e:D. ∀j:num. e ∈ E₂ ∧ n ≤ j ⇒ X₂(e).labels(j) = {λk:num. 0} ∧ Y₂(e).labels(j) = {λk:num. 0}",
			"∀e:C. ∀y:(num → num → num). e ∈ E₁ ⇒ X₁(e).coeff(y) ∈ K.carrier ∧ Y₁(e).coeff(y) ∈ K.carrier",
			"∀e:D. ∀y:(num → num → num). e ∈ E₂ ⇒ X₂(e).coeff(y) ∈ K.carrier ∧ Y₂(e).coeff(y) ∈ K.carrier",
			"∀e:D. ∀y:(num → num → num). ∀j:num. e ∈ E₂ ∧ n ≤ j ∧ X₂(e).coeff(y) ≠ K.zero ⇒ y(j) = (λk:num. 0)",
			"∀e:D. ∀y:(num → num → num). ∀j:num. e ∈ E₂ ∧ n ≤ j ∧ Y₂(e).coeff(y) ≠ K.zero ⇒ y(j) = (λk:num. 0)",
			"finite(T)",
			"S₁ ⊆ T",
			"S₂ ⊆ T",
			"image(v, {j:num | j < m}) ⊆ T",
			"image(w, {j:num | j < n}) ⊆ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, E, «target», «sites», «source», «sites»)",
		Abbrev: Abbrev{
			// The juxtapositions of the two sources, of the first target with the second source, and of
			// the two targets.
			{Name: "source", Text: "λe:Z. site_juxtapose(field_ring(K), m, Y₁(f(e)), Y₂(g(e)))"},
			{Name: "middle", Text: "λe:Z. site_juxtapose(field_ring(K), m, X₁(f(e)), Y₂(g(e)))"},
			{Name: "target", Text: "λe:Z. site_juxtapose(field_ring(K), m, X₁(f(e)), X₂(g(e)))"},
			// The factor beside the first family: the second source's coefficient on the legs past m.
			{Name: "secondFactor", Text: "λe:Z. λy:(num → num → num). Y₂(g(e)).coeff(λj:num. y(m + j))"},
		},
	}, func(
		a *Argument,
		K, ν, S1, S2, T, E1, E2, E, X1, Y1, X2, Y2, f, g, v, w, m, n Term,
		isField, oneIntegral, first, second, into, formats, firstLegs, secondLegs, firstField, secondField,
		targetVanishes, sourceVanishes, finiteT, firstSites, secondSites, firstImage, secondImage Fact,
	) {
		juxtaposed := a.Have(
			"a juxtaposition reads its first tensor on the legs "+
				"below m and its second, moved back by m, on the others",
			"(∀P Q:site_tensor(A, num). ∀j:num. "+
				"    site_juxtapose(field_ring(K), m, P, Q).labels(j) = "+
				"    COND(j < m, P.labels(j), Q.labels(j - m))) ∧ "+
				"(∀P Q:site_tensor(A, num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), m, P, Q).coeff(y) = "+
				"    K.mul(P.coeff(λj:num. COND(j < m, y(j), λk:num. 0)), Q.coeff(λj:num. y(m + j))))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef))
		sitesIn := a.Have(
			"every leg of the juxtaposition stands at a site of T",
			"∀k:num. k < m + n ⇒ COND(k < m, v(k), w(k - m)) ∈ T",
			Derive(func(b *Argument) {
				b.Fix("k")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("k < m"))
				b.When(
					"a leg of the first block stands at its site under v",
					func(c *Argument, firstBlock Fact) {
						c.Show(
							"a site of the first family",
							BySets(firstBlock, firstImage))
					})
				b.Otherwise(
					"a leg of the second block stands at its site under w",
					func(c *Argument, secondBlock Fact) {
						within := c.Have(
							"it is the leg k - m of the second block",
							"k - m < n",
							ByArith(secondBlock, below))
						c.Show(
							"a site of the second family",
							BySets(secondBlock, within, secondImage))
					})
			}))
		middle := a.Have(
			"the first restriction lifts past the legs of the second source",
			"truncation_restriction(K, ν, T, E, «middle», «sites», «source», «sites»)",
			Derive(func(b *Argument) {
				format := b.Have(
					"the source has one format, as both its blocks have",
					Statement{
						Binders:    "∀d e:Z.",
						Hypotheses: []string{"d ∈ E", "e ∈ E"},
						Conclusion: "site_juxtapose(field_ring(K), m, Y₁(f(d)), Y₂(g(d))).labels = " +
							"site_juxtapose(field_ring(K), m, Y₁(f(e)), Y₂(g(e))).labels",
					},
					By(formats, tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
				placed := b.Have(
					"there they stand at their sites under v",
					"∀j:num. j < m ⇒ j < m + n ∧ COND(j < m, v(j), w(j - m)) = v(j)",
					ByArith())
				beyond := b.Have(
					"past the m + n legs the source has only the label of zero",
					Statement{
						Binders:    "∀e:Z. ∀k:num.",
						Hypotheses: []string{"e ∈ E", "m + n ≤ k"},
						Conclusion: "site_juxtapose(field_ring(K), m, Y₁(f(e)), Y₂(g(e))).labels(k) = {λk:num. 0}",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("k")
						past := c.Assume()
						c.Show(
							"the second block has only that label past its n legs",
							ByArith(juxtaposed, secondLegs.At(c.Term("g(e)"), c.Term("k - m")), into, past))
					}))
				offLegs := b.Have(
					"off them both read the second source",
					Statement{
						Binders:    "∀e:Z. ∀k:num.",
						Hypotheses: []string{"e ∈ E", "∀j:num. j < m ⇒ k ≠ j"},
						Conclusion: "site_juxtapose(field_ring(K), m, X₁(f(e)), Y₂(g(e))).labels(k) = " +
							"site_juxtapose(field_ring(K), m, Y₁(f(e)), Y₂(g(e))).labels(k)",
					},
					By(juxtaposed))
				factorIn := b.Have(
					"the second source's coefficients lie in K",
					"∀e:Z. ∀y:(num → num → num). e ∈ E ⇒ «secondFactor»(e, y) ∈ K.carrier",
					By(secondField, into))
				ops := b.Term("field_ring(K)")
				besideSource := b.Have(
					"the source reads the first source on its legs below "+
						"m, with the second source's coefficient as the factor",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «source»(e), " +
							"    Y₁(f(e)), " +
							"    λj:num. j, " +
							"    m, " +
							"    «secondFactor»(e))",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						inE := c.Assume()
						c.Show(
							"a juxtaposition is of the factor form over its first block",
							By(
								inE,
								into,
								firstLegs,
								At(index_placement.SiteFactorFormJuxtaposeFirst, ops, m, c.Term("Y₁(f(e))"), c.Term("Y₂(g(e))"))))
					}))
				besideMiddle := b.Have(
					"and the middle reads the first target there, with the same factor",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «middle»(e), " +
							"    X₁(f(e)), " +
							"    λj:num. j, " +
							"    m, " +
							"    «secondFactor»(e))",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						inE := c.Assume()
						c.Show(
							"a juxtaposition is of the factor form over its first block",
							By(
								inE,
								into,
								firstLegs,
								At(index_placement.SiteFactorFormJuxtaposeFirst, ops, m, c.Term("X₁(f(e))"), c.Term("Y₂(g(e))"))))
					}))
				b.Show(
					"the first restriction carried through the factor",
					By(
						isField,
						oneIntegral,
						first,
						into,
						besideSource,
						besideMiddle,
						format,
						firstField,
						placed,
						beyond,
						offLegs,
						factorIn,
						finiteT,
						firstSites,
						sitesIn,
						At(
							TruncationRestrictionFactor,
							K, ν, S1, T, E1, E, Y1, X1,
							b.Term("«source»"),
							b.Term("«middle»"),
							v,
							b.Term("«sites»"),
							f,
							b.Term("λj:num. j"),
							m,
							b.Term("m + n"),
							b.Term("«secondFactor»"))))
			}))
		alongX := a.Term("λe:Z. X₂(g(e))")
		alongY := a.Term("λe:Z. Y₂(g(e))")
		secondAlong := a.Have(
			"the second restriction, read along g, which sends E into E₂",
			"truncation_restriction(K, ν, S₂, E, λe:Z. X₂(g(e)), w, λe:Z. Y₂(g(e)), w)",
			By(second, into, At(TruncationRestrictionReindex, K, ν, S2, E, E2, g, X2, Y2, w, w)))
		leftFormat := a.Have(
			"the first targets, read along f, have common labels",
			"∀d e:Z. d ∈ E ∧ e ∈ E ⇒ X₁(f(d)).labels = X₁(f(e)).labels",
			By(formats))
		rightFormat := a.Have(
			"and so have the second sources, read along g",
			"∀d e:Z. d ∈ E ∧ e ∈ E ⇒ Y₂(g(d)).labels = Y₂(g(e)).labels",
			By(formats))
		rightLegs := a.Have(
			"past their n legs the second families, read along g, have only the label of zero",
			"∀e:Z. ∀j:num. e ∈ E ∧ n ≤ j ⇒ Y₂(g(e)).labels(j) = {λk:num. 0} ∧ X₂(g(e)).labels(j) = {λk:num. 0}",
			By(secondLegs, into))
		rightField := a.Have(
			"their coefficients lie in K",
			"∀e:Z. ∀y:(num → num → num). e ∈ E ⇒ Y₂(g(e)).coeff(y) ∈ K.carrier ∧ X₂(g(e)).coeff(y) ∈ K.carrier",
			By(secondField, into))
		rightVanish := a.Have(
			"and vanish where a label past the n legs is not zero",
			Statement{
				Binders:    "∀e:Z. ∀y:(num → num → num). ∀j:num.",
				Hypotheses: []string{"e ∈ E", "n ≤ j", "y(j) ≠ (λk:num. 0)"},
				Conclusion: "Y₂(g(e)).coeff(y) = K.zero ∧ X₂(g(e)).coeff(y) = K.zero",
			},
			By(targetVanishes, sourceVanishes, into))
		leftField := a.Have(
			"the coefficients of the first targets, read along f, lie in K",
			"∀e:Z. ∀y:(num → num → num). e ∈ E ⇒ X₁(f(e)).coeff(y) ∈ K.carrier",
			By(firstField, into))
		placed := a.Have(
			"the legs of both blocks stand at sites of T",
			"(∀j:num. j < m ⇒ v(j) ∈ T) ∧ (∀j:num. j < n ⇒ w(j) ∈ T)",
			BySets(firstImage, secondImage))
		identity := a.Have(
			"the families read along g are indexed by E itself",
			"∀e:Z. e ∈ E ⇒ e ∈ E",
			BySets())
		target := a.Have(
			"the second restriction lifts to the juxtapositions "+
				"with the first target as the common left factor",
			"truncation_restriction(K, ν, T, E, «target», «sites», «middle», «sites»)",
			By(
				isField,
				oneIntegral,
				secondAlong,
				identity,
				leftFormat,
				rightFormat,
				rightLegs,
				rightField,
				rightVanish,
				leftField,
				finiteT,
				secondSites,
				placed,
				At(
					TruncationRestrictionLeftFactor,
					K,
					ν,
					S2,
					T,
					E,
					E,
					alongY,
					alongX,
					a.Term("λe:Z. X₁(f(e))"),
					v,
					w,
					a.Term("λe:Z. e"),
					m,
					n)))
		a.Show(
			"the two lifts compose",
			By(target, middle, TruncationRestrictionCompose))
	}),
})}
