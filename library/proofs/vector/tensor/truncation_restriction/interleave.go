package truncation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// TruncationInterleaveRestriction — two restrictions through truncations of pairs of tensors side by
// side, the first tensor of each pair kept, give one of their interleavings: the two first tensors
// side by side, the m legs of the first family before the n of the second, beside the two second
// tensors in the same order. The first restriction lifts to the interleavings with the second family's
// source tensors in their places, its legs moved to their places, the factor being the second
// family's coefficients on its own legs; then the second lifts to the interleavings with the first
// family's target tensors in their places, the factor being the first family's coefficients where the
// choice of labels has only the label of zero past the 2(m + n) legs and zero elsewhere — there the
// second family's coefficients vanish too, as they do past its n legs. The two lifts compose
// (TruncationRestrictionFactor, TruncationRestrictionCompose).
var TruncationInterleaveRestriction = truncationInterleaveRestrictionThm{family.Add(registry.ProofEntry{
	Name: "TruncationInterleaveRestriction",
	Key:  "prop_74557be610616eb2",
	Reading: "Each family is read along its own map, so an index of E stands for a pair of indices " +
		"of the two families. The first tensors P₁, P₂ are the same on both sides of each restriction; " +
		"the second families' coefficients vanish past their n legs, as those of a tensor on the legs do.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S₁ S₂ T:set(B). " +
			"∀E₁:set(C). " +
			"∀E₂:set(D). " +
			"∀E:set(Z). " +
			"∀P₁ X₁ Y₁:(C → site_tensor(A, num)). " +
			"∀P₂ X₂ Y₂:(D → site_tensor(A, num)). " +
			"∀f:(Z → C). " +
			"∀g:(Z → D). " +
			"∀v w:(num → B). " +
			"∀m n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"truncation_restriction(K, ν, S₁, E₁, «firstTarget», «firstSites», «firstSource», «firstSites»)",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S₂, " +
				"    E₂, " +
				"    «secondTarget», " +
				"    «secondSites», " +
				"    «secondSource», " +
				"    «secondSites»)",
			"∀e:Z. e ∈ E ⇒ f(e) ∈ E₁ ∧ g(e) ∈ E₂",
			"∀d e:Z. " +
				"    d ∈ E ∧ e ∈ E ⇒ " +
				"    P₁(f(d)).labels = P₁(f(e)).labels ∧ " +
				"    X₁(f(d)).labels = X₁(f(e)).labels ∧ " +
				"    Y₁(f(d)).labels = Y₁(f(e)).labels ∧ " +
				"    P₂(g(d)).labels = P₂(g(e)).labels ∧ " +
				"    Y₂(g(d)).labels = Y₂(g(e)).labels",
			"∀e:C. ∀j:num. e ∈ E₁ ∧ m ≤ j ⇒ X₁(e).labels(j) = {λk:num. 0} ∧ Y₁(e).labels(j) = {λk:num. 0}",
			"∀e:D. ∀j:num. e ∈ E₂ ∧ n ≤ j ⇒ X₂(e).labels(j) = {λk:num. 0} ∧ Y₂(e).labels(j) = {λk:num. 0}",
			"∀e:C. ∀y:(num → num → num). " +
				"    e ∈ E₁ ⇒ P₁(e).coeff(y) ∈ K.carrier ∧ X₁(e).coeff(y) ∈ K.carrier ∧ Y₁(e).coeff(y) ∈ K.carrier",
			"∀e:D. ∀y:(num → num → num). " +
				"    e ∈ E₂ ⇒ P₂(e).coeff(y) ∈ K.carrier ∧ X₂(e).coeff(y) ∈ K.carrier ∧ Y₂(e).coeff(y) ∈ K.carrier",
			"∀e:D. ∀y:(num → num → num). ∀j:num. e ∈ E₂ ∧ n ≤ j ∧ X₂(e).coeff(y) ≠ K.zero ⇒ y(j) = (λk:num. 0)",
			"∀e:D. ∀y:(num → num → num). ∀j:num. e ∈ E₂ ∧ n ≤ j ∧ Y₂(e).coeff(y) ≠ K.zero ⇒ y(j) = (λk:num. 0)",
			"finite(T)",
			"S₁ ⊆ T",
			"S₂ ⊆ T",
			"image(v, {j:num | j < m}) ⊆ T",
			"image(w, {j:num | j < n}) ⊆ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, E, «target», «doubled», «source», «doubled»)",
		Abbrev: Abbrev{
			// The pairs of each family side by side, the first tensor on the legs below m (below n), and
			// the sites of their legs.
			{Name: "firstSites", Text: "λj:num. COND(j < m, v(j), v(j - m))"},
			{Name: "firstSource", Text: "λe:C. site_juxtapose(field_ring(K), m, P₁(e), Y₁(e))"},
			{Name: "firstTarget", Text: "λe:C. site_juxtapose(field_ring(K), m, P₁(e), X₁(e))"},
			{Name: "secondSites", Text: "λj:num. COND(j < n, w(j), w(j - n))"},
			{Name: "secondSource", Text: "λe:D. site_juxtapose(field_ring(K), n, P₂(e), Y₂(e))"},
			{Name: "secondTarget", Text: "λe:D. site_juxtapose(field_ring(K), n, P₂(e), X₂(e))"},
			// The interleavings: the first tensors of the two families side by side, beside their second
			// tensors side by side, with the sites of their legs.
			{Name: "doubled", Text: "λj:num. COND(j < m + n, «sites»(j), «sites»(j - (m + n)))"},
			{Name: "source", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), " +
				"        m + n, " +
				"        site_juxtapose(field_ring(K), m, P₁(f(e)), P₂(g(e))), " +
				"        site_juxtapose(field_ring(K), m, Y₁(f(e)), Y₂(g(e))))"},
			{Name: "middle", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), " +
				"        m + n, " +
				"        site_juxtapose(field_ring(K), m, P₁(f(e)), P₂(g(e))), " +
				"        site_juxtapose(field_ring(K), m, X₁(f(e)), Y₂(g(e))))"},
			{Name: "target", Text: "λe:Z. " +
				"    site_juxtapose(field_ring(K), " +
				"        m + n, " +
				"        site_juxtapose(field_ring(K), m, P₁(f(e)), P₂(g(e))), " +
				"        site_juxtapose(field_ring(K), m, X₁(f(e)), X₂(g(e))))"},
			// Where the legs of each family's pair stand in the interleaving.
			{Name: "firstPlaces", Text: "λj:num. COND(j < m, j, j + n)"},
			{Name: "secondPlaces", Text: "λj:num. COND(j < n, m + j, j + m + m)"},
			// The factor beside the first family: the second family's coefficients on its own legs.
			{Name: "secondFactor", Text: "λe:Z. λy:(num → num → num). " +
				"    COND(e ∈ E, " +
				"        K.mul(P₂(g(e)).coeff(λj:num. COND(j < n, y(m + j), λk:num. 0)), " +
				"            Y₂(g(e)).coeff(λj:num. y(m + n + (m + j)))), " +
				"        K.zero)"},
			// The factor beside the second family: the first family's coefficients on its own legs,
			// where past the 2(m + n) legs the choice has only the label of zero.
			{Name: "firstFactor", Text: "λe:Z. λy:(num → num → num). " +
				"    COND(e ∈ E ∧ (∀k:num. m + n + (m + n) ≤ k ⇒ y(k) = (λk:num. 0)), " +
				"        K.mul(P₁(f(e)).coeff(λj:num. COND(j < m, y(j), λk:num. 0)), " +
				"            X₁(f(e)).coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0))), " +
				"        K.zero)"},
		},
	}, func(
		a *Argument,
		K, ν, S1, S2, T, E1, E2, E, P1, X1, Y1, P2, X2, Y2, f, g, v, w, m, n Term,
		isField, oneIntegral, first, second, into, formats, firstLegs, secondLegs, firstField, secondField,
		targetVanishes, sourceVanishes, finiteT, firstWithin, secondWithin, firstImage, secondImage Fact,
	) {
		juxtaposed := a.Have(
			"a juxtaposition reads its first tensor on the legs "+
				"below l and its second, moved back by l, on the others",
			"(∀l:num. ∀P Q:site_tensor(A, num). ∀j:num. "+
				"    site_juxtapose(field_ring(K), l, P, Q).labels(j) = "+
				"    COND(j < l, P.labels(j), Q.labels(j - l))) ∧ "+
				"(∀l:num. ∀P Q:site_tensor(A, num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), l, P, Q).coeff(y) = "+
				"    K.mul(P.coeff(λj:num. COND(j < l, y(j), λk:num. 0)), Q.coeff(λj:num. y(l + j))))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef))
		sameFormat := a.Have(
			"tensors of one format side by side have one format",
			Statement{
				Binders:    "∀l:num. ∀P Q P' Q':site_tensor(A, num).",
				Hypotheses: []string{"P.labels = P'.labels", "Q.labels = Q'.labels"},
				Conclusion: "site_juxtapose(field_ring(K), l, P, Q).labels = " +
					"site_juxtapose(field_ring(K), l, P', Q').labels",
			},
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef))
		cutTwice := a.Have(
			"cut at m + n and then at m, a choice of labels keeps its first m legs",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(j < m, COND(j < m + n, y(j), λk:num. 0), λk:num. 0)) = "+
				"    (λj:num. COND(j < m, y(j), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				past := b.Unless(
					b.TermAs[Bool]("j < m"),
					"on the first m legs both read y",
					Given(func(c *Argument, below Fact) {
						c.Do(ByArith(below))
					}))
				b.Show(
					"past them both read the label of zero",
					By(past))
			}))
		cutShifted := a.Have(
			"cut at m + n, the legs from m on are the n legs after the first m",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(m + j < m + n, y(m + j), λk:num. 0)) = "+
				"    (λj:num. COND(j < n, y(m + j), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				b.Show(
					"m + j < m + n exactly when j < n",
					ByArith())
			}))
		blocks := a.Have(
			"the coefficient of four blocks side by side is the product "+
				"of the blocks' coefficients, each read on its own legs",
			"∀P Q R U:site_tensor(A, num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), "+
				"        m + n, "+
				"        site_juxtapose(field_ring(K), m, P, Q), "+
				"        site_juxtapose(field_ring(K), m, R, U)).coeff(y) = "+
				"    K.mul(K.mul(P.coeff(λj:num. COND(j < m, y(j), λk:num. 0)), "+
				"            Q.coeff(λj:num. COND(j < n, y(m + j), λk:num. 0))), "+
				"        K.mul(R.coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)), "+
				"            U.coeff(λj:num. y(m + n + (m + j)))))",
			By(juxtaposed, cutTwice, cutShifted))
		firstPlacesBelow := a.Have(
			"read through the places of the first family's legs, the first m legs are read as they are",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(j < m, COND(j < m + m, y(«firstPlaces»(j)), λk:num. 0), λk:num. 0)) = "+
				"    (λj:num. COND(j < m, y(j), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				past := b.Unless(
					b.TermAs[Bool]("j < m"),
					"a leg below m stands in its own place",
					Given(func(c *Argument, below Fact) {
						c.Do(ByArith(below))
					}))
				b.Show(
					"past them both read the label of zero",
					By(past))
			}))
		firstPlacesAbove := a.Have(
			"and the next m legs are read after the first m + n",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(m + j < m + m, y(«firstPlaces»(m + j)), λk:num. 0)) = "+
				"    (λj:num. COND(j < m, y(m + n + j), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				b.Show(
					"the leg m + j stands at m + j + n",
					ByArith())
			}))
		firstPair := a.Have(
			"read in the first family's places, a pair is read "+
				"on the first m legs and on the m legs after m + n",
			"∀P R:site_tensor(A, num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), m, P, R).coeff( "+
				"        λj:num. COND(j < m + m, y(«firstPlaces»(j)), λk:num. 0)) = "+
				"    K.mul(P.coeff(λj:num. COND(j < m, y(j), λk:num. 0)), "+
				"        R.coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)))",
			By(juxtaposed, firstPlacesBelow, firstPlacesAbove))
		secondPlacesBelow := a.Have(
			"read through the places of the second family's legs, its first n legs are read after the first m",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(j < n, COND(j < n + n, y(«secondPlaces»(j)), λk:num. 0), λk:num. 0)) = "+
				"    (λj:num. COND(j < n, y(m + j), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				past := b.Unless(
					b.TermAs[Bool]("j < n"),
					"a leg below n stands at m + j",
					Given(func(c *Argument, below Fact) {
						c.Do(ByArith(below))
					}))
				b.Show(
					"past them both read the label of zero",
					By(past))
			}))
		secondPlacesAbove := a.Have(
			"and its next n legs are read after the first m + n + m",
			"∀y:(num → num → num). "+
				"    (λj:num. COND(n + j < n + n, y(«secondPlaces»(n + j)), λk:num. 0)) = "+
				"    (λj:num. COND(j < n, y(m + n + (m + j)), λk:num. 0))",
			Derive(func(b *Argument) {
				b.Fix("y")
				b.Do(Funext())
				b.Fix("j")
				b.Fix("i")
				b.Show(
					"the leg n + j stands at n + j + m + m",
					ByArith())
			}))
		secondPair := a.Have(
			"read in the second family's places, a pair is read "+
				"on the n legs after m and on those after m + n + m",
			"∀Q U:site_tensor(A, num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), n, Q, U).coeff( "+
				"        λj:num. COND(j < n + n, y(«secondPlaces»(j)), λk:num. 0)) = "+
				"    K.mul(Q.coeff(λj:num. COND(j < n, y(m + j), λk:num. 0)), "+
				"        U.coeff(λj:num. COND(j < n, y(m + n + (m + j)), λk:num. 0)))",
			By(juxtaposed, secondPlacesBelow, secondPlacesAbove))
		sitesIn := a.Have(
			"every leg of the interleaved blocks stands at a site of T",
			"∀k:num. k < m + n ⇒ «sites»(k) ∈ T",
			Derive(func(b *Argument) {
				b.Fix("k")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("k < m"))
				b.When(
					"a leg of the first family stands at its site under v",
					func(c *Argument, firstBlock Fact) {
						c.Show(
							"a site of the first family",
							BySets(firstBlock, firstImage))
					})
				b.Otherwise(
					"a leg of the second family stands at its site under w",
					func(c *Argument, secondBlock Fact) {
						within := c.Have(
							"it is the leg k - m of the second family",
							"k - m < n",
							ByArith(secondBlock, below))
						c.Show(
							"a site of the second family",
							BySets(secondBlock, within, secondImage))
					})
			}))
		doubledIn := a.Have(
			"and so does every leg of the interleaving",
			"∀k:num. k < m + n + (m + n) ⇒ «doubled»(k) ∈ T",
			Derive(func(b *Argument) {
				k := b.Fix("k")
				below := b.Assume()
				past := b.Unless(
					b.TermAs[Bool]("k < m + n"),
					"a leg of the first blocks",
					Given(func(c *Argument, firstBlocks Fact) {
						c.Do(By(firstBlocks, sitesIn.At(k)))
					}))
				b.Show(
					"a leg of the second blocks stands where the leg k - (m + n) of the first does",
					ByArith(past, below, sitesIn.At(b.Term("k - (m + n)"))))
			}))
		middle := a.Have(
			"the first restriction lifts to the interleavings with the second family's sources",
			"truncation_restriction(K, ν, T, E, «middle», «doubled», «source», «doubled»)",
			Derive(func(b *Argument) {
				format := b.Have(
					"the source interleaving has one format, as its four blocks have",
					"∀d e:Z. d ∈ E ∧ e ∈ E ⇒ «source»(d).labels = «source»(e).labels",
					By(sameFormat, formats))
				pastPair := b.Have(
					"past the 2m legs of a pair of the first family only the label of zero",
					Statement{
						Binders:    "∀e:C. ∀j:num.",
						Hypotheses: []string{"e ∈ E₁", "m + m ≤ j"},
						Conclusion: "«firstSource»(e).labels(j) = {λk:num. 0} ∧ «firstTarget»(e).labels(j) = {λk:num. 0}",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						c.Fix("j")
						past := c.Assume()
						c.Show(
							"the second tensor has only that label past its m legs",
							ByArith(juxtaposed, firstLegs.At(e, c.Term("j - m")), past))
					}))
				pairField := b.Have(
					"the source pairs' coefficients lie in K",
					"∀e:C. ∀y:(num → num → num). e ∈ E₁ ⇒ «firstSource»(e).coeff(y) ∈ K.carrier",
					By(juxtaposed, firstField, comm_ring.MulIn.Read(field.RingOn.Read(isField))))
				kept := b.Have(
					"the legs of a pair go to distinct places",
					"injective_on({j:num | j < m + m}, «firstPlaces»)",
					Simp(Fwd(functions.InjectiveOnDef)),
					ByArith())
				placed := b.Have(
					"there they stand at their sites",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < m + m",
						},
						Conclusion: "«firstPlaces»(j) < m + n + (m + n) ∧ «doubled»(«firstPlaces»(j)) = «firstSites»(j)",
					},
					Derive(func(c *Argument) {
						c.Fix("j")
						below := c.Assume()
						past := c.Unless(
							c.TermAs[Bool]("j < m"),
							"a leg of the first tensor stands in its own place",
							Given(func(d *Argument, firstTensor Fact) {
								d.Do(ByArith(firstTensor, below))
							}))
						c.Show(
							"a leg of the second tensor stands n places on",
							ByArith(past, below))
					}))
				sourcePast := b.Have(
					"past the 2(m + n) legs the source interleaving has only the label of zero",
					"∀e:Z. ∀k:num. e ∈ E ∧ m + n + (m + n) ≤ k ⇒ «source»(e).labels(k) = {λk:num. 0}",
					Derive(func(c *Argument) {
						e := c.Fix("e")
						c.Fix("k")
						past := c.Assume()
						c.Show(
							"the second family's source has only that label past its n legs",
							ByArith(juxtaposed, secondLegs.At(c.Term("g(e)"), c.Term("k - (m + n) - m")), into.At(e), past))
					}))
				onLegs := b.Have(
					"in their places the interleavings read the first family's pairs",
					Statement{
						Binders:    "∀e:Z. ∀j:num.",
						Hypotheses: []string{"e ∈ E", "j < m + m"},
						Conclusion: "«source»(e).labels(«firstPlaces»(j)) = «firstSource»(f(e)).labels(j) ∧ " +
							"«middle»(e).labels(«firstPlaces»(j)) = «firstTarget»(f(e)).labels(j)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("j")
						leg := c.Assume()
						past := c.Unless(
							c.TermAs[Bool]("j < m"),
							"a leg of the first tensor",
							Given(func(d *Argument, firstTensor Fact) {
								d.Do(ByArith(juxtaposed, firstTensor))
							}))
						c.Show(
							"a leg of the second tensor",
							ByArith(juxtaposed, past, leg))
					}))
				offLegs := b.Have(
					"off those places both interleavings read the second family's source",
					Statement{
						Binders:    "∀e:Z. ∀k:num.",
						Hypotheses: []string{"e ∈ E", "∀j:num. j < m + m ⇒ k ≠ «firstPlaces»(j)"},
						Conclusion: "«middle»(e).labels(k) = «source»(e).labels(k)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						k := c.Fix("k")
						off := c.Assume()
						parts := c.Conjuncts(
							off,
							"e is an index",
							"k is the place of no leg of the first family")
						noLeg := parts[1]
						pastFirst := c.Unless(
							c.TermAs[Bool]("k < m"),
							"a leg below m is its own place",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(noLeg.At(k), below))
							}))
						pastSecond := c.Unless(
							c.TermAs[Bool]("k < m + n"),
							"a leg of the second family's first tensor reads the same in both",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(juxtaposed, pastFirst, below))
							}))
						pastThird := c.Unless(
							c.TermAs[Bool]("k < m + n + m"),
							"a leg of the first family's second tensor is the place of k - n",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(noLeg.At(d.Term("k - n")), pastSecond, below))
							}))
						c.Show(
							"a leg of the second family's second tensor reads the same in both",
							ByArith(juxtaposed, pastSecond, pastThird))
					}))
				factorIn := b.Have(
					"the factor lies in K",
					"∀e:Z. ∀y:(num → num → num). «secondFactor»(e, y) ∈ K.carrier",
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("y")
						c.Show(
							"a product of the second family's coefficients, or zero",
							By(
								secondField,
								into,
								comm_ring.MulIn.Read(field.RingOn.Read(isField)),
								comm_ring.ZeroIn.Read(field.RingOn.Read(isField))))
					}))
				apartFirst := b.Have(
					"a leg of the second family's first tensor is the place of no leg of the first family",
					"∀j:num. j < n ⇒ (∀l:num. l < m + m ⇒ m + j ≠ «firstPlaces»(l))",
					Derive(func(c *Argument) {
						c.Fix("j")
						leg := c.Assume()
						c.Fix("l")
						place := c.Assume()
						c.Show(
							"it lies between the two tensors of the first family",
							ByArith(leg, place))
					}))
				apartSecond := b.Have(
					"nor is a leg of its second tensor",
					"∀j:num. ∀l:num. l < m + m ⇒ m + n + (m + j) ≠ «firstPlaces»(l)",
					Derive(func(c *Argument) {
						c.Fix("j")
						c.Fix("l")
						place := c.Assume()
						c.Show(
							"it lies past both tensors of the first family",
							ByArith(place))
					}))
				factorReads := b.Have(
					"the factor reads only the legs of the second family",
					Statement{
						Binders:    "∀e:Z. ∀y z:(num → num → num).",
						Hypotheses: []string{"∀k:num. (∀j:num. j < m + m ⇒ k ≠ «firstPlaces»(j)) ⇒ y(k) = z(k)"},
						Conclusion: "«secondFactor»(e, y) = «secondFactor»(e, z)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("y")
						c.Fix("z")
						agree := c.Assume()
						onFirst := c.Have(
							"y and z agree on the legs of the second family's first tensor",
							"(λj:num. COND(j < n, y(m + j), λk:num. 0)) = (λj:num. COND(j < n, z(m + j), λk:num. 0))",
							Derive(func(d *Argument) {
								d.Do(Funext())
								j := d.Fix("j")
								d.Fix("i")
								past := d.Unless(
									d.TermAs[Bool]("j < n"),
									"there y and z agree",
									Given(func(inner *Argument, leg Fact) {
										inner.Do(By(agree.At(inner.Term("m + j")), apartFirst.At(j), leg))
									}))
								d.Show(
									"past them both read the label of zero",
									By(past))
							}))
						onSecond := c.Have(
							"and on the legs of its second tensor",
							"(λj:num. y(m + n + (m + j))) = (λj:num. z(m + n + (m + j)))",
							Derive(func(d *Argument) {
								d.Do(Funext())
								j := d.Fix("j")
								d.Fix("i")
								d.Show(
									"there y and z agree",
									By(agree.At(d.Term("m + n + (m + j)")), apartSecond.At(j)))
							}))
						c.Show(
							"so the factor reads the same coefficients",
							onFirst.Rw(),
							onSecond.Rw(),
							Basic())
					}))
				product := b.Have(
					"on both interleavings the coefficient is the first "+
						"family's pair, read in its places, times the factor",
					Statement{
						Binders:    "∀e:Z. ∀y:(num → num → num).",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "«source»(e).coeff(y) = " +
							"K.mul(«firstSource»(f(e)).coeff(λj:num. COND(j < m + m, y(«firstPlaces»(j)), λk:num. 0)), " +
							"    «secondFactor»(e, y)) ∧ " +
							"«middle»(e).coeff(y) = " +
							"K.mul(«firstTarget»(f(e)).coeff(λj:num. COND(j < m + m, y(«firstPlaces»(j)), λk:num. 0)), " +
							"    «secondFactor»(e, y))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						y := c.Fix("y")
						inE := c.Assume()
						members := c.Have(
							"the blocks' coefficients lie in K",
							"P₁(f(e)).coeff(λj:num. COND(j < m, y(j), λk:num. 0)) ∈ K.carrier ∧ "+
								"X₁(f(e)).coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)) ∈ K.carrier ∧ "+
								"Y₁(f(e)).coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)) ∈ K.carrier ∧ "+
								"P₂(g(e)).coeff(λj:num. COND(j < n, y(m + j), λk:num. 0)) ∈ K.carrier ∧ "+
								"Y₂(g(e)).coeff(λj:num. y(m + n + (m + j))) ∈ K.carrier",
							By(into.At(e), inE, firstField, secondField))
						p1 := c.Term("P₁(f(e))")
						p2 := c.Term("P₂(g(e))")
						c.Show(
							"the product regrouped",
							ByArith(
								isField,
								blocks.At(p1, p2, c.Term("Y₁(f(e))"), c.Term("Y₂(g(e))"), y),
								blocks.At(p1, p2, c.Term("X₁(f(e))"), c.Term("Y₂(g(e))"), y),
								firstPair.At(p1, c.Term("Y₁(f(e))"), y),
								firstPair.At(p1, c.Term("X₁(f(e))"), y),
								members,
								inE))
					}))
				sourceForm := b.Have(
					"so the source interleaving is of the factor form "+
						"over the first family's source pair, in its places",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «source»(e), " +
							"    «firstSource»(f(e)), " +
							"    «firstPlaces», " +
							"    m + m, " +
							"    «secondFactor»(e))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						inE := c.Assume()
						c.Show(
							"the five clauses of the factor form",
							Unfold(index_placement.SiteFactorFormDef),
							By(
								inE,
								into.At(e),
								kept,
								pastPair.At(c.Term("f(e)")),
								onLegs.At(e),
								factorReads.At(e),
								product.At(e)))
					}))
				middleForm := b.Have(
					"and the middle one over the target pair, with the same factor",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «middle»(e), " +
							"    «firstTarget»(f(e)), " +
							"    «firstPlaces», " +
							"    m + m, " +
							"    «secondFactor»(e))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						inE := c.Assume()
						c.Show(
							"the five clauses of the factor form",
							Unfold(index_placement.SiteFactorFormDef),
							By(
								inE,
								into.At(e),
								kept,
								pastPair.At(c.Term("f(e)")),
								onLegs.At(e),
								factorReads.At(e),
								product.At(e)))
					}))
				b.Show(
					"the first restriction carried through the factor",
					By(
						isField,
						oneIntegral,
						first,
						into,
						sourceForm,
						middleForm,
						format,
						pairField,
						placed,
						sourcePast,
						offLegs,
						factorIn,
						finiteT,
						firstWithin,
						doubledIn,
						At(
							TruncationRestrictionFactor,
							K, ν, S1, T, E1, E,
							b.Term("«firstSource»"),
							b.Term("«firstTarget»"),
							b.Term("«source»"),
							b.Term("«middle»"),
							b.Term("«firstSites»"),
							b.Term("«doubled»"),
							f,
							b.Term("«firstPlaces»"),
							b.Term("m + m"),
							b.Term("m + n + (m + n)"),
							b.Term("«secondFactor»"))))
			}))
		target := a.Have(
			"the second restriction lifts to the interleavings with the first family's targets",
			"truncation_restriction(K, ν, T, E, «target», «doubled», «middle», «doubled»)",
			Derive(func(b *Argument) {
				format := b.Have(
					"the middle interleaving has one format, as its four blocks have",
					"∀d e:Z. d ∈ E ∧ e ∈ E ⇒ «middle»(d).labels = «middle»(e).labels",
					By(sameFormat, formats))
				pastPair := b.Have(
					"past the 2n legs of a pair of the second family only the label of zero",
					Statement{
						Binders:    "∀e:D. ∀j:num.",
						Hypotheses: []string{"e ∈ E₂", "n + n ≤ j"},
						Conclusion: "«secondSource»(e).labels(j) = {λk:num. 0} ∧ «secondTarget»(e).labels(j) = {λk:num. 0}",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						c.Fix("j")
						past := c.Assume()
						c.Show(
							"the second tensor has only that label past its n legs",
							ByArith(juxtaposed, secondLegs.At(e, c.Term("j - n")), past))
					}))
				pairField := b.Have(
					"the source pairs' coefficients lie in K",
					"∀e:D. ∀y:(num → num → num). e ∈ E₂ ⇒ «secondSource»(e).coeff(y) ∈ K.carrier",
					By(juxtaposed, secondField, comm_ring.MulIn.Read(field.RingOn.Read(isField))))
				kept := b.Have(
					"the legs of a pair go to distinct places",
					"injective_on({j:num | j < n + n}, «secondPlaces»)",
					Simp(Fwd(functions.InjectiveOnDef)),
					ByArith())
				placed := b.Have(
					"there they stand at their sites",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < n + n",
						},
						Conclusion: "«secondPlaces»(j) < m + n + (m + n) ∧ «doubled»(«secondPlaces»(j)) = «secondSites»(j)",
					},
					Derive(func(c *Argument) {
						c.Fix("j")
						below := c.Assume()
						past := c.Unless(
							c.TermAs[Bool]("j < n"),
							"a leg of the first tensor stands m places on",
							Given(func(d *Argument, firstTensor Fact) {
								d.Do(ByArith(firstTensor, below))
							}))
						c.Show(
							"a leg of the second tensor stands 2m places on",
							ByArith(past, below))
					}))
				middlePast := b.Have(
					"past the 2(m + n) legs the middle interleaving has only the label of zero",
					"∀e:Z. ∀k:num. e ∈ E ∧ m + n + (m + n) ≤ k ⇒ «middle»(e).labels(k) = {λk:num. 0}",
					Derive(func(c *Argument) {
						e := c.Fix("e")
						c.Fix("k")
						past := c.Assume()
						c.Show(
							"the second family's source has only that label past its n legs",
							ByArith(juxtaposed, secondLegs.At(c.Term("g(e)"), c.Term("k - (m + n) - m")), into.At(e), past))
					}))
				onLegs := b.Have(
					"in their places the interleavings read the second family's pairs",
					Statement{
						Binders:    "∀e:Z. ∀j:num.",
						Hypotheses: []string{"e ∈ E", "j < n + n"},
						Conclusion: "«middle»(e).labels(«secondPlaces»(j)) = «secondSource»(g(e)).labels(j) ∧ " +
							"«target»(e).labels(«secondPlaces»(j)) = «secondTarget»(g(e)).labels(j)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("j")
						leg := c.Assume()
						past := c.Unless(
							c.TermAs[Bool]("j < n"),
							"a leg of the first tensor",
							Given(func(d *Argument, firstTensor Fact) {
								d.Do(ByArith(juxtaposed, firstTensor))
							}))
						c.Show(
							"a leg of the second tensor",
							ByArith(juxtaposed, past, leg))
					}))
				offLegs := b.Have(
					"off those places both interleavings read the first "+
						"family's targets, or past the legs only the label of zero",
					Statement{
						Binders:    "∀e:Z. ∀k:num.",
						Hypotheses: []string{"e ∈ E", "∀j:num. j < n + n ⇒ k ≠ «secondPlaces»(j)"},
						Conclusion: "«target»(e).labels(k) = «middle»(e).labels(k)",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						c.Fix("k")
						off := c.Assume()
						parts := c.Conjuncts(
							off,
							"e is an index",
							"k is the place of no leg of the second family")
						inE, noLeg := parts[0], parts[1]
						pastFirst := c.Unless(
							c.TermAs[Bool]("k < m"),
							"a leg of the first family's first tensor reads the same in both",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(juxtaposed, below))
							}))
						pastSecond := c.Unless(
							c.TermAs[Bool]("k < m + n"),
							"a leg of the second family's first tensor is the place of k - m",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(noLeg.At(d.Term("k - m")), pastFirst, below))
							}))
						pastThird := c.Unless(
							c.TermAs[Bool]("k < m + n + m"),
							"a leg of the first family's second tensor reads the same in both",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(juxtaposed, pastSecond, below))
							}))
						pastFourth := c.Unless(
							c.TermAs[Bool]("k < m + n + (m + n)"),
							"a leg of the second family's second tensor is the place of k - m - m",
							Given(func(d *Argument, below Fact) {
								d.Do(ByArith(noLeg.At(d.Term("k - m - m")), pastThird, below))
							}))
						c.Show(
							"past all legs both have only the label of zero",
							ByArith(
								juxtaposed,
								secondLegs.At(c.Term("g(e)"), c.Term("k - (m + n) - m")),
								into.At(e),
								inE,
								pastFourth))
					}))
				factorIn := b.Have(
					"the factor lies in K",
					"∀e:Z. ∀y:(num → num → num). «firstFactor»(e, y) ∈ K.carrier",
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("y")
						c.Show(
							"a product of the first family's coefficients, or zero",
							By(
								firstField,
								into,
								comm_ring.MulIn.Read(field.RingOn.Read(isField)),
								comm_ring.ZeroIn.Read(field.RingOn.Read(isField))))
					}))
				apartFirst := b.Have(
					"a leg of the first family's first tensor is the place of no leg of the second family",
					"∀j:num. j < m ⇒ (∀l:num. l < n + n ⇒ j ≠ «secondPlaces»(l))",
					Derive(func(c *Argument) {
						c.Fix("j")
						leg := c.Assume()
						c.Fix("l")
						place := c.Assume()
						c.Show(
							"it lies before both tensors of the second family",
							ByArith(leg, place))
					}))
				apartSecond := b.Have(
					"nor is a leg of its second tensor",
					"∀j:num. j < m ⇒ (∀l:num. l < n + n ⇒ m + n + j ≠ «secondPlaces»(l))",
					Derive(func(c *Argument) {
						c.Fix("j")
						leg := c.Assume()
						c.Fix("l")
						place := c.Assume()
						c.Show(
							"it lies between the two tensors of the second family",
							ByArith(leg, place))
					}))
				apartTail := b.Have(
					"nor is a leg past them all",
					"∀k:num. m + n + (m + n) ≤ k ⇒ (∀l:num. l < n + n ⇒ k ≠ «secondPlaces»(l))",
					Derive(func(c *Argument) {
						c.Fix("k")
						past := c.Assume()
						c.Fix("l")
						place := c.Assume()
						c.Show(
							"it lies past both tensors of the second family",
							ByArith(past, place))
					}))
				factorReads := b.Have(
					"the factor reads only the legs of the first family and those past them all",
					Statement{
						Binders:    "∀e:Z. ∀y z:(num → num → num).",
						Hypotheses: []string{"∀k:num. (∀j:num. j < n + n ⇒ k ≠ «secondPlaces»(j)) ⇒ y(k) = z(k)"},
						Conclusion: "«firstFactor»(e, y) = «firstFactor»(e, z)",
					},
					Derive(func(c *Argument) {
						c.Fix("e")
						c.Fix("y")
						c.Fix("z")
						agree := c.Assume()
						onFirst := c.Have(
							"y and z agree on the legs of the first family's first tensor",
							"(λj:num. COND(j < m, y(j), λk:num. 0)) = (λj:num. COND(j < m, z(j), λk:num. 0))",
							Derive(func(d *Argument) {
								d.Do(Funext())
								j := d.Fix("j")
								d.Fix("i")
								past := d.Unless(
									d.TermAs[Bool]("j < m"),
									"there y and z agree",
									Given(func(inner *Argument, leg Fact) {
										inner.Do(By(agree.At(j), apartFirst.At(j), leg))
									}))
								d.Show(
									"past them both read the label of zero",
									By(past))
							}))
						onSecond := c.Have(
							"and on the legs of its second tensor",
							"(λj:num. COND(j < m, y(m + n + j), λk:num. 0)) = (λj:num. COND(j < m, z(m + n + j), λk:num. 0))",
							Derive(func(d *Argument) {
								d.Do(Funext())
								j := d.Fix("j")
								d.Fix("i")
								past := d.Unless(
									d.TermAs[Bool]("j < m"),
									"there y and z agree",
									Given(func(inner *Argument, leg Fact) {
										inner.Do(By(agree.At(inner.Term("m + n + j")), apartSecond.At(j), leg))
									}))
								d.Show(
									"past them both read the label of zero",
									By(past))
							}))
						tail := c.Have(
							"and past all legs",
							"∀k:num. m + n + (m + n) ≤ k ⇒ y(k) = z(k)",
							Derive(func(d *Argument) {
								k := d.Fix("k")
								past := d.Assume()
								d.Show(
									"no leg of the second family stands there",
									By(agree.At(k), apartTail.At(k), past))
							}))
						tails := c.Have(
							"so y has only the label of zero past all legs exactly when z has",
							"(∀k:num. m + n + (m + n) ≤ k ⇒ y(k) = (λk:num. 0)) ⇔ "+
								"(∀k:num. m + n + (m + n) ≤ k ⇒ z(k) = (λk:num. 0))",
							Derive(func(d *Argument) {
								d.Iff()
								d.Forward(
									"where y has only the label of zero there, so has z",
									func(inner *Argument, zeros Fact) {
										k := inner.Fix("k")
										past := inner.Assume()
										inner.Show(
											"z agrees with y there",
											By(zeros.At(k), tail.At(k), past))
									})
								d.Backward(
									"where z has only the label of zero there, so has y",
									func(inner *Argument, zeros Fact) {
										k := inner.Fix("k")
										past := inner.Assume()
										inner.Show(
											"y agrees with z there",
											By(zeros.At(k), tail.At(k), past))
									})
							}))
						c.Show(
							"so the factor reads the same coefficients under the same condition",
							onFirst.Rw(),
							onSecond.Rw(),
							By(tails))
					}))
				trimmed := b.Have(
					"where a choice of labels has only the label of zero past "+
						"all legs, cutting the last block at n legs changes nothing",
					Statement{
						Binders:    "∀y:(num → num → num).",
						Hypotheses: []string{"∀k:num. m + n + (m + n) ≤ k ⇒ y(k) = (λk:num. 0)"},
						Conclusion: "(λj:num. COND(j < n, y(m + n + (m + j)), λk:num. 0)) = (λj:num. y(m + n + (m + j)))",
					},
					Derive(func(c *Argument) {
						c.Fix("y")
						zeros := c.Assume()
						c.Do(Funext())
						c.Fix("j")
						c.Fix("i")
						past := c.Unless(
							c.TermAs[Bool]("j < n"),
							"on the n legs of the block y is read as it is",
							Given(func(d *Argument, leg Fact) {
								d.Do(By(leg))
							}))
						far := c.Have(
							"past them y is read past all legs",
							"m + n + (m + n) ≤ m + n + (m + j)",
							ByArith(past))
						c.Show(
							"where it has the label of zero",
							By(past, far, zeros.At(c.Term("m + n + (m + j)"))))
					}))
				product := b.Have(
					"on both interleavings the coefficient is the second "+
						"family's pair, read in its places, times the factor",
					Statement{
						Binders:    "∀e:Z. ∀y:(num → num → num).",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "«middle»(e).coeff(y) = " +
							"K.mul(«secondSource»(g(e)).coeff(λj:num. COND(j < n + n, y(«secondPlaces»(j)), λk:num. 0)), " +
							"    «firstFactor»(e, y)) ∧ " +
							"«target»(e).coeff(y) = " +
							"K.mul(«secondTarget»(g(e)).coeff(λj:num. COND(j < n + n, y(«secondPlaces»(j)), λk:num. 0)), " +
							"    «firstFactor»(e, y))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						y := c.Fix("y")
						inE := c.Assume()
						indexed := c.Have(
							"f(e) and g(e) index the two families",
							"f(e) ∈ E₁ ∧ g(e) ∈ E₂",
							By(into.At(e), inE))
						p1 := c.Term("P₁(f(e))")
						p2 := c.Term("P₂(g(e))")
						x1 := c.Term("X₁(f(e))")
						x2 := c.Term("X₂(g(e))")
						y2 := c.Term("Y₂(g(e))")
						middleBlocks := blocks.At(p1, p2, x1, y2, y)
						targetBlocks := blocks.At(p1, p2, x1, x2, y)
						middlePair := secondPair.At(p2, y2, y)
						targetPair := secondPair.At(p2, x2, y)
						c.Cases(c.TermAs[Bool]("∀k:num. m + n + (m + n) ≤ k ⇒ y(k) = (λk:num. 0)"))
						c.When(
							"where y has only the label of zero past all legs the factor is the first family's pair",
							func(d *Argument, zeros Fact) {
								members := d.Have(
									"the blocks' coefficients lie in K",
									"P₁(f(e)).coeff(λj:num. COND(j < m, y(j), λk:num. 0)) ∈ K.carrier ∧ "+
										"X₁(f(e)).coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)) ∈ K.carrier ∧ "+
										"P₂(g(e)).coeff(λj:num. COND(j < n, y(m + j), λk:num. 0)) ∈ K.carrier ∧ "+
										"Y₂(g(e)).coeff(λj:num. y(m + n + (m + j))) ∈ K.carrier ∧ "+
										"X₂(g(e)).coeff(λj:num. y(m + n + (m + j))) ∈ K.carrier",
									By(indexed, firstField, secondField))
								d.Show(
									"the product regrouped",
									ByArith(
										isField,
										middleBlocks,
										targetBlocks,
										middlePair,
										targetPair,
										trimmed.At(y),
										zeros,
										inE,
										members))
							})
						c.Otherwise(
							"where y has another label past all legs both sides vanish",
							func(d *Argument, notZeros Fact) {
								_, far := d.Obtain(
									"some leg past all legs carries another label",
									"∃k:num. m + n + (m + n) ≤ k ∧ y(k) ≠ (λk:num. 0)",
									By(notZeros))
								shifted := d.Have(
									"it is the leg k - (m + n) - m of the last block, past its n legs",
									"n ≤ k - (m + n) - m ∧ m + n + (m + (k - (m + n) - m)) = k",
									ByArith(far))
								read := d.Term("λj:num. y(m + n + (m + j))")
								leg := d.Term("k - (m + n) - m")
								vanish := d.Have(
									"so the second family's last coefficients at y vanish",
									"Y₂(g(e)).coeff(λj:num. y(m + n + (m + j))) = K.zero ∧ "+
										"X₂(g(e)).coeff(λj:num. y(m + n + (m + j))) = K.zero",
									By(
										Normalized,
										far,
										shifted,
										indexed,
										targetVanishes.At(d.Term("g(e)"), read, leg),
										sourceVanishes.At(d.Term("g(e)"), read, leg)))
								factor := d.Have(
									"and the factor is zero",
									"«firstFactor»(e, y) = K.zero",
									By(notZeros))
								members := d.Have(
									"the blocks' coefficients lie in K",
									"P₁(f(e)).coeff(λj:num. COND(j < m, y(j), λk:num. 0)) ∈ K.carrier ∧ "+
										"X₁(f(e)).coeff(λj:num. COND(j < m, y(m + n + j), λk:num. 0)) ∈ K.carrier ∧ "+
										"P₂(g(e)).coeff(λj:num. COND(j < n, y(m + j), λk:num. 0)) ∈ K.carrier ∧ "+
										"Y₂(g(e)).coeff(λj:num. COND(j < n, y(m + n + (m + j)), λk:num. 0)) ∈ K.carrier ∧ "+
										"X₂(g(e)).coeff(λj:num. COND(j < n, y(m + n + (m + j)), λk:num. 0)) ∈ K.carrier",
									By(indexed, firstField, secondField))
								d.Show(
									"both sides are zero",
									ByArith(isField, middleBlocks, targetBlocks, middlePair, targetPair, vanish, factor, members))
							})
					}))
				middleForm := b.Have(
					"so the middle interleaving is of the factor form "+
						"over the second family's source pair, in its places",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «middle»(e), " +
							"    «secondSource»(g(e)), " +
							"    «secondPlaces», " +
							"    n + n, " +
							"    «firstFactor»(e))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						inE := c.Assume()
						c.Show(
							"the five clauses of the factor form",
							Unfold(index_placement.SiteFactorFormDef),
							By(
								inE,
								into.At(e),
								kept,
								pastPair.At(c.Term("g(e)")),
								onLegs.At(e),
								factorReads.At(e),
								product.At(e)))
					}))
				targetForm := b.Have(
					"and the target one over the target pair, with the same factor",
					Statement{
						Binders:    "∀e:Z.",
						Hypotheses: []string{"e ∈ E"},
						Conclusion: "site_factor_form(field_ring(K), " +
							"    «target»(e), " +
							"    «secondTarget»(g(e)), " +
							"    «secondPlaces», " +
							"    n + n, " +
							"    «firstFactor»(e))",
					},
					Derive(func(c *Argument) {
						e := c.Fix("e")
						inE := c.Assume()
						c.Show(
							"the five clauses of the factor form",
							Unfold(index_placement.SiteFactorFormDef),
							By(
								inE,
								into.At(e),
								kept,
								pastPair.At(c.Term("g(e)")),
								onLegs.At(e),
								factorReads.At(e),
								product.At(e)))
					}))
				b.Show(
					"the second restriction carried through the factor",
					By(
						isField,
						oneIntegral,
						second,
						into,
						middleForm,
						targetForm,
						format,
						pairField,
						placed,
						middlePast,
						offLegs,
						factorIn,
						finiteT,
						secondWithin,
						doubledIn,
						At(
							TruncationRestrictionFactor,
							K, ν, S2, T, E2, E,
							b.Term("«secondSource»"),
							b.Term("«secondTarget»"),
							b.Term("«middle»"),
							b.Term("«target»"),
							b.Term("«secondSites»"),
							b.Term("«doubled»"),
							g,
							b.Term("«secondPlaces»"),
							b.Term("n + n"),
							b.Term("m + n + (m + n)"),
							b.Term("«firstFactor»"))))
			}))
		a.Show(
			"the two lifts compose",
			By(target, middle, TruncationRestrictionCompose))
	}),
})}
