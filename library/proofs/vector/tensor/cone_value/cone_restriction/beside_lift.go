// beside_lift.go — restrictions of a probe's body lifted beside the body of a context: a
// restriction of D's body along a map of its assignments, and a restriction of pairs of D's bodies
// along an occurrence of D in the context, each carry the attached bodies with them.

package cone_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeBesideLift — a symmetry N of a context D, a map of its assignments to themselves, lifts beside
// the body of a context C: on any finite set of sites holding the symmetry's and the sites of the
// legs, the bodies of C at o(x) beside D at N(q(x)) restrict those of C at o(x) beside D at q(x). A
// restriction lifts to the juxtapositions with a common left factor
// (truncation_restriction.TruncationRestrictionLeftFactor): the bodies of contexts have one format and
// coefficients in the field, and carry the empty label alone off their legs. On P the map r is N
// after q, and a restriction reads its families on the index set alone
// (TruncationRestrictionOnIndexSet).
var ProbeBesideLift = probeBesideLiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeBesideLift",
	Key:  "prop_1d49df342c64a192",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(num → real). " +
			"∀C D:cone_context(A). " +
			"∀P:set(num → num). " +
			"∀N o q r:((num → num) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀z:(num → num). z ∈ cone_assignments(D) ⇒ N(z) ∈ cone_assignments(D)",
			"cone_symmetry(K, ν, S, D, N)",
			"∀x:(num → num). x ∈ P ⇒ o(x) ∈ cone_assignments(C) ∧ q(x) ∈ cone_assignments(D) ∧ r(x) = N(q(x))",
			"finite(T)",
			"S ⊆ T",
			"∀j:num. j < C.legs + D.legs ⇒ «sites»(j) ∈ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, P, «beside»(r), «sites», «beside»(q), «sites»)",
		Abbrev: Abbrev{
			{Name: "sites", Text: "λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))"},
			// C's body at o(x) beside D's at s(x), D's legs after C's.
			{Name: "beside", Text: "λs:((num → num) → num → num). λx:(num → num). " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(o(x)), D.body(s(x)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S, T *Expr[Set[Fun[Nat, Real]]],
		C, D *Expr[ConeContext[A]],
		P *Expr[Set[Fun[Nat, Nat]]],
		N, o, q, r *Arrow2[Fun[Nat, Nat], Nat, Nat],
		isField field.FieldFact[on.K],
		integral Fact,
		contextC, contextD cone_context.ConeContextFact[on.K],
		closed, symmetry, inP, finiteT, holdsS, holdsSites Fact,
	) {
		restricted := a.Unfolded(symmetry, ConeSymmetryDef)
		qIn := a.Have(
			"q maps P into D's assignments",
			"∀x:(num → num). x ∈ P ⇒ q(x) ∈ cone_assignments(D)",
			By(inP))
		leftFormat := a.Have(
			"C's body has one format at the assignments o reads",
			"∀d x:(num → num). d ∈ P ∧ x ∈ P ⇒ C.body(o(d)).labels = C.body(o(x)).labels",
			By(inP, cone_context.ConeOneFormat.Read(contextC)))
		leftInField := a.Have(
			"and its coefficients in K",
			"∀x:(num → num). ∀y:(num → num → num). x ∈ P ⇒ C.body(o(x)).coeff(y) ∈ K.carrier",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				xIn := b.Assume()
				b.Show(
					"a coefficient of a context's body at an assignment",
					By(
						isField,
						contextC,
						xIn,
						inP.At(x),
						cone_context.ConeCoeffInField.At(K, ν, C, b.TermAs[Fun[Nat, Nat]]("o(x)"), y)))
			}))
		rightFormat := a.Have(
			"D's body has one format at its assignments",
			Statement{
				Binders:    "∀d e:(num → num).",
				Hypotheses: []string{"d ∈ cone_assignments(D)", "e ∈ cone_assignments(D)"},
				Conclusion: "D.body(d).labels = D.body(e).labels",
			},
			By(cone_context.ConeOneFormat.Read(contextD)))
		bodyPast := a.Have(
			"past D's legs its body carries the empty label, at an assignment and at its image under N",
			Statement{
				Binders:    "∀z:(num → num). ∀j:num.",
				Hypotheses: []string{"z ∈ cone_assignments(D)", "D.legs ≤ j"},
				Conclusion: "D.body(z).labels(j) = {λk:num. 0} ∧ D.body(N(z)).labels(j) = {λk:num. 0}",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				b.Show(
					"j is no leg of D",
					ByArith(
						closed.At(z),
						given,
						contextD,
						cone_context.ConeBodyOffLegs.At(K, ν, D, z, j),
						cone_context.ConeBodyOffLegs.At(K, ν, D, b.TermAs[Fun[Nat, Nat]]("N(z)"), j)))
			}))
		coeffIn := a.Have(
			"D's coefficients at an assignment and at its image under N lie in K",
			Statement{
				Binders:    "∀z:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(D)"},
				Conclusion: "D.body(z).coeff(y) ∈ K.carrier ∧ D.body(N(z)).coeff(y) ∈ K.carrier",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				zIn := b.Assume()
				b.Show(
					"coefficients of a context's body at assignments",
					By(
						isField,
						contextD,
						zIn,
						closed.At(z),
						cone_context.ConeCoeffInField.At(K, ν, D, z, y),
						cone_context.ConeCoeffInField.At(K, ν, D, b.TermAs[Fun[Nat, Nat]]("N(z)"), y)))
			}))
		coeffPast := a.Have(
			"and a coefficient at labels not zero past D's legs vanishes",
			Statement{
				Binders:    "∀z:(num → num). ∀y:(num → num → num). ∀j:num.",
				Hypotheses: []string{"z ∈ cone_assignments(D)", "D.legs ≤ j", "y(j) ≠ (λk:num. 0)"},
				Conclusion: "D.body(z).coeff(y) = K.zero ∧ D.body(N(z)).coeff(y) = K.zero",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				j := b.FixAs[Nat]("j")
				given := b.Assume()
				off := b.Have(
					"j is no leg of D",
					"¬(j < D.legs)",
					ByArith(given))
				b.Show(
					"a nonzero coefficient carries the empty label off the legs",
					By(
						given,
						off,
						contextD,
						closed.At(z),
						At(cone_context.ConeCoeffOffLegs, K, ν, D, z, y, j),
						At(cone_context.ConeCoeffOffLegs, K, ν, D, b.TermAs[Fun[Nat, Nat]]("N(z)"), y, j)))
			}))
		holdsC := a.Have(
			"the sites of C's legs lie in T, C's leg j being the leg j side by side",
			"∀j:num. j < C.legs ⇒ C.site(j) ∈ T",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"read at j",
					ByArith(below, holdsSites.At(j)))
			}))
		holdsD := a.Have(
			"and so do the sites of D's legs, D's leg j being the leg C.legs + j",
			"∀j:num. j < D.legs ⇒ D.site(j) ∈ T",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"read back as j",
					ByArith(below, holdsSites.At(b.TermAs[Nat]("C.legs + j"))))
			}))
		lifted := a.Have(
			"the restriction of D's body lifts to the juxtapositions with C's body at o",
			"truncation_restriction(K, "+
				"    ν, "+
				"    T, "+
				"    P, "+
				"    λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(o(x)), D.body(N(q(x)))), "+
				"    «sites», "+
				"    «beside»(q), "+
				"    «sites»)",
			By(
				isField,
				integral,
				restricted,
				qIn,
				leftFormat,
				rightFormat,
				bodyPast,
				coeffIn,
				coeffPast,
				leftInField,
				finiteT,
				holdsS,
				holdsC,
				holdsD,
				At(
					truncation_restriction.TruncationRestrictionLeftFactor,
					K,
					ν,
					S,
					T,
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)"),
					P,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). D.body(z)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). D.body(N(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). C.body(o(x))"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("C.site"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("D.site"),
					q,
					a.TermAs[Nat]("C.legs"),
					a.TermAs[Nat]("D.legs"))))
		agree := a.Have(
			"on P the map r is N after q, so the bodies beside r are the bodies beside N after q",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ P"},
				Conclusion: "«beside»(r, x) = site_juxtapose(field_ring(K), C.legs, C.body(o(x)), D.body(N(q(x))))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				b.Show(
					"r(x) is N(q(x))",
					By(Normalized, xIn, inP.At(x)))
			}))
		sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«sites»")
		a.Show(
			"and a restriction reads its families on the index set alone",
			By(
				agree,
				lifted,
				At(
					truncation_restriction.TruncationRestrictionOnIndexSet,
					K,
					ν,
					T,
					P,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
						"λx:(num → num). site_juxtapose(field_ring(K), C.legs, C.body(o(x)), D.body(N(q(x))))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«beside»(q)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«beside»(r)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«beside»(q)"),
					sites,
					sites)))
	}),
})}

// ProbeOccurrenceLift — where the body of a context D occurs in the body of C, on the legs w at
// the assignment ζ(x) times a factor e that reads the other legs, a restriction through truncations
// of D's body beside D's body, from (a, b) to (a, μ(a, b)), lifts beside C: the bodies of C at o(x)
// beside D at r(x) = μ(ζ(o(x)), q(x)) restrict those of C at o(x) beside D at q(x), on any finite
// set of sites holding the restriction's and the sites of the legs. It is the factor law of
// restrictions through truncations with the pair (ζ(o(x)), q(x)), the first copy of D read on the
// legs w and the second after C's legs, and for factor e, read where every label past the legs is
// the empty label.
var ProbeOccurrenceLift = probeOccurrenceLiftThm{family.Add(registry.ProofEntry{
	Name: "ProbeOccurrenceLift",
	Key:  "prop_b748aeec855eb2e6",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀S T:set(num → real). " +
			"∀C D:cone_context(A). " +
			"∀P:set(num → num). " +
			"∀μ:((num → num) → (num → num) → num → num). " +
			"∀o q r ζ:((num → num) → num → num). " +
			"∀w:(num → num). " +
			"∀e:((num → num) → (num → num → num) → A).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"∀a b:(num → num). " +
				"    a ∈ cone_assignments(D) ∧ b ∈ cone_assignments(D) ⇒ μ(a, b) ∈ cone_assignments(D)",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    {u:prod(num → num, num → num) | " +
				"        fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)}, " +
				"    λu:prod(num → num, num → num). " +
				"        site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(μ(fst(u), snd(u)))), " +
				"    «pairSites», " +
				"    λu:prod(num → num, num → num). " +
				"        site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(snd(u))), " +
				"    «pairSites»)",
			"injective_on({j:num | j < D.legs}, w)",
			"∀j:num. j < D.legs ⇒ w(j) < C.legs ∧ C.site(w(j)) = D.site(j)",
			"∀x:(num → num). ∀y:(num → num → num). e(x, y) ∈ K.carrier",
			"∀x:(num → num). ∀y z:(num → num → num). " +
				"    (∀j:num. (∀k:num. k < D.legs ⇒ j ≠ w(k)) ⇒ y(j) = z(j)) ⇒ e(x, y) = e(x, z)",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ ζ(x) ∈ cone_assignments(D)",
			"∀x:(num → num). ∀y:(num → num → num). " +
				"    x ∈ cone_assignments(C) ⇒ " +
				"    (∀j:num. j < D.legs ⇒ C.body(x).labels(w(j)) = D.body(ζ(x)).labels(j)) ∧ " +
				"    C.body(x).coeff(y) = " +
				"    D.body(ζ(x)).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)) * e(x, y)",
			"∀x:(num → num). " +
				"    x ∈ P ⇒ o(x) ∈ cone_assignments(C) ∧ q(x) ∈ cone_assignments(D) ∧ r(x) = μ(ζ(o(x)), q(x))",
			"finite(T)",
			"S ⊆ T",
			"∀j:num. j < C.legs + D.legs ⇒ «sites»(j) ∈ T",
		},
		Conclusion: "truncation_restriction(K, ν, T, P, «beside»(r), «sites», «beside»(q), «sites»)",
		Abbrev: Abbrev{
			{Name: "sites", Text: "λj:num. COND(j < C.legs, C.site(j), D.site(j - C.legs))"},
			{Name: "pairSites", Text: "λj:num. COND(j < D.legs, D.site(j), D.site(j - D.legs))"},
			// C's body at o(x) beside D's at s(x), D's legs after C's.
			{Name: "beside", Text: "λs:((num → num) → num → num). λx:(num → num). " +
				"    site_juxtapose(field_ring(K), C.legs, C.body(o(x)), D.body(s(x)))"},
			// The two copies of D: the first on the legs w, the second after C's legs.
			{Name: "spread", Text: "λj:num. COND(j < D.legs, w(j), C.legs + (j - D.legs))"},
			// The pair of assignments of D the lift reads at x.
			{Name: "pair", Text: "λx:(num → num). ,(ζ(o(x)), q(x))"},
			// The occurrence's factor at the old part, where x is in P and every label past the legs is empty.
			{Name: "cofactor", Text: "λx:(num → num). λy:(num → num → num). " +
				"    COND(x ∈ P ∧ (∀j:num. C.legs + D.legs ≤ j ⇒ y(j) = (λk:num. 0)), " +
				"        e(o(x), λj:num. COND(j < C.legs, y(j), λk:num. 0)), " +
				"        K.zero)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		S, T *Expr[Set[Fun[Nat, Real]]],
		C, D *Expr[ConeContext[A]],
		P *Expr[Set[Fun[Nat, Nat]]],
		μ *Arrow2[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat]],
		o, q, r, ζ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		w *Arrow[Nat, Nat],
		e *Arrow2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A],
		isField field.FieldFact[on.K],
		integral Fact,
		contextC, contextD cone_context.ConeContextFact[on.K],
		closed, restricted, wOneToOne, wLegs, eIn, eReads, ζIn, occurs, inP, finiteT, holdsS, holdsSites Fact,
	) {
		ring := field.RingOn.Read(isField)
		juxt := a.Have(
			"beside, the labels are C's on C's legs and D's after them, and the coefficient is the product",
			"∀s:((num → num) → num → num). ∀x:(num → num). "+
				"    «beside»(s, x).labels = "+
				"    (λj:num. COND(j < C.legs, C.body(o(x)).labels(j), D.body(s(x)).labels(j - C.legs))) ∧ "+
				"    (∀y:(num → num → num). "+
				"        «beside»(s, x).coeff(y) = "+
				"        C.body(o(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * "+
				"        D.body(s(x)).coeff(λi:num. y(C.legs + i)))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef))
		pairJuxt := a.Have(
			"two copies of D's body side by side",
			"∀a b:(num → num). "+
				"    site_juxtapose(field_ring(K), D.legs, D.body(a), D.body(b)).labels = "+
				"    (λj:num. COND(j < D.legs, D.body(a).labels(j), D.body(b).labels(j - D.legs))) ∧ "+
				"    (∀y:(num → num → num). "+
				"        site_juxtapose(field_ring(K), D.legs, D.body(a), D.body(b)).coeff(y) = "+
				"        D.body(a).coeff(λj:num. COND(j < D.legs, y(j), λk:num. 0)) * "+
				"        D.body(b).coeff(λi:num. y(D.legs + i)))",
			By(tensor_family.SiteJuxtaposeDef, site_tensor.SiteLabelsDef, site_tensor.SiteCoeffDef))
		occursLabels := a.Have(
			"on the legs w, C's body carries the labels of D's body at ζ(x)",
			Statement{
				Binders:    "∀x:(num → num). ∀j:num.",
				Hypotheses: []string{"x ∈ cone_assignments(C)", "j < D.legs"},
				Conclusion: "C.body(x).labels(w(j)) = D.body(ζ(x)).labels(j)",
			},
			By(occurs))
		pairIn := a.Have(
			"the pair read at x is a pair of assignments of D",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ P"},
				Conclusion: "«pair»(x) ∈ " +
					"{u:prod(num → num, num → num) | fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)}",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				b.Show(
					"ζ at the old part, and q",
					BySets(inP.At(x), ζIn.At(b.TermAs[Fun[Nat, Nat]]("o(x)")), xIn, pairs.Fst, pairs.Snd))
			}))
		format := a.Have(
			"one format beside: C's and D's bodies have one format at their assignments",
			Statement{
				Binders:    "∀d x:(num → num).",
				Hypotheses: []string{"d ∈ P", "x ∈ P"},
				Conclusion: "«beside»(q, d).labels = «beside»(q, x).labels ∧ " +
					"«beside»(r, x).labels = «beside»(q, x).labels",
			},
			Derive(func(b *Argument) {
				other := b.FixAs[Fun[Nat, Nat]]("d")
				x := b.FixAs[Fun[Nat, Nat]]("x")
				both := b.Assume()
				b.Show(
					"C's labels at o(d) and o(x), D's at q(d), q(x) and r(x) = μ(ζ(o(x)), q(x))",
					By(
						juxt.At(q, other),
						juxt.At(q, x),
						juxt.At(r, x),
						inP.At(other),
						inP.At(x),
						ζIn.At(b.TermAs[Fun[Nat, Nat]]("o(x)")),
						closed.At(b.TermAs[Fun[Nat, Nat]]("ζ(o(x))"), b.TermAs[Fun[Nat, Nat]]("q(x)")),
						both,
						cone_context.ConeOneFormat.Read(contextC).At(
							b.TermAs[Fun[Nat, Nat]]("o(d)"), b.TermAs[Fun[Nat, Nat]]("o(x)")),
						cone_context.ConeOneFormat.Read(contextD).At(
							b.TermAs[Fun[Nat, Nat]]("q(d)"), b.TermAs[Fun[Nat, Nat]]("q(x)")),
						cone_context.ConeOneFormat.Read(contextD).At(
							b.TermAs[Fun[Nat, Nat]]("r(x)"), b.TermAs[Fun[Nat, Nat]]("q(x)"))))
			}))
		sameFormat := a.Have(
			"so the bodies of P beside q have one format",
			"∀d x:(num → num). d ∈ P ∧ x ∈ P ⇒ «beside»(q, d).labels = «beside»(q, x).labels",
			By(format))
		otherLegs := a.Have(
			"and off the spread legs beside r they carry the labels they carry beside q",
			Statement{
				Binders:    "∀x:(num → num). ∀k:num.",
				Hypotheses: []string{"x ∈ P", "∀j:num. j < D.legs + D.legs ⇒ k ≠ «spread»(j)"},
				Conclusion: "«beside»(r, x).labels(k) = «beside»(q, x).labels(k)",
			},
			By(format))
		pairPast := a.Have(
			"past both copies of D's legs the pair carries the empty label",
			Statement{
				Binders: "∀u:prod(num → num, num → num). ∀j:num.",
				Hypotheses: []string{
					"u ∈ {u:prod(num → num, num → num) | fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)}",
					"D.legs + D.legs ≤ j",
				},
				Conclusion: "site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(snd(u))).labels(j) = " +
					"{λk:num. 0} ∧ " +
					"site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(μ(fst(u), snd(u)))).labels(j) = " +
					"{λk:num. 0}",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("u")
				b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"u is a pair of assignments",
					"j lies past both copies")
				parts := b.Have(
					"its two parts are assignments of D",
					"fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)",
					BySets(given[0]))
				beyond := b.Have(
					"j lies past the first copy, and j - D.legs past D's legs",
					"¬(j < D.legs) ∧ ¬(j - D.legs < D.legs)",
					ByArith(given[1]))
				first := b.TermAs[Fun[Nat, Nat]]("fst(u)")
				second := b.TermAs[Fun[Nat, Nat]]("snd(u)")
				sheared := b.TermAs[Fun[Nat, Nat]]("μ(fst(u), snd(u))")
				b.Show(
					"where D's body carries the empty label",
					By(
						pairJuxt.At(first, second),
						pairJuxt.At(first, sheared),
						closed.At(first, second),
						parts,
						beyond,
						contextD,
						cone_context.ConeBodyOffLegs.At(K, ν, D, second, b.TermAs[Nat]("j - D.legs")),
						cone_context.ConeBodyOffLegs.At(K, ν, D, sheared, b.TermAs[Nat]("j - D.legs"))))
			}))
		pairCoeffIn := a.Have(
			"the pair's coefficients lie in K",
			Statement{
				Binders: "∀u:prod(num → num, num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"u ∈ {u:prod(num → num, num → num) | fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)}",
				},
				Conclusion: "site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(snd(u))).coeff(y) ∈ " +
					"K.carrier",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("u")
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Assume()
				parts := b.Have(
					"its two parts are assignments of D",
					"fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)",
					BySets(given))
				first := b.TermAs[Fun[Nat, Nat]]("fst(u)")
				second := b.TermAs[Fun[Nat, Nat]]("snd(u)")
				onFirst := b.TermAs[A]("D.body(fst(u)).coeff(λj:num. COND(j < D.legs, y(j), λk:num. 0))")
				onSecond := b.TermAs[A]("D.body(snd(u)).coeff(λi:num. y(D.legs + i))")
				b.Show(
					"a product of two coefficients of D's body",
					By(
						isField,
						pairJuxt.At(first, second),
						parts,
						contextD,
						cone_context.ConeCoeffInField.At(
							K, ν, D, first, b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, y(j), λk:num. 0)")),
						cone_context.ConeCoeffInField.At(
							K, ν, D, second, b.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. y(D.legs + i)")),
						At(comm_ring.MulIn.Read(ring), onFirst, onSecond)))
			}))
		spreadOneToOne := a.Have(
			"the two copies of D's legs go one-to-one to the legs beside",
			"injective_on({j:num | j < D.legs + D.legs}, «spread»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("y")
				same := b.Assume()
				b.Cases(b.TermAs[Bool]("x < D.legs"))
				b.When(
					"the first leg on the first copy",
					func(c *Argument, firstSmall Fact) {
						c.Cases(c.TermAs[Bool]("y < D.legs"))
						c.When(
							"both on the first copy, where w is one-to-one",
							func(d *Argument, secondSmall Fact) {
								d.Show(
									"w(x) = w(y)",
									By(firstSmall, secondSmall, wOneToOne, same, functions.InjectiveOnDef))
							})
						c.Otherwise(
							"the second on the second copy, past C's legs where w lands",
							func(d *Argument, secondLarge Fact) {
								d.Show(
									"impossible",
									ByArith(secondLarge, firstSmall, wLegs.At(i), same))
							})
					})
				b.Otherwise(
					"the first leg on the second copy",
					func(c *Argument, firstLarge Fact) {
						c.Cases(c.TermAs[Bool]("y < D.legs"))
						c.When(
							"the second on the first copy",
							func(d *Argument, secondSmall Fact) {
								d.Show(
									"impossible",
									ByArith(firstLarge, secondSmall, wLegs.At(j), same))
							})
						c.Otherwise(
							"both on the second copy, shifted by C.legs - D.legs",
							func(d *Argument, secondLarge Fact) {
								d.Show(
									"the shift cancels",
									ByArith(firstLarge, secondLarge, same))
							})
					})
			}))
		spreadSites := a.Have(
			"each spread leg is a leg beside, at the site of the copy's leg",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < D.legs + D.legs"},
				Conclusion: "«spread»(j) < C.legs + D.legs ∧ «sites»(«spread»(j)) = «pairSites»(j)",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("j < D.legs"))
				b.When(
					"on the first copy, the leg w(j) of C",
					func(c *Argument, small Fact) {
						c.Show(
							"at the site of D's leg j",
							ByArith(wLegs.At(j), small))
					})
				b.Otherwise(
					"on the second copy, the leg C.legs + (j - D.legs)",
					func(c *Argument, large Fact) {
						c.Show(
							"at the site of D's leg j - D.legs",
							ByArith(large, below))
					})
			}))
		past := a.Have(
			"past the attached legs the body beside carries the empty label",
			"∀x:(num → num). ∀k:num. x ∈ P ∧ C.legs + D.legs ≤ k ⇒ «beside»(q, x).labels(k) = {λk:num. 0}",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Nat]("k")
				given := b.Assume()
				beyond := b.Have(
					"k lies past C's legs, and k - C.legs past D's",
					"¬(k < C.legs) ∧ ¬(k - C.legs < D.legs)",
					ByArith(given))
				b.Show(
					"where D's body carries the empty label",
					By(
						juxt.At(q, x),
						inP.At(x),
						given,
						beyond,
						contextD,
						cone_context.ConeBodyOffLegs.At(
							K, ν, D, b.TermAs[Fun[Nat, Nat]]("q(x)"), b.TermAs[Nat]("k - C.legs"))))
			}))
		spreadLegs := a.Have(
			"on the spread legs beside, the bodies carry the labels of the pair",
			Statement{
				Binders:    "∀x:(num → num). ∀j:num.",
				Hypotheses: []string{"x ∈ P", "j < D.legs + D.legs"},
				Conclusion: "«beside»(q, x).labels(«spread»(j)) = " +
					"site_juxtapose(field_ring(K), D.legs, D.body(fst(«pair»(x))), D.body(snd(«pair»(x)))).labels( " +
					"    j) ∧ " +
					"«beside»(r, x).labels(«spread»(j)) = " +
					"site_juxtapose(field_ring(K), " +
					"    D.legs, " +
					"    D.body(fst(«pair»(x))), " +
					"    D.body(μ(fst(«pair»(x)), snd(«pair»(x))))).labels(j)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				j := b.FixAs[Nat]("j")
				given := b.Conjuncts(
					b.Assume(),
					"x is in P",
					"j is a spread leg")
				old := b.TermAs[Fun[Nat, Nat]]("ζ(o(x))")
				qx := b.TermAs[Fun[Nat, Nat]]("q(x)")
				sheared := b.TermAs[Fun[Nat, Nat]]("μ(ζ(o(x)), q(x))")
				b.Cases(b.TermAs[Bool]("j < D.legs"))
				b.When(
					"on the first copy: C's labels at w(j), which are D's at ζ(o(x))",
					func(c *Argument, small Fact) {
						at := c.Have(
							"the spread leg is w(j), one of C's legs",
							"«spread»(j) = w(j) ∧ w(j) < C.legs",
							By(wLegs.At(j), small))
						pointwise := c.Have(
							"so both sides read the first copy",
							"«beside»(q, x).labels(w(j)) = C.body(o(x)).labels(w(j)) ∧ "+
								"«beside»(r, x).labels(w(j)) = C.body(o(x)).labels(w(j)) ∧ "+
								"site_juxtapose(field_ring(K), D.legs, D.body(ζ(o(x))), D.body(q(x))).labels(j) = "+
								"D.body(ζ(o(x))).labels(j) ∧ "+
								"site_juxtapose(field_ring(K), D.legs, D.body(ζ(o(x))), D.body(μ(ζ(o(x)), q(x)))).labels(j) = "+
								"D.body(ζ(o(x))).labels(j)",
							By(juxt.At(q, x), juxt.At(r, x), pairJuxt.At(old, qx), pairJuxt.At(old, sheared), small, at))
						c.Show(
							"the occurrence's labels",
							By(
								occursLabels.At(b.TermAs[Fun[Nat, Nat]]("o(x)"), j),
								inP.At(x),
								given[0],
								small,
								at,
								pointwise,
								pairs.Fst,
								pairs.Snd))
					})
				b.Otherwise(
					"on the second copy: D's labels at q(x), or at r(x) = μ(ζ(o(x)), q(x))",
					func(c *Argument, large Fact) {
						at := c.Have(
							"the spread leg is C.legs + (j - D.legs), past C's legs, read back as j - D.legs",
							"«spread»(j) = C.legs + (j - D.legs) ∧ "+
								"¬(C.legs + (j - D.legs) < C.legs) ∧ "+
								"C.legs + (j - D.legs) - C.legs = j - D.legs",
							ByArith(large))
						c.Show(
							"the second copy's labels",
							By(
								juxt.At(q, x),
								juxt.At(r, x),
								pairJuxt.At(old, qx),
								pairJuxt.At(old, sheared),
								inP.At(x),
								large,
								given[0],
								at,
								pairs.Fst,
								pairs.Snd))
					})
			}))
		cofactorIn := a.Have(
			"the factor lies in K: the occurrence's, or zero",
			"∀x:(num → num). ∀y:(num → num → num). «cofactor»(x, y) ∈ K.carrier",
			By(isField, eIn, comm_ring.ZeroIn.Read(ring)))
		cofactorReads := a.Have(
			"the factor reads only the legs off the spread ones",
			Statement{
				Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
				Hypotheses: []string{"∀k:num. (∀j:num. j < D.legs + D.legs ⇒ k ≠ «spread»(j)) ⇒ y(k) = z(k)"},
				Conclusion: "«cofactor»(x, y) = «cofactor»(x, z)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				b.FixAs[Fun2[Nat, Nat, Nat]]("z")
				agree := b.Assume()
				near := b.Have(
					"y and z agree on C's legs off w and past the attached legs, which are no spread legs",
					"∀k:num. (k < C.legs ∧ (∀j:num. j < D.legs ⇒ k ≠ w(j))) ∨ C.legs + D.legs ≤ k ⇒ y(k) = z(k)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						side := c.Assume()
						apart := c.Have(
							"k is no spread leg",
							"∀j:num. j < D.legs + D.legs ⇒ k ≠ «spread»(j)",
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								spreadLeg := d.Assume()
								d.Cases(d.TermAs[Bool]("j < D.legs"))
								d.When(
									"a leg w(j) of C, which k is not",
									func(f *Argument, small Fact) {
										f.Show(
											"w(j) is one of C's legs",
											ByArith(wLegs.At(j), small, side))
									})
								d.Otherwise(
									"a leg C.legs + (j - D.legs) among the attached ones",
									func(f *Argument, large Fact) {
										f.Show(
											"which k is not",
											ByArith(large, spreadLeg, side))
									})
							}))
						c.Show(
							"so y and z agree at k",
							By(agree.At(k), apart))
					}))
				cutAgree := b.Have(
					"so cut at C's legs, y and z agree off w",
					Statement{
						Binders:    "∀j:num.",
						Hypotheses: []string{"∀k:num. k < D.legs ⇒ j ≠ w(k)"},
						Conclusion: "COND(j < C.legs, y(j), λk:num. 0) = COND(j < C.legs, z(j), λk:num. 0)",
					},
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						offW := c.Assume()
						c.Cases(c.TermAs[Bool]("j < C.legs"))
						c.When(
							"on C's legs",
							func(d *Argument, onLeg Fact) {
								d.Show(
									"y and z agree there",
									By(near.At(j), offW, onLeg))
							})
						c.Otherwise(
							"past C's legs",
							func(d *Argument, offLeg Fact) {
								d.Show(
									"both cuts are empty",
									By(offLeg))
							})
					}))
				sameFactor := b.Have(
					"so the occurrence's factor at the old part is one",
					"e(o(x), λj:num. COND(j < C.legs, y(j), λk:num. 0)) = "+
						"e(o(x), λj:num. COND(j < C.legs, z(j), λk:num. 0))",
					By(
						cutAgree,
						eReads.At(
							b.TermAs[Fun[Nat, Nat]]("o(x)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)"),
							b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, z(j), λk:num. 0)"))))
				tails := b.Have(
					"and y has the empty label past the attached legs exactly where z does",
					"(∀j:num. C.legs + D.legs ≤ j ⇒ y(j) = (λk:num. 0)) ⇔ "+
						"(∀j:num. C.legs + D.legs ≤ j ⇒ z(j) = (λk:num. 0))",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"z's tail is y's",
							func(d *Argument, yTail Fact) {
								d.Show(
									"y and z agree there",
									By(yTail, near))
							})
						c.Backward(
							"y's tail is z's",
							func(d *Argument, zTail Fact) {
								d.Show(
									"y and z agree there",
									By(zTail, near))
							})
					}))
				b.Show(
					"so the two factors are one",
					By(sameFactor, tails))
			}))
		rearrange := a.Have(
			"beside, the coefficient at y is D's at ζ(o(x)) on the "+
				"legs w times D's on the legs after C's times the factor",
			Statement{
				Binders:    "∀x s:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ P", "s ∈ cone_assignments(D)"},
				Conclusion: "C.body(o(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
					"D.body(s).coeff(λi:num. y(C.legs + i)) = " +
					"D.body(ζ(o(x))).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)) * " +
					"D.body(s).coeff(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0)) * " +
					"«cofactor»(x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				s := b.FixAs[Fun[Nat, Nat]]("s")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := b.Assume()
				oldPart := b.TermAs[Fun[Nat, Nat]]("o(x)")
				cutC := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")
				onW := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)")
				onD := b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0)")
				occurCut := b.Have(
					"cut at C's legs and read on w, y is y read on w, w landing in C's legs",
					"(λj:num. COND(j < D.legs, COND(w(j) < C.legs, y(w(j)), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0))",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("j < D.legs"))
						c.When(
							"on D's legs",
							func(d *Argument, onLeg Fact) {
								d.Show(
									"w(j) is one of C's legs",
									By(wLegs.At(j), onLeg))
							})
						c.Otherwise(
							"past D's legs",
							func(d *Argument, offLeg Fact) {
								d.Show(
									"both read the empty label",
									By(offLeg))
							})
					}))
				facts := []any{
					isField,
					eIn.At(oldPart, cutC),
					occurs.At(oldPart, cutC),
					inP.At(x),
					ζIn.At(oldPart),
					occurCut,
					given,
					contextC,
					contextD,
					At(cone_context.ConeCoeffShifted, K, ν, D, s, y, b.TermAs[Nat]("C.legs")),
					cone_context.ConeCoeffInField.At(K, ν, D, b.TermAs[Fun[Nat, Nat]]("ζ(o(x))"), onW),
					cone_context.ConeCoeffInField.At(K, ν, D, s, onD),
				}
				b.Cases(b.TermAs[Bool]("∀j:num. C.legs + D.legs ≤ j ⇒ y(j) = (λk:num. 0)"))
				b.When(
					"every label past the attached legs is empty: a regrouping in K",
					func(c *Argument, empty Fact) {
						c.Show(
							"C's coefficient is D's at ζ(o(x)) on w times the occurrence's factor",
							ByArith(append(facts, empty)...))
					})
				b.Otherwise(
					"some label past the attached legs is not empty: both sides vanish",
					func(c *Argument, notEmpty Fact) {
						onWCoeff := c.TermAs[A]("D.body(ζ(o(x))).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0))")
						onDCoeff := c.TermAs[A]("D.body(s).coeff(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0))")
						factor := c.TermAs[A]("e(o(x), λj:num. COND(j < C.legs, y(j), λk:num. 0))")
						c.Show(
							"D's coefficient read from C.legs on and the factor are zero",
							By(append(facts,
								notEmpty,
								At(
									comm_ring.MulRightZeroOn.Read(ring),
									c.TermAs[A](
										"D.body(ζ(o(x))).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)) * "+
											"e(o(x), λj:num. COND(j < C.legs, y(j), λk:num. 0))")),
								At(
									comm_ring.MulRightZeroOn.Read(ring),
									c.TermAs[A](
										"D.body(ζ(o(x))).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)) * "+
											"D.body(s).coeff(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0))")),
								At(comm_ring.MulIn.Read(ring), onWCoeff, factor),
								At(comm_ring.MulIn.Read(ring), onWCoeff, onDCoeff))...))
					})
			}))
		spreadAt := a.Have(
			"the spread legs: w(j) on the first copy, C.legs + i on the second",
			"∀j:num. "+
				"    (j < D.legs ⇒ «spread»(j) = w(j) ∧ j < D.legs + D.legs) ∧ "+
				"    «spread»(D.legs + j) = C.legs + j ∧ "+
				"    (D.legs + j < D.legs + D.legs ⇔ j < D.legs)",
			ByArith())
		pairCoeff := a.Have(
			"the pair's coefficient at y read on the spread legs is D's on w times D's after C's legs",
			"∀a b:(num → num). ∀y:(num → num → num). "+
				"    site_juxtapose(field_ring(K), D.legs, D.body(a), D.body(b)).coeff( "+
				"        λj:num. COND(j < D.legs + D.legs, y(«spread»(j)), λk:num. 0)) = "+
				"    D.body(a).coeff(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0)) * "+
				"    D.body(b).coeff(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0))",
			Derive(func(b *Argument) {
				first := b.FixAs[Fun[Nat, Nat]]("a")
				second := b.FixAs[Fun[Nat, Nat]]("b")
				b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				onFirst := b.Have(
					"read on the first copy, y is y on w",
					"(λj:num. COND(j < D.legs, COND(j < D.legs + D.legs, y(«spread»(j)), λk:num. 0), λk:num. 0)) = "+
						"(λj:num. COND(j < D.legs, y(w(j)), λk:num. 0))",
					Funext(),
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						c.FixAs[Nat]()
						c.Cases(c.TermAs[Bool]("j < D.legs"))
						c.When(
							"on D's legs the spread leg is w(j)",
							func(d *Argument, small Fact) {
								d.Show(
									"both read y(w(j))",
									By(small, spreadAt.At(j)))
							})
						c.Otherwise(
							"past D's legs",
							func(d *Argument, large Fact) {
								d.Show(
									"both read the empty label",
									By(large))
							})
					}))
				onSecond := b.Have(
					"read on the second copy, y is y after C's legs",
					"(λi:num. COND(D.legs + i < D.legs + D.legs, y(«spread»(D.legs + i)), λk:num. 0)) = "+
						"(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0))",
					Funext(),
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.FixAs[Nat]()
						c.Show(
							"the spread leg D.legs + i is C.legs + i",
							By(spreadAt.At(i)))
					}))
				b.Show(
					"two copies of D's body side by side",
					By(pairJuxt.At(first, second), onFirst, onSecond))
			}))
		coefficients := a.Have(
			"so beside q and beside r the coefficient is the pair's on the spread legs times the factor",
			Statement{
				Binders:    "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ P"},
				Conclusion: "«beside»(q, x).coeff(y) = " +
					"site_juxtapose(field_ring(K), D.legs, D.body(fst(«pair»(x))), D.body(snd(«pair»(x)))).coeff( " +
					"    λj:num. COND(j < D.legs + D.legs, y(«spread»(j)), λk:num. 0)) * " +
					"«cofactor»(x, y) ∧ " +
					"«beside»(r, x).coeff(y) = " +
					"site_juxtapose(field_ring(K), " +
					"    D.legs, " +
					"    D.body(fst(«pair»(x))), " +
					"    D.body(μ(fst(«pair»(x)), snd(«pair»(x))))).coeff( " +
					"    λj:num. COND(j < D.legs + D.legs, y(«spread»(j)), λk:num. 0)) * " +
					"«cofactor»(x, y)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun2[Nat, Nat, Nat]]("y")
				xIn := b.Assume()
				oldPart := b.TermAs[Fun[Nat, Nat]]("o(x)")
				qx := b.TermAs[Fun[Nat, Nat]]("q(x)")
				rx := b.TermAs[Fun[Nat, Nat]]("r(x)")
				old := b.TermAs[Fun[Nat, Nat]]("ζ(o(x))")
				b.Show(
					"at s = q(x) and at s = r(x) = μ(ζ(o(x)), q(x))",
					By(
						juxt.At(q, x),
						juxt.At(r, x),
						rearrange.At(x, qx, y),
						rearrange.At(x, rx, y),
						pairCoeff.At(old, qx, y),
						pairCoeff.At(old, b.TermAs[Fun[Nat, Nat]]("μ(ζ(o(x)), q(x))"), y),
						inP.At(x),
						ζIn.At(oldPart),
						closed.At(old, qx),
						xIn,
						pairs.Fst,
						pairs.Snd))
			}))
		pairsOfD := a.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]](
			"{u:prod(num → num, num → num) | fst(u) ∈ cone_assignments(D) ∧ snd(u) ∈ cone_assignments(D)}")
		formAtQ := a.Have(
			"so beside q the body is of the factor form over the pair, on the spread legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ P"},
				Conclusion: "site_factor_form(field_ring(K), " +
					"    «beside»(q, x), " +
					"    site_juxtapose(field_ring(K), D.legs, D.body(fst(«pair»(x))), D.body(snd(«pair»(x)))), " +
					"    «spread», " +
					"    D.legs + D.legs, " +
					"    «cofactor»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				b.Show(
					"the five clauses of the factor form",
					Unfold(index_placement.SiteFactorFormDef),
					By(
						xIn,
						pairIn.At(x),
						spreadOneToOne,
						pairPast.At(b.TermAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("«pair»(x)")),
						spreadLegs.At(x),
						cofactorReads.At(x),
						coefficients.At(x)))
			}))
		formAtR := a.Have(
			"and beside r over the pair moved by μ, with the same factor",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ P"},
				Conclusion: "site_factor_form(field_ring(K), " +
					"    «beside»(r, x), " +
					"    site_juxtapose(field_ring(K), " +
					"        D.legs, " +
					"        D.body(fst(«pair»(x))), " +
					"        D.body(μ(fst(«pair»(x)), snd(«pair»(x))))), " +
					"    «spread», " +
					"    D.legs + D.legs, " +
					"    «cofactor»(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				xIn := b.Assume()
				b.Show(
					"the five clauses of the factor form",
					Unfold(index_placement.SiteFactorFormDef),
					By(
						xIn,
						pairIn.At(x),
						spreadOneToOne,
						pairPast.At(b.TermAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("«pair»(x)")),
						spreadLegs.At(x),
						cofactorReads.At(x),
						coefficients.At(x)))
			}))
		a.Show(
			"so the restriction of the pair lifts beside C along the occurrence",
			By(
				isField,
				integral,
				restricted,
				pairIn,
				formAtQ,
				formAtR,
				sameFormat,
				pairCoeffIn,
				spreadSites,
				past,
				otherLegs,
				cofactorIn,
				finiteT,
				holdsS,
				holdsSites,
				At(
					truncation_restriction.TruncationRestrictionFactor,
					K,
					ν,
					S,
					T,
					pairsOfD,
					P,
					a.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
						"λu:prod(num → num, num → num). "+
							"    site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(snd(u)))"),
					a.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
						"λu:prod(num → num, num → num). "+
							"    site_juxtapose(field_ring(K), D.legs, D.body(fst(u)), D.body(μ(fst(u), snd(u))))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«beside»(q)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«beside»(r)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«pairSites»"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«sites»"),
					a.TermAs[Fun[Fun[Nat, Nat], Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pair»"),
					a.TermAs[Fun[Nat, Nat]]("«spread»"),
					a.TermAs[Nat]("D.legs + D.legs"),
					a.TermAs[Nat]("C.legs + D.legs"),
					a.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]]("«cofactor»"))))
	}),
})}
