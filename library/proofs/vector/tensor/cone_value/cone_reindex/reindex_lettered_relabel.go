// reindex_lettered_relabel.go — parts of the lettered relabel along a triangular change of
// variables: assignments reading a choice of letters, the chosen assignment of D behind a
// label of C's placed lettered tensor, the labels built from it, and the coefficients reindexed.
//
// A pack label_pack(t) holds the label t(j) of the index j at the places num_pair(j, k), so
// λk. w(num_pair(j, k)) is the component of a packed label w at the index j: the label on the leg j
// for j below the legs, and the label of a letter at the rear index j past them.

package cone_reindex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLettersRead — labels a(l) at the listed indices l with P(l), each the label of a letter of the
// alphabet of a variable v(l) and no two of them at one variable, are read by an assignment of the
// context: a variable some listed index reads takes that index's letter, any other variable a letter
// of its alphabet, which is not empty, and the choice at every variable at once is an assignment
// (indexed_functions.IndexedChoice).
var ConeLettersRead = coneLettersReadThm{family.Add(registry.ProofEntry{
	Name: "ConeLettersRead",
	Key:  "prop_e6434da8ac11e191",
	Build: family.Theorem(Statement{
		Binders: "∀X:cone_context(A). ∀v:(num → num). ∀N:num. ∀P:(num → bool). ∀a:(num → num → num).",
		Hypotheses: []string{
			"∀i:num. i < X.arity ⇒ X.alphabet(i) ≠ ∅",
			"∀l:num. " +
				"    l < N ∧ P(l) ⇒ " +
				"    v(l) < X.arity ∧ a(l) ∈ {number_label(c):num → num | c:num | c ∈ X.alphabet(v(l))}",
			"∀l m:num. l < N ∧ m < N ∧ P(l) ∧ P(m) ∧ v(l) = v(m) ⇒ l = m",
		},
		Conclusion: "∃x:(num → num). " +
			"    x ∈ cone_assignments(X) ∧ (∀l:num. l < N ∧ P(l) ⇒ number_label(x(v(l))) = a(l))",
	}, func(
		arg *Argument,
		X *Expr[ConeContext[A]],
		v *Arrow[Nat, Nat],
		N *Expr[Nat],
		P *Expr[Set[Nat]],
		a *Arrow2[Nat, Nat, Nat],
		nonempty, letters, distinct Fact,
	) {
		perVariable := arg.Have(
			"every variable has a letter whose label is a(l) at each listed l reading it",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {j:num | j < X.arity}"},
				Conclusion: "∃u:num. " +
					"    u ∈ X.alphabet(i) ∧ (∀l:num. l < N ∧ P(l) ∧ v(l) = i ⇒ number_label(u) = a(l))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Cases(b.Term("∃l:num. l < N ∧ P(l) ∧ v(l) = i"))
				b.When(
					"a variable a listed l reads takes the letter of a(l), the only listed index reading it",
					func(c *Argument, read Fact) {
						l, listed := c.UnpackAs[Nat](read, "l")
						c.Show(
							"a(l) is the label of a letter of the alphabet of v(l)",
							BySets(distinct, letters.At(l), listed))
					})
				b.Otherwise(
					"a variable no listed index reads takes any letter of its alphabet",
					func(c *Argument, unread Fact) {
						c.Show(
							"which is not empty",
							BySets(unread, nonempty, variable))
					})
			}))
		f, chosen := arg.ObtainAs[Fun[Nat, Nat]](
			"choose such a letter at every variable at once",
			"∃f:(num → num). "+
				"    f ∈ indexed_functions({j:num | j < X.arity}, λi:num. 0, X.alphabet) ∧ "+
				"    (∀i:num. "+
				"        i ∈ {j:num | j < X.arity} ⇒ ∀l:num. l < N ∧ P(l) ∧ v(l) = i ⇒ number_label(f(i)) = a(l))",
			By(
				perVariable,
				indexed_functions.IndexedChoice.At(
					arg.TermAs[Set[Nat]]("{j:num | j < X.arity}"),
					arg.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					arg.TermAs[Fun2[Nat, Nat, Bool]]("X.alphabet"),
					arg.TermAs[Fun2[Nat, Nat, Bool]](
						"λi:num. λu:num. ∀l:num. l < N ∧ P(l) ∧ v(l) = i ⇒ number_label(u) = a(l)"))),
			Named("f"))
		arg.Take(f)
		arg.Show(
			"the choice is an assignment, and reads a(l) at the variable of each listed l",
			BySets(letters, chosen, cone_context.ConeAssignmentsDef))
	}),
})}

// LetteredReindexCoefficient — the lettered tensors of C and of D, along a triangular change of
// variables σ that carries D's bodies to C's, have one coefficient at choices t and u of labels that
// agree at the legs and whose letters match together: the tail of t is the word of σ(x) exactly when
// the tail of u is the word of x, at every assignment x of D. Each coefficient is the sum over the
// assignments of the body's coefficient at the legs times one or zero as the tail is the word of the
// assignment or not (cone_value.ConeLetteredDef); σ maps the assignments of D one-to-one onto those of C, so C's
// sum is the sum over D at σ of each assignment, and the terms there are D's.
var LetteredReindexCoefficient = letteredReindexCoefficientThm{family.Add(registry.ProofEntry{
	Name: "LetteredReindexCoefficient",
	Key:  "prop_9d427e059129d07",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀δ γ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
			"∀t u:(num → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_triangular(C, D, σ)",
			"D.legs = C.legs",
			"∀x:(num → num). x ∈ cone_assignments(D) ⇒ D.body(x) = C.body(σ(x))",
			"∀j:num. j < C.legs ⇒ u(j) = t(j)",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(D) ⇒ " +
				"    ((λl:num. t(C.legs + l)) = (λl:num. «wordC»(σ(x), l)) ⇔ " +
				"        (λl:num. u(C.legs + l)) = λl:num. «wordD»(x, l))",
		},
		Conclusion: "cone_lettered(K, C, δ, N).coeff(t) = cone_lettered(K, D, γ, M).coeff(u)",
		Abbrev: Abbrev{
			{Name: "wordC", Text: "λx:(num → num). λl:num. COND(l < N, number_label(x(fst(δ(l)))), λk:num. 0)"},
			{Name: "wordD", Text: "λx:(num → num). λl:num. COND(l < M, number_label(x(fst(γ(l)))), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow2[Fun[Nat, Nat], Nat, Nat],
		δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N, M *Expr[Nat],
		t, u *Arrow2[Nat, Nat, Nat],
		isField, contextC, contextD, triangular, legs, bodies, legsAgree, words Fact,
	) {
		ring := field.RingOn.Read(isField)
		onto := a.Have(
			"σ maps the assignments of D onto those of C",
			"image(σ, cone_assignments(D)) = cone_assignments(C)",
			BySets(ConeTriangularOnto.Read(triangular), ConeTriangularInto.Read(triangular)))
		oneToOne := a.Have(
			"σ is one-to-one on the assignments of D, which are finitely many",
			"injective_on(cone_assignments(D), σ) ∧ finite(cone_assignments(D))",
			By(contextD, triangular, ConeTriangularInjective, cone_context.ConeAssignmentsFinite))
		legCoefficient := a.TermAs[Op[Nat]]("λj:num. COND(j < C.legs, t(j), λk:num. 0)")
		termsIn := a.Have(
			"the term of C's sum at σ of an assignment of D lies in K",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(D)"},
				Conclusion: "C.body(σ(e)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) * " +
					"COND((λj:num. t(C.legs + j)) = λl:num. «wordC»(σ(e), l), K.one, K.zero) ∈ " +
					"K.carrier",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("e")
				inD := b.Assume()
				inC := b.Have(
					"σ(e) is an assignment of C",
					"σ(e) ∈ cone_assignments(C)",
					BySets(onto, inD))
				coefficient := cone_context.ConeCoeffInField.At(
					K, ν, C, b.TermAs[Fun[Nat, Nat]]("σ(e)"), legCoefficient)
				b.Cases(b.Term("(λj:num. t(C.legs + j)) = λl:num. «wordC»(σ(e), l)"))
				b.When(
					"where the tail of t is the word of σ(e), the body's coefficient times one",
					func(c *Argument, match Fact) {
						c.Show(
							"a product in K",
							By(comm_ring.MulIn.Read(ring), comm_ring.OneIn.Read(ring), match, inC, contextC, coefficient))
					})
				b.Otherwise(
					"elsewhere the body's coefficient times zero",
					func(c *Argument, mismatch Fact) {
						c.Show(
							"a product in K",
							By(comm_ring.MulIn.Read(ring), comm_ring.ZeroIn.Read(ring), mismatch, inC, contextC, coefficient))
					})
			}))
		termwise := a.Have(
			"at an assignment e of D the term of D's sum is the term of C's sum at σ(e)",
			Statement{
				Binders:    "∀e:(num → num).",
				Hypotheses: []string{"e ∈ cone_assignments(D)"},
				Conclusion: "C.body(σ(e)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) * " +
					"COND((λj:num. t(C.legs + j)) = λl:num. «wordC»(σ(e), l), K.one, K.zero) = " +
					"D.body(e).coeff(λj:num. COND(j < D.legs, u(j), λk:num. 0)) * " +
					"COND((λj:num. u(D.legs + j)) = λl:num. «wordD»(e, l), K.one, K.zero)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[Fun[Nat, Nat]]("e")
				inD := b.Assume()
				sameLegs := b.Have(
					"u and t agree at the legs, which C and D share",
					"(λj:num. COND(j < D.legs, u(j), λk:num. 0)) = λj:num. COND(j < C.legs, t(j), λk:num. 0)",
					Funext(),
					By(legsAgree, legs))
				b.Show(
					"D's body at e is C's at σ(e), and the tails match their words together",
					sameLegs.Rw(),
					legs.Rw(),
					By(words.At(e), bodies.At(e), inD))
			}))
		reindexed := a.Have(
			"so C's sum is the sum over the assignments of D of its terms at σ of each",
			"module_sum(K.add, "+
				"    K.zero, "+
				"    cone_assignments(C), "+
				"    λe:(num → num). "+
				"        C.body(e).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) * "+
				"        COND((λj:num. t(C.legs + j)) = λl:num. «wordC»(e, l), K.one, K.zero)) = "+
				"module_sum(K.add, "+
				"    K.zero, "+
				"    cone_assignments(D), "+
				"    λe:(num → num). "+
				"        C.body(σ(e)).coeff(λj:num. COND(j < C.legs, t(j), λk:num. 0)) * "+
				"        COND((λj:num. t(C.legs + j)) = λl:num. «wordC»(σ(e), l), K.one, K.zero))",
			onto.RwRev(),
			ByModuleSum(ring, termsIn, oneToOne))
		a.Show(
			"each coefficient is the sum over the assignments "+
				"of its terms, and the two sums agree term by term",
			Simp(
				Fwd(cone_value.ConeLetteredDef),
				Fwd(site_tensor.SiteCoeffDef),
				Fwd(tensor_family.SiteFamilySumDef)),
			reindexed.Rw(),
			ByModuleSum(termwise))
	}),
})}

// ReindexChosenAssignment — the assignment of D chosen for a label w at a site s of the placed
// lettered tensor of C is an assignment of D that σ carries to the letters w reads at the taps of C
// placed at s: one assignment x of C reads those letters (PlacedLettersRead), and σ reaches x from an
// assignment of D (ConeTriangularOnto).
var ReindexChosenAssignment = reindexChosenAssignmentThm{family.Add(registry.ProofEntry{
	Name: "ReindexChosenAssignment",
	Key:  "prop_e4f3384f32ab4d7c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_triangular(C, D, σ)",
			"&0 < r",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
			"injective_on({l:num | l < N}, δ)",
			"w ∈ «placedC».labels(s)",
		},
		Conclusion: "«chosen»(s, w) ∈ cone_assignments(D) ∧ " +
			"(∀l:num. " +
			"    l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ " +
			"    number_label(σ(«chosen»(s, w), fst(δ(l)))) = λk:num. w(num_pair(C.legs + l, k)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		r *Expr[Real],
		s *Arrow[Nat, Real],
		w *Arrow[Nat, Nat],
		context, triangular, positive, variables, oneToOne, label Fact,
	) {
		x, reading := a.UnpackAs[Fun[Nat, Nat]](
			GroupPremises(
				context, positive, variables, oneToOne, label, At(PlacedLettersRead, K, ν, C, δ, N, r, s, w)),
			"x")
		read := a.Conjuncts(
			reading,
			"x is an assignment of C",
			"reading the letters w has at the taps placed at s")
		β, preimage := a.ObtainAs[Fun[Nat, Nat]](
			"σ carries an assignment β of D to x",
			"∃β:(num → num). β ∈ cone_assignments(D) ∧ σ(β) = x",
			By(read[0], ConeTriangularOnto.Read(triangular).At(x)),
			Named("β"))
		exists := a.Have(
			"so an assignment of D reads those letters through σ",
			"∃β:(num → num). "+
				"    β ∈ cone_assignments(D) ∧ "+
				"    (∀l:num. "+
				"        l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ "+
				"        number_label(σ(β, fst(δ(l)))) = λk:num. w(num_pair(C.legs + l, k)))",
			Derive(func(b *Argument) {
				b.Take(β)
				b.Show(
					"β, carried to x",
					By(preimage, read[1]))
			}))
		a.Show(
			"the chosen assignment is such a one",
			By(exists))
	}),
})}

// PlacedLetteredLabel — the pack of labels u(j) of the body at an assignment β on the legs placed at
// s, of the labels of β's letters on the taps placed at s, and of λk. 0 elsewhere is a label at s
// of the placed lettered tensor of a context X: at the indices placed at s these components are
// labels of the lettered tensor, which has the body's labels at a leg and the letters at a tap
// (cone_value.ConeLetteredLabels), and they are λk. 0 elsewhere, so they are a choice of its labels on those
// indices, whose pack is a label (index_placement.SiteGroupLabelPack).
var PlacedLetteredLabel = placedLetteredLabelThm{family.Add(registry.ProofEntry{
	Name: "PlacedLetteredLabel",
	Key:  "prop_22ea777b21cc872c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀γ:(num → prod(num, num → real)). " +
			"∀M:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀u:(num → num → num). " +
			"∀β:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"∀l:num. l < M ⇒ fst(γ(l)) < X.arity",
			"β ∈ cone_assignments(X)",
			"∀j:num. j < X.legs ∧ X.site(j) = s ⇒ u(j) ∈ X.body(β).labels(j)",
		},
		Conclusion: "label_pack(λj:num. " +
			"        COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, " +
			"            COND(j < X.legs, u(j), number_label(β(fst(γ(j - X.legs))))), " +
			"            λk:num. 0)) ∈ " +
			"site_group(field_ring(K), " +
			"    cone_lettered(K, X, γ, M), " +
			"    cone_rear_placement(X, γ, M, X.site, r)).labels(s)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		M *Expr[Nat],
		r *Expr[Real],
		s *Arrow[Nat, Real],
		u *Arrow2[Nat, Nat, Nat],
		β *Arrow[Nat, Nat],
		context, variables, assignment, legLabels Fact,
	) {
		labels := a.Have(
			"the lettered tensor has the body's labels at a leg and the letters at a tap",
			"cone_lettered(K, X, γ, M).labels = "+
				"(λj:num. "+
				"    COND(j < X.legs, "+
				"        X.body(β).labels(j), "+
				"        COND(j - X.legs < M, "+
				"            {number_label(a):num → num | a:num | a ∈ X.alphabet(fst(γ(j - X.legs)))}, "+
				"            {λk:num. 0})))",
			By(assignment, context, cone_value.ConeLetteredLabels))
		elsewhere := a.Have(
			"an index placed elsewhere has the component λk. 0",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"cone_rear_placement(X, γ, M, X.site, r, j) ≠ s"},
				Conclusion: "COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, " +
					"    COND(j < X.legs, u(j), number_label(β(fst(γ(j - X.legs))))), " +
					"    λk:num. 0) = " +
					"λk:num. 0",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				away := b.Assume()
				b.Show(
					"its condition fails",
					By(away))
			}))
		sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("X.site")
		atS := a.Have(
			"an index placed at s has a component that is a label of the lettered tensor there",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"cone_rear_placement(X, γ, M, X.site, r, j) = s"},
				Conclusion: "COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, " +
					"    COND(j < X.legs, u(j), number_label(β(fst(γ(j - X.legs))))), " +
					"    λk:num. 0) ∈ " +
					"COND(j < X.legs, " +
					"    X.body(β).labels(j), " +
					"    COND(j - X.legs < M, " +
					"        {number_label(a):num → num | a:num | a ∈ X.alphabet(fst(γ(j - X.legs)))}, " +
					"        {λk:num. 0}))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				placed := b.Assume()
				b.Cases(b.Term("j < X.legs"))
				b.When(
					"a leg placed at s has the component u(j), a label of the body",
					func(c *Argument, leg Fact) {
						atSite := c.Have(
							"a leg is placed at its site, so its site is s, and it lies below the taps",
							"X.site(j) = s ∧ j < X.legs + M",
							ByArith(leg, placed, cone_value.ConeRearPlacementEval.At(X, γ, M, sites, r, j)))
						c.Show(
							"u(j) is a label of the body at the leg",
							By(legLabels.At(j), leg, placed, atSite))
					})
				b.Otherwise(
					"an index past the legs is a tap or lies past the taps",
					func(c *Argument, pastLegs Fact) {
						c.Cases(c.Term("j < X.legs + M"))
						c.When(
							"a tap has the label of β's letter at its variable",
							func(d *Argument, tap Fact) {
								offset := d.Have(
									"its offset past the legs numbers a tap",
									"j - X.legs < M",
									ByArith(pastLegs, tap))
								letter := d.Have(
									"β reads a letter of the alphabet of the tap's variable",
									"β(fst(γ(j - X.legs))) ∈ X.alphabet(fst(γ(j - X.legs)))",
									ByIndex(
										offset,
										variables.At(d.TermAs[Nat]("j - X.legs")),
										d.Unfolded(assignment, cone_context.ConeAssignmentsDef)))
								d.Show(
									"whose label is one of the letters",
									Simp(Fwd(pastLegs), Fwd(tap), Fwd(offset), Fwd(placed)),
									BySets(letter))
							})
						c.Otherwise(
							"an index past the taps has the component λk. 0, the one label there",
							func(d *Argument, pastTaps Fact) {
								beyond := d.Have(
									"its offset lies past the taps",
									"¬(j - X.legs < M)",
									ByArith(pastLegs, pastTaps))
								d.Show(
									"λk. 0 is λk. 0",
									Simp(Fwd(pastLegs), Fwd(pastTaps), Fwd(beyond)),
									BySets())
							})
					})
			}))
		chosen := a.Have(
			"so the components are a choice of labels of the lettered tensor on the indices placed at s",
			"(λj:num. "+
				"    COND(cone_rear_placement(X, γ, M, X.site, r, j) = s ∧ j < X.legs + M, "+
				"        COND(j < X.legs, u(j), number_label(β(fst(γ(j - X.legs))))), "+
				"        λk:num. 0)) ∈ "+
				"indexed_functions({j:num | cone_rear_placement(X, γ, M, X.site, r, j) = s}, "+
				"    λi:num. λk:num. 0, "+
				"    cone_lettered(K, X, γ, M).labels)",
			labels.Rw(),
			Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(elsewhere, atS))
		a.Show(
			"whose pack is a label of the placed tensor at s",
			By(chosen, index_placement.SiteGroupLabelPack))
	}),
})}

// PlacedLetteredComponents — the components of a label w at a site s of the placed lettered tensor
// of a context X: at a leg placed at s, a label of the body at any assignment q; at a tap placed at
// s, the label of a letter of the tap's variable. The label w is the pack of a choice Y of labels of
// the lettered tensor on the indices placed at s (index_placement.SiteGroupLabel), whose components
// it reads back (index_placement.LabelPackEval), and the lettered tensor has the body's labels at a
// leg and the letters at a tap (cone_value.ConeLetteredLabels).
var PlacedLetteredComponents = placedLetteredComponentsThm{family.Add(registry.ProofEntry{
	Name: "PlacedLetteredComponents",
	Key:  "prop_d7f0621505bff1a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀δ:(num → prod(num, num → real)). " +
			"∀N:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w q:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"q ∈ cone_assignments(X)",
			"w ∈ " +
				"site_group(field_ring(K), " +
				"    cone_lettered(K, X, δ, N), " +
				"    cone_rear_placement(X, δ, N, X.site, r)).labels(s)",
		},
		Conclusion: "(∀j:num. " +
			"    j < X.legs ∧ X.site(j) = s ⇒ (λk:num. w(num_pair(j, k))) ∈ X.body(q).labels(j)) ∧ " +
			"(∀l:num. " +
			"    l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ " +
			"    (λk:num. w(num_pair(X.legs + l, k))) ∈ " +
			"    {number_label(a):num → num | a:num | a ∈ X.alphabet(fst(δ(l)))})",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		δ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N *Expr[Nat],
		r *Expr[Real],
		s *Arrow[Nat, Real],
		w, q *Arrow[Nat, Nat],
		context, assigned, label Fact,
	) {
		_, chosen := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"w is the pack of a choice Y of the lettered tensor's labels on the indices placed at s",
			"∃Y:(num → num → num). "+
				"    Y ∈ "+
				"    indexed_functions({i:num | cone_rear_placement(X, δ, N, X.site, r, i) = s}, "+
				"        λi:num. λk:num. 0, "+
				"        cone_lettered(K, X, δ, N).labels) ∧ "+
				"    w = label_pack(Y)",
			By(label, index_placement.SiteGroupLabel),
			Named("Y"))
		choice := a.Conjuncts(
			chosen,
			"Y chooses labels on the indices placed at s",
			"and w is its pack")
		components := a.Have(
			"so the components of w are those of Y",
			"∀j:num. (λk:num. w(num_pair(j, k))) = Y(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"a pack reads back its components",
					Funext(),
					By(choice[1], index_placement.LabelPackEval))
			}))
		labels := a.Have(
			"the lettered tensor has the body's labels at a leg and the letters at a tap",
			"cone_lettered(K, X, δ, N).labels = "+
				"(λj:num. "+
				"    COND(j < X.legs, "+
				"        X.body(q).labels(j), "+
				"        COND(j - X.legs < N, "+
				"            {number_label(a):num → num | a:num | a ∈ X.alphabet(fst(δ(j - X.legs)))}, "+
				"            {λk:num. 0})))",
			By(assigned, context, cone_value.ConeLetteredLabels))
		sites := a.TermAs[Fun[Nat, Fun[Nat, Real]]]("X.site")
		a.Show(
			"Y has the body's labels at the legs and the letters at the taps",
			SplitConj(
				Case(
					"a leg placed at s has a label of the body",
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						leg := b.Assume()
						placed := b.Have(
							"the leg j is placed at its site, s",
							"cone_rear_placement(X, δ, N, X.site, r, j) = s",
							By(leg, cone_value.ConeRearPlacementEval.At(X, δ, N, sites, r, j)))
						chosenLabel := b.Have(
							"so Y(j) is a label of the lettered tensor at j",
							"Y(j) ∈ cone_lettered(K, X, δ, N).labels(j)",
							By(placed, choice[0], indexed_functions.IndexedFunctionsCoordinate))
						b.Show(
							"which at a leg is a label of the body",
							labels.Rw(),
							By(components.At(j), chosenLabel, leg))
					})),
				Case(
					"a tap placed at s has the label of a letter of its variable",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						tap := b.Conjuncts(
							b.Assume(),
							"l is a tap",
							"placed at s")
						index := b.TermAs[Nat]("X.legs + l")
						placed := b.Have(
							"the index of the tap is placed at s, past the legs",
							"cone_rear_placement(X, δ, N, X.site, r, X.legs + l) = s ∧ "+
								"¬(X.legs + l < X.legs) ∧ "+
								"X.legs + l - X.legs = l",
							ByArith(tap[0], tap[1], cone_value.ConeRearPlacementEval.At(X, δ, N, sites, r, l)))
						past := b.Conjuncts(
							placed,
							"the index is placed at s",
							"it is past the legs",
							"its offset past the legs is l")
						chosenLabel := b.Have(
							"so Y there is a label of the lettered tensor",
							"Y(X.legs + l) ∈ cone_lettered(K, X, δ, N).labels(X.legs + l)",
							By(past[0], choice[0], indexed_functions.IndexedFunctionsCoordinate))
						b.Show(
							"which at a tap is the label of a letter of its variable",
							labels.Rw(),
							chosenLabel.Simp(Fwd(past[1]), Fwd(past[2]), Fwd(tap[0])),
							By(components.At(index), chosenLabel))
					}))))
	}),
})}

// ReindexChosenAgrees — at a tap m of D placed at s, the assignment of D chosen for a label w of C's
// placed lettered tensor (ReindexChosenAssignment) agrees with any assignment ξ of D that σ carries to
// the letters w reads at C's taps placed at s. The taps of C with the point of m are placed at s,
// where σ of either assignment has the letter of w's component, so σ of the two agree at their
// variables; the two listings read the same variables at one point, so the two assignments agree at
// the variable of m.
var ReindexChosenAgrees = reindexChosenAgreesThm{family.Add(registry.ProofEntry{
	Name: "ReindexChosenAgrees",
	Key:  "prop_5d50ae3c3b8d0600",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀σ:((num → num) → num → num). " +
			"∀δ γ:(num → prod(num, num → real)). " +
			"∀N M:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w ξ:(num → num). " +
			"∀m:num.",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_triangular(C, D, σ)",
			"&0 < r",
			"∀l:num. l < N ⇒ fst(δ(l)) < C.arity",
			"injective_on({l:num | l < N}, δ)",
			"«matchedListings»",
			"w ∈ «placedC».labels(s)",
			"ξ ∈ cone_assignments(D)",
			"∀l:num. " +
				"    l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ " +
				"    number_label(σ(ξ, fst(δ(l)))) = λk:num. w(num_pair(C.legs + l, k))",
			"m < M",
			"(λk:num. r * snd(γ(m), k)) = s",
		},
		Conclusion: "«chosen»(s, w, fst(γ(m))) = ξ(fst(γ(m)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C, D *Expr[ConeContext[A]],
		σ *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		δ, γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		N, M *Expr[Nat],
		r *Expr[Real],
		s *Arrow[Nat, Real],
		w, ξ *Arrow[Nat, Nat],
		m *Expr[Nat],
		context, triangular, positive, variablesC, oneToOneC, letters, label, assignment, reads, tap, placed Fact,
	) {
		chosenFacts := a.Have(
			"the assignment chosen for w is one of D that σ carries to the letters w reads at C's taps",
			"«chosen»(s, w) ∈ cone_assignments(D) ∧ "+
				"(∀l:num. "+
				"    l < N ∧ (λk:num. r * snd(δ(l), k)) = s ⇒ "+
				"    number_label(σ(«chosen»(s, w), fst(δ(l)))) = λk:num. w(num_pair(C.legs + l, k)))",
			By(
				variablesC,
				oneToOneC,
				positive,
				label,
				context,
				triangular,
				At(ReindexChosenAssignment, K, ν, C, D, σ, δ, N, r, s, w)))
		chosen := a.Conjuncts(
			chosenFacts,
			"the chosen assignment is one of D",
			"σ carries it to the letters w reads")
		agree := a.Have(
			"σ of the two assignments agree at the variables of C's taps with the point of m",
			"∀l:num. l < N ∧ snd(δ(l)) = snd(γ(m)) ⇒ σ(«chosen»(s, w), fst(δ(l))) = σ(ξ, fst(δ(l)))",
			Derive(func(b *Argument) {
				l := b.FixAs[Nat]("l")
				sharing := b.Conjuncts(
					b.Assume(),
					"l is a tap of C",
					"with the point of m")
				tapC := b.Have(
					"so the tap l of C is placed at s",
					"(λk:num. r * snd(δ(l), k)) = s ∧ l < N",
					sharing[1].Rw(),
					By(sharing[0], placed))
				labelsAgree := b.Have(
					"where σ of each has the letter of w's component",
					"number_label(σ(«chosen»(s, w), fst(δ(l)))) = number_label(σ(ξ, fst(δ(l))))",
					By(reads.At(l), chosen[1].At(l), tapC))
				b.Show(
					"so the letters agree",
					By(labelsAgree, site_tensor.NumberLabelDef))
			}))
		a.Show(
			"the listings read the same variables at the point of m, so the two assignments agree at m's",
			By(
				letters.At(
					a.TermAs[Fun[Nat, Real]]("snd(γ(m))"),
					a.TermAs[Fun[Nat, Nat]]("«chosen»(s, w)"),
					ξ),
				agree,
				tap,
				assignment,
				chosen[0]))
	}),
})}

// PlacedLettersRead — a label w at a site s of the placed lettered tensor of a context X is read by an
// assignment ξ at the taps placed at s: the component of w at each such tap is the label of a letter
// of its variable (PlacedLetteredComponents), and two taps placed at s with one variable have one
// pair, the radius r being positive, so they are one tap (γ lists each pair once); the letters are
// then read by one assignment (ConeLettersRead).
var PlacedLettersRead = placedLettersReadThm{family.Add(registry.ProofEntry{
	Name: "PlacedLettersRead",
	Key:  "prop_aa08ac6cb2c53061",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X:cone_context(A). " +
			"∀γ:(num → prod(num, num → real)). " +
			"∀M:num. " +
			"∀r:real. " +
			"∀s:(num → real). " +
			"∀w:(num → num).",
		Hypotheses: []string{
			"cone_context_on(K, ν, X)",
			"&0 < r",
			"∀l:num. l < M ⇒ fst(γ(l)) < X.arity",
			"injective_on({l:num | l < M}, γ)",
			"w ∈ " +
				"site_group(field_ring(K), " +
				"    cone_lettered(K, X, γ, M), " +
				"    cone_rear_placement(X, γ, M, X.site, r)).labels(s)",
		},
		Conclusion: "∃ξ:(num → num). " +
			"    ξ ∈ cone_assignments(X) ∧ " +
			"    (∀l:num. " +
			"        l < M ∧ (λk:num. r * snd(γ(l), k)) = s ⇒ " +
			"        number_label(ξ(fst(γ(l)))) = λk:num. w(num_pair(X.legs + l, k)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X *Expr[ConeContext[A]],
		γ *Arrow[Nat, Prod[Nat, Fun[Nat, Real]]],
		M *Expr[Nat],
		r *Expr[Real],
		s *Arrow[Nat, Real],
		w *Arrow[Nat, Nat],
		context, positive, variables, oneToOne, label Fact,
	) {
		q, assigned := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment q, the context having one",
			"∃q:(num → num). q ∈ cone_assignments(X)",
			BySets(cone_context.ConeAssignmentsFinite.Read(context)),
			Named("q"))
		letters := a.Have(
			"the component of w at a tap placed at s is the label of a letter of its variable",
			Statement{
				Binders: "∀l:num.",
				Hypotheses: []string{
					"l < M",
					"(λk:num. r * snd(γ(l), k)) = s",
				},
				Conclusion: "(λk:num. w(num_pair(X.legs + l, k))) ∈ " +
					"{number_label(a):num → num | a:num | a ∈ X.alphabet(fst(γ(l)))}",
			},
			By(assigned, label, context, At(PlacedLetteredComponents, K, ν, X, γ, M, r, s, w, q)))
		oneTap := a.Have(
			"two taps placed at s with one variable are one tap",
			Statement{
				Binders: "∀l m:num.",
				Hypotheses: []string{
					"l < M",
					"m < M",
					"(λk:num. r * snd(γ(l), k)) = s",
					"(λk:num. r * snd(γ(m), k)) = s",
					"fst(γ(l)) = fst(γ(m))",
				},
				Conclusion: "l = m",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				b.FixAs[Nat]("m")
				taps := b.Conjuncts(
					b.Assume(),
					"l is a tap",
					"m is a tap",
					"l is placed at s",
					"m is placed at s",
					"and the two have one variable")
				samePoint := b.Have(
					"the two pairs have one point, r being positive",
					"snd(γ(l)) = snd(γ(m))",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("k")
						scaled := c.Have(
							"r times the two points is s",
							"r * snd(γ(l), k) = r * snd(γ(m), k)",
							By(Normalized, taps[2], taps[3]))
						c.Show(
							"so the coordinates agree",
							ByArith(scaled, positive))
					}))
				samePair := b.Have(
					"so the two taps have one pair",
					"γ(l) = γ(m)",
					By(samePoint, taps[4], pairs.PairEta))
				b.Show(
					"which γ lists once",
					BySets(samePair, taps[0], taps[1], b.Unfolded(oneToOne, functions.InjectiveOnDef)))
			}))
		a.Show(
			"one assignment reads the letters",
			By(
				cone_context.ConeAlphabets.Read(context),
				oneTap,
				variables,
				letters,
				At(
					ConeLettersRead,
					X,
					a.TermAs[Fun[Nat, Nat]]("λl:num. fst(γ(l))"),
					M,
					a.TermAs[Set[Nat]]("λl:num. (λk:num. r * snd(γ(l), k)) = s"),
					a.TermAs[Op[Nat]]("λl:num. λk:num. w(num_pair(X.legs + l, k))"))))
	}),
})}
