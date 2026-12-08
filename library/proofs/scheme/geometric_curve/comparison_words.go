// comparison_words.go — the words of slots that compare two lists of closed
// points: two words every labeling carries to the lists q bⁿ d and
// p (qᵍ)ⁿ qᵍ, a question about words of closed points turned into one about
// labelings of the slots, and the values the base point and a word prescribe
// to a labeling.

package geometric_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// A closed point is a pair of chart ideals; the words of slots, the words of
// points, and the labelings that carry the one to the other.
type (
	comparisonPoint     = Prod[Set[A], Set[A]]
	comparisonPointWord = list.List[comparisonPoint]
	comparisonLabelWord = list.List[Nat]
	comparisonLabeling  = Fun[Nat, comparisonPoint]
)

// comparisonWordLabels — two words u and v of labels below 2 + 2g, of
// length 1 + g + gn, read under every labeling Γ as the lists of points
// q bⁿ d and p (qᵍ)ⁿ qᵍ, where Γ names p at 0, q at 1, the entries of
// b at 2, …, g + 1 and those of d at g + 2, …, 2g + 1. One pair of
// label words serves every choice of the points and of b and d; the blocks
// are list.ConsecutiveList's, and the repetitions list.RepeatedConcatenation's.
var comparisonWordLabels = comparisonWordLabelsThm{family.Add(registry.ProofEntry{
	Name: "comparisonWordLabels",
	Key:  "prop_489b76e4b39923f5",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "alphabet", Text: "{b:num | b < 2 + g + g}"},
			{Name: "moving", Text: "λi:num. 2 + i"},
			{Name: "fixed", Text: "λi:num. 2 + g + i"},
			{Name: "repN", Text: "λw:list(num). λm:num. " +
				"    monoid_pow⟨A:list(num)⟩(list_append⟨A:num⟩, nil⟨A:num⟩, w, m)"},
			{Name: "repA", Text: "λw:list(prod(set(A), set(A))). λm:num. " +
				"    monoid_pow⟨A:list(prod(set(A), set(A)))⟩(list_append⟨A:prod(set(A), set(A))⟩, " +
				"        nil⟨A:prod(set(A), set(A))⟩, " +
				"        w, " +
				"        m)"},
			{Name: "qLabels", Text: "«repN»(cons(1, nil⟨A:num⟩), g)"},
			{Name: "qPoints", Text: "λq:prod(set(A), set(A)). «repA»(cons(q, nil⟨A:prod(set(A), set(A))⟩), g)"},
			{Name: "rightTags", Text: "cons(0, list_append(«repN»(«qLabels», n), «qLabels»))"},
			{Name: "leftPoints", Text: "λq:prod(set(A), set(A)). " +
				"λb:list(prod(set(A), set(A))). " +
				"λd:list(prod(set(A), set(A))). " +
				"    cons(q, list_append(«repA»(b, n), d))"},
			{Name: "rightPoints", Text: "λp:prod(set(A), set(A)). λq:prod(set(A), set(A)). " +
				"    cons(p, list_append(«repA»(«qPoints»(q), n), «qPoints»(q)))"},
		},
		Binders: "∀g n:num.",
		Conclusion: "∃u v:list(num). " +
			"    (∀z:num. list_member(z, u) ∨ list_member(z, v) ⇒ z ∈ «alphabet») ∧ " +
			"    list_length(u) = suc(g + g * n) ∧ " +
			"    list_length(v) = suc(g + g * n) ∧ " +
			"    (∀Γ:(num → prod(set(A), set(A))). " +
			"    ∀p q:prod(set(A), set(A)). " +
			"    ∀b d:list(prod(set(A), set(A))). " +
			"        Γ(0) = p ∧ " +
			"        Γ(1) = q ∧ " +
			"        list_length(b) = g ∧ " +
			"        list_length(d) = g ∧ " +
			"        (∀i:num. i < g ⇒ Γ(«moving»(i)) = list_nth(b, i) ∧ Γ(«fixed»(i)) = list_nth(d, i)) ⇒ " +
			"        list_map(Γ, u) = «leftPoints»(q, b, d) ∧ list_map(Γ, v) = «rightPoints»(p, q))",
	}, func(a *Argument, g, n *Expr[Nat]) {
		U, du := a.ObtainAs[comparisonLabelWord](
			"take the consecutive moving-point labels",
			"∃u:list(num). "+
				"    list_length(u) = g ∧ "+
				"    (∀i:num. i < g ⇒ list_nth(u, i) = 2 + i) ∧ "+
				"    (∀z:num. list_member(z, u) ⇒ 2 ≤ z ∧ z < 2 + g) ∧ "+
				"    (∀Γ:(num → prod(set(A), set(A))). ∀w:list(prod(set(A), set(A))). "+
				"        list_length(w) = g ∧ (∀i:num. i < g ⇒ Γ(2 + i) = list_nth(w, i)) ⇒ list_map(Γ, u) = w)",
			By(At(list.ConsecutiveList, a.TermAs[Nat]("2"), g)),
			Named("u"))
		D, dd := a.ObtainAs[comparisonLabelWord](
			"take the consecutive labels of the second word",
			"∃d₀:list(num). "+
				"    list_length(d₀) = g ∧ "+
				"    (∀i:num. i < g ⇒ list_nth(d₀, i) = 2 + g + i) ∧ "+
				"    (∀z:num. list_member(z, d₀) ⇒ 2 + g ≤ z ∧ z < 2 + g + g) ∧ "+
				"    (∀Γ:(num → prod(set(A), set(A))). ∀w:list(prod(set(A), set(A))). "+
				"        list_length(w) = g ∧ (∀i:num. i < g ⇒ Γ(2 + g + i) = list_nth(w, i)) ⇒ "+
				"        list_map(Γ, d₀) = w)",
			By(At(list.ConsecutiveList, a.TermAs[Nat]("2 + g"), g)),
			Named("d₀"))
		up := a.Conjuncts(
			du,
			"the moving word has length g",
			"its entries are the moving labels",
			"its labels are in the moving interval",
			"it represents any word of length g read from label 2")
		dp := a.Conjuncts(
			dd,
			"the fixed word has length g",
			"its entries are the fixed labels",
			"its labels are in the fixed interval",
			"it represents any word of length g read from label g + 2")
		leftWord := a.TermAs[comparisonLabelWord]("cons(1, list_append(«repN»(u, n), d₀))")
		rightWord := a.TermAs[comparisonLabelWord]("«rightTags»")
		qWord := a.TermAs[comparisonLabelWord]("«qLabels»")
		oneWord := a.TermAs[comparisonLabelWord]("cons(1, nil⟨A:num⟩)")
		id := a.TermAs[Fun[Nat, Nat]]("λx:num. x")
		repeatedMoving := a.Have(
			"the repeated moving word has the expected length and introduces no new labels",
			"list_length(«repN»(u, n)) = g * n ∧ (∀z:num. list_member(z, «repN»(u, n)) ⇒ list_member(z, u))",
			By(up[0], At(list.RepeatedConcatenation, id, U, n)))
		one := a.Have(
			"the one-letter word of label one has length one and no other label",
			"list_length(cons(1, nil⟨A:num⟩)) = 1 ∧ (∀z:num. list_member(z, cons(1, nil⟨A:num⟩)) ⇒ z = 1)",
			Simp(Fwd(list.ListLengthDef.Inst[Nat]()), Fwd(list.ListMemberDef.Inst[Nat]())),
			ByArith())
		qCopies := a.Have(
			"g copies of it have length g and use only its label",
			"list_length(«qLabels») = g ∧ (∀z:num. list_member(z, «qLabels») ⇒ z = 1)",
			ByArith(one, At(list.RepeatedConcatenation, id, oneWord, g)))
		repeatedQ := a.Have(
			"repeating the g copies n times uses only label one",
			"list_length(«repN»(«qLabels», n)) = g * n ∧ "+
				"(∀z:num. list_member(z, «repN»(«qLabels», n)) ⇒ z = 1)",
			By(qCopies, At(list.RepeatedConcatenation, id, qWord, n)))
		lengths := a.Have(
			"the two comparison words have the same length",
			"list_length(cons(1, list_append(«repN»(u, n), d₀))) = suc(g + g * n) ∧ "+
				"list_length(«rightTags») = suc(g + g * n)",
			Simp(Fwd(list.ListLengthDef.Inst[Nat]()), Fwd(list.LengthAppend.Inst[Nat]())),
			ByArith(repeatedMoving, dp[0], qCopies, repeatedQ))
		used := a.Have(
			"all letters on either side belong to the common alphabet",
			Statement{
				Binders: "∀z:num.",
				Hypotheses: []string{
					"list_member(z, cons(1, list_append(«repN»(u, n), d₀))) ∨ list_member(z, «rightTags»)",
				},
				Conclusion: "z ∈ «alphabet»",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Nat]("z")
				mem := b.Assume()
				split := b.Have(
					"each list position is a distinguished tag or belongs to one of the two blocks",
					"z = 0 ∨ z = 1 ∨ list_member(z, u) ∨ list_member(z, d₀)",
					By(
						mem,
						repeatedMoving,
						qCopies,
						repeatedQ,
						list.ListMemberDef.Inst[Nat](),
						list.MemberAppend.At(z, b.TermAs[comparisonLabelWord]("«repN»(u, n)"), D),
						list.MemberAppend.At(z, b.TermAs[comparisonLabelWord]("«repN»(«qLabels», n)"), qWord)))
				lt := b.Have(
					"each of those alternatives lies below the common cutoff",
					"z < 2 + g + g",
					ByArith(split, up[2].At(z), dp[2].At(z)))
				b.Show(
					"the cutoff defines the alphabet",
					BySets(lt))
			}))
		mapping := a.Have(
			"a point assignment sends the two words to the required comparison lists",
			Statement{
				Binders: "∀Γ:(num → prod(set(A), set(A))). " +
					"∀p q:prod(set(A), set(A)). " +
					"∀b d:list(prod(set(A), set(A))).",
				Hypotheses: []string{
					"Γ(0) = p",
					"Γ(1) = q",
					"list_length(b) = g",
					"list_length(d) = g",
					"∀i:num. i < g ⇒ Γ(«moving»(i)) = list_nth(b, i) ∧ Γ(«fixed»(i)) = list_nth(d, i)",
				},
				Conclusion: "list_map(Γ, cons(1, list_append(«repN»(u, n), d₀))) = «leftPoints»(q, b, d) ∧ " +
					"list_map(Γ, «rightTags») = «rightPoints»(p, q)",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[comparisonLabeling]("Γ")
				c.FixAs[comparisonPoint]("p")
				c.FixAs[comparisonPoint]("q")
				b := c.FixAs[comparisonPointWord]("b")
				d := c.FixAs[comparisonPointWord]("d")
				given := c.Assume()
				input := c.Conjuncts(
					given,
					"label zero names p",
					"label one names q",
					"the unknown word has length g",
					"the fixed word has length g",
					"both sets of labels read the required entries")
				mov := c.Have(
					"each moving position reads its desired entry",
					"∀i:num. i < g ⇒ Γ(2 + i) = list_nth(b, i)",
					c.ForEach(func(i *Expr[Nat]) Action { return By(input[4].At(i)) }))
				fix := c.Have(
					"each fixed position reads its desired entry",
					"∀i:num. i < g ⇒ Γ(2 + g + i) = list_nth(d, i)",
					c.ForEach(func(i *Expr[Nat]) Action { return By(input[4].At(i)) }))
				words := c.Have(
					"the two label words map onto b and d",
					"list_map(Γ, u) = b ∧ list_map(Γ, d₀) = d",
					By(mov, fix, input[2], input[3], up[3].At(gamma, b), dp[3].At(gamma, d)))
				base := c.Have(
					"the one-letter word of label one maps to q",
					"list_map(Γ, cons(1, nil⟨A:num⟩)) = cons(q, nil⟨A:prod(set(A), set(A))⟩)",
					Simp(Fwd(list.ListMapDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[comparisonPoint]()))),
					By(Normalized, input[1]))
				qCopiesMapped := c.Have(
					"its g copies map to q repeated g times",
					"list_map(Γ, «qLabels») = «qPoints»(q)",
					By(base, At(list.RepeatedConcatenation, gamma, oneWord, g)))
				reps := c.Have(
					"the two repeated words map to the corresponding repeated point words",
					"list_map(Γ, «repN»(u, n)) = «repA»(b, n) ∧ "+
						"list_map(Γ, «repN»(«qLabels», n)) = «repA»(«qPoints»(q), n)",
					By(
						words,
						qCopiesMapped,
						At(list.RepeatedConcatenation, gamma, U, n),
						At(list.RepeatedConcatenation, gamma, qWord, n)))
				c.Show(
					"map across each concatenation and its distinguished first letter",
					Simp(
						Fwd(list.ListMapDef.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[comparisonPoint]())),
						Fwd(list.MapAppend.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[comparisonPoint]()))),
					By(input[0], input[1], words, qCopiesMapped, reps))
			}))
		a.Take(leftWord)
		a.Take(rightWord)
		a.Show(
			"the fixed labels work for every point assignment",
			By(used, lengths, mapping))
	}),
})}

// ComparisonWordWitnesses — for the base point Q and a word d of g closed
// points, one pair of words u, v of slots turns a question about words of
// closed points into one about labelings: for every closed point P and every
// test T, some word w of g closed points passes T on Q wⁿ d and P (Q^g)ⁿ Q^g
// exactly when some labeling of the slots by closed points, naming P, Q and
// d (a labeling of «labels»), passes T on the images of u and v. The words
// are those of comparisonWordLabels; a word w gives the labeling
// list.ConcatenationLookup reads off P, Q, w and d, and a labeling gives back
// the word it puts at the slots 2, …, g + 1 (list.TabulatedList).
var ComparisonWordWitnesses = comparisonWordWitnessesThm{family.Add(registry.ProofEntry{
	Name: "ComparisonWordWitnesses",
	Key:  "prop_1dacf818ae3a5f7a",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "rep", Text: "λw:list(prod(set(A), set(A))). λm:num. " +
				"    monoid_pow(list_append, nil⟨A:prod(set(A), set(A))⟩, w, m)"},
			{Name: "baseCopies", Text: "«rep»(cons(Q, nil⟨A:prod(set(A), set(A))⟩), «geometricGenus»)"},
			{Name: "left", Text: "λw:list(prod(set(A), set(A))). λd:list(prod(set(A), set(A))). " +
				"    cons(Q, list_append(«rep»(w, n), d))"},
			{Name: "right", Text: "λP:prod(set(A), set(A)). " +
				"    cons(P, list_append(«rep»(«baseCopies», n), «baseCopies»))"},
		},
		Binders: "∀X:curve_model(A). ∀n:num. ∀Q:prod(set(A), set(A)). ∀d:list(prod(set(A), set(A))).",
		Hypotheses: []string{
			"Q ∈ «geometricClosedPoints»",
			"«word»(d)",
		},
		Conclusion: "∃u v:list(num). " +
			"    (∀z:num. list_member(z, u) ∨ list_member(z, v) ⇒ z ∈ «slots») ∧ " +
			"    list_length(u) = suc(«geometricGenus» + «geometricGenus» * n) ∧ " +
			"    list_length(v) = suc(«geometricGenus» + «geometricGenus» * n) ∧ " +
			"    (∀P:prod(set(A), set(A)). " +
			"    ∀T:(list(prod(set(A), set(A))) → list(prod(set(A), set(A))) → bool). " +
			"        P ∈ «geometricClosedPoints» ⇒ " +
			"        ((∃w:list(prod(set(A), set(A))). «word»(w) ∧ T(«left»(w, d), «right»(P))) ⇔ " +
			"            ∃Γ:(num → prod(set(A), set(A))). " +
			"                «labels»(P, d, Γ) ∧ T(list_map(Γ, u), list_map(Γ, v))))",
	}, func(
		a *Argument,
		X *Expr[smooth_curve.CurveModel[A]],
		n *Expr[Nat],
		Q *Expr[comparisonPoint],
		qOK Fact,
		d *Expr[comparisonPointWord],
		dOK Fact,
	) {
		g := a.TermAs[Nat]("«geometricGenus»")
		u, v, data := a.Obtain2As[comparisonLabelWord, comparisonLabelWord](
			"choose the two fixed label words",
			"∃u v:list(num). "+
				"    (∀z:num. list_member(z, u) ∨ list_member(z, v) ⇒ z ∈ «slots») ∧ "+
				"    list_length(u) = suc(«geometricGenus» + «geometricGenus» * n) ∧ "+
				"    list_length(v) = suc(«geometricGenus» + «geometricGenus» * n) ∧ "+
				"    (∀Γ:(num → prod(set(A), set(A))). "+
				"    ∀P R:prod(set(A), set(A)). "+
				"    ∀w e:list(prod(set(A), set(A))). "+
				"        Γ(0) = P ∧ "+
				"        Γ(1) = R ∧ "+
				"        list_length(w) = «geometricGenus» ∧ "+
				"        list_length(e) = «geometricGenus» ∧ "+
				"        (∀i:num. "+
				"            i < «geometricGenus» ⇒ "+
				"            Γ(2 + i) = list_nth(w, i) ∧ Γ(2 + «geometricGenus» + i) = list_nth(e, i)) ⇒ "+
				"        list_map(Γ, u) = cons(R, list_append(«rep»(w, n), e)) ∧ "+
				"        list_map(Γ, v) = "+
				"        cons(P, "+
				"            list_append( "+
				"                «rep»(«rep»(cons(R, nil⟨A:prod(set(A), set(A))⟩), «geometricGenus»), n), "+
				"                «rep»(cons(R, nil⟨A:prod(set(A), set(A))⟩), «geometricGenus»))))",
			By(comparisonWordLabels.At[A](g, n)),
			Named("u", "v"))
		parts := a.Conjuncts(
			data,
			"the two words use only slots",
			"the first word has the comparison length",
			"the second has that length",
			"labeling the words yields the point lists")
		specialized := a.Have(
			"specialize the comparison words to the fixed data",
			Statement{
				Binders: "∀Γ:(num → prod(set(A), set(A))). " +
					"∀P:prod(set(A), set(A)). " +
					"∀w:list(prod(set(A), set(A))).",
				Hypotheses: []string{
					"Γ(0) = P",
					"Γ(1) = Q",
					"list_length(w) = «geometricGenus»",
					"∀i:num. " +
						"    i < «geometricGenus» ⇒ " +
						"    Γ(2 + i) = list_nth(w, i) ∧ Γ(2 + «geometricGenus» + i) = list_nth(d, i)",
				},
				Conclusion: "list_map(Γ, u) = «left»(w, d) ∧ list_map(Γ, v) = «right»(P)",
			},
			Derive(func(b *Argument) {
				gamma := b.FixAs[comparisonLabeling]("Γ")
				P := b.FixAs[comparisonPoint]("P")
				w := b.FixAs[comparisonPointWord]("w")
				given := b.Assume()
				b.Show(
					"read the comparison at the point labeling",
					By(given, dOK, parts[3].At(gamma, P, Q, w, d)))
			}))
		equiv := a.Have(
			"a word and the labels after the first two give the same witnesses",
			Statement{
				Binders: "∀P:prod(set(A), set(A)). " +
					"∀T:(list(prod(set(A), set(A))) → list(prod(set(A), set(A))) → bool).",
				Hypotheses: []string{
					"P ∈ «geometricClosedPoints»",
				},
				Conclusion: "(∃w:list(prod(set(A), set(A))). «word»(w) ∧ T(«left»(w, d), «right»(P))) ⇔ " +
					"∃Γ:(num → prod(set(A), set(A))). «labels»(P, d, Γ) ∧ T(list_map(Γ, u), list_map(Γ, v))",
			},
			Derive(func(b *Argument) {
				P := b.FixAs[comparisonPoint]("P")
				b.FixAs[Fun[comparisonPointWord, Fun[comparisonPointWord, Bool]]]("T")
				pOK := b.Assume()
				b.Iff()
				b.Forward(
					"label the two words by the given word",
					func(e *Argument, exists Fact) {
						w, valid := e.UnpackAs[comparisonPointWord](exists, "w")
						gamma, values := e.ObtainAs[comparisonLabeling](
							"assign the two points and both words",
							"∃Γ:(num → prod(set(A), set(A))). "+
								"    Γ(0) = P ∧ "+
								"    Γ(1) = Q ∧ "+
								"    (∀i:num. "+
								"        i < «geometricGenus» ⇒ "+
								"        Γ(2 + i) = list_nth(w, i) ∧ Γ(2 + «geometricGenus» + i) = list_nth(d, i)) ∧ "+
								"    (∀z:num. Γ(z) = P ∨ Γ(z) = Q ∨ list_member(Γ(z), w) ∨ list_member(Γ(z), d))",
							By(dOK, valid, list.ConcatenationLookup.At(g, P, Q, w, d)),
							Named("Γ"))
						inside := e.Have(
							"each assigned point is a closed point",
							"∀i:num. i ∈ «slots» ⇒ Γ(i) ∈ «geometricClosedPoints»",
							Derive(func(c *Argument) {
								c.FixAs[Nat]("i")
								c.Assume()
								cases := c.Have(
									"the point comes from w, from d, or is P or Q",
									"Γ(i) = P ∨ Γ(i) = Q ∨ list_member(Γ(i), w) ∨ list_member(Γ(i), d)",
									By(values))
								c.Show(
									"all four sources are closed points",
									By(cases, valid, dOK, pOK, qOK))
							}))
						maps := e.Have(
							"mapping either word gives the corresponding side",
							"list_map(Γ, u) = «left»(w, d) ∧ list_map(Γ, v) = «right»(P)",
							By(valid, values, specialized.At(gamma, P, w)))
						e.Take(gamma)
						e.Show(
							"the labeled comparison passes the test",
							By(valid, values, inside, maps))
					})
				b.Backward(
					"recover a word from the labels after the first two",
					func(e *Argument, exists Fact) {
						gamma, valid := e.UnpackAs[comparisonLabeling](exists, "Γ")
						w, entries := e.ObtainAs[comparisonPointWord](
							"tabulate the points at the moving labels",
							"∃w:list(prod(set(A), set(A))). "+
								"    list_length(w) = «geometricGenus» ∧ "+
								"    (∀i:num. i < «geometricGenus» ⇒ list_nth(w, i) = Γ(2 + i))",
							By(list.TabulatedList.At(e.TermAs[comparisonLabeling]("λi:num. Γ(2 + i)"), g)),
							Named("w"))
						good := e.Have(
							"every entry of the tabulated word is a closed point",
							"«word»(w)",
							Derive(func(c *Argument) {
								closed := c.Have(
									"read word membership at a position in the moving block",
									"∀y:prod(set(A), set(A)). list_member(y, w) ⇒ y ∈ «geometricClosedPoints»",
									Derive(func(f *Argument) {
										elt := f.FixAs[comparisonPoint]("y")
										mem := f.Assume()
										_, ix := f.ObtainAs[Nat](
											"choose its occurrence in the moving word",
											"∃i:num. i < «geometricGenus» ∧ list_nth(w, i) = y",
											By(mem, entries, list.MemberNth.At(elt, w)),
											Named("i"))
										bound := f.Have(
											"the corresponding moving label is below 2 + 2g",
											"2 + i < 2 + «geometricGenus» + «geometricGenus»",
											ByArith(ix))
										inside := f.Have(
											"the moving label is a slot",
											"2 + i ∈ «slots»",
											BySets(bound))
										point := f.Have(
											"the label names a closed point",
											"Γ(2 + i) ∈ «geometricClosedPoints»",
											By(valid, inside))
										f.Show(
											"its tabulated entry is the chosen element",
											By(point, ix, entries))
									}))
								c.Show(
									"the word has the prescribed length and entries",
									By(entries, closed))
							}))
						fits := e.Have(
							"the moving and fixed words agree with every assigned entry",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < «geometricGenus»"},
								Conclusion: "Γ(2 + i) = list_nth(w, i) ∧ Γ(2 + «geometricGenus» + i) = list_nth(d, i)",
							},
							By(valid, entries))
						maps := e.Have(
							"both labeled words now read the point comparison",
							"list_map(Γ, u) = «left»(w, d) ∧ list_map(Γ, v) = «right»(P)",
							By(valid, entries, fits, specialized.At(gamma, P, w)))
						e.Take(w)
						e.Show(
							"the recovered word satisfies the original comparison",
							By(valid, good, maps))
					})
			}))
		a.Take(u)
		a.Take(v)
		a.Show(
			"use the same two words for every closed point P at label 0 and every test",
			By(parts[0], parts[1], parts[2], equiv))
	}),
})}

// ComparisonWordFixedLabels — the base point Q and a word d of g closed points
// prescribe the values of a labeling on the finite set «fixedSlots» of slots
// — Q at 1, the entries of d at the last g — and a labeling of «labels» is
// exactly one that agrees there with one fixed assignment F, takes closed
// points at the slots, and names its point at slot 0, which is left free: a
// predicate P₀ the point satisfies may be asked of slot 0 at no cost. F is
// the labeling list.ConcatenationLookup reads off Q, Q, d and d.
var ComparisonWordFixedLabels = comparisonWordFixedLabelsThm{family.Add(registry.ProofEntry{
	Name: "ComparisonWordFixedLabels",
	Key:  "prop_1b2cbd77a7f5ab94",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "fixedSlots", Text: "{z:num | " +
				"    z = 1 ∨ (2 + «geometricGenus» ≤ z ∧ z < 2 + «geometricGenus» + «geometricGenus»)}"},
			{Name: "domain", Text: "λF:(num → prod(set(A), set(A))). " +
				"λP₀:(prod(set(A), set(A)) → bool). " +
				"λγ:(num → prod(set(A), set(A))). " +
				"∀z:num. " +
				"    z ∈ «slots» ⇒ " +
				"    γ(z) ∈ «geometricClosedPoints» ∧ (z ∈ «fixedSlots» ⇒ γ(z) = F(z)) ∧ (z = 0 ⇒ P₀(γ(z)))"},
		},
		Binders: "∀X:curve_model(A). ∀Q:prod(set(A), set(A)). ∀d:list(prod(set(A), set(A))).",
		Hypotheses: []string{
			"Q ∈ «geometricClosedPoints»",
			"«word»(d)",
		},
		Conclusion: "finite(«fixedSlots») ∧ " +
			"«fixedSlots» ⊆ «slots» ∧ " +
			"0 ∈ «slots» ∧ " +
			"0 ∉ «fixedSlots» ∧ " +
			"∃F:(num → prod(set(A), set(A))). " +
			"    (∀z:num. z ∈ «fixedSlots» ⇒ F(z) ∈ «geometricClosedPoints») ∧ " +
			"    (∀P:prod(set(A), set(A)). " +
			"    ∀P₀:(prod(set(A), set(A)) → bool). " +
			"    ∀γ:(num → prod(set(A), set(A))). " +
			"        P₀(P) ⇒ («labels»(P, d, γ) ⇔ «domain»(F, P₀, γ) ∧ γ(0) = P))",
	}, func(
		a *Argument,
		X *Expr[smooth_curve.CurveModel[A]],
		Q *Expr[comparisonPoint],
		qIn Fact,
		d *Expr[comparisonPointWord],
		word Fact,
	) {
		g := a.TermAs[Nat]("«geometricGenus»")
		I := a.TermAs[Set[Nat]]("«slots»")
		J := a.TermAs[Set[Nat]]("«fixedSlots»")
		lengthEntries := a.Conjuncts(
			word,
			"d has g entries",
			"they are closed points")
		length, entries := lengthEntries[0], lengthEntries[1]
		bounds := a.Have(
			"the fixed slots lie below 2 + 2g",
			Statement{
				Binders: "∀z:num.",
				Hypotheses: []string{
					"z = 1 ∨ (2 + «geometricGenus» ≤ z ∧ z < 2 + «geometricGenus» + «geometricGenus»)",
				},
				Conclusion: "z < 2 + «geometricGenus» + «geometricGenus»",
			},
			ByArith())
		subset := a.Have(
			"all fixed slots are slots",
			"«fixedSlots» ⊆ «slots»",
			BySets(bounds))
		finiteJ := a.Have(
			"there are finitely many fixed slots",
			"finite(«fixedSlots»)",
			By(
				subset,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("2 + «geometricGenus» + «geometricGenus»")),
				finite_set.FiniteSubset.At(J, I)))
		zero := a.Have(
			"zero is a slot and not a fixed one",
			"0 ∈ «slots» ∧ 0 ∉ «fixedSlots»",
			Derive(func(b *Argument) {
				labelWord := b.Have(
					"zero is before both fixed parts",
					"0 < 2 + «geometricGenus» + «geometricGenus» ∧ 0 ≠ 1 ∧ ¬(2 + «geometricGenus» ≤ 0)",
					ByArith())
				b.Show(
					"read the two index sets",
					BySets(labelWord))
			}))
		F, data := a.ObtainAs[comparisonLabeling](
			"assign fixed entries using the given word in both blocks",
			"∃F:(num → prod(set(A), set(A))). "+
				"    F(0) = Q ∧ "+
				"    F(1) = Q ∧ "+
				"    (∀i:num. "+
				"        i < «geometricGenus» ⇒ "+
				"        F(2 + i) = list_nth(d, i) ∧ F(2 + «geometricGenus» + i) = list_nth(d, i)) ∧ "+
				"    (∀z:num. F(z) = Q ∨ F(z) = Q ∨ list_member(F(z), d) ∨ list_member(F(z), d))",
			By(length, list.ConcatenationLookup.At(g, Q, Q, d, d)),
			Named("F"))
		fixedClosed := a.Have(
			"the fixed values are closed points",
			"∀z:num. z ∈ «fixedSlots» ⇒ F(z) ∈ «geometricClosedPoints»",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("z")
				b.Assume()
				v := b.Have(
					"the value is Q or an entry of d",
					"F(z) = Q ∨ list_member(F(z), d)",
					By(data))
				b.Show(
					"either value is a closed point",
					By(qIn, v, entries.At(b.TermAs[comparisonPoint]("F(z)"))))
			}))
		one := a.Have(
			"one is a fixed slot",
			"1 ∈ «slots» ∧ 1 ∈ «fixedSlots»",
			Derive(func(b *Argument) {
				ineq := b.Have(
					"one is below 2 + 2g",
					"1 < 2 + «geometricGenus» + «geometricGenus»",
					ByArith())
				b.Show(
					"one belongs to the two sets",
					BySets(ineq))
			}))
		terminal := a.Have(
			"the translated entries belong to both sets",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «geometricGenus»"},
				Conclusion: "2 + «geometricGenus» + i ∈ «slots» ∧ 2 + «geometricGenus» + i ∈ «fixedSlots»",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				lt := b.Assume()
				bounds := b.Have(
					"the translated index is in the final block",
					"2 + «geometricGenus» ≤ 2 + «geometricGenus» + i ∧ "+
						"2 + «geometricGenus» + i < 2 + «geometricGenus» + «geometricGenus»",
					ByArith(lt))
				b.Show(
					"read the two sets at the index",
					BySets(bounds))
			}))
		equivalent := a.Have(
			"the given word prescribes exactly those slots",
			Statement{
				Binders: "∀P:prod(set(A), set(A)). " +
					"∀P₀:(prod(set(A), set(A)) → bool). " +
					"∀γ:(num → prod(set(A), set(A))).",
				Hypotheses: []string{
					"P₀(P)",
				},
				Conclusion: "«labels»(P, d, γ) ⇔ «domain»(F, P₀, γ) ∧ γ(0) = P",
			},
			Derive(func(b *Argument) {
				b.FixAs[comparisonPoint]("P")
				b.FixAs[Fun[comparisonPoint, Bool]]("P₀")
				b.FixAs[comparisonLabeling]("γ")
				atZero := b.Assume()
				b.Iff()
				b.Forward(
					"the entries of d at their slots give the fixed assignment",
					func(c *Argument, hyp Fact) {
						agree := c.Have(
							"the labeling agrees on every fixed slot",
							"∀z:num. z ∈ «fixedSlots» ⇒ γ(z) = F(z)",
							Derive(func(e *Argument) {
								e.FixAs[Nat]("z")
								act := e.Assume()
								cases := e.Have(
									"a fixed slot is one or in the final block",
									"z = 1 ∨ (2 + «geometricGenus» ≤ z ∧ z < 2 + «geometricGenus» + «geometricGenus»)",
									BySets(act))
								e.Cases(e.Term("z = 1"))
								e.When(
									"at slot one, Q",
									func(f *Argument, bp Fact) {
										atBase := f.Have(
											"the prescribed and assigned values agree at slot one",
											"γ(1) = F(1)",
											By(data, hyp))
										f.Show(
											"the two slots both read Q",
											By(Normalized, bp, atBase))
									})
								e.Otherwise(
									"read an entry of the fixed word",
									func(f *Argument, other Fact) {
										v := f.Have(
											"the translated index is a position of d",
											"z - (2 + «geometricGenus») < «geometricGenus» ∧ "+
												"2 + «geometricGenus» + (z - (2 + «geometricGenus»)) = z",
											ByArith(cases, other))
										eq := f.Have(
											"the assigned values read the same position of d",
											"γ(2 + «geometricGenus» + (z - (2 + «geometricGenus»))) = "+
												"list_nth(d, z - (2 + «geometricGenus»)) ∧ "+
												"F(2 + «geometricGenus» + (z - (2 + «geometricGenus»))) = list_nth(d, z - (2 + «geometricGenus»))",
											By(v, hyp, data))
										f.Show(
											"identify the original slot",
											By(v, eq))
									})
							}))
						every := c.Have(
							"the labeling takes closed points, agrees with F on the fixed slots, and satisfies P₀ at 0",
							"«domain»(F, P₀, γ)",
							Derive(func(e *Argument) {
								z := e.FixAs[Nat]("z")
								active := e.Assume()
								e.Show(
									"the labeling's values are closed points, it agrees with "+
										"F where F is prescribed, and its value at 0 satisfies P₀",
									By(hyp, active, agree.At(z), atZero))
							}))
						c.Show(
							"and its value at 0 is P",
							By(every, hyp))
					})
				b.Backward(
					"read Q and each prescribed entry of d",
					func(c *Argument, hyp Fact) {
						base := c.Have(
							"slot one has the value Q",
							"γ(1) = Q",
							By(one, hyp, data))
						pointWord := c.Have(
							"the last block gives the entries of d",
							"∀i:num. i < «geometricGenus» ⇒ γ(2 + «geometricGenus» + i) = list_nth(d, i)",
							Derive(func(e *Argument) {
								i := e.FixAs[Nat]("i")
								lt := e.Assume()
								eq := e.Have(
									"the assigned value equals the prescribed one",
									"γ(2 + «geometricGenus» + i) = F(2 + «geometricGenus» + i)",
									By(lt, terminal.At(i), hyp))
								e.Show(
									"read the chosen position of d",
									By(eq, lt, data))
							}))
						c.Show(
							"return the labeling with its original fixed data",
							By(hyp, base, pointWord))
					})
			}))
		chosen := a.Have(
			"one assignment F serves every closed point P and every predicate P₀ that P satisfies",
			"∃F:(num → prod(set(A), set(A))). "+
				"    (∀z:num. z ∈ «fixedSlots» ⇒ F(z) ∈ «geometricClosedPoints») ∧ "+
				"    (∀P:prod(set(A), set(A)). "+
				"    ∀P₀:(prod(set(A), set(A)) → bool). "+
				"    ∀γ:(num → prod(set(A), set(A))). "+
				"        P₀(P) ⇒ («labels»(P, d, γ) ⇔ «domain»(F, P₀, γ) ∧ γ(0) = P))",
			Witness(F),
			By(fixedClosed, equivalent))
		a.Show(
			"the finite set of fixed slots and the prescribed values",
			By(finiteJ, subset, zero, chosen))
	}),
})}
