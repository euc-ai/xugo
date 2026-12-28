package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteListingFromPrefix — a list b(0), …, b(s − 1) of distinct points of a
// finite set D extends to a listing δ of all of D by the numbers below its
// size, with an inverse π returning each point's place: the unlisted points of
// D are listed after the first s places. FiniteListing is the case of the empty
// list.
var FiniteListingFromPrefix = finiteListingFromPrefixThm{family.Add(registry.ProofEntry{
	Name: "FiniteListingFromPrefix",
	Key:  "prop_c12202becc7aceb3",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(A). ∀s:num. ∀b:(num → A).",
		Hypotheses: []string{
			"finite(D)",
			"∀i:num. i < s ⇒ b(i) ∈ D",
			"injective_on({i:num | i < s}, b)",
		},
		Conclusion: "∃δ:(num → A). ∃π:(A → num). " +
			"    s ≤ card(D) ∧ " +
			"    (∀i:num. i < s ⇒ δ(i) = b(i)) ∧ " +
			"    (∀i:num. i < card(D) ⇒ δ(i) ∈ D ∧ π(δ(i)) = i) ∧ " +
			"    (∀d:A. d ∈ D ⇒ π(d) < card(D) ∧ δ(π(d)) = d)",
	},
		func(a *Argument, D *Expr[Set[A]], s *Expr[Nat], b *Arrow[Nat, A], finite, listed, oneToOne Fact) {
			first := a.TermAs[Set[Nat]]("{i:num | i < s}")
			prefix := a.TermAs[Set[A]]("image(b, {i:num | i < s})")
			R, restDef := a.LetAs[Set[A]]("R", "D ∖ image(b, {i:num | i < s})")
			finiteRest := a.Have(
				"the unlisted points are finitely many",
				"finite(R)",
				By(finite, restDef, finite_set.FiniteDiff))
			_, enumeration := a.UnpackAs[Fun[Nat, A]](
				GroupPremises(finiteRest, FiniteEnumeration.At(R)),
				"c")
			cParts := a.Conjuncts(
				enumeration,
				"c lists points of R",
				"c reaches every point of R",
				"c repeats no point")
			prefixIn := a.Have(
				"the listed points lie in D",
				"image(b, {i:num | i < s}) ⊆ D",
				By(listed, set_image.ImageSubsetIff))
			count := a.Have(
				"D consists of the s listed points and the rest",
				"card(D) = s + card(R)",
				ByArith(
					finite,
					restDef,
					oneToOne,
					prefixIn,
					cardinality.CardDiff.At(D, prefix),
					cardinality.CardSubset.At(prefix, D),
					cardinality.CardImageInj.At(b, first),
					FiniteBelowStrict.At(s),
					CardBelowStrict.At(s)))
			delta, deltaDef := a.LetAs[Fun[Nat, A]]("δ", "λi:num. COND(i < s, b(i), c(i - s))")
			into := a.Have(
				"δ lists points of D",
				"∀i:num. i < s + card(R) ⇒ δ(i) ∈ D",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					bound := c.Assume()
					c.Cases(c.Term("i < s"))
					c.When(
						"a listed place holds a listed point",
						func(e *Argument, early Fact) {
							e.Show(
								"b lists points of D",
								By(listed.At(i), early, deltaDef))
						})
					c.Otherwise(
						"a later place holds a point of R",
						func(e *Argument, late Fact) {
							within := e.Have(
								"its place in the list of R",
								"i - s < card(R)",
								ByArith(late, bound))
							e.Show(
								"c lists points of R, which lie in D",
								BySets(late, within, cParts[0].At(e.TermAs[Nat]("i - s")), restDef, deltaDef))
						})
				}))
			onto := a.Have(
				"δ reaches every point of D",
				"∀d:A. d ∈ D ⇒ ∃i:num. i < s + card(R) ∧ δ(i) = d",
				Derive(func(c *Argument) {
					c.FixAs[A]("d")
					inD := c.Assume()
					c.Cases(c.Term("d ∈ image(b, {i:num | i < s})"))
					c.When(
						"a listed point is reached at its place in the list",
						func(e *Argument, isListed Fact) {
							i, at := e.ObtainAs[Nat](
								"its place in the list",
								"∃i:num. i < s ∧ b(i) = d",
								By(isListed, set_basic.InImage))
							e.Take(i)
							e.Show(
								"δ agrees with b on the listed places",
								ByArith(at, deltaDef))
						})
					c.Otherwise(
						"an unlisted point is reached after the listed places",
						func(e *Argument, notListed Fact) {
							inR := e.Have(
								"d is a point of R",
								"d ∈ R",
								BySets(inD, notListed, restDef))
							_, at := e.ObtainAs[Nat](
								"its place in the list of R",
								"∃j:num. j < card(R) ∧ c(j) = d",
								By(inR, cParts[1]))
							e.Take(e.TermAs[Nat]("s + j"))
							e.Show(
								"δ continues with c after the listed places",
								ByArith(at, deltaDef))
						})
				}))
			distinct := a.Have(
				"δ repeats no point",
				"∀i j:num. i < s + card(R) ∧ j < s + card(R) ∧ δ(i) = δ(j) ⇒ i = j",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					j := c.FixAs[Nat]("j")
					same := c.Assume()
					parts := c.Conjuncts(
						same,
						"i is a place",
						"j is a place",
						"the same point")
					c.Cases(c.Term("i < s"))
					c.When(
						"i is a listed place",
						func(e *Argument, iEarly Fact) {
							e.Cases(e.Term("j < s"))
							e.When(
								"two listed places hold distinct points",
								func(c *Argument, jEarly Fact) {
									c.Show(
										"b repeats no point",
										By(iEarly, jEarly, parts[2], deltaDef, c.Unfolded(oneToOne, functions.InjectiveOnDef).At(i, j)))
								})
							e.Otherwise(
								"a listed point is not a point of R",
								func(c *Argument, jLate Fact) {
									within := c.Have(
										"j's place in the list of R",
										"j - s < card(R)",
										ByArith(jLate, parts[1]))
									c.Show(
										"the points of R are unlisted",
										BySets(iEarly, jLate, parts[2], deltaDef, restDef, cParts[0].At(c.TermAs[Nat]("j - s")), within))
								})
						})
					c.Otherwise(
						"i is a later place",
						func(e *Argument, iLate Fact) {
							iWithin := e.Have(
								"i's place in the list of R",
								"i - s < card(R)",
								ByArith(iLate, parts[0]))
							e.Cases(e.Term("j < s"))
							e.When(
								"a point of R is not listed",
								func(c *Argument, jEarly Fact) {
									c.Show(
										"the points of R are unlisted",
										BySets(iLate, jEarly, parts[2], deltaDef, restDef, cParts[0].At(c.TermAs[Nat]("i - s")), iWithin))
								})
							e.Otherwise(
								"two later places hold distinct points",
								func(c *Argument, jLate Fact) {
									jWithin := c.Have(
										"j's place in the list of R",
										"j - s < card(R)",
										ByArith(jLate, parts[1]))
									shifted := c.Have(
										"c repeats no point",
										"i - s = j - s",
										By(
											iLate,
											jLate,
											parts[2],
											deltaDef,
											iWithin,
											jWithin,
											c.Unfolded(cParts[2], functions.InjectiveOnDef).At(c.TermAs[Nat]("i - s"), c.TermAs[Nat]("j - s"))))
									c.Show(
										"both places lie past s",
										ByArith(iLate, jLate, shifted))
								})
						})
				}))
			places := a.TermAs[Set[Nat]]("{i:num | i < s + card(R)}")
			injective := a.Have(
				"δ is one-to-one on its places",
				"injective_on({i:num | i < s + card(R)}, δ)",
				By(distinct, functions.InjectiveOnDef))
			pi, inverse := a.ObtainAs[Fun[A, Nat]](
				"δ has an inverse π on D",
				"∃π:(A → num). "+
					"    (∀d:A. d ∈ D ⇒ π(d) ∈ {i:num | i < s + card(R)}) ∧ "+
					"    ((∀d:A. d ∈ D ⇒ δ(π(d)) = d) ∧ (∀i:num. i ∈ {i:num | i < s + card(R)} ⇒ π(δ(i)) = i))",
				By(into, injective, onto, functions.BijectiveOnLeftRightInverse.At(delta, places, D)))
			piParts := a.Conjuncts(
				inverse,
				"π places D",
				"δ undoes π",
				"π undoes δ")
			fits := a.Have(
				"the listed points are among the points of D",
				"s ≤ card(D)",
				ByArith(count))
			a.Take(delta)
			a.Take(pi)
			a.Show(
				"δ lists D after b, and π returns each point's place",
				By(fits, count, deltaDef, into, piParts[0], piParts[1], piParts[2]))
		}),
})}

// FiniteListing — a finite set D is listed by the numbers below its size, with an inverse π
// returning each point's place: FiniteListingFromPrefix extends the empty list to such a listing.
var FiniteListing = finiteListingThm{family.Add(registry.ProofEntry{
	Name: "FiniteListing",
	Key:  "prop_a2df3bbeeabc218c",
	Build: family.Theorem(Statement{
		Binders:    "∀D:set(A).",
		Hypotheses: []string{"finite(D)"},
		Conclusion: "∃δ:(num → A). ∃π:(A → num). " +
			"    (∀i:num. i < card(D) ⇒ δ(i) ∈ D ∧ π(δ(i)) = i) ∧ (∀d:A. d ∈ D ⇒ π(d) < card(D) ∧ δ(π(d)) = d)",
	}, func(a *Argument, D *Expr[Set[A]], finite Fact) {
		zero := a.TermAs[Nat]("0")
		b := a.TermAs[Fun[Nat, A]]("λi:num. εd:A. d ∈ D")
		a.Show(
			"a list of no points has no point outside D and repeats none, so it extends to a listing of D",
			ByArith(finite, FiniteListingFromPrefix.At(D, zero, b), functions.InjectiveOnDef))
	}),
})}

// DigitRowSetCode — the nonempty sets of at most m rows, each row k digits below W
// followed by zeros, have a one-to-one code below W^(k·m). Such a set is the
// set of values of a list of m rows, its rows enumerated and the enumeration
// repeated past its size; there are (W^k)^m lists, so at most W^(k·m) such
// sets, and a finite set injects into a segment at least as large.
var DigitRowSetCode = digitRowSetCodeThm{family.Add(registry.ProofEntry{
	Name: "DigitRowSetCode",
	Key:  "prop_2d33b2951b038082",
	Build: family.Theorem(Statement{
		Binders: "∀k W m:num.",
		Conclusion: "∃c:(set(num → num) → num). ∀T U:set(num → num). " +
			"    T ∈ «S» ∧ U ∈ «S» ⇒ c(T) < W ^ (k * m) ∧ (c(T) = c(U) ⇒ T = U)",
		Abbrev: Abbrev{
			{Name: "S", Text: "{T:set(num → num) | " +
				"    T ≠ ∅ ∧ " +
				"    finite(T) ∧ " +
				"    card(T) ≤ m ∧ " +
				"    (∀r:num → num. r ∈ T ⇒ (∀i:num. i < k ⇒ r(i) < W) ∧ (∀i:num. k ≤ i ⇒ r(i) = 0))}"},
			{Name: "rows", Text: "{r:num → num | " +
				"    (∀i:num. i ∈ {j:num | j < k} ⇒ r(i) ∈ {x:num | x < W}) ∧ " +
				"    (∀i:num. i ∉ {j:num | j < k} ⇒ r(i) = 0)}"},
			{Name: "lists", Text: "{g:num → num → num | " +
				"    (∀e:num. e ∈ {j:num | j < m} ⇒ g(e) ∈ «rows») ∧ " +
				"    (∀e:num. e ∉ {j:num | j < m} ⇒ g(e) = (λi:num. 0))}"},
		},
	}, func(a *Argument, k, W, m *Expr[Nat]) {
		indices := a.TermAs[Set[Nat]]("{j:num | j < k}")
		digits := a.TermAs[Set[Nat]]("{x:num | x < W}")
		places := a.TermAs[Set[Nat]]("{j:num | j < m}")
		rows := a.TermAs[Set[Fun[Nat, Nat]]]("«rows»")
		lists := a.TermAs[Set[Fun[Nat, Fun[Nat, Nat]]]]("«lists»")
		tables := a.TermAs[Set[Set[Fun[Nat, Nat]]]]("«S»")
		values := a.TermAs[Fun[Fun[Nat, Fun[Nat, Nat]], Set[Fun[Nat, Nat]]]](
			"λg:num → num → num. image(g, {j:num | j < m})")
		listed := a.TermAs[Set[Set[Fun[Nat, Nat]]]](
			"image(λg:num → num → num. image(g, {j:num | j < m}), «lists»)")
		bound := a.TermAs[Nat]("W ^ (k * m)")
		rowCount := a.Have(
			"there are W^k rows",
			"has_size(«rows», W ^ k)",
			By(
				cardinality.HasSizeFunspace.At(indices, digits, k, W, a.TermAs[Nat]("0")),
				HasSizeBelowStrict.At(k),
				HasSizeBelowStrict.At(W)))
		listCount := a.Have(
			"there are (W^k)^m lists of m rows",
			"has_size(«lists», (W ^ k) ^ m)",
			By(
				rowCount,
				cardinality.HasSizeFunspace.At(places, rows, m, a.TermAs[Nat]("W ^ k"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0")),
				HasSizeBelowStrict.At(m)))
		enumerated := a.Have(
			"every set of «S» is the set of values of a list",
			"∀T:set(num → num). T ∈ «S» ⇒ ∃g:num → num → num. g ∈ «lists» ∧ image(g, {j:num | j < m}) = T",
			Derive(func(b *Argument) {
				T := b.FixAs[Set[Fun[Nat, Nat]]]("T")
				member := b.Assume()
				facts := b.Conjuncts(
					b.Have(
						"T is a nonempty finite set of at most m rows",
						"T ≠ ∅ ∧ finite(T) ∧ card(T) ≤ m ∧ T ⊆ «rows»",
						BySets(member, nat_order.NotLessThan)),
					"T is not empty",
					"T is finite",
					"T has at most m rows",
					"the members of T are rows")
				nonzero := b.Have(
					"T has a row",
					"0 < card(T)",
					ByArith(facts[0], facts[1], cardinality.CardEqZero.At(T)))
				_, enumeration := b.ObtainAs[Fun[Nat, Fun[Nat, Nat]]](
					"enumerate T by the numbers below its size",
					"∃f:num → num → num. "+
						"    (∀i:num. i < card(T) ⇒ f(i) ∈ T) ∧ "+
						"    (∀x:num → num. x ∈ T ⇒ ∃i:num. i < card(T) ∧ f(i) = x) ∧ "+
						"    injective_on({i:num | i < card(T)}, f)",
					By(facts[1], FiniteEnumeration.At(T)))
				listing := b.Conjuncts(
					enumeration,
					"f sends the numbers below the size of T into T",
					"f reaches every row of T",
					"f is one-to-one")
				clamped := b.Have(
					"an index clamped below the size of T names a row of T",
					"∀e:num. f(COND(e < card(T), e, 0)) ∈ T",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("e")
						c.Show(
							"the clamped index lies below the size of T",
							ByArith(listing[0].At(c.TermAs[Nat]("COND(e < card(T), e, 0)")), nonzero))
					}))
				b.Take(
					b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λe:num. COND(e < m, f(COND(e < card(T), e, 0)), λi:num. 0)"))
				list := b.Have(
					"repeating the enumeration past the size of T lists m rows",
					"(λe:num. COND(e < m, f(COND(e < card(T), e, 0)), λi:num. 0)) ∈ «lists»",
					BySets(clamped, facts[3]))
				same := b.Have(
					"the rows it lists are the rows of T",
					"image(λe:num. COND(e < m, f(COND(e < card(T), e, 0)), λi:num. 0), {j:num | j < m}) = T",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(c *Argument) {
						x := c.FixAs[Fun[Nat, Nat]]("x")
						c.Iff()
						c.Forward(
							"a listed row is a clamped entry of f",
							func(d *Argument, value Fact) {
								d.Show(
									"which lies in T",
									BySets(value, clamped))
							})
						c.Backward(
							"a row of T is f(i) for some i below the size of T, and i < m lists it",
							func(d *Argument, row Fact) {
								_, at := d.ObtainAs[Nat](
									"x is f(i) for some i below the size of T",
									"∃i:num. i < card(T) ∧ f(i) = x",
									By(listing[1].At(x), row))
								entry := d.Have(
									"i lies below m, and the list holds f(i) = x at i",
									"i < m ∧ COND(i < m, f(COND(i < card(T), i, 0)), λj:num. 0) = x",
									ByArith(at, facts[2]))
								d.Show(
									"so x is a listed row",
									BySets(entry))
							})
					}))
				b.Show(
					"the list holds exactly the rows of T",
					By(list, same))
			}))
		covered := a.Have(
			"so «S» lies among the sets of values of the lists",
			"«S» ⊆ image(λg:num → num → num. image(g, {j:num | j < m}), «lists»)",
			BySets(enumerated))
		few := a.Have(
			"«S» is finite with at most W^(k·m) members",
			"finite(«S») ∧ card(«S») ≤ W ^ (k * m)",
			ByArith(
				listCount,
				covered,
				cardinality.HasSizeDef.At(lists, a.TermAs[Nat]("(W ^ k) ^ m")),
				finite_set.FiniteImage.At(values, lists),
				finite_set.FiniteSubset.At(tables, listed),
				cardinality.CardSubset.At(tables, listed),
				cardinality.CardImageLe.At(values, lists),
				nat_arith.PowPow.At(W, k, m)))
		segment := a.TermAs[Set[Nat]]("{x:num | x < W ^ (k * m)}")
		c, coding := a.ObtainAs[Fun[Set[Fun[Nat, Nat]], Nat]](
			"a finite set injects into a segment at least as large",
			"∃c:set(num → num) → num. image(c, «S») ⊆ {x:num | x < W ^ (k * m)} ∧ injective_on(«S», c)",
			By(
				few,
				cardinality.CardLeInj.At(tables, segment),
				FiniteBelowStrict.At(bound),
				CardBelowStrict.At(bound)))
		code := a.Conjuncts(
			coding,
			"c sends «S» below W^(k·m)",
			"c is one-to-one on «S»")
		a.Take(c)
		T := a.FixAs[Set[Fun[Nat, Nat]]]("T")
		U := a.FixAs[Set[Fun[Nat, Nat]]]("U")
		both := a.Conjuncts(
			a.Assume(),
			"T lies in «S»",
			"U lies in «S»")
		below := a.Have(
			"c(T) is a value of c on «S»",
			"c(T) < W ^ (k * m)",
			BySets(code[0], both[0], set_image.FunInImage.At(c, tables, T)))
		a.Show(
			"and c separates the members of «S»",
			By(below, both[0], both[1], a.Unfolded(code[1], functions.InjectiveOnDef).At(T, U)))
	}),
})}
