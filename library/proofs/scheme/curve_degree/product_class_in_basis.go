// product_class_in_basis.go — the class comparison of two products of
// regular points read in a basis of the sections it asks for: a section of
// the pole pair of weight w is a combination of a finite basis E with
// coefficients in k, so the comparison asks for coefficients, not all zero.

package curve_degree

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/datatypes/list"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductClassInBasis — let E be a finite basis over k of the members u of
// A₀ with w·u in A₁, w = inv(t)² to the length of i. Two products of
// regular points with rational residues, along lists of one length, have
// one class exactly when some coefficients a on E in k, not all zero, make
// the combination u = Σ a(e)·e carry the first chart of the first product
// into v times the first chart of the second, v the residue product, and
// Σ a(e)·(w·e) = w·u carry the second charts likewise: ProductClassCleared
// asks for such a nonzero u, and the basis writes u in coefficients.
var ProductClassInBasis = productClassInBasisThm{family.Add(registry.ProofEntry{
	Name: "ProductClassInBasis",
	Key:  "prop_5ddf4e59ab6a3950",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). " +
			"∀k A₀ A₁ A₀₁:set(A). " +
			"∀t:A. " +
			"∀N:(B → prod(set(A), set(A))). " +
			"∀c d:(B → A). " +
			"∀i j:list(B). " +
			"∀E:set(A).",
		Hypotheses: []string{
			"«wcDatum»",
			"list_length(i) = list_length(j)",
			"∀b:B. list_member(b, list_append(i, j)) ⇒ «residuePoint»(b)",
			"finite(E)",
			"E ⊆ A₀",
			"∀u:A. " +
				"    u ∈ A₀ ∧ L.mul(«weight», u) ∈ A₁ ⇔ " +
				"    ∃a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ u = «combination»(a)",
			"∀a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ⇒ («combination»(a) = L.zero ⇔ ∀e:A. e ∈ E ⇒ a(e) = L.zero)",
		},
		Conclusion: "curve_pair_class(field_ring(L), «pointProduct»(i)) = " +
			"curve_pair_class(field_ring(L), «pointProduct»(j)) ⇔ " +
			"∃a:(A → A). " +
			"    (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ " +
			"    ((∃e:A. e ∈ E ∧ a(e) ≠ L.zero) ∧ " +
			"        image(L.mul(«combination»(a)), fst(«pointProduct»(i))) ⊆ " +
			"        image(L.mul(«residues»(i)), fst(«pointProduct»(j))) ∧ " +
			"        image(L.mul(«weightedCombination»(a)), snd(«pointProduct»(i))) ⊆ " +
			"        image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j))))",
		Abbrev: Abbrev{
			// N(b) is a regular point at which t has the residue c(b) and inv(t) the residue d(b).
			{Name: "residuePoint", Text: "λb:B. " +
				"    «wdPoint»(N(b)) ∧ " +
				"    c(b) ∈ k ∧ " +
				"    d(b) ∈ k ∧ " +
				"    L.sub(t, c(b)) ∈ fst(N(b)) ∧ " +
				"    L.sub(L.inv(t), d(b)) ∈ snd(N(b))"},
			// The product of the points, and the two products of residue factors, along a list.
			{Name: "pointProduct", Text: "λw:list(B). list_monoid_product(«wdMul», (A₀, A₁), list_map(N, w))"},
			{Name: "residues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. L.mul(L.mul(L.sub(t, c(b)), L.sub(L.one, L.mul(t, d(b)))), z), " +
				"        w, " +
				"        L.one)"},
			{Name: "inverseResidues", Text: "λw:list(B). " +
				"    list_fold(λb:B. λz:A. " +
				"            L.mul(L.mul(L.sub(L.inv(t), d(b)), L.sub(L.one, L.mul(L.inv(t), c(b)))), z), " +
				"        w, " +
				"        L.one)"},
			// inv(t)² to the length of i.
			{Name: "weight", Text: "monoid_pow(L.mul, L.one, L.mul(L.inv(t), L.inv(t)), list_length(i))"},
			// The combination of E with coefficients a, and of the weighted basis.
			{Name: "combination", Text: "λa:(A → A). module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), e))"},
			{Name: "weightedCombination", Text: "λa:(A → A). " +
				"    module_sum(L.add, L.zero, E, λe:A. L.mul(a(e), L.mul(«weight», e)))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		k, A0, A1, A01 *Expr[Set[A]],
		t *Expr[A],
		N *Expr[Fun[B, _LatticePair]],
		c, d *Expr[Fun[B, A]],
		i, j *Expr[list.List[B]],
		E *Expr[Set[A]],
		curve, lengths, points, finite, inChart, sections, independent Fact,
	) {
		datum := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveOverItsLine.Read(L).At(k, A0, A1, A01, t)))
		structure := a.Simplified(
			GroupPremises(curve, algebraic_curve.CurveLatticeData.Read(L).At(k, A0, A1, A01, t)))
		commutative := field.RingOn.Read(L)
		inField := a.Have(
			"k, E and the charts lie in L, and so does inv(t)",
			"k ⊆ L.carrier ∧ E ⊆ L.carrier ∧ A₀ ⊆ L.carrier ∧ A₁ ⊆ L.carrier ∧ L.inv(t) ∈ L.carrier",
			BySets(datum, structure, inChart))
		invT := a.TermAs[A]("L.inv(t)")
		inverseSquare := a.TermAs[A]("L.mul(L.inv(t), L.inv(t))")
		w := a.TermAs[A]("«weight»")
		weightIn := a.Have(
			"the weight lies in L",
			"«weight» ∈ L.carrier",
			By(
				inField,
				field.FieldRingDef,
				At(Read(comm_ring.MulIn, commutative), invT, invT),
				At(
					comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(commutative)),
					inverseSquare,
					a.TermAs[Nat]("list_length(i)"))))
		scaled := a.Have(
			"the weighted combination is the weight times the combination",
			Statement{
				Binders: "∀a:(A → A).",
				Hypotheses: []string{
					"∀e:A. e ∈ E ⇒ a(e) ∈ k",
				},
				Conclusion: "«weightedCombination»(a) = L.mul(«weight», «combination»(a))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[A, A]]("a")
				inK := b.Assume()
				terms := b.Have(
					"each coefficient, each member of E and each term lies in L",
					"∀e:A. e ∈ E ⇒ a(e) ∈ L.carrier ∧ e ∈ L.carrier ∧ L.mul(a(e), e) ∈ L.carrier",
					Derive(func(e *Argument) {
						x := e.FixAs[A]("e")
						in := e.Assume()
						members := e.Have(
							"a(e) and e lie in L",
							"a(e) ∈ L.carrier ∧ e ∈ L.carrier",
							BySets(in, inK, inField))
						e.Show(
							"L is closed under multiplication",
							By(members, field.FieldRingDef, At(Read(comm_ring.MulIn, commutative), e.TermAs[A]("a(e)"), x)))
					}))
				passed := b.Have(
					"the weight passes into the sum",
					"L.mul(«weight», «combination»(a)) = "+
						"module_sum(L.add, L.zero, E, λe:A. L.mul(«weight», L.mul(a(e), e)))",
					By(
						finite,
						terms,
						weightIn,
						ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(commutative)).AsFact().At(
							E,
							w,
							b.TermAs[Fun[A, A]]("λe:A. L.mul(a(e), e)"))))
				termwise := b.Have(
					"term by term, w·(a(e)·e) = a(e)·(w·e)",
					"∀e:A. e ∈ E ⇒ L.mul(«weight», L.mul(a(e), e)) = L.mul(a(e), L.mul(«weight», e))",
					Derive(func(e *Argument) {
						e.FixAs[A]("e")
						in := e.Assume()
						members := e.Have(
							"a(e) and e lie in L",
							"a(e) ∈ L.carrier ∧ e ∈ L.carrier",
							By(in, terms))
						e.Show(
							"the factors commute in L",
							ByArith(L, weightIn, members))
					}))
				b.Show(
					"so the two sums agree",
					By(
						passed,
						termwise,
						At(
							finite_sum.ModuleSumCongruence,
							b.TermAs[Fun[A, Fun[A, A]]]("L.add"),
							b.TermAs[A]("L.zero"),
							E,
							b.TermAs[Fun[A, A]]("λe:A. L.mul(«weight», L.mul(a(e), e))"),
							b.TermAs[Fun[A, A]]("λe:A. L.mul(a(e), L.mul(«weight», e))"))))
			}))
		sides := a.Have(
			"a section of the pole pair of weight w is a combination of E with coefficients in k",
			"(∃u:A. "+
				"    u ∈ L.carrier ∧ "+
				"    u ≠ L.zero ∧ "+
				"    u ∈ A₀ ∧ "+
				"    L.mul(«weight», u) ∈ A₁ ∧ "+
				"    image(L.mul(u), fst(«pointProduct»(i))) ⊆ "+
				"    image(L.mul(«residues»(i)), fst(«pointProduct»(j))) ∧ "+
				"    image(L.mul(L.mul(«weight», u)), snd(«pointProduct»(i))) ⊆ "+
				"    image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j)))) ⇔ "+
				"∃a:(A → A). "+
				"    (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ "+
				"    ((∃e:A. e ∈ E ∧ a(e) ≠ L.zero) ∧ "+
				"        image(L.mul(«combination»(a)), fst(«pointProduct»(i))) ⊆ "+
				"        image(L.mul(«residues»(i)), fst(«pointProduct»(j))) ∧ "+
				"        image(L.mul(«weightedCombination»(a)), snd(«pointProduct»(i))) ⊆ "+
				"        image(L.mul(«inverseResidues»(i)), snd(«pointProduct»(j))))",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"write the section in the basis",
					func(c *Argument, section Fact) {
						u, holds := c.UnpackAs[A](section, "u")
						facts := c.Conjuncts(
							holds,
							"u lies in L",
							"u is nonzero",
							"u lies in A₀",
							"w·u lies in A₁",
							"u carries the first charts",
							"w·u carries the second charts")
						written := c.Have(
							"u is a combination of E with coefficients in k",
							"∃a:(A → A). (∀e:A. e ∈ E ⇒ a(e) ∈ k) ∧ u = «combination»(a)",
							By(facts[2], facts[3], sections.At(u)))
						coefficients, expansion := c.UnpackAs[Fun[A, A]](written, "a")
						parts := c.Conjuncts(
							expansion,
							"the coefficients lie in k",
							"u is their combination")
						someNonzero := c.Have(
							"u being nonzero, some coefficient is nonzero",
							"∃e:A. e ∈ E ∧ a(e) ≠ L.zero",
							By(Normalized, facts[1], parts[0], parts[1], independent.At(coefficients)))
						c.Show(
							"the same coefficients",
							Witness(coefficients),
							By(parts[0], parts[1], someNonzero, facts[4], facts[5], scaled.At(coefficients)))
					})
				b.Backward(
					"the combination is the section",
					func(c *Argument, written Fact) {
						coefficients, holds := c.UnpackAs[Fun[A, A]](written, "a")
						facts := c.Conjuncts(
							holds,
							"the coefficients lie in k",
							"some coefficient is nonzero",
							"the combination carries the first charts",
							"the weighted combination carries the second charts")
						u := c.TermAs[A]("«combination»(a)")
						section := c.Have(
							"the combination lies in A₀ and w carries it into A₁",
							"«combination»(a) ∈ A₀ ∧ L.mul(«weight», «combination»(a)) ∈ A₁",
							By(facts[0], sections.At(u)))
						nonzero := c.Have(
							"it is nonzero, a coefficient being nonzero",
							"«combination»(a) ≠ L.zero",
							By(facts[0], facts[1], independent.At(coefficients)))
						inL := c.Have(
							"so it lies in L",
							"«combination»(a) ∈ L.carrier",
							BySets(section, inField))
						c.Show(
							"take u the combination",
							Witness(u),
							By(section, nonzero, inL, facts[0], facts[2], facts[3], scaled.At(coefficients)))
					})
			}))
		a.Show(
			"ProductClassCleared, read in the coordinates of E",
			By(
				GroupPremises(
					curve,
					lengths,
					points,
					At(Read(ProductClassCleared, L), k, A0, A1, A01, t, N, c, d, i, j)),
				sides))
	}),
})}
