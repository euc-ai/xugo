// product_fields.go — the product of two contexts read field by field: C's
// variables, legs and sites and then D's, its body at an assignment C's body
// at the first part beside D's at the second; an assignment of the product is
// the pair of its two parts, and a truncation of its body is the two
// truncations side by side.

package cone_product

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductFields — the fields of the product of C and D: C's variables and then D's, with their
// alphabets and sectors; C's legs and then D's, at their sites; and at an assignment x the body is
// C's body at the first part of x beside D's body at the second, so it carries C's labels on C's
// legs and D's past them, and its coefficient is C's on C's legs times D's on the legs past them.
var ConeProductFields = coneProductFieldsThm{family.Add(registry.ProofEntry{
	Name: "ConeProductFields",
	Key:  "prop_24344171a6357cdb",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C D:cone_context(A).",
		Conclusion: "cone_product(K, C, D).arity = C.arity + D.arity ∧ " +
			"(∀i:num. " +
			"    cone_product(K, C, D).alphabet(i) = " +
			"    COND(i < C.arity, C.alphabet(i), D.alphabet(i - C.arity))) ∧ " +
			"(∀i:num. " +
			"    cone_product(K, C, D).sector(i) = COND(i < C.arity, C.sector(i), D.sector(i - C.arity))) ∧ " +
			"cone_product(K, C, D).legs = C.legs + D.legs ∧ " +
			"(∀j:num. cone_product(K, C, D).site(j) = COND(j < C.legs, C.site(j), D.site(j - C.legs))) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    cone_product(K, C, D).body(x).labels(j) = " +
			"    COND(j < C.legs, C.body(«left»(x)).labels(j), D.body(«right»(x)).labels(j - C.legs))) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    cone_product(K, C, D).body(x).labels(C.legs + j) = D.body(«right»(x)).labels(j)) ∧ " +
			"(∀x:(num → num). ∀y:(num → num → num). " +
			"    cone_product(K, C, D).body(x).coeff(y) = «leftCoeff»(x, y) * «rightCoeff»(x, y)) ∧ " +
			"(∀x:(num → num). " +
			"    cone_product(K, C, D).body(x) = " +
			"    site_juxtapose(field_ring(K), C.legs, C.body(«left»(x)), D.body(«right»(x))))",
	}, func(a *Argument, K *Expr[FieldOps[A]], C, D *Expr[ConeContext[A]]) {
		newLegs := a.Have(
			"a leg C.legs + j is past C's legs, read back as D's leg j",
			"∀j:num. ¬(C.legs + j < C.legs) ∧ C.legs + j - C.legs = j",
			ByArith())
		a.Show(
			"the product read off its definition",
			By(
				newLegs,
				ConeProductDef,
				tensor_family.SiteJuxtaposeDef,
				site_tensor.SiteLabelsDef,
				site_tensor.SiteCoeffDef))
	}),
})}

// ConeProductAssignmentParts — the two parts of an assignment of the product are assignments of C
// and of D: on a variable of C the first part reads x, a letter of C's alphabet, and 0 past them;
// the second part reads x past C's variables, letters of D's alphabets on D's variables and 0 past
// them.
var ConeProductAssignmentParts = coneProductAssignmentPartsThm{family.Add(registry.ProofEntry{
	Name: "ConeProductAssignmentParts",
	Key:  "prop_e8666b8ea5bc6ad3",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C D:cone_context(A). ∀x:(num → num).",
		Hypotheses: []string{"x ∈ cone_assignments(cone_product(K, C, D))"},
		Conclusion: "«left»(x) ∈ cone_assignments(C) ∧ «right»(x) ∈ cone_assignments(D)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C, D *Expr[ConeContext[A]],
		x *Arrow[Nat, Nat],
		assignment Fact,
	) {
		d := productClauses(a, At(ConeProductFields, K, C, D))
		letters := a.Conjuncts(
			a.Simplified(
				assignment,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			"on a variable of the product x reads a letter of its alphabet",
			"and off the variables it reads 0")
		leftLetters := a.Have(
			"on a variable of C, x reads a letter of C's alphabet",
			"∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				below := b.Assume()
				within := b.Have(
					"i is a variable of the product",
					"i < cone_product(K, C, D).arity",
					ByArith(below, d.arity))
				b.Show(
					"where the alphabet is C's",
					By(letters[0].At(i), within, below, d.alphabet.At(i)))
			}))
		rightLetters := a.Have(
			"on a variable i of D, x reads at C.arity + i a letter of D's alphabet",
			"∀i:num. i < D.arity ⇒ x(C.arity + i) ∈ D.alphabet(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				below := b.Assume()
				shifted := b.TermAs[Nat]("C.arity + i")
				within := b.Have(
					"C.arity + i is a variable of the product past C's, read back as i",
					"C.arity + i < cone_product(K, C, D).arity ∧ ¬(C.arity + i < C.arity) ∧ C.arity + i - C.arity = i",
					ByArith(below, d.arity))
				b.Show(
					"where the alphabet is D's",
					By(letters[0].At(shifted), within, d.alphabet.At(shifted)))
			}))
		rightZeros := a.Have(
			"past D's variables, x reads 0 at C.arity + i, which is no variable",
			"∀i:num. ¬(i < D.arity) ⇒ x(C.arity + i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				off := b.Assume()
				beyond := b.Have(
					"C.arity + i is no variable of the product",
					"¬(C.arity + i < cone_product(K, C, D).arity)",
					ByArith(off, d.arity))
				b.Show(
					"so x reads 0 there",
					By(letters[1].At(b.TermAs[Nat]("C.arity + i")), beyond))
			}))
		onVariables := a.Have(
			"so the first part reads x on C's variables",
			"∀i:num. i < C.arity ⇒ COND(i < C.arity, x(i), 0) ∈ C.alphabet(i)",
			By(leftLetters))
		offVariables := a.Have(
			"and 0 past them",
			"∀i:num. ¬(i < C.arity) ⇒ COND(i < C.arity, x(i), 0) = 0",
			ByArith())
		a.Show(
			"the first part is an assignment of C, the second of D",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(Normalized, onVariables, offVariables, rightLetters, rightZeros))
	}),
})}

// ConeProductAssignmentJoin — an assignment u of C and an assignment v of D join into an
// assignment of the product, u on C's variables and v on the copies of D's, whose two parts are u
// and v.
var ConeProductAssignmentJoin = coneProductAssignmentJoinThm{family.Add(registry.ProofEntry{
	Name: "ConeProductAssignmentJoin",
	Key:  "prop_61944fc3d9216ff0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C D:cone_context(A). ∀u v:(num → num).",
		Hypotheses: []string{
			"u ∈ cone_assignments(C)",
			"v ∈ cone_assignments(D)",
		},
		Conclusion: "«joined»(u, v) ∈ cone_assignments(cone_product(K, C, D)) ∧ " +
			"«left»(«joined»(u, v)) = u ∧ " +
			"«right»(«joined»(u, v)) = v",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C, D *Expr[ConeContext[A]],
		u, v *Arrow[Nat, Nat],
		inC, inD Fact,
	) {
		d := productClauses(a, At(ConeProductFields, K, C, D))
		lettersU := a.Conjuncts(
			a.Simplified(inC, Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			"on C's variables u reads letters of C's alphabets",
			"and 0 past them")
		lettersV := a.Conjuncts(
			a.Simplified(inD, Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			"on D's variables v reads letters of D's alphabets",
			"and 0 past them")
		onVariables := a.Have(
			"on a variable of the product the pair reads u on C's "+
				"variables and v on D's, letters of their alphabets",
			"∀i:num. i < cone_product(K, C, D).arity ⇒ «joined»(u, v, i) ∈ cone_product(K, C, D).alphabet(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"on a variable of C",
					func(c *Argument, first Fact) {
						c.Show(
							"u reads a letter of C's alphabet",
							By(first, d.alphabet.At(i), lettersU[0].At(i)))
					})
				b.Otherwise(
					"on the copy of D's variable i - C.arity",
					func(c *Argument, second Fact) {
						back := c.Have(
							"i - C.arity is a variable of D",
							"i - C.arity < D.arity",
							ByArith(below, second, d.arity))
						c.Show(
							"v reads a letter of D's alphabet",
							By(second, back, d.alphabet.At(i), lettersV[0].At(c.TermAs[Nat]("i - C.arity"))))
					})
			}))
		offVariables := a.Have(
			"past the product's variables the pair reads 0",
			"∀i:num. ¬(i < cone_product(K, C, D).arity) ⇒ «joined»(u, v, i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]()
				off := b.Assume()
				past := b.Have(
					"i is past C's variables, and i - C.arity past D's",
					"¬(i < C.arity) ∧ ¬(i - C.arity < D.arity)",
					ByArith(off, d.arity))
				b.Show(
					"where v reads 0",
					By(past, lettersV[1].At(b.TermAs[Nat]("i - C.arity"))))
			}))
		inProduct := a.Have(
			"the pair is an assignment of the product",
			"«joined»(u, v) ∈ cone_assignments(cone_product(K, C, D))",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(Normalized, onVariables, offVariables))
		firstBack := a.Have(
			"its first part is u, which reads 0 past C's variables",
			"«left»(«joined»(u, v)) = u",
			Funext(),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"on a variable of C",
					func(c *Argument, first Fact) {
						c.Show(
							"the pair reads u",
							ByArith(first))
					})
				b.Otherwise(
					"past C's variables",
					func(c *Argument, past Fact) {
						c.Show(
							"both read 0",
							By(past, lettersU[1].At(i)))
					})
			}))
		secondBack := a.Have(
			"its second part is v, which the pair reads from C.arity on",
			"«right»(«joined»(u, v)) = v",
			Funext(),
			By(nat_monus.JoinedPast))
		a.Show(
			"the pair is an assignment with parts u and v",
			By(inProduct, firstBack, secondBack))
	}),
})}

// ConeProductTruncatedBody — at every level the body of the product at an assignment, truncated,
// is C's truncated body at the first part beside D's at the second: the body is the two bodies side
// by side, C's infinite legs are among its legs, and a truncation of two tensors over K side by
// side, the first with its infinite legs below the place the second starts, is the two truncations
// side by side.
var ConeProductTruncatedBody = coneProductTruncatedBodyThm{family.Add(registry.ProofEntry{
	Name: "ConeProductTruncatedBody",
	Key:  "prop_aa563042fe9207c1",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀n:num. ∀x:(num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"x ∈ cone_assignments(cone_product(K, C, D))",
		},
		Conclusion: "site_truncate(field_ring(K), n, cone_product(K, C, D).body(x)) = " +
			"site_juxtapose(field_ring(K), " +
			"    C.legs, " +
			"    «truncated»(n, «left»(x)), " +
			"    site_truncate(field_ring(K), n, D.body(«right»(x))))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		left cone_context.ConeContextFact[on.K],
		D *Expr[ConeContext[A]],
		right cone_context.ConeContextFact[on.K],
		n *Expr[Nat],
		x *Arrow[Nat, Nat],
		assignment Fact,
	) {
		d := productClauses(a, At(ConeProductFields, K, C, D))
		pts := productAssignmentParts(a, assignment, K, C, D, x)
		infiniteLegs := a.Have(
			"at the first part C's infinite legs are among its legs",
			"∀j:num. ¬finite(C.body(«left»(x)).labels(j)) ⇒ j < C.legs",
			By(pts.left, cone_context.ConeInfiniteLegs.Read(left)))
		a.Show(
			"a truncation of two bodies side by side, the first with its "+
				"infinite legs among its legs, is the two truncations side by side",
			By(
				d.body.At(x),
				isField,
				infiniteLegs,
				cone_context.ConeCoeffInField,
				left,
				right,
				pts.left,
				pts.right,
				tensor_family.SiteTruncateJuxtapose.At(
					K,
					a.TermAs[Nat]("C.legs"),
					n,
					a.TermAs[SiteTensor[A, Nat]]("C.body(«left»(x))"),
					a.TermAs[SiteTensor[A, Nat]]("D.body(«right»(x))"))))
	}),
})}
