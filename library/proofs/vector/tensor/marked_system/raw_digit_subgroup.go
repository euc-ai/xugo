package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchDigitSubgroup identifies the image of a digit ideal as a finite
// abelian subgroup. The code of zero is idempotent, and subtracting a
// representative from zero gives a representative of the inverse.
var BatchDigitSubgroup = batchDigitSubgroupThm{family.Add(registry.ProofEntry{
	Name: "BatchDigitSubgroup",
	Key:  "prop_9eeb78745d0dac76",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N j:num. " +
			"∀X:group_ops(num). " +
			"∀f:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"image(f, batch_vectors(E, N)) ⊆ X.carrier",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«sum»(v, w)) = X.mul(f(v), f(w))",
		},
		Conclusion: "subgroup(X, «H») ∧ " +
			"abelian_group_on(«A») ∧ " +
			"finite(«A».carrier) ∧ " +
			"group_homomorphism(«A», X, λz:num. z)",
		Abbrev: Abbrev{
			{Name: "ideal", Text: "batch_digit_ideal(E, P, N, j)"},
			{Name: "H", Text: "image(f, «ideal»)"},
			{Name: "A", Text: "restrict_group(X, «H»)"},
			{Name: "zero", Text: "λi:num. complex_of_real(&0)"},
			{Name: "sum", Text: "λu v:(num → complex). λi:num. u(i) + v(i)"},
			{Name: "negative", Text: "λv:(num → complex). λi:num. complex_of_real(&0) - v(i)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, j *Expr[Nat],
		X *Expr[GroupOps[Nat]],
		f *Arrow[Fun[Nat, Complex], Nat],
		host, abelian, finite, rangeIn, additive Fact,
	) {
		ideal := a.TermAs[Set[Fun[Nat, Complex]]]("«ideal»")
		H := a.TermAs[Set[Nat]]("«H»")
		zero := a.TermAs[Fun[Nat, Complex]]("«zero»")
		ambient := abelian_group.GroupOn.Read(abelian)
		domain := a.Have(
			"Each ideal element is a batch vector whose code lies in X",
			"∀v:(num → complex). v ∈ «ideal» ⇒ v ∈ batch_vectors(E, N) ∧ f(v) ∈ X.carrier",
			Simp(Fwd(BatchDigitIdealDef)),
			By(rangeIn, set_image.ImageSubsetIff))
		zeroIn := a.Have(
			"The zero vector is integral and vanishes at every digit",
			"«zero» ∈ «ideal»",
			Simp(Fwd(BatchDigitIdealDef), Fwd(BatchVectorsDef)),
			By(
				host,
				number_field_places.HostComplexArithmetic.At(E),
				number_field_places.IntegersCommRing.At(E),
				comm_ring.ZeroIn.At(a.TermAs[RingOps[Complex]]("nf_integers(E)"))))
		identity := a.Have(
			"The code of zero is the identity of X",
			"f(«zero») = X.one",
			Derive(func(b *Argument) {
				double := b.Have(
					"Adding zero to itself gives zero coordinatewise",
					"«sum»(«zero», «zero») = «zero»",
					Funext(),
					ByArith())
				b.Show(
					"Additivity makes the code idempotent, so it is the identity",
					By(
						double,
						zeroIn,
						domain.At(zero),
						additive.At(zero, zero),
						group.IdempotentIsOneOn.Read(ambient).AsFact().At(f.Apply(zero))))
			}))
		subset := a.Have(
			"The ideal maps into the ambient group",
			"«H» ⊆ X.carrier",
			By(domain, set_image.ImageSubsetIff))
		subgroup := a.Have(
			"The image is a subgroup of X",
			"subgroup(X, «H»)",
			Simp(Fwd(group.SubgroupDef)),
			SplitConjAll(
				Case(
					"All its elements belong to X",
					By(subset)),
				Case(
					"Zero represents the identity",
					By(Normalized, identity, zeroIn, set_image.FunInImage.At(f, ideal, zero))),
				Case(
					"A sum of representatives represents the product",
					Simp(Fwd(set_image.ForallInImagePair)),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Complex]]("x")
						y := b.FixAs[Fun[Nat, Complex]]("y")
						both := b.Assume()
						sum := b.TermAs[Fun[Nat, Complex]]("«sum»(x, y)")
						b.Show(
							"The sum belongs to the ideal and its code is the product",
							By(
								Normalized,
								host,
								both,
								domain.At(x),
								domain.At(y),
								additive.At(x, y),
								BatchDigitIdealAdditive.At(E, P, N, j, x, y),
								set_image.FunInImage.At(f, ideal, sum)))
					})),
				Case(
					"A negative representative gives the inverse",
					Simp(Fwd(set_image.ForallInImage)),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Complex]]("x")
						inIdeal := b.Assume()
						negative := b.TermAs[Fun[Nat, Complex]]("«negative»(x)")
						negativeIn := b.Have(
							"Subtracting the representative from zero stays in the ideal",
							"«negative»(x) ∈ «ideal»",
							By(host, inIdeal, zeroIn, BatchDigitIdealAdditive.At(E, P, N, j, zero, x)))
						cancel := b.Have(
							"The two vectors cancel in each coordinate",
							"«sum»(«negative»(x), x) = «zero»",
							Funext(),
							StripQuant(),
							ByArith())
						inverse := b.Have(
							"The codes multiply to the identity, so the first is the inverse of the second",
							"f(«negative»(x)) = X.inv(f(x))",
							By(
								cancel,
								identity,
								inIdeal,
								negativeIn,
								domain.At(x),
								domain.At(negative),
								additive.At(negative, x),
								group.InvUniqueOn.Read(ambient).AsFact().At(f.Apply(negative), f.Apply(x))))
						b.Show(
							"The inverse therefore belongs to the image",
							By(inverse, negativeIn, set_image.FunInImage.At(f, ideal, negative)))
					}))))
		restricted := a.Have(
			"The restricted group inherits commutativity",
			"abelian_group_on(«A»)",
			By(subgroup, abelian_group.SubgroupAbelian.Read(abelian).At(H)))
		a.Show(
			"The carrier is a subset of a finite set and inclusion preserves the restricted product",
			Simp(Fwd(group_homomorphism.GroupHomomorphism)),
			BySets(
				subgroup,
				restricted,
				finite,
				subset,
				abelian_group.GroupOn.Read(restricted),
				ambient,
				finite_set.FiniteSubset.At(H, a.TermAs[Set[Nat]]("X.carrier"))))
	}),
})}
