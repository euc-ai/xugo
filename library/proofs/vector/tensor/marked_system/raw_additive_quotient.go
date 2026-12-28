package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// BatchAdditiveQuotient makes the codes of additive classes an abelian
// group. The difference of two sums is a sum of differences in the
// kernel, so addition on the image is independent of representatives.
var BatchAdditiveQuotient = batchAdditiveQuotientThm{family.Add(registry.ProofEntry{
	Name: "BatchAdditiveQuotient",
	Key:  "prop_73c31aab258a4d9e",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀N:num. ∀J:set(num → complex). ∀f:((num → complex) → num).",
		Hypotheses: []string{
			"nf_host(E)",
			"∀u v:(num → complex). u ∈ J ∧ v ∈ J ⇒ «sum»(u, v) ∈ J",
			"∀v w:(num → complex). " +
				"    v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ (f(v) = f(w) ⇔ «diff»(v, w) ∈ J)",
		},
		Conclusion: "∃X:group_ops(num). " +
			"    abelian_group_on(X) ∧ " +
			"    X.carrier = «codes» ∧ " +
			"    (∀v w:(num → complex). " +
			"        v ∈ batch_vectors(E, N) ∧ w ∈ batch_vectors(E, N) ⇒ f(«sum»(v, w)) = X.mul(f(v), f(w)))",
		Abbrev: Abbrev{
			{Name: "sum", Text: "λu v:(num → complex). λi:num. u(i) + v(i)"},
			{Name: "diff", Text: "λu v:(num → complex). λi:num. u(i) - v(i)"},
			{Name: "zero", Text: "λi:num. complex_of_real(&0)"},
			{Name: "codes", Text: "image(f, batch_vectors(E, N))"},
			{Name: "rep", Text: "inverse_on(batch_vectors(E, N), f)"},
			{Name: "negative", Text: "λx:num. «diff»(«zero», «rep»(x))"},
			{Name: "quotient", Text: "mk_group(m, f(«zero»), λx:num. f(«negative»(x)), «codes»)"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		N *Expr[Nat], J *Expr[Set[Fun[Nat, Complex]]],
		f *Arrow[Fun[Nat, Complex], Nat],
		host, stable, classes Fact,
	) {
		// Level zero is independent of the set used for the order test.
		P := a.TermAs[Set[Complex]]("nf_integers(E).carrier")
		vectors := a.TermAs[Set[Fun[Nat, Complex]]]("batch_vectors(E, N)")
		zero := a.TermAs[Fun[Nat, Complex]]("«zero»")
		closed := a.Have(
			"All batch vectors lie at level zero, so sums and differences are again batch vectors",
			Statement{
				Binders:    "∀u v:(num → complex).",
				Hypotheses: []string{"u ∈ batch_vectors(E, N)", "v ∈ batch_vectors(E, N)"},
				Conclusion: "«sum»(u, v) ∈ batch_vectors(E, N) ∧ «diff»(u, v) ∈ batch_vectors(E, N)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[Nat, Complex]]("u")
				v := b.FixAs[Fun[Nat, Complex]]("v")
				both := b.Assume()
				b.Show(
					"Use the additive closure of that level",
					By(
						Normalized,
						host,
						both,
						BatchDigitIdealZero.At(E, P, N),
						BatchDigitIdealAdditive.At(E, P, N, b.TermAs[Nat]("0"), u, v)))
			}))
		zeroIn := a.Have(
			"The zero vector has integral entries and zero tail",
			"«zero» ∈ batch_vectors(E, N)",
			Simp(Fwd(BatchVectorsDef)),
			By(
				host,
				number_field_places.HostComplexArithmetic.At(E),
				number_field_places.IntegersCommRing.At(E),
				comm_ring.ZeroIn.At(a.TermAs[RingOps[Complex]]("nf_integers(E)"))))
		congruent := a.Have(
			"The code of a sum depends only on the two input codes",
			Statement{
				Binders: "∀v w v' w':(num → complex).",
				Hypotheses: []string{
					"v ∈ batch_vectors(E, N)",
					"w ∈ batch_vectors(E, N)",
					"v' ∈ batch_vectors(E, N)",
					"w' ∈ batch_vectors(E, N)",
					"f(v) = f(v')",
					"f(w) = f(w')",
				},
				Conclusion: "f(«sum»(v, w)) = f(«sum»(v', w'))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Complex]]("v")
				w := b.FixAs[Fun[Nat, Complex]]("w")
				vPrime := b.FixAs[Fun[Nat, Complex]]("v'")
				wPrime := b.FixAs[Fun[Nat, Complex]]("w'")
				same := b.Assume()
				rearrange := b.Have(
					"The difference of the sums is the sum of the two differences",
					"«diff»(«sum»(v, w), «sum»(v', w')) = «sum»(«diff»(v, v'), «diff»(w, w'))",
					Funext(),
					StripQuant(),
					ByArith())
				difference := b.Have(
					"The sum of the two differences lies in the kernel",
					"«diff»(«sum»(v, w), «sum»(v', w')) ∈ J",
					rearrange.Rw(),
					By(
						same,
						classes.At(v, vPrime),
						classes.At(w, wPrime),
						stable.At(
							b.TermAs[Fun[Nat, Complex]]("«diff»(v, v')"),
							b.TermAs[Fun[Nat, Complex]]("«diff»(w, w')"))))
				b.Show(
					"The two sums therefore represent the same class",
					By(
						difference,
						same,
						closed.At(v, w),
						closed.At(vPrime, wPrime),
						classes.At(b.TermAs[Fun[Nat, Complex]]("«sum»(v, w)"),
							b.TermAs[Fun[Nat, Complex]]("«sum»(v', w')"))))
			}))
		represent := a.Have(
			"Each code has a chosen batch vector mapping back to it",
			"∀x:num. x ∈ «codes» ⇒ «rep»(x) ∈ batch_vectors(E, N) ∧ f(«rep»(x)) = x",
			By(functions.InverseOnIn, functions.InverseOnRight))
		_, sumOnCodes := a.LetAs[Fun2[Nat, Nat, Nat]]("m", "λx y:num. f(«sum»(«rep»(x), «rep»(y)))")
		additive := a.Have(
			"Adding the chosen representatives realizes addition of arbitrary representatives",
			Statement{
				Binders:    "∀v w:(num → complex).",
				Hypotheses: []string{"v ∈ batch_vectors(E, N)", "w ∈ batch_vectors(E, N)"},
				Conclusion: "f(«sum»(v, w)) = m(f(v), f(w))",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[Fun[Nat, Complex]]("v")
				w := b.FixAs[Fun[Nat, Complex]]("w")
				both := b.Assume()
				b.Show(
					"Replace each input by the representative of its code",
					sumOnCodes.Rw(),
					By(
						both,
						represent.At(f.Apply(v)),
						represent.At(f.Apply(w)),
						congruent.At(
							v, w, b.TermAs[Fun[Nat, Complex]]("«rep»(f(v))"), b.TermAs[Fun[Nat, Complex]]("«rep»(f(w))")),
						set_image.FunInImage.At(f, vectors, v),
						set_image.FunInImage.At(f, vectors, w)))
			}))
		X := a.TermAs[GroupOps[Nat]]("«quotient»")
		a.Take(X)
		laws := a.Have(
			"The code of zero and the codes of negatives supply the group structure",
			"group_on(«quotient»)",
			Unfold(group.GroupOn),
			SplitConjAll(
				Case(
					"The identity belongs to the image",
					By(zeroIn, set_image.FunInImage)),
				Case(
					"Products encode sums of batch vectors",
					sumOnCodes.Rw(),
					By(represent, closed, set_image.FunInImage)),
				Case(
					"Inverses encode differences from zero",
					By(zeroIn, represent, closed, set_image.FunInImage)),
				Case(
					"Addition of codes is associative",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						y := b.FixAs[Nat]("y")
						z := b.FixAs[Nat]("z")
						codes := b.Assume()
						u := b.TermAs[Fun[Nat, Complex]]("«rep»(x)")
						v := b.TermAs[Fun[Nat, Complex]]("«rep»(y)")
						w := b.TermAs[Fun[Nat, Complex]]("«rep»(z)")
						assoc := b.Have(
							"The representatives associate coordinate by coordinate",
							"«sum»(«rep»(x), «sum»(«rep»(y), «rep»(z))) = «sum»(«sum»(«rep»(x), «rep»(y)), «rep»(z))",
							Funext(),
							StripQuant(),
							ByArith())
						b.Show(
							"Encode the same triple sum in both orders of evaluation",
							CalcEq(
								Leg(
									b.TermAs[Nat]("f(«sum»(«rep»(x), «sum»(«rep»(y), «rep»(z))))"),
									"First add the last two representatives",
									By(
										codes,
										represent.At(x),
										represent.At(y),
										represent.At(z),
										closed.At(v, w),
										additive.At(v, w),
										additive.At(u, b.TermAs[Fun[Nat, Complex]]("«sum»(«rep»(y), «rep»(z))")))),
								FinalLeg(
									"Regroup and add the first two instead",
									assoc.Rw(),
									By(
										codes,
										represent.At(x),
										represent.At(y),
										represent.At(z),
										closed.At(u, v),
										additive.At(u, v),
										additive.At(b.TermAs[Fun[Nat, Complex]]("«sum»(«rep»(x), «rep»(y))"), w)))))
					})),
				Case(
					"The code of zero acts as a left identity",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						code := b.Assume()
						identity := b.Have(
							"Adding zero leaves the representative unchanged",
							"«sum»(«zero», «rep»(x)) = «rep»(x)",
							Funext(),
							StripQuant(),
							ByArith())
						b.Show(
							"Encode the unchanged vector",
							By(
								code,
								zeroIn,
								identity,
								represent.At(x),
								additive.At(zero, b.TermAs[Fun[Nat, Complex]]("«rep»(x)"))))
					})),
				Case(
					"The code of the negative is a left inverse",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						code := b.Assume()
						v := b.TermAs[Fun[Nat, Complex]]("«rep»(x)")
						cancel := b.Have(
							"The negative cancels its representative",
							"«sum»(«negative»(x), «rep»(x)) = «zero»",
							Funext(),
							StripQuant(),
							ByArith())
						b.Show(
							"The sum thus has the code of zero",
							By(
								code,
								zeroIn,
								cancel,
								represent.At(x),
								closed.At(zero, v),
								additive.At(b.TermAs[Fun[Nat, Complex]]("«negative»(x)"), v)))
					}))))
		commute := a.Have(
			"The operation on codes is commutative",
			"∀x y:num. m(x, y) = m(y, x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				b.Do(sumOnCodes.Rw())
				swap := b.Have(
					"Reversing the two representatives preserves their sum",
					"«sum»(«rep»(x), «rep»(y)) = «sum»(«rep»(y), «rep»(x))",
					Funext(),
					StripQuant(),
					ByArith())
				b.Show(
					"The two sums have the same code",
					By(swap))
			}))
		a.Show(
			"The image is an abelian group with additive coding map",
			SplitConjAll(
				Case(
					"The group law commutes",
					By(laws, commute, abelian_group.AbelianGroupOn.At(X))),
				Case(
					"The carrier consists of the attained codes",
					By(group.GroupCarrierDef)),
				Case(
					"The group operation encodes vector addition",
					By(additive, group.GroupMulDef))))
	}),
})}
