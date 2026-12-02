// fourier.go — the Fourier coefficients Σ_{t∈G} f(t)·χ(t) of a complex
// function f on a finite group: for any homomorphism χ into the nonzero
// complex numbers, how they change when f is translated or convolved; and, on
// a finite abelian group, summed against the conjugate characters, how they
// give f back and so determine it.

package group_fourier

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/complex/group_character"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/registry"
)

// FourierTranslation — translating a function on a finite group by a
// multiplies each of its Fourier coefficients by the character's value at a:
// t ↦ a⁻¹·t permutes the carrier, so the translated coefficient is the sum of
// f(u)·χ(a·u) over the carrier, and χ(a·u) = χ(a)·χ(u) takes the factor χ(a)
// out of the sum.
var FourierTranslation = fourierTranslationThm{family.Add(registry.ProofEntry{
	Name: "FourierTranslation",
	Key:  "prop_660b1b2990460add",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f χ:(A → complex). ∀a:A.",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
			"a ∈ G.carrier",
		},
		Conclusion: "Σ_{t∈G.carrier} f(G.inv(a) * t) * χ(t) = χ(a) * Σ_{t∈G.carrier} f(t) * χ(t)",
	},
		func(
			arg *Argument,
			G *Expr[GroupOps[A]],
			f, χ *Arrow[A, Complex],
			a *Expr[A],
			finite, hom, aIn Fact,
		) {
			carrier := arg.TermAs[Set[A]]("G.carrier")
			complexAdd := arg.TermAs[Op[Complex]]("complex_add")
			addition := comm_ring.MonoidalAdd.Read(complex_field.CommRing)
			isGroup := group_homomorphism.Source.Read(hom)
			termwise := arg.Have(
				"at each point u of the carrier the factor χ(a) comes out of the summand",
				"∀u:A. u ∈ G.carrier ⇒ f(u) * χ(a * u) = χ(a) * (f(u) * χ(u))",
				Derive(func(b *Argument) {
					u := b.FixAs[A]("u")
					uIn := b.Assume()
					b.Show(
						"χ carries a·u to χ(a)·χ(u), and both sides are multiplied by f(u)",
						ByArith(hom, aIn, uIn, Scaled(f.Apply(u), group_character.CharacterMul.At(G, χ, a, u))))
				}))
			arg.Show(
				"the translated coefficient is χ(a) times the coefficient",
				CalcEq(
					Leg(
						arg.TermAs[Complex]("Σ_{u∈G.carrier} f(u) * χ(a * u)"),
						"t ↦ a⁻¹·t permutes the carrier, u ↦ a·u taking each point back",
						By(
							aIn,
							monoidal.Reindex.At(
								complexAdd,
								carrier,
								carrier,
								arg.TermAs[Fun[A, Complex]]("λt:A. f(G.inv(a) * t) * χ(t)"),
								arg.TermAs[Fun[A, Complex]]("λu:A. f(u) * χ(a * u)"),
								arg.TermAs[Fun[A, A]]("λt:A. G.inv(a) * t"),
								arg.TermAs[Fun[A, A]]("λu:A. a * u")),
							addition,
							group.MulIn.Read(isGroup),
							group.InvIn.Read(isGroup),
							group.MulInvCancelLeftOn.Read(isGroup),
							group.InvMulCancelLeftOn.Read(isGroup))),
					Leg(
						arg.TermAs[Complex]("Σ_{u∈G.carrier} χ(a) * (f(u) * χ(u))"),
						"the summands agree at each point of the carrier",
						By(termwise, addition, monoidal.Congruence)),
					FinalLeg(
						"χ(a) comes out of the sum",
						By(
							finite,
							complex_field.ComplexSumScalar.At(
								carrier,
								χ.Apply(a),
								arg.TermAs[Fun[A, Complex]]("λt:A. f(t) * χ(t)"))))))
		}),
})}

// FourierConvolution — the Fourier coefficient of the convolution of f and g
// is the product of their coefficients: χ(t) goes into the sum over s and the
// two sums are exchanged; at a fixed s the sum over t is f(s) times the
// coefficient of g translated by s, which is χ(s) times the coefficient of g
// (FourierTranslation), and that coefficient comes out of the sum over s.
var FourierConvolution = fourierConvolutionThm{family.Add(registry.ProofEntry{
	Name: "FourierConvolution",
	Key:  "prop_25e03e9e62acbeb5",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f g χ:(A → complex).",
		Hypotheses: []string{
			"finite(G.carrier)",
			"group_homomorphism(G, field_units(complex_field_ops), χ)",
		},
		Conclusion: "Σ_{t∈G.carrier} (Σ_{s∈G.carrier} f(s) * g(G.inv(s) * t)) * χ(t) = " +
			"(Σ_{s∈G.carrier} f(s) * χ(s)) * Σ_{t∈G.carrier} g(t) * χ(t)",
	},
		func(a *Argument, G *Expr[GroupOps[A]], f, g, χ *Arrow[A, Complex], finite, hom Fact) {
			carrier := a.TermAs[Set[A]]("G.carrier")
			complexAdd := a.TermAs[Op[Complex]]("complex_add")
			addition := comm_ring.MonoidalAdd.Read(complex_field.CommRing)
			distributed := a.Have(
				"χ(t) goes into the sum over s, beside g",
				"∀t:A. "+
					"    (Σ_{s∈G.carrier} f(s) * g(G.inv(s) * t)) * χ(t) = "+
					"    Σ_{s∈G.carrier} f(s) * (g(G.inv(s) * t) * χ(t))",
				Derive(func(b *Argument) {
					t := b.FixAs[A]("t")
					regrouped := b.Have(
						"each summand's three factors regroup",
						"∀s:A. χ(t) * (f(s) * g(G.inv(s) * t)) = f(s) * (g(G.inv(s) * t) * χ(t))",
						b.ForEach(func(s *Expr[A]) Action { return ByArith() }))
					b.Show(
						"χ(t) comes into the sum, and its summands regroup",
						ByArith(
							finite,
							addition,
							regrouped,
							complex_field.ComplexSumScalar.At(
								carrier, χ.Apply(t), b.TermAs[Fun[A, Complex]]("λs:A. f(s) * g(G.inv(s) * t)")),
							monoidal.Congruence.At(
								complexAdd,
								carrier,
								b.TermAs[Fun[A, Complex]]("λs:A. χ(t) * (f(s) * g(G.inv(s) * t))"),
								b.TermAs[Fun[A, Complex]]("λs:A. f(s) * (g(G.inv(s) * t) * χ(t))"))))
				}))
			translated := a.Have(
				"at each point s of the carrier the sum over t is f(s) times a translated coefficient of g",
				Statement{
					Binders:    "∀s:A.",
					Hypotheses: []string{"s ∈ G.carrier"},
					Conclusion: "Σ_{t∈G.carrier} f(s) * (g(G.inv(s) * t) * χ(t)) = " +
						"(Σ_{t∈G.carrier} g(t) * χ(t)) * (f(s) * χ(s))",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[A]("s")
					sIn := b.Assume()
					b.Show(
						"f(s) comes out of the sum over t, and translating g by s multiplies its coefficient by χ(s)",
						ByArith(
							finite,
							hom,
							sIn,
							FourierTranslation.At(G, g, χ, s),
							complex_field.ComplexSumScalar.At(
								carrier, f.Apply(s), b.TermAs[Fun[A, Complex]]("λt:A. g(G.inv(s) * t) * χ(t)"))))
				}))
			a.Show(
				"the coefficient of the convolution is the product of the coefficients",
				CalcEq(
					Leg(
						a.TermAs[Complex]("Σ_{t∈G.carrier} Σ_{s∈G.carrier} f(s) * (g(G.inv(s) * t) * χ(t))"),
						"χ(t) goes into the inner sum",
						By(distributed)),
					Leg(
						a.TermAs[Complex]("Σ_{s∈G.carrier} Σ_{t∈G.carrier} f(s) * (g(G.inv(s) * t) * χ(t))"),
						"the two finite sums are exchanged",
						By(
							finite,
							addition,
							monoidal.Swap.At(
								complexAdd,
								carrier,
								carrier,
								a.TermAs[Fun2[A, A, Complex]]("λt:A. λs:A. f(s) * (g(G.inv(s) * t) * χ(t))")))),
					Leg(
						a.TermAs[Complex]("Σ_{s∈G.carrier} (Σ_{t∈G.carrier} g(t) * χ(t)) * (f(s) * χ(s))"),
						"at each s the inner sum is f(s)·χ(s) times the coefficient of g",
						By(translated, addition, monoidal.Congruence)),
					FinalLeg(
						"the coefficient of g comes out of the sum over s",
						ByArith(
							finite,
							complex_field.ComplexSumScalar.At(
								carrier,
								a.TermAs[Complex]("Σ_{t∈G.carrier} g(t) * χ(t)"),
								a.TermAs[Fun[A, Complex]]("λs:A. f(s) * χ(s)"))))))
		}),
})}

// FourierInversion — on a finite abelian group a function is recovered from
// its Fourier coefficients: summed against the conjugate characters at t they
// give |G|·f(t). Taking conj(χ(t)) into each coefficient and exchanging the
// sums, the sum over the characters at a fixed s is f(s) times the sum of
// χ(s)·conj(χ(t)), which is |G| at s = t and 0 elsewhere (the second
// orthogonality relation), so the term s = t is all that is left.
var FourierInversion = fourierInversionThm{family.Add(registry.ProofEntry{
	Name: "FourierInversion",
	Key:  "prop_c17f51128569f132",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → complex). ∀t:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"t ∈ G.carrier",
		},
		Conclusion: "Σ_{χ∈{χ:(A → complex) | group_character(G, χ)}} (Σ_{s∈G.carrier} f(s) * χ(s)) * " +
			"conj(χ(t)) = " +
			"&card(G.carrier) * f(t)",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			f *Arrow[A, Complex],
			t *Expr[A],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, tIn Fact,
		) {
			carrier := a.TermAs[Set[A]]("G.carrier")
			complexAdd := a.TermAs[Op[Complex]]("complex_add")
			addition := comm_ring.MonoidalAdd.Read(complex_field.CommRing)
			T, characters := a.LetAs[Set[Fun[A, Complex]]]("T", "{χ:(A → complex) | group_character(G, χ)}")
			finiteCharacters := a.Have(
				"there are finitely many characters",
				"finite(T)",
				By(finite, characters, group_character.CharactersFinite.At(G)))
			distributed := a.Have(
				"conj(χ(t)) goes into each coefficient, beside χ(s)",
				"∀χ:(A → complex). "+
					"    (Σ_{s∈G.carrier} f(s) * χ(s)) * conj(χ(t)) = Σ_{s∈G.carrier} f(s) * (χ(s) * conj(χ(t)))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[A, Complex]]("χ")
					regrouped := b.Have(
						"each summand's three factors regroup",
						"∀s:A. conj(χ(t)) * (f(s) * χ(s)) = f(s) * (χ(s) * conj(χ(t)))",
						b.ForEach(func(s *Expr[A]) Action { return ByArith() }))
					b.Show(
						"conj(χ(t)) comes into the sum, and its summands regroup",
						ByArith(
							finite,
							addition,
							regrouped,
							complex_field.ComplexSumScalar.At(
								carrier,
								b.TermAs[Complex]("conj(χ(t))"),
								b.TermAs[Fun[A, Complex]]("λs:A. f(s) * χ(s)")),
							monoidal.Congruence.At(
								complexAdd,
								carrier,
								b.TermAs[Fun[A, Complex]]("λs:A. conj(χ(t)) * (f(s) * χ(s))"),
								b.TermAs[Fun[A, Complex]]("λs:A. f(s) * (χ(s) * conj(χ(t)))"))))
				}))
			orthogonal := a.Have(
				"at each point s of the carrier f(s) comes out of the sum "+
					"over the characters, which is |G| at s = t and 0 elsewhere",
				Statement{
					Binders:    "∀s:A.",
					Hypotheses: []string{"s ∈ G.carrier"},
					Conclusion: "Σ_{χ∈T} f(s) * (χ(s) * conj(χ(t))) = COND(s = t, f(s) * &card(G.carrier), &0)",
				},
				Derive(func(b *Argument) {
					s := b.FixAs[A]("s")
					sIn := b.Assume()
					b.Show(
						"the second orthogonality relation at s and t",
						By(
							finiteCharacters,
							characters,
							comm_ring.MulRightZero.Read(complex_field.CommRing),
							complex_field.ComplexSumScalar.At(
								T,
								f.Apply(s),
								b.TermAs[Fun[Fun[A, Complex], Complex]]("λχ:(A → complex). χ(s) * conj(χ(t))")),
							abelian,
							finite,
							sIn,
							tIn,
							group_character.CharacterSecondOrthogonality.At(G, s, t)))
				}))
			a.Show(
				"summed against the conjugate characters, the coefficients give |G|·f(t)",
				CalcEq(
					Leg(
						a.TermAs[Complex]("Σ_{χ∈T} Σ_{s∈G.carrier} f(s) * (χ(s) * conj(χ(t)))"),
						"conj(χ(t)) goes into each coefficient",
						By(distributed)),
					Leg(
						a.TermAs[Complex]("Σ_{s∈G.carrier} Σ_{χ∈T} f(s) * (χ(s) * conj(χ(t)))"),
						"the two finite sums are exchanged",
						By(
							finite,
							finiteCharacters,
							addition,
							monoidal.Swap.At(
								complexAdd,
								T,
								carrier,
								a.TermAs[Fun2[Fun[A, Complex], A, Complex]](
									"λχ:(A → complex). λs:A. f(s) * (χ(s) * conj(χ(t)))")))),
					Leg(
						a.TermAs[Complex]("Σ_{s∈G.carrier} COND(s = t, f(s) * &card(G.carrier), &0)"),
						"at each s the sum over the characters is the second orthogonality relation",
						By(orthogonal, addition, monoidal.Congruence)),
					FinalLeg(
						"only the term s = t is left",
						ByArith(
							tIn,
							addition,
							comm_ring.NeutralAdd.Read(complex_field.CommRing),
							monoidal.Delta.At(
								complexAdd,
								carrier,
								a.TermAs[Fun[A, Complex]]("λs:A. f(s) * &card(G.carrier)"),
								t)))))
		}),
})}

// FourierUniqueness — a function on a finite abelian group whose Fourier
// coefficients all vanish is zero on the group: at a point t the inversion
// formula's left side is a sum of zeros, so |G|·f(t) = 0, and |G| is not 0.
var FourierUniqueness = fourierUniquenessThm{family.Add(registry.ProofEntry{
	Name: "FourierUniqueness",
	Key:  "prop_5771ab5b61ee200d",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀f:(A → complex). ∀t:A.",
		Hypotheses: []string{
			"abelian_group_on(G)",
			"finite(G.carrier)",
			"∀χ:(A → complex). group_character(G, χ) ⇒ Σ_{s∈G.carrier} f(s) * χ(s) = &0",
			"t ∈ G.carrier",
		},
		Conclusion: "f(t) = &0",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			f *Arrow[A, Complex],
			t *Expr[A],
			abelian abelian_group.AbelianGroupFact[on.G],
			finite, coefficientsVanish, tIn Fact,
		) {
			addition := comm_ring.MonoidalAdd.Read(complex_field.CommRing)
			zeroTerms := a.Have(
				"each term of the inversion sum at t has a vanishing coefficient",
				"∀χ:(A → complex). group_character(G, χ) ⇒ (Σ_{s∈G.carrier} f(s) * χ(s)) * conj(χ(t)) = &0",
				Derive(func(b *Argument) {
					χ := b.FixAs[Fun[A, Complex]]("χ")
					character := b.Assume()
					b.Show(
						"the coefficient of f at χ is 0",
						ByArith(character, coefficientsVanish.At(χ)))
				}))
			vanishing := a.Have(
				"so the inversion sum at t is 0",
				"Σ_{χ∈{χ:(A → complex) | group_character(G, χ)}} (Σ_{s∈G.carrier} f(s) * χ(s)) * conj(χ(t)) = &0",
				By(
					zeroTerms,
					comm_ring.NeutralAdd.Read(complex_field.CommRing),
					monoidal.EqNeutral.Read(addition).At(
						a.TermAs[Set[Fun[A, Complex]]]("{χ:(A → complex) | group_character(G, χ)}"),
						a.TermAs[Fun[Fun[A, Complex], Complex]](
							"λχ:(A → complex). (Σ_{s∈G.carrier} f(s) * χ(s)) * conj(χ(t))"))))
			a.Show(
				"that sum is |G|·f(t) by inversion, and a finite group has at least one element",
				ByArith(
					finite,
					tIn,
					vanishing,
					FourierInversion.At(G, f, t),
					finite_group.CarrierCardPositive.Read(abelian_group.GroupOn.Read(abelian))))
		}),
})}
