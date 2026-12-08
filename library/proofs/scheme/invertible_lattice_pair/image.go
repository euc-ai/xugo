// image.go — lattice pairs carried along a map of the field: the
// transport of a pair, chart by chart, and what it keeps — a scaled pair,
// a product of pairs, a power, distinct pairs, an invertible pair — and the
// permutation of the invertible pairs by a ring automorphism of the
// field that keeps the two charts and their overlap; and a pair that is a
// multiple of its own transport along an automorphism of a subfield,
// unwound along the powers of the automorphism.

package invertible_lattice_pair

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// LatticePairImageDef — `lattice_pair_image(f, N)`: the pair of the images
// of the two chart modules of N under f.
var LatticePairImageDef = latticePairImageDefThm{family.Define(registry.DefEntry{
	Name:  "LatticePairImageDef",
	Key:   "prop_b459d66948205e75",
	Const: "lattice_pair_image",
	Type:  "(A → B) → prod(set(A), set(A)) → prod(set(B), set(B))",
	Equations: []string{
		"∀f:(A → B). ∀N:prod(set(A), set(A)). " +
			"    lattice_pair_image(f, N) = (image(f, fst(N)), image(f, snd(N)))",
	},
	Reading: "The transport of a pair along a map of the field. For a field " +
		"automorphism that keeps the two charts it carries invertible pairs to " +
		"invertible pairs and a · N to f(a) · f(N), so image(lattice_pair_image(f)) " +
		"carries the class of N to the class of f(N). Nothing is asked of f here.",
})}

// ChartAutomorphismDef — `chart_automorphism(L, A₀, A₁, A₀₁, f)`: f is a
// ring automorphism of the field L that carries each chart and their
// overlap onto itself.
var ChartAutomorphismDef = chartAutomorphismDefThm{family.Define(registry.DefEntry{
	Name:  "ChartAutomorphismDef",
	Key:   "prop_2c930b63dd889e7d",
	Const: "chart_automorphism",
	Type:  "field_ops(A) → set(A) → set(A) → set(A) → (A → A) → bool",
	Equations: []string{
		"∀L:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀f:(A → A). " +
			"    chart_automorphism(L, A₀, A₁, A₀₁, f) ⇔ " +
			"    ring_isomorphism(field_ring(L), field_ring(L), f) ∧ " +
			"    image(f, A₀) = A₀ ∧ " +
			"    image(f, A₁) = A₁ ∧ " +
			"    image(f, A₀₁) = A₀₁",
	},
	Reading: "The automorphisms of a curve over the line that a chart description " +
		"sees: f keeps the field operations, is a bijection of the field, and maps each " +
		"chart and the overlap onto itself, so it carries lattice pairs over the charts " +
		"to lattice pairs over them. The Frobenius of the geometric curve is one.",
})}

// ChartAutomorphismParts — what a chart automorphism gives: a ring
// homomorphism of the field, one-to-one on it and onto it, carrying the
// nonzero elements onto themselves and each chart and the overlap onto
// itself.
var ChartAutomorphismParts = chartAutomorphismPartsThm{family.Add(registry.ProofEntry{
	Name: "ChartAutomorphismParts",
	Key:  "prop_b0412c27ca1fb5ad",
	Build: ChartAutomorphismDef.Entry().Law(
		"ring_homomorphism(field_ring(L), field_ring(L), f) ∧ "+
			"injective_on(L.carrier, f) ∧ "+
			"image(f, L.carrier) = L.carrier ∧ "+
			"image(f, L.carrier ∖ {L.zero}) = L.carrier ∖ {L.zero} ∧ "+
			"image(f, A₀) = A₀ ∧ "+
			"image(f, A₁) = A₁ ∧ "+
			"image(f, A₀₁) = A₀₁",
		func(a *Argument, automorphism Fact) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			f := a.TermAs[Fun[A, A]]("f")
			a.Show(
				"a ring isomorphism of the field is a bijective homomorphism, and it keeps the nonzero elements",
				By(
					automorphism,
					ChartAutomorphismDef,
					ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, f),
					ring_homomorphism.IsomorphismNonzeroImage.At(fieldRing, fieldRing, f)))
		}),
})}

// LatticePairImageComponents — the charts of a transported pair are the
// images of the charts.
var LatticePairImageComponents = latticePairImageComponentsThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageComponents",
	Key:  "prop_bb97cf9f90102203",
	Build: family.Theorem(
		"∀f:(A → B). ∀N:prod(set(A), set(A)). "+
			"    fst(lattice_pair_image(f, N)) = image(f, fst(N)) ∧ "+
			"    snd(lattice_pair_image(f, N)) = image(f, snd(N))",
		func(a *Argument, f *Arrow[A, B], N *Expr[Prod[Set[A], Set[A]]]) {
			first, second := a.TermAs[Set[B]]("image(f, fst(N))"), a.TermAs[Set[B]]("image(f, snd(N))")
			a.Show(
				"the transport is the pair of the two images, whose components they are",
				By(LatticePairImageDef.At(f, N), pairs.Fst.At(first, second), pairs.Snd.At(first, second)))
		}),
})}

// LatticePairImageScale — a ring endomorphism of the field carries a
// scaled pair to its transport scaled by the image of the scalar: on
// each chart module, the image of a · x is f(a) · f(x).
var LatticePairImageScale = latticePairImageScaleThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageScale",
	Key:  "prop_d47722afa316ba39",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀a:A. ∀M:prod(set(A), set(A)).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"a ∈ L.carrier",
			"fst(M) ⊆ L.carrier",
			"snd(M) ⊆ L.carrier",
		},
		Conclusion: "lattice_pair_image(f, lattice_pair_scale(L.mul, a, M)) = " +
			"lattice_pair_scale(L.mul, f(a), lattice_pair_image(f, M))",
	},
		func(
			arg *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			a *Expr[A],
			M *Expr[Prod[Set[A], Set[A]]],
			hom, scalarIn, first, second Fact,
		) {
			components := arg.Have(
				"multiplication by the scalar commutes with f on subsets of the field",
				"∀S:set(A). S ⊆ L.carrier ⇒ image(f, image(L.mul(a), S)) = image(L.mul(f(a)), image(f, S))",
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("S")
					inside := b.Assume()
					b.Show(
						"f carries a · x to f(a) · f(x) at each point x of S",
						BySets(scalarIn, inside, ring_homomorphism.MapMul.Read(hom).AsFact().At(a)))
				}))
			arg.Show(
				"apply the subset equality to the two chart modules",
				Simp(Fwd(LatticePairScaleDef), Fwd(LatticePairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(first, second, components))
		}),
})}

// LatticePairImageMul — a ring endomorphism of the field that carries
// each chart onto itself commutes with the product of lattice pairs: on
// each chart it carries the product of the two modules to the product of
// their images (fractional_ideal.FractionalMulImage).
var LatticePairImageMul = latticePairImageMulThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageMul",
	Key:  "prop_f88882c78ed7d644",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁:set(A). ∀M N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"subring(field_ring(L), A₀)",
			"subring(field_ring(L), A₁)",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"fst(M) ⊆ L.carrier",
			"snd(M) ⊆ L.carrier",
			"fst(N) ⊆ L.carrier",
			"snd(N) ⊆ L.carrier",
		},
		Conclusion: "lattice_pair_image(f, «wbMul»(M, N)) = " +
			"«wbMul»(lattice_pair_image(f, M), lattice_pair_image(f, N))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			A0, A1 *Expr[Set[A]],
			M, N *Expr[Prod[Set[A], Set[A]]],
			given Fact,
		) {
			components := a.Have(
				"the products of the two chart modules transport independently",
				"image(f, fractional_mul(field_ring(L), A₀, fst(M), fst(N))) = "+
					"fractional_mul(field_ring(L), A₀, image(f, fst(M)), image(f, fst(N))) ∧ "+
					"image(f, fractional_mul(field_ring(L), A₁, snd(M), snd(N))) = "+
					"fractional_mul(field_ring(L), A₁, image(f, snd(M)), image(f, snd(N)))",
				By(
					given,
					fractional_ideal.FractionalMulImage.Read(L).At(
						f,
						A0,
						a.TermAs[Set[A]]("fst(M)"),
						a.TermAs[Set[A]]("fst(N)")),
					fractional_ideal.FractionalMulImage.Read(L).At(
						f,
						A1,
						a.TermAs[Set[A]]("snd(M)"),
						a.TermAs[Set[A]]("snd(N)"))))
			a.Show(
				"read the product and the transport on each chart",
				Simp(Fwd(LatticePairMulDef), Fwd(LatticePairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(components))
		}),
})}

// LatticePairImagePow — a ring endomorphism of the field that carries each
// chart onto itself commutes with the powers of an invertible pair of two
// biaffine charts: by induction on the exponent, the powers staying
// invertible, so in the field, and each further factor transported by
// LatticePairImageMul.
var LatticePairImagePow = latticePairImagePowThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImagePow",
	Key:  "prop_c634bf044078482",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀t:A. ∀I:prod(set(A), set(A)). ∀l:num.",
		Hypotheses: []string{
			"A₀₁ ⊆ L.carrier",
			"biaffine(«wbRing»(A₀₁), A₀, A₁, t, L.inv(t))",
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"«wbInvertible»(I)",
		},
		Conclusion: "lattice_pair_image(f, «power»(I, l)) = «power»(lattice_pair_image(f, I), l)",
		Abbrev: Abbrev{
			{Name: "power", Text: "monoid_pow(«wbMul», (A₀, A₁))"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			A0, A1, A01 *Expr[Set[A]],
			t *Expr[A],
			I *Expr[Prod[Set[A], Set[A]]],
			data Fact,
		) {
			charts := a.Have(
				"both affine charts are subrings of L",
				"subring(field_ring(L), A₀) ∧ subring(field_ring(L), A₁)",
				By(data, ChartRingsInField.Read(L).At(A0, A1, A01, t)))
			monoid := a.Have(
				"the invertible lattice pairs form a commutative monoid",
				"comm_monoid_on({N:prod(set(A), set(A)) | «wbInvertible»(N)}, «wbMul», (A₀, A₁))",
				By(data, InvertiblePairsCommMonoid.Read(L).At(A0, A1, A01, t)))
			bounds := a.Have(
				"the two components of I lie in L",
				"fst(I) ⊆ L.carrier ∧ snd(I) ⊆ L.carrier",
				By(data, InvertibleChartsInField.Read(L).At(A0, A1, A01, I)))
			fixed := a.Have(
				"transport fixes the structure pair",
				"lattice_pair_image(f, (A₀, A₁)) = (A₀, A₁)",
				Simp(Fwd(LatticePairImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(Normalized, data))
			l := a.FixAs[Nat]("l")
			a.Induct(l)
			a.Base(
				"the zeroth power is the structure pair",
				By(fixed, comm_monoid.MonoidPowDef.Inst[Prod[Set[A], Set[A]]]()))
			a.Step(
				"transport one more factor of I",
				func(b *Argument, ih Fact) {
					power := b.TermAs[Prod[Set[A], Set[A]]]("«power»(I, l)")
					invertible := b.Have(
						"the preceding power is invertible",
						"«wbInvertible»(«power»(I, l))",
						BySets(data, comm_monoid.PowIn.Read(monoid).AsFact().At(I, l)))
					inside := b.Have(
						"its two charts lie in L",
						"fst(«power»(I, l)) ⊆ L.carrier ∧ snd(«power»(I, l)) ⊆ L.carrier",
						By(data, invertible, InvertibleChartsInField.Read(L).At(A0, A1, A01, power)))
					product := b.Have(
						"transport multiplies the images of I and its preceding power",
						"lattice_pair_image(f, «wbMul»(I, «power»(I, l))) = "+
							"«wbMul»(lattice_pair_image(f, I), lattice_pair_image(f, «power»(I, l)))",
						By(data, charts, bounds, inside, LatticePairImageMul.Read(L).At(f, A0, A1, I, power)))
					b.Show(
						"the recursive product now has the asserted power",
						Simp(Fwd(comm_monoid.MonoidPowDef.Inst[Prod[Set[A], Set[A]]]())),
						By(product, ih))
				})
		}),
})}

// LatticePairImageInjective — a map one-to-one on a set s transports
// distinct pairs of subsets of s to distinct pairs: equal transports
// have equal images chart by chart, and a map one-to-one on s tells
// apart subsets of s by their images (set_image.InjectiveOnImage).
var LatticePairImageInjective = latticePairImageInjectiveThm{family.Add(registry.ProofEntry{
	Name: "LatticePairImageInjective",
	Key:  "prop_43dd7fb1f03069e2",
	Build: family.Theorem(Statement{
		Binders: "∀f:(A → B). ∀s:set(A).",
		Hypotheses: []string{
			"injective_on(s, f)",
		},
		Conclusion: "injective_on({N:prod(set(A), set(A)) | fst(N) ⊆ s ∧ snd(N) ⊆ s}, " +
			"    lattice_pair_image(f))",
	},
		func(a *Argument, f *Arrow[A, B], s *Expr[Set[A]], injective Fact) {
			subsets := a.Have(
				"f tells apart subsets of s by their images",
				"∀u v:set(A). u ⊆ s ∧ v ⊆ s ∧ image(f, u) = image(f, v) ⇒ u = v",
				By(injective, set_image.InjectiveOnImage.At(f, s)))
			a.Show(
				"equal transports have equal images on each chart, so equal charts",
				Simp(Fwd(functions.InjectiveOnDef), Fwd(LatticePairImageDef)),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Prod[Set[A], Set[A]]]("x"), b.FixAs[Prod[Set[A], Set[A]]]("y")
					equal := b.Assume()
					b.Show(
						"the first charts agree, the second charts agree, so the pairs do",
						By(
							equal,
							subsets.At(b.TermAs[Set[A]]("fst(x)"), b.TermAs[Set[A]]("fst(y)")),
							subsets.At(b.TermAs[Set[A]]("snd(x)"), b.TermAs[Set[A]]("snd(y)")),
							pairs.PairEq.At(
								b.TermAs[Set[B]]("image(f, fst(x))"),
								b.TermAs[Set[B]]("image(f, snd(x))"),
								b.TermAs[Set[B]]("image(f, fst(y))"),
								b.TermAs[Set[B]]("image(f, snd(y))")),
							pairs.PairEta.At(x),
							pairs.PairEta.At(y)))
				}))
		}),
})}

// InvertiblePairImage — a ring endomorphism of the field that carries the
// two charts and their overlap onto themselves carries an invertible pair
// to an invertible pair: each chart module goes to an invertible
// fractional ideal of its chart (fractional_ideal.InvertibleImage), and
// their common span over the overlap goes to the span of each image
// (fractional_ideal.SpanImage), so the images glue to a lattice pair.
var InvertiblePairImage = invertiblePairImageThm{family.Add(registry.ProofEntry{
	Name: "InvertiblePairImage",
	Key:  "prop_ef3fb7e0fef6ec08",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A). ∀N:prod(set(A), set(A)).",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(L), field_ring(L), f)",
			"subring(field_ring(L), A₀)",
			"subring(field_ring(L), A₁)",
			"subring(field_ring(L), A₀₁)",
			"image(f, A₀) = A₀",
			"image(f, A₁) = A₁",
			"image(f, A₀₁) = A₀₁",
			"«wbInvertible»(N)",
		},
		Conclusion: "«wbInvertible»(lattice_pair_image(f, N))",
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			A0, A1, A01 *Expr[Set[A]],
			datum Fact,
			N *Expr[Prod[Set[A], Set[A]]],
			invertible Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			first, second := a.TermAs[Set[A]]("fst(N)"), a.TermAs[Set[A]]("snd(N)")
			firstImage, secondImage :=
				a.TermAs[Set[A]]("image(f, fst(N))"), a.TermAs[Set[A]]("image(f, snd(N))")
			charts := a.Conjuncts(
				a.Unfolded(invertible, InvertibleLatticePairDef),
				"fst(N) is an invertible fractional ideal of A₀",
				"snd(N) one of A₁",
				"N is a lattice pair over A₀₁")
			lattice := a.Have(
				"the two chart modules have one span over the overlap",
				"module_on(«wbRing»(A₀₁), «wbField») ∧ "+
					"submodule(«wbRing»(A₀), «wbField», fst(N)) ∧ "+
					"submodule(«wbRing»(A₁), «wbField», snd(N)) ∧ "+
					"«wbSpan»(fst(N)) = «wbSpan»(snd(N))",
				By(
					charts[2],
					At(
						lattice_pair.LatticePairDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[RingOps[A]]("«wbRing»(A₀₁)"),
						A0,
						A1,
						a.Term("«wbField»"),
						N),
					module_record.RestrictRingTwice))
			invertibleImages := a.Have(
				"f carries the two chart modules to invertible fractional ideals of their charts",
				"invertible_fractional(field_ring(L), A₀, image(f, fst(N))) ∧ "+
					"invertible_fractional(field_ring(L), A₁, image(f, snd(N)))",
				By(
					datum,
					charts[0],
					charts[1],
					fractional_ideal.InvertibleImage.Read(L).At(f, A0, first),
					fractional_ideal.InvertibleImage.Read(L).At(f, A1, second)))
			gluing := a.Have(
				"and the common span over the overlap to the span of each image",
				"«wbSpan»(image(f, fst(N))) = «wbSpan»(image(f, snd(N)))",
				By(
					datum,
					lattice,
					invertible,
					InvertibleChartsInField.Read(L).At(A0, A1, A01, N),
					fractional_ideal.SpanImage.Read(L).At(f, A01, first),
					fractional_ideal.SpanImage.Read(L).At(f, A01, second)))
			imageModules := a.Have(
				"the images are submodules over their charts",
				"submodule(«wbRing»(A₀), «wbField», image(f, fst(N))) ∧ "+
					"submodule(«wbRing»(A₁), «wbField», image(f, snd(N)))",
				By(
					invertibleImages,
					fractional_ideal.InvertibleFractionalDef.At(fieldRing, A0, firstImage),
					fractional_ideal.InvertibleFractionalDef.At(fieldRing, A1, secondImage)))
			components := LatticePairImageComponents.At(f, N)
			imageLattice := a.Have(
				"so they glue to a lattice pair over the overlap",
				"«wbPair»(lattice_pair_image(f, N))",
				By(
					lattice,
					components,
					gluing,
					imageModules,
					At(
						lattice_pair.LatticePairDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						a.TermAs[RingOps[A]]("«wbRing»(A₀₁)"),
						A0,
						A1,
						a.Term("«wbField»"),
						a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(f, N)")),
					module_record.RestrictRingTwice))
			a.Show(
				"whose two charts are invertible: an invertible pair",
				By(
					components,
					invertibleImages,
					imageLattice,
					InvertibleLatticePairDef.At(
						fieldRing,
						A0,
						A1,
						A01,
						a.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(f, N)"))))
		}),
})}

// InvertiblePairsImage — a chart automorphism of the field permutes the
// invertible pairs. It and its inverse each carry invertible pairs to
// invertible pairs (InvertiblePairImage), and the transport along the
// inverse is undone by the transport along the automorphism, chart by
// chart; so the transport carries the invertible pairs onto themselves
// (set_image.ImageEqOfSection).
var InvertiblePairsImage = invertiblePairsImageThm{family.Add(registry.ProofEntry{
	Name: "InvertiblePairsImage",
	Key:  "prop_e744fdc677aeedad",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀f:(A → A). ∀A₀ A₁ A₀₁:set(A).",
		Hypotheses: []string{
			"subring(field_ring(L), A₀)",
			"subring(field_ring(L), A₁)",
			"subring(field_ring(L), A₀₁)",
			"chart_automorphism(L, A₀, A₁, A₀₁, f)",
		},
		Conclusion: "image(lattice_pair_image(f), «invertiblePairs») = «invertiblePairs»",
		Abbrev: Abbrev{
			{Name: "invertiblePairs", Text: "{N:prod(set(A), set(A)) | «wbInvertible»(N)}"},
		},
	},
		func(
			a *Argument,
			L field.FieldFact[on.L],
			f *Arrow[A, A],
			A0, A1, A01 *Expr[Set[A]],
			firstChart, secondChart, overlap, automorphism Fact,
		) {
			fieldRing := a.TermAs[RingOps[A]]("field_ring(L)")
			carrier := a.TermAs[Set[A]]("L.carrier")
			inverse := a.TermAs[Fun[A, A]]("inverse_on(L.carrier, f)")
			transport := a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]]("lattice_pair_image(f)")
			inverseTransport := a.TermAs[Fun[Prod[Set[A], Set[A]], Prod[Set[A], Set[A]]]](
				"lattice_pair_image(inverse_on(L.carrier, f))")
			invertiblePairs := a.TermAs[Set[Prod[Set[A], Set[A]]]]("«invertiblePairs»")
			bijection := ChartAutomorphismParts.Read(automorphism)
			inverseHom := a.Have(
				"its inverse also keeps the ring operations",
				"ring_homomorphism(field_ring(L), field_ring(L), inverse_on(L.carrier, f))",
				By(
					automorphism,
					ChartAutomorphismDef.At(a.TermAs[FieldOps[A]]("L"), A0, A1, A01, f),
					ring_homomorphism.IsomorphismInverse.At(fieldRing, fieldRing, f),
					ring_homomorphism.RingIsomorphismDef.At(fieldRing, fieldRing, inverse)))
			subringsIn := a.Have(
				"the two charts and the overlap lie in the field",
				"A₀ ⊆ L.carrier ∧ A₁ ⊆ L.carrier ∧ A₀₁ ⊆ L.carrier",
				By(
					comm_ring.SubringSubset.Read(firstChart),
					comm_ring.SubringSubset.Read(secondChart),
					comm_ring.SubringSubset.Read(overlap)))
			leftInverse := a.Have(
				"the inverse undoes the automorphism on the field",
				"∀x:A. x ∈ L.carrier ⇒ inverse_on(L.carrier, f, f(x)) = x",
				By(
					bijection,
					At(functions.InverseOnLeft.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), carrier, f)))
			rightInverse := a.Have(
				"the automorphism undoes its inverse on the field",
				"∀x:A. x ∈ L.carrier ⇒ f(inverse_on(L.carrier, f, x)) = x",
				By(
					Normalized,
					bijection,
					At(functions.InverseOnRight.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), carrier, f)))
			inverseCharts := a.Have(
				"the inverse carries each chart and the overlap onto itself",
				"image(inverse_on(L.carrier, f), A₀) = A₀ ∧ "+
					"image(inverse_on(L.carrier, f), A₁) = A₁ ∧ "+
					"image(inverse_on(L.carrier, f), A₀₁) = A₀₁",
				By(
					Normalized,
					bijection,
					subringsIn,
					leftInverse,
					set_image.ImageLeftInverse.At(f, inverse, carrier, A0),
					set_image.ImageLeftInverse.At(f, inverse, carrier, A1),
					set_image.ImageLeftInverse.At(f, inverse, carrier, A01)))
			forward := a.Have(
				"the automorphism takes each invertible pair to an invertible pair",
				"∀N:prod(set(A), set(A)). «wbInvertible»(N) ⇒ «wbInvertible»(lattice_pair_image(f, N))",
				By(
					firstChart,
					secondChart,
					overlap,
					bijection,
					InvertiblePairImage.Read(L).AsFact().At(f, A0, A1, A01)))
			backward := a.Have(
				"so does its inverse",
				Statement{
					Binders: "∀N:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«wbInvertible»(N)",
					},
					Conclusion: "«wbInvertible»(lattice_pair_image(inverse_on(L.carrier, f), N))",
				},
				By(
					firstChart,
					secondChart,
					overlap,
					inverseHom,
					inverseCharts,
					InvertiblePairImage.Read(L).AsFact().At(inverse, A0, A1, A01)))
			undo := a.Have(
				"transporting along the inverse and then along the automorphism gives back an invertible pair",
				Statement{
					Binders: "∀N:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«wbInvertible»(N)",
					},
					Conclusion: "lattice_pair_image(f, lattice_pair_image(inverse_on(L.carrier, f), N)) = N",
				},
				Derive(func(b *Argument) {
					N := b.FixAs[Prod[Set[A], Set[A]]]("N")
					invertible := b.Assume()
					undoCharts := b.Have(
						"on each chart module, a subset of the field, the two images undo each other",
						"image(f, image(inverse_on(L.carrier, f), fst(N))) = fst(N) ∧ "+
							"image(f, image(inverse_on(L.carrier, f), snd(N))) = snd(N)",
						By(
							rightInverse,
							invertible,
							InvertibleChartsInField.Read(L).At(A0, A1, A01, N),
							set_image.ImageLeftInverse.At(inverse, f, carrier, b.TermAs[Set[A]]("fst(N)")),
							set_image.ImageLeftInverse.At(inverse, f, carrier, b.TermAs[Set[A]]("snd(N)"))))
					b.Show(
						"so the transport is undone chart by chart",
						By(
							undoCharts,
							LatticePairImageComponents.At(inverse, N),
							LatticePairImageDef.At(
								f, b.TermAs[Prod[Set[A], Set[A]]]("lattice_pair_image(inverse_on(L.carrier, f), N)")),
							pairs.PairEta.At(N)))
				}))
			imageIn := a.Have(
				"the transport keeps the invertible pairs",
				"image(lattice_pair_image(f), «invertiblePairs») ⊆ «invertiblePairs»",
				BySets(forward, set_image.ImageSubsetIff.At(transport, invertiblePairs, invertiblePairs)))
			inverseIn := a.Have(
				"so does the transport along the inverse",
				"image(lattice_pair_image(inverse_on(L.carrier, f)), «invertiblePairs») ⊆ «invertiblePairs»",
				BySets(backward, set_image.ImageSubsetIff.At(inverseTransport, invertiblePairs, invertiblePairs)))
			a.Show(
				"the transport along the inverse is a section of the transport, so the transport is onto",
				By(
					imageIn,
					inverseIn,
					undo,
					set_image.ImageEqOfSection.At(transport, inverseTransport, invertiblePairs, invertiblePairs)))
		}),
})}

// ScaledImagePower — for an automorphism p of a subfield G over K and a pair N
// inside G with N = a · p(N), unwinding the relation j times gives N = w · pʲ(N), w the
// twisted norm of a at j: one more step applies p to w · pʲ(N), which is
// p(w) · pʲ⁺¹(N), and multiplies by a.
var ScaledImagePower = scaledImagePowerThm{family.Add(registry.ProofEntry{
	Name: "ScaledImagePower",
	Key:  "prop_d724ce279ca2bbc0",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). " +
			"∀K G:set(A). " +
			"∀p:permutation(A). " +
			"∀a:A. " +
			"∀N:prod(set(A), set(A)). " +
			"∀j:num.",
		Hypotheses: []string{
			"subfield(L, G)",
			"p ∈ field_automorphisms(L, K, G)",
			"a ∈ G",
			"fst(N) ⊆ G",
			"snd(N) ⊆ G",
			"N = lattice_pair_scale(a, lattice_pair_image(permutation_map(p), N))",
		},
		Conclusion: "N = " +
			"lattice_pair_scale(twisted_norm(L, p, a, j), " +
			"    lattice_pair_image(permutation_map(permutation_pow(p, j)), N))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The image of a pair under p of its image under pʲ is its image under pʲ⁺¹.
		pairPowers := ctx.Lemma(
			"∀p:permutation(A). ∀N:prod(set(A), set(A)). ∀j:num. "+
				"    lattice_pair_image(permutation_map(p), "+
				"        lattice_pair_image(permutation_map(permutation_pow(p, j)), N)) = "+
				"    lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)",
			func(
				a *Argument,
				p *Expr[symmetric_group.Permutation[A]],
				N *Expr[Prod[Set[A], Set[A]]],
				j *Expr[Nat],
			) {
				power := a.TermAs[symmetric_group.Permutation[A]]("permutation_pow(p, j)")
				pMap, powerMap :=
					a.TermAs[Fun[A, A]]("permutation_map(p)"),
					a.TermAs[Fun[A, A]]("permutation_map(permutation_pow(p, j))")
				image := a.TermAs[Prod[Set[A], Set[A]]](
					"lattice_pair_image(permutation_map(permutation_pow(p, j)), N)")
				a.Show(
					"componentwise, the image under p·pʲ is the image under p of the image under pʲ",
					Simp(Fwd(symmetric_group.PermutationPowDef)),
					By(
						LatticePairImageDef.At(pMap, image),
						LatticePairImageDef.At(powerMap, N),
						LatticePairImageDef.At(a.TermAs[Fun[A, A]]("permutation_map(p * permutation_pow(p, j))"), N),
						LatticePairImageComponents.At(powerMap, N),
						symmetric_group.PermutationImageCompose.At(p, power, a.TermAs[Set[A]]("fst(N)")),
						symmetric_group.PermutationImageCompose.At(p, power, a.TermAs[Set[A]]("snd(N)"))))
			})
		return ctx.Theorem(headline, func(
			arg *Argument,
			L field.FieldFact[on.L],
			K, G *Expr[Set[A]],
			p *Expr[symmetric_group.Permutation[A]],
			a *Expr[A],
			N *Expr[Prod[Set[A], Set[A]]],
			j *Expr[Nat],
			sub, aut, aIn, fstIn, sndIn, scaled Fact,
		) {
			ops := arg.TermAs[FieldOps[A]]("L")
			inG := arg.TermAs[FieldOps[A]]("restrict_field(L, G)")
			pMap := arg.TermAs[Fun[A, A]]("permutation_map(p)")
			autos := arg.TermAs[Set[symmetric_group.Permutation[A]]]("field_automorphisms(L, K, G)")
			ringMap := arg.Have(
				"p is a ring map of G, which is a field under the operations of L",
				"ring_homomorphism(field_ring(restrict_field(L, G)), "+
					"    field_ring(restrict_field(L, G)), "+
					"    permutation_map(p)) ∧ "+
					"field_on(restrict_field(L, G)) ∧ "+
					"restrict_field(L, G).mul = L.mul ∧ "+
					"restrict_field(L, G).carrier = G",
				By(
					sub,
					aut,
					field_automorphism.AutomorphismRingHomomorphism.Read(L).At(K, G, p),
					field.SubfieldFieldOn.Read(L).At(G),
					field.RestrictFieldDef.At(ops, G)))
			inL := arg.Have(
				"N lies in L",
				"fst(N) ⊆ L.carrier ∧ snd(N) ⊆ L.carrier",
				BySets(fstIn, sndIn, sub, field.SubfieldSubset.At(ops, G)))
			identityComponents := arg.Have(
				"the identity fixes each component of N",
				"image(permutation_map(permutation_identity), fst(N)) = fst(N) ∧ "+
					"image(permutation_map(permutation_identity), snd(N)) = snd(N)",
				BySets(symmetric_group.MapIdentity))
			identityImage := arg.Have(
				"so it fixes N",
				"lattice_pair_image(permutation_map(permutation_identity), N) = N",
				By(
					Normalized,
					identityComponents,
					LatticePairImageDef.At(arg.TermAs[Fun[A, A]]("permutation_map(permutation_identity)"), N),
					pairs.PairEta.At(N)))
			arg.Induct(j)
			arg.Base(
				"the twisted norm at 0 is one, and the zeroth power is the identity",
				Simp(Fwd(field_automorphism.TwistedNormZero), Fwd(symmetric_group.PermutationPowDef)),
				By(Normalized, identityImage, inL, ScaleOne.Read(L).At(N)))
			arg.Step(
				"one more step applies p and multiplies by a",
				func(b *Argument, ih Fact) {
					norm := b.TermAs[A]("twisted_norm(L, p, a, j)")
					image := b.TermAs[Prod[Set[A], Set[A]]](
						"lattice_pair_image(permutation_map(permutation_pow(p, j)), N)")
					next := b.TermAs[Prod[Set[A], Set[A]]](
						"lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)")
					norms := b.Have(
						"the twisted norm and its image under p lie in G",
						"twisted_norm(L, p, a, j) ∈ G ∧ permutation_map(p, twisted_norm(L, p, a, j)) ∈ G",
						BySets(
							sub,
							aut,
							aIn,
							field_automorphism.TwistedNormIn.Read(L).At(K, G, p, a, j),
							field_automorphism.AutomorphismMapsInto.Inst[A]().At(ops, K, G, p)))
					images := b.Have(
						"so do the images of N under pʲ and pʲ⁺¹",
						"fst(lattice_pair_image(permutation_map(permutation_pow(p, j)), N)) ⊆ G ∧ "+
							"snd(lattice_pair_image(permutation_map(permutation_pow(p, j)), N)) ⊆ G ∧ "+
							"fst(lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)) ⊆ G ∧ "+
							"snd(lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)) ⊆ G",
						BySets(
							aut,
							fstIn,
							sndIn,
							field_automorphism.AutomorphismsSubgroup.Read(L).At(K, G),
							At(symmetric_group.PermutationPowerIn, autos, p, j),
							At(symmetric_group.PermutationPowerIn, autos, p, b.TermAs[Nat]("suc(j)")),
							field_automorphism.AutomorphismMapsInto.Inst[A]().At(ops, K, G),
							LatticePairImageComponents.At(b.TermAs[Fun[A, A]]("permutation_map(permutation_pow(p, j))"), N),
							LatticePairImageComponents.At(
								b.TermAs[Fun[A, A]]("permutation_map(permutation_pow(p, suc(j)))"), N)))
					insideL := b.Have(
						"so they lie in L",
						"a ∈ L.carrier ∧ "+
							"permutation_map(p, twisted_norm(L, p, a, j)) ∈ L.carrier ∧ "+
							"fst(lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)) ⊆ L.carrier ∧ "+
							"snd(lattice_pair_image(permutation_map(permutation_pow(p, suc(j))), N)) ⊆ L.carrier",
						BySets(aIn, norms, images, sub, field.SubfieldSubset.At(ops, G)))
					b.Show(
						"a · p(w · pʲ(N)) = (a · p(w)) · pʲ⁺¹(N)",
						By(
							Normalized,
							L,
							ih,
							scaled,
							aIn,
							norms,
							images,
							insideL,
							ringMap,
							field_automorphism.TwistedNormSuc.At(ops, p, a, j),
							LatticePairImageScale.At(inG, pMap, norm, image),
							At(pairPowers, p, N, j),
							ScaleScale.At(ops, b.TermAs[A]("permutation_map(p, twisted_norm(L, p, a, j))"), a, next)))
				})
		})
	}),
})}
