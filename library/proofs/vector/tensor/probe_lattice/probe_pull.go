// probe_pull.go — pulls along homomorphisms compose. A homomorphism carries an argument of a
// context to an argument, and the floor tap supplied at it to the floor tap of the image; so the
// pull along α of the pull along β and the pull along the composite are supplied together, and
// each is below the other.

package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeArgumentHomomorphism — a homomorphism carries an argument of a context to an argument:
// α ∘ f depends only on the variables f depends on, and α maps the values of f into Y.
var ProbeArgumentHomomorphism = probeArgumentHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeArgumentHomomorphism",
	Key:  "prop_dc35a41be747eab7",
	Build: family.Theorem(Statement{
		Binders: "∀C:cone_context(A). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"probe_argument(C, X, I, f)",
			"group_homomorphism(X, Y, α)",
		},
		Conclusion: "probe_argument(C, Y, I, λx:(num → num). α(f(x)))",
	}, func(
		a *Argument,
		C *Expr[ConeContext[A]],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		f *Arrow[Fun[Nat, Nat], Nat],
		argument, hom Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(argument, cone_probe.ProbeArgumentDef),
			"f has the type I",
			"f takes its values in X")
		typed, values := parts[0], parts[1]
		a.Show(
			"so α ∘ f has the type I and takes its values in Y",
			Unfold(cone_probe.ProbeArgumentDef),
			SplitConj(
				Case(
					"α ∘ f depends only on the variables f depends on",
					By(typed, cone_context.ConeTypeDef)),
				Case(
					"α maps the values of f into Y",
					By(values, hom, group_homomorphism.MapIn))))
	}),
})}

// ProbeTapSuppliedHomomorphism — where the floor tap is supplied at an argument f, the floor tap of
// the image is supplied at α ∘ f. The pull along α of the floor tap of Y is a probe on X above the
// floor tap of X whose capacity is at most that of the floor tap of Y, which is none; so it is below
// the floor tap of X, supplied wherever that is, and it reads the floor tap of Y at α ∘ f.
var ProbeTapSuppliedHomomorphism = probeTapSuppliedHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeTapSuppliedHomomorphism",
	Key:  "prop_6c75ccb17dc9fc74",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀a:(num → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"fst(I) < snd(I)",
			"group_homomorphism(X, Y, α)",
			"a ∈ vec_plane",
			"probe_argument(C, X, I, f)",
			"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
		},
		Conclusion: "probe_supplied(K, ν, p, C, probe_tap(K, Y, I, a), λx:(num → num). α(f(x)))",
		Abbrev: Abbrev{
			{Name: "pulled", Text: "probe_pull(K, α, X, a, probe_tap(K, Y, I, a))"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		a *Arrow[Nat, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		functional, context, abelianX, finiteX, abelianY, finiteY, sector, hom, plane, argument, floor Fact,
	) {
		floorX := arg.TermAs[ConeProbe[A]]("probe_tap(K, X, I, a)")
		floorY := arg.TermAs[ConeProbe[A]]("probe_tap(K, Y, I, a)")
		pulledTap := arg.TermAs[ConeProbe[A]]("«pulled»")
		tapY := arg.Have(
			"the floor tap of Y is a probe on Y",
			"probe_on(K, ν, Y, I, probe_tap(K, Y, I, a))",
			By(functional, abelianY, finiteY, sector, plane, cone_probe.ProbeTapOn))
		tapX := arg.Have(
			"and that of X a probe on X",
			"probe_on(K, ν, X, I, probe_tap(K, X, I, a))",
			By(functional, abelianX, finiteX, sector, plane, cone_probe.ProbeTapOn))
		pulled := arg.Have(
			"the pull of the floor tap of Y is a probe on X above the floor tap of X",
			"probe_on(K, ν, X, I, «pulled») ∧ probe_above_floor(K, p, X, I, a, «pulled»)",
			By(functional, abelianX, finiteX, hom, plane, tapY, ProbePullOn))
		reflexive := arg.Have(
			"the floor tap of Y is below itself",
			"probe_below(K, p, probe_tap(K, Y, I, a), probe_tap(K, Y, I, a))",
			By(functional, tapY, ProbeOrderSupply))
		aboveY := arg.Have(
			"so it is above the floor a on Y",
			"probe_above_floor(K, p, Y, I, a, probe_tap(K, Y, I, a))",
			By(plane, reflexive, ProbeAboveFloorDef.At(K, p, Y, I, a, floorY)))
		contracts := arg.Have(
			"the pull does not raise the capacity",
			"probe_capacity(K, p, «pulled», a) ≤ probe_capacity(K, p, probe_tap(K, Y, I, a), a)",
			By(
				functional,
				abelianX,
				finiteX,
				hom,
				plane,
				tapY,
				aboveY,
				ProbePullContracts.At(K, ν, p, X, Y, I, α, a, floorY, floorY)))
		empty := arg.Have(
			"the floor tap has no capacity above itself",
			"probe_capacity(K, p, probe_tap(K, Y, I, a), a) = &0",
			By(
				functional,
				tapY,
				reflexive,
				aboveY,
				ProbeCapacityDefect.At(K, ν, p, Y, I, floorY, a),
				ProbeBelowDef.At(K, p, floorY, floorY)))
		below := arg.Have(
			"so the pull is below the floor tap of X",
			"probe_below(K, p, «pulled», probe_tap(K, X, I, a))",
			ByArith(
				functional,
				pulled,
				contracts,
				empty,
				ProbeCapacityDefect.At(K, ν, p, X, I, pulledTap, a),
				ProbeBelowDef.At(K, p, pulledTap, floorX)))
		supplied := arg.Have(
			"and supplied at f, where the floor tap of X is",
			"probe_supplied(K, ν, p, C, «pulled», f)",
			By(
				functional,
				pulled,
				tapX,
				below,
				context,
				argument,
				floor,
				ProbeOrderSupply.At(K, ν, p, X, I, floorX, pulledTap)))
		arg.Show(
			"the pull reads the floor tap of Y at α ∘ f",
			By(
				functional,
				context,
				abelianX,
				finiteX,
				hom,
				plane,
				tapY,
				argument,
				floor,
				supplied,
				ProbePullReading.At(K, ν, p, X, Y, I, α, a, C, floorY, f)))
	}),
})}

// ProbePullCompose — pulls along homomorphisms compose: the pull along α of the pull along β and
// the pull along the composite are below each other. At an argument f of X at which the floor tap
// is supplied, the first reads the pull along β at α ∘ f, an argument of Y at which the floor tap
// of Y is supplied, and so reads F at β ∘ α ∘ f, which is what the second reads at f.
var ProbePullCompose = probePullComposeThm{family.Add(registry.ProofEntry{
	Name: "ProbePullCompose",
	Key:  "prop_deb4cc0fae8caa97",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀X Y Z:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α β:(num → num). " +
			"∀a:(num → real). " +
			"∀F:cone_probe(A).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"abelian_group_on(X)",
			"finite(X.carrier)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"group_homomorphism(X, Y, α)",
			"group_homomorphism(Y, Z, β)",
			"a ∈ vec_plane",
			"probe_on(K, ν, Z, I, F)",
		},
		Conclusion: "probe_below(K, p, «twice», «composite») ∧ probe_below(K, p, «composite», «twice»)",
		Abbrev: Abbrev{
			{Name: "twice", Text: "probe_pull(K, α, X, a, probe_pull(K, β, Y, a, F))"},
			{Name: "composite", Text: "probe_pull(K, λx:num. β(α(x)), X, a, F)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y, Z *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α, β *Arrow[Nat, Nat],
		a *Arrow[Nat, Real],
		F *Expr[ConeProbe[A]],
		functional, abelianX, finiteX, abelianY, finiteY, homα, homβ, plane, onZ Fact,
	) {
		innerPull := arg.TermAs[ConeProbe[A]]("probe_pull(K, β, Y, a, F)")
		twicePull := arg.TermAs[ConeProbe[A]]("«twice»")
		compositePull := arg.TermAs[ConeProbe[A]]("«composite»")
		composed := arg.TermAs[Fun[Nat, Nat]]("λx:num. β(α(x))")
		floorX := arg.TermAs[ConeProbe[A]]("probe_tap(K, X, I, a)")
		sector := arg.Have(
			"the sector of F is not degenerate",
			"fst(I) < snd(I)",
			Derive(func(b *Argument) {
				parts := b.Conjuncts(
					b.Unfolded(onZ, cone_probe.ProbeOn),
					"the context of F is a cone context",
					"with at least one variable",
					"F reads Z",
					"whose first variable has the sector I",
					"its groups are abelian on its alphabets",
					"its translations restrict its body",
					"so does its negation",
					"and so do its pairs")
				b.Show(
					"the sectors of a cone context are not degenerate",
					By(parts[0], parts[1], parts[3], cone_context.ConeContextOn))
			}))
		inner := arg.Have(
			"the pull along β is a probe on Y above its floor tap",
			"probe_on(K, ν, Y, I, probe_pull(K, β, Y, a, F)) ∧ "+
				"probe_above_floor(K, p, Y, I, a, probe_pull(K, β, Y, a, F))",
			By(functional, abelianY, finiteY, homβ, plane, onZ, ProbePullOn))
		twice := arg.Have(
			"the pull along α of it is a probe on X above the floor tap",
			"probe_on(K, ν, X, I, «twice») ∧ probe_below(K, p, probe_tap(K, X, I, a), «twice»)",
			By(
				functional,
				abelianX,
				finiteX,
				homα,
				plane,
				inner,
				ProbePullOn.At(K, ν, p, X, Y, I, α, a, innerPull),
				ProbeAboveFloorDef.At(K, p, X, I, a, twicePull)))
		homComposite := arg.Have(
			"the composite is a homomorphism",
			"group_homomorphism(X, Z, λx:num. β(α(x)))",
			By(homα, homβ, group_homomorphism.ComposeHom.At(X, Y, α, Z, β), functions.ComposeApply))
		composite := arg.Have(
			"the pull along the composite is a probe on X above the floor tap",
			"probe_on(K, ν, X, I, «composite») ∧ probe_below(K, p, probe_tap(K, X, I, a), «composite»)",
			By(
				functional,
				abelianX,
				finiteX,
				homComposite,
				plane,
				onZ,
				ProbePullOn.At(K, ν, p, X, Z, I, composed, a, F),
				ProbeAboveFloorDef.At(K, p, X, I, a, compositePull)))
		together := arg.Have(
			"where the floor tap is supplied at an argument, the two pulls are supplied together",
			Statement{
				Binders: "∀C:cone_context(A). ∀f:((num → num) → num).",
				Hypotheses: []string{
					"cone_context_on(K, ν, C)",
					"probe_argument(C, X, I, f)",
					"probe_supplied(K, ν, p, C, probe_tap(K, X, I, a), f)",
				},
				Conclusion: "probe_supplied(K, ν, p, C, «twice», f) ⇔ probe_supplied(K, ν, p, C, «composite», f)",
			},
			Derive(func(b *Argument) {
				C := b.FixAs[ConeContext[A]]("C")
				f := b.FixAs[Fun[Fun[Nat, Nat], Nat]]("f")
				parts := b.Conjuncts(
					b.Assume(),
					"C is a cone context",
					"f is an argument of X",
					"at which the floor tap is supplied")
				context, argument, floor := parts[0], parts[1], parts[2]
				image := b.Have(
					"α ∘ f is an argument of Y",
					"probe_argument(C, Y, I, λx:(num → num). α(f(x)))",
					By(argument, homα, ProbeArgumentHomomorphism))
				floorImage := b.Have(
					"at which the floor tap of Y is supplied",
					"probe_supplied(K, ν, p, C, probe_tap(K, Y, I, a), λx:(num → num). α(f(x)))",
					By(
						functional,
						context,
						abelianX,
						finiteX,
						abelianY,
						finiteY,
						sector,
						homα,
						plane,
						argument,
						floor,
						ProbeTapSuppliedHomomorphism))
				b.Show(
					"each pull reads F at β ∘ α ∘ f",
					By(
						functional,
						context,
						abelianX,
						finiteX,
						abelianY,
						finiteY,
						homα,
						homβ,
						homComposite,
						plane,
						onZ,
						inner,
						argument,
						image,
						floor,
						floorImage,
						ProbePullReading.At(K, ν, p, X, Y, I, α, a, C, innerPull, f),
						ProbePullReading.At(
							K, ν, p, Y, Z, I, β, a, C, F,
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). α(f(x))")),
						ProbePullReading.At(K, ν, p, X, Z, I, composed, a, C, F, f)))
			}))
		tapX := arg.Have(
			"the floor tap of X is a probe on X",
			"probe_on(K, ν, X, I, probe_tap(K, X, I, a))",
			By(functional, abelianX, finiteX, sector, plane, cone_probe.ProbeTapOn))
		arg.Show(
			"so each pull is supplied wherever the other is",
			SplitConj(
				Case(
					"the pull along α of the pull along β is below the pull along the composite",
					By(
						functional,
						tapX,
						twice,
						composite,
						together,
						ProbeOrderSupply.At(K, ν, p, X, I, compositePull, twicePull),
						ProbeOrderSupply.At(K, ν, p, X, I, compositePull, floorX))),
				Case(
					"and the pull along the composite is below it",
					By(
						functional,
						tapX,
						twice,
						composite,
						together,
						ProbeOrderSupply.At(K, ν, p, X, I, twicePull, compositePull),
						ProbeOrderSupply.At(K, ν, p, X, I, twicePull, floorX)))))
	}),
})}
