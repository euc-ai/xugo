// pull_homomorphism.go — the calculus of the limit along homomorphisms of
// groups given on a large set of indices: the image of an argument is an
// argument, the pull of a probe is a probe, the image of a value tapped at a
// site is tapped there, and a probe that is a pull up to the order of the
// limit is supplied on an argument exactly when the pulled probe is supplied
// on the image of the argument.

package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitArgumentHomomorphism — the image under homomorphisms given on a
// large set of an argument of the limit is an argument on the target groups:
// at an index carrying the homomorphism and the argument the image is one,
// and those indices form a large set.
var ProbeLimitArgumentHomomorphism = probeLimitArgumentHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitArgumentHomomorphism",
	Key:  "prop_1b7b0b72af3fc511",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | group_homomorphism(X(i), Y(i), α(i))} ∈ U",
			"probe_limit_argument(U, C, X, I, f)",
		},
		Conclusion: "probe_limit_argument(U, C, Y, I, λi:D. λx:(num → num). α(i, f(i, x)))",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		α *Arrow2[D, Nat, Nat],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		ultra, homomorphisms, argument Fact,
	) {
		arguments := a.Have(
			"almost every index carries the argument",
			"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∈ U",
			By(argument, ProbeLimitArgumentDef))
		meet := a.Have(
			"almost every index carries the homomorphism and the argument",
			"{i:D | group_homomorphism(X(i), Y(i), α(i))} ∩ {i:D | probe_argument(C(i), X(i), I(i), f(i))} ∈ U",
			By(ultra, homomorphisms, arguments, ultrafilter.UltraOnDef))
		inside := a.Have(
			"and at such an index the image of the argument is an argument on the target group",
			"{i:D | group_homomorphism(X(i), Y(i), α(i))} ∩ {i:D | probe_argument(C(i), X(i), I(i), f(i))} ⊆ "+
				"{i:D | probe_argument(C(i), Y(i), I(i), λx:(num → num). α(i, f(i, x)))}",
			BySets(probe_lattice.ProbeArgumentHomomorphism))
		a.Show(
			"so the image is an argument of the limit",
			By(ultra, meet, inside, ProbeLimitArgumentDef, ultrafilter.UltraOnDef))
	}),
})}

// ProbeLimitPullOn — the pull of a probe of the limit along homomorphisms out
// of finite abelian groups given on a large set, at a site of the plane, is a
// probe of the limit on the source groups (nothing is asked of the targets
// beyond the probe they carry): at an index carrying a tensor
// functional, the homomorphism and the probe the pull is a probe, and those
// indices form a large set.
var ProbeLimitPullOn = probeLimitPullOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullOn",
	Key:  "prop_8f9ca0288fdc4d27",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀a:(D → num → real). " +
			"∀F:(D → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | «source»(i)} ∈ U",
			"probe_limit_on(U, K, ν, Y, I, F)",
		},
		Conclusion: "probe_limit_on(U, K, ν, X, I, λi:D. probe_pull(K(i), α(i), X(i), a(i), F(i)))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    a(i) ∈ vec_plane"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		X, Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		α *Arrow2[D, Nat, Nat],
		a *Arrow2[D, Nat, Real],
		F *Arrow[D, ConeProbe[A]],
		system, sources, on Fact,
	) {
		limit := arg.Conjuncts(
			arg.Have(
				"the indices carry an ultrafilter, and almost every index a tensor functional",
				"ultra_on(U) ∧ {i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
				By(system, ProbeLimitSystemDef)),
			"the indices carry an ultrafilter",
			"almost every index carries a tensor functional")
		ultra, functionals := limit[0], limit[1]
		probes := arg.Have(
			"almost every index carries the probe",
			"{i:D | probe_on(K(i), ν(i), Y(i), I(i), F(i))} ∈ U",
			By(on, ProbeLimitOnDef))
		meet := arg.Have(
			"almost every index carries a tensor functional, "+
				"the source group with its homomorphism and the probe",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | «source»(i)} ∩ "+
				"{i:D | probe_on(K(i), ν(i), Y(i), I(i), F(i))} ∈ "+
				"U",
			By(ultra, functionals, sources, probes, ultrafilter.UltraOnDef))
		pointwise := arg.Have(
			"at such an index the pull of the probe is a probe on the source group",
			Statement{
				Binders: "∀i:D.",
				Hypotheses: []string{
					"tensor_functional(K(i), ν(i), p(i))",
					"«source»(i)",
					"probe_on(K(i), ν(i), Y(i), I(i), F(i))",
				},
				Conclusion: "probe_on(K(i), ν(i), X(i), I(i), probe_pull(K(i), α(i), X(i), a(i), F(i)))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[D]("i")
				given := b.Assume()
				b.Show(
					"the pull along a homomorphism of a probe is a probe",
					By(
						given,
						At(
							probe_lattice.ProbePullOn,
							K.Apply(i),
							b.TermAs[Fun[A, Real]]("ν(i)"),
							b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
							X.Apply(i),
							Y.Apply(i),
							I.Apply(i),
							b.TermAs[Fun[Nat, Nat]]("α(i)"),
							b.TermAs[Fun[Nat, Real]]("a(i)"),
							F.Apply(i))))
			}))
		inside := arg.Have(
			"so the large set lies in the set of indices where the pull is a probe",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ "+
				"{i:D | «source»(i)} ∩ "+
				"{i:D | probe_on(K(i), ν(i), Y(i), I(i), F(i))} ⊆ "+
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), probe_pull(K(i), α(i), X(i), a(i), F(i)))}",
			BySets(pointwise))
		large := arg.Have(
			"which is large with it",
			"{i:D | probe_on(K(i), ν(i), X(i), I(i), probe_pull(K(i), α(i), X(i), a(i), F(i)))} ∈ U",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		arg.Show(
			"so the pull is a probe of the limit",
			By(large, ProbeLimitOnDef))
	}),
})}

// ProbeLimitTapHomomorphism — in the limit, the image under homomorphisms of
// finite abelian groups given on a large set of an argument tapped at a site
// of the plane is tapped at that site in the target groups: at an index
// carrying the groups, the homomorphism and the argument, the image takes
// its values in the target group and is a function of the argument, and a
// function of one tapped value is tapped at the same site
// (ProbeLimitTapImageSupplied).
var ProbeLimitTapHomomorphism = probeLimitTapHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitTapHomomorphism",
	Key:  "prop_f898ed42e47ab417",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀a:(D → num → real). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «groups»(i)} ∈ U",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), a(i)), f)",
		},
		Conclusion: "probe_limit_supplied(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    C, " +
			"    λi:D. probe_tap(K(i), Y(i), I(i), a(i)), " +
			"    λi:D. λx:(num → num). α(i, f(i, x)))",
		Abbrev: Abbrev{
			{Name: "groups", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    a(i) ∈ vec_plane"},
			{Name: "image", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    abelian_group_on(Y(i)) ∧ " +
				"    finite(Y(i).carrier) ∧ " +
				"    a(i) ∈ vec_plane ∧ " +
				"    (∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ α(i, f(i, x)) ∈ Y(i).carrier) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ∧ f(i, x) = f(i, y) ⇒ " +
				"        α(i, f(i, x)) = α(i, f(i, y)))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		α *Arrow2[D, Nat, Nat],
		a *Arrow2[D, Nat, Real],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, groups, argument, tapped Fact,
	) {
		ultra := arg.Have(
			"the indices carry an ultrafilter",
			"ultra_on(U)",
			By(system, ProbeLimitSystemDef))
		arguments := arg.Have(
			"almost every index carries the argument",
			"{i:D | probe_argument(C(i), X(i), I(i), f(i))} ∈ U",
			By(argument, ProbeLimitArgumentDef))
		pointwise := arg.Have(
			"where the groups, the homomorphism and the argument are given, "+
				"the image takes its values in Y and is a function of the argument",
			"∀i:D. «groups»(i) ∧ probe_argument(C(i), X(i), I(i), f(i)) ⇒ «image»(i)",
			Derive(func(b *Argument) {
				b.FixAs[D]("i")
				given := b.Conjuncts(
					b.Assume(),
					"the sector is proper",
					"X(i) is an abelian group",
					"on a finite carrier",
					"Y(i) is an abelian group",
					"on a finite carrier",
					"α(i) is a homomorphism",
					"the site lies in the plane",
					"f(i) is an argument")
				sector, abelianX, finiteX, abelianY, finiteY, homomorphism, plane, argumentAt :=
					given[0], given[1], given[2], given[3], given[4], given[5], given[6], given[7]
				inY := b.Have(
					"the image of the argument takes its values in Y(i)",
					"∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ α(i, f(i, x)) ∈ Y(i).carrier",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]("x")
						assigned := c.Assume()
						c.Show(
							"the value of the argument lies in X(i), and the homomorphism carries it into Y(i)",
							By(
								assigned,
								argumentAt,
								homomorphism,
								cone_probe.ProbeArgumentDef,
								group_homomorphism.GroupHomomorphism))
					}))
				b.Show(
					"and at two assignments where the argument takes one value its image takes one value",
					By(Normalized, sector, abelianX, finiteX, abelianY, finiteY, plane, inY))
			}))
		meet := arg.Have(
			"almost every index carries the groups, the homomorphism and the argument",
			"{i:D | «groups»(i)} ∩ {i:D | probe_argument(C(i), X(i), I(i), f(i))} ∈ U",
			By(ultra, groups, arguments, ultrafilter.UltraOnDef))
		inside := arg.Have(
			"and there the image is such a function of the argument",
			"{i:D | «groups»(i)} ∩ {i:D | probe_argument(C(i), X(i), I(i), f(i))} ⊆ {i:D | «image»(i)}",
			BySets(pointwise))
		images := arg.Have(
			"so the image is such a function of the argument on a large set",
			"{i:D | «image»(i)} ∈ U",
			By(ultra, meet, inside, ultrafilter.UltraOnDef))
		arg.Show(
			"and the image, a function of the one tapped value, is tapped at the site in Y",
			By(
				system,
				contexts,
				images,
				argument,
				tapped,
				ProbeLimitTapImageSupplied.At(
					U,
					K,
					ν,
					p,
					C,
					X,
					Y,
					I,
					a,
					f,
					arg.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("λi:D. λx:(num → num). α(i, f(i, x))"))))
	}),
})}

// ProbeLimitPullEqualSupply — a probe of the limit that is, up to the order of
// the limit both ways, the pull along homomorphisms of a probe on the target
// groups is supplied on an argument tapped at the site exactly when that probe
// is supplied on the image of the argument: the pull is a probe of the limit,
// supplied together with the probe equal to it, and supply of a pull is read at
// the image of the argument.
var ProbeLimitPullEqualSupply = probeLimitPullEqualSupplyThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitPullEqualSupply",
	Key:  "prop_b7735c87f1f8c81b",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X Y:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀α:(D → num → num). " +
			"∀a:(D → num → real). " +
			"∀F G:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «source»(i)} ∈ U",
			"probe_limit_on(U, K, ν, Y, I, F)",
			"probe_limit_on(U, K, ν, X, I, G)",
			"probe_limit_below(U, K, p, G, «pull»)",
			"probe_limit_below(U, K, p, «pull», G)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, λi:D. probe_tap(K(i), X(i), I(i), a(i)), f)",
		},
		Conclusion: "probe_limit_supplied(U, K, ν, p, C, G, f) ⇔ " +
			"probe_limit_supplied(U, K, ν, p, C, F, λi:D. λx:(num → num). α(i, f(i, x)))",
		Abbrev: Abbrev{
			{Name: "source", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    group_homomorphism(X(i), Y(i), α(i)) ∧ " +
				"    a(i) ∈ vec_plane"},
			{Name: "pull", Text: "λi:D. probe_pull(K(i), α(i), X(i), a(i), F(i))"},
		},
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		X, Y *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		α *Arrow2[D, Nat, Nat],
		a *Arrow2[D, Nat, Real],
		F, G *Arrow[D, ConeProbe[A]],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		system, contexts, sources, onF, onG, belowPull, abovePull, argument, tapped Fact,
	) {
		onPull := arg.Have(
			"the pull is a probe of the limit on the source groups",
			"probe_limit_on(U, K, ν, X, I, «pull»)",
			By(system, sources, onF, At(ProbeLimitPullOn, U, K, ν, p, X, Y, I, α, a, F)))
		pullOf := arg.Have(
			"a context supplying G on the argument supplies the pull",
			"probe_limit_supplied(U, K, ν, p, C, G, f) ⇒ probe_limit_supplied(U, K, ν, p, C, «pull», f)",
			By(
				system,
				onG,
				onPull,
				abovePull,
				contexts,
				argument,
				At(ProbeLimitOrderSupply, U, K, ν, p, X, I, G, arg.TermAs[Fun[D, ConeProbe[A]]]("«pull»"))))
		ofPull := arg.Have(
			"and one supplying the pull supplies G",
			"probe_limit_supplied(U, K, ν, p, C, «pull», f) ⇒ probe_limit_supplied(U, K, ν, p, C, G, f)",
			By(
				system,
				onG,
				onPull,
				belowPull,
				contexts,
				argument,
				At(ProbeLimitOrderSupply, U, K, ν, p, X, I, arg.TermAs[Fun[D, ConeProbe[A]]]("«pull»"), G)))
		reading := arg.Have(
			"the pull is supplied on the argument exactly when F is supplied on its image",
			"probe_limit_supplied(U, K, ν, p, C, «pull», f) ⇔ "+
				"probe_limit_supplied(U, K, ν, p, C, F, λi:D. λx:(num → num). α(i, f(i, x)))",
			By(
				system,
				contexts,
				sources,
				onF,
				argument,
				tapped,
				At(ProbeLimitPullReading, U, K, ν, p, X, Y, I, α, a, C, F, f)))
		arg.Show(
			"so G is supplied on the argument exactly when F is supplied on its image",
			By(pullOf, ofPull, reading))
	}),
})}
