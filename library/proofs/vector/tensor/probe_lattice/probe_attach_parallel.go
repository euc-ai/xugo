package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeAttachParallel — attaching a common probe preserves the identity extension
// and both truncation restrictions between contexts of the same arity, leg count
// and sites. The extension identifies the alphabets and sectors, so the same
// argument works on both sides.
var ProbeAttachParallel = probeAttachParallelThm{family.Add(registry.ProofEntry{
	Name: "ProbeAttachParallel",
	Key:  "prop_7404988fe38c3674",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C D:cone_context(A). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"D.arity = C.arity",
			"D.legs = C.legs",
			"D.site = C.site",
			"cone_extension(K, ν, C, D, λj:num. j)",
			"∃S:set(num → real). " +
				"    finite(S) ∧ " +
				"    S ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        S, " +
				"        cone_assignments(C), " +
				"        λx:(num → num). D.body(x), " +
				"        D.site, " +
				"        λx:(num → num). C.body(x), " +
				"        C.site)",
			"∃T:set(num → real). " +
				"    finite(T) ∧ " +
				"    T ⊆ vec_plane ∧ " +
				"    truncation_restriction(K, " +
				"        ν, " +
				"        T, " +
				"        cone_assignments(D), " +
				"        λx:(num → num). C.body(x), " +
				"        C.site, " +
				"        λx:(num → num). D.body(x), " +
				"        D.site)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "probe_argument(D, X, I, f) ∧ " +
			"«target».arity = «source».arity ∧ " +
			"«target».legs = «source».legs ∧ " +
			"«target».site = «source».site ∧ " +
			"cone_extension(K, ν, «source», «target», λj:num. j) ∧ " +
			"(∃S:set(num → real). " +
			"    finite(S) ∧ " +
			"    S ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        cone_assignments(«source»), " +
			"        λx:(num → num). «target».body(x), " +
			"        «target».site, " +
			"        λx:(num → num). «source».body(x), " +
			"        «source».site)) ∧ " +
			"(∃T:set(num → real). " +
			"    finite(T) ∧ " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(«target»), " +
			"        λx:(num → num). «source».body(x), " +
			"        «source».site, " +
			"        λx:(num → num). «target».body(x), " +
			"        «target».site))",
		Abbrev: Abbrev{
			{Name: "source", Text: "probe_attach(K, C, F, f)"},
			{Name: "target", Text: "probe_attach(K, D, F, f)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		C, D *Expr[ConeContext[A]],
		arity, legs, sites, extension, forward, backward Fact,
		X *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		F *Expr[ConeProbe[A]],
		probe Fact,
		f *Arrow[Fun[Nat, Nat], Nat],
		inC Fact,
	) {
		left := Read(cone_context.ConeExtensionSource, extension)
		right := Read(cone_context.ConeExtensionContext, extension)
		variables := a.Have(
			"The identity extension preserves every alphabet and sector of C",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			By(Read(cone_context.ConeExtensionVariables, extension)))
		assignments := a.Have(
			"Equal arity leaves no further variables in D",
			"cone_assignments(D) = cone_assignments(C)",
			By(arity, variables, cone_value.ConeSameVariables.At(C, D)))
		inD := a.Have(
			"The argument has the same domain and depends on the same sectors",
			"probe_argument(D, X, I, f)",
			Derive(func(b *Argument) {
				onC := b.Simplified(inC, Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef))
				locality := b.Conjuncts(
					onC,
					"f depends only on sectors within I",
					"f takes values in X")
				local, inRange := locality[0], locality[1]
				b.Show(
					"Check locality and range on the common assignments",
					Simp(Fwd(cone_probe.ProbeArgumentDef), Fwd(cone_context.ConeTypeDef)),
					assignments.Rw(),
					arity.Rw(),
					SplitConj(
						Case(
							"Agreement on the sectors of D within I suffices",
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								y := c.FixAs[Fun[Nat, Nat]]("y")
								pair := c.Assume()
								agree := c.Have(
									"The same coordinates lie in sectors of C within I",
									"∀i:num. i < C.arity ∧ sector_within(C.sector(i), I) ⇒ x(i) = y(i)",
									By(variables, pair))
								c.Show(
									"Apply locality in C to x and y",
									By(pair, agree, local.At(x, y)))
							})),
						Case(
							"The range is unchanged",
							By(inRange))))
			}))

		a.Show(
			"Attach F to both contexts at f",
			SplitConjAll(
				Case(
					"The argument is admissible in D",
					By(inD)),
				Case(
					"Both sides add the same probe variables",
					Simp(Fwd(cone_probe.ProbeAttachData)),
					By(Normalized, arity)),
				Case(
					"Both sides append the same probe legs",
					Simp(Fwd(cone_probe.ProbeAttachData)),
					By(Normalized, legs)),
				Case(
					"The old sites agree and the new sites start at the same leg",
					Funext(),
					Simp(Fwd(cone_probe.ProbeAttachData)),
					sites.Rw(),
					By(Normalized, legs)),
				Case(
					"The identity extension lifts through the common attachment",
					By(
						valuation,
						left,
						right,
						arity,
						legs,
						probe,
						inC,
						inD,
						extension,
						ProbeAttachLift.At(K, ν, C, D, X, I, F, f))),
				Case(
					"Lift the restriction on assignments of C",
					Derive(func(b *Argument) {
						S, onS := b.UnpackAs[Set[Fun[Nat, Real]]](forward, "S")
						b.Show(
							"Extend the finite set of sites for the forward restriction",
							By(
								valuation,
								left,
								right,
								arity,
								legs,
								probe,
								inC,
								assignments,
								sites,
								onS,
								ProbeAttachBaseRestriction.At(K, ν, C, D, X, I, F, f, S)))
					})),
				Case(
					"Lift the restriction on assignments of D",
					Derive(func(b *Argument) {
						T, onT := b.UnpackAs[Set[Fun[Nat, Real]]](backward, "T")
						b.Show(
							"Extend the finite set of sites for the reverse restriction",
							By(
								valuation,
								right,
								left,
								arity,
								legs,
								probe,
								inD,
								assignments,
								sites,
								onT,
								ProbeAttachBaseRestriction.At(K, ν, D, C, X, I, F, f, T)))
					}))))
	}),
})}
