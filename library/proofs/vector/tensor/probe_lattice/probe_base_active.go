package probe_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeBaseActive — changing a pair of contexts away from active variables and
// admissible assignments preserves their identity extension and both truncation
// restrictions. The original leg map, factor and two finite site sets still work.
// The map «old» keeps the first C.arity coordinates and pads the rest with zeros.
var ProbeBaseActive = probeBaseActiveThm{family.Add(registry.ProofEntry{
	Name: "ProbeBaseActive",
	Key:  "prop_4425cf8bc04ad861",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D V W:cone_context(A).",
		Abbrev:  Abbrev{{Name: "id", Text: "λj:num. j"}},
		Hypotheses: []string{
			"cone_context_on(K, ν, V)",
			"cone_context_on(K, ν, W)",
			"V.arity = C.arity",
			"∀v:num. v < V.arity ⇒ V.alphabet(v) = C.alphabet(v) ∧ V.sector(v) = C.sector(v)",
			"V.legs = C.legs",
			"V.site = C.site",
			"∀x:(num → num). x ∈ cone_assignments(V) ⇒ V.body(x) = C.body(x)",
			"W.arity = D.arity",
			"∀v:num. v < W.arity ⇒ W.alphabet(v) = D.alphabet(v) ∧ W.sector(v) = D.sector(v)",
			"W.legs = D.legs",
			"W.site = D.site",
			"∀x:(num → num). x ∈ cone_assignments(W) ⇒ W.body(x) = D.body(x)",
			"D.arity = C.arity",
			"D.legs = C.legs",
			"D.site = C.site",
			"cone_extension(K, ν, C, D, «id»)",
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
		},
		Conclusion: "W.arity = V.arity ∧ " +
			"W.legs = V.legs ∧ " +
			"W.site = V.site ∧ " +
			"cone_extension(V, W, «id») ∧ " +
			"(∃S:set(num → real). " +
			"    finite(S) ∧ " +
			"    S ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        S, " +
			"        cone_assignments(V), " +
			"        λx:(num → num). W.body(x), " +
			"        W.site, " +
			"        λx:(num → num). V.body(x), " +
			"        V.site)) ∧ " +
			"(∃T:set(num → real). " +
			"    finite(T) ∧ " +
			"    T ⊆ vec_plane ∧ " +
			"    truncation_restriction(K, " +
			"        ν, " +
			"        T, " +
			"        cone_assignments(W), " +
			"        λx:(num → num). V.body(x), " +
			"        V.site, " +
			"        λx:(num → num). W.body(x), " +
			"        W.site))",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C, D, V, W *Expr[ConeContext[A]],
			validV, validW Fact,
			arityV, variablesV, legsV, siteV, bodyV Fact,
			arityW, variablesW, legsW, siteW, bodyW Fact,
			arity, legs, site, extension, forward, back Fact,
		) {
			sameAssignments := func(sameArity, variables Fact) Action {
				return Chain(Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(sameArity),
					Fwd(indexed_functions.IndexedFunctionsDef)), BySets(variables, sameArity))
			}
			assignV := a.Have(
				"V and C have the same active alphabets",
				"cone_assignments(V) = cone_assignments(C)",
				sameAssignments(arityV, variablesV))
			assignW := a.Have(
				"W and D have the same active alphabets",
				"cone_assignments(W) = cone_assignments(D)",
				sameAssignments(arityW, variablesW))
			variables := a.Have(
				"The identity extension preserves every variable of C",
				"∀v:num. v < C.arity ⇒ D.alphabet(v) = C.alphabet(v) ∧ D.sector(v) = C.sector(v)",
				By(Read(cone_context.ConeExtensionVariables, extension)))
			assignD := a.Have(
				"As D has no extra variables, both restrictions use the same assignments",
				"cone_assignments(D) = cone_assignments(C)",
				sameAssignments(arity, variables))
			lift := a.Have(
				"The original leg embedding also witnesses the extension from V to W",
				"cone_extension(K, ν, V, W, «id»)",
				Derive(func(b *Argument) {
					aligned := b.Have(
						"The identity matches each active variable of V with one of W",
						"∀v:num. v < V.arity ⇒ v < W.arity ∧ W.alphabet(v) = V.alphabet(v) ∧ W.sector(v) = V.sector(v)",
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							active := c.Assume()
							bounds := c.Have(
								"The same index is active in W and C",
								"v < W.arity ∧ v < C.arity",
								Simp(Fwd(arityW), Fwd(arity), Rev(arityV)),
								By(active))
							c.Show(
								"Compare the alphabets and sectors through C and D",
								By(active, bounds, variables.At(v), variablesV.At(v), variablesW.At(v)))
						}))
					w, g, embedding := b.Unpack2As[Fun[Nat, Nat], Fun2[Fun[Nat, Nat], Op[Nat], A]](
						Read(cone_context.ConeExtensionLegs, extension), "w", "g")
					b.Do(Simp(Fwd(cone_context.ConeExtensionDef)), SplitConj(
						Case(
							"The identity is injective and preserves variables",
							Simp(Fwd(functions.InjectiveOnDef)),
							By(validV, validW, aligned)),
						Case(
							"Keep the old leg injection and factor",
							Witness(w),
							Witness(g),
							Simp(Fwd(cone_context.ConeLegEmbeddingDef)),
							SplitConj(
								Case(
									"The leg sets and sites are unchanged, as is the dependence of the factor",
									legsV.Rw(),
									legsW.Rw(),
									siteV.Rw(),
									siteW.Rw(),
									By(
										Read(cone_context.ConeLegEmbeddingOneToOne, embedding),
										Read(cone_context.ConeLegEmbeddingSites, embedding),
										Read(cone_context.ConeLegEmbeddingFactorIn, embedding),
										Read(cone_context.ConeLegEmbeddingFactorOutside, embedding))),
								Case(
									"Both tensors agree with the originals at the assignments used by the embedding",
									legsV.Rw(),
									arityV.Rw(),
									Derive(func(c *Argument) {
										agree := c.Have(
											"Every assignment of W lies in D and pulls back to an assignment of V",
											Statement{
												Binders:    "∀x:(num → num).",
												Hypotheses: []string{"x ∈ cone_assignments(W)"},
												Conclusion: "x ∈ cone_assignments(D) ∧ V.body(«old»(x)) = C.body(«old»(x)) ∧ W.body(x) = D.body(x)",
											},
											Derive(func(d *Argument) {
												x := d.FixAs[Fun[Nat, Nat]]("x")
												given := d.Assume()
												d.Show(
													"Use agreement on the given assignment and on its pullback",
													By(
														given,
														assignW,
														assignV,
														extension,
														bodyV.At(d.TermAs[Fun[Nat, Nat]]("«old»(x)")),
														bodyW.At(x),
														cone_context.ConeExtensionPull.At(K, ν, C, D, d.TermAs[Fun[Nat, Nat]]("«id»"), x)))
											}))
										c.Show(
											"The label and coefficient identities follow from the same embedding",
											By(agree, Read(cone_context.ConeLegEmbeddingBody, embedding)))
									}))))))
				}))
			bodyC := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("C.body")
			bodyD := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("D.body")
			bodyOfV := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("V.body")
			bodyOfW := a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("W.body")
			sitesC := a.TermAs[Fun2[Nat, Nat, Real]]("C.site")
			sitesD := a.TermAs[Fun2[Nat, Nat, Real]]("D.site")
			a.Do(SplitConj(
				Case(
					"The extension and the restriction indexed by V",
					SplitConj(
						Case(
							"The new contexts have the same arity, legs and sites",
							Simp(
								Fwd(site),
								Fwd(siteV),
								Fwd(siteW),
								Fwd(arity),
								Fwd(arityV),
								Fwd(arityW),
								Fwd(legs),
								Fwd(legsV),
								Fwd(legsW)),
							By(lift)),
						Case(
							"Keep the finite site set for C",
							Derive(func(b *Argument) {
								S, restriction := b.UnpackAs[Set[Fun[Nat, Real]]](forward, "S")
								b.Take(S)
								b.Do(Simp(Fwd(assignV), Fwd(siteV), Fwd(siteW)))
								b.Show(
									"On assignments of C the two bodies agree with their replacements",
									By(
										restriction,
										bodyV,
										bodyW,
										assignD,
										assignV,
										assignW,
										truncation_restriction.TruncationRestrictionOnIndexSet.At(
											K,
											ν,
											S,
											b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
											bodyD,
											bodyC,
											bodyOfW,
											bodyOfV,
											sitesD,
											sitesC)))
							})))),
				Case(
					"Keep the finite site set for D",
					Derive(func(b *Argument) {
						T, restriction := b.UnpackAs[Set[Fun[Nat, Real]]](back, "T")
						b.Take(T)
						b.Do(Simp(Fwd(assignW), Fwd(siteV), Fwd(siteW)))
						b.Show(
							"On assignments of D the reverse restriction transfers as well",
							By(
								restriction,
								bodyV,
								bodyW,
								assignD,
								assignV,
								assignW,
								truncation_restriction.TruncationRestrictionOnIndexSet.At(
									K,
									ν,
									T,
									b.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(D)"),
									bodyC,
									bodyD,
									bodyOfV,
									bodyOfW,
									sitesC,
									sitesD)))
					}))))
		}),
})}
