package cone_restriction

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/simultaneous_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeLevelRestriction — a level of D is dominated by a level of C: for a level n of D the
// truncation restriction gives a level m of C whose grouped terms restrict the grouped terms of D
// at n by one chain of integral site maps; a restriction of a nonzero tensor being nonzero, the
// truncated terms of C at m are nonzero. D has the assignments, the rear words and the rear
// reference of C, its variables having C's alphabets and sectors (cone_value.ConeSameVariables), so
// the same chain, acting on the terms and by the identity on the basis tensors of the rear words,
// makes the tensor with rear taps of D at n an integral restriction of that of C at m on the sites of
// both and S, where the functional does not increase.
var ConeLevelRestriction = coneLevelRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeLevelRestriction",
	Key:  "prop_fbf457ca5bd317fb",
	Reading: "Under a restriction through truncations from the bodies of C to those " +
		"of D, two contexts on the same variables, each level of D whose truncated terms " +
		"are nonzero has a value at the radius at most that of some such level of C.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀S:set(num → real). " +
			"∀r:real. " +
			"∀n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(C), " +
				"    λx:(num → num). D.body(x), " +
				"    D.site, " +
				"    λx:(num → num). C.body(x), " +
				"    C.site)",
			"∀x:(num → num). " +
				"    x ∈ cone_assignments(D) ⇒ " +
				"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, D.body(x)))",
		},
		Conclusion: "∃m:num. " +
			"    (∀x:(num → num). " +
			"        x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(m, x))) ∧ " +
			"    cone_backed_value(K, p, cone_truncate(K, n, D), r) ≤ " +
			"    cone_backed_value(K, p, cone_truncate(K, m, C), r)",
		Abbrev: Abbrev{
			// The sites of D and of C at the radius, with S.
			{Name: "sites", Text: "cone_sites(D, r) ∪ cone_sites(C, r) ∪ S"},
			// The basis tensors of the rear words of C.
			{Name: "word", Text: "λd:(num → real). {cone_rear_word(C, r, y, d) | y | y ∈ cone_assignments(C)}"},
			{Name: "rear", Text: "λx:(num → num). site_word(field_ring(K), «word», cone_rear_word(C, r, x))"},
			{Name: "sum", Text: "λT:((num → num) → site_tensor(A, num → real)). " +
				"    site_family_sum(field_ring(K), " +
				"        cone_assignments(C), " +
				"        λx:(num → num). site_product(field_ring(K), T(x), «rear»(x)))"},
			{Name: "backedD", Text: "cone_backed(K, cone_truncate(K, n, D), r)"},
			{Name: "backedC", Text: "λk:num. cone_backed(K, cone_truncate(K, k, C), r)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		S *Expr[Set[Fun[Nat, Real]]],
		r *Expr[Real],
		n *Expr[Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC, contextD cone_context.ConeContextFact[on.K],
		sameArity, agree, inPlane, restricted, levelD Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(
			tensor_functional.TensorFunctionalValuation.Read(functional))
		ring := field.RingOn.Read(isField)

		// D reads as C on its variables.
		same := a.Conjuncts(
			GroupPremises(sameArity, agree, At(cone_value.ConeSameVariables, C, D)),
			"D has the assignments of C, its variables having C's alphabets",
			"and the rear words of C, its variables having C's sectors",
			"and the rear reference of C")
		sameAssignments, sameWords, sameReference := same[0], same[1].At(r), same[2].At(r)

		// The level m of C, whose truncated terms are nonzero.
		m, chain := a.ObtainAs[Nat](
			"the truncation restriction at n gives a level m of C whose terms restrict those of D at n",
			"∃m:num. simultaneous_restriction(K, ν, S, cone_assignments(C), «termD»(n), «termC»(m))",
			By(restricted, truncation_restriction.TruncationRestrictionDef),
			Named("m"))
		counted := a.Conjuncts(
			a.Have(
				"there are finitely many assignments, and at least one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(contextC, At(cone_context.ConeAssignmentsFinite, K, ν, C))),
			"finitely many",
			"at least one")
		finitelyMany, nonempty := counted[0], counted[1]
		x0, inX0 := a.ObtainAs[Fun[Nat, Nat]](
			"an assignment x₀",
			"∃x:(num → num). x ∈ cone_assignments(C)",
			BySets(nonempty),
			Named("x₀"))
		nonzeroM := a.Have(
			"a restriction of a nonzero tensor being nonzero, the truncated terms of C at m are nonzero",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(m, x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				inC := b.Assume()
				inD := b.Have(
					"x is an assignment of D",
					"x ∈ cone_assignments(D)",
					By(Normalized, inC, sameAssignments))
				member := b.Have(
					"at x the term of D at n is an integral restriction of the term of C at m",
					"simultaneous_restriction(K, ν, S, {0}, λi:num. «termD»(n, x), λi:num. «termC»(m, x))",
					By(chain, inC, simultaneous_restriction.SimultaneousRestrictionMember))
				overK := b.Have(
					"so a restriction over K",
					"site_restriction(field_ring(K), S, «termD»(n, x), «termC»(m, x))",
					By(member, simultaneous_restriction.SimultaneousRestrictionOverField))
				nonzeroD := b.Have(
					"the term of D at x is nonzero, its truncated body being a nonzero tensor on the legs",
					"site_nonzero(field_ring(K), «termD»(n, x))",
					By(
						At(cone_context.ConeTruncateOnLegs, K, ν, D, n, x),
						contextD,
						inD,
						levelD.At(x),
						index_placement.GroupSiteNonzero))
				nonzeroC := b.Have(
					"so the term of C at x is nonzero",
					"site_nonzero(field_ring(K), «termC»(m, x))",
					By(overK, nonzeroD, site_tensor.RestrictionNonzero.Read(ring)))
				b.Show(
					"and so is its truncated body",
					By(nonzeroC, index_placement.GroupSiteNonzeroConverse))
			}))

		// The tensors with rear taps at n and m, on the sites of both and S.
		backedD := a.Conjuncts(
			a.Have(
				"n being a level of D, its tensor with rear taps at n is a nonzero tensor on its sites",
				"site_tensor_on(field_ring(K), cone_sites(D, r), «backedD») ∧ "+
					"site_nonzero(field_ring(K), «backedD»)",
				By(
					isField,
					contextD,
					a.Have(
						"n is a level of D",
						"cone_level(K, D, n)",
						By(contextD, levelD, At(cone_context.ConeLevelIffNonzero, K, ν, D, n))),
					At(cone_value.ConeBackedOnSites, K, ν, D, n, r))),
			"a tensor on the sites of D",
			"not zero")
		backedOnD, backedNonzeroD := backedD[0], backedD[1]
		backedC := a.Conjuncts(
			a.Have(
				"m being a level of C, so is that of C at m on its sites",
				"site_tensor_on(field_ring(K), cone_sites(C, r), «backedC»(m)) ∧ "+
					"site_nonzero(field_ring(K), «backedC»(m))",
				By(
					isField,
					contextC,
					a.Have(
						"m is a level of C",
						"cone_level(K, C, m)",
						By(contextC, nonzeroM, At(cone_context.ConeLevelIffNonzero, K, ν, C, m))),
					At(cone_value.ConeBackedOnSites, K, ν, C, m, r))),
			"a tensor on the sites of C",
			"not zero")
		backedOnC, backedNonzeroC := backedC[0], backedC[1]
		termsOnS := a.Conjuncts(
			a.Unfolded(chain, simultaneous_restriction.SimultaneousRestrictionDef),
			"the terms of C at m are tensors on S",
			"a chain of integral site maps carries them to the terms of D at n")[0]
		sitesOfD := a.Conjuncts(
			GroupPremises(contextD, At(cone_value.ConeSitesFinite, K, ν, D, r)),
			"the sites of D are finitely many",
			"they lie in the plane",
			"and there is one")
		finiteD, planeD, oneD := sitesOfD[0], sitesOfD[1], sitesOfD[2]
		sitesOfC := a.Conjuncts(
			GroupPremises(contextC, At(cone_value.ConeSitesFinite, K, ν, C, r)),
			"the sites of C are finitely many",
			"they lie in the plane",
			"and there is one")
		finiteC, planeC := sitesOfC[0], sitesOfC[1]
		finiteSites := a.Have(
			"the sites are finitely many, S holding the sites of the terms of C at m",
			"finite(«sites»)",
			By(termsOnS.At(x0), inX0, finiteD, finiteC, site_tensor.OnFinite, finite_set.FiniteUnion))
		sitesInPlane := a.Have(
			"so the sites lie in the plane, the sites of D, those of C and S doing so",
			"«sites» ⊆ vec_plane",
			By(inPlane, planeD, planeC, set_order.UnionSubset))
		included := a.Have(
			"the sites of D and of C, the rear sites of C, and S are among the sites",
			"cone_sites(D, r) ⊆ «sites» ∧ "+
				"cone_sites(C, r) ⊆ «sites» ∧ "+
				"cone_rear_sites(C, r) ⊆ «sites» ∧ "+
				"S ⊆ «sites»",
			Simp(Fwd(cone_value.ConeSitesDef)),
			BySets())
		bothOn := a.Have(
			"both tensors with rear taps are tensors on the sites",
			"site_tensor_on(field_ring(K), «sites», «backedD») ∧ "+
				"site_tensor_on(field_ring(K), «sites», «backedC»(m))",
			By(finiteSites, included, backedOnD, backedOnC, site_tensor.OnMono))
		rearOn := a.Have(
			"so is the basis tensor of each assignment's rear word",
			"∀x:(num → num). x ∈ cone_assignments(C) ⇒ site_tensor_on(field_ring(K), «sites», «rear»(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				inC := b.Assume()
				b.Show(
					"it is one on the rear sites of C",
					By(
						finiteSites,
						included,
						isField,
						contextC,
						inC,
						At(cone_value.ConeRearWordOnSites, K, ν, C, r, x),
						site_tensor.OnMono))
			}))
		formats := a.Have(
			"the terms of C at m have one format, the body having one, and so have the basis tensors",
			Statement{
				Binders: "∀d e:(num → num).",
				Hypotheses: []string{
					"d ∈ cone_assignments(C)",
					"e ∈ cone_assignments(C)",
				},
				Conclusion: "«termC»(m, d).labels = «termC»(m, e).labels ∧ «rear»(d).labels = «rear»(e).labels",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Nat]]("d")
				e := b.FixAs[Fun[Nat, Nat]]("e")
				both := b.Assume()
				same := b.Have(
					"the bodies at d and e have the same labels",
					"C.body(d).labels = C.body(e).labels",
					By(cone_context.ConeOneFormat.Read(contextC).AsFact().At(d, e), both))
				b.Show(
					"a grouped truncation reads its body's labels only, and a basis tensor's are the rear words",
					Simp(
						Fwd(index_placement.SiteGroupDef),
						Fwd(tensor_family.SiteTruncateDef),
						Fwd(site_tensor.SiteWordDef),
						Fwd(site_tensor.SiteLabelsDef)),
					same.Rw(),
					Basic())
			}))

		// The restriction of the tensors with rear taps, and the values.
		sums := a.Have(
			"the same chain carries the sums over the assignments "+
				"of the terms times the basis tensors of their rear words",
			"simultaneous_restriction(K, "+
				"    ν, "+
				"    «sites», "+
				"    {0}, "+
				"    λi:num. «sum»(«termD»(n)), "+
				"    λi:num. «sum»(«termC»(m)))",
			By(
				isField,
				included,
				finiteSites,
				finitelyMany,
				nonempty,
				rearOn,
				formats,
				chain,
				At(
					simultaneous_restriction.SimultaneousRestrictionSum,
					K,
					ν,
					S,
					a.TermAs[Set[Fun[Nat, Real]]]("«sites»"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«termD»(n)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«termC»(m)"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Fun[Nat, Real]]]]("«rear»"))))
		sumD := a.Have(
			"the sum for D is its tensor with rear taps at n, D having the assignments and rear words of C",
			"«backedD» = «sum»(«termD»(n))",
			Simp(Fwd(cone_value.ConeBackedTruncation)),
			sameAssignments.Rw(),
			sameWords.Rw(),
			Basic())
		sumC := a.Have(
			"and the sum for C is its tensor with rear taps at m",
			"«backedC»(m) = «sum»(«termC»(m))",
			By(cone_value.ConeBackedTruncation))
		restriction := a.Have(
			"so the tensor with rear taps of D at n is an integral restriction of that of C at m",
			"simultaneous_restriction(K, ν, «sites», {0}, λi:num. «backedD», λi:num. «backedC»(m))",
			sumD.Rw(),
			sumC.Rw(),
			By(sums))
		falls := a.Have(
			"p does not increase under an integral restriction of "+
				"nonzero tensors on a finite nonempty set of the plane",
			"p(«backedD») ≤ p(«backedC»(m))",
			By(
				tensor_functional.TensorFunctionalRestriction.Read(functional),
				sitesInPlane,
				a.Have(
					"the sites hold those of D, of which there is one",
					"«sites» ≠ ∅",
					BySets(oneD)),
				bothOn,
				backedNonzeroD,
				backedNonzeroC,
				restriction))
		a.Take(m)
		a.Show(
			"the truncated terms of C at m are nonzero, and the two values subtract one rear reference",
			SplitConj(
				Case(
					"the level m of C",
					By(nonzeroM)),
				Case(
					"the value of D at n is at most that of C at m",
					ByArith(
						falls,
						sameReference,
						At(cone_value.ConeBackedValueTruncation.Inst[A](), K, p, D, n, r),
						At(cone_value.ConeBackedValueTruncation.Inst[A](), K, p, C, m, r)))))
	}),
})}

// ConeValueRestriction — between two bodies on the same variables, a simultaneous integral
// restriction of the terms through truncations does not increase the value at any radius, nor the
// cone value: each level of D is dominated by a level of C (ConeLevelRestriction), whose value at
// the radius lies below the value of C there (cone_value.ConeLevelValueBelowRear); what bounds the values of
// the levels of D from some level on bounds its value at the radius (cone_value.ConeRearValueLevelBound), and
// the inequality passes to the limits as the radius grows.
var ConeValueRestriction = coneValueRestrictionThm{family.Add(registry.ProofEntry{
	Name: "ConeValueRestriction",
	Key:  "prop_9645336358c32cbc",
	Reading: "Between two bodies on the same variables, a simultaneous integral restriction of " +
		"the terms through truncations does not increase the value at any radius, nor the cone value.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C D:cone_context(A). " +
			"∀S:set(num → real).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"D.arity = C.arity",
			"∀i:num. i < C.arity ⇒ D.alphabet(i) = C.alphabet(i) ∧ D.sector(i) = C.sector(i)",
			"S ⊆ vec_plane",
			"truncation_restriction(K, " +
				"    ν, " +
				"    S, " +
				"    cone_assignments(C), " +
				"    λx:(num → num). D.body(x), " +
				"    D.site, " +
				"    λx:(num → num). C.body(x), " +
				"    C.site)",
		},
		Conclusion: "(∀r:real. cone_rear_value(K, p, D, r) ≤ cone_rear_value(K, p, C, r)) ∧ " +
			"cone_value(K, p, D) ≤ cone_value(K, p, C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C, D *Expr[ConeContext[A]],
		S *Expr[Set[Fun[Nat, Real]]],
		functional tensor_functional.TensorFunctionalFact[on.K],
		contextC, contextD cone_context.ConeContextFact[on.K],
		sameArity, agree, inPlane, restricted Fact,
	) {
		levels := a.Have(
			"at each radius each level of D has a value at most the value of C there",
			Statement{
				Binders: "∀r:real. ∀n:num.",
				Hypotheses: []string{
					"∀x:(num → num). " +
						"    x ∈ cone_assignments(D) ⇒ " +
						"    site_nonzero(field_ring(K), site_truncate(field_ring(K), n, D.body(x)))",
				},
				Conclusion: "cone_backed_value(K, p, cone_truncate(K, n, D), r) ≤ cone_rear_value(K, p, C, r)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				n := b.FixAs[Nat]("n")
				level := b.Assume()
				m, dominated := b.ObtainAs[Nat](
					"a level m of C dominates the level n of D",
					"∃m:num. "+
						"    (∀x:(num → num). "+
						"        x ∈ cone_assignments(C) ⇒ site_nonzero(field_ring(K), «truncated»(m, x))) ∧ "+
						"    cone_backed_value(K, p, cone_truncate(K, n, D), r) ≤ "+
						"    cone_backed_value(K, p, cone_truncate(K, m, C), r)",
					By(
						functional,
						contextC,
						contextD,
						sameArity,
						agree,
						inPlane,
						restricted,
						level,
						At(ConeLevelRestriction, K, ν, p, C, D, S, r, n)),
					Named("m"))
				parts := b.Conjuncts(
					dominated,
					"the truncated terms of C at m are nonzero",
					"the value of D at n is at most that of C at m")
				nonzeroAtM, belowM := parts[0], parts[1]
				below := b.Have(
					"the value of C at m lies below the value of C at r, its truncated terms being nonzero",
					"cone_backed_value(K, p, cone_truncate(K, m, C), r) ≤ cone_rear_value(K, p, C, r)",
					By(functional, contextC, nonzeroAtM, At(cone_value.ConeLevelValueBelowRear, K, ν, p, C, m, r)))
				b.Show(
					"and so does the value of D at n",
					ByArith(belowM, below))
			}))
		rearBound := a.Have(
			"so at each radius the value of D is at most that of C",
			"∀r:real. cone_rear_value(K, p, D, r) ≤ cone_rear_value(K, p, C, r)",
			Derive(func(b *Argument) {
				r := b.FixAs[Real]("r")
				N, eventually := b.ObtainAs[Nat](
					"from some N on every level is a level of D",
					"∃N:num. ∀k:num. N ≤ k ⇒ cone_level(K, D, k)",
					By(cone_context.ConeEventualLevel.Read(contextD)),
					Named("N"))
				fromN := b.Have(
					"so from N on the value of each truncation of D is at most the value of C at r",
					"∀k:num. N ≤ k ⇒ cone_backed_value(K, p, cone_truncate(K, k, D), r) ≤ cone_rear_value(K, p, C, r)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						later := c.Assume()
						isLevel := c.Have(
							"k is a level of D",
							"cone_level(K, D, k)",
							By(eventually.At(k), later))
						c.Show(
							"whose truncated terms are nonzero",
							By(levels.At(r, k), contextD, isLevel, At(cone_context.ConeLevelIffNonzero, K, ν, D, k)))
					}))
				b.Show(
					"and what bounds the values of the levels from N on bounds the value at the radius",
					By(
						functional,
						contextD,
						fromN,
						At(
							cone_value.ConeRearValueLevelBound,
							K,
							ν,
							p,
							D,
							N,
							b.TermAs[Real]("cone_rear_value(K, p, C, r)"),
							r)))
			}))
		a.Show(
			"and the cone values, the limits of the values as the radius grows, compare as the values do",
			SplitConj(
				Case(
					"at each radius",
					By(rearBound)),
				Case(
					"in the limit",
					By(
						functional,
						contextC,
						contextD,
						rearBound,
						cone_value.ConeValueLimit.At(K, ν, p, C),
						cone_value.ConeValueLimit.At(K, ν, p, D),
						At(
							real_function_limits.LimitAtPosInfinityLessEq,
							a.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, D, r)"),
							a.TermAs[Fun[Real, Real]]("λr:real. cone_rear_value(K, p, C, r)"),
							a.TermAs[Real]("&0"),
							a.TermAs[Real]("cone_value(K, p, D)"),
							a.TermAs[Real]("cone_value(K, p, C)"))))))
	}),
})}
