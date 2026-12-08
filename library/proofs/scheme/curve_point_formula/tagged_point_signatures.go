package curve_point_formula

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteTaggedBlocks — choosing a finite tag and a local tuple for each
// of finitely many blocks amounts to choosing one finite signature and
// one global tuple, when each test reads only its own block's coordinates.
var FiniteTaggedBlocks = finiteTaggedBlocksThm{family.Add(registry.ProofEntry{
	Name: "FiniteTaggedBlocks",
	Key:  "prop_bb6ef92fd0a1b340",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "signatures", Text: "{θ:C → B | (∀b:C. b ∈ E ⇒ θ(b) ∈ J) ∧ (∀b:C. b ∉ E ⇒ θ(b) = d)}"},
		{Name: "local", Text: "∀b:C. b ∈ E ⇒ ∃t:B. ∃u:(num → A). t ∈ J ∧ «total»(u) ∧ W(b, t, u)"},
		{Name: "global", Text: "∃θ:(C → B). ∃ρ:(num → A). " +
			"    θ ∈ «signatures» ∧ «total»(ρ) ∧ (∀b:C. b ∈ E ⇒ W(b, θ(b), «blockRow»(ρ, b)))"},
	}, Binders: "∀E:set(C). " +
		"∀T:set(num). " +
		"∀J:set(B). " +
		"∀d:B. " +
		"∀k:set(A). " +
		"∀j:(C → num → num). " +
		"∀W:(C → B → (num → A) → bool).",
		Hypotheses: []string{"finite(E)", "finite(J)",
			"∀v:(C → num → A). " +
				"    (∀b:C. ∀i:num. b ∈ E ∧ i ∈ T ⇒ v(b, i) ∈ k) ⇒ " +
				"    ∃ρ:(num → A). «total»(ρ) ∧ (∀b:C. ∀i:num. b ∈ E ∧ i ∈ T ⇒ «blockRow»(ρ, b, i) = v(b, i))",
			"∀b:C. ∀t:B. ∀u v:(num → A). " +
				"    b ∈ E ∧ t ∈ J ∧ «total»(u) ∧ «total»(v) ∧ (∀i:num. i ∈ T ⇒ u(i) = v(i)) ⇒ " +
				"    (W(b, t, u) ⇔ W(b, t, v))"},
		Conclusion: "finite(«signatures») ∧ («local» ⇔ «global»)",
	}, func(
		a *Argument,
		E *Expr[Set[C]],
		T *Expr[Set[Nat]],
		J *Expr[Set[B]],
		d *Expr[B],
		k *Expr[Set[A]],
		j *Arrow[C, Fun[Nat, Nat]],
		W *Arrow[C, Fun[B, Fun[Fun[Nat, A], Bool]]],
		fe, fj, pack, ext Fact,
	) {
		sigs := a.Have(
			"these signatures form the finite function space from the block set to its tags",
			"finite(«signatures»)",
			By(fe, fj, cardinality.FiniteFunspace.At(E, J, d)))
		equiv := a.Have(
			"local choices and one global tuple give the same tests",
			"«local» ⇔ «global»",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"collect the locally chosen tags and entries",
					func(z *Argument, local Fact) {
						chooseT := z.TermAs[Fun[C, Fun[B, Bool]]](
							"λb:C. λt:B. ∃u:(num → A). t ∈ J ∧ «total»(u) ∧ W(b, t, u)")
						_, tags := z.ObtainAs[Fun[C, B]](
							"choose one permitted tag at every active block",
							"∃τ:(C → B). ∀b:C. b ∈ E ⇒ ∃u:(num → A). τ(b) ∈ J ∧ «total»(u) ∧ W(b, τ(b), u)",
							By(local, functions.ChooseOn.At(chooseT, E)),
							Named("τ"))
						chooseV := z.TermAs[Fun[C, Fun[Fun[Nat, A], Bool]]](
							"λb:C. λu:(num → A). τ(b) ∈ J ∧ «total»(u) ∧ W(b, τ(b), u)")
						v, assign := z.ObtainAs[Fun[C, Fun[Nat, A]]](
							"choose a carrier-valued tuple for each chosen tag",
							"∃v:(C → num → A). ∀b:C. b ∈ E ⇒ τ(b) ∈ J ∧ «total»(v(b)) ∧ W(b, τ(b), v(b))",
							By(tags, functions.ChooseOn.At(chooseV, E)),
							Named("v"))
						bounds := z.Have(
							"all coordinates to be packed are carrier-valued",
							"∀b:C. ∀i:num. b ∈ E ∧ i ∈ T ⇒ v(b, i) ∈ k",
							Derive(func(c *Argument) {
								x := c.FixAs[C]("b")
								c.FixAs[Nat]("i")
								mem := c.Assume()
								c.Show(
									"read the local tuple at this coordinate",
									By(Normalized, mem, assign.At(x)))
							}))
						rho, packed := z.ObtainAs[Fun[Nat, A]](
							"pack the local coordinates at the specified addresses",
							"∃ρ:(num → A). «total»(ρ) ∧ (∀b:C. ∀i:num. b ∈ E ∧ i ∈ T ⇒ «blockRow»(ρ, b, i) = v(b, i))",
							By(bounds, pack.At(v)),
							Named("ρ"))
						props := z.Conjuncts(
							packed,
							"the global tuple takes carrier values",
							"each addressed coordinate equals its original entry")
						def := z.Let("θ", z.Term("λb:C. COND(b ∈ E, τ(b), d)"))
						active := z.Have(
							"the extended signature retains the tag at every active block",
							"∀b:C. b ∈ E ⇒ θ(b) = τ(b) ∧ θ(b) ∈ J",
							z.ForEach(func(x *Expr[C]) Action { return By(def, assign.At(x)) }))
						away := z.Have(
							"inactive blocks have the prescribed default",
							"∀b:C. b ∉ E ⇒ θ(b) = d",
							By(def))
						inside := z.Have(
							"the extended tag assignment is a signature",
							"θ ∈ «signatures»",
							BySets(active, away))
						tests := z.Have(
							"every block test holds on the corresponding restriction of the global tuple",
							"∀b:C. b ∈ E ⇒ W(b, θ(b), «blockRow»(ρ, b))",
							Derive(func(c *Argument) {
								x := c.FixAs[C]("b")
								mem := c.Assume()
								u := c.TermAs[Fun[Nat, A]]("v(b)")
								row := c.TermAs[Fun[Nat, A]]("«blockRow»(ρ, b)")
								agree := c.Have(
									"the packed block agrees with its chosen local tuple",
									"∀i:num. i ∈ T ⇒ v(b, i) = «blockRow»(ρ, b, i)",
									c.ForEach(func(i *Expr[Nat]) Action { return By(mem, props[1].At(x, i)) }))
								allrow := c.Have(
									"the restriction of an everywhere carrier-valued tuple is carrier-valued",
									"«total»(«blockRow»(ρ, b))",
									Derive(func(r *Argument) {
										r.FixAs[Nat]("i")
										r.Show(
											"read the global value at this address",
											By(props[0].At(r.TermAs[Nat]("j(b, i)"))))
									}))
								raw := c.Have(
									"the original tuple has its chosen tag and passes its local test",
									"τ(b) ∈ J ∧ «total»(v(b)) ∧ W(b, τ(b), v(b))",
									By(Normalized, mem, assign.At(x)))
								same := c.Have(
									"the test reads only the active coordinates",
									"W(b, τ(b), v(b)) ⇔ W(b, τ(b), «blockRow»(ρ, b))",
									By(mem, raw, allrow, agree, ext.At(x, c.TermAs[B]("τ(b)"), u, row)))
								c.Show(
									"use the tag retained by the extended signature",
									By(Normalized, mem, active.At(x), raw, same))
							}))
						z.Take(z.TermAs[Fun[C, B]]("θ"))
						z.Take(rho)
						z.Show(
							"use this signature and its combined tuple",
							By(inside, props[0], tests))
					})
				b.Backward(
					"read a local choice at each active block",
					func(z *Argument, global Fact) {
						_, _, data := z.Unpack2As[Fun[C, B], Fun[Nat, A]](global, "θ", "ρ")
						props := z.Conjuncts(
							data,
							"the selected signature is admissible",
							"the global tuple is carrier-valued",
							"all active block tests hold")
						x := z.FixAs[C]("b")
						inside := z.Assume()
						tag := z.Have(
							"the signature's tag is permitted here",
							"θ(b) ∈ J",
							BySets(inside, props[0]))
						ok := z.Have(
							"this block is a carrier-valued local tuple",
							"«total»(«blockRow»(ρ, b))",
							Derive(func(r *Argument) {
								r.FixAs[Nat]("i")
								r.Show(
									"read the carrier value at its address",
									By(props[1].At(r.TermAs[Nat]("j(b, i)"))))
							}))
						z.Take(z.TermAs[B]("θ(b)"))
						z.Take(z.TermAs[Fun[Nat, A]]("«blockRow»(ρ, b)"))
						z.Show(
							"the block's tag and tuple pass its test",
							By(inside, tag, ok, props[2].At(x)))
					})
			}))
		a.Show(
			"the signatures form a finite set with exactly the required global witnesses",
			By(sigs, equiv))
	}),
})}

// TaggedPointAssignments recovers a family of prescribed points from one
// tagged tuple when each coordinate block can recover its own point. The
// point test may also prescribe coordinates of that block.
var TaggedPointAssignments = taggedPointAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "TaggedPointAssignments",
	Key:  "prop_e57cea0601fb3422",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "signatures", Text: "{θ:C → B | (∀b:C. b ∈ I ⇒ θ(b) ∈ J) ∧ (∀b:C. b ∉ I ⇒ θ(b) = d)}"},
			{Name: "test", Text: "λb:C. λt:B. λu:(num → A). λp:D. W(b, t, u) ∧ N(b, t, u) = p ∧ F(b, p, u)"},
		}, Binders: "∀I:set(C). " +
			"∀T:set(num). " +
			"∀J:set(B). " +
			"∀d:B. " +
			"∀k:set(A). " +
			"∀j:(C → num → num). " +
			"∀W:(C → B → (num → A) → bool). " +
			"∀N:(C → B → (num → A) → D). " +
			"∀F:(C → D → (num → A) → bool). " +
			"∀P:(C → D → bool).",
			Hypotheses: []string{
				"finite(I)",
				"finite(J)",
				"∀v:(C → num → A). " +
					"    (∀b:C. ∀i:num. b ∈ I ∧ i ∈ T ⇒ v(b, i) ∈ k) ⇒ " +
					"    ∃ρ:(num → A). «total»(ρ) ∧ (∀b:C. ∀i:num. b ∈ I ∧ i ∈ T ⇒ «blockRow»(ρ, b, i) = v(b, i))",
				"∀b:C. ∀t:B. ∀u v:(num → A). " +
					"    b ∈ I ∧ t ∈ J ∧ «total»(u) ∧ «total»(v) ∧ (∀i:num. i ∈ T ⇒ u(i) = v(i)) ⇒ " +
					"    (W(b, t, u) ⇔ W(b, t, v)) ∧ N(b, t, u) = N(b, t, v) ∧ (∀p:D. F(b, p, u) ⇔ F(b, p, v))",
				"∀b:C. ∀p:D. b ∈ I ⇒ (P(b, p) ⇔ ∃t:B. ∃u:(num → A). t ∈ J ∧ «total»(u) ∧ «test»(b, t, u, p))",
			},
			Conclusion: "finite(«signatures») ∧ " +
				"(∀Γ:(C → D). " +
				"    (∀b:C. b ∈ I ⇒ P(b, Γ(b))) ⇔ " +
				"    ∃θ:(C → B). ∃ρ:(num → A). " +
				"        θ ∈ «signatures» ∧ " +
				"        «total»(ρ) ∧ " +
				"        (∀b:C. " +
				"            b ∈ I ⇒ " +
				"            W(b, θ(b), «blockRow»(ρ, b)) ∧ " +
				"            N(b, θ(b), «blockRow»(ρ, b)) = Γ(b) ∧ " +
				"            F(b, Γ(b), «blockRow»(ρ, b))))",
		}, func(
			a *Argument,
			I *Expr[Set[C]],
			T *Expr[Set[Nat]],
			J *Expr[Set[B]],
			d *Expr[B],
			k *Expr[Set[A]],
			j *Expr[Fun[C, Fun[Nat, Nat]]],
			W *Expr[Fun[C, Fun[B, Fun[Fun[Nat, A], Bool]]]],
			N *Expr[Fun[C, Fun[B, Fun[Fun[Nat, A], D]]]],
			F *Expr[Fun[C, Fun[D, Fun[Fun[Nat, A], Bool]]]],
			P *Expr[Fun[C, Fun[D, Bool]]],
			h Fact,
		) {
			cond := a.Conjuncts(
				h,
				"the label set is finite",
				"the set of possible tags is finite",
				"coordinate blocks admit simultaneous assignments",
				"the local point data and prescribed coordinates read only the block",
				"each admissible point is represented by one tag and a "+
					"local tuple, and every such tuple gives an admissible point")
			sigs := a.Have(
				"the permitted signatures form a finite set",
				"finite(«signatures»)",
				By(cond[0], cond[1], cardinality.FiniteFunspace.At(I, J, d)))
			all := a.Have(
				"one signature and tuple recover exactly the admissible point assignments",
				"∀Γ:(C → D). "+
					"    (∀b:C. b ∈ I ⇒ P(b, Γ(b))) ⇔ "+
					"    ∃θ:(C → B). ∃ρ:(num → A). "+
					"        θ ∈ «signatures» ∧ "+
					"        «total»(ρ) ∧ "+
					"        (∀b:C. "+
					"            b ∈ I ⇒ "+
					"            W(b, θ(b), «blockRow»(ρ, b)) ∧ "+
					"            N(b, θ(b), «blockRow»(ρ, b)) = Γ(b) ∧ "+
					"            F(b, Γ(b), «blockRow»(ρ, b)))",
				Derive(func(z *Argument) {
					z.FixAs[Fun[C, D]]("Γ")
					test := z.TermAs[Fun[C, Fun[B, Fun[Fun[Nat, A], Bool]]]](
						"λb:C. λt:B. λu:(num → A). «test»(b, t, u, Γ(b))")
					loc := z.Have(
						"each test for its prescribed point reads only the block slots",
						Statement{
							Binders: "∀b:C. ∀t:B. ∀u v:(num → A).",
							Hypotheses: []string{
								"b ∈ I",
								"t ∈ J",
								"«total»(u)",
								"«total»(v)",
								"∀i:num. i ∈ T ⇒ u(i) = v(i)",
							},
							Conclusion: "«test»(b, t, u, Γ(b)) ⇔ «test»(b, t, v, Γ(b))",
						},
						Derive(func(y *Argument) {
							b := y.FixAs[C]("b")
							tag := y.FixAs[B]("t")
							u := y.FixAs[Fun[Nat, A]]("u")
							v := y.FixAs[Fun[Nat, A]]("v")
							active := y.Assume()
							parts := y.Conjuncts(
								GroupPremises(active, cond[3].At(b, tag, u, v)),
								"the two local tests have the same truth value",
								"the two tuples decode to the same point",
								"both tuples meet the same prescribed coordinates")
							y.Show(
								"use the three agreements at the prescribed point",
								By(Normalized, parts[0], parts[1], parts[2].At(y.TermAs[D]("Γ(b)"))))
						}))
					global := z.Conjuncts(
						GroupPremises(cond[0], cond[1], cond[2], loc, FiniteTaggedBlocks.At(I, T, J, d, k, j, test)),
						"the signature space is finite",
						"one global tuple is equivalent to the local choices")
					each := z.Have(
						"at every active label admissibility is representation by one local tuple",
						"∀b:C. b ∈ I ⇒ (P(b, Γ(b)) ⇔ ∃t:B. ∃u:(num → A). t ∈ J ∧ «total»(u) ∧ «test»(b, t, u, Γ(b)))",
						Derive(func(y *Argument) {
							b := y.FixAs[C]("b")
							active := y.Assume()
							y.Show(
								"specialize the point representation at this label",
								By(active, cond[4].At(b, y.TermAs[D]("Γ(b)"))))
						}))
					iff := z.Have(
						"representing the prescribed point at every label is simultaneous local representability",
						"(∀b:C. b ∈ I ⇒ P(b, Γ(b))) ⇔ "+
							"∀b:C. b ∈ I ⇒ ∃t:B. ∃u:(num → A). t ∈ J ∧ «total»(u) ∧ «test»(b, t, u, Γ(b))",
						Derive(func(y *Argument) {
							y.Iff()
							y.Forward(
								"choose a representation of each admissible point",
								func(v *Argument, admissible Fact) {
									b := v.FixAs[C]("b")
									in := v.Assume()
									v.Show(
										"read the local equivalence",
										By(in, admissible.At(b), each.At(b)))
								})
							y.Backward(
								"every represented point is admissible",
								func(v *Argument, rep Fact) {
									b := v.FixAs[C]("b")
									in := v.Assume()
									v.Show(
										"read the local equivalence",
										By(in, rep.At(b), each.At(b)))
								})
						}))
					z.Show(
						"identify the local choices with their packed global representation",
						By(iff, global[1]))
				}))
			a.Show(
				"use the finite space of signatures and the simultaneous representation",
				By(sigs, all))
		}),
})}

// FixedAndAffinePointSignatures labels the varying points by an affine
// branch or by one of the finitely many constant points. Fixed labels take
// their prescribed constant point, and the first label takes an affine row.
var FixedAndAffinePointSignatures = fixedAndAffinePointSignaturesThm{family.Add(registry.ProofEntry{
	Name: "FixedAndAffinePointSignatures",
	Key:  "prop_77f899940065a06d",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "isCandidate", Text: "λa:prod(bool, prod(bool, C)). fst(a)"},
			{Name: "branchFlag", Text: "λa:prod(bool, prod(bool, C)). fst(snd(a))"},
			{Name: "point", Text: "λa:prod(bool, prod(bool, C)). snd(snd(a))"},
			{Name: "tag", Text: "λf:bool. λg:bool. λp:C. (f, g, p)"},
			{Name: "permitted", Text: "λb:B. λa:prod(bool, prod(bool, C)). " +
				"    (b ∈ Afix ⇒ «isCandidate»(a) ∧ «point»(a) = fixed(b)) ∧ (b = o ⇒ ¬«isCandidate»(a))"},
			{Name: "baseSigs", Text: "{θ:B → prod(bool, prod(bool, C)) | " +
				"    (∀b:B. b ∈ I ⇒ θ(b) ∈ «tagSet») ∧ (∀b:B. b ∉ I ⇒ θ(b) = «default»)}"},
			{Name: "signatures", Text: "{θ:B → prod(bool, prod(bool, C)) | " +
				"    θ ∈ «baseSigs» ∧ (∀b:B. b ∈ I ⇒ «permitted»(b, θ(b)))}"},
			{Name: "Wrow", Text: "λa:prod(bool, prod(bool, C)). λu:(num → A). " +
				"    COND(«isCandidate»(a), ⊤, W(«branchFlag»(a), u))"},
			{Name: "Nrow", Text: "λa:prod(bool, prod(bool, C)). λu:(num → A). " +
				"    COND(«isCandidate»(a), «point»(a), N(«branchFlag»(a), u))"},
			{Name: "pinned", Text: "λb:B. λp:C. λu:(num → A). b = o ⇒ F(p, u)"},
			{Name: "allowed", Text: "λb:B. λp:C. p ∈ Y ∧ (b ∈ Afix ⇒ p = fixed(b)) ∧ (b = o ⇒ p ∈ A₀)"},
			{Name: "local", Text: "λb:B. λa:prod(bool, prod(bool, C)). λu:(num → A). λp:C. " +
				"    «permitted»(b, a) ∧ «Wrow»(a, u) ∧ «Nrow»(a, u) = p ∧ «pinned»(b, p, u)"},
			{Name: "global", Text: "λρ:(num → A). λθ:(B → prod(bool, prod(bool, C))). ∀b:B. " +
				"    b ∈ I ⇒ «Wrow»(θ(b), «row»(ρ, b))"},
			{Name: "matches", Text: "λΓ:(B → C). λρ:(num → A). λθ:(B → prod(bool, prod(bool, C))). ∀b:B. " +
				"    b ∈ I ⇒ «Nrow»(θ(b), «row»(ρ, b)) = Γ(b) ∧ «pinned»(b, Γ(b), «row»(ρ, b))"},
		},
			Binders: "∀I Afix:set(B). " +
				"∀o:B. " +
				"∀Y A₀ X:set(C). " +
				"∀p₀:C. " +
				"∀fixed:(B → C). " +
				"∀k:set(A). " +
				"∀e:A. " +
				"∀T:set(num). " +
				"∀j:(B → num → num). " +
				"∀W:(bool → (num → A) → bool). " +
				"∀N:(bool → (num → A) → C). " +
				"∀F:(C → (num → A) → bool).",
			Hypotheses: []string{
				"finite(I)",
				"finite(X)",
				"p₀ ∈ X",
				"X ⊆ Y",
				"A₀ ⊆ Y",
				"∀p:C. p ∈ Y ∧ p ∉ A₀ ⇒ p ∈ X",
				"o ∈ I",
				"o ∉ Afix",
				"∀b:B. b ∈ Afix ⇒ fixed(b) ∈ X",
				"e ∈ k",
				"∀v:(B → num → A). " +
					"    (∀b:B. ∀i:num. b ∈ I ∧ i ∈ T ⇒ v(b, i) ∈ k) ⇒ " +
					"    ∃ρ:(num → A). «total»(ρ) ∧ (∀b:B. ∀i:num. b ∈ I ∧ i ∈ T ⇒ «row»(ρ, b, i) = v(b, i))",
				"∀f:bool. ∀u v:(num → A). " +
					"    «total»(u) ∧ «total»(v) ∧ (∀i:num. i ∈ T ⇒ u(i) = v(i)) ⇒ " +
					"    (W(f, u) ⇔ W(f, v)) ∧ N(f, u) = N(f, v) ∧ (∀p:C. F(p, u) ⇔ F(p, v))",
				"∀p:C. p ∈ A₀ ⇒ ∃f:bool. ∃u:(num → A). «total»(u) ∧ W(f, u) ∧ N(f, u) = p ∧ F(p, u)",
				"∀f:bool. ∀u:(num → A). «total»(u) ∧ W(f, u) ⇒ N(f, u) ∈ A₀",
				"∀f:bool. ∀u:(num → A). ∀p:C. «total»(u) ∧ W(f, u) ∧ p ∈ A₀ ∧ F(p, u) ⇒ N(f, u) = p",
			},
			Conclusion: "finite(«signatures») ∧ " +
				"(∀Γ:(B → C). " +
				"    (∀b:B. b ∈ I ⇒ «allowed»(b, Γ(b))) ⇔ " +
				"    ∃θ:(B → prod(bool, prod(bool, C))). ∃ρ:(num → A). " +
				"        θ ∈ «signatures» ∧ «total»(ρ) ∧ «global»(ρ, θ) ∧ «matches»(Γ, ρ, θ)) ∧ " +
				"(∀θ:(B → prod(bool, prod(bool, C))). ∀ρ:(num → A). ∀p:C. " +
				"    θ ∈ «signatures» ∧ «total»(ρ) ∧ «global»(ρ, θ) ∧ p ∈ A₀ ∧ F(p, «row»(ρ, o)) ⇒ " +
				"    «Nrow»(θ(o), «row»(ρ, o)) = p)",
		}, func(
			a *Argument,
			I, Afix *Expr[Set[B]],
			o *Expr[B],
			Y, A0, X *Expr[Set[C]],
			p0 *Expr[C],
			fixed *Expr[Fun[B, C]],
			k *Expr[Set[A]],
			e *Expr[A],
			T *Expr[Set[Nat]],
			j *Expr[Fun[B, Fun[Nat, Nat]]],
			W *Expr[Fun[Bool, Fun[Fun[Nat, A], Bool]]],
			N *Expr[Fun[Bool, Fun[Fun[Nat, A], C]]],
			F *Expr[Fun[C, Fun[Fun[Nat, A], Bool]]],
			given Fact,
		) {
			type tag = Prod[Bool, Prod[Bool, C]]
			data := a.Conjuncts(
				given,
				"the point labels are finite",
				"the constant candidates are finite",
				"a default candidate is available",
				"each constant candidate is a point",
				"each affine point belongs to the point set",
				"all nonaffine points are constant candidates",
				"the first label is active",
				"the first label is not fixed",
				"each prescribed fixed point is a constant candidate",
				"a filler for local tuples is available",
				"the block addresses can carry a simultaneous tuple",
				"affine tests, decoded points and prescribed coordinates depend only on their active slots",
				"every affine point has a matching tuple in one of the two affine branches",
				"every tuple passing an affine branch decodes to an affine point",
				"an affine tuple is determined as a point by matching its prescribed coordinates")
			bools := a.TermAs[Set[Bool]]("«bools»")
			tagSet := a.TermAs[Set[tag]]("«tagSet»")
			tagDefault := a.TermAs[tag]("«default»")
			tail := a.TermAs[Set[Prod[Bool, C]]]("set_cross(«bools», X)")
			sigs := a.TermAs[Set[Fun[B, tag]]]("«signatures»")
			base := a.TermAs[Set[Fun[B, tag]]]("«baseSigs»")
			truth := a.TermAs[Bool]("⊤")
			falsehood := a.TermAs[Bool]("⊥")
			finite := a.Have(
				"there are finitely many constant and affine tags",
				"finite(«tagSet»)",
				By(
					data[1],
					cardinality.FiniteBool,
					finite_set.FiniteProduct.At(bools, X),
					finite_set.FiniteProduct.At(bools, tail)))
			baseFinite := a.Have(
				"the default-extended signatures form a finite family",
				"finite(«baseSigs»)",
				By(data[0], finite, cardinality.FiniteFunspace.At(I, tagSet, tagDefault)))
			subs := a.Have(
				"the admissible signatures are among those finite assignments",
				"«signatures» ⊆ «baseSigs»",
				BySets())
			allowedFinite := a.Have(
				"there are finitely many admissible signatures",
				"finite(«signatures»)",
				By(baseFinite, subs, finite_set.FiniteSubset.At(sigs, base)))
			makeTag := a.Have(
				"a tag can be formed from any candidate and either choice of booleans",
				Statement{
					Binders: "∀f g:bool. ∀p:C.",
					Hypotheses: []string{
						"p ∈ X",
					},
					Conclusion: "«tag»(f, g, p) ∈ «tagSet» ∧ " +
						"«isCandidate»(«tag»(f, g, p)) = f ∧ " +
						"«branchFlag»(«tag»(f, g, p)) = g ∧ " +
						"«point»(«tag»(f, g, p)) = p",
				},
				Derive(func(z *Argument) {
					f := z.FixAs[Bool]("f")
					g := z.FixAs[Bool]("g")
					p := z.FixAs[C]("p")
					in := z.Assume()
					gp := z.TermAs[Prod[Bool, C]]("(g, p)")
					within := z.Have(
						"the branch flag and the candidate form an active pair",
						"(g, p) ∈ set_cross(«bools», X)",
						BySets(in, set_product.InCross.At(bools, X, g, p)))
					z.Show(
						"adjoin the constant flag and read the three projections",
						BySets(
							within,
							set_product.InCross.At(bools, tail, f, gp),
							pairs.Fst.At(f, gp),
							pairs.Snd.At(f, gp),
							pairs.Fst.At(g, p),
							pairs.Snd.At(g, p)))
				}))
			cand := a.Have(
				"the point component of every possible tag is a constant candidate",
				"∀s:prod(bool, prod(bool, C)). s ∈ «tagSet» ⇒ «point»(s) ∈ X",
				Derive(func(z *Argument) {
					s := z.FixAs[tag]("s")
					in := z.Assume()
					z.Show(
						"read the nested product memberships",
						By(
							in,
							set_product.InCrossProjections.At(bools, tail, s),
							set_product.InCrossProjections.At(bools, X, z.TermAs[Prod[Bool, C]]("snd(s)"))))
				}))
			filler := a.Have(
				"the constant filler gives a scalar-valued local tuple",
				"«total»(λi:num. e)",
				By(data[9]))
			repConst := a.Have(
				"a constant tag recovers a fixed or exceptional point away from the first label",
				Statement{
					Binders: "∀b:B. ∀p:C.",
					Hypotheses: []string{
						"b ≠ o",
						"p ∈ X",
						"b ∈ Afix ⇒ p = fixed(b)",
					},
					Conclusion: "∃s:prod(bool, prod(bool, C)). ∃u:(num → A). " +
						"    s ∈ «tagSet» ∧ «total»(u) ∧ «local»(b, s, u, p)",
				},
				Derive(func(z *Argument) {
					z.FixAs[B]("b")
					p := z.FixAs[C]("p")
					active := z.Conjuncts(
						z.Assume(),
						"the first label is not being assigned",
						"the chosen point is a constant candidate",
						"it has the prescribed value if this label is fixed")
					s := z.TermAs[tag]("«tag»(⊤, ⊥, p)")
					u := z.TermAs[Fun[Nat, A]]("λi:num. e")
					tagInfo := z.Conjuncts(
						GroupPremises(active[1], makeTag.At(truth, falsehood, p)),
						"this constant tag belongs to the tag set",
						"the constant flag is true",
						"the affine branch flag is false",
						"its point component is the prescribed point")
					z.Take(s)
					z.Take(u)
					z.Show(
						"the constant tuple and the constant tag recover this point",
						By(Normalized, active[0], active[2], tagInfo[0], tagInfo[1], tagInfo[3], filler))
				}))
			repAff := a.Have(
				"each affine point is represented at a varying label with its optional prescribed coordinates",
				Statement{
					Binders: "∀b:B. ∀p:C.",
					Hypotheses: []string{
						"b ∉ Afix",
						"p ∈ A₀",
					},
					Conclusion: "∃s:prod(bool, prod(bool, C)). ∃u:(num → A). " +
						"    s ∈ «tagSet» ∧ «total»(u) ∧ «local»(b, s, u, p)",
				},
				Derive(func(z *Argument) {
					z.FixAs[B]("b")
					p := z.FixAs[C]("p")
					in := z.Conjuncts(
						z.Assume(),
						"the label is not fixed",
						"the prescribed point is affine")
					f, u, local := z.Unpack2As[Bool, Fun[Nat, A]](GroupPremises(in[1], data[12].At(p)), "f", "u")
					info := z.Conjuncts(
						GroupPremises(data[2], makeTag.At(falsehood, f, p0)),
						"the chosen affine tag belongs to the tag set",
						"the constant flag is false",
						"it has the chosen branch flag",
						"its dummy point is the default candidate")
					z.Take(z.TermAs[tag]("«tag»(⊥, f, p₀)"))
					z.Take(u)
					z.Show(
						"use the affine tuple that matches this point",
						By(Normalized, local, in[0], info[0], info[1], info[2]))
				}))
			choices := a.Have(
				"the allowed points at a label are exactly those recovered by one valid local tag",
				Statement{
					Binders: "∀b:B. ∀p:C.",
					Hypotheses: []string{
						"b ∈ I",
					},
					Conclusion: "«allowed»(b, p) ⇔ " +
						"∃s:prod(bool, prod(bool, C)). ∃u:(num → A). s ∈ «tagSet» ∧ «total»(u) ∧ «local»(b, s, u, p)",
				},
				Derive(func(z *Argument) {
					b := z.FixAs[B]("b")
					p := z.FixAs[C]("p")
					z.Assume()
					z.Iff()
					z.Forward(
						"choose a fixed, affine, or exceptional representation",
						func(y *Argument, admiss Fact) {
							parts := y.Conjuncts(
								admiss,
								"the prescribed value is a point",
								"fixed labels have their prescribed values",
								"the first point lies in the affine locus")
							y.Cases(y.Term("b ∈ Afix"))
							y.When(
								"the label carries a fixed point",
								func(v *Argument, in Fact) {
									v.Show(
										"take its prescribed constant tag",
										By(in, data[7], data[8].At(b), parts[1], repConst.At(b, p)))
								})
							y.Otherwise(
								"the label can vary",
								func(v *Argument, out Fact) {
									v.Cases(v.Term("p ∈ A₀"))
									v.When(
										"the point is affine",
										func(w *Argument, aff Fact) {
											w.Show(
												"use an affine branch",
												By(out, aff, repAff.At(b, p)))
										})
									v.Otherwise(
										"the point is outside the affine locus",
										func(w *Argument, ex Fact) {
											w.Show(
												"use its exceptional constant tag",
												By(out, ex, parts[0], parts[1], parts[2], data[5].At(p), repConst.At(b, p)))
										})
								})
						})
					z.Backward(
						"read the type of the point carried by a local tag",
						func(y *Argument, rep Fact) {
							s, u, hyp := y.Unpack2As[tag, Fun[Nat, A]](rep, "s", "u")
							c := y.Conjuncts(
								hyp,
								"the tag is allowed in the finite type",
								"the local tuple is scalar-valued",
								"fixed labels force their chosen point",
								"the first tag is affine",
								"the branch is legal",
								"the decoded point is the specified point",
								"the first row has the prescribed coordinates")
							y.Cases(y.Term("«isCandidate»(s)"))
							y.When(
								"the tag carries a fixed candidate",
								func(v *Argument, fixed Fact) {
									v.Show(
										"the candidate is a point, has its fixed-label value, and is away from the first label",
										BySets(fixed, c[0], c[2], c[3], c[5], cand.At(s), data[3]))
								})
							y.Otherwise(
								"the tag carries an affine tuple",
								func(v *Argument, aff Fact) {
									v.Show(
										"its decoded point lies in the affine locus",
										BySets(aff, c[1], c[2], c[4], c[5], data[13].At(v.TermAs[Bool]("«branchFlag»(s)"), u), data[4]))
								})
						})
				}))
			test := a.TermAs[Fun[B, Fun[tag, Fun[Fun[Nat, A], Bool]]]](
				"λb:B. λs:prod(bool, prod(bool, C)). λu:(num → A). «permitted»(b, s) ∧ «Wrow»(s, u)")
			read := a.TermAs[Fun[B, Fun[tag, Fun[Fun[Nat, A], C]]]]("λb:B. «Nrow»")
			pin := a.TermAs[Fun[B, Fun[C, Fun[Fun[Nat, A], Bool]]]]("«pinned»")
			prop := a.TermAs[Fun[B, Fun[C, Bool]]]("«allowed»")
			ext := a.Have(
				"these branch conditions, decoded points and prescribed coordinates depend only on the local slots",
				Statement{
					Binders: "∀b:B. ∀s:prod(bool, prod(bool, C)). ∀u v:(num → A).",
					Hypotheses: []string{
						"b ∈ I",
						"s ∈ «tagSet»",
						"«total»(u)",
						"«total»(v)",
						"∀i:num. i ∈ T ⇒ u(i) = v(i)",
					},
					Conclusion: "(«permitted»(b, s) ∧ «Wrow»(s, u) ⇔ «permitted»(b, s) ∧ «Wrow»(s, v)) ∧ " +
						"«Nrow»(s, u) = «Nrow»(s, v) ∧ " +
						"(∀p:C. «pinned»(b, p, u) ⇔ «pinned»(b, p, v))",
				},
				Derive(func(z *Argument) {
					z.FixAs[B]("b")
					z.FixAs[tag]("s")
					u := z.FixAs[Fun[Nat, A]]("u")
					v := z.FixAs[Fun[Nat, A]]("v")
					active := z.Conjuncts(
						z.Assume(),
						"the label is active",
						"the tag is available",
						"the first local tuple is scalar-valued",
						"the second local tuple is scalar-valued",
						"the local tuples agree on the local slots")
					local := z.Conjuncts(
						GroupPremises(
							active[2], active[3], active[4], data[11].At(z.TermAs[Bool]("«branchFlag»(s)"), u, v)),
						"the affine tests agree",
						"the decoded affine points agree",
						"the prescribed coordinates agree")
					z.Cases(z.Term("«isCandidate»(s)"))
					z.When(
						"both rows decode to a constant",
						func(y *Argument, f Fact) {
							y.Show(
								"only the prescribed coordinates need comparison",
								By(Normalized, f, local[2]))
						})
					z.Otherwise(
						"the tag is affine",
						func(y *Argument, f Fact) {
							y.Show(
								"use the affine branch and coordinate agreements",
								By(Normalized, f, local[0], local[1], local[2]))
						})
				}))
			packed := a.Conjuncts(
				GroupPremises(
					data[0],
					finite,
					data[10],
					ext,
					choices,
					TaggedPointAssignments.At(I, T, tagSet, tagDefault, k, j, test, read, pin, prop)),
				"the full space of signatures is finite",
				"the combined tuples recover exactly the allowed point assignments")
			cover := a.Have(
				"permitted signatures and their legal tuples give exactly the prescribed point assignments",
				"∀Γ:(B → C). "+
					"    (∀b:B. b ∈ I ⇒ «allowed»(b, Γ(b))) ⇔ "+
					"    ∃θ:(B → prod(bool, prod(bool, C))). ∃ρ:(num → A). "+
					"        θ ∈ «signatures» ∧ «total»(ρ) ∧ «global»(ρ, θ) ∧ «matches»(Γ, ρ, θ)",
				Derive(func(z *Argument) {
					gamma := z.FixAs[Fun[B, C]]("Γ")
					z.Iff()
					z.Forward(
						"retain the simultaneous signature and all its permitted labels",
						func(y *Argument, good Fact) {
							theta, rho, rec := y.Obtain2As[Fun[B, tag], Fun[Nat, A]](
								"the slots can realize all these points together",
								"∃θ:(B → prod(bool, prod(bool, C))). ∃ρ:(num → A). "+
									"    θ ∈ «baseSigs» ∧ «total»(ρ) ∧ (∀b:B. b ∈ I ⇒ «local»(b, θ(b), «row»(ρ, b), Γ(b)))",
								By(good, packed[1].At(gamma)))
							rr := y.Conjuncts(
								rec,
								"the signature is in the ambient family",
								"the tuple is scalar-valued",
								"every label recovers the prescribed point")
							perms := y.Have(
								"the signature uses only permitted tags",
								"θ ∈ «signatures»",
								BySets(rr[0], rr[2]))
							y.Take(theta)
							y.Take(rho)
							y.Show(
								"keep all local tests and point identities",
								By(perms, rr[1], rr[2]))
						})
					z.Backward(
						"read an allowed point at each active label",
						func(y *Argument, wit Fact) {
							theta, rho, ok := y.Unpack2As[Fun[B, tag], Fun[Nat, A]](wit, "θ", "ρ")
							rr := y.Conjuncts(
								ok,
								"the signature uses permitted tags",
								"the tuple lies in the parameter carrier",
								"every branch test holds",
								"each decoded point is prescribed and its first coordinates match")
							base := y.Have(
								"the permitted signature lies in its ambient family and respects every local restriction",
								"θ ∈ «baseSigs» ∧ (∀b:B. b ∈ I ⇒ «permitted»(b, θ(b)))",
								BySets(rr[0]))
							all := y.Have(
								"each local row recovers its prescribed point",
								"∀b:B. b ∈ I ⇒ «local»(b, θ(b), «row»(ρ, b), Γ(b))",
								y.ForEach(func(b *Expr[B]) Action { return By(base, rr[2].At(b), rr[3].At(b)) }))
							out := y.Have(
								"the full tagged representation exists",
								"∃θ:(B → prod(bool, prod(bool, C))). ∃ρ:(num → A). "+
									"    θ ∈ «baseSigs» ∧ «total»(ρ) ∧ (∀b:B. b ∈ I ⇒ «local»(b, θ(b), «row»(ρ, b), Γ(b)))",
								Witness(theta),
								Witness(rho),
								By(base, rr[1], all))
							y.Show(
								"use the point assignments characterized by this representation",
								By(out, packed[1].At(gamma)))
						})
				}))
			firstPoint := a.Have(
				"the first row recovers any affine point whose coordinates it matches",
				Statement{
					Binders: "∀θ:(B → prod(bool, prod(bool, C))). ∀ρ:(num → A). ∀p:C.",
					Hypotheses: []string{
						"θ ∈ «signatures»",
						"«total»(ρ)",
						"«global»(ρ, θ)",
						"p ∈ A₀",
						"F(p, «row»(ρ, o))",
					},
					Conclusion: "«Nrow»(θ(o), «row»(ρ, o)) = p",
				},
				Derive(func(z *Argument) {
					z.FixAs[Fun[B, tag]]("θ")
					z.FixAs[Fun[Nat, A]]("ρ")
					p := z.FixAs[C]("p")
					active := z.Conjuncts(
						z.Assume(),
						"the tags are permitted",
						"the global tuple is scalar-valued",
						"the specialized rows are legal",
						"the prescribed point is affine",
						"the first coordinates match that point")
					aff := z.Have(
						"the first active label selects an affine branch",
						"¬«isCandidate»(θ(o))",
						BySets(data[6], active[0]))
					valid := z.Have(
						"the first local tuple takes values in the carrier",
						"«total»(«row»(ρ, o))",
						Derive(func(y *Argument) {
							y.FixAs[Nat]("i")
							y.Show(
								"look up that global coordinate",
								By(active[1].At(y.TermAs[Nat]("j(o, i)"))))
						}))
					z.Show(
						"apply recovery on the selected affine branch",
						By(
							aff,
							data[6],
							valid,
							active[2].At(o),
							active[3],
							active[4],
							data[14].At(z.TermAs[Bool]("«branchFlag»(θ(o))"), z.TermAs[Fun[Nat, A]]("«row»(ρ, o)"), p)))
				}))
			a.Show(
				"use the finite signature family, its point assignments and first-point recovery",
				By(allowedFinite, cover, firstPoint))
		}),
})}

// PinnedSignatureWitnesses — an admissible point labeling with a
// specified value is represented by a legal signature whose tuple has
// the coordinates of that point. Tests may read all active labels.
var PinnedSignatureWitnesses = pinnedSignatureWitnessesThm{family.Add(registry.ProofEntry{
	Name: "PinnedSignatureWitnesses",
	Key:  "prop_121c5354a7a484c3",
	Build: family.Theorem(Statement{Abbrev: Abbrev{
		{Name: "agreeOnLabels", Text: "λγ:(B → D). λδ:(B → D). ∀b:B. b ∈ I ⇒ γ(b) = δ(b)"},
		{Name: "rep", Text: "λγ:(B → D). λs:C. λu:(num → A). " +
			"    s ∈ S ∧ «total»(u) ∧ W(s, u) ∧ (∀b:B. b ∈ I ⇒ N(s, u, b) = γ(b) ∧ (b = o ⇒ pin(γ(b), u)))"},
	},
		Binders: "∀I:set(B). " +
			"∀o:B. " +
			"∀k:set(A). " +
			"∀S:set(C). " +
			"∀W:(C → (num → A) → bool). " +
			"∀N:(C → (num → A) → B → D). " +
			"∀allow T:((B → D) → bool). " +
			"∀aff:(D → bool). " +
			"∀pin:(D → (num → A) → bool). " +
			"∀p:D.",
		Hypotheses: []string{
			"o ∈ I",
			"∀γ:(B → D). allow(γ) ⇔ ∃s:C. ∃u:(num → A). «rep»(γ, s, u)",
			"∀s:C. ∀u:(num → A). ∀q:D. s ∈ S ∧ «total»(u) ∧ W(s, u) ∧ aff(q) ∧ pin(q, u) ⇒ N(s, u, o) = q",
			"∀γ δ:(B → D). «agreeOnLabels»(γ, δ) ⇒ (T(γ) ⇔ T(δ))",
			"aff(p)",
		},
		Conclusion: "(∃γ:(B → D). allow(γ) ∧ γ(o) = p ∧ T(γ)) ⇔ " +
			"∃s:C. ∃u:(num → A). s ∈ S ∧ «total»(u) ∧ W(s, u) ∧ pin(p, u) ∧ T(N(s, u))",
	}, func(
		a *Argument,
		I *Expr[Set[B]],
		o *Expr[B],
		k *Expr[Set[A]],
		S *Expr[Set[C]],
		W *Arrow[C, Fun[Fun[Nat, A], Bool]],
		N *Arrow[C, Fun[Fun[Nat, A], Fun[B, D]]],
		allow, T *Arrow[Fun[B, D], Bool],
		aff *Arrow[D, Bool],
		pin *Arrow[D, Fun[Fun[Nat, A], Bool]],
		p *Expr[D],
		present, cover, unique, local, inChart Fact,
	) {
		type env = Fun[Nat, A]
		type assignment = Fun[B, D]
		a.Iff()
		a.Forward(
			"choose coordinates representing the admissible labeling",
			func(z *Argument, exists Fact) {
				gamma, ok := z.UnpackAs[assignment](exists, "γ")
				s, u, row := z.Obtain2As[C, env](
					"choose a legal signature and its representing tuple",
					"∃s:C. ∃u:(num → A). «rep»(γ, s, u)",
					By(ok, cover.At(gamma)),
					Named("s", "u"))
				actual := z.TermAs[assignment]("N(s, u)")
				same := z.Have(
					"these two labelings agree on the active alphabet",
					"«agreeOnLabels»(N(s, u), γ)",
					By(row))
				pinned := z.Have(
					"the distinguished entry carries the coordinates of p",
					"pin(p, u)",
					By(Normalized, present, ok, row))
				z.Take(s)
				z.Take(u)
				z.Show(
					"test the same point assignment in its coordinates",
					By(row, pinned, same, ok, local.At(actual, gamma)))
			})
		a.Backward(
			"take the point labeling read from the signature",
			func(z *Argument, exists Fact) {
				s, u, ok := z.Unpack2As[C, env](exists, "s", "u")
				actual := z.TermAs[assignment]("N(s, u)")
				x := z.Have(
					"the distinguished label is the specified point",
					"N(s, u, o) = p",
					By(ok, inChart, unique.At(s, u, p)))
				agrees := z.Have(
					"the tuple represents its own labeling with the required pin",
					"∀b:B. b ∈ I ⇒ N(s, u, b) = N(s, u, b) ∧ (b = o ⇒ pin(N(s, u, b), u))",
					Derive(func(y *Argument) {
						y.FixAs[B]("b")
						y.Assume()
						y.Show(
							"at the distinguished label use its identified point",
							By(x, ok))
					}))
				certified := z.Have(
					"this labeling occurs in the representation",
					"∃s':C. ∃v:(num → A). «rep»(N(s, u), s', v)",
					Witness(s),
					Witness(u),
					By(ok, agrees))
				z.Take(actual)
				z.Show(
					"the covering property makes this labeling admissible",
					By(certified, cover.At(actual), x, ok))
			})
	}),
})}
