package curve_point_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	li "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	mr "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	pe "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"
	fs "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	fn "github.com/euc-ai/xugo/library/proofs/sets/functions"
	ns "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// CurvePointSignatureCoverage enumerates the finite signatures for a set
// of moving and fixed curve points. Matching the coordinate and basis
// evaluations of the first affine point recovers that point.
var CurvePointSignatureCoverage = curvePointSignatureCoverageThm{family.Add(registry.ProofEntry{
	Name: "CurvePointSignatureCoverage",
	Key:  "prop_f5a4a8930b57206a",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "atSlot", Text: "λu:(num → A). ∀m:num. m ∈ T ⇒ u(m) ∈ k"},
			{Name: "Y", Text: "{P:prod(set(A), set(A)) | «closed»(P)}"},
			{Name: "A0", Text: "{P:prod(set(A), set(A)) | «affine»(P)}"},
			{Name: "test", Text: "λf:bool. «van»(D(f))"},
			{Name: "matches", Text: "λΓ:(B → prod(set(A), set(A))). " +
				"λθ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"λρ:(num → A). " +
				"∀b:B. " +
				"    b ∈ I ⇒ «labelPoint»(θ, ρ, b) = Γ(b) ∧ (b = o ⇒ «pin»(Γ(b), «row»(ρ, b)))"},
		},
			Binders: "∀L:field_on(A). " +
				"∀k U V W E:set(A). " +
				"∀t:A. " +
				"∀T:set(num). " +
				"∀slot:(A → num). " +
				"∀i:num. " +
				"∀D:(bool → set((num → num) → A)). " +
				"∀M:set(A). " +
				"∀N:(bool → set(A)). " +
				"∀H:(A → (num → num) → A). " +
				"∀G:(bool → A → (num → num) → A). " +
				"∀c:((num → num) → A). " +
				"∀d:(bool → (num → num) → A). " +
				"∀I Afix:set(B). " +
				"∀o:B. " +
				"∀X:set(prod(set(A), set(A))). " +
				"∀p₀:prod(set(A), set(A)). " +
				"∀fixed:(B → prod(set(A), set(A))). " +
				"∀j:(B → num → num).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"0 ∈ T",
				"∀z:A. z ∈ E ⇒ slot(z) ∈ T",
				"finite(I)",
				"finite(X)",
				"p₀ ∈ X",
				"∀P:prod(set(A), set(A)). P ∈ X ⇒ «closed»(P)",
				"∀P:prod(set(A), set(A)). «closed»(P) ∧ fst(P) = U ⇒ P ∈ X",
				"o ∈ I",
				"o ∉ Afix",
				"∀b:B. b ∈ Afix ⇒ fixed(b) ∈ X",
				"∀v:(B → num → A). " +
					"    (∀b:B. ∀m:num. b ∈ I ∧ m ∈ T ⇒ v(b, m) ∈ k) ⇒ " +
					"    ∃ρ:(num → A). «total»(ρ) ∧ (∀b:B. ∀m:num. b ∈ I ∧ m ∈ T ⇒ «row»(ρ, b, m) = v(b, m))",
				"affine_branch_presentation(L, k, t, U, V, W, E, slot, i, T, D, M, N, H, G, c, d)",
				"∀P:prod(set(A), set(A)). " +
					"    «affine»(P) ⇒ " +
					"    ∃u:(num → A). «total»(u) ∧ «pin»(P, u) ∧ (u(0) = L.zero ∨ L.mul(u(0), u(i)) = L.one)",
			},
			Conclusion: "finite(«sigs») ∧ " +
				"(∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∀b:B. " +
				"    θ ∈ «sigs» ∧ b ∈ I ⇒ «pt»(θ(b)) ∈ X) ∧ " +
				"(∀Γ:(B → prod(set(A), set(A))). " +
				"    (∀b:B. b ∈ I ⇒ «allow»(b, Γ(b))) ⇔ " +
				"    ∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃ρ:(num → A). " +
				"        θ ∈ «sigs» ∧ «total»(ρ) ∧ «legal»(θ, ρ) ∧ «matches»(Γ, θ, ρ)) ∧ " +
				"(∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∀ρ:(num → A). ∀P:prod(set(A), set(A)). " +
				"    θ ∈ «sigs» ∧ «total»(ρ) ∧ «legal»(θ, ρ) ∧ «affine»(P) ∧ «pin»(P, «row»(ρ, o)) ⇒ " +
				"    «labelPoint»(θ, ρ, o) = P)",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, U, V, W, E *Expr[Set[A]],
			t *Expr[A],
			T *Expr[Set[Nat]],
			slot *Expr[Fun[A, Nat]],
			i *Expr[Nat],
			D *Expr[Fun[Bool, Set[pointParameterPolynomial]]],
			M *Expr[Set[A]],
			N *Expr[Fun[Bool, Set[A]]],
			H *Expr[Fun[A, pointParameterPolynomial]],
			G *Expr[Fun[Bool, Fun[A, pointParameterPolynomial]]],
			c *Expr[pointParameterPolynomial],
			d *Expr[Fun[Bool, pointParameterPolynomial]],
			I, Afix *Expr[Set[B]],
			o *Expr[B],
			X *Expr[Set[Prod[Set[A], Set[A]]]],
			p0 *Expr[Prod[Set[A], Set[A]]],
			fixed *Expr[Fun[B, Prod[Set[A], Set[A]]]],
			j *Expr[Fun[B, Fun[Nat, Nat]]],
			given Fact,
		) {
			type poly = pointParameterPolynomial
			type point = Prod[Set[A], Set[A]]
			type tag = Prod[Bool, Prod[Bool, point]]
			h := a.Conjuncts(
				given,
				"the datum is a curve over the line",
				"the first coordinate has a local slot",
				"the chosen basis coordinates have local slots",
				"the point labels are finite",
				"the constant candidates are finite",
				"the default point belongs to the constant candidates",
				"every constant candidate is a closed point",
				"the candidates include the complement of the first chart",
				"the first label is active",
				"the first point is not fixed",
				"all prescribed fixed points are among the candidates",
				"the addresses can carry a simultaneous tuple of scalar parameters",
				"the two affine branches present the closed points of the first chart",
				"every affine point has a matching tuple with zero or invertible first coordinate")
			presentation := a.Conjuncts(
				a.Unfolded(h[12], AffineBranchPresentationDef),
				"the first family is finite",
				"its generators are first-chart polynomials",
				"the residue of t is a scalar polynomial",
				"each branch has polynomial tests, generators and residues and realizes and recovers its points")
			branch := func(z *Argument, f *Expr[Bool]) []Fact {
				return z.Conjuncts(
					presentation[3].At(f),
					"the branch equations are finite",
					"they are local scalar polynomials",
					"the second family is finite",
					"its generators are second-chart polynomials",
					"the residue of t⁻¹ is a scalar polynomial",
					"a solution gives an affine point on its branch, and a matching point is the branch's point")
			}
			LL := a.TermAs[field.FieldOps[A]]("L")
			R := a.TermAs[RingOps[A]]("field_ring(L)")
			Kr := a.TermAs[RingOps[A]]("«K»")
			C0 := a.TermAs[RingOps[A]]("«C0»")
			C1 := a.TermAs[RingOps[A]]("«C1»")
			zero := a.TermAs[A]("L.zero")
			univ := a.TermAs[Set[point]]("«Y»")
			aff := a.TermAs[Set[point]]("«A0»")
			eqs := a.TermAs[Fun[Bool, Fun[Fun[Nat, A], Bool]]]("«test»")
			pts := a.TermAs[Fun[Bool, Fun[Fun[Nat, A], point]]]("«aff»")
			pins := a.TermAs[Fun[point, Fun[Fun[Nat, A], Bool]]]("«pin»")
			z0 := a.TermAs[Nat]("0")
			yes := a.TermAs[Bool]("⊤")
			no := a.TermAs[Bool]("⊥")
			chart := a.Have(
				"the two charts are subrings containing the common constant subfield",
				"subfield(L, k) ∧ subring(field_ring(L), U) ∧ subring(field_ring(L), V) ∧ k ⊆ U ∧ k ⊆ V",
				BySets(h[0], algebraic_curve.CurveOverItsLine.Read(L).At(k, U, V, W, t)))
			rs := a.Conjuncts(
				chart,
				"the constants form a subfield",
				"the first chart is a subring",
				"the second chart is a subring",
				"the constants lie in the first chart",
				"the constants lie in the second chart")
			ringK := a.Have(
				"the constant ring is commutative",
				"comm_ring_on(«K»)",
				By(
					L,
					rs[0],
					field.SubfieldSubring.At(LL, k),
					field.RingOn.Read(L),
					comm_ring.SubringRingOn.At(R, k)))
			ring0 := a.Have(
				"the first chart is a commutative ring",
				"comm_ring_on(«C0»)",
				By(field.RingOn.Read(L), rs[1], comm_ring.SubringRingOn.At(R, U)))
			ring1 := a.Have(
				"the second chart is a commutative ring",
				"comm_ring_on(«C1»)",
				By(field.RingOn.Read(L), rs[2], comm_ring.SubringRingOn.At(R, V)))
			zeroIn := a.Have(
				"the constant zero can fill inactive coordinates",
				"L.zero ∈ k",
				By(L, rs[0], field.SubfieldZero.At(LL, k)))
			xs := a.Have(
				"the constant candidates lie in the closed point set",
				"X ⊆ «Y»",
				BySets(h[6]))
			inc := a.Have(
				"the affine points are closed points",
				"«A0» ⊆ «Y»",
				BySets())
			rest := a.Have(
				"every nonaffine closed point lies in the fixed candidate set",
				"∀P:prod(set(A), set(A)). P ∈ «Y» ∧ P ∉ «A0» ⇒ P ∈ X",
				a.ForEach(func(P *Expr[point]) Action { return BySets(h[7].At(P)) }))
			short := a.Have(
				"a scalar-valued tuple takes scalar values on the local slots",
				"∀u:(num → A). «total»(u) ⇒ «atSlot»(u)",
				Derive(func(z *Argument) {
					z.FixAs[Fun[Nat, A]]("u")
					u := z.Assume()
					x := z.FixAs[Nat]("x")
					z.Assume()
					z.Show(
						"read the scalar value at the selected local slot",
						By(u.At(x)))
				}))
			spans := a.Have(
				"an ideal given by polynomials in local slots depends only on those slots",
				Statement{
					Binders: "∀Z:ring_ops(A). ∀J:set(A). ∀B₁:(A → (num → num) → A). ∀u v:(num → A).",
					Hypotheses: []string{
						"comm_ring_on(Z)",
						"k ⊆ Z.carrier",
						"∀z:A. z ∈ J ⇒ B₁(z) ∈ polynomial_algebra(Z, T)",
						"«total»(u)",
						"∀z:num. z ∈ T ⇒ u(z) = v(z)",
					},
					Conclusion: "«span»(Z, B₁, J, u) = «span»(Z, B₁, J, v)",
				},
				Derive(func(z *Argument) {
					Z := z.FixAs[RingOps[A]]("Z")
					J := z.FixAs[Set[A]]("J")
					z.FixAs[Fun[A, poly]]("B₁")
					u := z.FixAs[Fun[Nat, A]]("u")
					v := z.FixAs[Fun[Nat, A]]("v")
					p := z.Conjuncts(
						z.Assume(),
						"the chart ring is commutative",
						"the constants lie in its carrier",
						"the generators are chart parameter polynomials",
						"the tuple is scalar-valued",
						"both tuples agree on the local slots")
					ag := z.Have(
						"both assignments have common chart values on the local slots",
						"∀z:num. z ∈ T ⇒ u(z) ∈ Z.carrier ∧ u(z) = v(z)",
						z.ForEach(func(x *Expr[Nat]) Action { return BySets(p[1], p[3].At(x), p[4].At(x)) }))
					same := z.Have(
						"the generator polynomials evaluate equally",
						"∀x:A. x ∈ J ⇒ polynomial_value(Z, B₁(x), u) = polynomial_value(Z, B₁(x), v)",
						Derive(func(y *Argument) {
							xx := y.FixAs[A]("x")
							in := y.Assume()
							y.Show(
								"use the local slots of this generator",
								By(
									p[0],
									in,
									p[2].At(xx),
									ag,
									pe.ParameterEvaluationOnSlots.At(Z, T, y.TermAs[poly]("B₁(x)"), u, v)))
						}))
					z.Show(
						"equal generator images generate the same ideal",
						By(
							same,
							set_image.ImageCongruence.At(
								z.TermAs[Fun[A, A]]("λx:A. polynomial_value(Z, B₁(x), u)"),
								z.TermAs[Fun[A, A]]("λx:A. polynomial_value(Z, B₁(x), v)"),
								J)))
				}))
			ext := a.Have(
				"the affine equations, point pairs and prescribed coordinate tests depend only on local slots",
				Statement{
					Binders: "∀f:bool. ∀u v:(num → A).",
					Hypotheses: []string{
						"«total»(u)",
						"«total»(v)",
						"∀z:num. z ∈ T ⇒ u(z) = v(z)",
					},
					Conclusion: "(«test»(f, u) ⇔ «test»(f, v)) ∧ " +
						"«aff»(f, u) = «aff»(f, v) ∧ " +
						"(∀P:prod(set(A), set(A)). «pin»(P, u) ⇔ «pin»(P, v))",
				},
				Derive(func(z *Argument) {
					f := z.FixAs[Bool]("f")
					u := z.FixAs[Fun[Nat, A]]("u")
					v := z.FixAs[Fun[Nat, A]]("v")
					in := z.Conjuncts(
						z.Assume(),
						"the first tuple is scalar-valued",
						"the second tuple is scalar-valued",
						"the tuples agree on the local slots")
					rows := branch(z, f)
					agree := z.Have(
						"the assignments agree in the scalar ring on the local slots",
						"∀x:num. x ∈ T ⇒ u(x) ∈ «K».carrier ∧ u(x) = v(x)",
						z.ForEach(func(x *Expr[Nat]) Action { return By(in[0].At(x), in[2].At(x)) }))
					same := z.Have(
						"each equation has equal values at the two inputs",
						"∀p:((num → num) → A). p ∈ D(f) ⇒ polynomial_value(«K», p, u) = polynomial_value(«K», p, v)",
						Derive(func(y *Argument) {
							p := y.FixAs[poly]("p")
							mem := y.Assume()
							pIn := y.Have(
								"the active equation is a local polynomial",
								"p ∈ polynomial_algebra(«K», T)",
								BySets(mem, rows[1]))
							y.Show(
								"test the equation on the common coordinates",
								By(ringK, pIn, agree, pe.ParameterEvaluationOnSlots.At(Kr, T, p, u, v)))
						}))
					van := z.Have(
						"both inputs solve exactly the same branch equations",
						"«test»(f, u) ⇔ «test»(f, v)",
						By(same))
					chartEq := z.Have(
						"both inputs give the same affine point pair",
						"«aff»(f, u) = «aff»(f, v)",
						By(
							ring0,
							ring1,
							rs[3],
							rs[4],
							presentation[1],
							rows[3],
							in[0],
							in[2],
							spans.At(C0, M, H, u, v),
							spans.At(C1, z.TermAs[Set[A]]("N(f)"), z.TermAs[Fun[A, poly]]("G(f)"), u, v)))
					eqSlots := z.Have(
						"the coordinate slot and all basis slots have identical values",
						"u(0) = v(0) ∧ (∀x:A. x ∈ E ⇒ u(slot(x)) = v(slot(x)))",
						Derive(func(y *Argument) {
							basis := y.Have(
								"the tuples agree at every basis slot",
								"∀x:A. x ∈ E ⇒ u(slot(x)) = v(slot(x))",
								Derive(func(c *Argument) {
									x := c.FixAs[A]("x")
									ok := c.Assume()
									c.Show(
										"use the local address for this basis vector",
										By(ok, h[2].At(x), in[2].At(c.TermAs[Nat]("slot(x)"))))
								}))
							y.Show(
								"include the slot for the line coordinate",
								By(h[1], in[2].At(z0), basis))
						}))
					pin := z.Have(
						"a point has the same prescribed coordinates at both inputs",
						"∀P:prod(set(A), set(A)). «pin»(P, u) ⇔ «pin»(P, v)",
						By(eqSlots))
					z.Show(
						"combine the three local readings",
						By(van, chartEq, pin))
				}))
			intro := a.Have(
				"each affine point can be realized in one of the two branches with its coordinates prescribed",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"P ∈ «A0»",
					},
					Conclusion: "∃f:bool. ∃u:(num → A). «total»(u) ∧ «test»(f, u) ∧ «aff»(f, u) = P ∧ «pin»(P, u)",
				},
				Derive(func(z *Argument) {
					P := z.FixAs[point]("P")
					in := z.Assume()
					member := z.Have(
						"this point is on the affine chart",
						"«affine»(P)",
						BySets(in))
					u, ok := z.UnpackAs[Fun[Nat, A]](GroupPremises(member, h[13].At(P)), "u")
					raw := z.Conjuncts(
						ok,
						"the tuple takes constant values",
						"the line coordinate is prescribed",
						"the basis values are prescribed",
						"the first coordinate is zero or has an inverse in its slot")
					legal := z.Simplified(GroupPremises(raw[0], short.At(u)))
					z.Cases(z.Term("u(0) = L.zero"))
					z.When(
						"the first coordinate is zero",
						func(y *Argument, isZero Fact) {
							rep := y.Conjuncts(
								GroupPremises(legal, branch(y, no)[5].At(u)),
								"legal zero-branch tuples give affine points",
								"zero-branch tuples recover a point with matching coordinates")
							y.Take(no)
							y.Take(u)
							y.Show(
								"use the zero branch realization",
								By(Normalized, raw[0], raw[1], raw[2], member, isZero, rep[1].At(P)))
						})
					z.Otherwise(
						"the first coordinate is nonzero",
						func(y *Argument, out Fact) {
							rep := y.Conjuncts(
								GroupPremises(legal, branch(y, yes)[5].At(u)),
								"legal inverse-branch tuples give affine points",
								"inverse-branch tuples recover a point with matching coordinates")
							y.Take(yes)
							y.Take(u)
							y.Show(
								"use the inverse branch realization",
								By(Normalized, raw[0], raw[1], raw[2], raw[3], member, out, rep[1].At(P)))
						})
				}))
			points := a.Have(
				"every affine branch passing its equations gives an affine point",
				"∀f:bool. ∀u:(num → A). «total»(u) ∧ «test»(f, u) ⇒ «aff»(f, u) ∈ «A0»",
				Derive(func(z *Argument) {
					f := z.FixAs[Bool]("f")
					u := z.FixAs[Fun[Nat, A]]("u")
					in := z.Conjuncts(
						z.Assume(),
						"the tuple is scalar-valued",
						"the branch equations hold")
					legal := z.Simplified(GroupPremises(in[0], short.At(u)))
					rep := z.Conjuncts(
						GroupPremises(legal, branch(z, f)[5].At(u)),
						"legal branch tuples give affine points",
						"the matching coordinates recover that point")
					z.Show(
						"read the constructed affine point",
						BySets(in[1], rep[0]))
				}))
			identify := a.Have(
				"a legal affine row recovers any affine point matching its coordinate and basis values",
				Statement{
					Binders: "∀f:bool. ∀u:(num → A). ∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«total»(u)",
						"«test»(f, u)",
						"P ∈ «A0»",
						"«pin»(P, u)",
					},
					Conclusion: "«aff»(f, u) = P",
				},
				Derive(func(z *Argument) {
					f := z.FixAs[Bool]("f")
					u := z.FixAs[Fun[Nat, A]]("u")
					P := z.FixAs[point]("P")
					in := z.Conjuncts(
						z.Assume(),
						"the tuple is scalar-valued",
						"the branch is legal",
						"the point belongs to the affine chart",
						"the specified line coordinate matches",
						"the specified basis values match")
					legal := z.Simplified(GroupPremises(in[0], short.At(u)))
					rep := z.Conjuncts(
						GroupPremises(legal, branch(z, f)[5].At(u)),
						"the legal row has its branch condition",
						"any point with matching coordinates realizes that branch")
					z.Show(
						"apply the matching-point conclusion to the present branch",
						BySets(in[1], in[2], in[3], in[4], rep[0], rep[1].At(P)))
				}))
			raw := a.Conjuncts(
				GroupPremises(
					h[3],
					h[4],
					h[5],
					xs,
					inc,
					rest,
					h[8],
					h[9],
					h[10],
					zeroIn,
					h[11],
					ext,
					intro,
					points,
					identify,
					FixedAndAffinePointSignatures.At(
						I, Afix, o, univ, aff, X, p0, fixed, k, zero, T, j, eqs, pts, pins)),
				"the admissible case signatures form a finite set",
				"the signatures recover exactly the given closed-point assignments",
				"the first label recovers the prescribed affine point")
			cand := a.Have(
				"the point named in every active tag is a constant candidate",
				"∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∀b:B. θ ∈ «sigs» ∧ b ∈ I ⇒ «pt»(θ(b)) ∈ X",
				Derive(func(z *Argument) {
					z.FixAs[Fun[B, tag]]("θ")
					z.FixAs[B]("b")
					inside := z.Assume()
					tr := z.TermAs[tag]("θ(b)")
					bs := z.TermAs[Set[Bool]]("«bools»")
					tail := z.TermAs[Set[Prod[Bool, point]]]("set_cross(«bools», X)")
					valid := z.Have(
						"the selected tag lies in the finite product",
						"θ(b) ∈ «tagSet»",
						BySets(inside))
					z.Show(
						"read the last component of that product",
						By(
							valid,
							set_product.InCrossProjections.At(bs, tail, tr),
							set_product.InCrossProjections.At(bs, X, z.TermAs[Prod[Bool, point]]("snd(θ(b))"))))
				}))
			a.Show(
				"use the finite case signatures and their pointwise recovery",
				BySets(raw[0], cand, raw[1], raw[2]))
		}),
})}

// CurvePointPolynomialPresentations gives a finite set of signatures for
// a collection of points. For each signature one system of scalar equations
// represents legality and two polynomial families generate the chart ideals.
var CurvePointPolynomialPresentations = curvePointPolynomialPresentationsThm{family.Add(registry.ProofEntry{
	Name: "CurvePointPolynomialPresentations",
	Key:  "prop_be5d60b694ba8586",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "charts", Text: "λZ:set((num → num) → A). " +
				"λJ₀:(B → set(A)). " +
				"λJ₁:(B → set(A)). " +
				"λH₀:(B → A → (num → num) → A). " +
				"λH₁:(B → A → (num → num) → A). " +
				"λc₀:(B → (num → num) → A). " +
				"λc₁:(B → (num → num) → A). " +
				"λlegalAt:((num → A) → bool). " +
				"λpointAt:((num → A) → B → prod(set(A), set(A))). " +
				"    finite(Z) ∧ " +
				"    Z ⊆ polynomial_algebra(«K», S) ∧ " +
				"    (∀b:B. b ∈ I ⇒ finite(J₀(b)) ∧ finite(J₁(b))) ∧ " +
				"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ J₀(b) ⇒ H₀(b, z) ∈ polynomial_algebra(«C0», S)) ∧ " +
				"    (∀b:B. ∀z:A. b ∈ I ∧ z ∈ J₁(b) ⇒ H₁(b, z) ∈ polynomial_algebra(«C1», S)) ∧ " +
				"    (∀b:B. b ∈ I ⇒ c₀(b) ∈ polynomial_algebra(«K», S) ∧ c₁(b) ∈ polynomial_algebra(«K», S)) ∧ " +
				"    (∀u:(num → A). «total»(u) ⇒ («van»(Z, u) ⇔ legalAt(u))) ∧ " +
				"    (∀u:(num → A). ∀b:B. " +
				"        «total»(u) ∧ b ∈ I ⇒ " +
				"        pointAt(u, b) = («span»(«C0», H₀(b), J₀(b), u), «span»(«C1», H₁(b), J₁(b), u))) ∧ " +
				"    (∀u:(num → A). ∀b:B. " +
				"        «total»(u) ∧ legalAt(u) ∧ b ∈ I ⇒ " +
				"        «factors»(pointAt(u, b), «val»(u, c₀(b)), «val»(u, c₁(b)))) ∧ " +
				"    (∀u v:(num → A). «total»(u) ∧ «total»(v) ∧ «agree»(u, v) ⇒ (legalAt(u) ⇔ legalAt(v))) ∧ " +
				"    (∀u v:(num → A). ∀b:B. " +
				"        «total»(u) ∧ «total»(v) ∧ «agree»(u, v) ∧ b ∈ I ⇒ pointAt(u, b) = pointAt(v, b))"},
		},
			Binders: "∀L:field_on(A). " +
				"∀k U V W E:set(A). " +
				"∀t:A. " +
				"∀T S:set(num). " +
				"∀slot:(A → num). " +
				"∀i:num. " +
				"∀D:(bool → set((num → num) → A)). " +
				"∀M:set(A). " +
				"∀N:(bool → set(A)). " +
				"∀H:(A → (num → num) → A). " +
				"∀G:(bool → A → (num → num) → A). " +
				"∀c:((num → num) → A). " +
				"∀d:(bool → (num → num) → A). " +
				"∀I Afix:set(B). " +
				"∀o:B. " +
				"∀X:set(prod(set(A), set(A))). " +
				"∀p₀:prod(set(A), set(A)). " +
				"∀fixed:(B → prod(set(A), set(A))). " +
				"∀j:(B → num → num).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"0 ∈ T",
				"∀z:A. z ∈ E ⇒ slot(z) ∈ T",
				"finite(I)",
				"finite(X)",
				"p₀ ∈ X",
				"∀P:prod(set(A), set(A)). P ∈ X ⇒ «closed»(P)",
				"∀P:prod(set(A), set(A)). «closed»(P) ∧ fst(P) = U ⇒ P ∈ X",
				"o ∈ I",
				"o ∉ Afix",
				"∀b:B. b ∈ Afix ⇒ fixed(b) ∈ X",
				"∀v:(B → num → A). " +
					"    (∀b:B. ∀m:num. b ∈ I ∧ m ∈ T ⇒ v(b, m) ∈ k) ⇒ " +
					"    ∃ρ:(num → A). «total»(ρ) ∧ (∀b:B. ∀m:num. b ∈ I ∧ m ∈ T ⇒ «row»(ρ, b, m) = v(b, m))",
				"∀b:B. b ∈ I ⇒ ∀z:num. z ∈ T ⇒ j(b, z) ∈ S",
				"∀P:prod(set(A), set(A)). " +
					"    «affine»(P) ⇒ " +
					"    ∃u:(num → A). «total»(u) ∧ «pin»(P, u) ∧ (u(0) = L.zero ∨ L.mul(u(0), u(i)) = L.one)",
				"∀P:prod(set(A), set(A)). P ∈ X ⇒ biaffine_regular_point(field_ring(L), k, U, V, W, P)",
				"affine_branch_presentation(L, k, t, U, V, W, E, slot, i, T, D, M, N, H, G, c, d)",
			},
			Conclusion: "∃Cases:set(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"∃valid:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → (num → A) → bool). " +
				"∃Nrow:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → " +
				"        (num → A) → " +
				"        B → " +
				"        prod(set(A), set(A))). " +
				"    finite(Cases) ∧ " +
				"    (∀Γ:(B → prod(set(A), set(A))). " +
				"        (∀b:B. b ∈ I ⇒ «allow»(b, Γ(b))) ⇔ " +
				"        ∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃u:(num → A). " +
				"            θ ∈ Cases ∧ " +
				"            «total»(u) ∧ " +
				"            valid(θ, u) ∧ " +
				"            (∀b:B. b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pin»(Γ(b), «row»(u, b))))) ∧ " +
				"    (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"    ∀u:(num → A). " +
				"    ∀P:prod(set(A), set(A)). " +
				"        θ ∈ Cases ∧ «total»(u) ∧ valid(θ, u) ∧ «affine»(P) ∧ «pin»(P, «row»(u, o)) ⇒ " +
				"        Nrow(θ, u, o) = P) ∧ " +
				"    (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"        θ ∈ Cases ⇒ " +
				"        ∃Z:set((num → num) → A). " +
				"        ∃J₀ J₁:(B → set(A)). " +
				"        ∃H₀ H₁:(B → A → (num → num) → A). " +
				"        ∃c₀ c₁:(B → (num → num) → A). " +
				"            «charts»(Z, J₀, J₁, H₀, H₁, c₀, c₁, valid(θ), Nrow(θ)))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, U, V, W, E *Expr[Set[A]],
			t *Expr[A],
			T, S *Expr[Set[Nat]],
			slot *Expr[Fun[A, Nat]],
			i *Expr[Nat],
			D *Expr[Fun[Bool, Set[pointParameterPolynomial]]],
			M *Expr[Set[A]],
			N *Expr[Fun[Bool, Set[A]]],
			H *Expr[Fun[A, pointParameterPolynomial]],
			G *Expr[Fun[Bool, Fun[A, pointParameterPolynomial]]],
			c *Expr[pointParameterPolynomial],
			d *Expr[Fun[Bool, pointParameterPolynomial]],
			I, Afix *Expr[Set[B]],
			o *Expr[B],
			X *Expr[Set[Prod[Set[A], Set[A]]]],
			p0 *Expr[Prod[Set[A], Set[A]]],
			fixed *Expr[Fun[B, Prod[Set[A], Set[A]]]],
			j *Expr[Fun[B, Fun[Nat, Nat]]],
			given Fact,
		) {
			type poly = pointParameterPolynomial
			type point = Prod[Set[A], Set[A]]
			type sig = Fun[B, Prod[Bool, Prod[Bool, point]]]
			type vals = Fun[Nat, A]
			LL := a.TermAs[field.FieldOps[A]]("L")
			h := a.Conjuncts(
				given,
				"the datum is a curve over the line",
				"the first coordinate has a local slot",
				"the basis has local slots",
				"the labels are finite",
				"the constant candidates are finite",
				"the default point is a candidate",
				"all candidates are closed points",
				"the candidates cover the complement of the first chart",
				"the first label is active",
				"the first label is free",
				"the prescribed points belong to the candidates",
				"local scalar assignments can be packed simultaneously",
				"each local slot has a global address",
				"every affine point has a scalar coordinate tuple",
				"the constant candidates are regular points",
				"the two affine branches present the closed points of the first chart")
			classified := a.Conjuncts(
				GroupPremises(
					L,
					h[0],
					h[1],
					h[2],
					h[3],
					h[4],
					h[5],
					h[6],
					h[7],
					h[8],
					h[9],
					h[10],
					h[11],
					h[15],
					h[13],
					At(CurvePointSignatureCoverage,
						LL, k, U, V, W, E, t, T, slot, i, D, M, N, H, G, c, d, I, Afix, o, X, p0, fixed, j)),
				"the signatures form a finite set",
				"each active tag names a constant candidate",
				"the point lists are exactly the realized assignments",
				"the distinguished local row recovers the prescribed affine point")
			Q0, Q1, q0, q1, models := a.Unpack4As[Fun[point, Set[A]], Fun[point, Set[A]], Fun[point, A], Fun[point, A]](
				GroupPremises(L, h[0], h[14], ConstantPointPolynomialFamilies.At(LL, k, U, V, W, t, T, X)),
				"Q₀",
				"Q₁",
				"q₀",
				"q₁")
			sigma := a.TermAs[Set[sig]]("«sigs»")
			valid := a.TermAs[Fun[sig, Fun[vals, Bool]]]("«legal»")
			decode := a.TermAs[Fun[sig, Fun[vals, Fun[B, point]]]]("«labelPoint»")
			a.Take(sigma)
			a.Take(valid)
			a.Take(decode)
			charts := a.Have(
				"each active signature has its own scalar equations, ideal generators and coordinate residues",
				Statement{
					Binders: "∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))).",
					Hypotheses: []string{
						"θ ∈ «sigs»",
					},
					Conclusion: "∃Z:set((num → num) → A). " +
						"∃J₀ J₁:(B → set(A)). " +
						"∃H₀ H₁:(B → A → (num → num) → A). " +
						"∃c₀ c₁:(B → (num → num) → A). " +
						"    «charts»(Z, J₀, J₁, H₀, H₁, c₀, c₁, «legal»(θ), «labelPoint»(θ))",
				},
				Derive(func(z *Argument) {
					theta := z.FixAs[sig]("θ")
					active := z.Assume()
					cand := z.Have(
						"every active label names an allowed candidate",
						"∀b:B. b ∈ I ⇒ «pt»(θ(b)) ∈ X",
						z.ForEach(func(b *Expr[B]) Action { return By(active, classified[1].At(theta, b)) }))
					Z, ok := z.UnpackAs[Set[poly]](
						GroupPremises(
							L,
							h[0],
							h[3],
							h[12],
							cand,
							h[6],
							h[15],
							models,
							At(TaggedChartPointPolynomials,
								LL, k, U, V, W, E, t, slot, i, I, T, S, j, X, theta, D, M, N, H, G, c, d, Q0, Q1, q0, q1)),
						"Z")
					data := z.Conjuncts(
						ok,
						"the scalar equations are finite",
						"the equations use the global parameter set",
						"the two sets of chart generators are finite",
						"the first generators are global chart polynomials",
						"the second generators are global chart polynomials",
						"the two residues are global scalar polynomials",
						"vanishing is equivalent to legality",
						"the generated pair is the decoded point",
						"the two chart factors belong to every legal pair",
						"vanishing depends only on global parameters",
						"the generated points depend only on global parameters")
					z.Take(Z)
					z.Take(z.TermAs[Fun[B, Set[A]]]("«J0»"))
					z.Take(z.TermAs[Fun[B, Set[A]]]("«J1»"))
					z.Take(z.TermAs[Fun[B, Fun[A, poly]]]("«global0»"))
					z.Take(z.TermAs[Fun[B, Fun[A, poly]]]("«global1»"))
					z.Take(z.TermAs[Fun[B, poly]]("«gc»"))
					z.Take(z.TermAs[Fun[B, poly]]("«gd»"))
					facts := z.Have(
						"the factors belong to the decoded point on legal assignments",
						Statement{
							Binders: "∀u:(num → A). ∀b:B.",
							Hypotheses: []string{
								"«total»(u)",
								"«legal»(θ, u)",
								"b ∈ I",
							},
							Conclusion: "«factors»(«labelPoint»(θ, u, b), «val»(u, «gc»(b)), «val»(u, «gd»(b)))",
						},
						Derive(func(y *Argument) {
							u := y.FixAs[vals]("u")
							b := y.FixAs[B]("b")
							req := y.Assume()
							y.Show(
								"identify the generated pair and the legal scalar solution",
								By(req, data[6].At(u), data[7].At(u, b), data[8].At(u, b)))
						}))
					lv := z.Have(
						"legality depends only on the global parameter addresses",
						"∀u v:(num → A). «total»(u) ∧ «total»(v) ∧ «agree»(u, v) ⇒ («legal»(θ, u) ⇔ «legal»(θ, v))",
						Derive(func(y *Argument) {
							u := y.FixAs[vals]("u")
							v := y.FixAs[vals]("v")
							req := y.Assume()
							y.Show(
								"use the vanishing test at both inputs",
								By(req, data[6].At(u), data[6].At(v), data[9].At(u, v)))
						}))
					lp := z.Have(
						"the decoded points depend only on global parameter addresses",
						Statement{
							Binders: "∀u v:(num → A). ∀b:B.",
							Hypotheses: []string{
								"«total»(u)",
								"«total»(v)",
								"«agree»(u, v)",
								"b ∈ I",
							},
							Conclusion: "«labelPoint»(θ, u, b) = «labelPoint»(θ, v, b)",
						},
						Derive(func(y *Argument) {
							u := y.FixAs[vals]("u")
							v := y.FixAs[vals]("v")
							b := y.FixAs[B]("b")
							req := y.Assume()
							y.Show(
								"identify the generated pairs at both inputs",
								By(req, data[7].At(u, b), data[7].At(v, b), data[10].At(u, v, b)))
						}))
					z.Show(
						"assemble both finite chart presentations and the scalar domain",
						By(data[0], data[1], data[2], data[3], data[4], data[5], data[6], data[7], facts, lv, lp))
				}))
			a.Show(
				"retain all realized lists, pinned first points and chart presentations",
				By(classified[0], classified[2], classified[3], charts))
		}),
})}

// CurvePointParameterSignatures presents a finite configuration of points
// with a distinguished affine point and prescribed fixed points. Every
// signature has polynomial equations and generators on both charts.
var CurvePointParameterSignatures = curvePointParameterSignaturesThm{family.Add(registry.ProofEntry{
	Name: "CurvePointParameterSignatures",
	Key:  "prop_eaf144f4024f57e9",
	Build: family.Theorem(
		Statement{Abbrev: Abbrev{
			{Name: "inf", Text: "{P:prod(set(A), set(A)) | «closed»(P) ∧ fst(P) = U}"},
			{Name: "candidates", Text: "insert(p₀, «inf» ∪ image(fixed, Afix))"},
			{Name: "line", Text: "λt:A. restrict_ring(field_ring(L), polynomial_image(field_ring(L), k, t))"},
			{Name: "module", Text: "λU:set(A). restrict_module(regular_module(field_ring(L)), U)"},
			{Name: "basis", Text: "λU:set(A). λE:set(A). λx:A. " +
				"    module_on(«line»(x), «module»(U)) ∧ module_basis(«line»(x), «module»(U), E)"},
			{Name: "indices", Text: "λt:A. λE:set(A). {z:A | z = t ∨ z ∈ E}"},
			{Name: "pinAt", Text: "λn₀:num. λh:(A → num). λP:prod(set(A), set(A)). λu:(num → A). " +
				"    regular_point_evaluation(field_ring(L), k, U, V, P, t) = u(n₀) ∧ " +
				"    (∀e:A. e ∈ E ⇒ regular_point_evaluation(field_ring(L), k, U, V, P, e) = u(h(e)))"},
			{Name: "tResidue", Text: "polynomial_algebra_var(«K», 0)"},
			{Name: "localMatch", Text: "λθ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"λu:(num → A). " +
				"∀b:B. " +
				"    b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(0, slot, Γ(b), λi:num. u(j(b, i))))"},
			{Name: "globalMatch", Text: "λθ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"λu:(num → A). " +
				"∀b:B. " +
				"    b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(j(o, 0), λe:A. j(o, slot(e)), Γ(b), u))"},
			{Name: "localRep", Text: "∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃u:(num → A). " +
				"    θ ∈ Cases ∧ «total»(u) ∧ valid(θ, u) ∧ «localMatch»(θ, u)"},
		},
			Binders: "∀L:field_on(A). " +
				"∀k U V W E F:set(A). " +
				"∀t:A. " +
				"∀I Afix:set(B). " +
				"∀o:B. " +
				"∀p₀:prod(set(A), set(A)). " +
				"∀fixed:(B → prod(set(A), set(A))).",
			Hypotheses: []string{
				"curve_over_line(L, k, t, U, V, W)",
				"∀P:prod(set(A), set(A)). «closed»(P) ⇒ biaffine_regular_point(field_ring(L), k, U, V, W, P)",
				"finite(E)",
				"finite(F)",
				"«basis»(U, E, t)",
				"«basis»(V, F, L.inv(t))",
				"finite(«inf»)",
				"«closed»(p₀)",
				"finite(I)",
				"Afix ⊆ I",
				"o ∈ I",
				"o ∉ Afix",
				"∀b:B. b ∈ Afix ⇒ «closed»(fixed(b))",
			},
			Conclusion: "∃n i₀:num. ∃h:(A → num). " +
				"    i₀ < n ∧ " +
				"    injective_on(E, h) ∧ " +
				"    (∀e:A. e ∈ E ⇒ h(e) < n ∧ h(e) ≠ i₀) ∧ " +
				"    (∃Cases:set(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"    ∃valid:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → (num → A) → bool). " +
				"    ∃Nrow:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → " +
				"            (num → A) → " +
				"            B → " +
				"            prod(set(A), set(A))). " +
				"        finite(Cases) ∧ " +
				"        (∀Γ:(B → prod(set(A), set(A))). " +
				"            (∀b:B. b ∈ I ⇒ «allow»(b, Γ(b))) ⇔ " +
				"            ∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃u:(num → A). " +
				"                θ ∈ Cases ∧ " +
				"                «total»(u) ∧ " +
				"                valid(θ, u) ∧ " +
				"                (∀b:B. b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(i₀, h, Γ(b), u)))) ∧ " +
				"        (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"        ∀u:(num → A). " +
				"        ∀P:prod(set(A), set(A)). " +
				"            θ ∈ Cases ∧ «total»(u) ∧ valid(θ, u) ∧ «affine»(P) ∧ «pinAt»(i₀, h, P, u) ⇒ " +
				"            Nrow(θ, u, o) = P) ∧ " +
				"        (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). " +
				"            θ ∈ Cases ⇒ " +
				"            ∃Z:set((num → num) → A). " +
				"            ∃J₀ J₁:(B → set(A)). " +
				"            ∃H₀ H₁:(B → A → (num → num) → A). " +
				"            ∃c₀ c₁:(B → (num → num) → A). " +
				"                «chartsAt»(n, Z, J₀, J₁, H₀, H₁, c₀, c₁, valid(θ), Nrow(θ))))",
		}, func(
			a *Argument,
			L field.FieldFact[on.L],
			k, U, V, W, E, F *Expr[Set[A]],
			t *Expr[A],
			I, Afix *Expr[Set[B]],
			o *Expr[B],
			p0 *Expr[Prod[Set[A], Set[A]]],
			fixed *Expr[Fun[B, Prod[Set[A], Set[A]]]],
			given Fact,
		) {
			type point = Prod[Set[A], Set[A]]
			type tag = Prod[Bool, Prod[Bool, point]]
			type sig = Fun[B, tag]
			type vals = Fun[Nat, A]
			type poly = pointParameterPolynomial
			h := a.Conjuncts(
				given,
				"the datum is a curve over the line",
				"all its closed points are regular",
				"the first chart basis is finite",
				"the second chart basis is finite",
				"the first chart is a module over its line",
				"the first chart has the given basis",
				"the second chart is a module over its line",
				"the second chart has the given basis",
				"the complement of the first chart is finite",
				"the default point is closed",
				"the collection of labels is finite",
				"the fixed labels are active",
				"the first label is active",
				"the first label is free",
				"the prescribed fixed points are closed")
			LL := a.TermAs[field.FieldOps[A]]("L")
			zero := a.TermAs[A]("L.zero")
			zeroSlot := a.TermAs[Nat]("0")
			oneSlot := a.TermAs[Nat]("1")
			inf := a.TermAs[Set[point]]("«inf»")
			im := a.TermAs[Set[point]]("image(fixed, Afix)")
			X := a.TermAs[Set[point]]("«candidates»")
			carrier := a.Have(
				"the restricted module has the first chart as its carrier",
				"«module»(U).carrier = U",
				Simp(Fwd(mr.RestrictModuleDef)),
				Basic())
			basisInChart := a.Have(
				"the first set of basis vectors lies in its chart",
				"E ⊆ U",
				By(
					carrier,
					h[5],
					li.BasisInCarrier.At(
						a.TermAs[RingOps[A]]("«line»(t)"), a.TermAs[mr.ModuleOps[A, A]]("«module»(U)"), E)))
			closed := a.Have(
				"the finite constant candidates are closed points",
				"∀P:prod(set(A), set(A)). P ∈ «candidates» ⇒ «closed»(P)",
				BySets(h[9], h[14]))
			fixedFinite := a.Have(
				"the fixed labels and their prescribed points form finite sets",
				"finite(Afix) ∧ finite(image(fixed, Afix))",
				By(h[10], h[11], fs.FiniteSubset.At(Afix, I), fs.FiniteImage.At(fixed, Afix)))
			Xfinite := a.Have(
				"the fixed points, points at infinity and default point form a finite set",
				"finite(«candidates»)",
				By(
					h[8],
					fixedFinite,
					fs.FiniteUnion.At(inf, im),
					fs.FiniteInsert.At(p0, a.TermAs[Set[point]]("«inf» ∪ image(fixed, Afix)"))))
			candidate := a.Have(
				"the default, the complement and the prescribed values all lie among the candidates",
				"p₀ ∈ «candidates» ∧ "+
					"(∀P:prod(set(A), set(A)). «closed»(P) ∧ fst(P) = U ⇒ P ∈ «candidates») ∧ "+
					"(∀b:B. b ∈ Afix ⇒ fixed(b) ∈ «candidates»)",
				BySets())
			reg := a.Have(
				"all constant candidates are regular",
				"∀P:prod(set(A), set(A)). P ∈ «candidates» ⇒ biaffine_regular_point(field_ring(L), k, U, V, W, P)",
				a.ForEach(func(x *Expr[point]) Action { return By(closed.At(x), h[1].At(x)) }))
			T, slot, local := a.Unpack2As[Set[Nat], Fun[A, Nat]](
				GroupPremises(h[2], ns.AddressesAfterTwo.At(E)), "T", "slot")
			addr := a.Conjuncts(
				local,
				"the local address set is finite",
				"zero is reserved for the line coordinate",
				"one is reserved for its inverse",
				"the basis address is injective",
				"each basis has a local address distinct from zero and one")
			slots := a.Have(
				"the basis addresses are local",
				"∀e:A. e ∈ E ⇒ slot(e) ∈ T",
				a.ForEach(func(x *Expr[A]) Action { return By(addr[4].At(x)) }))
			sep := a.Have(
				"the basis addresses avoid the reserved slots",
				"∀e:A. e ∈ E ⇒ slot(e) ≠ 0 ∧ slot(e) ≠ 1",
				a.ForEach(func(x *Expr[A]) Action { return By(addr[4].At(x)) }))
			S, sDef := a.LetAs[Set[Nat]]("S", "{h:num|h<card(set_cross(I,T))}")
			j, global := a.UnpackAs[Fun[B, Fun[Nat, Nat]]](
				GroupPremises(h[10], addr[0], ns.FiniteTupleAddresses.At[B, A](I, T)), "j")
			packed := a.Conjuncts(
				global,
				"local slots get global addresses below the number of cells",
				"the addresses distinguish label and local coordinate",
				"scalar arrays extend to global tuples")
			cut := a.TermAs[Nat]("card(set_cross(I, T))")
			s0 := a.TermAs[Nat]("j(o, 0)")
			coords := a.TermAs[Fun[A, Nat]]("λe:A. j(o, slot(e))")
			hZero := a.Have(
				"the global slot for the line coordinate precedes the cutoff",
				"j(o, 0) < card(set_cross(I, T))",
				BySets(h[12], addr[1], packed[0].At(o, zeroSlot)))
			bounded := a.Have(
				"the global basis addresses precede the cutoff and avoid the first coordinate",
				"∀e:A. e ∈ E ⇒ j(o, slot(e)) < card(set_cross(I, T)) ∧ j(o, slot(e)) ≠ j(o, 0)",
				Derive(func(z *Argument) {
					e := z.FixAs[A]("e")
					in := z.Assume()
					i := z.TermAs[Nat]("slot(e)")
					z.Show(
						"use disjointness of the reserved and basis slots",
						BySets(in, h[12], addr[1], addr[4].At(e), packed[0].At(o, i), packed[1].At(o, o, i, zeroSlot)))
				}))
			injective := a.Have(
				"the global basis addresses are injective",
				"injective_on(E, λe:A. j(o, slot(e)))",
				Simp(Fwd(fn.InjectiveOnDef)),
				Derive(func(z *Argument) {
					e := z.FixAs[A]("e")
					f := z.FixAs[A]("f")
					in := z.Assume()
					z.Show(
						"recover the local index and then the original basis vector",
						By(
							in,
							h[12],
							addr[3],
							addr[4].At(e),
							addr[4].At(f),
							packed[1].At(o, o, z.TermAs[Nat]("slot(e)"), z.TermAs[Nat]("slot(f)")),
							fn.InjectiveOnDef.At(E, slot)))
				}))
			scalar0 := a.Have(
				"the constant field provides a filler value",
				"L.zero ∈ k",
				By(
					L,
					h[0],
					algebraic_curve.CurveOverItsLine.Read(L).At(k, U, V, W, t),
					field.SubfieldZero.At(LL, k)))
			pack := a.Have(
				"all local scalar rows can be packed at once",
				Statement{
					Binders: "∀v:(B → num → A).",
					Hypotheses: []string{
						"∀b:B. ∀i:num. b ∈ I ∧ i ∈ T ⇒ v(b, i) ∈ k",
					},
					Conclusion: "∃u:(num → A). «total»(u) ∧ (∀b:B. ∀i:num. b ∈ I ∧ i ∈ T ⇒ u(j(b, i)) = v(b, i))",
				},
				a.ForEach(func(v *Expr[Fun[B, vals]]) Action { return By(scalar0, packed[2].At(k, zero, v)) }))
			address := a.Have(
				"each local coordinate maps to a global polynomial slot",
				"∀b:B. b ∈ I ⇒ ∀i:num. i ∈ T ⇒ j(b, i) ∈ S",
				By(sDef, packed[0]))
			tuples := a.Have(
				"every affine closed point realizes the prescribed local coordinates and an inverse when needed",
				Statement{
					Binders: "∀P:prod(set(A), set(A)).",
					Hypotheses: []string{
						"«affine»(P)",
					},
					Conclusion: "∃u:(num → A). " +
						"    «total»(u) ∧ «pinAt»(0, slot, P, u) ∧ (u(0) = L.zero ∨ L.mul(u(0), u(1)) = L.one)",
				},
				Derive(func(z *Argument) {
					P := z.FixAs[point]("P")
					active := z.Assume()
					regular := z.Have(
						"the chosen affine point is regular",
						"biaffine_regular_point(field_ring(L), k, U, V, W, P) ∧ fst(P) ≠ U",
						By(active, h[1].At(P)))
					u, facts := z.UnpackAs[vals](
						GroupPremises(
							L,
							h[0],
							regular,
							basisInChart,
							addr[3],
							sep,
							At(AffinePointCoordinateTuple, LL, k, U, V, W, E, t, slot, P)),
						"u")
					z.Take(u)
					coordinates := z.Conjuncts(
						facts,
						"the tuple is scalar-valued",
						"the first coordinate equals the line residue",
						"the local basis values are the residues",
						"the zero or inverse alternative holds")
					basisValues := z.Have(
						"the basis evaluations give the specified local coordinates",
						"∀e:A. e ∈ E ⇒ regular_point_evaluation(field_ring(L), k, U, V, P, e) = u(slot(e))",
						z.ForEach(func(e *Expr[A]) Action { return By(coordinates[2].At(e)) }))
					z.Show(
						"retain the tuple with its coordinate readings",
						By(coordinates[0], coordinates[1], basisValues, coordinates[3]))
				}))
			D, N, H, G, d, presentation := a.Unpack5As[
				Fun[Bool, Set[poly]],
				Fun[Bool, Set[A]],
				Fun[A, poly],
				Fun[Bool, Fun[A, poly]],
				Fun[Bool, poly]](
				GroupPremises(
					L,
					h[0],
					h[1],
					h[2],
					h[3],
					h[4],
					h[5],
					h[6],
					h[7],
					addr[1],
					addr[2],
					slots,
					At(AffinePointPolynomialBlock, LL, k, U, V, W, E, F, t, T, slot, oneSlot)),
				"D",
				"N",
				"H",
				"G",
				"d")
			M := a.TermAs[Set[A]]("«indices»(t, E)")
			c := a.TermAs[poly]("«tResidue»")
			props := a.Conjuncts(
				candidate,
				"the default is a candidate",
				"the candidates cover infinity",
				"the fixed labels take candidate values")
			cases, valid, Nrow, cover := a.Unpack3As[Set[sig], Fun[sig, Fun[vals, Bool]], Fun[sig, Fun[vals, Fun[B, point]]]](
				GroupPremises(
					L,
					h[0],
					addr[1],
					slots,
					h[10],
					Xfinite,
					props[0],
					closed,
					props[1],
					h[12],
					h[13],
					props[2],
					pack,
					address,
					tuples,
					reg,
					presentation,
					At(
						CurvePointPolynomialPresentations,
						LL,
						k,
						U,
						V,
						W,
						E,
						t,
						T,
						S,
						slot,
						oneSlot,
						D,
						M,
						N,
						H,
						G,
						c,
						d,
						I,
						Afix,
						o,
						X,
						p0,
						fixed,
						j)),
				"Cases",
				"valid",
				"Nrow")
			data := a.Conjuncts(
				cover,
				"the case signatures form a finite set",
				"the assignments recover all eligible point lists",
				"the pinned distinguished point is recovered",
				"each case has its scalar equations and chart presentations")
			a.Take(cut)
			a.Take(s0)
			a.Take(coords)
			all := a.Have(
				"the numbered chart models realize all compatible point lists",
				"∃Cases:set(B → prod(bool, prod(bool, prod(set(A), set(A))))). "+
					"∃valid:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → (num → A) → bool). "+
					"∃Nrow:((B → prod(bool, prod(bool, prod(set(A), set(A))))) → "+
					"        (num → A) → "+
					"        B → "+
					"        prod(set(A), set(A))). "+
					"    finite(Cases) ∧ "+
					"    (∀Γ:(B → prod(set(A), set(A))). "+
					"        (∀b:B. b ∈ I ⇒ «allow»(b, Γ(b))) ⇔ "+
					"        ∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃u:(num → A). "+
					"            θ ∈ Cases ∧ "+
					"            «total»(u) ∧ "+
					"            valid(θ, u) ∧ "+
					"            (∀b:B. "+
					"                b ∈ I ⇒ "+
					"                Nrow(θ, u, b) = Γ(b) ∧ "+
					"                (b = o ⇒ «pinAt»(j(o, 0), λe:A. j(o, slot(e)), Γ(b), u)))) ∧ "+
					"    (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). "+
					"    ∀u:(num → A). "+
					"    ∀P:prod(set(A), set(A)). "+
					"        θ ∈ Cases ∧ "+
					"        «total»(u) ∧ "+
					"        valid(θ, u) ∧ "+
					"        «affine»(P) ∧ "+
					"        «pinAt»(j(o, 0), λe:A. j(o, slot(e)), P, u) ⇒ "+
					"        Nrow(θ, u, o) = P) ∧ "+
					"    (∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). "+
					"        θ ∈ Cases ⇒ "+
					"        ∃Z:set((num → num) → A). "+
					"        ∃J₀ J₁:(B → set(A)). "+
					"        ∃H₀ H₁:(B → A → (num → num) → A). "+
					"        ∃c₀ c₁:(B → (num → num) → A). "+
					"            «chartsAt»(card(set_cross(I, T)), Z, J₀, J₁, H₀, H₁, c₀, c₁, valid(θ), Nrow(θ)))",
				Derive(func(z *Argument) {
					z.Take(cases)
					z.Take(valid)
					z.Take(Nrow)
					globalReading := z.Have(
						"the distinguished coordinate condition may be read at its global addresses",
						"∀Γ:(B → prod(set(A), set(A))). "+
							"    (∀b:B. b ∈ I ⇒ «allow»(b, Γ(b))) ⇔ "+
							"    ∃θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∃u:(num → A). "+
							"        θ ∈ Cases ∧ "+
							"        «total»(u) ∧ "+
							"        valid(θ, u) ∧ "+
							"        (∀b:B. "+
							"            b ∈ I ⇒ "+
							"            Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(j(o, 0), λe:A. j(o, slot(e)), Γ(b), u)))",
						Derive(func(y *Argument) {
							gamma := y.FixAs[Fun[B, point]]("Γ")
							eq := y.Have(
								"the local and global readings of the distinguished row agree for every possible tuple",
								"∀θ:(B → prod(bool, prod(bool, prod(set(A), set(A))))). ∀u:(num → A). "+
									"    (∀b:B. "+
									"        b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(0, slot, Γ(b), λi:num. u(j(b, i))))) ⇔ "+
									"    ∀b:B. b ∈ I ⇒ Nrow(θ, u, b) = Γ(b) ∧ (b = o ⇒ «pinAt»(j(o, 0), λe:A. j(o, slot(e)), Γ(b), u))",
								Derive(func(b *Argument) {
									b.FixAs[sig]("θ")
									b.FixAs[vals]("u")
									same := b.Have(
										"at the distinguished label the two tuples read identical slots",
										Statement{
											Binders: "∀l:B.",
											Hypotheses: []string{
												"l = o",
											},
											Conclusion: "«pinAt»(0, slot, Γ(l), λi:num. u(j(l, i))) ⇔ " +
												"«pinAt»(j(o, 0), λe:A. j(o, slot(e)), Γ(l), u)",
										},
										Derive(func(v *Argument) {
											v.FixAs[B]("l")
											equal := v.Assume()
											v.Show(
												"identify the label with the distinguished one",
												By(equal))
										}))
									b.Iff()
									b.Forward(
										"read the prescribed slots as global addresses",
										func(v *Argument, all Fact) {
											l := v.FixAs[B]("l")
											active := v.Assume()
											v.Show(
												"at this label retain its point and its pin",
												By(active, all.At(l), same.At(l)))
										})
									b.Backward(
										"read the same addresses in the distinguished local row",
										func(v *Argument, all Fact) {
											l := v.FixAs[B]("l")
											active := v.Assume()
											v.Show(
												"recover each local distinguished entry",
												By(active, all.At(l), same.At(l)))
										})
								}))
							y.Iff()
							y.Forward(
								"read a realization at its global addresses",
								func(b *Argument, allowed Fact) {
									theta, u, rep := b.Obtain2As[sig, vals](
										"choose the signature and scalar assignment for the prescribed list",
										"«localRep»",
										By(allowed, data[1].At(gamma)),
										Named("θ", "u"))
									law := b.Conjuncts(
										rep,
										"the signature is admissible",
										"the assignment is scalar-valued",
										"the branch is legal",
										"its local rows match the prescribed list")
									b.Take(theta)
									b.Take(u)
									matched := b.Have(
										"the assignment has the required global readings",
										"«globalMatch»(θ, u)",
										By(law[3], eq.At(theta, u)))
									b.Show(
										"use the same signature and scalar assignment",
										By(law[0], law[1], law[2], matched))
								})
							y.Backward(
								"recover the prescribed point list from a global realization",
								func(b *Argument, exists Fact) {
									theta, u, rep := b.Unpack2As[sig, vals](exists, "θ", "u")
									law := b.Conjuncts(
										rep,
										"the signature is admissible",
										"the assignment is scalar-valued",
										"the branch is legal",
										"the assigned global slots match the prescribed list")
									res := b.Have(
										"the same signature realizes the locally pinned point list",
										"«localRep»",
										Derive(func(v *Argument) {
											v.Take(theta)
											v.Take(u)
											localRows := v.Have(
												"the local rows match at the pinned coordinates",
												"«localMatch»(θ, u)",
												By(law[3], eq.At(theta, u)))
											v.Show(
												"retain the realized local signature",
												By(law[0], law[1], law[2], localRows))
										}))
									b.Show(
										"read the list eligibility from its local realization",
										By(res, data[1].At(gamma)))
								})
						}))
					segment := z.Have(
						"membership in the address segment is its strict numerical bound",
						"∀i:num. i ∈ {j:num | j < card(set_cross(I, T))} ⇔ i < card(set_cross(I, T))",
						BySets())
					charts := z.Simplified(data[3], Fwd(sDef), Fwd(segment))
					z.Show(
						"restrict the polynomial slots to their initial segment",
						By(globalReading, data[0], data[2], charts))
				}))
			a.Show(
				"return the cutoff and the distinct first-chart addresses",
				By(hZero, injective, bounded, all))
		}),
})}
