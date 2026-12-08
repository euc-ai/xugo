// cochain_descent.go — cochains along a homomorphism r of G onto J. A cochain
// of G that depends only on the images of its arguments under r is pulled
// back from a cochain of J, and pulling back kills no nonzero cochain; so
// when J has no cohomology in a degree, such a cocycle is the coboundary of a
// cochain pulled back from J. Along an isomorphism the two cohomologies
// vanish together.

package inflation_restriction

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// inflationReflectsZero — pulling back along a homomorphism onto J kills
// no nonzero cochain of J: every tuple of J lifts to a tuple of G.
var inflationReflectsZero = inflationReflectsZeroThm{family.Add(registry.ProofEntry{
	Name: "inflationReflectsZero",
	Key:  "prop_6b8d8dbea752a337",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). " +
			"∀J:group_ops(D). " +
			"∀U:module_ops(A, B). " +
			"∀r:(C → D). " +
			"∀n:num. " +
			"∀d:((num → D) → B).",
		Hypotheses: []string{
			"group_homomorphism(G, J, r)",
			"image(r, G.carrier) = J.carrier",
			"d ∈ fun_module(U.zero, U.carrier, group_tuples(J, n))",
			"group_cochain_pullback(G, U, r, n, d) = (λt:(num → C). U.zero)",
		},
		Conclusion: "d = (λu:(num → D). U.zero)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		J *Expr[GroupOps[D]],
		U *Expr[ModuleOps[A, B]],
		r *Arrow[C, D],
		n *Expr[Nat],
		d *Expr[Fun[Fun[Nat, D], B]],
		hom, onto, cochain, pulledZero Fact,
	) {
		type Tuple = Fun[Nat, C]
		support := a.Have(
			"d is zero off the tuples of J",
			"∀u:(num → D). u ∉ group_tuples(J, n) ⇒ d(u) = U.zero",
			BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
		values := a.Have(
			"the pullback of d is zero at every tuple",
			"∀t:(num → C). group_cochain_pullback(G, U, r, n, d, t) = U.zero",
			By(pulledZero))
		a.Do(Funext())
		u := a.FixAs[Fun[Nat, D]]("u")
		a.Cases(a.Term("u ∈ group_tuples(J, n)"))
		a.Otherwise(
			"off the tuples of J, d is zero",
			func(b *Argument, off Fact) {
				b.Show(
					"use the support of d",
					By(off, support.At(u)))
			})
		a.When(
			"a tuple of J is the image of a tuple of G",
			func(b *Argument, inTuples Fact) {
				t, lift := b.ObtainAs[Tuple](
					"lift u to a tuple of G",
					"∃t:(num → C). t ∈ group_tuples(G, n) ∧ (λi:num. r(t(i))) = u",
					By(hom, onto, inTuples, group_cohomology.GroupTupleImagesOnto.At(G, J, r, n, u)),
					Named("t"))
				b.Show(
					"the pullback at the lift reads d(u)",
					By(Normalized, lift, b.Simplified(values.At(t), Fwd(group_cohomology.GroupCochainPullbackDef))))
			})
	}),
})}

// FactoringCochainDescends — a cochain of G that depends only on the images
// of its arguments under a homomorphism r onto J is pulled back from a
// cochain of J, its value at a chosen lift of each tuple of J.
var FactoringCochainDescends = factoringCochainDescendsThm{family.Add(registry.ProofEntry{
	Name: "FactoringCochainDescends",
	Key:  "prop_db81cd18c313dadb",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(C). " +
			"∀J:group_ops(D). " +
			"∀U:module_ops(A, B). " +
			"∀r:(C → D). " +
			"∀n:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_homomorphism(G, J, r)",
			"image(r, G.carrier) = J.carrier",
			"U.zero ∈ U.carrier",
			"c ∈ fun_module(U.zero, U.carrier, group_tuples(G, n))",
			"∀t u:(num → C). " +
				"    t ∈ group_tuples(G, n) ∧ u ∈ group_tuples(G, n) ∧ (∀j:num. r(t(j)) = r(u(j))) ⇒ c(t) = c(u)",
		},
		Conclusion: "∃d:((num → D) → B). " +
			"    d ∈ fun_module(U.zero, U.carrier, group_tuples(J, n)) ∧ " +
			"    group_cochain_pullback(G, U, r, n, d) = c",
		Abbrev: Abbrev{
			{Name: "pushTuple", Text: "λt:(num → C). λi:num. r(t(i))"},
		},
	}, func(
		a *Argument,
		G *Expr[GroupOps[C]],
		J *Expr[GroupOps[D]],
		U *Expr[ModuleOps[A, B]],
		r *Arrow[C, D],
		n *Expr[Nat],
		c *Expr[Fun[Fun[Nat, C], B]],
		hom, onto, zeroIn, cochain, factors Fact,
	) {
		type Tuple = Fun[Nat, C]
		type LevelTuple = Fun[Nat, D]
		support := a.Have(
			"c takes values in U and is zero off the tuples of G",
			"(∀t:(num → C). c(t) ∈ U.carrier) ∧ (∀t:(num → C). t ∉ group_tuples(G, n) ⇒ c(t) = U.zero)",
			BySets(a.Unfolded(cochain, function_module.FunModuleDef)))
		_, liftDef := a.LetAs[Fun[LevelTuple, Tuple]](
			"lift",
			"λu:(num → D). εt:(num → C). t ∈ group_tuples(G, n) ∧ «pushTuple»(t) = u")
		lifts := a.Have(
			"each tuple of J has a chosen tuple of G above it",
			"∀u:(num → D). u ∈ group_tuples(J, n) ⇒ lift(u) ∈ group_tuples(G, n) ∧ «pushTuple»(lift(u)) = u",
			Derive(func(b *Argument) {
				u := b.FixAs[LevelTuple]("u")
				inTuples := b.Assume()
				possible := b.Have(
					"a homomorphism onto J lifts the tuple",
					"∃t:(num → C). t ∈ group_tuples(G, n) ∧ «pushTuple»(t) = u",
					By(hom, onto, inTuples, group_cohomology.GroupTupleImagesOnto.At(G, J, r, n, u)))
				_, chosen := b.ObtainChosen(
					"the choice term is such a lift",
					"∃t:(num → C). t ∈ group_tuples(G, n) ∧ «pushTuple»(t) = u",
					possible)
				b.Show(
					"the lift is the choice term",
					liftDef.Rw(),
					By(chosen))
			}))
		d, dDef := a.LetAs[Fun[LevelTuple, B]](
			"d",
			"λu:(num → D). COND(u ∈ group_tuples(J, n), c(lift(u)), U.zero)")
		descended := a.Have(
			"d is a cochain of J",
			"d ∈ fun_module(U.zero, U.carrier, group_tuples(J, n))",
			Simp(Fwd(function_module.FunModuleDef)),
			BySets(support, zeroIn, dDef))
		pullback := a.Have(
			"the pullback of d is c",
			"group_cochain_pullback(G, U, r, n, d) = c",
			Derive(func(b *Argument) {
				b.Do(Funext(), Simp(Fwd(group_cohomology.GroupCochainPullbackDef)))
				t := b.FixAs[Tuple]("t")
				b.Cases(b.Term("t ∈ group_tuples(G, n)"))
				b.Otherwise(
					"off the tuples of G both are zero",
					func(e *Argument, off Fact) {
						e.Show(
							"use the support of c",
							By(off, support))
					})
				b.When(
					"on a tuple of G, d reads c at the chosen lift of its image",
					func(e *Argument, inTuples Fact) {
						u := e.TermAs[LevelTuple]("«pushTuple»(t)")
						image := e.Have(
							"the image of t is a tuple of J",
							"«pushTuple»(t) ∈ group_tuples(J, n)",
							By(hom, inTuples, group_cohomology.GroupTupleImages.At(G, J, r, n, t)))
						lift := e.Have(
							"the chosen lift has the same image as t",
							"lift(«pushTuple»(t)) ∈ group_tuples(G, n) ∧ «pushTuple»(lift(«pushTuple»(t))) = «pushTuple»(t)",
							By(image, lifts.At(u)))
						coordinates := e.Have(
							"t and the lift have the same image in each coordinate",
							"∀j:num. r(lift(«pushTuple»(t))(j)) = r(t(j))",
							By(Normalized, lift))
						same := e.Have(
							"c takes the same value at t and at the lift",
							"c(lift(«pushTuple»(t))) = c(t)",
							By(inTuples, lift, coordinates, factors))
						e.Show(
							"d at the image of t is c at the lift",
							By(inTuples, image, dDef, same))
					})
			}))
		a.Take(d)
		a.Show(
			"d is a cochain of J that pulls back to c",
			By(descended, pullback))
	}),
})}

// FactoringCocycleBounds — let r be a homomorphism of G onto J through which
// G acts on a submodule U of N. If J has no cohomology with values in U in
// degree m + 1, a cocycle of G with values in U that depends only on the
// images of its arguments under r is the coboundary of a cochain pulled back
// from J.
var FactoringCocycleBounds = factoringCocycleBoundsThm{family.Add(registry.ProofEntry{
	Name: "FactoringCocycleBounds",
	Key:  "prop_aedb877186474162",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀N:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀J:group_ops(D). " +
			"∀U:module_ops(A, B). " +
			"∀actJ:(D → B → B). " +
			"∀r:(C → D). " +
			"∀m:num. " +
			"∀c:((num → C) → B).",
		Hypotheses: []string{
			"group_module(R, G, N, act)",
			"group_module(R, J, U, actJ)",
			"group_homomorphism(G, J, r)",
			"image(r, G.carrier) = J.carrier",
			"module_homomorphism(R, U, N, λx:B. x)",
			"∀g:C. ∀x:B. g ∈ G.carrier ∧ x ∈ U.carrier ⇒ act(g, x) = actJ(r(g), x)",
			"cocycles(«levelCochains», m + 1) = coboundaries(«levelCochains», m + 1)",
			"c ∈ fun_module(U.zero, U.carrier, group_tuples(G, m + 1))",
			"«cochains».d(m + 1)(c) = «cochains».zero",
			"∀t u:(num → C). " +
				"    t ∈ group_tuples(G, m + 1) ∧ u ∈ group_tuples(G, m + 1) ∧ (∀j:num. r(t(j)) = r(u(j))) ⇒ " +
				"    c(t) = c(u)",
		},
		Conclusion: "∃e:((num → D) → B). " +
			"    e ∈ «levelCochains».terms(m) ∧ «cochains».d(m)(group_cochain_pullback(G, U, r, m, e)) = c",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, G, N, act)"},
			{Name: "levelCochains", Text: "group_cochain_complex(R, J, U, actJ)"},
			{Name: "inflation", Text: "λk:num. group_cochain_pullback(G, U, r, k)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		G *Expr[GroupOps[C]],
		N *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		J *Expr[GroupOps[D]],
		U *Expr[ModuleOps[A, B]],
		actJ *Arrow2[D, B, B],
		r *Arrow[C, D],
		m *Expr[Nat],
		c *Expr[Fun[Fun[Nat, C], B]],
		acts, levelActs, hom, onto, inclusion, through, vanishing, cochain, cocycle, factors Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		type LevelCochain = Fun[Fun[Nat, D], B]
		Q := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«cochains»")
		P := a.TermAs[chain_complex.ComplexOps[A, LevelCochain]]("«levelCochains»")
		inflate := a.TermAs[Fun2[Nat, LevelCochain, Cochain]]("«inflation»")
		next := a.TermAs[Nat]("m + 1")
		levelComplex := a.Have(
			"the cochains of J form a complex",
			"cochain_complex(R, «levelCochains»)",
			By(group_cohomology.GroupCochainComplex.Read(levelActs)))
		zeroIn := a.Have(
			"the zero of U is a member of U",
			"U.zero ∈ U.carrier",
			By(group.OneIn.Read(module.AddGroupOn.Read(group_module.GroupModuleModule.Read(levelActs)))))
		zeros := a.Have(
			"U and N share their zero",
			"U.zero = N.zero",
			By(module_homomorphism.HomZero.Read(inclusion)))
		sameInflation := a.Have(
			"the pullback reads its module only through the zero, which U and N share",
			"«inflation» = (λk:num. group_cochain_pullback(G, N, r, k))",
			Simp(Fwd(group_cohomology.GroupCochainPullbackDef), Fwd(zeros)),
			Basic())
		inflation := a.Have(
			"inflation along r is a cochain map",
			"cochain_map(R, «levelCochains», «cochains», «inflation»)",
			By(
				Normalized,
				acts,
				levelActs,
				hom,
				inclusion,
				through,
				sameInflation,
				InflationCochainMap.At(R, G, N, act, J, U, actJ, r)))
		d, descended := a.ObtainAs[LevelCochain](
			"descend c to a cochain of J",
			"∃d:((num → D) → B). "+
				"    d ∈ fun_module(U.zero, U.carrier, group_tuples(J, m + 1)) ∧ "+
				"    group_cochain_pullback(G, U, r, m + 1, d) = c",
			By(hom, onto, zeroIn, cochain, factors, At(FactoringCochainDescends, G, J, U, r, next, c)),
			Named("d"))
		levelTerm := a.Have(
			"d is a cochain of J of degree m + 1",
			"d ∈ «levelCochains».terms(m + 1)",
			Simp(Fwd(group_cohomology.GroupCochainComplexDef), Fwd(chain_complex.ComplexTermsDef)),
			By(descended))
		boundary := a.TermAs[LevelCochain]("«levelCochains».d(m + 1)(d)")
		boundaryTerm := a.Have(
			"the coboundary of d is a cochain of J of degree m + 2",
			"«levelCochains».d(m + 1)(d) ∈ «levelCochains».terms(m + 1 + 1)",
			By(levelTerm, cochain_complex.CochainCoboundaryIn.Read(levelComplex).At(next, d)))
		boundaryCochain := a.Have(
			"the coboundary of d takes values in U",
			"«levelCochains».d(m + 1)(d) ∈ fun_module(U.zero, U.carrier, group_tuples(J, m + 1 + 1))",
			By(a.Simplified(
				boundaryTerm,
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexTermsDef))))
		zeroCochain := a.Have(
			"the zero cochain of G is constantly the zero of U",
			"«cochains».zero = (λt:(num → C). U.zero)",
			Simp(
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(function_module.FunZeroDef),
				Fwd(zeros)),
			Basic())
		pulledZero := a.Have(
			"the coboundary of d inflates to the coboundary of c, which is zero",
			"group_cochain_pullback(G, U, r, m + 1 + 1, «levelCochains».d(m + 1)(d)) = «cochains».zero",
			By(
				descended,
				cocycle,
				levelTerm,
				inflation,
				cochain_complex.CochainMapSquare.At(R, P, Q, inflate, next, d)))
		killed := a.Have(
			"inflation kills no nonzero cochain, so d is a cocycle of J",
			"«levelCochains».d(m + 1)(d) = (λu:(num → D). U.zero)",
			By(
				hom,
				onto,
				boundaryCochain,
				pulledZero,
				zeroCochain,
				At(inflationReflectsZero, G, J, U, r, a.TermAs[Nat]("m + 1 + 1"), boundary)))
		levelCocycle := a.Have(
			"d is a cocycle of J",
			"d ∈ cocycles(«levelCochains», m + 1)",
			Simp(
				Fwd(cochain_complex.CocyclesDef),
				Fwd(group_cohomology.GroupCochainComplexDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(function_module.FunZeroDef)),
			By(levelTerm, killed))
		levelBoundary := a.Have(
			"d is a coboundary of J",
			"d ∈ image(«levelCochains».d(m), «levelCochains».terms(m))",
			By(vanishing, levelCocycle, cochain_complex.CoboundariesSucc.Read(levelComplex).At(m)))
		e, primitive := a.ObtainAs[LevelCochain](
			"take a primitive e of d",
			"∃e:((num → D) → B). d = «levelCochains».d(m)(e) ∧ e ∈ «levelCochains».terms(m)",
			By(
				levelBoundary,
				set_basic.InImage.At(
					a.TermAs[Fun[LevelCochain, LevelCochain]]("«levelCochains».d(m)"),
					a.TermAs[Set[LevelCochain]]("«levelCochains».terms(m)"),
					d)),
			Named("e"))
		a.Take(e)
		a.Show(
			"the inflation of e has coboundary the inflation of d, which is c",
			By(descended, primitive, cochain_complex.CochainMapSquare.At(R, P, Q, inflate, m, e), inflation))
	}),
})}

// IsomorphicCohomologyVanishes — an isomorphism φ of Q onto J along which the
// two actions on U agree carries vanishing of the cohomology of J in a
// positive degree to vanishing for Q.
var IsomorphicCohomologyVanishes = isomorphicCohomologyVanishesThm{family.Add(registry.ProofEntry{
	Name: "IsomorphicCohomologyVanishes",
	Key:  "prop_3b8f078cca2e860a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀Q:group_ops(C). " +
			"∀U:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀J:group_ops(D). " +
			"∀actJ:(D → B → B). " +
			"∀φ:(C → D). " +
			"∀m:num.",
		Hypotheses: []string{
			"group_module(R, Q, U, act)",
			"group_module(R, J, U, actJ)",
			"group_isomorphism(Q, J, φ)",
			"∀s:C. ∀x:B. s ∈ Q.carrier ∧ x ∈ U.carrier ⇒ act(s, x) = actJ(φ(s), x)",
			"cocycles(«levelCochains», m + 1) = coboundaries(«levelCochains», m + 1)",
		},
		Conclusion: "cocycles(«cochains», m + 1) = coboundaries(«cochains», m + 1)",
		Abbrev: Abbrev{
			{Name: "cochains", Text: "group_cochain_complex(R, Q, U, act)"},
			{Name: "levelCochains", Text: "group_cochain_complex(R, J, U, actJ)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		Q *Expr[GroupOps[C]],
		U *Expr[ModuleOps[A, B]],
		act *Arrow2[C, B, B],
		J *Expr[GroupOps[D]],
		actJ *Arrow2[D, B, B],
		φ *Arrow[C, D],
		m *Expr[Nat],
		acts, levelActs, isomorphism, along, vanishing Fact,
	) {
		type Cochain = Fun[Fun[Nat, C], B]
		type LevelCochain = Fun[Fun[Nat, D], B]
		type Tuple = Fun[Nat, C]
		parts := a.Conjuncts(
			a.Unfolded(isomorphism, group_homomorphism.GroupIsomorphismDef),
			"φ is a homomorphism",
			"φ is one-to-one",
			"φ is onto")
		hom, injective, onto := parts[0], parts[1], parts[2]
		oneToOne := a.Unfolded(injective, functions.InjectiveOnDef)
		next := a.TermAs[Nat]("m + 1")
		P := a.TermAs[chain_complex.ComplexOps[A, Cochain]]("«cochains»")
		identity := a.Have(
			"the identity of U is linear",
			"module_homomorphism(R, U, U, λx:B. x)",
			By(
				group_module.GroupModuleModule.Read(acts),
				module_homomorphism.HomIdentity.At(R, U),
				functions.IdentityApply))
		complex := a.Have(
			"the cochains of Q form a complex",
			"cochain_complex(R, «cochains»)",
			By(group_cohomology.GroupCochainComplex.Read(acts)))
		inflation := a.Have(
			"pulling back along φ is a cochain map",
			"cochain_map(R, «levelCochains», «cochains», λk:num. group_cochain_pullback(Q, U, φ, k))",
			By(acts, levelActs, hom, identity, along, InflationCochainMap.At(R, Q, U, act, J, U, actJ, φ)))
		pulledTerms := a.Have(
			"pulling back along φ keeps the cochains of degree m",
			Statement{
				Binders: "∀e:((num → D) → B).",
				Hypotheses: []string{
					"e ∈ «levelCochains».terms(m)",
				},
				Conclusion: "group_cochain_pullback(Q, U, φ, m, e) ∈ «cochains».terms(m)",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[LevelCochain]("e")
				inTerm := b.Assume()
				linear := b.Have(
					"the pullback in degree m is linear",
					"module_homomorphism(R, "+
						"    complex_module(«levelCochains», m), "+
						"    complex_module(«cochains», m), "+
						"    group_cochain_pullback(Q, U, φ, m))",
					By(
						inflation,
						cochain_complex.CochainMapHom.At(
							R,
							b.TermAs[chain_complex.ComplexOps[A, LevelCochain]]("«levelCochains»"),
							P,
							b.TermAs[Fun2[Nat, LevelCochain, Cochain]]("λk:num. group_cochain_pullback(Q, U, φ, k)"),
							m)))
				b.Show(
					"a linear map keeps its carrier",
					By(
						inTerm,
						chain_complex.ComplexModuleDef,
						module_record.ModCarrierDef,
						module_homomorphism.HomIn.Read(linear).AsFact().At(e)))
			}))
		toBoundary := a.Have(
			"every cocycle of Q is a coboundary",
			"∀z:((num → C) → B). z ∈ cocycles(«cochains», m + 1) ⇒ z ∈ coboundaries(«cochains», m + 1)",
			Derive(func(b *Argument) {
				z := b.FixAs[Cochain]("z")
				cocycle := b.Assume()
				data := b.Have(
					"z is a cochain of Q with zero coboundary",
					"z ∈ fun_module(U.zero, U.carrier, group_tuples(Q, m + 1)) ∧ "+
						"«cochains».d(m + 1)(z) = «cochains».zero",
					By(
						b.Simplified(
							cocycle,
							Fwd(cochain_complex.CocyclesDef),
							Fwd(group_cohomology.GroupCochainComplexDef),
							Fwd(chain_complex.ComplexTermsDef)),
						group_cohomology.GroupCochainComplexDef,
						chain_complex.ComplexDifferentialDef,
						chain_complex.ComplexZeroDef))
				facts := b.Conjuncts(
					data,
					"z is a cochain of Q",
					"z is a cocycle")
				factors := b.Have(
					"z is determined by the images of its arguments under φ",
					Statement{
						Binders: "∀t u:(num → C).",
						Hypotheses: []string{
							"t ∈ group_tuples(Q, m + 1)",
							"u ∈ group_tuples(Q, m + 1)",
							"∀j:num. φ(t(j)) = φ(u(j))",
						},
						Conclusion: "z(t) = z(u)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Tuple]("t")
						c.FixAs[Tuple]("u")
						tuples := c.Assume()
						same := c.Have(
							"t and u are the same tuple",
							"t = u",
							Derive(func(e *Argument) {
								e.Do(Funext())
								j := e.FixAs[Nat]("j")
								e.Cases(e.Term("j < m + 1"))
								e.When(
									"an active coordinate is determined by its image",
									func(f *Argument, active Fact) {
										members := f.Have(
											"both coordinates lie in Q",
											"t(j) ∈ Q.carrier ∧ u(j) ∈ Q.carrier",
											BySets(tuples, active, group_cohomology.GroupTuplesDef.At(Q, next)))
										f.Show(
											"φ is one-to-one on Q",
											By(members, tuples, oneToOne))
									})
								e.Otherwise(
									"past the length both coordinates are the identity",
									func(f *Argument, past Fact) {
										f.Show(
											"padding is the identity",
											BySets(
												tuples,
												past,
												group_cohomology.GroupTuplesDef.At(Q, next),
												nat_order.NotLessThan.At(j, next)))
									})
							}))
						c.Show(
							"equal tuples give equal values",
							By(Normalized, same))
					}))
				e, primitive := b.ObtainAs[LevelCochain](
					"z is the coboundary of a cochain pulled back along φ",
					"∃e:((num → D) → B). "+
						"    e ∈ «levelCochains».terms(m) ∧ «cochains».d(m)(group_cochain_pullback(Q, U, φ, m, e)) = z",
					By(
						acts,
						levelActs,
						hom,
						onto,
						identity,
						along,
						vanishing,
						facts[0],
						facts[1],
						factors,
						At(FactoringCocycleBounds, R, Q, U, act, J, U, actJ, φ, m, z)),
					Named("e"))
				b.Show(
					"z is the image of a cochain of degree m",
					By(
						primitive,
						pulledTerms.At(e),
						cochain_complex.CoboundariesSucc.Read(complex).At(m),
						set_basic.InImage.At(
							b.TermAs[Fun[Cochain, Cochain]]("«cochains».d(m)"),
							b.TermAs[Set[Cochain]]("«cochains».terms(m)"),
							z)))
			}))
		a.Show(
			"the cocycles are the coboundaries",
			BySets(toBoundary, cochain_complex.CoboundariesSubsetCocycles.Read(complex).At(next)))
	}),
})}
