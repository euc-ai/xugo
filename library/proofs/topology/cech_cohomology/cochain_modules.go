// cochain_modules.go — the modules of the Čech complex of an open cover.
// The sets of the cover meet in open sets along every tuple, so every
// tuple carries a module of sections, and the cochains of degree n are
// the submodule of the product of all of them that vanishes off the
// tuples of degree n. A map of cochains that reads a cochain at a tuple
// φ(t) and restricts it to the intersection of t is linear; the
// differential's cofaces, the refinement maps and the faces of the prism
// are all of this form, and two such readings compose to one.

package cech_cohomology

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/presheaf"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/registry"
)

// cechTuple is the type of the Čech tuples: a degree and a sequence of
// cover indices, zero past the degree.
type cechTuple = Prod[Nat, Fun[Nat, Nat]]

// cechMeetOpen — along any tuple the sets of an open cover meet in an open
// set: the intersection runs over the finitely many entries 0 .. fst(t),
// and there is at least one of them.
var cechMeetOpen = cechMeetOpenThm{family.Add(registry.ProofEntry{
	Name: "cechMeetOpen",
	Key:  "prop_5f94f7d9290fcc03",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀U:(num → set(A)). ∀t:prod(num, num → num).",
		Hypotheses: []string{"is_topology(T)", "∀i:num. U(i) ∈ T"},
		Conclusion: "cech_meet(U, t) ∈ T",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		U *Arrow[Nat, Set[A]],
		t *Expr[cechTuple],
		topology topological_space.IsTopologyFact[on.T],
		open Fact,
	) {
		zero := a.TermAs[Nat]("0")
		entries := a.TermAs[Fun[Nat, Set[A]]]("λi:num. U(snd(t, i))")
		indices := a.TermAs[Set[Nat]]("0 .. fst(t)")
		sets := a.TermAs[Set[Set[A]]]("image(λi:num. U(snd(t, i)), 0 .. fst(t))")
		inside := a.Have(
			"every set of the tuple is open",
			"image(λi:num. U(snd(t, i)), 0 .. fst(t)) ⊆ T",
			BySets(open))
		first := a.Have(
			"the set at the first entry is one of them",
			"U(snd(t, 0)) ∈ image(λi:num. U(snd(t, i)), 0 .. fst(t))",
			ByArith(set_image.FunInImage.At(entries, indices, zero)))
		a.Do(Unfold(cechMeetDef))
		a.Show(
			"finitely many open sets meet in an open set",
			By(
				inside,
				first,
				set_basic.MemberNotEmpty.At(sets),
				num_segment.Finite.At(zero, a.TermAs[Nat]("fst(t)")),
				finite_set.FiniteImage.At(entries, indices),
				topological_space.IntersOpen.Read(topology).At(sets)))
	}),
})}

// cechMeetMember — a point lies in the intersection along t exactly when
// it lies in the set at every entry of t.
var cechMeetMember = cechMeetMemberThm{family.Add(registry.ProofEntry{
	Name: "cechMeetMember",
	Key:  "prop_157301b57be4a2d9",
	Build: family.Theorem(
		"∀U:(num → set(A)). ∀t:prod(num, num → num). ∀x:A. "+
			"    x ∈ cech_meet(U, t) ⇔ (∀k:num. k ≤ fst(t) ⇒ x ∈ U(snd(t, k)))",
		Chain(
			Unfold(cechMeetDef),
			Simp(Fwd(set_basic.InInters), Fwd(set_image.ForallInImage), Fwd(num_segment.MembershipFromZero)),
			Basic())),
})}

// cechMeetMono — the intersection along s lies in the intersection along t
// when every set of t contains some set of s.
var cechMeetMono = cechMeetMonoThm{family.Add(registry.ProofEntry{
	Name: "cechMeetMono",
	Key:  "prop_38671bc52ffe36ce",
	Build: family.Theorem(Statement{
		Binders:    "∀U V:(num → set(A)). ∀s t:prod(num, num → num).",
		Hypotheses: []string{"∀k:num. k ≤ fst(t) ⇒ ∃j:num. j ≤ fst(s) ∧ V(snd(s, j)) ⊆ U(snd(t, k))"},
		Conclusion: "cech_meet(V, s) ⊆ cech_meet(U, t)",
	}, func(a *Argument, U, V *Arrow[Nat, Set[A]], s, t *Expr[cechTuple], covers Fact) {
		a.Show(
			"a point of every set of s lies in every set of t",
			BySets(covers, cechMeetMember))
	}),
})}

// cechDeleteFace — deleting an entry of a tuple of degree n + 1 leaves a
// tuple of degree n, the degree dropping by one and the tail staying zero,
// and its intersection contains that of the tuple: each of its sets is a
// set of the tuple.
var cechDeleteFace = cechDeleteFaceThm{family.Add(registry.ProofEntry{
	Name: "cechDeleteFace",
	Key:  "prop_6d3ea7a4f493ca88",
	Build: family.Theorem(Statement{
		Binders:    "∀X:(num → set(A)). ∀n i:num. ∀t:prod(num, num → num).",
		Hypotheses: []string{"t ∈ cech_indices(n + 1)"},
		Conclusion: "cech_delete(t, i) ∈ cech_indices(n) ∧ " +
			"cech_meet(X, t) ⊆ cech_meet(X, cech_delete(t, i))",
	}, func(a *Argument, X *Arrow[Nat, Set[A]], n, i *Expr[Nat], t *Expr[cechTuple], tuple Fact) {
		shape := a.Have(
			"t has degree n + 1 and is zero past it",
			"fst(t) = n + 1 ∧ (∀k:num. n + 1 < k ⇒ snd(t, k) = 0)",
			BySets(tuple, cechIndicesDef.At(a.TermAs[Nat]("n + 1"))))
		degree := a.Have(
			"the face has degree n",
			"fst(cech_delete(t, i)) = n",
			Simp(Fwd(cechDeleteDef), Fwd(pairs.Fst)),
			ByArith(shape))
		tail := a.Have(
			"and is zero past n",
			"∀k:num. n < k ⇒ snd(cech_delete(t, i), k) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				above := b.Assume()
				b.Show(
					"past its degree the face is padded with zero",
					Simp(Fwd(cechDeleteDef), Fwd(pairs.Snd)),
					ByArith(above, shape))
			}))
		face := a.Have(
			"so the face is a tuple of degree n",
			"cech_delete(t, i) ∈ cech_indices(n)",
			BySets(degree, tail, cechIndicesDef.At(n)))
		entries := a.Have(
			"the entry k of the face is the entry k of t before i and the entry k + 1 from i on",
			"∀k:num. k ≤ n ⇒ snd(cech_delete(t, i), k) = snd(t, COND(k < i, k, k + 1))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				within := b.Assume()
				b.Show(
					"below the degree of t the face reads t",
					Simp(Fwd(cechDeleteDef), Fwd(pairs.Snd)),
					ByArith(within, shape))
			}))
		covers := a.Have(
			"every set of the face is a set of t",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k ≤ fst(cech_delete(t, i))",
				},
				Conclusion: "∃j:num. j ≤ fst(t) ∧ X(snd(t, j)) ⊆ X(snd(cech_delete(t, i), k))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				within := b.Assume()
				j := b.TermAs[Nat]("COND(k < i, k, k + 1)")
				b.Take(j)
				b.Show(
					"the entry k of the face is the entry j of t",
					By(
						b.Have(
							"j is an entry of t",
							"COND(k < i, k, k + 1) ≤ fst(t)",
							ByArith(within, degree, shape)),
						b.Have(
							"where t has the set of the face",
							"snd(cech_delete(t, i), k) = snd(t, COND(k < i, k, k + 1))",
							ByArith(within, degree, entries.At(k))),
						set_order.SubsetRefl.At(b.TermAs[Set[A]]("X(snd(t, COND(k < i, k, k + 1)))"))))
			}))
		a.Show(
			"a tuple of degree n whose intersection contains that of t",
			By(face, covers, cechMeetMono.At(X, X, t, a.TermAs[cechTuple]("cech_delete(t, i)"))))
	}),
})}

// cechDegreeModule — the module of cochains of degree n is the product of
// the section modules over all tuples, cut down to the cochains of degree
// n: the complex adds and scales coordinatewise, as the product does.
var cechDegreeModule = cechDegreeModuleThm{family.Add(registry.ProofEntry{
	Name: "cechDegreeModule",
	Key:  "prop_c653c339e5973fa4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U:(num → set(A)). " +
			"∀n:num.",
		Conclusion: "complex_module(cech_complex(R, F, res, U), n) = " +
			"restrict_module(«product», cech_terms(F, U, n))",
		Abbrev: Abbrev{
			{Name: "product", Text: "indexed_product_module(𝕌, λt:prod(num, num → num). F(cech_meet(U, t)))"},
		},
	}, Chain(
		Simp(
			Fwd(chain_complex.ComplexModuleDef),
			Fwd(CechComplexDef),
			Fwd(module_record.RestrictModuleDef),
			Fwd(function_module.IndexedProductModuleDef)),
		Simp(Fwd(set_basic.InUniv), Fwd(module_record.ModuleOpsData.Inj)),
		Funext(),
		Simp(Fwd(cechZeroDef)),
		Basic())),
})}

// cechCochainsSubmodule — the sections over the intersections of an open
// cover form a product of modules, and the cochains of degree n are a
// submodule of it: they contain the zero family and are closed under sums
// and scalar multiples, coordinate by coordinate, the coordinates off the
// tuples of degree n staying zero.
var cechCochainsSubmodule = cechCochainsSubmoduleThm{family.Add(registry.ProofEntry{
	Name: "cechCochainsSubmodule",
	Key:  "prop_51b433c9b668f4e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U:(num → set(A)). " +
			"∀n:num.",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀i:num. U(i) ∈ T",
		},
		Conclusion: "module_on(R, «product») ∧ submodule(R, «product», cech_terms(F, U, n))",
		Abbrev: Abbrev{
			{Name: "product", Text: "indexed_product_module(𝕌, λt:prod(num, num → num). F(cech_meet(U, t)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U *Arrow[Nat, Set[A]],
		n *Expr[Nat],
		datum, open Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(datum, modulePresheafDef),
			"the sections form a presheaf",
			"the sections over an open set form a module",
			"restriction between open sets is linear")
		sheaf, modules := parts[0], parts[1]
		meets := a.Have(
			"every intersection along a tuple is open and carries a module of sections",
			"∀t:prod(num, num → num). cech_meet(U, t) ∈ T ∧ module_on(R, F(cech_meet(U, t)))",
			By(modules, open, presheaf.Topology.Read(sheaf), cechMeetOpen))
		productModule := a.Have(
			"so the sections over all tuples form a product module",
			"module_on(R, «product»)",
			By(
				meets,
				modules,
				open,
				module.RingOn.At(R, a.TermAs[ModuleOps[B, C]]("F(U(0))")),
				function_module.IndexedProductModule.At(R,
					a.TermAs[Set[cechTuple]]("𝕌"),
					a.TermAs[Fun[cechTuple, ModuleOps[B, C]]]("λt:prod(num, num → num). F(cech_meet(U, t))"))))
		fibres := a.Have(
			"each section module holds its zero and is closed under sums and multiples, which keep zero zero",
			"∀t:prod(num, num → num). "+
				"    F(cech_meet(U, t)).zero ∈ F(cech_meet(U, t)).carrier ∧ "+
				"    F(cech_meet(U, t)).add(F(cech_meet(U, t)).zero, F(cech_meet(U, t)).zero) = "+
				"    F(cech_meet(U, t)).zero ∧ "+
				"    (∀x y:C. "+
				"        x ∈ F(cech_meet(U, t)).carrier ∧ y ∈ F(cech_meet(U, t)).carrier ⇒ "+
				"        F(cech_meet(U, t)).add(x, y) ∈ F(cech_meet(U, t)).carrier) ∧ "+
				"    (∀c:B. "+
				"        c ∈ R.carrier ⇒ "+
				"        F(cech_meet(U, t)).smul(c, F(cech_meet(U, t)).zero) = F(cech_meet(U, t)).zero ∧ "+
				"        (∀x:C. "+
				"            x ∈ F(cech_meet(U, t)).carrier ⇒ "+
				"            F(cech_meet(U, t)).smul(c, x) ∈ F(cech_meet(U, t)).carrier))",
			Derive(func(b *Argument) {
				t := b.FixAs[cechTuple]("t")
				fibre := b.Have(
					"the sections over the intersection along t form a module",
					"module_on(R, F(cech_meet(U, t)))",
					By(meets.At(t)))
				additive := module.AddGroupOn.Read(fibre)
				b.Show(
					"the module laws of that module",
					By(
						fibre,
						group.OneIn.Read(additive),
						group.LeftIdentityOn.Read(additive),
						group.MulIn.Read(additive),
						module.SmulZero.Read(fibre),
						module.SmulIn.Read(fibre)))
			}))
		unfolding := Simp(
			Fwd(cechTermsDef),
			Fwd(function_module.IndexedProductModuleDef),
			Fwd(indexed_functions.IndexedFunctionsDef),
			Fwd(cechZeroDef),
			Fwd(set_basic.InUniv))
		inside := a.Have(
			"every cochain of degree n is a family of sections",
			"cech_terms(F, U, n) ⊆ «product».carrier",
			unfolding,
			BySets(fibres))
		closed := a.Have(
			"the cochains of degree n hold zero and are closed under sums and scalar multiples",
			"«product».zero ∈ cech_terms(F, U, n) ∧ "+
				"(∀u v:(prod(num, num → num) → C). "+
				"    u ∈ cech_terms(F, U, n) ∧ v ∈ cech_terms(F, U, n) ⇒ "+
				"    «product».add(u, v) ∈ cech_terms(F, U, n)) ∧ "+
				"(∀c:B. ∀u:(prod(num, num → num) → C). "+
				"    c ∈ R.carrier ∧ u ∈ cech_terms(F, U, n) ⇒ «product».smul(c, u) ∈ cech_terms(F, U, n))",
			unfolding,
			BySets(fibres))
		a.Show(
			"the cochains of degree n satisfy the submodule criterion",
			By(
				productModule,
				inside,
				closed,
				submodule.SubmoduleCriterion.At(R,
					a.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product»"),
					a.TermAs[Set[Fun[cechTuple, C]]]("cech_terms(F, U, n)"))))
	}),
})}

// cechReadingLinear — reading a cochain of degree m on U at φ(t) and
// restricting the section to the intersection of t on V is a linear map to
// the cochains of degree n on V, when φ carries the tuples of degree n to
// tuples of degree m whose intersection on U contains that of t on V. Into
// the product of the section modules on V the map is the family of these
// coordinate maps, each an evaluation followed by a restriction; it lands
// in the cochains, restriction keeping sections sections.
var cechReadingLinear = cechReadingLinearThm{family.Add(registry.ProofEntry{
	Name: "cechReadingLinear",
	Key:  "prop_2dc44837a552b952",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U V:(num → set(A)). " +
			"∀φ:(prod(num, num → num) → prod(num, num → num)). " +
			"∀m n:num.",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀i:num. U(i) ∈ T",
			"∀i:num. V(i) ∈ T",
			"∀t:prod(num, num → num). " +
				"    t ∈ cech_indices(n) ⇒ φ(t) ∈ cech_indices(m) ∧ cech_meet(V, t) ⊆ cech_meet(U, φ(t))",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(cech_complex(R, F, res, U), m), " +
			"    complex_module(cech_complex(R, F, res, V), n), " +
			"    «reading»)",
		Abbrev: Abbrev{
			{Name: "reading", Text: "λw:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(n), " +
				"        res(cech_meet(U, φ(t)), cech_meet(V, t), w(φ(t))), " +
				"        cech_zero(F, V, t))"},
			{Name: "product U", Text: "indexed_product_module(𝕌, λt:prod(num, num → num). F(cech_meet(U, t)))"},
			{Name: "product V", Text: "indexed_product_module(𝕌, λt:prod(num, num → num). F(cech_meet(V, t)))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U, V *Arrow[Nat, Set[A]],
		φ *Arrow[cechTuple, cechTuple],
		m, n *Expr[Nat],
		datum, openU, openV, reads Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(datum, modulePresheafDef),
			"the sections form a presheaf",
			"the sections over an open set form a module",
			"restriction between open sets is linear")
		sheaf, modules, linear := parts[0], parts[1], parts[2]
		source := a.Have(
			"the cochains of degree m on U are a submodule of the product of the section modules on U",
			"module_on(R, «product U») ∧ submodule(R, «product U», cech_terms(F, U, m))",
			By(datum, openU, cechCochainsSubmodule.At(R, T, F, res, U, m)))
		target := a.Have(
			"the cochains of degree n on V are a submodule of the product of the section modules on V",
			"submodule(R, «product V», cech_terms(F, V, n))",
			By(datum, openV, cechCochainsSubmodule.At(R, T, F, res, V, n)))
		meets := a.Have(
			"the intersections along tuples are open on both covers",
			"∀t:prod(num, num → num). cech_meet(U, t) ∈ T ∧ cech_meet(V, t) ∈ T",
			By(openU, openV, presheaf.Topology.Read(sheaf), cechMeetOpen))
		fibres := a.Have(
			"so they carry modules of sections",
			"∀t:prod(num, num → num). module_on(R, F(cech_meet(U, t))) ∧ module_on(R, F(cech_meet(V, t)))",
			By(modules, meets))
		coordinates := a.Have(
			"at a tuple of degree n, reading at φ(t) and restricting is linear",
			Statement{
				Binders: "∀t:prod(num, num → num).",
				Hypotheses: []string{
					"t ∈ cech_indices(n)",
				},
				Conclusion: "module_homomorphism(R, " +
					"    «product U», " +
					"    F(cech_meet(V, t)), " +
					"    λw:(prod(num, num → num) → C). res(cech_meet(U, φ(t)), cech_meet(V, t), w(φ(t))))",
			},
			Derive(func(b *Argument) {
				t := b.FixAs[cechTuple]("t")
				degree := b.Assume()
				φt := b.TermAs[cechTuple]("φ(t)")
				evaluation := b.TermAs[Fun[Fun[cechTuple, C], C]]("λc:(prod(num, num → num) → C). c(φ(t))")
				restriction := b.TermAs[Fun[C, C]]("res(cech_meet(U, φ(t)), cech_meet(V, t))")
				steps := b.Have(
					"evaluation at φ(t) is linear, and so is the restriction to the intersection of t",
					"module_homomorphism(R, "+
						"    «product U», "+
						"    F(cech_meet(U, φ(t))), "+
						"    λc:(prod(num, num → num) → C). c(φ(t))) ∧ "+
						"module_homomorphism(R, "+
						"    F(cech_meet(U, φ(t))), "+
						"    F(cech_meet(V, t)), "+
						"    res(cech_meet(U, φ(t)), cech_meet(V, t)))",
					By(
						fibres,
						degree,
						reads.At(t),
						meets.At(t),
						meets.At(φt),
						linear.At(b.TermAs[Set[A]]("cech_meet(U, φ(t))"), b.TermAs[Set[A]]("cech_meet(V, t)")),
						module.RingOn.At(R, b.TermAs[ModuleOps[B, C]]("F(cech_meet(U, t))")),
						set_basic.InUniv.At(φt),
						function_module.IndexedProductEvaluation.At(R,
							b.TermAs[Set[cechTuple]]("𝕌"),
							b.TermAs[Fun[cechTuple, ModuleOps[B, C]]]("λt:prod(num, num → num). F(cech_meet(U, t))"),
							φt)))
				b.Show(
					"their composite is linear",
					By(
						steps,
						module_homomorphism.HomCompose.At(R,
							b.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product U»"),
							b.TermAs[ModuleOps[B, C]]("F(cech_meet(U, φ(t)))"),
							b.TermAs[ModuleOps[B, C]]("F(cech_meet(V, t))"),
							evaluation,
							restriction),
						functions.ComposeApply))
			}))
		ambient := a.Have(
			"into the product of the section modules on V the reading is linear",
			"module_homomorphism(R, «product U», «product V», «reading»)",
			Simp(Fwd(cechZeroDef)),
			By(
				source,
				fibres,
				coordinates,
				set_order.SubsetUniv.At(a.TermAs[Set[cechTuple]]("cech_indices(n)")),
				function_module.IndexedFamilyHom.At(R,
					a.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product U»"),
					a.TermAs[Set[cechTuple]]("𝕌"),
					a.TermAs[Set[cechTuple]]("cech_indices(n)"),
					a.TermAs[Fun[cechTuple, ModuleOps[B, C]]]("λt:prod(num, num → num). F(cech_meet(V, t))"),
					a.TermAs[Fun2[cechTuple, Fun[cechTuple, C], C]](
						"λt:prod(num, num → num). λw:(prod(num, num → num) → C). "+
							"    res(cech_meet(U, φ(t)), cech_meet(V, t), w(φ(t)))"))))
		image := a.Have(
			"a cochain of degree m on U is read to a cochain of degree n on V",
			"∀u:(prod(num, num → num) → C). u ∈ cech_terms(F, U, m) ⇒ «reading»(u) ∈ cech_terms(F, V, n)",
			Derive(func(b *Argument) {
				u := b.FixAs[Fun[cechTuple, C]]("u")
				cochain := b.Assume()
				values := b.Have(
					"its value at φ(t) is a section over the intersection of φ(t)",
					"∀t:prod(num, num → num). t ∈ cech_indices(n) ⇒ u(φ(t)) ∈ F(cech_meet(U, φ(t))).carrier",
					Derive(func(c *Argument) {
						t := c.FixAs[cechTuple]("t")
						degree := c.Assume()
						c.Show(
							"φ(t) is a tuple of degree m, where u takes sections",
							By(
								cochain,
								degree,
								reads.At(t),
								cechTermsDef.At(F, U, m),
								indexed_functions.IndexedFunctionsCoordinate.At(
									c.TermAs[Set[cechTuple]]("cech_indices(m)"),
									c.TermAs[Fun[cechTuple, C]]("cech_zero(F, U)"),
									c.TermAs[Fun[cechTuple, Set[C]]]("λt:prod(num, num → num). F(cech_meet(U, t)).carrier"),
									c.TermAs[cechTuple]("φ(t)"),
									u)))
					}))
				b.Show(
					"restriction carries it to a section over the intersection of t",
					Simp(Fwd(cechTermsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(values, reads, meets, presheaf.RestrictIn.Read(sheaf)))
			}))
		a.Do(Simp(Fwd(cechDegreeModule)))
		a.Show(
			"restricted to the cochains on both sides, the reading stays linear",
			By(
				source,
				target,
				ambient,
				image,
				module_homomorphism.HomRestrict.At(R,
					a.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product U»"),
					a.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product V»"),
					a.TermAs[Fun2[Fun[cechTuple, C], cechTuple, C]]("«reading»"),
					a.TermAs[Set[Fun[cechTuple, C]]]("cech_terms(F, U, m)"),
					a.TermAs[Set[Fun[cechTuple, C]]]("cech_terms(F, V, n)"))))
	}),
})}

// cechReadingCompose — reading twice is reading once: when φ ∘ ψ agrees
// with χ on the tuples of degree n and the intersections shrink along
// t ↦ ψ(t) ↦ χ(t), reading a cochain of degree m on U at φ to the cover W
// in degree k, and that at ψ to V in degree n, is reading it at χ. At a
// tuple of degree n the two restrictions compose to one.
var cechReadingCompose = cechReadingComposeThm{family.Add(registry.ProofEntry{
	Name: "cechReadingCompose",
	Key:  "prop_849b83c22a214262",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U W V:(num → set(A)). " +
			"∀φ ψ χ:(prod(num, num → num) → prod(num, num → num)). " +
			"∀k m n:num. " +
			"∀w:(prod(num, num → num) → C).",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀i:num. U(i) ∈ T",
			"∀i:num. W(i) ∈ T",
			"∀i:num. V(i) ∈ T",
			"∀t:prod(num, num → num). " +
				"    t ∈ cech_indices(n) ⇒ " +
				"    ψ(t) ∈ cech_indices(k) ∧ " +
				"    χ(t) ∈ cech_indices(m) ∧ " +
				"    φ(ψ(t)) = χ(t) ∧ " +
				"    cech_meet(V, t) ⊆ cech_meet(W, ψ(t)) ∧ " +
				"    cech_meet(W, ψ(t)) ⊆ cech_meet(U, χ(t))",
			"w ∈ cech_terms(F, U, m)",
		},
		Conclusion: "(λt:prod(num, num → num). " +
			"    COND(t ∈ cech_indices(n), " +
			"        res(cech_meet(W, ψ(t)), cech_meet(V, t), «inner»(ψ(t))), " +
			"        cech_zero(F, V, t))) = " +
			"(λt:prod(num, num → num). " +
			"    COND(t ∈ cech_indices(n), " +
			"        res(cech_meet(U, χ(t)), cech_meet(V, t), w(χ(t))), " +
			"        cech_zero(F, V, t)))",
		Abbrev: Abbrev{
			{Name: "inner", Text: "λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(k), " +
				"        res(cech_meet(U, φ(t)), cech_meet(W, t), w(φ(t))), " +
				"        cech_zero(F, W, t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U, W, V *Arrow[Nat, Set[A]],
		φ, ψ, χ *Arrow[cechTuple, cechTuple],
		k, m, n *Expr[Nat],
		w *Arrow[cechTuple, C],
		datum, openU, openW, openV, reads, cochain Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(datum, modulePresheafDef),
			"the sections form a presheaf",
			"the sections over an open set form a module",
			"restriction between open sets is linear")
		sheaf := parts[0]
		a.Do(Funext())
		t := a.FixAs[cechTuple]("t")
		a.Cases(a.Term("t ∈ cech_indices(n)"))
		a.When(
			"at a tuple of degree n both sides restrict w at χ(t)",
			func(b *Argument, degree Fact) {
				χt := b.TermAs[cechTuple]("χ(t)")
				sections := b.Have(
					"the three intersections are open and w at χ(t) is a section",
					"cech_meet(U, χ(t)) ∈ T ∧ "+
						"cech_meet(W, ψ(t)) ∈ T ∧ "+
						"cech_meet(V, t) ∈ T ∧ "+
						"w(χ(t)) ∈ F(cech_meet(U, χ(t))).carrier",
					By(
						degree,
						reads.At(t),
						cochain,
						openU,
						openV,
						openW,
						presheaf.Topology.Read(sheaf),
						cechMeetOpen,
						cechTermsDef.At(F, U, m),
						indexed_functions.IndexedFunctionsCoordinate.At(
							b.TermAs[Set[cechTuple]]("cech_indices(m)"),
							b.TermAs[Fun[cechTuple, C]]("cech_zero(F, U)"),
							b.TermAs[Fun[cechTuple, Set[C]]]("λt:prod(num, num → num). F(cech_meet(U, t)).carrier"),
							χt,
							w)))
				b.Show(
					"restricting to the intersection of ψ(t) and then of t is restricting to that of t",
					By(
						degree,
						reads.At(t),
						sections,
						presheaf.RestrictTwice.Read(sheaf).AsFact().At(
							b.TermAs[Set[A]]("cech_meet(U, χ(t))"),
							b.TermAs[Set[A]]("cech_meet(W, ψ(t))"),
							b.TermAs[Set[A]]("cech_meet(V, t)"),
							b.TermAs[C]("w(χ(t))"))))
			})
		a.Otherwise(
			"off the tuples of degree n both sides are zero",
			func(b *Argument, off Fact) {
				b.Show(
					"both read the zero section",
					By(off))
			})
	}),
})}

// cechCofaceLinear — the i-th coface of the Čech complex of an open cover,
// which reads a cochain of degree n at the i-th face of each tuple of
// degree n + 1 and restricts it to the tuple's intersection, is a linear
// map from the cochains of degree n to those of degree n + 1: a face of a
// tuple of degree n + 1 has degree n and a larger intersection.
var cechCofaceLinear = cechCofaceLinearThm{family.Add(registry.ProofEntry{
	Name: "cechCofaceLinear",
	Key:  "prop_e6830307aaf31226",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U:(num → set(A)). " +
			"∀n i:num.",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀j:num. U(j) ∈ T",
		},
		Conclusion: "module_homomorphism(R, " +
			"    complex_module(«complex», n), " +
			"    complex_module(«complex», n + 1), " +
			"    «coface»(n, i))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "cech_complex(R, F, res, U)"},
			{Name: "coface", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p + 1), " +
				"        res(cech_meet(U, cech_delete(t, k)), cech_meet(U, t), v(cech_delete(t, k))), " +
				"        cech_zero(F, U, t))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U *Arrow[Nat, Set[A]],
		n, i *Expr[Nat],
		datum, open Fact,
	) {
		faces := a.Have(
			"the i-th face of a tuple of degree n + 1 is a tuple "+
				"of degree n whose intersection contains the tuple's",
			Statement{
				Binders: "∀t:prod(num, num → num).",
				Hypotheses: []string{
					"t ∈ cech_indices(n + 1)",
				},
				Conclusion: "cech_delete(t, i) ∈ cech_indices(n) ∧ " +
					"cech_meet(U, t) ⊆ cech_meet(U, cech_delete(t, i))",
			},
			By(cechDeleteFace))
		a.Show(
			"the coface reads a cochain at the faces of the tuples",
			By(
				datum,
				open,
				faces,
				cechReadingLinear.At(R, T, F, res, U, U,
					a.TermAs[Fun[cechTuple, cechTuple]]("λt:prod(num, num → num). cech_delete(t, i)"),
					n,
					a.TermAs[Nat]("n + 1"))))
	}),
})}

// cechDifferentialCofaces — the differential of the Čech complex is the
// alternating sum of its cofaces. At a tuple of degree n + 1 a sum of
// cochains is taken in the sections over the tuple's intersection, where
// it is the alternating sum of restrictions that defines the differential;
// off those tuples both sides are zero, the sum of cochains of degree
// n + 1 being one.
var cechDifferentialCofaces = cechDifferentialCofacesThm{family.Add(registry.ProofEntry{
	Name: "cechDifferentialCofaces",
	Key:  "prop_d927a189c822b5e6",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀T:set(set(A)). " +
			"∀F:(set(A) → module_ops(B, C)). " +
			"∀res:(set(A) → set(A) → C → C). " +
			"∀U:(num → set(A)). " +
			"∀n:num. " +
			"∀w:(prod(num, num → num) → C).",
		Hypotheses: []string{
			"module_presheaf(R, T, F, res)",
			"∀i:num. U(i) ∈ T",
			"w ∈ «complex».terms(n)",
		},
		Conclusion: "«complex».d(n, w) = " +
			"module_sum(«complex».add, " +
			"    «complex».zero, " +
			"    0 .. n + 1, " +
			"    λi:num. «complex».smul(alternating_sign(R.one, R.neg, i), «coface»(n, i, w)))",
		Abbrev: Abbrev{
			{Name: "complex", Text: "cech_complex(R, F, res, U)"},
			{Name: "coface", Text: "λp:num. λk:num. λv:(prod(num, num → num) → C). λt:prod(num, num → num). " +
				"    COND(t ∈ cech_indices(p + 1), " +
				"        res(cech_meet(U, cech_delete(t, k)), cech_meet(U, t), v(cech_delete(t, k))), " +
				"        cech_zero(F, U, t))"},
			{Name: "product", Text: "indexed_product_module(𝕌, λt:prod(num, num → num). F(cech_meet(U, t)))"},
			{Name: "signed", Text: "λk:num. " +
				"    «product».smul(alternating_sign(R.one, R.neg, k), «coface»(n, k, w))"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[B]],
		T *Expr[Set[Set[A]]],
		F *Arrow[Set[A], ModuleOps[B, C]],
		res *Expr[Fun3[Set[A], Set[A], C, C]],
		U *Arrow[Nat, Set[A]],
		n *Expr[Nat],
		w *Arrow[cechTuple, C],
		datum, open, cochain Fact,
	) {
		next := a.TermAs[Nat]("n + 1")
		product := a.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("«product»")
		later := a.TermAs[Set[Fun[cechTuple, C]]]("cech_terms(F, U, n + 1)")
		signed := a.TermAs[Fun2[Nat, cechTuple, C]]("«signed»")
		segment := a.TermAs[Set[Nat]]("0 .. n + 1")
		parts := a.Conjuncts(
			a.Unfolded(datum, modulePresheafDef),
			"the sections form a presheaf",
			"the sections over an open set form a module",
			"restriction between open sets is linear")
		sheaf, modules := parts[0], parts[1]
		fibres := a.Have(
			"every intersection along a tuple carries a module of sections",
			"∀t:prod(num, num → num). module_on(R, F(cech_meet(U, t)))",
			By(modules, open, presheaf.Topology.Read(sheaf), cechMeetOpen))
		degrees := a.Conjuncts(
			a.Have(
				"in degrees n and n + 1 the complex's module is the product's, cut down to the cochains",
				"module_on(R, «product») ∧ "+
					"submodule(R, «product», cech_terms(F, U, n + 1)) ∧ "+
					"complex_module(«complex», n) = restrict_module(«product», cech_terms(F, U, n)) ∧ "+
					"complex_module(«complex», n + 1) = restrict_module(«product», cech_terms(F, U, n + 1))",
				By(
					datum,
					open,
					cechCochainsSubmodule.At(R, T, F, res, U, next),
					cechDegreeModule.At(R, F, res, U, n),
					cechDegreeModule.At(R, F, res, U, next))),
			"the product is a module",
			"the cochains of degree n + 1 are a submodule of it",
			"the module of degree n",
			"the module of degree n + 1")
		productModule, cochains := degrees[0], degrees[1]
		summands := a.Have(
			"each signed coface of w is a cochain of degree n + 1",
			"∀i:num. «signed»(i) ∈ cech_terms(F, U, n + 1)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				coface := b.Have(
					"the coface of w is a cochain of degree n + 1",
					"«coface»(n, i, w) ∈ cech_terms(F, U, n + 1)",
					By(
						cochain,
						degrees[2],
						degrees[3],
						datum,
						open,
						cechCofaceLinear.At(R, T, F, res, U, n, i),
						module_homomorphism.HomIn.At(R,
							b.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("complex_module(«complex», n)"),
							b.TermAs[ModuleOps[B, Fun[cechTuple, C]]]("complex_module(«complex», n + 1)"),
							b.TermAs[Fun[Fun[cechTuple, C], Fun[cechTuple, C]]]("«coface»(n, i)"),
							w)))
				b.Show(
					"and so is its multiple by the sign",
					By(
						coface,
						cochains,
						comm_ring.AlternatingSignIn.Read(module.RingOn.Read(productModule)).At(i),
						submodule.SubmoduleSmul.At(R, product, later,
							b.TermAs[B]("alternating_sign(R.one, R.neg, i)"),
							b.TermAs[Fun[cechTuple, C]]("«coface»(n, i, w)"))))
			}))
		operations := a.Conjuncts(
			a.Have(
				"the complex adds, scales and has its zero coordinatewise, as the product does",
				"«complex».add = «product».add ∧ «complex».zero = «product».zero ∧ «complex».smul = «product».smul",
				Simp(
					Fwd(CechComplexDef),
					Fwd(function_module.IndexedProductModuleDef),
					Fwd(set_basic.InUniv),
					Fwd(cechZeroDef)),
				Basic()),
			"addition",
			"zero",
			"scaling")
		a.Do(operations[0].Rw(), operations[1].Rw(), operations[2].Rw())
		a.Do(Funext())
		t := a.FixAs[cechTuple]("t")
		a.Cases(a.Term("t ∈ cech_indices(n + 1)"))
		a.When(
			"at a tuple of degree n + 1 the sum is taken in the sections over its intersection",
			func(b *Argument, degree Fact) {
				families := b.Have(
					"each signed coface of w is a family of sections",
					"∀i:num. i ∈ 0 .. n + 1 ⇒ «signed»(i) ∈ «product».carrier",
					By(summands, cochains, submodule.SubmoduleSubset.At(R, product, later), set_basic.SubsetDef))
				value := b.Have(
					"the value of the sum at t is the sum of the values",
					"module_sum(«product».add, «product».zero, 0 .. n + 1, «signed», t) = "+
						"module_sum(F(cech_meet(U, t)).add, F(cech_meet(U, t)).zero, 0 .. n + 1, λi:num. «signed»(i, t))",
					By(
						families,
						fibres,
						productModule,
						module.RingOn.Read(productModule),
						num_segment.Finite.At(b.TermAs[Nat]("0"), next),
						set_basic.InUniv.At(t),
						function_module.IndexedProductSumApply.At(R,
							b.TermAs[Set[cechTuple]]("𝕌"),
							b.TermAs[Fun[cechTuple, ModuleOps[B, C]]]("λt:prod(num, num → num). F(cech_meet(U, t))"),
							segment,
							signed,
							t)))
				b.Show(
					"so it is the alternating sum of the restrictions of w from the faces of t",
					By(
						value,
						degree,
						CechComplexDef,
						cechDifferentialDef.At(R, F, res, U, n, w, t),
						function_module.IndexedProductModuleDef,
						set_basic.InUniv))
			})
		a.Otherwise(
			"off the tuples of degree n + 1 both sides are zero",
			func(b *Argument, off Fact) {
				sum := b.Have(
					"the sum of the signed cofaces is a cochain of degree n + 1",
					"module_sum(«product».add, «product».zero, 0 .. n + 1, «signed») ∈ cech_terms(F, U, n + 1)",
					By(
						summands,
						productModule,
						cochains,
						num_segment.Finite.At(b.TermAs[Nat]("0"), next),
						submodule.SubmoduleModuleSum.At(R, product, later, segment, signed)))
				b.Show(
					"a cochain of degree n + 1 is zero there, as the differential is",
					By(
						off,
						sum,
						CechComplexDef,
						cechDifferentialDef.At(R, F, res, U, n, w, t),
						cechTermsDef.At(F, U, next),
						indexed_functions.IndexedFunctionsInactive.At(
							b.TermAs[Set[cechTuple]]("cech_indices(n + 1)"),
							b.TermAs[Fun[cechTuple, C]]("cech_zero(F, U)"),
							b.TermAs[Fun[cechTuple, Set[C]]]("λt:prod(num, num → num). F(cech_meet(U, t)).carrier"),
							t,
							b.TermAs[Fun[cechTuple, C]]("module_sum(«product».add, «product».zero, 0 .. n + 1, «signed»)"))))
			})
	}),
})}
