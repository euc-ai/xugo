// connecting_tower.go — the composite of the connecting maps down a tower
// of short exact sequences of cochain complexes: rows
// 0 → Z(k) → G(k) → Z(k + 1) → 0 for k ≥ 1 and a foot
// 0 → F → G(0) → Z(1) → 0 that shares the projection p(0).

package cohomology_long_exact

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingTowerDef — `coconnecting_tower(F, Z, G, i, p, ι, m, r)`: the m + 1
// connecting maps from H^r(Z(m + 1)) down to H^(r + m + 1)(F).
var CoconnectingTowerDef = coconnectingTowerDefThm{family.Define(registry.DefEntry{
	Name:  "CoconnectingTowerDef",
	Key:   "prop_f596c09f85faea85",
	Const: "coconnecting_tower",
	Type: "complex_ops(A, E) → " +
		"(num → complex_ops(A, B)) → " +
		"(num → complex_ops(A, B)) → " +
		"(num → num → B → B) → " +
		"(num → num → B → B) → " +
		"(num → E → B) → " +
		"num → " +
		"num → " +
		"set(B) → " +
		"set(E)",
	Equations: []string{
		"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"    coconnecting_tower(F, Z, G, i, p, ι, 0) = (λr:num. coconnecting_hom(F, G(0), ι, p(0), r))",
		"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀m:num. " +
			"    coconnecting_tower(F, Z, G, i, p, ι, suc(m)) = " +
			"    (λr:num. λs:set(B). " +
			"        coconnecting_tower(F, " +
			"            Z, " +
			"            G, " +
			"            i, " +
			"            p, " +
			"            ι, " +
			"            m, " +
			"            r + 1, " +
			"            coconnecting_hom(Z(m + 1), G(m + 1), i(m + 1), p(m + 1), r, s)))",
	},
	Deps: []registry.EntryLike{CoconnectingHomDef},
	Reading: "The foot's connecting map comes last: a class over Z(m + 1) is carried up one degree " +
		"at each row it crosses, from row m down to row 1, and then across the foot into F. Row 0 and " +
		"Z(0) are never read, so a tower whose foot replaces Z(0) by F needs no row there. With r = 0 it " +
		"is the composite τ(m + 1) from the sections-level cohomology H^0(Z(m + 1)) to H^(m + 1)(F), " +
		"which is onto with kernel the image of H^0(G(m)) when every G(k) is acyclic in positive degrees.",
})}

// CoconnectingTowerPositiveIsomorphism — down a tower of short exact
// sequences of cochain complexes whose middles have no cohomology in positive
// degrees, the tower out of a positive degree r is an isomorphism from the
// classes of degree r of Z(n + 1) onto those of degree n + r + 1 of F: by
// induction on n, the tower at n + 1 is the connecting map of row n + 1
// followed by the tower at n out of degree r + 1, and a connecting map out
// of a positive degree is an isomorphism, its middle having no cohomology on
// either side (CoconnectingIsomorphism).
var CoconnectingTowerPositiveIsomorphism = coconnectingTowerPositiveIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingTowerPositiveIsomorphism",
	Key:  "prop_f29c429dd14befd5",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀n r:num.",
		Hypotheses: []string{
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, p(0))",
			"∀k m:num. cocycles(G(k), m + 1) = coboundaries(G(k), m + 1)",
			"0 < r",
		},
		Conclusion: "module_isomorphism(R, " +
			"    cohomology_module(Z(n + 1), r), " +
			"    cohomology_module(F, n + r + 1), " +
			"    coconnecting_tower(F, Z, G, i, p, ι, n, r))",
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		F *Expr[ComplexOps[A, E]],
		Z, G *Arrow[Nat, ComplexOps[A, B]],
		i, p *Expr[Fun3[Nat, Nat, B, B]],
		ι *Arrow2[Nat, E, B],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the rows of the tower are short exact",
			"its foot is short exact",
			"the middle complexes are acyclic in positive degrees")
		rows, foot, acyclic := h[0], h[1], h[2]
		positive := a.Have(
			"out of a positive degree r a middle has no cohomology in degrees r and r + 1",
			Statement{
				Binders: "∀k r:num.",
				Hypotheses: []string{
					"0 < r",
				},
				Conclusion: "cocycles(G(k), r) = coboundaries(G(k), r) ∧ " +
					"cocycles(G(k), r + 1) = coboundaries(G(k), r + 1)",
			},
			Derive(func(b *Argument) {
				k, r := b.FixAs[Nat]("k"), b.FixAs[Nat]("r")
				nonzero := b.Assume()
				m, succ := b.ObtainAs[Nat](
					"r is the successor of some m",
					"∃m:num. r = m + 1",
					ByArith(nonzero, nat_arith.NonzeroIsSucc.At(r)))
				b.Show(
					"both degrees are successors",
					By(Normalized, succ, acyclic.At(k, m), acyclic.At(k, b.TermAs[Nat]("m + 1"))))
			}))
		zero := a.TermAs[Nat]("0")
		n := a.FixAs[Nat]("n")
		a.Induct(n)
		a.Base(
			"the tower at 0 is the foot's connecting map, an isomorphism out of a positive degree",
			func(b *Argument) {
				r := b.FixAs[Nat]("r")
				nonzero := b.Assume()
				b.Show(
					"it is an isomorphism out of r, G(0) having no cohomology in degrees r and r + 1",
					Simp(Fwd(CoconnectingTowerDef), Fwd(nat_arith.AddLeftZeroClause)),
					By(nonzero, positive.At(zero, r), CoconnectingIsomorphism.Read(foot).At(r)))
			})
		a.Step(
			"the tower at n + 1 is the connecting map of row n + 1 followed by the tower at n one degree up",
			func(b *Argument, below Fact) {
				r := b.FixAs[Nat]("r")
				nonzero := b.Assume()
				next, up := b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("r + 1")
				row := b.Have(
					"row n + 1 of the tower is short exact",
					"short_exact_cochain_complexes(R, Z(n + 1), G(n + 1), Z(n + 1 + 1), i(n + 1), p(n + 1))",
					ByArith(rows.At(next)))
				first := b.Have(
					"its connecting map out of degree r is an isomorphism",
					"module_isomorphism(R, "+
						"    cohomology_module(Z(n + 1 + 1), r), "+
						"    cohomology_module(Z(n + 1), r + 1), "+
						"    coconnecting_hom(Z(n + 1), G(n + 1), i(n + 1), p(n + 1), r))",
					By(nonzero, positive.At(next, r), CoconnectingIsomorphism.Read(row).At(r)))
				rest := b.Have(
					"the tower at n out of degree r + 1 is one by induction",
					"module_isomorphism(R, "+
						"    cohomology_module(Z(n + 1), r + 1), "+
						"    cohomology_module(F, n + 1 + r + 1), "+
						"    coconnecting_tower(F, Z, G, i, p, ι, n, r + 1))",
					ByArith(below.At(up)))
				recursion := b.Have(
					"the tower at n + 1 out of degree r is the tower "+
						"at n out of degree r + 1 after that connecting map",
					"coconnecting_tower(F, Z, G, i, p, ι, n + 1, r) = "+
						"coconnecting_tower(F, Z, G, i, p, ι, n, r + 1) ∘ "+
						"coconnecting_hom(Z(n + 1), G(n + 1), i(n + 1), p(n + 1), r)",
					Simp(Rev(nat_arith.Add1), Fwd(CoconnectingTowerDef), Fwd(functions.ComposeApply)),
					Basic())
				b.Show(
					"a composite of isomorphisms is an isomorphism",
					Simp(Fwd(nat_arith.Add1)),
					recursion.Rw(),
					By(first, rest, module_homomorphism.IsomorphismCompose))
			})
	}),
})}

// CoconnectingTowerIsomorphism — down a tower of short exact sequences of
// cochain complexes whose middles have no cohomology in positive degrees, the
// n + 1 connecting maps from the classes of degree 0 of Z(n + 1) to the
// classes of degree n + 1 of F form a homomorphism onto, whose kernel is the
// image of the classes of degree 0 of G(n): the tower begins with the
// connecting map of row n out of degree 0 (of the foot when n = 0), which is
// linear (CoconnectingHom), onto since G(n) has no cohomology in degree 1
// (CoconnectingOnto) and has the image of p(n) for its kernel
// (CoLongExactQuotient); the rest of the tower leaves degree 1 and is an
// isomorphism (CoconnectingTowerPositiveIsomorphism), and composing with it
// keeps all three: linearity by module_homomorphism.HomCompose, ontoness by
// set_image.ImageCompose, and, the isomorphism being one-to-one, the kernel
// by module_homomorphism.KernelComposeInjective.
var CoconnectingTowerIsomorphism = coconnectingTowerIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingTowerIsomorphism",
	Key:  "prop_d407c84a40d42744",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀F:complex_ops(A, E). " +
			"∀Z G:(num → complex_ops(A, B)). " +
			"∀i p:(num → num → B → B). " +
			"∀ι:(num → E → B). " +
			"∀n:num.",
		Hypotheses: []string{
			"∀k:num. 0 < k ⇒ short_exact_cochain_complexes(R, Z(k), G(k), Z(k + 1), i(k), p(k))",
			"short_exact_cochain_complexes(R, F, G(0), Z(1), ι, p(0))",
			"∀k m:num. cocycles(G(k), m + 1) = coboundaries(G(k), m + 1)",
		},
		Conclusion: "module_homomorphism(R, " +
			"    cohomology_module(Z(n + 1), 0), " +
			"    cohomology_module(F, n + 1), " +
			"    «tower») ∧ " +
			"image(«tower», cohomology_module(Z(n + 1), 0).carrier) = cohomology_module(F, n + 1).carrier ∧ " +
			"group_kernel(cohomology_module(F, n + 1).zero, " +
			"    cohomology_module(Z(n + 1), 0).carrier, " +
			"    «tower») = " +
			"image(cohomology_map(Z(n + 1), p(n), 0), cohomology_module(G(n), 0).carrier)",
		Abbrev: Abbrev{
			{Name: "tower", Text: "coconnecting_tower(F, Z, G, i, p, ι, n, 0)"},
		},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		F *Expr[ComplexOps[A, E]],
		Z, G *Arrow[Nat, ComplexOps[A, B]],
		i, p *Expr[Fun3[Nat, Nat, B, B]],
		ι *Arrow2[Nat, E, B],
		n *Expr[Nat],
		given Fact,
	) {
		h := a.Conjuncts(
			given,
			"the rows of the tower are short exact",
			"its foot is short exact",
			"the middle complexes are acyclic in positive degrees")
		rows, foot, acyclic := h[0], h[1], h[2]
		zero := a.TermAs[Nat]("0")
		// The carrier of a module of classes is the classes, its zero the coboundaries.
		a.Do(Simp(Fwd(cochain_complex.CohomologyClassCarrier)))
		a.Cases(a.Term("n = 0"))
		a.When(
			"at n = 0 the tower is the foot's connecting map out of degree 0",
			func(b *Argument, base Fact) {
				b.Show(
					"linear, onto as G(0) has no cohomology in degree 1, with the image of p(0) for its kernel",
					base.Rw(),
					Simp(Fwd(CoconnectingTowerDef)),
					By(
						acyclic.At(zero, zero),
						CoconnectingHom.Read(foot).At(zero),
						CoconnectingOnto.Read(foot).At(zero),
						CoLongExactQuotient.Read(foot).At(zero),
						module_homomorphism.ExactAtDef))
			})
		a.Otherwise(
			"for n the successor of m the tower is the connecting "+
				"map of row n followed by the tower at m out of degree 1",
			func(b *Argument, positive Fact) {
				one := b.TermAs[Nat]("1")
				m, succ := b.ObtainAs[Nat](
					"n is the successor of some m",
					"∃m:num. n = suc(m)",
					By(Normalized, positive, peano.Cases.At(n)))
				row := b.Have(
					"row n of the tower is short exact",
					"short_exact_cochain_complexes(R, Z(n), G(n), Z(n + 1), i(n), p(n))",
					ByArith(positive, rows.At(n)))
				linear := b.Have(
					"its connecting map out of degree 0 is linear",
					"module_homomorphism(R, "+
						"    cohomology_module(Z(n + 1), 0), "+
						"    cohomology_module(Z(n), 1), "+
						"    coconnecting_hom(Z(n), G(n), i(n), p(n), 0))",
					By(CoconnectingHom.Read(row).At(zero)))
				onto := b.Have(
					"it is onto the classes of degree 1, G(n) having none of its own",
					"image(coconnecting_hom(Z(n), G(n), i(n), p(n), 0), cohomology(Z(n + 1), 0)) = cohomology(Z(n), 1)",
					By(acyclic.At(n, zero), CoconnectingOnto.Read(row).At(zero)))
				recursion := b.Have(
					"the tower at n is the tower at m out of degree 1 after the connecting map of row n",
					"coconnecting_tower(F, Z, G, i, p, ι, n, 0) = "+
						"coconnecting_tower(F, Z, G, i, p, ι, m, 1) ∘ coconnecting_hom(Z(n), G(n), i(n), p(n), 0)",
					succ.Rw(),
					Simp(
						Fwd(CoconnectingTowerDef),
						Fwd(functions.ComposeApply),
						Fwd(nat_arith.Add1),
						Fwd(nat_arith.AddLeftZeroClause)),
					Basic())
				iso := b.Have(
					"the tower at m out of degree 1 is an isomorphism onto the classes of degree n + 1 of F",
					"module_isomorphism(R, "+
						"    cohomology_module(Z(n), 1), "+
						"    cohomology_module(F, n + 1), "+
						"    coconnecting_tower(F, Z, G, i, p, ι, m, 1))",
					succ.Rw(),
					Simp(Fwd(nat_arith.Add1)),
					By(rows, foot, acyclic, At(CoconnectingTowerPositiveIsomorphism, R, F, Z, G, i, p, ι, m, one)))
				rest := b.Conjuncts(
					b.Unfolded(iso, module_homomorphism.ModuleIsomorphismDef),
					"the tower at m out of degree 1 is linear",
					"it is one-to-one on the classes of degree 1",
					"it is onto the classes of degree n + 1 of F")
				restLinear, restInjective, restOnto := rest[0], rest[1], rest[2]
				next := b.TermAs[Nat]("n + 1")
				classesOfZn := cochain_complex.CohomologyClassCarrier.At(Z.Apply(n), one)
				classesOfF := cochain_complex.CohomologyClassCarrier.At(F, next)
				linearTower := b.Have(
					"so the tower at n is linear",
					"module_homomorphism(R, cohomology_module(Z(n + 1), 0), cohomology_module(F, n + 1), «tower»)",
					recursion.Rw(),
					By(linear, restLinear, module_homomorphism.HomCompose))
				ontoTower := b.Have(
					"and onto the classes of degree n + 1 of F",
					"image(«tower», cohomology(Z(n + 1), 0)) = cohomology(F, n + 1)",
					recursion.Rw(),
					Simp(Fwd(set_image.ImageCompose), Fwd(onto)),
					By(restOnto, classesOfZn, classesOfF))
				kernelTower := b.Have(
					"its kernel is the kernel of the connecting map, the image of p(n)",
					"group_kernel(coboundaries(F, n + 1), cohomology(Z(n + 1), 0), «tower») = "+
						"image(cohomology_map(Z(n + 1), p(n), 0), cohomology(G(n), 0))",
					recursion.Rw(),
					CalcEq(
						Leg(
							b.TermAs[Set[Set[B]]](
								"group_kernel(coboundaries(Z(n), 1), "+
									"    cohomology(Z(n + 1), 0), "+
									"    coconnecting_hom(Z(n), G(n), i(n), p(n), 0))"),
							"the tower at m that follows it is one-to-one",
							By(
								module_homomorphism.HomIn.Read(linear),
								restLinear,
								restInjective,
								cochain_complex.CohomologyClassCarrier.At(Z.Apply(next), zero),
								classesOfZn,
								classesOfF,
								module_homomorphism.KernelComposeInjective.At(
									R,
									b.TermAs[ModuleOps[A, Set[B]]]("cohomology_module(Z(n), 1)"),
									b.TermAs[ModuleOps[A, Set[E]]]("cohomology_module(F, n + 1)"),
									b.TermAs[Set[Set[B]]]("cohomology_module(Z(n + 1), 0).carrier"),
									b.TermAs[Fun[Set[B], Set[B]]]("coconnecting_hom(Z(n), G(n), i(n), p(n), 0)"),
									b.TermAs[Fun[Set[B], Set[E]]]("coconnecting_tower(F, Z, G, i, p, ι, m, 1)")))),
						FinalLeg(
							"the long exact sequence at the classes of degree 0 of Z(n + 1)",
							By(CoLongExactQuotient.Read(row).At(zero), module_homomorphism.ExactAtDef))))
				b.Show(
					"the tower at n has all three",
					By(linearTower, ontoTower, kernelTower))
			})
	}),
	Reading: "The tower is the composite of n + 1 connecting maps, so the statement is that " +
		"the classes of degree n + 1 of F are the cokernel of p(n) on the classes of degree 0, " +
		"through the tower: the dimension shift with its map fixed. The rows are asked from k = 1 " +
		"on and the foot puts F in place of Z(0), which the tower never reads. For n = 0 it is the " +
		"foot alone and only G(0) is read; in general G(0), …, G(n) and rows 1 to n. H^1(G(n)) = 0 " +
		"is what makes the map onto, and H^0(G(n)) is never asked to vanish: it is the kernel. The " +
		"later connecting maps are isomorphisms by the vanishing for G(0), …, G(n − 1): row k, the " +
		"foot for k = 0, is left from degree n − k, so G(k) is read in degrees n − k and n − k + 1.",
})}
