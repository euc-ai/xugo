// cofinite_divisible.go — divisibility of a torsion group presented by the
// combinations of degree zero of an infinite point set.

package tate_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/int_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// CofiniteFibreDivisible — a torsion abelian group G with finite ℓ-torsion,
// the image of the integer combinations of degree zero on an infinite set T
// under a homomorphism cl, is ℓ-divisible once the coset fibres of
// p ↦ cl(p − b) modulo ℓ-th powers are each finite or cofinite and, for every
// finite E ⊆ T, each point p of E carries a relation W: a combination of
// degree zero and class one whose coefficient at p is −(ℓk + 1), prime to ℓ,
// and which vanishes on the rest of E. Some coset fibre is infinite
// (abelian_torsion.InfiniteFibreModuloPowers), that of a point r, so it is
// cofinite and E, the points of T outside it, is finite. The combinations of
// degree zero form a submodule (int_lattice.DegreeZeroCombinationsSubmodule),
// and those whose class is an ℓ-th power a submodule N of it, the preimage of
// the ℓ-th powers under cl; N holds p − r for p outside E,
// and ℓ(p − r) and the relation W at a point p of E. The coefficient of W at
// p being prime to ℓ, W, ℓ(p − r) and the differences at the points outside E
// together give p − r, so N holds every combination of degree zero
// (int_lattice.DegreeZeroSubmodule), and cl maps them onto G.
var CofiniteFibreDivisible = cofiniteFibreDivisibleThm{family.Add(registry.ProofEntry{
	Name: "CofiniteFibreDivisible",
	Key:  "prop_6b125f2fee0b58d8",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀T:set(B). ∀b:B. ∀cl:((B → int) → A). ∀l:num. ∀x:A.",
		Hypotheses: []string{
			"nat_prime(l)",
			"abelian_group_on(G)",
			"finite(group_torsion(G, l))",
			"∀z:A. z ∈ G.carrier ⇒ (∃n:num. 0 < n ∧ monoid_pow(G.mul, G.one, z, n) = G.one)",
			"¬finite(T)",
			"b ∈ T",
			"group_homomorphism(module_additive_group(«degZeroModule»), G, cl)",
			"G.carrier ⊆ image(cl, «degZero»)",
			"∀r:B. r ∈ T ⇒ finite(«cosetFibre»(r)) ∨ finite(T ∖ «cosetFibre»(r))",
			"∀E:set(B). " +
				"    finite(E) ∧ E ⊆ T ⇒ " +
				"    (∀p:B. " +
				"        p ∈ E ⇒ " +
				"        ∃k:num. ∃W:(B → int). " +
				"            W ∈ «degZero» ∧ " +
				"            cl(W) = G.one ∧ " +
				"            W(p) = -int_of_num(l * k + 1) ∧ " +
				"            (∀q:B. q ∈ E ∧ q ≠ p ⇒ W(q) = 0))",
			"x ∈ G.carrier",
		},
		Conclusion: "∃y:A. y ∈ G.carrier ∧ monoid_pow(G.mul, G.one, y, l) = x",
		Abbrev: Abbrev{
			// The integer combinations of degree zero on T.
			{Name: "degZero", Text: "{D:(B → int) | " +
				"    D ∈ free_module_record(int_ring, T).carrier ∧ int_degree(D) = 0}"},
			// The difference p − q of two points of T, applied as «differenceFrom»(q, p).
			{Name: "differenceFrom", Text: "λq:B. λp:B. " +
				"    free_module_record(int_ring, T).add(delta_at(int_ring.zero, int_ring.one, p), " +
				"        free_module_record(int_ring, T).neg(delta_at(int_ring.zero, int_ring.one, q)))"},
			// The difference p − b from the base point: int_lattice's «difference», a name
			// this family cannot take, as abelian_torsion's table it reads under has it for σ − 1.
			{Name: "diff", Text: "λp:B. «differenceFrom»(b, p)"},
			// The points p of T with cl(p − b)·cl(r − b)⁻¹ an ℓ-th power, applied as «cosetFibre»(r).
			{Name: "cosetFibre", Text: "λr:B. " +
				"    {p:B | " +
				"        p ∈ T ∧ " +
				"        (∃y:A. " +
				"            y ∈ G.carrier ∧ " +
				"            G.mul(cl(«diff»(p)), G.inv(cl(«diff»(r)))) = monoid_pow(G.mul, G.one, y, l))}"},
			// The combinations of degree zero as a module over the integers.
			{Name: "degZeroModule", Text: "restrict_module(free_module_record(int_ring, T), «degZero»)"},
		},
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			T *Expr[Set[B]],
			b *Expr[B],
			cl *Arrow[Fun[B, Int], A],
			l *Expr[Nat],
			x *Expr[A],
			prime Fact,
			abelian abelian_group.AbelianGroupFact[on.G],
			finiteTorsion, torsion, infinite, base, classMap, onto, dichotomy, relations, inG Fact,
		) {
			ints := a.TermAs[module_record.RingOps[Int]]("int_ring")
			V := a.TermAs[ModuleOps[Int, Fun[B, Int]]]("free_module_record(int_ring, T)")
			degreeZero := a.TermAs[Set[Fun[B, Int]]]("«degZero»")
			degreeZeroModule := a.TermAs[ModuleOps[Int, Fun[B, Int]]]("«degZeroModule»")
			degreeZeroGroup := a.TermAs[GroupOps[Fun[B, Int]]]("module_additive_group(«degZeroModule»)")

			// The combinations of degree zero: a submodule of the free
			// module, holding every difference of two points of T.
			fields := a.Have(
				"the module of the combinations of degree zero, and its additive "+
					"group, operate as the free module does, on those combinations",
				"«degZeroModule».carrier = «degZero» ∧ "+
					"«degZeroModule».smul = free_module_record(int_ring, T).smul ∧ "+
					"module_additive_group(«degZeroModule»).carrier = «degZero» ∧ "+
					"module_additive_group(«degZeroModule»).one = free_module_record(int_ring, T).zero ∧ "+
					"module_additive_group(«degZeroModule»).mul = free_module_record(int_ring, T).add ∧ "+
					"module_additive_group(«degZeroModule»).inv = free_module_record(int_ring, T).neg",
				By(
					module_record.RestrictModuleFields.At(V, degreeZero),
					module_record.ModuleAdditiveGroupFields.At(degreeZeroModule)))
			submoduleV0 := int_lattice.DegreeZeroCombinationsSubmodule.At(T)
			moduleV0 := a.Have(
				"a submodule of the module of the integer combinations on T, they form a module over the integers",
				"module_on(int_ring, «degZeroModule»)",
				By(
					int_ring.CommRingOn,
					free_module.FreeModuleOn.At(ints, T),
					submoduleV0,
					submodule.SubmoduleModuleOn.At(ints, V, degreeZero)))
			sourceGroup := module.AddGroupOn.Read(moduleV0)
			differences := a.Have(
				"the difference of two points of T is a combination of degree zero",
				"∀q p:B. q ∈ T ∧ p ∈ T ⇒ «differenceFrom»(q, p) ∈ «degZero»",
				By(At(int_lattice.PointDifferenceDegreeZero, T)))
			classes := a.Have(
				"so cl sends the difference of a point of T from b into G",
				"∀p:B. p ∈ T ⇒ cl(«diff»(p)) ∈ G.carrier",
				Derive(func(c *Argument) {
					p := c.FixAs[B]("p")
					inT := c.Assume()
					c.Show(
						"cl maps the combinations of degree zero into G",
						By(
							fields,
							classMap,
							differences.At(b, p),
							base,
							inT,
							group_homomorphism.MapIn.At(degreeZeroGroup, G, cl, c.TermAs[Fun[B, Int]]("«diff»(p)"))))
				}))

			r, infiniteFibre := a.ObtainAs[B](
				"some coset fibre is infinite: that of a point r",
				"∃r:B. r ∈ T ∧ ¬finite(«cosetFibre»(r))",
				By(
					prime,
					abelian,
					finiteTorsion,
					torsion,
					infinite,
					classes,
					abelian_torsion.InfiniteFibreModuloPowers.At(G, T, a.TermAs[Fun[B, A]]("λp:B. cl(«diff»(p))"), l)))
			E, eDef := a.LetAs[Set[B]]("E", "T ∖ «cosetFibre»(r)")
			finiteE := a.Have(
				"by the dichotomy the fibre of r, being infinite, is cofinite: E is finite",
				"finite(E)",
				By(eDef, infiniteFibre, dichotomy.At(r)))
			insideT := a.Have(
				"and lies in T",
				"E ⊆ T",
				BySets(eDef))

			H, hDef := a.LetAs[Set[A]]("H", "image(λy:A. monoid_pow(G.mul, G.one, y, l), G.carrier)")
			power := a.TermAs[Fun[A, A]]("λy:A. monoid_pow(G.mul, G.one, y, l)")
			powers := a.Have(
				"the ℓ-th powers, the image of the ℓ-th power map, form a subgroup H",
				"subgroup(G, H)",
				By(
					hDef,
					group_homomorphism.PowerHomomorphism.Read(abelian).At(l),
					group_homomorphism.ImageSubgroup.At(G, G, power)))
			N, nDef := a.LetAs[Set[Fun[B, Int]]]("N", "{D:(B → int) | D ∈ «degZero» ∧ cl(D) ∈ H}")
			inN := a.Have(
				"membership in N records degree zero and a class in H",
				"∀D:(B → int). D ∈ N ⇔ D ∈ «degZero» ∧ cl(D) ∈ H",
				Simp(Fwd(nDef)),
				BySets())
			preimage := a.Have(
				"N, the preimage of H under cl, is a subgroup of the combinations of degree zero",
				"subgroup(module_additive_group(«degZeroModule»), N)",
				By(
					nDef,
					fields,
					classMap,
					powers,
					group_homomorphism.PreimageSubgroup.At(degreeZeroGroup, G, cl, H)))
			submoduleN := a.Have(
				"so, the scalars being the integers, a submodule of the free module",
				"submodule(int_ring, free_module_record(int_ring, T), N)",
				By(
					submoduleV0,
					moduleV0,
					preimage,
					int_lattice.IntSubgroupSubmodule.At(degreeZeroModule, N),
					submodule.SubmoduleTrans.At(ints, V, degreeZero, N)))

			// The relations: the difference of a point of T from r, its
			// class, and the points outside E and inside it.
			rInT := a.Conjuncts(
				infiniteFibre,
				"r lies in T",
				"and its coset fibre is infinite")[0]
			fromR := a.Have(
				"the difference of a point p of T from r has degree zero and the class cl(p − b)·cl(r − b)⁻¹",
				Statement{
					Binders:    "∀p:B.",
					Hypotheses: []string{"p ∈ T"},
					Conclusion: "«differenceFrom»(r, p) ∈ «degZero» ∧ " +
						"cl(«differenceFrom»(r, p)) = G.mul(cl(«diff»(p)), G.inv(cl(«diff»(r))))",
				},
				Derive(func(c *Argument) {
					p := c.FixAs[B]("p")
					inT := c.Assume()
					fromB := c.TermAs[Fun[B, Int]]("«diff»(p)")
					rFromB := c.TermAs[Fun[B, Int]]("«diff»(r)")
					split := c.Have(
						"p − r is (p − b) − (r − b)",
						"«differenceFrom»(r, p) = "+
							"free_module_record(int_ring, T).add(«diff»(p), free_module_record(int_ring, T).neg(«diff»(r)))",
						Funext(),
						Simp(Fwd(free_module.FreeModulePointwise)),
						ByArith())
					negative := c.TermAs[Fun[B, Int]]("free_module_record(int_ring, T).neg(«diff»(r))")
					inSource := c.Have(
						"p − b, r − b and the negative of r − b have degree zero",
						"«diff»(p) ∈ «degZero» ∧ "+
							"«diff»(r) ∈ «degZero» ∧ "+
							"free_module_record(int_ring, T).neg(«diff»(r)) ∈ «degZero»",
						By(
							fields,
							base,
							inT,
							rInT,
							differences.At(b, p),
							differences.At(b, r),
							group.InvIn.Read(sourceGroup).AsFact().At(rFromB)))
					c.Show(
						"cl takes sums to products and negatives to inverses",
						By(
							split,
							inSource,
							fields,
							inT,
							rInT,
							differences.At(r, p),
							classMap,
							group_homomorphism.MapMul.At(degreeZeroGroup, G, cl, fromB, negative),
							group_homomorphism.MapInv.At(degreeZeroGroup, G, cl, rFromB)))
				}))
			ordinary := a.Have(
				"each point of T outside E differs from r by a member of N",
				"∀p:B. p ∈ T ∧ p ∉ E ⇒ «differenceFrom»(r, p) ∈ N",
				Derive(func(c *Argument) {
					p := c.FixAs[B]("p")
					given := c.Assume()
					inFibre := c.Have(
						"p lies in the coset fibre of r",
						"p ∈ «cosetFibre»(r)",
						BySets(given, eDef))
					c.Show(
						"its class, cl(p − b)·cl(r − b)⁻¹, is an ℓ-th power",
						By(
							given,
							inFibre,
							fromR.At(p),
							inN.At(c.TermAs[Fun[B, Int]]("«differenceFrom»(r, p)")),
							hDef,
							set_basic.InImage.At(
								power,
								c.TermAs[Set[A]]("G.carrier"),
								c.TermAs[A]("cl(«differenceFrom»(r, p))"))))
				}))
			atExceptional := a.Have(
				"at a point p of E, ℓ(p − r) lies in N, and so does the relation W at p",
				Statement{
					Binders:    "∀p:B.",
					Hypotheses: []string{"p ∈ E"},
					Conclusion: "free_module_record(int_ring, T).smul(int_of_num(l), «differenceFrom»(r, p)) ∈ N ∧ " +
						"(∃k:num. ∃W:(B → int). " +
						"    W ∈ N ∧ int_degree(W) = 0 ∧ W(p) = -int_of_num(l * k + 1) ∧ (∀q:B. q ∈ E ∧ q ≠ p ⇒ W(q) = 0))",
				},
				Derive(func(c *Argument) {
					p := c.FixAs[B]("p")
					inE := c.Assume()
					pFromR := c.TermAs[Fun[B, Int]]("«differenceFrom»(r, p)")
					multiple := c.TermAs[Fun[B, Int]](
						"free_module_record(int_ring, T).smul(int_of_num(l), «differenceFrom»(r, p))")
					inT := c.Have(
						"p lies in T",
						"p ∈ T",
						BySets(inE, insideT))
					difference := c.Have(
						"p − r has degree zero, and its class lies in G",
						"«differenceFrom»(r, p) ∈ «degZero» ∧ cl(«differenceFrom»(r, p)) ∈ G.carrier",
						By(inT, fromR.At(p), fields, classMap, group_homomorphism.MapIn.At(degreeZeroGroup, G, cl, pFromR)))
					multipleIn := c.Have(
						"so does ℓ(p − r)",
						"free_module_record(int_ring, T).smul(int_of_num(l), «differenceFrom»(r, p)) ∈ «degZero»",
						By(
							difference,
							submoduleV0,
							int_ring.IntegerRingCarrierUniversal.At(c.TermAs[Int]("int_of_num(l)")),
							submodule.SubmoduleSmul.At(ints, V, degreeZero, c.TermAs[Int]("int_of_num(l)"), pFromR)))
					toPower := c.Have(
						"whose class is the ℓ-th power of the class of p − r",
						"cl(free_module_record(int_ring, T).smul(int_of_num(l), «differenceFrom»(r, p))) = "+
							"monoid_pow(G.mul, G.one, cl(«differenceFrom»(r, p)), l)",
						By(
							difference,
							moduleV0,
							classMap,
							fields,
							int_lattice.IntSmulToPower.At(degreeZeroModule, G, cl, pFromR, l)))
					inPower := c.Have(
						"an ℓ-th power lies in H, so ℓ(p − r) lies in N",
						"free_module_record(int_ring, T).smul(int_of_num(l), «differenceFrom»(r, p)) ∈ N",
						By(
							multipleIn,
							toPower,
							difference,
							inN.At(multiple),
							hDef,
							set_image.FunInImage.At(
								power,
								c.TermAs[Set[A]]("G.carrier"),
								c.TermAs[A]("cl(«differenceFrom»(r, p))"))))
					k, W, relation := c.Unpack2As[Nat, Fun[B, Int]](
						GroupPremises(finiteE, insideT, inE, relations.At(E, p)), "k", "W")
					parts := c.Conjuncts(
						relation,
						"W has degree zero",
						"and the unit class",
						"its coefficient at p is −(ℓk + 1)",
						"and it vanishes on the rest of E")
					special := c.Have(
						"W, of class one, an ℓ-th power, lies in N",
						"∃k:num. ∃W:(B → int). "+
							"    W ∈ N ∧ int_degree(W) = 0 ∧ W(p) = -int_of_num(l * k + 1) ∧ (∀q:B. q ∈ E ∧ q ≠ p ⇒ W(q) = 0)",
						Derive(func(d *Argument) {
							d.Take(k)
							d.Take(W)
							d.Show(
								"the unit lies in the subgroup H",
								By(
									Normalized,
									parts[0],
									parts[1],
									parts[2],
									parts[3],
									inN.At(W),
									powers,
									group.SubgroupOne.At(G, H)))
						}))
					c.Show(
						"both lie in N",
						By(inPower, special))
				}))

			D, chosen := a.ObtainAs[Fun[B, Int]](
				"x is the class of a combination D of degree zero",
				"∃D:(B → int). D ∈ «degZero» ∧ cl(D) = x",
				BySets(inG, onto))
			belongs := a.Have(
				"the relations generate the combinations of degree zero, so D lies in N, and x in H",
				"x ∈ H",
				By(
					chosen,
					submoduleN,
					ordinary,
					atExceptional,
					inN.At(D),
					int_lattice.DegreeZeroSubmodule.At(T, E, r, N, l, D)))
			a.Show(
				"a member of H is an ℓ-th power",
				By(hDef, belongs, set_basic.InImage.At(power, a.TermAs[Set[A]]("G.carrier"), x)))
		}),
})}
