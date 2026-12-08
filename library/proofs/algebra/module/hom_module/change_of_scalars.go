// change_of_scalars.go — restriction and coextension of scalars. For a
// ring map f from R to T, a module over T read over R through f, r acting
// as f(r), is a module over R — the restriction of scalars. Independence
// survives it along a one-to-one ring map: a set is independent over R
// acting through f exactly when it is independent over the image of f. A
// linear map stays linear, and a ring map of algebras is linear over R
// exactly when it carries one structure map to the other. The R-linear
// maps from T to a module M over R are a module over T, T acting on the
// argument — the coextension of M — and the T-linear maps of a module
// over T into it are the R-linear maps into M.

package hom_module

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// RestrictScalarsModuleOn — restriction of scalars: a module over T, read
// over R through a ring map f from R to T, r acting as f(r), is a module
// over R. R is a ring, the source of f, and the vectors keep N's group and
// its commuting addition. Each law of the action is N's own at the scalars
// f(c) and f(d), which lie in T, carried back to c and d because f adds,
// multiplies and takes R.one to T.one.
var RestrictScalarsModuleOn = restrictScalarsModuleOnThm{family.Add(registry.ProofEntry{
	Name: "RestrictScalarsModuleOn",
	Key:  "prop_60dc709103c6bdf4",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀N:module_ops(C, D).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(T, N)",
		},
		Conclusion: "module_on(R, scalar_restriction(f, N))",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			N *Expr[ModuleOps[C, D]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"f is a ring map from R to T",
				"N is a module over T")
			ringMap, nModule := parts[0], parts[1]
			into := ring_homomorphism.MapIn.Read(ringMap)

			// c in R acts on N as the scalar f(c) of T, so each law of the
			// action is N's law at f(c), read back through f.
			scaled := a.Have(
				"c • u lies in N: f(c) lies in T, and N is closed under scaling",
				"∀c:A. ∀u:D. c ∈ R.carrier ∧ u ∈ N.carrier ⇒ f(c) • u ∈ N.carrier",
				By(into, module.SmulIn.Read(nModule)))
			distributes := a.Have(
				"c • (u + v) = c • u + c • v: N's law at the scalar f(c)",
				Statement{
					Binders: "∀c:A. ∀u v:D.",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"u ∈ N.carrier",
						"v ∈ N.carrier",
					},
					Conclusion: "f(c) • (u + v) = f(c) • u + f(c) • v",
				},
				By(into, module.SmulAddLeft.Read(nModule)))
			sumOfScalars := a.Have(
				"(c + d) • u = c • u + d • u: f(c + d) = f(c) + f(d), and N's law at f(c) and f(d)",
				"∀c d:A. ∀u:D. c ∈ R.carrier ∧ d ∈ R.carrier ∧ u ∈ N.carrier ⇒ f(c + d) • u = f(c) • u + f(d) • u",
				Derive(func(b *Argument) {
					c, d, u := b.FixAs[A](), b.FixAs[A](), b.FixAs[D]()
					members := b.Conjuncts(
						b.Assume(),
						"c is a scalar of R",
						"so is d",
						"u lies in N")
					cm, dm := proof.MemberOf(c, members[0]), proof.MemberOf(d, members[1])
					b.Show(
						"f(c + d) is f(c) + f(d), which acts on u as f(c) • u + f(d) • u",
						By(
							into,
							ring_homomorphism.MapAdd.Read(ringMap).At(cm, dm),
							module.SmulAddRight.Read(nModule).AsFact().At(f.Apply(c), f.Apply(d), u),
							members[2]))
				}))
			productOfScalars := a.Have(
				"(c * d) • u = c • (d • u): f(c * d) = f(c) * f(d), and N's law at f(c) and f(d)",
				"∀c d:A. ∀u:D. c ∈ R.carrier ∧ d ∈ R.carrier ∧ u ∈ N.carrier ⇒ f(c * d) • u = f(c) • f(d) • u",
				Derive(func(b *Argument) {
					c, d, u := b.FixAs[A](), b.FixAs[A](), b.FixAs[D]()
					members := b.Conjuncts(
						b.Assume(),
						"c is a scalar of R",
						"so is d",
						"u lies in N")
					cm, dm := proof.MemberOf(c, members[0]), proof.MemberOf(d, members[1])
					b.Show(
						"f(c * d) is f(c) * f(d), which acts on u as f(c) • (f(d) • u)",
						By(
							into,
							ring_homomorphism.MapMul.Read(ringMap).At(cm, dm),
							module.SmulMul.Read(nModule).AsFact().At(f.Apply(c), f.Apply(d), u),
							members[2]))
				}))
			one := a.Have(
				"R.one • u = u: f(R.one) = T.one, which fixes every vector of N",
				"∀u:D. u ∈ N.carrier ⇒ f(R.one) • u = u",
				By(Normalized, ring_homomorphism.MapOne.Read(ringMap), module.SmulOne.Read(nModule)))
			sameAdditiveGroup := a.Have(
				"restricting the scalars keeps N's additive group",
				"module_additive_group(scalar_restriction(f, N)) = module_additive_group(N)",
				Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
				Refl())
			additive := a.Have(
				"the vectors remain a group under N's addition",
				"group_on(module_additive_group(scalar_restriction(f, N)))",
				By(sameAdditiveGroup, module.AddGroupOn.Read(nModule)))
			restricted := a.TermAs[ModuleOps[A, D]]("scalar_restriction(f, N)")
			a.Show(
				"R's ring, N's group and commuting addition, and "+
					"the four laws of the action make N a module over R",
				By(
					additive,
					scaled,
					distributes,
					sumOfScalars,
					productOfScalars,
					one,
					ring_homomorphism.Source.Read(ringMap),
					module.AddComm.Read(nModule),
					module.ModuleOn.At(R, restricted)))
		}),
})}

// ScalarRestrictionIndependent — a set of vectors of a module over T is
// independent over R acting through a one-to-one ring map f exactly when
// it is independent over the image of f: a coefficient a(x) in R acts as
// f(a(x)) in the image, and a coefficient in the image is f of a chosen
// one in R, which f, one-to-one, sends to zero only from zero.
var ScalarRestrictionIndependent = scalarRestrictionIndependentThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionIndependent",
	Key:  "prop_c5e650749b21b2e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀N:module_ops(C, D). ∀S:set(D).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"injective_on(R.carrier, f)",
		},
		Conclusion: "module_independent(R, scalar_restriction(f, N), S) ⇔ " +
			"module_independent(restrict_ring(T, image(f, R.carrier)), N, S)",
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			N *Expr[ModuleOps[C, D]],
			S *Expr[Set[D]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"f is a ring map from R to T",
				"f is one-to-one on R")
			ringMap, oneToOne := parts[0], parts[1]
			a.Do(Unfold(linear_independence.ModuleIndependentDef))
			a.Iff()
			a.Forward(
				"a coefficient in the image is f of one in R, so a "+
					"vanishing combination over the image is one over R",
				func(b *Argument, overR Fact) {
					kept := b.Conjuncts(
						overR,
						"S lies in N",
						"over R only zero coefficients give a vanishing combination")
					overImage := b.Have(
						"a vanishing combination with coefficients in the image of f has zero coefficients",
						Statement{
							Binders: "∀U:set(D). ∀c:(D → C).",
							Hypotheses: []string{
								"finite(U)",
								"U ⊆ S",
								"∀x:D. x ∈ U ⇒ c(x) ∈ image(f, R.carrier)",
								"module_sum(N.add, N.zero, U, λx:D. c(x) • x) = N.zero",
							},
							Conclusion: "∀x:D. x ∈ U ⇒ c(x) = T.zero",
						},
						Derive(func(d *Argument) {
							U := d.FixAs[Set[D]]("U")
							d.FixAs[Fun[D, C]]("c")
							vanishing := d.Assume()
							e, chosen := d.Obtain(
								"each coefficient is f of a coefficient in R",
								"∃e:(D → A). ∀x:D. x ∈ U ⇒ e(x) ∈ R.carrier ∧ c(x) = f(e(x))",
								By(vanishing, set_basic.InImage),
								Named("e"))
							zero := d.Have(
								"the combination with coefficients e is the same combination, so e vanishes on U",
								"∀x:D. x ∈ U ⇒ e(x) = R.zero",
								By(
									kept[1].At(U, e),
									chosen,
									vanishing,
									At(
										finite_sum.ModuleSumCongruence,
										d.Term("N.add"),
										d.Term("N.zero"),
										U,
										d.Term("λx:D. N.smul(f(e(x)), x)"),
										d.Term("λx:D. N.smul(c(x), x)"))))
							d.Show(
								"so each coefficient is f(R.zero) = T.zero",
								By(ring_homomorphism.MapZero.Read(ringMap), zero, chosen))
						}))
					b.Show(
						"S lies in N and only zero coefficients from the image vanish a combination",
						By(kept[0], overImage))
				})
			a.Backward(
				"a coefficient a(x) of R acts as f(a(x)) in the image, and f is one-to-one",
				func(b *Argument, overImage Fact) {
					kept := b.Conjuncts(
						overImage,
						"S lies in N",
						"over the image only zero coefficients give a vanishing combination")
					overR := b.Have(
						"a vanishing combination over R through f has zero coefficients",
						Statement{
							Binders: "∀U:set(D). ∀e:(D → A).",
							Hypotheses: []string{
								"finite(U)",
								"U ⊆ S",
								"∀x:D. x ∈ U ⇒ e(x) ∈ R.carrier",
								"module_sum(N.add, N.zero, U, λx:D. f(e(x)) • x) = N.zero",
							},
							Conclusion: "∀x:D. x ∈ U ⇒ e(x) = R.zero",
						},
						Derive(func(d *Argument) {
							U := d.FixAs[Set[D]]("U")
							d.FixAs[Fun[D, A]]("e")
							vanishing := d.Assume()
							images := d.Have(
								"the same combination has the coefficients f(e(x)) in the image, which vanish",
								"∀x:D. x ∈ U ⇒ f(e(x)) = T.zero",
								By(kept[1].At(U, d.Term("λx:D. f(e(x))")), vanishing, set_image.FunInImage))
							d.Show(
								"f(e(x)) = T.zero = f(R.zero), and f is one-to-one on R",
								By(
									ring_homomorphism.MapZero.Read(ringMap),
									comm_ring.ZeroIn.Read(ring_homomorphism.Source.Read(ringMap)),
									images,
									vanishing,
									oneToOne,
									functions.InjectiveOnDef))
						}))
					b.Show(
						"S lies in N and only zero coefficients from R vanish a combination through f",
						By(kept[0], overR))
				})
		}),
})}

// RestrictLinearMap — a linear map remains linear when scalars on both
// modules are restricted along the same ring homomorphism.
var RestrictLinearMap = restrictLinearMapThm{family.Add(registry.ProofEntry{
	Name: "RestrictLinearMap",
	Key:  "prop_f2cf583da973a5a1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀S:ring_ops(B). " +
			"∀i:(A → B). " +
			"∀M:module_ops(B,C). " +
			"∀N:module_ops(B,D). " +
			"∀h:(C → D).",
		Hypotheses: []string{"ring_homomorphism(R,S,i)", "module_homomorphism(S,M,N,h)"},
		Conclusion: "module_homomorphism(R,scalar_restriction(i,M),scalar_restriction(i,N),h)",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[module_record.RingOps[B]],
		i *Arrow[A, B],
		M *Expr[module_record.ModuleOps[B, C]],
		N *Expr[module_record.ModuleOps[B, D]],
		h *Arrow[C, D],
		mapRing, linear Fact,
	) {
		U := a.TermAs[module_record.ModuleOps[A, C]]("scalar_restriction(i,M)")
		V := a.TermAs[module_record.ModuleOps[A, D]]("scalar_restriction(i,N)")
		data := a.Unfolded(linear, module_homomorphism.ModuleHomomorphismDef)
		modules := a.Have(
			"both restricted modules are modules over the new scalar ring",
			"module_on(R,scalar_restriction(i,M)) ∧ module_on(R,scalar_restriction(i,N))",
			By(mapRing, data, RestrictScalarsModuleOn.At(R, S, i, M), RestrictScalarsModuleOn.At(R, S, i, N)))
		keeps := a.Have(
			"the original linearity applies to an image scalar",
			"∀c:A. ∀x:C. c ∈ R.carrier ∧ x ∈ M.carrier ⇒ h(M.smul(i(c),x))=N.smul(i(c),h(x))",
			Derive(func(b *Argument) {
				c := b.FixAs[A]("c")
				x := b.FixAs[C]("x")
				given := b.Assume()
				v := b.TermAs[B]("i(c)")
				valid := b.Have(
					"the image scalar lies in S",
					"i(c) ∈ S.carrier",
					By(given, mapRing, ring_homomorphism.MapIn.At(R, S, i, c)))
				b.Show(
					"linearity at the image of c",
					By(given, linear, valid, module_homomorphism.HomSmul.At(S, M, N, h, v, x)))
			}))
		a.Show(
			"restriction changes only the scalar action",
			By(
				Normalized,
				modules,
				data,
				keeps,
				module_record.ScalarRestrictionDef.At(i, M),
				module_record.ScalarRestrictionDef.At(i, N),
				module_homomorphism.ModuleHomomorphismDef.At(R, U, V, h)))
	}),
})}

// ScalarRestrictedProductLinear — multiplication by a fixed ring element
// is linear over any scalar ring acting through a ring homomorphism.
var ScalarRestrictedProductLinear = scalarRestrictedProductLinearThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictedProductLinear",
	Key:  "prop_fd636f91f63eb152",
	Build: family.Theorem(Statement{
		Abbrev:     Abbrev{{Name: "V", Text: "scalar_restriction(i,regular_module(S))"}},
		Binders:    "∀R:ring_ops(A). ∀S:ring_ops(B). ∀i:(A → B). ∀a:B.",
		Hypotheses: []string{"ring_homomorphism(R,S,i)", "a ∈ S.carrier"},
		Conclusion: "module_homomorphism(R,«V»,«V»,λx:B. S.mul(a,x))",
	}, func(
		b *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[module_record.RingOps[B]],
		i *Arrow[A, B],
		a *Expr[B],
		mapRing, inside Fact,
	) {
		reg := b.TermAs[module_record.ModuleOps[B, B]]("regular_module(S)")
		id := b.TermAs[Fun[B, B]]("identity_map")
		left := b.TermAs[Fun[B, B]]("λx:B. S.mul(a,x)")
		ring := b.Have(
			"the target of the scalar map is a ring",
			"comm_ring_on(S)",
			By(mapRing, ring_homomorphism.Target.At(R, S, i)))
		ident := b.Have(
			"the identity of the regular module is linear",
			"module_homomorphism(S,regular_module(S),regular_module(S),identity_map)",
			By(ring, module.RegularModuleOn.At(S), module_homomorphism.HomIdentity.At(S, reg)))
		mult := b.Have(
			"multiplication by a is the scalar multiple of that identity",
			"module_homomorphism(S,regular_module(S),regular_module(S),λx:B. S.mul(a,x))",
			By(
				Normalized,
				inside,
				ident,
				module_homomorphism.HomScalarMultiple.At(S, reg, reg, id, a),
				module_record.RegularModuleDef.At(S),
				functions.IdentityApply))
		b.Show(
			"restricting the scalars preserves its linearity",
			By(mapRing, mult, At(RestrictLinearMap, R, S, i, reg, reg, left)))
	}),
})}

// RingMapOverScalars — a ring map of algebras is scalar-linear exactly when
// its restriction to the image of the scalar ring agrees with the structure map.
var RingMapOverScalars = ringMapOverScalarsThm{family.Add(registry.ProofEntry{
	Name: "RingMapOverScalars",
	Key:  "prop_1583e6ae983c4ec7",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "fromScalars", Text: "scalar_restriction(i,regular_module(S))"},
			{Name: "toScalars", Text: "scalar_restriction(j,regular_module(T))"},
		},
		Binders: "∀R:ring_ops(A). ∀S:ring_ops(B). ∀T:ring_ops(C). ∀i:(A → B). ∀j:(A → C). ∀h:(B → C).",
		Hypotheses: []string{
			"ring_homomorphism(R,S,i)",
			"ring_homomorphism(R,T,j)",
			"ring_homomorphism(S,T,h)",
		},
		Conclusion: "module_homomorphism(R,«fromScalars»,«toScalars»,h) ⇔ " +
			"(∀c:A. c ∈ R.carrier ⇒ h(i(c))=j(c))",
	}, func(
		a *Argument,
		R *Expr[module_record.RingOps[A]],
		S *Expr[module_record.RingOps[B]],
		T *Expr[module_record.RingOps[C]],
		i *Arrow[A, B],
		j *Arrow[A, C],
		h *Arrow[B, C],
		source, target, hom Fact,
	) {
		U := a.TermAs[module_record.ModuleOps[A, B]]("«fromScalars»")
		V := a.TermAs[module_record.ModuleOps[A, C]]("«toScalars»")
		rs := a.TermAs[module_record.ModuleOps[B, B]]("regular_module(S)")
		rt := a.TermAs[module_record.ModuleOps[C, C]]("regular_module(T)")
		rings := a.Have(
			"the two algebras are commutative rings",
			"comm_ring_on(S) ∧ comm_ring_on(T)",
			By(hom, ring_homomorphism.Source.Read(hom), ring_homomorphism.Target.Read(hom)))
		modules := a.Have(
			"the restricted regular modules are modules over the scalar ring",
			"module_on(R,«fromScalars») ∧ module_on(R,«toScalars»)",
			By(
				source,
				target,
				rings,
				module.RegularModuleOn.At(S),
				module.RegularModuleOn.At(T),
				RestrictScalarsModuleOn.At(R, S, i, rs),
				RestrictScalarsModuleOn.At(R, T, j, rt)))
		parts := a.Have(
			"restriction keeps addition and turns scalars into their images",
			"«fromScalars».carrier=S.carrier ∧ "+
				"«toScalars».carrier=T.carrier ∧ "+
				"«fromScalars».add=S.add ∧ "+
				"«toScalars».add=T.add ∧ "+
				"(∀c:A. ∀x:B. «fromScalars».smul(c,x)=S.mul(i(c),x)) ∧ "+
				"(∀c:A. ∀y:C. «toScalars».smul(c,y)=T.mul(j(c),y))",
			Simp(Fwd(module_record.ScalarRestrictionDef), Fwd(module_record.RegularModuleDef)),
			Basic())
		one := a.Have(
			"the source unit is a member and the ring map sends it to one",
			"S.one ∈ S.carrier ∧ h(S.one)=T.one",
			By(rings, hom, comm_ring.OneIn.At(S), ring_homomorphism.MapOne.Read(hom)))
		forward := a.Have(
			"scalar linearity at one reads the two structure maps",
			"module_homomorphism(R,«fromScalars»,«toScalars»,h) ⇒ (∀c:A. c ∈ R.carrier ⇒ h(i(c))=j(c))",
			Derive(func(b *Argument) {
				linear := b.Assume()
				c := b.FixAs[A]("c")
				member := b.Assume()
				placed := b.Have(
					"both images of the scalar belong to the target rings",
					"i(c) ∈ S.carrier ∧ j(c) ∈ T.carrier",
					By(
						source,
						target,
						member,
						ring_homomorphism.MapIn.At(R, S, i, c),
						ring_homomorphism.MapIn.At(R, T, j, c)))
				right := b.Have(
					"one is a right identity in each algebra",
					"S.mul(i(c),S.one)=i(c) ∧ T.mul(j(c),T.one)=j(c)",
					ByArith(rings, placed))
				b.Show(
					"multiplying by one recovers each image",
					By(
						parts,
						one,
						placed,
						rings,
						linear,
						member,
						module_homomorphism.HomSmul.At(R, U, V, h, c, b.TermAs[B]("S.one")),
						right))
			}))
		backward := a.Have(
			"agreement on scalars makes multiplication by scalars commute",
			"(∀c:A. c ∈ R.carrier ⇒ h(i(c))=j(c)) ⇒ module_homomorphism(R,«fromScalars»,«toScalars»,h)",
			Derive(func(b *Argument) {
				equal := b.Assume()
				scale := b.Have(
					"multiplicativity applies to each scalar image",
					"∀c:A. ∀x:B. c ∈ R.carrier ∧ x ∈ S.carrier ⇒ h(S.mul(i(c),x))=T.mul(j(c),h(x))",
					Derive(func(d *Argument) {
						c := d.FixAs[A]("c")
						x := d.FixAs[B]("x")
						given := d.Assume()
						d.Show(
							"the ring map takes the product and the scalar to their images",
							By(
								source,
								hom,
								given,
								equal.At(c),
								ring_homomorphism.MapIn.At(R, S, i, c),
								At(ring_homomorphism.MapMul, S, T, h, i.Apply(c), x)))
					}))
				b.Show(
					"the ring map respects the carrier, addition, and the restricted action",
					By(
						modules,
						parts,
						scale,
						hom,
						ring_homomorphism.MapIn.Read(hom),
						ring_homomorphism.MapAdd.Read(hom),
						module_homomorphism.ModuleHomomorphismDef.At(R, U, V, h)))
			}))
		a.Show(
			"the two conditions determine the same maps",
			By(forward, backward))
	}),
})}

// algebraOverR is the ring T as a module over R through the ring map f:
// r acts by the product with f(r).
const algebraOverR = "scalar_restriction(f, regular_module(T))"

// CoextendScalarsDef — `coextend_scalars(R, T, f, M)`: for a ring map f
// from R to T and a module M over R, the R-linear maps from T to M,
// zero off T, as a module over T — added pointwise, and scaled by t
// through the argument, (t · φ)(x) = φ(t * x) on T.
var CoextendScalarsDef = coextendScalarsDefThm{family.Define(registry.DefEntry{
	Name: "CoextendScalarsDef", Const: "coextend_scalars",
	Key:  "prop_62d6438df9d14c30",
	Type: "ring_ops(A) → ring_ops(C) → (A → C) → module_ops(A, B) → module_ops(C, C → B)",
	Equations: []string{"∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀M:module_ops(A, B). coextend_scalars(R, T, f, M) = mk_module(" +
		"fun_add⟨D:C⟩(M.add), fun_zero⟨D:C⟩(M.zero), fun_neg⟨D:C⟩(M.neg), " +
		"(λt:C. λφ:(C → B). λx:C. COND(x ∈ T.carrier, φ(T.mul(t, x)), M.zero)), " +
		"hom_set(R, " + algebraOverR + ", M))"},
	Reading: "The vectors are hom_set(R, T, M) for T a module over R through f, so they are zero " +
		"off T.carrier; the scaling keeps that, reading φ at t * x on T.carrier only, where t * x may " +
		"leave T.carrier for x outside it. It is the module Hom_R(T, M) with T acting on the argument: " +
		"coextension of scalars, right adjoint to reading a T-module over R (CoextendScalarsAdjunction). " +
		"At T = R and f the identity it is Hom_R(R, M), which evaluation at R.one identifies with M.",
	Deps: []registry.EntryLike{HomSetDef},
})}

// CoextendScalarsModuleOn — the coextension of a module over R along a
// ring map to T is a module over T. Its vectors, the R-linear maps from T
// to M that vanish off T, are already a module over R under the pointwise
// sum, so what is left is the action of T through the argument: t · u is u
// after multiplying by t, R-linear because T is commutative, and each of
// its four laws is read at a point of T, off which both sides vanish.
var CoextendScalarsModuleOn = coextendScalarsModuleOnThm{family.Add(registry.ProofEntry{
	Name: "CoextendScalarsModuleOn",
	Key:  "prop_160a9815a463ec8b",
	Reading: "The ring map is what makes T a module over R, so that " +
		"hom_set(R, T, M) is the group of R-linear maps; commutativity of T is " +
		"what makes t · φ R-linear again, φ(t * (f(r) * x)) = φ(f(r) * (t * x)).",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀M:module_ops(A, B).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(R, M)",
		},
		Conclusion: "module_on(T, coextend_scalars(R, T, f, M))",
		Abbrev: Abbrev{
			{Name: "vectors", Text: "hom_set(R, «algebraOverR», M)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			M *Expr[ModuleOps[A, B]],
			given Fact,
		) {
			parts := a.Conjuncts(
				given,
				"f is a ring map from R to T",
				"M is a module over R")
			ringMap, ambient := parts[0], parts[1]
			ring := a.Have(
				"T is a ring on its carrier, the target of f",
				"comm_ring_on(T)",
				By(ring_homomorphism.Target.Read(ringMap)))

			// The sum, zero and negation are those of the R-linear maps from
			// T to M, a module over R.
			regularRing := a.TermAs[RingOps[C]]("T")
			regular := a.TermAs[ModuleOps[C, C]]("regular_module(T)")
			algebraOverROps := a.TermAs[ModuleOps[A, C]]("«algebraOverR»")
			overR := a.Have(
				"T, r acting as f(r), is a module over R: T over itself, its scalars restricted along f",
				"module_on(R, «algebraOverR»)",
				By(
					ringMap,
					module.RegularModuleOn.Read(ring),
					RestrictScalarsModuleOn.At(R, regularRing, f, regular)))
			maps := a.Have(
				"so the R-linear maps from T to M are a module over R",
				"module_on(R, hom_module(R, «algebraOverR», M))",
				By(overR, ambient, HomSetModuleOn))

			// T acts through the argument: c · u is u after multiplying by c
			// on T, and zero off it.
			multiplication := a.Have(
				"multiplying by a member c of T is an R-linear map from T to itself",
				"∀c:C. c ∈ T.carrier ⇒ module_homomorphism(R, «algebraOverR», «algebraOverR», λx:C. c * x)",
				Derive(func(b *Argument) {
					b.FixAs[C]("c")
					cIn := b.Assume()
					passes := b.Have(
						"c passes the scalar f(r), T being commutative",
						"∀r:A. ∀x:C. r ∈ R.carrier ∧ x ∈ T.carrier ⇒ c * (f(r) * x) = f(r) * (c * x)",
						Derive(func(e *Argument) {
							e.FixAs[A]("r")
							e.FixAs[C]("x")
							members := e.Conjuncts(
								e.Assume(),
								"r is a scalar",
								"x lies in T")
							image := e.Have(
								"f(r) lies in T",
								"f(r) ∈ T.carrier",
								By(ring_homomorphism.MapIn.Read(ringMap), members[0]))
							e.Show(
								"c, f(r) and x lie in the commutative ring T",
								ByArith(ring, cIn, image, members[1]))
						}))
					b.Show(
						"it keeps T, distributes over a sum and passes the scalars",
						By(
							overR,
							cIn,
							passes,
							comm_ring.MulIn.Read(ring),
							comm_ring.LeftDistribOn.Read(ring),
							module_homomorphism.ModuleHomomorphismDef))
				}))
			scaled := a.Have(
				"c · u is a vector: on T it is u after multiplying by c, an R-linear map, and it vanishes off T",
				Statement{
					Binders: "∀c:C. ∀u:(C → B).",
					Hypotheses: []string{
						"c ∈ T.carrier",
						"u ∈ «vectors»",
					},
					Conclusion: "(λx:C. COND(x ∈ T.carrier, u(c * x), M.zero)) ∈ «vectors»",
				},
				Derive(func(b *Argument) {
					c, u := b.FixAs[C]("c"), b.FixAs[Fun[C, B]]("u")
					hypotheses := b.Conjuncts(
						b.Assume(),
						"c lies in T",
						"u is a vector")
					linear := b.Have(
						"u is R-linear",
						"module_homomorphism(R, «algebraOverR», M, u)",
						By(InHomSet.At(R, algebraOverROps, M, u), hypotheses[1]))
					times := b.TermAs[Fun[C, C]]("λx:C. c * x")
					after := b.TermAs[Fun[C, B]]("λx:C. u(c * x)")
					action := b.TermAs[Fun[C, B]]("λx:C. COND(x ∈ T.carrier, u(c * x), M.zero)")
					composite := b.Have(
						"so is u after multiplying by c, the composite of two R-linear maps",
						"module_homomorphism(R, «algebraOverR», M, λx:C. u(c * x))",
						By(
							multiplication.At(c),
							hypotheses[0],
							linear,
							module_homomorphism.HomCompose.At(R, algebraOverROps, algebraOverROps, M, times, u),
							functions.ComposeApply.At(u, times)))
					agrees := b.Have(
						"c · u agrees with it on T, so it is R-linear too",
						"module_homomorphism(R, «algebraOverR», M, λx:C. COND(x ∈ T.carrier, u(c * x), M.zero))",
						By(composite, module_homomorphism.HomCongruence.At(R, algebraOverROps, M, after, action)))
					vanishes := b.Have(
						"c · u vanishes off T, by its definition",
						"∀x:C. x ∉ T.carrier ⇒ COND(x ∈ T.carrier, u(c * x), M.zero) = M.zero",
						b.ForEach(func(_ *Expr[C]) Action { return Basic() }))
					b.Show(
						"an R-linear map that vanishes off T is a vector",
						By(InHomSet.At(R, algebraOverROps, M, action), agrees, vanishes))
				}))

			// The four laws of the action, each read at a point x: on T by the
			// ring laws of T and the additivity of u, off T both sides are zero.
			additive := module.AddGroupOn.Read(ambient)
			zeroSum := a.Have(
				"zero plus zero is zero in M",
				"M.zero + M.zero = M.zero",
				By(group.LeftIdentityOn.Read(additive), group.OneIn.Read(additive)))
			distributes := a.Have(
				"c · (u + v) = c · u + c · v for any functions: on T "+
					"both sides are u(c * x) + v(c * x), off T zero + zero",
				"∀c:C. "+
					"    ∀u v:(C → B).(λx:C. COND(x ∈ T.carrier, fun_add(u, v, c * x), M.zero)) = "+
					"    fun_add(λx:C. COND(x ∈ T.carrier, u(c * x), M.zero), "+
					"        λx:C. COND(x ∈ T.carrier, v(c * x), M.zero))",
				Derive(func(b *Argument) {
					b.FixAs[C]("c")
					b.FixAs[Fun[C, B]]("u")
					b.FixAs[Fun[C, B]]("v")
					b.Show(
						"at each x it is a sum read pointwise",
						Funext(),
						Simp(Fwd(function_module.FunAddDef)),
						By(zeroSum))
				}))
			sumOfScalars := a.Have(
				"(c + d) · u = c · u + d · u: on T, (c + d) * x = c * x + d * x and u is additive",
				Statement{
					Binders: "∀c d:C. ∀u:(C → B).",
					Hypotheses: []string{
						"c ∈ T.carrier",
						"d ∈ T.carrier",
						"u ∈ «vectors»",
					},
					Conclusion: "(λx:C. COND(x ∈ T.carrier, u((c + d) * x), M.zero)) = " +
						"fun_add(λx:C. COND(x ∈ T.carrier, u(c * x), M.zero), λx:C. COND(x ∈ T.carrier, u(d * x), M.zero))",
				},
				Derive(func(b *Argument) {
					c, d, u := b.FixAs[C]("c"), b.FixAs[C]("d"), b.FixAs[Fun[C, B]]("u")
					hypotheses := b.Conjuncts(
						b.Assume(),
						"c lies in T",
						"d lies in T",
						"u is a vector")
					linear := b.Have(
						"u is R-linear",
						"module_homomorphism(R, «algebraOverR», M, u)",
						By(InHomSet.At(R, algebraOverROps, M, u), hypotheses[2]))
					pointwise := b.Have(
						"on T, u((c + d) * x) = u(c * x) + u(d * x)",
						"∀x:C. x ∈ T.carrier ⇒ u((c + d) * x) = u(c * x) + u(d * x)",
						Derive(func(e *Argument) {
							x := e.FixAs[C]("x")
							cm, dm, xm :=
								proof.MemberOf(c, hypotheses[0]), proof.MemberOf(d, hypotheses[1]), proof.MemberOf(x, e.Assume())
							products := comm_ring.MulIn.Read(ring)
							e.Show(
								"(c + d) * x = c * x + d * x in T, and u adds at c * x and d * x",
								By(
									comm_ring.RightDistribOn.Read(ring).At(cm, dm, xm),
									module_homomorphism.HomAdd.Read(linear).At(products.At(cm, xm), products.At(dm, xm))))
						}))
					b.Show(
						"at each x it is that sum, or zero + zero off T",
						Funext(),
						Simp(Fwd(function_module.FunAddDef)),
						b.ForEach(func(y *Expr[C]) Action { return By(pointwise.At(y), zeroSum) }))
				}))
			productOfScalars := a.Have(
				"(c * d) · u = c · (d · u): on T, (c * d) * x = d * (c * x), and c * x lies in T",
				Statement{
					Binders: "∀c d:C. ∀u:(C → B).",
					Hypotheses: []string{
						"c ∈ T.carrier",
						"d ∈ T.carrier",
						"u ∈ «vectors»",
					},
					Conclusion: "(λx:C. COND(x ∈ T.carrier, u(c * d * x), M.zero)) = " +
						"λx:C. COND(x ∈ T.carrier, COND(c * x ∈ T.carrier, u(d * (c * x)), M.zero), M.zero)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[C]("c")
					b.FixAs[C]("d")
					b.FixAs[Fun[C, B]]("u")
					hypotheses := b.Conjuncts(
						b.Assume(),
						"c lies in T",
						"d lies in T",
						"u is a vector")
					regroup := b.Have(
						"(c * d) * x = d * (c * x) in the commutative ring T",
						"∀x:C. x ∈ T.carrier ⇒ (c * d) * x = d * (c * x)",
						Derive(func(e *Argument) {
							e.FixAs[C]("x")
							e.Show(
								"c, d and x lie in T",
								ByArith(ring, hypotheses[0], hypotheses[1], e.Assume()))
						}))
					b.Show(
						"at each x of T both sides are u((c * d) * x), c * x lying in T",
						Funext(),
						b.ForEach(func(y *Expr[C]) Action {
							return By(Normalized, regroup.At(y), hypotheses[0], comm_ring.MulIn.Read(ring).AsFact().At(c, y))
						}))
				}))
			one := a.Have(
				"T.one · u = u: on T, T.one * x = x, and off T both sides vanish",
				"∀u:(C → B). u ∈ «vectors» ⇒ (λx:C. COND(x ∈ T.carrier, u(T.one * x), M.zero)) = u",
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[C, B]]("u")
					uIn := b.Assume()
					vanishes := b.Have(
						"u vanishes off T",
						"∀x:C. x ∉ T.carrier ⇒ u(x) = M.zero",
						By(InHomSet.At(R, algebraOverROps, M, u), uIn))
					b.Show(
						"at each x it is u(x): T.one is the identity of T, and u vanishes off T",
						Funext(),
						b.ForEach(func(y *Expr[C]) Action {
							return By(
								Normalized,
								vanishes.At(y),
								comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)).AsFact().At(y))
						}))
				}))
			sameAdditiveGroup := a.Have(
				"the coextension's additive group is that of the R-linear maps",
				"module_additive_group(coextend_scalars(R, T, f, M)) = "+
					"module_additive_group(hom_module(R, «algebraOverR», M))",
				Simp(Fwd(module_record.ModuleAdditiveGroupDef)),
				Refl())
			mapsGroup := a.Have(
				"so its vectors are a group under the pointwise sum",
				"group_on(module_additive_group(coextend_scalars(R, T, f, M)))",
				By(sameAdditiveGroup, module.AddGroupOn.Read(maps)))
			coextension := a.TermAs[ModuleOps[C, Fun[C, B]]]("coextend_scalars(R, T, f, M)")
			a.Show(
				"T's ring, the group of R-linear maps under the pointwise sum, "+
					"and the action of T with its four laws make a module over T",
				By(
					ring,
					mapsGroup,
					module.AddComm.Read(maps),
					scaled,
					distributes,
					sumOfScalars,
					productOfScalars,
					one,
					module.ModuleOn.At(T, coextension)))
		}),
})}

// CoextendScalarsAdjunction — for a ring map f from R to T, a module M
// over R and a module N over T: the T-linear maps from N into the
// coextension of M are the R-linear maps from N to M, by evaluation at
// T.one.
var CoextendScalarsAdjunction = coextendScalarsAdjunctionThm{family.Add(registry.ProofEntry{
	Name: "CoextendScalarsAdjunction",
	Key:  "prop_ff82e84b31185571",
	Reading: "The isomorphism is of modules over R, the left side Hom_T(N, coextend_scalars(R, " +
		"T, f, M)) read over R through f; the map is named, φ ↦ (n ↦ φ(n)(T.one)), and so is its " +
		"inverse, ψ ↦ (n ↦ (x ↦ ψ(x • n)) on T.carrier, zero off it) on N.carrier. Off N.carrier " +
		"φ(n) is the zero map, so the image is zero there as hom_set asks. φ is read at T.one " +
		"only: T-linearity recovers the rest, φ(n)(x) = (x · φ(n))(T.one) = φ(x • n)(T.one).",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). ∀T:ring_ops(C). ∀f:(A → C). ∀M:module_ops(A, B). ∀N:module_ops(C, D).",
		Hypotheses: []string{
			"ring_homomorphism(R, T, f)",
			"module_on(R, M)",
			"module_on(T, N)",
		},
		Conclusion: "module_isomorphism(R, " +
			"    scalar_restriction(f, hom_module(T, N, coextend_scalars(R, T, f, M))), " +
			"    hom_module(R, scalar_restriction(f, N), M), " +
			"    λφ:(D → C → B). λn:D. φ(n)(T.one))",
		Abbrev: Abbrev{
			// N read over R through f, and the R-linear maps of N into M.
			{Name: "rLinear", Text: "hom_set(R, scalar_restriction(f, N), M)"},
			{Name: "coextension", Text: "coextend_scalars(R, T, f, M)"},
			{Name: "tLinearModule", Text: "hom_module(T, N, «coextension»)"},
			{Name: "tLinear", Text: "hom_set(T, N, «coextension»)"},
			{Name: "evaluation", Text: "λφ:(D → C → B). λn:D. φ(n)(T.one)"},
			{Name: "coextAction", Text: "λt:C. λψ:(C → B). λx:C. COND(x ∈ T.carrier, ψ(t * x), M.zero)"},
		},
	},
		func(
			a *Argument,
			R *Expr[RingOps[A]],
			T *Expr[RingOps[C]],
			f *Arrow[A, C],
			M *Expr[ModuleOps[A, B]],
			N *Expr[ModuleOps[C, D]],
			given Fact,
			nModule module.ModuleFact[on.T, on.N],
		) {
			const (
				// The coextension of M along f, and the way T acts on it:
				// (t · ψ)(x) = ψ(t * x) on T.carrier, zero off it.
				coextension = "coextend_scalars(R, T, f, M)"
				// The T-linear maps of N into the coextension, and the module
				// they form over T.
				// Evaluation at T.one, the isomorphism.
			)
			parts := a.Conjuncts(
				given,
				"f is a ring homomorphism of R into T",
				"M is a module over R")
			ringMap, mModule := parts[0], parts[1]
			tRing := module.RingOn.Read(nModule)
			oneIn := comm_ring.OneIn.Read(tRing)
			coextensionOps := a.TermAs[ModuleOps[C, Fun[C, B]]]("«coextension»")
			tLinearOps := a.TermAs[ModuleOps[C, Fun[D, Fun[C, B]]]]("«tLinearModule»")
			nOverROps := a.TermAs[ModuleOps[A, D]]("scalar_restriction(f, N)")
			regularRing := a.TermAs[RingOps[C]]("T")
			regular := a.TermAs[ModuleOps[C, C]]("regular_module(T)")
			tLin := a.TermAs[Set[Fun[D, Fun[C, B]]]]("«tLinear»")
			evaluate := a.TermAs[Fun[Fun[D, Fun[C, B]], Fun[D, B]]]("«evaluation»")

			// The modules in play: the coextension and the T-linear maps
			// into it over T, and N and T itself read over R through f.
			coextensionOn := a.Have(
				"the coextension is a module over T",
				"module_on(T, «coextension»)",
				By(CoextendScalarsModuleOn.At(R, T, f, M), given))
			tLinearOn := a.Have(
				"so are the T-linear maps of N into it",
				"module_on(T, «tLinearModule»)",
				By(HomSetModuleOn.At(T, N, coextensionOps), nModule, coextensionOn))
			nOverROn := a.Have(
				"N read over R through f is a module over R",
				"module_on(R, scalar_restriction(f, N))",
				By(RestrictScalarsModuleOn.At(R, T, f, N), ringMap, nModule))
			algebraOverROn := a.Have(
				"so is T, acting on itself, read over R through f",
				"module_on(R, «algebraOverR»)",
				By(
					ringMap,
					module.RegularModuleOn.Read(tRing),
					RestrictScalarsModuleOn.At(R, regularRing, f, regular)))
			rLinearOn := a.Have(
				"so the R-linear maps of N into M are a module over R",
				"module_on(R, hom_module(R, scalar_restriction(f, N), M))",
				By(HomSetModuleOn.At(R, nOverROps, M), nOverROn, mModule))

			// The three sets of maps, read pointwise.
			tMember := a.Have(
				"a T-linear φ of N into the coextension: each φ(n) on N is "+
					"R-linear from T into M, and φ adds, is T-linear and is zero off N",
				"∀φ:(D → C → B). "+
					"    φ ∈ «tLinear» ⇔ "+
					"    (∀n:D. n ∈ N.carrier ⇒ φ(n) ∈ hom_set(R, «algebraOverR», M)) ∧ "+
					"    (∀u v:D. u ∈ N.carrier ∧ v ∈ N.carrier ⇒ φ(u + v) = fun_add(M.add, φ(u), φ(v))) ∧ "+
					"    (∀t:C. ∀n:D. "+
					"        t ∈ T.carrier ∧ n ∈ N.carrier ⇒ "+
					"        φ(t • n) = (λx:C. COND(x ∈ T.carrier, φ(n)(t * x), M.zero))) ∧ "+
					"    (∀n:D. n ∉ N.carrier ⇒ φ(n) = fun_zero(M.zero))",
				Simp(Fwd(InHomSet), Fwd(module_homomorphism.ModuleHomomorphismDef)),
				By(nModule, coextensionOn))
			gMember := a.Have(
				"a member of the coextension is an R-linear map of "+
					"T, read over R through f, into M that is zero off T",
				"∀g:(C → B). "+
					"    g ∈ hom_set(R, «algebraOverR», M) ⇔ "+
					"    (∀x:C. x ∈ T.carrier ⇒ g(x) ∈ M.carrier) ∧ "+
					"    (∀x y:C. x ∈ T.carrier ∧ y ∈ T.carrier ⇒ g(x + y) = g(x) + g(y)) ∧ "+
					"    (∀r:A. ∀x:C. r ∈ R.carrier ∧ x ∈ T.carrier ⇒ g(f(r) * x) = r • g(x)) ∧ "+
					"    (∀x:C. x ∉ T.carrier ⇒ g(x) = M.zero)",
				Simp(Fwd(InHomSet), Fwd(module_homomorphism.ModuleHomomorphismDef)),
				By(algebraOverROn, mModule))
			rMember := a.Have(
				"a member of Hom_R(N, M) is an R-linear map of N, read over R through f, into M that is zero off N",
				"∀ψ:(D → B). "+
					"    ψ ∈ «rLinear» ⇔ "+
					"    (∀n:D. n ∈ N.carrier ⇒ ψ(n) ∈ M.carrier) ∧ "+
					"    (∀u v:D. u ∈ N.carrier ∧ v ∈ N.carrier ⇒ ψ(u + v) = ψ(u) + ψ(v)) ∧ "+
					"    (∀r:A. ∀n:D. r ∈ R.carrier ∧ n ∈ N.carrier ⇒ ψ(f(r) • n) = r • ψ(n)) ∧ "+
					"    (∀n:D. n ∉ N.carrier ⇒ ψ(n) = M.zero)",
				Simp(Fwd(InHomSet), Fwd(module_homomorphism.ModuleHomomorphismDef)),
				By(nOverROn, mModule))

			// Evaluation at T.one lands in Hom_R(N, M), and is R-linear:
			// it adds, and carries the scaling by f(c) to the scaling by c.
			lands := a.Have(
				"evaluation at T.one carries a T-linear map of N "+
					"into the coextension to an R-linear map of N into M",
				"∀φ:(D → C → B). φ ∈ «tLinear» ⇒ (λn:D. φ(n)(T.one)) ∈ «rLinear»",
				Derive(func(b *Argument) {
					φ := b.FixAs[Fun[D, Fun[C, B]]]()
					φIn := b.Assume()
					linear := tMember.At(φ)
					values := b.Have(
						"its values lie in M: on N, φ(n) is an R-linear map of T into M, and T.one lies in T",
						"∀n:D. n ∈ N.carrier ⇒ φ(n)(T.one) ∈ M.carrier",
						Derive(func(c *Argument) {
							c.FixAs[D]()
							nIn := c.Assume()
							c.Show(
								"φ(n) carries T.one into M",
								By(linear, φIn, nIn, gMember.At(c.TermAs[Fun[C, B]]("φ(n)")), oneIn))
						}))
					sums := b.Have(
						"it adds: φ carries a sum to the pointwise sum",
						"∀u v:D. u ∈ N.carrier ∧ v ∈ N.carrier ⇒ φ(u + v)(T.one) = φ(u)(T.one) + φ(v)(T.one)",
						By(linear, φIn, function_module.FunAddDef))
					scalings := b.Have(
						"it is R-linear: φ(f(r) • n) is f(r) acting on φ(n), which at T.one reads φ(n) at f(r) * T.one",
						"∀r:A. ∀n:D. r ∈ R.carrier ∧ n ∈ N.carrier ⇒ φ(f(r) • n)(T.one) = r • φ(n)(T.one)",
						Derive(func(c *Argument) {
							c.FixAs[A]()
							c.FixAs[D]()
							members := c.Assume()
							image := c.Have(
								"f(r) lies in T",
								"f(r) ∈ T.carrier",
								By(ring_homomorphism.MapIn.Read(ringMap), members))
							c.Show(
								"at T.one the coextension's action reads φ(n) at "+
									"f(r) * T.one, which φ(n) carries to r • φ(n)(T.one)",
								By(linear, φIn, gMember.At(c.TermAs[Fun[C, B]]("φ(n)")), members, image, oneIn))
						}))
					zeroOff := b.Have(
						"off N it is zero, φ being zero there",
						"∀n:D. n ∉ N.carrier ⇒ φ(n)(T.one) = M.zero",
						By(linear, φIn, function_module.FunZeroDef))
					b.Show(
						"so it is an R-linear map of N into M, zero off N",
						By(rMember.At(b.TermAs[Fun[D, B]]("λn:D. φ(n)(T.one)")), values, sums, scalings, zeroOff))
				}))
			adds := a.Have(
				"evaluation carries the pointwise sum of two T-linear "+
					"maps to the pointwise sum of their evaluations",
				Statement{
					Binders: "∀φ χ:(D → C → B).",
					Hypotheses: []string{
						"φ ∈ «tLinear»",
						"χ ∈ «tLinear»",
					},
					Conclusion: "(λn:D. fun_add(fun_add(M.add), φ, χ)(n)(T.one)) = " +
						"fun_add(M.add, λn:D. φ(n)(T.one), λn:D. χ(n)(T.one))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[D, Fun[C, B]]]()
					b.FixAs[Fun[D, Fun[C, B]]]()
					b.Assume()
					b.Show(
						"at each n both sides are φ(n)(T.one) + χ(n)(T.one)",
						Funext(),
						Simp(Fwd(function_module.FunAddDef)),
						Basic())
				}))
			scales := a.Have(
				"evaluation carries the coextension's scaling by f(c) to the scaling by c",
				Statement{
					Binders: "∀c:A. ∀φ:(D → C → B).",
					Hypotheses: []string{
						"c ∈ R.carrier",
						"φ ∈ «tLinear»",
					},
					Conclusion: "(λn:D. fun_smul(«coextAction», f(c), φ)(n)(T.one)) = " +
						"fun_smul(M.smul, c, λn:D. φ(n)(T.one))",
				},
				Derive(func(b *Argument) {
					b.FixAs[A]()
					φ := b.FixAs[Fun[D, Fun[C, B]]]()
					given := b.Assume()
					b.Do(Funext(), Simp(Fwd(function_module.FunSmulDef)))
					b.FixAs[D]("n")
					b.Cases(b.Term("n ∈ N.carrier"))
					b.When(
						"on N, φ(n) is R-linear on T read through f, so it carries f(c) * T.one to c • φ(n)(T.one)",
						func(e *Argument, nIn Fact) {
							e.Show(
								"the action at T.one reads φ(n) at f(c) * T.one",
								By(tMember.At(φ), gMember.At(e.TermAs[Fun[C, B]]("φ(n)")), given, nIn, oneIn))
						})
					b.Otherwise(
						"off N, φ(n) is the zero map, and c • M.zero is M.zero",
						func(e *Argument, nOut Fact) {
							e.Show(
								"both sides are M.zero",
								By(tMember.At(φ), given, nOut, function_module.FunZeroDef, module.SmulZero.Read(mModule)))
						})
				}))

			// One-to-one: on N and T, φ(n)(x) is φ(x • n) read at T.one;
			// off N, or off T, it is zero.
			recovered := a.Have(
				"on N and T a T-linear map into the coextension is read off its "+
					"evaluation: φ(x • n) is x acting on φ(n), which at T.one reads φ(n) at x",
				Statement{
					Binders: "∀φ:(D → C → B). ∀n:D. ∀x:C.",
					Hypotheses: []string{
						"φ ∈ «tLinear»",
						"n ∈ N.carrier",
						"x ∈ T.carrier",
					},
					Conclusion: "φ(n)(x) = φ(x • n)(T.one)",
				},
				Derive(func(b *Argument) {
					φ := b.FixAs[Fun[D, Fun[C, B]]]()
					b.FixAs[D]()
					b.FixAs[C]()
					given := b.Assume()
					b.Show(
						"φ(x • n)(T.one) is φ(n)(x * T.one), and x * T.one is x",
						By(
							tMember.At(φ),
							given,
							oneIn,
							comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(tRing))))
				}))
			zeroOffN := a.Have(
				"off N a T-linear map into the coextension is the zero map",
				"∀φ:(D → C → B). ∀n:D. ∀x:C. φ ∈ «tLinear» ∧ n ∉ N.carrier ⇒ φ(n)(x) = M.zero",
				Derive(func(b *Argument) {
					φ := b.FixAs[Fun[D, Fun[C, B]]]()
					b.FixAs[D]()
					b.FixAs[C]()
					given := b.Assume()
					b.Show(
						"φ(n) is the zero map",
						By(tMember.At(φ), given, function_module.FunZeroDef))
				}))
			zeroOffT := a.Have(
				"on N its values φ(n)(x) are zero off T, φ(n) being an R-linear map of T into M",
				"∀φ:(D → C → B). ∀n:D. ∀x:C. φ ∈ «tLinear» ∧ n ∈ N.carrier ∧ x ∉ T.carrier ⇒ φ(n)(x) = M.zero",
				Derive(func(b *Argument) {
					φ := b.FixAs[Fun[D, Fun[C, B]]]()
					b.FixAs[D]()
					b.FixAs[C]()
					given := b.Assume()
					b.Show(
						"φ(n) lies in the coextension, whose members are zero off T",
						By(tMember.At(φ), given, gMember.At(b.TermAs[Fun[C, B]]("φ(n)"))))
				}))
			injective := a.Have(
				"evaluation at T.one is one-to-one on the T-linear maps",
				"injective_on(«tLinear», «evaluation»)",
				Derive(func(b *Argument) {
					agree := b.Have(
						"two T-linear maps with one evaluation agree at every n and x",
						Statement{
							Binders: "∀φ χ:(D → C → B).",
							Hypotheses: []string{
								"φ ∈ «tLinear»",
								"χ ∈ «tLinear»",
								"(λn:D. φ(n)(T.one)) = λn:D. χ(n)(T.one)",
							},
							Conclusion: "φ = χ",
						},
						Derive(func(c *Argument) {
							φ, χ := c.FixAs[Fun[D, Fun[C, B]]](), c.FixAs[Fun[D, Fun[C, B]]]()
							given := c.Assume()
							c.Do(Funext())
							n, x := c.FixAs[D]("n"), c.FixAs[C]("x")
							c.Cases(c.Term("n ∈ N.carrier ∧ x ∈ T.carrier"))
							c.When(
								"on N and T both are read off the common evaluation at x • n",
								func(e *Argument, inside Fact) {
									e.Show(
										"φ(n)(x) and χ(n)(x) are the two evaluations at x • n",
										By(recovered.At(φ, n, x), recovered.At(χ, n, x), given, inside))
								})
							c.Otherwise(
								"off N or off T both are M.zero",
								func(e *Argument, outside Fact) {
									e.Show(
										"φ(n)(x) and χ(n)(x) are M.zero",
										By(
											zeroOffN.At(φ, n, x),
											zeroOffN.At(χ, n, x),
											zeroOffT.At(φ, n, x),
											zeroOffT.At(χ, n, x),
											given,
											outside))
								})
						}))
					b.Show(
						"which is injectivity on the T-linear maps",
						By(functions.InjectiveOnDef.At(tLin, evaluate), agree))
				}))

			// Onto: an R-linear ψ is the evaluation of the T-linear map
			// θ(n)(x) = ψ(x • n) for n in N and x in T, zero elsewhere.
			onto := a.Have(
				"every R-linear map of N into M is the evaluation of a T-linear map into the coextension",
				"image(«evaluation», «tLinear») = «rLinear»",
				Derive(func(b *Argument) {
					extends := b.Have(
						"each R-linear ψ is the evaluation of n ↦ (x ↦ ψ(x • n)) on N and T, zero elsewhere",
						"∀ψ:(D → B). ψ ∈ «rLinear» ⇒ ψ ∈ image(«evaluation», «tLinear»)",
						Derive(func(c *Argument) {
							ψ := c.FixAs[Fun[D, B]]()
							ψIn := c.Assume()
							ψParts := c.Conjuncts(
								c.Have(
									"ψ carries N into M, adds, is R-linear through f, and is zero off N",
									"(∀n:D. n ∈ N.carrier ⇒ ψ(n) ∈ M.carrier) ∧ "+
										"(∀u v:D. u ∈ N.carrier ∧ v ∈ N.carrier ⇒ ψ(u + v) = ψ(u) + ψ(v)) ∧ "+
										"(∀r:A. ∀n:D. r ∈ R.carrier ∧ n ∈ N.carrier ⇒ ψ(f(r) • n) = r • ψ(n)) ∧ "+
										"(∀n:D. n ∉ N.carrier ⇒ ψ(n) = M.zero)",
									By(rMember.At(ψ), ψIn)),
								"ψ carries N into M",
								"ψ adds",
								"ψ is R-linear through f",
								"ψ is zero off N")
							ψValues, ψSums, ψScalings, ψZero := ψParts[0], ψParts[1], ψParts[2], ψParts[3]
							θ, θDef := c.LetAs[Fun[D, Fun[C, B]]](
								"θ", "λn:D. λx:C. COND(n ∈ N.carrier ∧ x ∈ T.carrier, ψ(x • n), M.zero)")
							θOn := c.Have(
								"on N and T, θ(n)(x) is ψ(x • n)",
								"∀n:D. ∀x:C. n ∈ N.carrier ∧ x ∈ T.carrier ⇒ θ(n)(x) = ψ(x • n)",
								By(Normalized, θDef))
							θOffN := c.Have(
								"off N, θ(n)(x) is M.zero",
								"∀n:D. ∀x:C. n ∉ N.carrier ⇒ θ(n)(x) = M.zero",
								By(Normalized, θDef))
							θOffT := c.Have(
								"off T, θ(n)(x) is M.zero",
								"∀n:D. ∀x:C. x ∉ T.carrier ⇒ θ(n)(x) = M.zero",
								By(Normalized, θDef))
							scalarsIn := module.SmulIn.Read(nModule)

							θLinear := c.Have(
								"on N, θ(n) is an R-linear map of T into M: x ↦ ψ(x • n) adds by "+
									"the distributivity of N, and moves f(r) out by the R-linearity of ψ",
								"∀n:D. n ∈ N.carrier ⇒ θ(n) ∈ hom_set(R, «algebraOverR», M)",
								Derive(func(d *Argument) {
									n := d.FixAs[D]()
									nm := d.MemberOf[on.N](n, d.Assume())
									intoM := d.Have(
										"θ(n) carries T into M",
										"∀x:C. x ∈ T.carrier ⇒ θ(n)(x) ∈ M.carrier",
										d.ForEach(func(x *Expr[C]) Action {
											return By(θOn.At(n, x), nm, ψValues, scalarsIn)
										}))
									adds := d.Have(
										"θ(n) adds: (x + y) • n = x • n + y • n",
										"∀x y:C. x ∈ T.carrier ∧ y ∈ T.carrier ⇒ θ(n)(x + y) = θ(n)(x) + θ(n)(y)",
										Derive(func(e *Argument) {
											x, y := e.FixAs[C](), e.FixAs[C]()
											xy := e.Conjuncts(
												e.Assume(),
												"x lies in T",
												"y lies in T")
											xm, ym := e.MemberOf[on.T](x, xy[0]), e.MemberOf[on.T](y, xy[1])
											sum := comm_ring.AddIn.Read(tRing).At(xm, ym)
											xn, yn := scalarsIn.At(xm, nm), scalarsIn.At(ym, nm)
											e.Show(
												"ψ adds at x • n and y • n",
												By(
													θOn.At(n, sum),
													θOn.At(n, x),
													θOn.At(n, y),
													nm,
													sum,
													xm,
													ym,
													module.SmulAddRight.Read(nModule).At(xm, ym, nm),
													ψSums.At(xn, yn),
													xn,
													yn))
										}))
									scales := d.Have(
										"θ(n) is R-linear: (f(r) * x) • n = f(r) • (x • n)",
										"∀r:A. ∀x:C. r ∈ R.carrier ∧ x ∈ T.carrier ⇒ θ(n)(f(r) * x) = r • θ(n)(x)",
										Derive(func(e *Argument) {
											r, x := e.FixAs[A](), e.FixAs[C]()
											rx := e.Conjuncts(
												e.Assume(),
												"r is a scalar of R",
												"x lies in T")
											xm := e.MemberOf[on.T](x, rx[1])
											image := e.Have(
												"f(r) lies in T",
												"f(r) ∈ T.carrier",
												By(ring_homomorphism.MapIn.Read(ringMap), rx[0]))
											fr := e.MemberOf[on.T](e.TermAs[C]("f(r)"), image)
											product := comm_ring.MulIn.Read(tRing).At(fr, xm)
											xn := scalarsIn.At(xm, nm)
											e.Show(
												"ψ moves f(r) out of x • n as r",
												By(
													θOn.At(n, product),
													θOn.At(n, x),
													nm,
													product,
													xm,
													module.SmulMul.Read(nModule).At(fr, xm, nm),
													ψScalings.At(r, xn),
													rx[0],
													xn))
										}))
									zeroOff := d.Have(
										"θ(n) is zero off T",
										"∀x:C. x ∉ T.carrier ⇒ θ(n)(x) = M.zero",
										d.ForEach(func(x *Expr[C]) Action { return By(θOffT.At(n, x)) }))
									d.Show(
										"so θ(n) lies in the coextension",
										By(gMember.At(d.TermAs[Fun[C, B]]("θ(n)")), intoM, adds, scales, zeroOff))
								}))
							θSums := c.Have(
								"θ adds: x • (u + v) = x • u + x • v on T, and off T both sides are M.zero",
								"∀u v:D. u ∈ N.carrier ∧ v ∈ N.carrier ⇒ θ(u + v) = fun_add(M.add, θ(u), θ(v))",
								Derive(func(d *Argument) {
									u, v := d.FixAs[D](), d.FixAs[D]()
									uv := d.Conjuncts(
										d.Assume(),
										"u lies in N",
										"v lies in N")
									um, vm := d.MemberOf[on.N](u, uv[0]), d.MemberOf[on.N](v, uv[1])
									d.Do(Funext(), Simp(Fwd(function_module.FunAddDef)))
									x := d.FixAs[C]("x")
									sum := group.MulIn.Read(module.AddGroupOn.Read(nModule)).At(um, vm)
									d.Cases(d.Term("x ∈ T.carrier"))
									d.When(
										"on T, ψ adds at x • u and x • v",
										func(e *Argument, xIn Fact) {
											xm := e.MemberOf[on.T](x, xIn)
											xu, xv := scalarsIn.At(xm, um), scalarsIn.At(xm, vm)
											e.Show(
												"θ(u + v)(x) is ψ(x • u) + ψ(x • v)",
												By(
													θOn.At(sum, x),
													θOn.At(u, x),
													θOn.At(v, x),
													sum,
													xm,
													module.SmulAddLeft.Read(nModule).At(xm, um, vm),
													ψSums.At(xu, xv),
													xu,
													xv))
										})
									d.Otherwise(
										"off T, M.zero is M.zero + M.zero",
										func(e *Argument, xOut Fact) {
											additive := module.AddGroupOn.Read(mModule)
											e.Show(
												"all three values are M.zero",
												By(
													Normalized,
													θOffT.At(sum, x),
													θOffT.At(u, x),
													θOffT.At(v, x),
													xOut,
													group.LeftIdentityOn.Read(additive),
													group.OneIn.Read(additive)))
										})
								}))
							θScalings := c.Have(
								"θ moves the scalars of T into the argument: x • (t • n) = (t * x) • n, T being commutative",
								Statement{
									Binders: "∀t:C. ∀n:D.",
									Hypotheses: []string{
										"t ∈ T.carrier",
										"n ∈ N.carrier",
									},
									Conclusion: "θ(t • n) = λx:C. COND(x ∈ T.carrier, θ(n)(t * x), M.zero)",
								},
								Derive(func(d *Argument) {
									t, n := d.FixAs[C](), d.FixAs[D]()
									tn := d.Conjuncts(
										d.Assume(),
										"t lies in T",
										"n lies in N")
									tm, nm := d.MemberOf[on.T](t, tn[0]), d.MemberOf[on.N](n, tn[1])
									scaled := scalarsIn.At(tm, nm)
									d.Do(Funext())
									x := d.FixAs[C]("x")
									d.Cases(d.Term("x ∈ T.carrier"))
									d.When(
										"on T, both sides are ψ at (x * t) • n",
										func(e *Argument, xIn Fact) {
											xm := e.MemberOf[on.T](x, xIn)
											product := comm_ring.MulIn.Read(tRing).At(tm, xm)
											e.Show(
												"x • (t • n) is (x * t) • n, and x * t is t * x",
												By(
													θOn.At(scaled, x),
													θOn.At(n, product),
													scaled,
													xm,
													product,
													nm,
													module.SmulMul.Read(nModule).At(xm, tm, nm),
													comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(tRing)).At(xm, tm)))
										})
									d.Otherwise(
										"off T, both sides are M.zero",
										func(e *Argument, xOut Fact) {
											e.Show(
												"θ(t • n) is zero off T",
												By(θOffT.At(scaled, x), xOut))
										})
								}))
							θZero := c.Have(
								"θ is zero off N",
								"∀n:D. n ∉ N.carrier ⇒ θ(n) = fun_zero(M.zero)",
								Derive(func(d *Argument) {
									n := d.FixAs[D]()
									nOut := d.Assume()
									d.Do(Funext(), Simp(Fwd(function_module.FunZeroDef)))
									x := d.FixAs[C]("x")
									d.Show(
										"θ(n)(x) is M.zero",
										By(θOffN.At(n, x), nOut))
								}))
							θIn := c.Have(
								"so θ is a T-linear map of N into the coextension",
								"θ ∈ «tLinear»",
								By(tMember.At(θ), θLinear, θSums, θScalings, θZero))
							evaluates := c.Have(
								"its evaluation at T.one is ψ: T.one • n = n on N, and off N both are M.zero",
								"ψ = (λn:D. θ(n)(T.one))",
								Derive(func(d *Argument) {
									d.Do(Funext())
									n := d.FixAs[D]("n")
									d.Cases(d.Term("n ∈ N.carrier"))
									d.When(
										"on N, T.one • n is n",
										func(e *Argument, nIn Fact) {
											e.Show(
												"θ(n)(T.one) is ψ(T.one • n), which is ψ(n)",
												By(Normalized, θOn.At(n, e.TermAs[C]("T.one")), nIn, oneIn, module.SmulOne.Read(nModule)))
										})
									d.Otherwise(
										"off N, ψ(n) is M.zero",
										func(e *Argument, nOut Fact) {
											e.Show(
												"θ(n)(T.one) is M.zero too",
												By(Normalized, θOffN.At(n, e.TermAs[C]("T.one")), nOut, ψZero))
										})
								}))
							c.Show(
								"so ψ is the evaluation of θ, a point of the image",
								evaluates.Rw(),
								By(set_image.FunInImage.At(evaluate, tLin, θ), θIn))
						}))
					b.Show(
						"evaluation lands in the R-linear maps and reaches each of them",
						BySets(extends, lands))
				}))

			// The rest is the definitions: spelled out, every condition of
			// an isomorphism and of a homomorphism is a fact above, and the
			// T-linear maps, read over R through f, are a module over R.
			a.Show(
				"evaluation at T.one is an isomorphism of modules over R",
				Simp(Fwd(module_homomorphism.ModuleIsomorphismDef), Fwd(module_homomorphism.ModuleHomomorphismDef)),
				By(
					RestrictScalarsModuleOn.At(R, T, f, tLinearOps),
					ringMap,
					tLinearOn,
					rLinearOn,
					lands,
					adds,
					scales,
					injective,
					onto))
		}),
})}
