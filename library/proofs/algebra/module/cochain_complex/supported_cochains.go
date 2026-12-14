// supported_cochains.go — the supported cochains of a family of modules M(n):
// the functions on the degrees that lie in M(n) at n and vanish at every other
// degree, with the operations of the modules taken degree by degree. In
// degree n they form a module that evaluation at n identifies with M(n).
// Cofaces between the modules lift to them, and with their alternating sums
// as differential the supported cochains form a cochain complex: a complex
// over one carrier type whose degrees have operations of their own.

package cochain_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// SupportedComplexDef — supported_complex(M, d) puts the value of d(n)
// at degree n + 1 and uses the zero of each module at every other degree.
var SupportedComplexDef = supportedComplexDefThm{family.Define(registry.DefEntry{
	Name:  "SupportedComplexDef",
	Key:   "prop_9438999815e0447d",
	Const: "supported_complex",
	Type:  "(num → module_ops(A, B)) → (num → B → B) → complex_ops(A, num → B)",
	Equations: []string{
		"∀M:(num → module_ops(A, B)). ∀d:(num → B → B). " +
			"    supported_complex(M, d) = " +
			"    pack_complex(λu:(num → B). λv:(num → B). λj:num. M(j).add(u(j), v(j)), " +
			"        λj:num. M(j).zero, " +
			"        λu:(num → B). λj:num. M(j).neg(u(j)), " +
			"        λc:A. λu:(num → B). λj:num. M(j).smul(c, u(j)), " +
			"        λn:num. {u:(num → B) | u(n) ∈ M(n).carrier ∧ (∀j:num. j ≠ n ⇒ u(j) = M(j).zero)}, " +
			"        λn:num. λu:(num → B). λj:num. COND(j = n + 1, d(n, u(n)), M(j).zero))",
	},
	Reading: "The degree modules may have different operations. A cochain in degree n has a single " +
		"active coordinate, and the pointwise operations give a common ambient type for the whole complex.",
})}

// SupportedCochainModule — for modules M(j), the families u with u(n) ∈ M(n)
// and u(j) the zero of M(j) at every other degree form, under the operations
// of the M(j) degree by degree, a module that evaluation at n carries
// isomorphically onto M(n); its inverse puts a vector at degree n and zeros
// elsewhere, and is linear.
var SupportedCochainModule = supportedCochainModuleThm{family.Add(registry.ProofEntry{
	Name: "SupportedCochainModule",
	Key:  "prop_41196c577d28c65b",
	Build: family.Theorem(Statement{
		Binders:    "∀R:ring_ops(A). ∀M:(num → module_ops(A, B)). ∀n:num.",
		Hypotheses: []string{"∀j:num. module_on(R, M(j))"},
		Conclusion: "module_isomorphism(R, «supported»(n), M(n), λu:(num → B). u(n)) ∧ " +
			"module_homomorphism(R, M(n), «supported»(n), «embed»(n))",
		Abbrev: Abbrev{
			{Name: "carrier", Text: "λn:num. " +
				"    {u:(num → B) | u(n) ∈ M(n).carrier ∧ (∀j:num. j ≠ n ⇒ u(j) = M(j).zero)}"},
			{Name: "add", Text: "λu:(num → B). λv:(num → B). λj:num. M(j).add(u(j), v(j))"},
			{Name: "zero", Text: "λj:num. M(j).zero"},
			{Name: "neg", Text: "λu:(num → B). λj:num. M(j).neg(u(j))"},
			{Name: "scale", Text: "λc:A. λu:(num → B). λj:num. M(j).smul(c, u(j))"},
			{Name: "supported", Text: "λn:num. mk_module(«add», «zero», «neg», «scale», «carrier»(n))"},
			{Name: "embed", Text: "λn:num. λv:B. λj:num. COND(j = n, v, M(j).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		n *Expr[Nat],
		byDegree Fact,
	) {
		target := b.Have(
			"the module at degree n",
			"module_on(R, M(n))",
			By(byDegree.At(n)))
		read := b.TermAs[Fun[Fun[Nat, B], B]]("λu:(num → B). u(n)")
		term := b.TermAs[Set[Fun[Nat, B]]]("«carrier»(n)")
		others := b.Have(
			"a supported cochain is a vector at n and zero elsewhere",
			"∀u:(num → B). u ∈ «carrier»(n) ⇒ u(n) ∈ M(n).carrier ∧ (∀j:num. j ≠ n ⇒ u(j) = M(j).zero)",
			BySets())
		zeroGroup := b.Have(
			"the zero of each degree lies in it and is its own opposite",
			"∀j:num. M(j).zero ∈ M(j).carrier ∧ M(j).neg(M(j).zero) = M(j).zero",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				mod := c.Have(
					"the module at degree j",
					"module_on(R, M(j))",
					By(byDegree.At(j)))
				add := module.AddGroupOn.Read(mod)
				laws := c.Conjuncts(
					c.Simplified(add.AsFact(), Fwd(group.GroupOn), Fwd(module_record.ModuleAdditiveGroupDef)),
					"zero is a vector",
					"addition",
					"opposites",
					"associativity",
					"left zero",
					"left inverse")
				c.Show(
					"read the identity and its inverse in the additive group",
					By(laws[0], group.InvOneOn.Read(add), module_record.ModuleAdditiveGroupDef))
			}))
		addLaws := b.Have(
			"addition keeps the vectors of each degree and adds two zeros to zero",
			"∀j:num. "+
				"    M(j).add(M(j).zero, M(j).zero) = M(j).zero ∧ "+
				"    (∀u v:B. u ∈ M(j).carrier ∧ v ∈ M(j).carrier ⇒ M(j).add(u, v) ∈ M(j).carrier)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				mod := c.Have(
					"the module at degree j",
					"module_on(R, M(j))",
					By(byDegree.At(j)))
				laws := c.Conjuncts(
					c.Simplified(
						module.AddGroupOn.Read(mod).AsFact(),
						Fwd(group.GroupOn),
						Fwd(module_record.ModuleAdditiveGroupDef)),
					"zero",
					"sum closure",
					"opposites",
					"associativity",
					"left zero",
					"left inverse")
				c.Show(
					"the two addition laws come from the additive group",
					By(laws[0], laws[1], laws[4].At(c.TermAs[B]("M(j).zero"))))
			}))
		negLaws := b.Have(
			"the opposite of a vector of degree n is one",
			"∀u:B. u ∈ M(n).carrier ⇒ M(n).neg(u) ∈ M(n).carrier",
			By(b.Simplified(
				module.AddGroupOn.Read(target).AsFact(),
				Fwd(group.GroupOn),
				Fwd(module_record.ModuleAdditiveGroupDef))))
		scaleLaws := b.Have(
			"scalar multiples keep the vectors of each degree and the zero",
			Statement{
				Binders: "∀j:num. ∀c:A.",
				Hypotheses: []string{
					"c ∈ R.carrier",
				},
				Conclusion: "M(j).smul(c, M(j).zero) = M(j).zero ∧ " +
					"(∀u:B. u ∈ M(j).carrier ⇒ M(j).smul(c, u) ∈ M(j).carrier)",
			},
			Derive(func(c *Argument) {
				j, x := c.FixAs[Nat]("j"), c.FixAs[A]("c")
				r := c.Assume()
				mod := c.Have(
					"the module at degree j",
					"module_on(R, M(j))",
					By(byDegree.At(j)))
				c.Show(
					"the module laws at degree j",
					By(r, module.SmulZero.Read(mod).AsFact().At(x), module.SmulIn.Read(mod)))
			}))
		oneToOne := b.Have(
			"a supported cochain is determined by its value at n",
			"injective_on(«carrier»(n), λu:(num → B). u(n))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(c *Argument) {
				u, v := c.FixAs[Fun[Nat, B]]("u"), c.FixAs[Fun[Nat, B]]("v")
				in := c.Assume()
				c.Do(Funext())
				c.FixAs[Nat]("j")
				c.Show(
					"the values at n agree and all others vanish",
					By(Normalized, in, others.At(u), others.At(v)))
			}))
		embed := b.Have(
			"a vector of degree n put at n is a supported cochain with that value",
			"∀v:B. v ∈ M(n).carrier ⇒ «embed»(n, v) ∈ «carrier»(n) ∧ «embed»(n, v, n) = v",
			Derive(func(c *Argument) {
				c.FixAs[B]("v")
				in := c.Assume()
				c.Show(
					"the family is zero off n and the vector at n",
					BySets(Normalized, in))
			}))
		onto := b.Have(
			"the values at n of the supported cochains are the vectors of degree n",
			"image(λu:(num → B). u(n), «carrier»(n)) = M(n).carrier",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(c *Argument) {
				v := c.FixAs[B]("v")
				c.Iff()
				c.Forward(
					"a value is a vector",
					func(d *Argument, in Fact) {
						u, rep := d.ObtainAs[Fun[Nat, B]](
							"a supported cochain with that value",
							"∃u:(num → B). v = u(n) ∧ u ∈ «carrier»(n)",
							By(in, set_basic.InImage.At(read, term, v)))
						d.Show(
							"its value at n is a vector of degree n",
							By(rep, others.At(u)))
					})
				c.Backward(
					"a vector is the value of the cochain that puts it at n",
					func(d *Argument, in Fact) {
						d.Show(
							"the vector put at n",
							By(in, embed.At(v), set_image.FunInImage.At(read, term, d.TermAs[Fun[Nat, B]]("«embed»(n, v)"))))
					})
			}))
		zero := b.Have(
			"the zero family is supported with value zero",
			"«zero» ∈ «carrier»(n) ∧ «zero»(n) = M(n).zero",
			BySets(Normalized, zeroGroup.At(n)))
		sum := b.Have(
			"a sum of supported cochains is one, with the sum of the values",
			Statement{
				Binders: "∀u v:(num → B).",
				Hypotheses: []string{
					"u ∈ «carrier»(n)",
					"v ∈ «carrier»(n)",
				},
				Conclusion: "«add»(u, v) ∈ «carrier»(n) ∧ «add»(u, v, n) = M(n).add(u(n), v(n))",
			},
			Derive(func(c *Argument) {
				u, v := c.FixAs[Fun[Nat, B]]("u"), c.FixAs[Fun[Nat, B]]("v")
				in := c.Assume()
				out := c.Have(
					"off n both summands vanish",
					"∀j:num. j ≠ n ⇒ «add»(u, v, j) = M(j).zero",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"two zeros add to zero",
							By(Normalized, in, d.Assume(), others.At(u), others.At(v), addLaws.At(j)))
					}))
				c.Show(
					"only the values at n are added",
					BySets(in, others.At(u), others.At(v), addLaws.At(n), out))
			}))
		negative := b.Have(
			"the opposite of a supported cochain is one, with the opposite value",
			"∀u:(num → B). u ∈ «carrier»(n) ⇒ «neg»(u) ∈ «carrier»(n) ∧ «neg»(u, n) = M(n).neg(u(n))",
			Derive(func(c *Argument) {
				u := c.FixAs[Fun[Nat, B]]("u")
				in := c.Assume()
				out := c.Have(
					"off n the opposite of zero is zero",
					"∀j:num. j ≠ n ⇒ «neg»(u, j) = M(j).zero",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"the opposite of the zero",
							By(Normalized, in, d.Assume(), others.At(u), zeroGroup.At(j)))
					}))
				c.Show(
					"only the value at n is negated",
					BySets(in, negLaws, out))
			}))
		scale := b.Have(
			"a scalar multiple of a supported cochain is one, with the multiple of the value",
			Statement{
				Binders: "∀c:A. ∀u:(num → B).",
				Hypotheses: []string{
					"c ∈ R.carrier",
					"u ∈ «carrier»(n)",
				},
				Conclusion: "«scale»(c, u) ∈ «carrier»(n) ∧ «scale»(c, u, n) = M(n).smul(c, u(n))",
			},
			Derive(func(c *Argument) {
				x, u := c.FixAs[A]("c"), c.FixAs[Fun[Nat, B]]("u")
				in := c.Assume()
				out := c.Have(
					"off n a multiple of zero is zero",
					"∀j:num. j ≠ n ⇒ «scale»(c, u, j) = M(j).zero",
					Derive(func(d *Argument) {
						j := d.FixAs[Nat]("j")
						d.Show(
							"a multiple of the zero",
							By(Normalized, in, d.Assume(), others.At(u), scaleLaws.At(j, x)))
					}))
				c.Show(
					"only the value at n is scaled",
					BySets(in, others.At(u), scaleLaws.At(n, x), out))
			}))
		source := b.TermAs[ModuleOps[A, Fun[Nat, B]]]("«supported»(n)")
		iso := b.Have(
			"evaluation at n is an isomorphism",
			"module_isomorphism(R, «supported»(n), M(n), λu:(num → B). u(n))",
			By(
				target,
				oneToOne,
				onto,
				others,
				zero,
				sum,
				negative,
				scale,
				module_homomorphism.TransportedModuleIsomorphism.At(R, source, M.Apply(n), read)))
		inverse := b.TermAs[Fun[B, Fun[Nat, B]]]("inverse_on(«carrier»(n), λu:(num → B). u(n))")
		carrier := b.Have(
			"the carrier of the supported module",
			"«supported»(n).carrier = «carrier»(n)",
			Simp(Fwd(module_record.ModCarrierDef)),
			Basic())
		inverseLinear := b.Have(
			"the inverse of evaluation is linear",
			"module_homomorphism(R, M(n), «supported»(n), inverse_on(«carrier»(n), λu:(num → B). u(n)))",
			By(
				iso,
				carrier,
				module_homomorphism.IsomorphismInverse.At(R, source, M.Apply(n), read),
				module_homomorphism.ModuleIsomorphismDef.At(R, M.Apply(n), source, inverse)))
		agrees := b.Have(
			"putting a vector at n is the inverse of evaluation",
			"∀v:B. v ∈ M(n).carrier ⇒ «embed»(n, v) = inverse_on(«carrier»(n), λu:(num → B). u(n), v)",
			Derive(func(c *Argument) {
				c.FixAs[B]("v")
				in := c.Assume()
				c.Show(
					"evaluation is one-to-one on the supported cochains",
					By(
						in,
						embed,
						oneToOne,
						functions.InverseOnLeft.At(term, read, c.TermAs[Fun[Nat, B]]("«embed»(n, v)"))))
			}))
		b.Show(
			"evaluation is an isomorphism and putting at n is linear",
			By(
				iso,
				inverseLinear,
				agrees,
				module_homomorphism.HomCongruence.At(
					R, M.Apply(n), source, inverse, b.TermAs[Fun[B, Fun[Nat, B]]]("«embed»(n)"))))
	}),
})}

// SupportedCofaces — linear cofaces δ(n, i) from M(n) to M(n + 1) lift to the
// supported cochains, a cochain u going to δ(n, i, u(n)) put at degree n + 1.
// The supported cochains of each degree form a module, the lifts are linear,
// and when d(n) is the alternating sum of the δ(n, i) the differential of the
// supported complex — d(n, u(n)) put at degree n + 1 — is the alternating sum
// of the lifts: the data AlternatingCofaceComplex and CofaceCochainMap read.
var SupportedCofaces = supportedCofacesThm{family.Add(registry.ProofEntry{
	Name: "SupportedCofaces",
	Key:  "prop_1309320086eb4d7a",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:(num → module_ops(A, B)). " +
			"∀δ:(num → num → B → B). " +
			"∀d:(num → B → B).",
		Hypotheses: []string{
			"∀n i:num. i ≤ n + 1 ⇒ module_homomorphism(R, M(n), M(n + 1), δ(n, i))",
			"∀n:num. ∀x:B. " +
				"    x ∈ M(n).carrier ⇒ " +
				"    d(n, x) = " +
				"    module_sum(M(n + 1).add, " +
				"        M(n + 1).zero, " +
				"        0 .. n + 1, " +
				"        λi:num. M(n + 1).smul(alternating_sign(i), δ(n, i, x)))",
		},
		Conclusion: "(∀n:num. module_on(R, complex_module(supported_complex(M, d), n))) ∧ " +
			"(∀n i:num. " +
			"    i ≤ n + 1 ⇒ " +
			"    module_homomorphism(R, " +
			"        complex_module(supported_complex(M, d), n), " +
			"        complex_module(supported_complex(M, d), n + 1), " +
			"        «lift»(n, i))) ∧ " +
			"(∀n:num. ∀u:(num → B). " +
			"    u ∈ supported_complex(M, d).terms(n) ⇒ " +
			"    supported_complex(M, d).d(n, u) = " +
			"    module_sum(supported_complex(M, d).add, " +
			"        supported_complex(M, d).zero, " +
			"        0 .. n + 1, " +
			"        λi:num. supported_complex(M, d).smul(alternating_sign(i), «lift»(n, i, u))))",
		Abbrev: Abbrev{
			{Name: "carrier", Text: "λn:num. " +
				"    {u:(num → B) | u(n) ∈ M(n).carrier ∧ (∀j:num. j ≠ n ⇒ u(j) = M(j).zero)}"},
			{Name: "add", Text: "λu:(num → B). λv:(num → B). λj:num. M(j).add(u(j), v(j))"},
			{Name: "zero", Text: "λj:num. M(j).zero"},
			{Name: "neg", Text: "λu:(num → B). λj:num. M(j).neg(u(j))"},
			{Name: "scale", Text: "λc:A. λu:(num → B). λj:num. M(j).smul(c, u(j))"},
			{Name: "supported", Text: "λn:num. mk_module(«add», «zero», «neg», «scale», «carrier»(n))"},
			{Name: "embed", Text: "λn:num. λv:B. λj:num. COND(j = n, v, M(j).zero)"},
			{Name: "lift", Text: "λn:num. λi:num. λu:(num → B). «embed»(n + 1, δ(n, i, u(n)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		d *Arrow2[Nat, B, B],
		cofaces, differential Fact,
	) {
		zero := b.TermAs[Nat]("0")
		modules := b.Have(
			"every M(n) is a module",
			"∀n:num. module_on(R, M(n))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				first := c.Have(
					"the first coface is admissible",
					"0 ≤ n + 1",
					ByArith())
				c.Show(
					"the source of the first coface",
					By(first, cofaces.At(n, zero), module_homomorphism.HomSource))
			}))
		ops := b.Have(
			"in each degree the complex is the module of supported cochains",
			"∀n:num. "+
				"    complex_module(supported_complex(M, d), n) = «supported»(n) ∧ "+
				"    supported_complex(M, d).add = «add» ∧ "+
				"    supported_complex(M, d).zero = «zero» ∧ "+
				"    supported_complex(M, d).smul = «scale»",
			Simp(
				Fwd(SupportedComplexDef),
				Fwd(chain_complex.ComplexModuleDef),
				Fwd(chain_complex.ComplexAddDef),
				Fwd(chain_complex.ComplexZeroDef),
				Fwd(chain_complex.ComplexNegDef),
				Fwd(chain_complex.ComplexSmulDef),
				Fwd(chain_complex.ComplexTermsDef)),
			Basic())
		supported := b.Have(
			"evaluation at each degree is an isomorphism, and putting at it is linear",
			"∀n:num. "+
				"    module_isomorphism(R, «supported»(n), M(n), λu:(num → B). u(n)) ∧ "+
				"    module_homomorphism(R, M(n), «supported»(n), «embed»(n))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the supported cochains of degree n",
					By(modules, At(SupportedCochainModule, R, M, n)))
			}))
		terms := b.Have(
			"each degree of the complex is a module",
			"∀n:num. module_on(R, complex_module(supported_complex(M, d), n))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the target of putting at degree n",
					By(ops.At(n), supported.At(n), module_homomorphism.HomTarget))
			}))
		lifts := b.Have(
			"the lifted cofaces are linear",
			Statement{
				Binders: "∀n i:num.",
				Hypotheses: []string{
					"i ≤ n + 1",
				},
				Conclusion: "module_homomorphism(R, " +
					"    complex_module(supported_complex(M, d), n), " +
					"    complex_module(supported_complex(M, d), n + 1), " +
					"    «lift»(n, i))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				bound := c.Assume()
				next := c.TermAs[Nat]("n + 1")
				S, S1 := c.TermAs[ModuleOps[A, Fun[Nat, B]]]("«supported»(n)"),
					c.TermAs[ModuleOps[A, Fun[Nat, B]]]("«supported»(n + 1)")
				read := c.TermAs[Fun[Fun[Nat, B], B]]("λu:(num → B). u(n)")
				face := c.TermAs[Fun[B, B]]("δ(n, i)")
				evaluation := c.Have(
					"evaluation at n is linear",
					"module_homomorphism(R, «supported»(n), M(n), λu:(num → B). u(n))",
					By(supported.At(n), module_homomorphism.ModuleIsomorphismDef.At(R, S, M.Apply(n), read)))
				inner := c.Have(
					"evaluate, then apply the coface",
					"module_homomorphism(R, «supported»(n), M(n + 1), δ(n, i) ∘ (λu:(num → B). u(n)))",
					By(
						evaluation,
						bound,
						cofaces.At(n, i),
						module_homomorphism.HomCompose.At(R, S, M.Apply(n), M.Apply(next), read, face)))
				whole := c.Have(
					"then put the value at n + 1",
					"module_homomorphism(R, "+
						"    «supported»(n), "+
						"    «supported»(n + 1), "+
						"    «embed»(n + 1) ∘ (δ(n, i) ∘ (λu:(num → B). u(n))))",
					By(
						inner,
						supported.At(next),
						module_homomorphism.HomCompose.At(
							R, S, M.Apply(next), S1, c.TermAs[Fun[Fun[Nat, B], B]]("δ(n, i) ∘ (λu:(num → B). u(n))"),
							c.TermAs[Fun[B, Fun[Nat, B]]]("«embed»(n + 1)"))))
				c.Show(
					"the composite is the lifted coface",
					By(ops.At(n), ops.At(next), c.Simplified(whole, Fwd(functions.ComposeApply))))
			}))
		ring := b.Have(
			"the scalars form a commutative ring",
			"comm_ring_on(R)",
			By(modules.At(zero), module.RingOn))
		sums := b.Have(
			"the differential is the alternating sum of the lifted cofaces",
			Statement{
				Binders: "∀n:num. ∀u:(num → B).",
				Hypotheses: []string{
					"u ∈ supported_complex(M, d).terms(n)",
				},
				Conclusion: "supported_complex(M, d).d(n, u) = " +
					"module_sum(supported_complex(M, d).add, " +
					"    supported_complex(M, d).zero, " +
					"    0 .. n + 1, " +
					"    λi:num. supported_complex(M, d).smul(alternating_sign(i), «lift»(n, i, u)))",
			},
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.FixAs[Fun[Nat, B]]("u")
				in := c.Assume()
				next := c.TermAs[Nat]("n + 1")
				value := c.Have(
					"the value at n is a vector of degree n",
					"u(n) ∈ M(n).carrier",
					BySets(c.Simplified(in, Fwd(SupportedComplexDef), Fwd(chain_complex.ComplexTermsDef))))
				faces := c.Have(
					"its cofaces are vectors of degree n + 1",
					"∀i:num. i ∈ 0 .. n + 1 ⇒ δ(n, i, u(n)) ∈ M(n + 1).carrier",
					Simp(Fwd(num_segment.MembershipFromZero)),
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						e.Show(
							"a coface carries vectors to vectors",
							By(e.Assume(), value, cofaces.At(n, i), module_homomorphism.HomIn))
					}))
				c.Show(
					"put the alternating sum at n + 1 term by term",
					CalcEq(
						Leg(
							c.TermAs[Fun[Nat, B]]("«embed»(n + 1, d(n, u(n)))"),
							"the differential puts d(n, u(n)) at n + 1",
							Simp(Fwd(SupportedComplexDef), Fwd(chain_complex.ComplexDifferentialDef)),
							Basic()),
						Leg(
							c.TermAs[Fun[Nat, B]]("«embed»(n + 1, "+
								"    module_sum(M(n + 1).add, "+
								"        M(n + 1).zero, "+
								"        0 .. n + 1, "+
								"        λi:num. M(n + 1).smul(alternating_sign(i), δ(n, i, u(n)))))"),
							"d(n) is the alternating sum of the cofaces",
							By(value, differential.At(n, c.TermAs[B]("u(n)")))),
						Leg(
							c.TermAs[Fun[Nat, B]]("module_sum(«supported»(n + 1).add, "+
								"    «supported»(n + 1).zero, "+
								"    0 .. n + 1, "+
								"    λi:num. «supported»(n + 1).smul(alternating_sign(i), «embed»(n + 1, δ(n, i, u(n)))))"),
							"putting at n + 1 is linear",
							By(
								supported.At(next),
								faces,
								comm_ring.AlternatingSignIn.Read(ring),
								num_segment.Finite.At(zero, next),
								module_homomorphism.HomCombination.At(
									R, M.Apply(next), c.TermAs[ModuleOps[A, Fun[Nat, B]]]("«supported»(n + 1)"),
									c.TermAs[Fun[B, Fun[Nat, B]]]("«embed»(n + 1)"), c.TermAs[Set[Nat]]("0 .. n + 1"),
									c.TermAs[Fun[Nat, A]]("λi:num. alternating_sign(i)"),
									c.TermAs[Fun[Nat, B]]("λi:num. δ(n, i, u(n))")))),
						FinalLeg(
							"the supported module carries the operations of the complex",
							Simp(Fwd(module_record.ModAddDef), Fwd(module_record.ModZeroDef), Fwd(module_record.ModSmulDef)),
							By(ops.At(next))),
					))
			}))
		b.Show(
			"the three facts",
			By(terms, lifts, sums))
	}),
})}

// SupportedCofaceComplex — linear cofaces δ(n, i) from M(n) to M(n + 1)
// satisfying the cosimplicial identities, with d(n) their alternating sum,
// make the supported cochains a cochain complex under the differential that
// puts d(n, u(n)) at degree n + 1: a family of modules with operations of
// their own in each degree, carried on one type.
var SupportedCofaceComplex = supportedCofaceComplexThm{family.Add(registry.ProofEntry{
	Name: "SupportedCofaceComplex",
	Key:  "prop_62c2b927c57935d1",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:(num → module_ops(A, B)). " +
			"∀δ:(num → num → B → B). " +
			"∀d:(num → B → B).",
		Hypotheses: []string{
			"∀n i:num. i ≤ n + 1 ⇒ module_homomorphism(R, M(n), M(n + 1), δ(n, i))",
			"∀n i j:num. ∀x:B. " +
				"    x ∈ M(n).carrier ∧ i < j ∧ j ≤ n + 2 ⇒ δ(n + 1, j, δ(n, i, x)) = δ(n + 1, i, δ(n, j - 1, x))",
			"∀n:num. ∀x:B. " +
				"    x ∈ M(n).carrier ⇒ " +
				"    d(n, x) = " +
				"    module_sum(M(n + 1).add, " +
				"        M(n + 1).zero, " +
				"        0 .. n + 1, " +
				"        λi:num. M(n + 1).smul(alternating_sign(i), δ(n, i, x)))",
		},
		Conclusion: "cochain_complex(R, supported_complex(M, d))",
		Abbrev: Abbrev{
			{Name: "embed", Text: "λn:num. λv:B. λj:num. COND(j = n, v, M(j).zero)"},
			{Name: "lift", Text: "λn:num. λi:num. λu:(num → B). «embed»(n + 1, δ(n, i, u(n)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		d *Arrow2[Nat, B, B],
		cofaces, identities, differential Fact,
	) {
		lifted := b.Conjuncts(
			GroupPremises(cofaces, differential, At(SupportedCofaces, R, M, δ, d)),
			"each degree is a module",
			"the lifted cofaces are linear",
			"the differential is their alternating sum")
		liftedIdentities := b.Have(
			"the lifted cofaces satisfy the cosimplicial identities",
			Statement{
				Binders: "∀n i j:num. ∀u:(num → B).",
				Hypotheses: []string{
					"u ∈ supported_complex(M, d).terms(n)",
					"i < j",
					"j ≤ n + 2",
				},
				Conclusion: "«lift»(n + 1, j, «lift»(n, i, u)) = «lift»(n + 1, i, «lift»(n, j - 1, u))",
			},
			Derive(func(c *Argument) {
				n, i, j := c.FixAs[Nat]("n"), c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
				c.FixAs[Fun[Nat, B]]("u")
				given := c.Assume()
				value := c.Have(
					"the value at n is a vector of degree n",
					"u(n) ∈ M(n).carrier",
					BySets(c.Simplified(given, Fwd(SupportedComplexDef), Fwd(chain_complex.ComplexTermsDef))))
				c.Show(
					"both sides put the two composites of the identity at n + 2",
					By(given, value, identities.At(n, i, j, c.TermAs[B]("u(n)"))))
			}))
		b.Show(
			"an alternating coface complex",
			By(
				lifted[0],
				lifted[1],
				liftedIdentities,
				lifted[2],
				AlternatingCofaceComplex.At(
					R,
					b.TermAs[ComplexOps[A, Fun[Nat, B]]]("supported_complex(M, d)"),
					b.TermAs[Fun3[Nat, Nat, Fun[Nat, B], Fun[Nat, B]]]("«lift»"))))
	}),
})}

// SupportedCofaceCochainMap — linear maps φ(n) from M(n) to N(n) commuting with
// the cofaces, φ(n + 1) ∘ δ(n, i) = ε(n, i) ∘ φ(n), induce a cochain map between
// the supported complexes of the two coface families: the map Φ applying φ(m)
// at every degree m. The complexes are named Q and Q', so that a complex defined
// as a supported complex is cited by its own name.
var SupportedCofaceCochainMap = supportedCofaceCochainMapThm{family.Add(registry.ProofEntry{
	Name: "SupportedCofaceCochainMap",
	Key:  "prop_9afdc8aabfe14ce8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(A). " +
			"∀M:(num → module_ops(A, B)). " +
			"∀N:(num → module_ops(A, C)). " +
			"∀δ:(num → num → B → B). " +
			"∀ε:(num → num → C → C). " +
			"∀d:(num → B → B). " +
			"∀e:(num → C → C). " +
			"∀φ:(num → B → C). " +
			"∀Φ:((num → B) → num → C). " +
			"∀Q:complex_ops(A, num → B). " +
			"∀Q':complex_ops(A, num → C).",
		Hypotheses: []string{
			"Q = supported_complex(M, d)",
			"Q' = supported_complex(N, e)",
			"∀n i:num. i ≤ n + 1 ⇒ module_homomorphism(R, M(n), M(n + 1), δ(n, i))",
			"∀n i:num. i ≤ n + 1 ⇒ module_homomorphism(R, N(n), N(n + 1), ε(n, i))",
			"∀n:num. module_homomorphism(R, M(n), N(n), φ(n))",
			"∀u:(num → B). ∀m:num. Φ(u, m) = φ(m, u(m))",
			"∀n i:num. ∀x:B. x ∈ M(n).carrier ∧ i ≤ n + 1 ⇒ φ(n + 1, δ(n, i, x)) = ε(n, i, φ(n, x))",
			"∀n:num. ∀x:B. " +
				"    x ∈ M(n).carrier ⇒ " +
				"    d(n, x) = " +
				"    module_sum(M(n + 1).add, " +
				"        M(n + 1).zero, " +
				"        0 .. n + 1, " +
				"        λi:num. M(n + 1).smul(alternating_sign(i), δ(n, i, x)))",
			"∀n:num. ∀y:C. " +
				"    y ∈ N(n).carrier ⇒ " +
				"    e(n, y) = " +
				"    module_sum(N(n + 1).add, " +
				"        N(n + 1).zero, " +
				"        0 .. n + 1, " +
				"        λi:num. N(n + 1).smul(alternating_sign(i), ε(n, i, y)))",
		},
		Conclusion: "cochain_map(R, Q, Q', λn:num. Φ)",
		Abbrev: Abbrev{
			{Name: "sourceCarrier", Text: "λn:num. " +
				"    {u:(num → B) | u(n) ∈ M(n).carrier ∧ (∀j:num. j ≠ n ⇒ u(j) = M(j).zero)}"},
			{Name: "sourceEmbed", Text: "λn:num. λx:B. λj:num. COND(j = n, x, M(j).zero)"},
			{Name: "sourceSupported", Text: "λn:num. " +
				"    mk_module(λu:(num → B). λv:(num → B). λj:num. M(j).add(u(j), v(j)), " +
				"        λj:num. M(j).zero, " +
				"        λu:(num → B). λj:num. M(j).neg(u(j)), " +
				"        λc:A. λu:(num → B). λj:num. M(j).smul(c, u(j)), " +
				"        «sourceCarrier»(n))"},
			{Name: "sourceLift", Text: "λn:num. λi:num. λu:(num → B). «sourceEmbed»(n + 1, δ(n, i, u(n)))"},
			{Name: "targetCarrier", Text: "λn:num. " +
				"    {v:(num → C) | v(n) ∈ N(n).carrier ∧ (∀j:num. j ≠ n ⇒ v(j) = N(j).zero)}"},
			{Name: "targetEmbed", Text: "λn:num. λy:C. λj:num. COND(j = n, y, N(j).zero)"},
			{Name: "targetSupported", Text: "λn:num. " +
				"    mk_module(λu:(num → C). λv:(num → C). λj:num. N(j).add(u(j), v(j)), " +
				"        λj:num. N(j).zero, " +
				"        λu:(num → C). λj:num. N(j).neg(u(j)), " +
				"        λc:A. λu:(num → C). λj:num. N(j).smul(c, u(j)), " +
				"        «targetCarrier»(n))"},
			{Name: "targetLift", Text: "λn:num. λi:num. λv:(num → C). «targetEmbed»(n + 1, ε(n, i, v(n)))"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[A]],
		M *Arrow[Nat, ModuleOps[A, B]],
		N *Arrow[Nat, ModuleOps[A, C]],
		δ *Expr[Fun3[Nat, Nat, B, B]],
		ε *Expr[Fun3[Nat, Nat, C, C]],
		d *Arrow2[Nat, B, B],
		e *Arrow2[Nat, C, C],
		φ *Arrow2[Nat, B, C],
		Φ *Arrow2[Fun[Nat, B], Nat, C],
		Q *Expr[ComplexOps[A, Fun[Nat, B]]],
		QPrime *Expr[ComplexOps[A, Fun[Nat, C]]],
		sourceIs, targetIs, cofaces, targetCofaces, maps, reads, squares, differential, targetDifferential Fact,
	) {
		source := b.Conjuncts(
			GroupPremises(cofaces, differential, At(SupportedCofaces, R, M, δ, d)),
			"each degree of the source is a module",
			"the lifted source cofaces are linear",
			"the source differential is their alternating sum")
		target := b.Conjuncts(
			GroupPremises(targetCofaces, targetDifferential, At(SupportedCofaces, R, N, ε, e)),
			"each degree of the target is a module",
			"the lifted target cofaces are linear",
			"the target differential is their alternating sum")
		modules := b.Have(
			"every M(n) and every N(n) is a module",
			"∀n:num. module_on(R, M(n)) ∧ module_on(R, N(n))",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				c.Show(
					"the source and target of φ(n)",
					By(maps.At(n), module_homomorphism.HomSource, module_homomorphism.HomTarget))
			}))
		zeros := b.Have(
			"φ(m) carries the zero of M(m) to the zero of N(m)",
			"∀m:num. φ(m, M(m).zero) = N(m).zero",
			Derive(func(c *Argument) {
				m := c.FixAs[Nat]("m")
				c.Show(
					"a linear map keeps zero",
					By(maps.At(m), module_homomorphism.HomZero))
			}))
		linear := b.Have(
			"Φ is linear in every degree",
			"∀n:num. "+
				"    module_homomorphism(R, "+
				"        complex_module(supported_complex(M, d), n), "+
				"        complex_module(supported_complex(N, e), n), "+
				"        Φ)",
			Derive(func(c *Argument) {
				n := c.FixAs[Nat]("n")
				S := c.TermAs[ModuleOps[A, Fun[Nat, B]]]("«sourceSupported»(n)")
				T := c.TermAs[ModuleOps[A, Fun[Nat, C]]]("«targetSupported»(n)")
				read := c.TermAs[Fun[Fun[Nat, B], B]]("λu:(num → B). u(n)")
				ops := c.Have(
					"the degrees of the two complexes are the modules of supported cochains",
					"complex_module(supported_complex(M, d), n) = «sourceSupported»(n) ∧ "+
						"complex_module(supported_complex(N, e), n) = «targetSupported»(n)",
					Simp(
						Fwd(SupportedComplexDef),
						Fwd(chain_complex.ComplexModuleDef),
						Fwd(chain_complex.ComplexAddDef),
						Fwd(chain_complex.ComplexZeroDef),
						Fwd(chain_complex.ComplexNegDef),
						Fwd(chain_complex.ComplexSmulDef),
						Fwd(chain_complex.ComplexTermsDef)),
					Basic())
				evaluation := c.Have(
					"evaluation at n is linear on the source",
					"module_homomorphism(R, «sourceSupported»(n), M(n), λu:(num → B). u(n))",
					By(
						modules,
						At(SupportedCochainModule, R, M, n),
						module_homomorphism.ModuleIsomorphismDef.At(R, S, M.Apply(n), read)))
				embedding := c.Have(
					"putting at n is linear on the target",
					"module_homomorphism(R, N(n), «targetSupported»(n), «targetEmbed»(n))",
					By(modules, At(SupportedCochainModule, R, N, n)))
				inner := c.Have(
					"evaluate, then apply φ(n)",
					"module_homomorphism(R, «sourceSupported»(n), N(n), φ(n) ∘ (λu:(num → B). u(n)))",
					By(
						evaluation,
						maps.At(n),
						module_homomorphism.HomCompose.At(R, S, M.Apply(n), N.Apply(n), read, c.TermAs[Fun[B, C]]("φ(n)"))))
				composite := c.Have(
					"then put the value at n",
					"module_homomorphism(R, "+
						"    «sourceSupported»(n), "+
						"    «targetSupported»(n), "+
						"    «targetEmbed»(n) ∘ (φ(n) ∘ (λu:(num → B). u(n))))",
					By(
						inner,
						embedding,
						module_homomorphism.HomCompose.At(
							R, S, N.Apply(n), T, c.TermAs[Fun[Fun[Nat, B], C]]("φ(n) ∘ (λu:(num → B). u(n))"),
							c.TermAs[Fun[C, Fun[Nat, C]]]("«targetEmbed»(n)"))))
				agrees := c.Have(
					"on a supported cochain Φ puts φ(n, u(n)) at n",
					"∀u:(num → B). u ∈ «sourceSupported»(n).carrier ⇒ Φ(u) = «targetEmbed»(n, φ(n, u(n)))",
					Derive(func(f *Argument) {
						u := f.FixAs[Fun[Nat, B]]("u")
						in := f.Assume()
						support := f.Have(
							"u vanishes off n",
							"∀j:num. j ≠ n ⇒ u(j) = M(j).zero",
							BySets(in))
						f.Do(Funext())
						m := f.FixAs[Nat]("m")
						f.Show(
							"φ(m) of a zero is zero",
							By(Normalized, support, reads.At(u, m), zeros.At(m)))
					}))
				c.Show(
					"Φ agrees with the composite on the supported cochains",
					By(
						ops,
						c.Simplified(composite, Fwd(functions.ComposeApply)),
						agrees,
						module_homomorphism.HomCongruence.At(
							R, S, T, c.TermAs[Fun[Fun[Nat, B], Fun[Nat, C]]]("λu:(num → B). «targetEmbed»(n, φ(n, u(n)))"),
							c.TermAs[Fun[Fun[Nat, B], Fun[Nat, C]]]("Φ"))))
			}))
		commute := b.Have(
			"Φ commutes with every lifted coface",
			Statement{
				Binders: "∀n i:num. ∀u:(num → B).",
				Hypotheses: []string{
					"u ∈ supported_complex(M, d).terms(n)",
					"i ≤ n + 1",
				},
				Conclusion: "Φ(«sourceLift»(n, i, u)) = «targetLift»(n, i, Φ(u))",
			},
			Derive(func(c *Argument) {
				n, i := c.FixAs[Nat]("n"), c.FixAs[Nat]("i")
				u := c.FixAs[Fun[Nat, B]]("u")
				given := c.Assume()
				value := c.Have(
					"the value at n is a vector of degree n",
					"u(n) ∈ M(n).carrier",
					BySets(c.Simplified(given, Fwd(SupportedComplexDef), Fwd(chain_complex.ComplexTermsDef))))
				square := c.Have(
					"φ commutes with the coface at u(n)",
					"φ(n + 1, δ(n, i, u(n))) = ε(n, i, φ(n, u(n)))",
					By(given, value, squares.At(n, i, c.TermAs[B]("u(n)"))))
				c.Do(Funext())
				m := c.FixAs[Nat]("m")
				lifted := c.TermAs[Fun[Nat, B]]("«sourceLift»(n, i, u)")
				c.Show(
					"at n + 1 the square, elsewhere φ of a zero",
					By(square, reads.At(lifted, m), reads.At(u, n), zeros.At(m)))
			}))
		b.Show(
			"a map of alternating coface complexes commuting with the cofaces",
			sourceIs.Rw(),
			targetIs.Rw(),
			By(
				source[1],
				linear,
				commute,
				source[2],
				target[2],
				CofaceCochainMap.At(
					R,
					b.TermAs[ComplexOps[A, Fun[Nat, B]]]("supported_complex(M, d)"),
					b.TermAs[ComplexOps[A, Fun[Nat, C]]]("supported_complex(N, e)"),
					b.TermAs[Fun3[Nat, Nat, Fun[Nat, B], Fun[Nat, B]]]("«sourceLift»"),
					b.TermAs[Fun3[Nat, Nat, Fun[Nat, C], Fun[Nat, C]]]("«targetLift»"),
					b.TermAs[Fun2[Nat, Fun[Nat, B], Fun[Nat, C]]]("λn:num. Φ"))))
	}),
})}
