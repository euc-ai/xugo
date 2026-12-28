// transfer.go — the transfer of a probe along a map read off its definition.
//
// An assignment of the transfer of a probe split into an assignment of each of the two probes it
// reads, and the sum and the opposite of assignments read part by part.
//
// The context of the transfer of a probe is a context: it embeds in the product of the two probes'
// contexts.
//
// A map of the assignments of the transfer of a probe that acts on the two parts by maps of the two
// probes carries their restrictions to one of the transfer's body.
//
// The transfer of a probe under a homomorphism is a probe.

package probe_lattice

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/truncation_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeTransferData — the transfer of B under α with the upper bound F, read off its definition: its
// variables are the port, then B's variables with the witness first, then F's seeds, each with its
// alphabet, sector and group; its legs are B's followed by F's at their sites; and its body at an
// assignment is B's body at the letters of B's variables beside F's body at the port less the
// witness's image and at the letters of F's seeds.
var ProbeTransferData = probeTransferDataThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferData",
	Key:  "prop_7f4b5816b138ab59",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀α:(num → num). ∀B F:cone_probe(A).",
		Conclusion: "«transfer».context.arity = B.context.arity + F.context.arity ∧ " +
			"(∀i:num. " +
			"    «transfer».context.alphabet(i) = " +
			"    COND(i = 0, " +
			"        F.context.alphabet(0), " +
			"        COND(i ≤ B.context.arity, " +
			"            B.context.alphabet(i - 1), " +
			"            F.context.alphabet(i - B.context.arity)))) ∧ " +
			"(∀i:num. " +
			"    «transfer».context.sector(i) = " +
			"    COND(i = 0, " +
			"        F.context.sector(0), " +
			"        COND(i ≤ B.context.arity, " +
			"            B.context.sector(i - 1), " +
			"            F.context.sector(i - B.context.arity)))) ∧ " +
			"(∀i:num. " +
			"    «transfer».group(i) = " +
			"    COND(i = 0, " +
			"        F.group(0), " +
			"        COND(i ≤ B.context.arity, B.group(i - 1), F.group(i - B.context.arity)))) ∧ " +
			"«transfer».context.legs = B.context.legs + F.context.legs ∧ " +
			"«transfer».context.site = " +
			"(λj:num. COND(j < B.context.legs, B.context.site(j), F.context.site(j - B.context.legs))) ∧ " +
			"(∀z:(num → num). " +
			"    «transfer».context.body(z) = " +
			"    site_juxtapose(field_ring(K), " +
			"        B.context.legs, " +
			"        B.context.body(«transferFirst»(z)), " +
			"        F.context.body(«transferSecond»(z))))",
	}, func(a *Argument, K *Expr[FieldOps[A]], α *Arrow[Nat, Nat], B, F *Expr[ConeProbe[A]]) {
		a.Show(
			"the transfer read off its definition",
			By(
				ProbeTransferDef,
				cone_probe.ProbeContextDef,
				cone_probe.ProbeGroupDef,
				cone_context.ConeArityDef,
				cone_context.ConeAlphabetDef,
				cone_context.ConeSectorDef,
				cone_context.ConeLegsDef,
				cone_context.ConeSiteDef,
				cone_context.ConeBodyDef))
	}),
})}

// ProbeTransferParts — an assignment z of the transfer of B under a homomorphism α with the upper
// bound F splits into an assignment of each probe: its letters on B's variables, the witness first,
// and the port less the witness's image followed by its letters on F's seeds. The port's letter lies
// in Y and the witness's in X, so the port less the witness's image is a letter of F's port; and the
// two parts give z back, the port being the port reading times the witness's image.
var ProbeTransferParts = probeTransferPartsThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferParts",
	Key:  "prop_7f47894e3591e43c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A). " +
			"∀z:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
			"z ∈ cone_assignments(«transfer».context)",
		},
		Conclusion: "«transferFirst»(z) ∈ cone_assignments(B.context) ∧ " +
			"«transferSecond»(z) ∈ cone_assignments(F.context) ∧ " +
			"(∀i:num. z(i) = «rebuilt»(«transferFirst»(z), «transferSecond»(z), i))",
		Abbrev: Abbrev{
			// An assignment of the transfer put back together from its two parts.
			{Name: "rebuilt", Text: "λu v:(num → num). λi:num. " +
				"    COND(i = 0, " +
				"        F.group(0).mul(v(0), α(u(0))), " +
				"        COND(i ≤ B.context.arity, u(i - 1), v(i - B.context.arity)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		B, F *Expr[ConeProbe[A]],
		z *Arrow[Nat, Nat],
		probeB, probeF, hom, zIn Fact,
	) {
		letters := a.Conjuncts(
			a.Simplified(zIn, Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			"on a variable of the transfer, the port, B's variables "+
				"and F's seeds, z reads a letter of its alphabet",
			"and past them 0")
		zero := a.TermAs[Nat]("0")
		portLetters := a.Have(
			"the port reads a letter of Y and the witness one of X",
			"z(0) ∈ Y.carrier ∧ z(1) ∈ X.carrier ∧ F.context.alphabet(0) = Y.carrier",
			ByArith(
				letters[0].At(zero),
				letters[0].At(a.TermAs[Nat]("1")),
				cone_probe.ProbeGroupsAbelian.Read(probeB).At(zero),
				cone_probe.ProbeGroupsAbelian.Read(probeF).At(zero),
				cone_probe.ProbeHasPort.Read(probeB),
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbePortGroup.Read(probeB),
				cone_probe.ProbePortGroup.Read(probeF)))
		image := a.Have(
			"Y is a group, and it holds the witness's image under α",
			"group_on(Y) ∧ α(z(1)) ∈ Y.carrier",
			By(
				portLetters,
				hom,
				group_homomorphism.Target,
				group_homomorphism.MapIn.At(X, Y, α, a.TermAs[Nat]("z(1)"))))
		portValue := a.Have(
			"the port less the witness's image is a letter of F's port",
			"F.group(0).mul(z(0), F.group(0).inv(α(z(1)))) ∈ F.context.alphabet(0)",
			By(
				Normalized,
				cone_probe.ProbePortGroup.Read(probeF),
				image,
				portLetters,
				group.InvIn.At(Y, a.TermAs[Nat]("α(z(1))")),
				group.MulIn.At(Y, a.TermAs[Nat]("z(0)"), a.TermAs[Nat]("Y.inv(α(z(1)))"))))
		firstLetters := a.Have(
			"on B's variables z reads the letters of B one variable further on",
			"∀i:num. i < B.context.arity ⇒ z(i + 1) ∈ B.context.alphabet(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"the variable i + 1 of the transfer is B's variable i",
					ByArith(letters[0].At(b.TermAs[Nat]("i + 1")), below, cone_probe.ProbeHasPort.Read(probeF)))
			}))
		secondLetters := a.Have(
			"on F's variables the second part reads the port less "+
				"the witness's image, then the letters of F's seeds",
			"∀i:num. i < F.context.arity ⇒ «transferSecond»(z, i) ∈ F.context.alphabet(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"at the port",
					func(c *Argument, isPort Fact) {
						c.Show(
							"the port less the witness's image",
							By(isPort, portValue))
					})
				b.Otherwise(
					"at a seed of F, the letter of its copy past B's variables",
					func(c *Argument, notPort Fact) {
						c.Show(
							"the copy's alphabet is the seed's",
							ByArith(notPort, letters[0].At(c.TermAs[Nat]("B.context.arity + i")), below))
					})
			}))
		secondZeros := a.Have(
			"past F's variables the second part reads z past the transfer's variables, which is 0",
			"∀i:num. ¬(i < F.context.arity) ⇒ «transferSecond»(z, i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				off := b.Assume()
				b.Show(
					"F has a port, so i is not the port",
					ByArith(
						off,
						letters[1].At(b.TermAs[Nat]("B.context.arity + i")),
						cone_probe.ProbeHasPort.Read(probeF)))
			}))
		parts := a.Have(
			"so the two parts are assignments",
			"«transferFirst»(z) ∈ cone_assignments(B.context) ∧ "+
				"«transferSecond»(z) ∈ cone_assignments(F.context)",
			Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			BySets(firstLetters, secondLetters, secondZeros))
		rebuilt := a.Have(
			"and they give z back",
			"∀i:num. z(i) = «rebuilt»(«transferFirst»(z), «transferSecond»(z), i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"at the port the witness's image cancels against its inverse",
					func(c *Argument, isPort Fact) {
						c.Show(
							"in the group Y",
							ByArith(
								isPort,
								cone_probe.ProbeHasPort.Read(probeB),
								cone_probe.ProbePortGroup.Read(probeF),
								image,
								portLetters,
								group.InvMulCancelRightOn.At(Y, c.TermAs[Nat]("α(z(1))"), c.TermAs[Nat]("z(0)"))))
					})
				b.Otherwise(
					"past the port",
					func(c *Argument, notPort Fact) {
						c.Cases(c.TermAs[Bool]("i ≤ B.context.arity"))
						c.When(
							"a variable of B, read one place back",
							func(d *Argument, inB Fact) {
								d.Show(
									"the first part at i - 1",
									ByArith(notPort, inB))
							})
						c.Otherwise(
							"a seed of F, read past B's variables",
							func(d *Argument, pastB Fact) {
								d.Show(
									"the second part at i less B's arity",
									ByArith(pastB, notPort))
							})
					})
			}))
		a.Show(
			"the parts are assignments, and they give z back",
			By(parts, rebuilt))
	}),
})}

// ProbeTransferPartsHom — the sum and the opposite of assignments of the transfer act on the two parts
// as B's and F's sum and opposite do. On B's variables the transfer's groups are B's; on F's seeds
// they are F's; and at the port the reading of a sum is the product of the readings, since α keeps
// products and the inverse of a product in the abelian group Y is the product of the inverses, while
// the reading of an opposite is the inverse of the reading.
var ProbeTransferPartsHom = probeTransferPartsHomThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferPartsHom",
	Key:  "prop_bcb522d461c04ea8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A). " +
			"∀z d:(num → num).",
		Hypotheses: []string{
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
			"z ∈ cone_assignments(«transfer».context)",
			"d ∈ cone_assignments(«transfer».context)",
		},
		Conclusion: "«transferFirst»(probe_add(«transfer», z, d)) = " +
			"probe_add(B, «transferFirst»(z), «transferFirst»(d)) ∧ " +
			"«transferSecond»(probe_add(«transfer», z, d)) = " +
			"probe_add(F, «transferSecond»(z), «transferSecond»(d)) ∧ " +
			"«transferFirst»(probe_neg(«transfer», z)) = probe_neg(B, «transferFirst»(z)) ∧ " +
			"«transferSecond»(probe_neg(«transfer», z)) = probe_neg(F, «transferSecond»(z))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		B, F *Expr[ConeProbe[A]],
		z, d *Arrow[Nat, Nat],
		probeB, probeF, hom, zIn, dIn Fact,
	) {
		zLetters := a.Conjuncts(
			a.Simplified(zIn, Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			"on a variable of the transfer z reads a letter of its alphabet",
			"and past them 0")
		dLetters := a.Conjuncts(
			a.Simplified(dIn, Fwd(cone_context.ConeAssignmentsDef), Fwd(indexed_functions.IndexedFunctionsDef)),
			"on a variable of the transfer d reads a letter of its alphabet",
			"and past them 0")
		zero, one := a.TermAs[Nat]("0"), a.TermAs[Nat]("1")
		ports := a.Have(
			"at the port z and d read letters of Y, and at the witness letters of X",
			"z(0) ∈ Y.carrier ∧ d(0) ∈ Y.carrier ∧ z(1) ∈ X.carrier ∧ d(1) ∈ X.carrier",
			ByArith(
				zLetters[0].At(zero),
				zLetters[0].At(one),
				dLetters[0].At(zero),
				dLetters[0].At(one),
				cone_probe.ProbeGroupsAbelian.Read(probeB).At(zero),
				cone_probe.ProbeGroupsAbelian.Read(probeF).At(zero),
				cone_probe.ProbeHasPort.Read(probeB),
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbePortGroup.Read(probeB),
				cone_probe.ProbePortGroup.Read(probeF)))
		abelian := a.Have(
			"Y is F's group at the port, abelian",
			"abelian_group_on(Y)",
			By(
				Normalized,
				cone_probe.ProbeGroupsAbelian.Read(probeF).At(zero),
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbePortGroup.Read(probeF)))
		z1, d1 := a.TermAs[Nat]("z(1)"), a.TermAs[Nat]("d(1)")
		images := a.Have(
			"the witnesses' images under α lie in Y",
			"α(z(1)) ∈ Y.carrier ∧ α(d(1)) ∈ Y.carrier",
			By(ports, hom, group_homomorphism.MapIn.At(X, Y, α, z1), group_homomorphism.MapIn.At(X, Y, α, d1)))
		isGroup := abelian_group.GroupOn.Read(abelian)
		portSum := a.Have(
			"the port's reading of a sum is the product of the readings",
			"Y.mul(Y.mul(z(0), d(0)), Y.inv(α(X.mul(z(1), d(1))))) = "+
				"Y.mul(Y.mul(z(0), Y.inv(α(z(1)))), Y.mul(d(0), Y.inv(α(d(1)))))",
			By(
				abelian,
				images,
				ports,
				hom,
				group_homomorphism.MapMul.At(X, Y, α, z1, d1),
				At(abelian_group.NegAddOn.Read(abelian), a.TermAs[Nat]("α(z(1))"), a.TermAs[Nat]("α(d(1))")),
				group.InvIn.Read(isGroup),
				At(
					comm_monoid.InterchangeOn.Read(abelian_group.MonoidOn.Read(abelian)),
					a.TermAs[Nat]("z(0)"),
					a.TermAs[Nat]("d(0)"),
					a.TermAs[Nat]("Y.inv(α(z(1)))"),
					a.TermAs[Nat]("Y.inv(α(d(1)))"))))
		portNeg := a.Have(
			"and its reading of an opposite is the inverse of the reading",
			"Y.mul(Y.inv(z(0)), Y.inv(α(X.inv(z(1))))) = Y.inv(Y.mul(z(0), Y.inv(α(z(1)))))",
			By(
				abelian,
				ports,
				images,
				hom,
				group_homomorphism.MapInv.At(X, Y, α, z1),
				group.InvIn.Read(isGroup),
				At(abelian_group.NegAddOn.Read(abelian), a.TermAs[Nat]("z(0)"), a.TermAs[Nat]("Y.inv(α(z(1)))"))))
		a.Show(
			"so the sum and the opposite act on the two parts as B's and F's do",
			SplitConjAll(
				Case(
					"B's part of a sum: on B's variables the transfer's groups are B's",
					Simp(
						Fwd(cone_probe.ProbeAddDef),
						Fwd(ProbeTransferDef),
						Fwd(cone_probe.ProbeContextDef),
						Fwd(cone_probe.ProbeGroupDef),
						Fwd(cone_context.ConeArityDef)),
					StripQuant(),
					ByArith(cone_probe.ProbeHasPort.Read(probeF))),
				Case(
					"F's part of a sum",
					Simp(
						Fwd(cone_probe.ProbeAddDef),
						Fwd(ProbeTransferDef),
						Fwd(cone_probe.ProbeContextDef),
						Fwd(cone_probe.ProbeGroupDef),
						Fwd(cone_context.ConeArityDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Cases(b.TermAs[Bool]("i = 0"))
						b.When(
							"at the port, the product of the readings",
							func(c *Argument, isPort Fact) {
								c.Show(
									"the port's reading of the sum",
									ByArith(
										cone_probe.ProbeHasPort.Read(probeB),
										cone_probe.ProbeHasPort.Read(probeF),
										cone_probe.ProbePortGroup.Read(probeB),
										cone_probe.ProbePortGroup.Read(probeF),
										isPort,
										portSum))
							})
						b.Otherwise(
							"at a seed, F's group",
							func(c *Argument, notPort Fact) {
								c.Show(
									"the transfer's group past B's variables is F's",
									ByArith(notPort, cone_probe.ProbeHasPort.Read(probeB), cone_probe.ProbeHasPort.Read(probeF)))
							})
					})),
				Case(
					"B's part of an opposite",
					Simp(
						Fwd(cone_probe.ProbeNegDef),
						Fwd(ProbeTransferDef),
						Fwd(cone_probe.ProbeContextDef),
						Fwd(cone_probe.ProbeGroupDef),
						Fwd(cone_context.ConeArityDef)),
					StripQuant(),
					ByArith(cone_probe.ProbeHasPort.Read(probeF))),
				Case(
					"F's part of an opposite",
					Simp(
						Fwd(cone_probe.ProbeNegDef),
						Fwd(ProbeTransferDef),
						Fwd(cone_probe.ProbeContextDef),
						Fwd(cone_probe.ProbeGroupDef),
						Fwd(cone_context.ConeArityDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Cases(b.TermAs[Bool]("i = 0"))
						b.When(
							"at the port, the inverse of the reading",
							func(c *Argument, isPort Fact) {
								c.Show(
									"the port's reading of the opposite",
									ByArith(
										cone_probe.ProbeHasPort.Read(probeB),
										cone_probe.ProbeHasPort.Read(probeF),
										cone_probe.ProbePortGroup.Read(probeB),
										cone_probe.ProbePortGroup.Read(probeF),
										isPort,
										portNeg))
							})
						b.Otherwise(
							"at a seed, F's group",
							func(c *Argument, notPort Fact) {
								c.Show(
									"the transfer's group past B's variables is F's",
									ByArith(notPort, cone_probe.ProbeHasPort.Read(probeB), cone_probe.ProbeHasPort.Read(probeF)))
							})
					}))))
	}),
})}

// ProbeTransferContext — the transfer of a probe B on X under a homomorphism α from X to Y, with the
// upper bound F a probe on Y, has a context for its body. It embeds in the product of the two
// contexts along the map reading an assignment as its two parts (ConeEmbeddedContext), which is one
// to one since the parts give the assignment back; the product is a context, the two bodies side by
// side (ConeProductContext); the transfer's variables have the alphabets and sectors of F's port, of
// B's variables and of F's seeds; and its legs, their sites and its body at an assignment are the
// product's at the two parts.
var ProbeTransferContext = probeTransferContextThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferContext",
	Key:  "prop_2b35418bb13f8932",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
		},
		Conclusion: "cone_context_on(K, ν, «transfer».context)",
		Abbrev: Abbrev{
			// The two parts side by side, an assignment of the product of the two contexts.
			{Name: "parts", Text: "λz:(num → num). λi:num. " +
				"    COND(i < B.context.arity, «transferFirst»(z, i), «transferSecond»(z, i - B.context.arity))"},
			// An assignment of the product read on B's variables, and on F's.
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < B.context.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(B.context.arity + i)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		B, F *Expr[ConeProbe[A]],
		valuation, probeB, probeF, hom Fact,
	) {
		contextB, contextF := a.TermAs[ConeContext[A]]("B.context"), a.TermAs[ConeContext[A]]("F.context")
		product := a.Have(
			"the two contexts side by side are a context",
			"cone_context_on(K, ν, cone_product(K, B.context, F.context))",
			By(
				valuation,
				cone_probe.ProbeContextOn.Read(probeB),
				cone_probe.ProbeContextOn.Read(probeF),
				At(cone_product.ConeProductContext, K, ν, contextB, contextF)))
		alphabets := a.Have(
			"each variable of the transfer has the finite alphabet and "+
				"the sector of F's port, of a variable of B or of a seed of F",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «transfer».context.arity"},
				Conclusion: "finite(«transfer».context.alphabet(i)) ∧ " +
					"«transfer».context.alphabet(i) ≠ ∅ ∧ " +
					"fst(«transfer».context.sector(i)) < snd(«transfer».context.sector(i))",
			},
			Simp(
				Fwd(ProbeTransferDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"the port, F's",
					func(c *Argument, isPort Fact) {
						c.Show(
							"F's port has a finite alphabet and a sector",
							By(
								Normalized,
								isPort,
								cone_probe.ProbeHasPort.Read(probeF),
								cone_context.ConeAlphabets.Read(cone_probe.ProbeContextOn.Read(probeF)).At(c.TermAs[Nat]("0"))))
					})
				b.Otherwise(
					"past the port",
					func(c *Argument, notPort Fact) {
						c.Cases(c.TermAs[Bool]("i ≤ B.context.arity"))
						c.When(
							"B's variable i - 1",
							func(d *Argument, inB Fact) {
								d.Show(
									"B's variable has a finite alphabet and a sector",
									ByArith(
										notPort,
										inB,
										cone_context.ConeAlphabets.Read(cone_probe.ProbeContextOn.Read(probeB)).At(d.TermAs[Nat]("i - 1"))))
							})
						c.Otherwise(
							"F's seed i less B's arity",
							func(d *Argument, pastB Fact) {
								d.Show(
									"F's seed has a finite alphabet and a sector",
									ByArith(
										pastB,
										notPort,
										variable,
										cone_context.ConeAlphabets.Read(cone_probe.ProbeContextOn.Read(probeF)).At(
											d.TermAs[Nat]("i - B.context.arity"))))
							})
					})
			}))
		embedded := a.Have(
			"read as its two parts, an assignment of the transfer "+
				"is one of the product, whose two parts they are",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
				Conclusion: "«parts»(z) ∈ cone_assignments(cone_product(K, B.context, F.context)) ∧ " +
					"«left»(«parts»(z)) = «transferFirst»(z) ∧ " +
					"«right»(«parts»(z)) = «transferSecond»(z)",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"the two parts are assignments of B and of F, joined in the product",
					By(
						zIn,
						probeB,
						probeF,
						hom,
						At(ProbeTransferParts, K, ν, X, Y, I, α, B, F, z),
						At(
							cone_product.ConeProductAssignmentJoin,
							K,
							contextB,
							contextF,
							b.TermAs[Fun[Nat, Nat]]("«transferFirst»(z)"),
							b.TermAs[Fun[Nat, Nat]]("«transferSecond»(z)"))))
			}))
		portBack := a.Have(
			"the port of an assignment is its port reading times the witness's image",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
				Conclusion: "z(0) = F.group(0).mul(«transferSecond»(z, 0), α(«transferFirst»(z, 0)))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"the parts give z back at the port",
					By(zIn, probeB, probeF, hom, At(ProbeTransferParts, K, ν, X, Y, I, α, B, F, z)))
			}))
		oneToOne := a.Have(
			"the parts give an assignment back, so reading an assignment as its two parts is one to one",
			"injective_on(cone_assignments(«transfer».context), «parts»)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				pair := b.Conjuncts(
					b.Assume(),
					"x is an assignment of the transfer",
					"so is y",
					"and the two have the same parts")
				b.Do(Funext())
				b.FixAs[Nat]("i")
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"at the port",
					func(c *Argument, isPort Fact) {
						readings := c.Have(
							"x and y have one witness and one port reading",
							"«parts»(x, 0) = «parts»(y, 0) ∧ «parts»(x, B.context.arity) = «parts»(y, B.context.arity)",
							By(pair[2]))
						c.Show(
							"so they have one port",
							ByArith(
								isPort,
								cone_probe.ProbeHasPort.Read(probeB),
								readings,
								pair[0],
								pair[1],
								portBack.At(x),
								portBack.At(y)))
					})
				b.Otherwise(
					"past the port",
					func(c *Argument, notPort Fact) {
						c.Cases(c.TermAs[Bool]("i ≤ B.context.arity"))
						c.When(
							"a variable of B, read off the first part",
							func(d *Argument, inB Fact) {
								reading := d.Have(
									"x and y read alike at B's variable i - 1",
									"«parts»(x, i - 1) = «parts»(y, i - 1)",
									By(pair[2]))
								d.Show(
									"which is their letter at i",
									ByArith(notPort, inB, reading))
							})
						c.Otherwise(
							"a seed of F, read off the second part",
							func(d *Argument, pastB Fact) {
								reading := d.Have(
									"x and y read alike at i, past B's variables",
									"«parts»(x, i) = «parts»(y, i)",
									By(pair[2]))
								d.Show(
									"which is their letter at i",
									ByArith(notPort, pastB, reading))
							})
					})
			}))
		data := At(ProbeTransferData, K, α, B, F)
		fields := At(cone_product.ConeProductFields, K, contextB, contextF)
		legs := a.Have(
			"the transfer's legs and their sites are the product's",
			"«transfer».context.legs = cone_product(K, B.context, F.context).legs ∧ "+
				"(∀j:num. "+
				"    j < cone_product(K, B.context, F.context).legs ⇒ "+
				"    «transfer».context.site(j) = cone_product(K, B.context, F.context).site(j))",
			By(data, fields))
		bodies := a.Have(
			"and its body at an assignment is the product's body at the two parts",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
				Conclusion: "«transfer».context.body(z) = cone_product(K, B.context, F.context).body(«parts»(z))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"B's body at the first part beside F's at the second",
					By(zIn, embedded.At(z), data, fields))
			}))
		along := a.Have(
			"so the transfer's context reads the product's along the parts",
			"cone_reads_along(cone_product(K, B.context, F.context), «transfer».context, «parts»)",
			By(
				legs,
				bodies,
				cone_context.ConeReadsAlongDef.At(
					a.TermAs[ConeContext[A]]("cone_product(K, B.context, F.context)"),
					a.TermAs[ConeContext[A]]("«transfer».context"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«parts»"))))
		a.Show(
			"a context, as the product is",
			By(
				product,
				alphabets,
				embedded,
				oneToOne,
				along,
				At(
					cone_context.ConeEmbeddedContext,
					K,
					ν,
					a.TermAs[ConeContext[A]]("cone_product(K, B.context, F.context)"),
					a.TermAs[ConeContext[A]]("«transfer».context"),
					a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«parts»"))))
	}),
})}

// ProbeTransferAlong — a map Φ of the assignments of the transfer of B under a homomorphism α with
// the upper bound F, acting on the two parts of an assignment by maps M of B's assignments and N of
// F's, carries symmetries M of B's context and N of F's to a symmetry Φ of the transfer's context.
// The transfer's body at an assignment is B's body at its first part beside F's at its second, so
// along Φ it is B's body along M beside F's along N, read at the parts
// (cone_restriction.ContextBesideRestriction, TruncationRestrictionOnIndexSet).
var ProbeTransferAlong = probeTransferAlongThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferAlong",
	Key:  "prop_faf475bc8b7ac229",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A). " +
			"∀S₁ S₂:set(num → real). " +
			"∀Φ M N:((num → num) → num → num).",
		Hypotheses: []string{
			"field_on(K)",
			"ν(K.one) ≤ &0",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
			"S₁ ⊆ vec_plane",
			"S₂ ⊆ vec_plane",
			"∀z:(num → num). z ∈ cone_assignments(B.context) ⇒ M(z) ∈ cone_assignments(B.context)",
			"∀z:(num → num). z ∈ cone_assignments(F.context) ⇒ N(z) ∈ cone_assignments(F.context)",
			"cone_symmetry(K, ν, S₁, B.context, M)",
			"cone_symmetry(K, ν, S₂, F.context, N)",
			"∀z:(num → num). " +
				"    z ∈ cone_assignments(«transfer».context) ⇒ " +
				"    «transferFirst»(Φ(z)) = M(«transferFirst»(z)) ∧ " +
				"    «transferSecond»(Φ(z)) = N(«transferSecond»(z))",
		},
		Conclusion: "∃S:set(num → real). S ⊆ vec_plane ∧ cone_symmetry(K, ν, S, «transfer».context, Φ)",
		Abbrev: Abbrev{
			// B's body at u beside F's at v, and the sites of their legs.
			{Name: "beside", Text: "λu v:(num → num). " +
				"    site_juxtapose(field_ring(K), B.context.legs, B.context.body(u), F.context.body(v))"},
			{Name: "sites", Text: "λj:num. " +
				"    COND(j < B.context.legs, B.context.site(j), F.context.site(j - B.context.legs))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		B, F *Expr[ConeProbe[A]],
		S1, S2 *Expr[Set[Fun[Nat, Real]]],
		Φ, M, N *Arrow[Fun[Nat, Nat], Fun[Nat, Nat]],
		isField, oneIntegral, probeB, probeF, hom, inPlane1, inPlane2, closedM, closedN, restrictedB, restrictedF,
		onParts Fact,
	) {
		assignments := a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«transfer».context)")
		into := a.Have(
			"the two parts of an assignment of the transfer are assignments of B and of F",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
				Conclusion: "«transferFirst»(z) ∈ cone_assignments(B.context) ∧ " +
					"«transferSecond»(z) ∈ cone_assignments(F.context)",
			},
			By(probeB, probeF, hom, ProbeTransferParts))
		S, beside := a.UnpackAs[Set[Fun[Nat, Real]]](
			GroupPremises(
				isField,
				oneIntegral,
				cone_probe.ProbeContextOn.Read(probeB),
				cone_probe.ProbeContextOn.Read(probeF),
				closedM,
				closedN,
				inPlane1,
				restrictedB,
				inPlane2,
				restrictedF,
				into,
				At(
					cone_restriction.ContextBesideRestriction,
					K,
					ν,
					S1,
					S2,
					a.TermAs[ConeContext[A]]("B.context"),
					a.TermAs[ConeContext[A]]("F.context"),
					assignments,
					M,
					N,
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«transferFirst»"),
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("«transferSecond»"))),
			"S")
		restricted := a.Conjuncts(
			beside,
			"S lies in the plane",
			"B's body along M beside F's along N restricts the two bodies side by side")
		bodies := a.Have(
			"the transfer's body along Φ is B's along M beside F's along N, read at the parts",
			Statement{
				Binders:    "∀z:(num → num).",
				Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
				Conclusion: "z ∈ cone_assignments(«transfer».context) ∧ " +
					"«transfer».context.body(Φ(z)) = «beside»(M(«transferFirst»(z)), N(«transferSecond»(z))) ∧ " +
					"«transfer».context.body(z) = «beside»(«transferFirst»(z), «transferSecond»(z))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[Fun[Nat, Nat]]("z")
				zIn := b.Assume()
				b.Show(
					"the transfer's body at an assignment, read off its definition",
					By(zIn, onParts.At(z), At(ProbeTransferData, K, α, B, F)))
			}))
		sites := a.Have(
			"the transfer's legs stand at B's sites and then F's",
			"«transfer».context.site = «sites»",
			By(At(ProbeTransferData, K, α, B, F)))
		restrictsTransfer := a.Have(
			"so the restriction read along the parts is one of the transfer's body along Φ",
			"truncation_restriction(K, "+
				"    ν, "+
				"    S, "+
				"    cone_assignments(«transfer».context), "+
				"    λz:(num → num). «transfer».context.body(Φ(z)), "+
				"    «transfer».context.site, "+
				"    λz:(num → num). «transfer».context.body(z), "+
				"    «transfer».context.site)",
			sites.Rw(),
			By(
				bodies,
				restricted[1],
				At(
					truncation_restriction.TruncationRestrictionOnIndexSet,
					K,
					ν,
					S,
					assignments,
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
						"λz:(num → num). «beside»(M(«transferFirst»(z)), N(«transferSecond»(z)))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]](
						"λz:(num → num). «beside»(«transferFirst»(z), «transferSecond»(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). «transfer».context.body(Φ(z))"),
					a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λz:(num → num). «transfer».context.body(z)"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«sites»"),
					a.TermAs[Fun[Nat, Fun[Nat, Real]]]("«sites»"))))
		a.Take(S)
		a.Show(
			"a symmetry of the transfer's context",
			By(
				restricted[0],
				restrictsTransfer,
				cone_restriction.ConeSymmetryDef.At(K, ν, S, a.TermAs[ConeContext[A]]("«transfer».context"), Φ)))
	}),
})}

// ProbeTransferOn — the transfer of a probe B on X under a homomorphism α from X to Y, with the upper
// bound F a probe on Y of the same port sector, is a probe on Y with that sector. Its body has a
// context, embedded in the product of B's and F's (ProbeTransferContext); its port is F's; and its
// variables' groups are those of F's port, of B's variables and of F's seeds. An assignment splits into
// an assignment of B and one of F (ProbeTransferParts), on which the sum and the opposite act as B's
// and F's do (ProbeTransferPartsHom), so the shift by an assignment and the sign of the transfer are
// B's beside F's (ProbeTransferAlong), and its shear is B's shear beside F's, the legs interleaved.
var ProbeTransferOn = probeTransferOnThm{family.Add(registry.ProofEntry{
	Name: "ProbeTransferOn",
	Key:  "prop_f4effe7d753f41d7",
	Reading: "The transfer of a probe on X under a homomorphism from X to Y, with " +
		"upper bound a probe on Y of the same port sector, is a probe on Y with that sector.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀X Y:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀α:(num → num). " +
			"∀B F:cone_probe(A).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"probe_on(K, ν, X, I, B)",
			"probe_on(K, ν, Y, I, F)",
			"group_homomorphism(X, Y, α)",
		},
		Conclusion: "probe_on(K, ν, Y, I, probe_transfer(K, α, B, F))",
		Abbrev: Abbrev{
			// The pairs of assignments of the transfer.
			{Name: "pairs", Text: "{w:prod(num → num, num → num) | " +
				"    fst(w) ∈ cone_assignments(«transfer».context) ∧ " +
				"    snd(w) ∈ cone_assignments(«transfer».context)}"},
			// B's body at u beside F's at v, the sites of their legs, and those sites twice over.
			{Name: "beside", Text: "λu v:(num → num). " +
				"    site_juxtapose(field_ring(K), B.context.legs, B.context.body(u), F.context.body(v))"},
			{Name: "sites", Text: "λj:num. " +
				"    COND(j < B.context.legs, B.context.site(j), F.context.site(j - B.context.legs))"},
			{Name: "doubled", Text: "λj:num. " +
				"    COND(j < B.context.legs + F.context.legs, " +
				"        «sites»(j), " +
				"        «sites»(j - (B.context.legs + F.context.legs)))"},
			// The transfer's shear on a pair of assignments, and the pair it restricts, B's legs and F's twice.
			{Name: "shearTarget", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        B.context.legs + F.context.legs, " +
				"        «transfer».context.body(fst(w)), " +
				"        «transfer».context.body(probe_add(«transfer», snd(w), fst(w))))"},
			{Name: "shearSource", Text: "λw:prod(num → num, num → num). " +
				"    site_juxtapose(field_ring(K), " +
				"        B.context.legs + F.context.legs, " +
				"        «transfer».context.body(fst(w)), " +
				"        «transfer».context.body(snd(w)))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		X, Y *Expr[GroupOps[Nat]],
		I *Expr[Prod[Real, Real]],
		α *Arrow[Nat, Nat],
		B, F *Expr[ConeProbe[A]],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		probeB, probeF, hom Fact,
	) {
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		oneIntegral := a.Have(
			"ν vanishes at one, so one is integral",
			"ν(K.one) ≤ &0",
			ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation)))
		context := a.Have(
			"the transfer's body has a context, embedded in the product of B's and F's",
			"cone_context_on(K, ν, «transfer».context)",
			By(valuation, probeB, probeF, hom, At(ProbeTransferContext, K, ν, X, Y, I, α, B, F)))
		port := a.Have(
			"the transfer's port is F's, of the group Y and the sector I",
			"0 < «transfer».context.arity ∧ «transfer».group(0) = Y ∧ «transfer».context.sector(0) = I",
			ByArith(
				At(ProbeTransferData, K, α, B, F),
				cone_probe.ProbeHasPort.Read(probeF),
				cone_probe.ProbePortGroup.Read(probeF),
				cone_probe.ProbePortSector.Read(probeF)))
		groups := a.Have(
			"each variable's group is abelian on its alphabet, the "+
				"group of F's port, of a variable of B or of a seed of F",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «transfer».context.arity"},
				Conclusion: "abelian_group_on(«transfer».group(i)) ∧ " +
					"«transfer».group(i).carrier = «transfer».context.alphabet(i)",
			},
			Simp(
				Fwd(ProbeTransferDef),
				Fwd(cone_probe.ProbeContextDef),
				Fwd(cone_probe.ProbeGroupDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				variable := b.Assume()
				b.Cases(b.TermAs[Bool]("i = 0"))
				b.When(
					"the port, F's",
					func(c *Argument, isPort Fact) {
						c.Show(
							"F's port group",
							By(
								Normalized,
								isPort,
								cone_probe.ProbeHasPort.Read(probeF),
								cone_probe.ProbeGroupsAbelian.Read(probeF).At(c.TermAs[Nat]("0"))))
					})
				b.Otherwise(
					"past the port",
					func(c *Argument, notPort Fact) {
						c.Cases(c.TermAs[Bool]("i ≤ B.context.arity"))
						c.When(
							"B's variable i - 1",
							func(d *Argument, inB Fact) {
								d.Show(
									"B's group there",
									ByArith(notPort, inB, cone_probe.ProbeGroupsAbelian.Read(probeB).At(d.TermAs[Nat]("i - 1"))))
							})
						c.Otherwise(
							"F's seed i less B's arity",
							func(d *Argument, pastB Fact) {
								d.Show(
									"F's group there",
									ByArith(
										pastB,
										notPort,
										variable,
										cone_probe.ProbeGroupsAbelian.Read(probeF).At(d.TermAs[Nat]("i - B.context.arity"))))
							})
					})
			}))
		shift := a.Have(
			"the shift by d is B's shift by d's first part beside F's shift by its second",
			Statement{
				Binders:    "∀d:(num → num).",
				Hypotheses: []string{"d ∈ cone_assignments(«transfer».context)"},
				Conclusion: "∃S:set(num → real). " +
					"    S ⊆ vec_plane ∧ " +
					"    cone_symmetry(K, ν, S, «transfer».context, λz:(num → num). probe_add(«transfer», z, d))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Fun[Nat, Nat]]("d")
				dIn := b.Assume()
				dParts := b.Have(
					"d's two parts are assignments of B and of F",
					"«transferFirst»(d) ∈ cone_assignments(B.context) ∧ "+
						"«transferSecond»(d) ∈ cone_assignments(F.context)",
					By(dIn, probeB, probeF, hom, At(ProbeTransferParts, K, ν, X, Y, I, α, B, F, d)))
				S1, shiftB := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						dParts, cone_probe.ProbeShift.Read(probeB).At(b.TermAs[Fun[Nat, Nat]]("«transferFirst»(d)"))),
					"S₁")
				S2, shiftF := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						dParts, cone_probe.ProbeShift.Read(probeF).At(b.TermAs[Fun[Nat, Nat]]("«transferSecond»(d)"))),
					"S₂")
				closed := b.Have(
					"B's and F's shifts by d's parts keep their assignments",
					"(∀z:(num → num). "+
						"    z ∈ cone_assignments(B.context) ⇒ "+
						"    probe_add(B, z, «transferFirst»(d)) ∈ cone_assignments(B.context)) ∧ "+
						"(∀z:(num → num). "+
						"    z ∈ cone_assignments(F.context) ⇒ "+
						"    probe_add(F, z, «transferSecond»(d)) ∈ cone_assignments(F.context))",
					By(probeB, probeF, dParts, cone_probe.ProbeAssignmentGroup))
				onParts := b.Have(
					"and the transfer's shift by d acts on the parts by them",
					Statement{
						Binders:    "∀z:(num → num).",
						Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
						Conclusion: "«transferFirst»(probe_add(«transfer», z, d)) = " +
							"probe_add(B, «transferFirst»(z), «transferFirst»(d)) ∧ " +
							"«transferSecond»(probe_add(«transfer», z, d)) = " +
							"probe_add(F, «transferSecond»(z), «transferSecond»(d))",
					},
					By(dIn, probeB, probeF, hom, ProbeTransferPartsHom))
				b.Show(
					"so it is a symmetry of the transfer's context, as B's and F's shifts are of theirs",
					By(
						isField,
						oneIntegral,
						probeB,
						probeF,
						hom,
						shiftB,
						shiftF,
						closed,
						onParts,
						At(
							ProbeTransferAlong,
							K,
							ν,
							X,
							Y,
							I,
							α,
							B,
							F,
							S1,
							S2,
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_add(«transfer», z, d)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_add(B, z, «transferFirst»(d))"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
								"λz:(num → num). probe_add(F, z, «transferSecond»(d))"))))
			}))
		sign := a.Have(
			"the sign of the transfer is B's sign beside F's",
			"∃S:set(num → real). "+
				"    S ⊆ vec_plane ∧ "+
				"    cone_symmetry(K, ν, S, «transfer».context, λz:(num → num). probe_neg(«transfer», z))",
			Derive(func(b *Argument) {
				S1, signB := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(probeB), "S₁")
				S2, signF := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeSign.Read(probeF), "S₂")
				closed := b.Have(
					"B's and F's signs keep their assignments",
					"(∀z:(num → num). "+
						"    z ∈ cone_assignments(B.context) ⇒ probe_neg(B, z) ∈ cone_assignments(B.context)) ∧ "+
						"(∀z:(num → num). z ∈ cone_assignments(F.context) ⇒ probe_neg(F, z) ∈ cone_assignments(F.context))",
					By(probeB, probeF, cone_probe.ProbeAssignmentGroup))
				onParts := b.Have(
					"and the transfer's sign acts on the parts by them",
					Statement{
						Binders:    "∀z:(num → num).",
						Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
						Conclusion: "«transferFirst»(probe_neg(«transfer», z)) = probe_neg(B, «transferFirst»(z)) ∧ " +
							"«transferSecond»(probe_neg(«transfer», z)) = probe_neg(F, «transferSecond»(z))",
					},
					By(probeB, probeF, hom, ProbeTransferPartsHom))
				b.Show(
					"so it is a symmetry of the transfer's context, as B's and F's signs are of theirs",
					By(
						isField,
						oneIntegral,
						probeB,
						probeF,
						hom,
						signB,
						signF,
						closed,
						onParts,
						At(
							ProbeTransferAlong,
							K,
							ν,
							X,
							Y,
							I,
							α,
							B,
							F,
							S1,
							S2,
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(«transfer», z)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(B, z)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λz:(num → num). probe_neg(F, z)"))))
			}))
		legs := a.Have(
			"the transfer has B's legs and then F's",
			"«transfer».context.legs = B.context.legs + F.context.legs",
			By(At(ProbeTransferData, K, α, B, F)))
		sites := a.Have(
			"at B's sites and then F's",
			"«transfer».context.site = «sites»",
			By(At(ProbeTransferData, K, α, B, F)))
		shear := a.Have(
			"the shear of the transfer is B's shear beside F's, the legs of the two interleaved",
			"∃S:set(num → real). "+
				"    S ⊆ vec_plane ∧ "+
				"    truncation_restriction(K, "+
				"        ν, "+
				"        S, "+
				"        «pairs», "+
				"        λw:prod(num → num, num → num). "+
				"            site_juxtapose(field_ring(K), "+
				"                «transfer».context.legs, "+
				"                «transfer».context.body(fst(w)), "+
				"                «transfer».context.body(probe_add(«transfer», snd(w), fst(w)))), "+
				"        λj:num. "+
				"            COND(j < «transfer».context.legs, "+
				"                «transfer».context.site(j), "+
				"                «transfer».context.site(j - «transfer».context.legs)), "+
				"        λw:prod(num → num, num → num). "+
				"            site_juxtapose(field_ring(K), "+
				"                «transfer».context.legs, "+
				"                «transfer».context.body(fst(w)), "+
				"                «transfer».context.body(snd(w))), "+
				"        λj:num. "+
				"            COND(j < «transfer».context.legs, "+
				"                «transfer».context.site(j), "+
				"                «transfer».context.site(j - «transfer».context.legs)))",
			Derive(func(b *Argument) {
				S1, shearB := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeShear.Read(probeB), "S₁")
				S2, shearF := b.UnpackAs[Set[Fun[Nat, Real]]](cone_probe.ProbeShear.Read(probeF), "S₂")
				parts := b.Have(
					"the two parts of an assignment of the transfer are assignments of B and of F",
					Statement{
						Binders:    "∀z:(num → num).",
						Hypotheses: []string{"z ∈ cone_assignments(«transfer».context)"},
						Conclusion: "«transferFirst»(z) ∈ cone_assignments(B.context) ∧ " +
							"«transferSecond»(z) ∈ cone_assignments(F.context)",
					},
					By(probeB, probeF, hom, ProbeTransferParts))
				into := b.Have(
					"so the parts of a pair of assignments of the transfer are assignments of B and of F",
					Statement{
						Binders:    "∀w:prod(num → num, num → num).",
						Hypotheses: []string{"w ∈ «pairs»"},
						Conclusion: "«transferFirst»(fst(w)) ∈ cone_assignments(B.context) ∧ " +
							"«transferFirst»(snd(w)) ∈ cone_assignments(B.context) ∧ " +
							"«transferSecond»(fst(w)) ∈ cone_assignments(F.context) ∧ " +
							"«transferSecond»(snd(w)) ∈ cone_assignments(F.context)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
						wIn := c.Assume()
						c.Show(
							"the parts of its two assignments",
							BySets(
								wIn,
								parts.At(c.TermAs[Fun[Nat, Nat]]("fst(w)")),
								parts.At(c.TermAs[Fun[Nat, Nat]]("snd(w)"))))
					}))
				addB := b.Have(
					"B's sums of assignments are assignments",
					Statement{
						Binders: "∀z d:(num → num).",
						Hypotheses: []string{
							"z ∈ cone_assignments(B.context)",
							"d ∈ cone_assignments(B.context)",
						},
						Conclusion: "probe_add(B, z, d) ∈ cone_assignments(B.context)",
					},
					By(probeB, cone_probe.ProbeAssignmentGroup))
				addF := b.Have(
					"and so are F's",
					Statement{
						Binders: "∀z d:(num → num).",
						Hypotheses: []string{
							"z ∈ cone_assignments(F.context)",
							"d ∈ cone_assignments(F.context)",
						},
						Conclusion: "probe_add(F, z, d) ∈ cone_assignments(F.context)",
					},
					By(probeF, cone_probe.ProbeAssignmentGroup))
				shearOfB := b.Conjuncts(
					shearB,
					"the sites of B's shear lie in the plane",
					"B's shear")
				shearOfF := b.Conjuncts(
					shearF,
					"the sites of F's shear lie in the plane",
					"F's shear")
				S, interleaved := b.UnpackAs[Set[Fun[Nat, Real]]](
					GroupPremises(
						isField,
						oneIntegral,
						cone_probe.ProbeContextOn.Read(probeB),
						cone_probe.ProbeContextOn.Read(probeF),
						addB,
						addF,
						shearOfB[0],
						shearOfB[1],
						shearOfF[0],
						shearOfF[1],
						into,
						At(
							cone_restriction.ContextShearRestriction,
							K,
							ν,
							S1,
							S2,
							b.TermAs[ConeContext[A]]("B.context"),
							b.TermAs[ConeContext[A]]("F.context"),
							b.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pairs»"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]](
								"λz d:(num → num). probe_add(B, z, d)"),
							b.TermAs[Fun[Fun[Nat, Nat], Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]](
								"λz d:(num → num). probe_add(F, z, d)"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «transferFirst»(fst(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «transferFirst»(snd(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «transferSecond»(fst(w))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], Fun[Nat, Nat]]](
								"λw:prod(num → num, num → num). «transferSecond»(snd(w))"))),
					"S")
				restricted := b.Conjuncts(
					interleaved,
					"S lies in the plane",
					"B's shear beside F's, interleaved, restricts the pairs of bodies")
				bodies := b.Have(
					"the transfer's pairs of bodies are B's and F's, interleaved and read at the parts",
					Statement{
						Binders:    "∀w:prod(num → num, num → num).",
						Hypotheses: []string{"w ∈ «pairs»"},
						Conclusion: "w ∈ «pairs» ∧ " +
							"«shearTarget»(w) = " +
							"site_juxtapose(field_ring(K), " +
							"    B.context.legs + F.context.legs, " +
							"    «beside»(«transferFirst»(fst(w)), «transferSecond»(fst(w))), " +
							"    «beside»(probe_add(B, «transferFirst»(snd(w)), «transferFirst»(fst(w))), " +
							"        probe_add(F, «transferSecond»(snd(w)), «transferSecond»(fst(w))))) ∧ " +
							"«shearSource»(w) = " +
							"site_juxtapose(field_ring(K), " +
							"    B.context.legs + F.context.legs, " +
							"    «beside»(«transferFirst»(fst(w)), «transferSecond»(fst(w))), " +
							"    «beside»(«transferFirst»(snd(w)), «transferSecond»(snd(w))))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]("w")
						wIn := c.Assume()
						sums := c.Have(
							"the sum of the pair acts on the parts by B's and F's",
							"«transferFirst»(probe_add(«transfer», snd(w), fst(w))) = "+
								"probe_add(B, «transferFirst»(snd(w)), «transferFirst»(fst(w))) ∧ "+
								"«transferSecond»(probe_add(«transfer», snd(w), fst(w))) = "+
								"probe_add(F, «transferSecond»(snd(w)), «transferSecond»(fst(w)))",
							By(wIn, probeB, probeF, hom, ProbeTransferPartsHom))
						c.Show(
							"the transfer's body at each assignment is B's at its first part beside F's at its second",
							By(wIn, sums, legs, At(ProbeTransferData, K, α, B, F)))
					}))
				b.Take(S)
				pairSet := b.TermAs[Set[Prod[Fun[Nat, Nat], Fun[Nat, Nat]]]]("«pairs»")
				b.Show(
					"so the restriction read along the parts is the transfer's shear",
					legs.Rw(),
					sites.Rw(),
					By(
						restricted[0],
						bodies,
						restricted[1],
						At(
							truncation_restriction.TruncationRestrictionOnIndexSet,
							K,
							ν,
							S,
							pairSet,
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
								"λw:prod(num → num, num → num). "+
									"    site_juxtapose(field_ring(K), "+
									"        B.context.legs + F.context.legs, "+
									"        «beside»(«transferFirst»(fst(w)), «transferSecond»(fst(w))), "+
									"        «beside»(probe_add(B, «transferFirst»(snd(w)), «transferFirst»(fst(w))), "+
									"            probe_add(F, «transferSecond»(snd(w)), «transferSecond»(fst(w)))))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]](
								"λw:prod(num → num, num → num). "+
									"    site_juxtapose(field_ring(K), "+
									"        B.context.legs + F.context.legs, "+
									"        «beside»(«transferFirst»(fst(w)), «transferSecond»(fst(w))), "+
									"        «beside»(«transferFirst»(snd(w)), «transferSecond»(snd(w))))"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]]("«shearTarget»"),
							b.TermAs[Fun[Prod[Fun[Nat, Nat], Fun[Nat, Nat]], SiteTensor[A, Nat]]]("«shearSource»"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("«doubled»"),
							b.TermAs[Fun[Nat, Fun[Nat, Real]]]("«doubled»"))))
			}))
		a.Show(
			"so the transfer is a probe on Y with the sector I",
			By(cone_probe.ProbeOn, context, port, groups, shift, sign, shear))
	}),
})}
