// The differential of classes and the Godement cochains read on the class
// of their degree: the differential of a class is a class, the alternating
// sum of the classes of the cofaces of any of its trees; a cochain is the
// class in its degree padded with zeros, a padded class is zero or a cocycle
// exactly when its class is zero or killed by the differential, two
// differentials in a row kill a class, a padded cocycle is a coboundary
// exactly when its class is the differential of a class, and reading the
// class of a cocycle is a linear map onto the cycles. The differential of
// classes is linear and, commuting with restriction, a map of sheaves.

package godement_complex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementDifferentialClassIn — the differential of a class of degree n is a
// class of degree n + 1.
var GodementDifferentialClassIn = godementDifferentialClassInThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialClassIn", Key: "prop_33a0057617d1d8e8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{"cochain_complex(R,«Q»)", "γ∈«level»(n).carrier"},
		Conclusion: "godement_differential(R,C,X,P,a,F,res,n,U,γ)∈«level»(n+1).carrier",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "level", Text: "λm:num. godement_module(R,C,X,P,a,F,res,m,U)"},
			{Name: "pad", Text: "λm:num. COND(m=n,γ,«level»(m).zero)"},
			{Name: "paddedDiff", Text: "λm:num. " +
				"    COND(m=n+1,godement_differential(R,C,X,P,a,F,res,n,U,γ),«level»(m).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		γ *Expr[treeClass],
		given Fact,
	) {
		type Cochain = Fun[Nat, treeClass]
		h := b.Conjuncts(
			given,
			"the sections give a cochain complex",
			"the chosen section belongs to the term")

		step := b.TermAs[Nat]("n+1")
		pad := b.TermAs[Cochain]("«pad»")
		read := b.Have(
			"padding reads the section at n",
			"«pad»(n)=γ",
			Basic())
		support := b.Have(
			"the other coordinates of the padded cochain are zero",
			"∀m:num. m≠n ⇒ «pad»(m)=«level»(m).zero",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("m")
				in := c.Assume()
				c.Show(
					"use the off-degree branch of the padding",
					CondRewrite(),
					By(in))
			}))
		construction := b.Have(
			"the padded section is a cochain of degree n",
			"«pad»∈«Q».terms(n)",
			By(read, support, h[1], GodementCochainCoordinates.At(R, C, X, P, a, F, res, U, n, pad)))
		padded := b.Have(
			"the cochain image pads the section differential",
			"«Q».d(n,«pad»)=«paddedDiff»",
			Simp(
				Fwd(GodementComplexDef),
				Fwd(cochain_complex.SupportedComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef)),
			By(read))
		out := b.Have(
			"the coboundary carries it to the padded differential, a cochain of degree n plus one",
			"«paddedDiff»∈«Q».terms(n+1)",
			By(construction, padded, At(cochain_complex.CochainCoboundaryIn.Read(h[0]), n, pad)))
		b.Show(
			"read the differential at coordinate n plus one",
			By(
				out,
				GodementCochainCoordinates.At(R, C, X, P, a, F, res, U, step, b.TermAs[Cochain]("«paddedDiff»"))))
	}),
})}

// GodementDifferentialRepresentative — the differential of a class of degree
// n is the alternating sum of the classes of the cofaces of any of its
// trees: the sum is a class contained in the differential, and a class
// contained in another is that class (GodementClassInclusion).
var GodementDifferentialRepresentative = godementDifferentialRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialRepresentative", Key: "prop_2349835855b33884",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
			"∀τ:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))).",
		Hypotheses: []string{"module_on(R,«term»)", "τ∈γ", "«diff»∈«term».carrier",
			"∀j:num. j∈0 .. n+1 ⇒ «cofaceClass»(τ,j)∈«term».carrier"},
		Conclusion: "«diff»=«sum»(τ)",
		Abbrev: Abbrev{
			{Name: "term", Text: "godement_module(R,C,X,P,a,F,res,n+1,U)"},
			{Name: "sign", Text: "λi:num. alternating_sign(R.one,R.neg,i)"},
			{Name: "cofaceClass", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λj:num. " +
				"    godement_class(R,C,X,P,a,F,res,n+1,U,godement_coface(U,j,t))"},
			{Name: "signed", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). λj:num. " +
				"    «term».smul(«sign»(j),«cofaceClass»(t,j))"},
			{Name: "sum", Text: "λt:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). " +
				"    module_sum(«term».add,«term».zero,0 .. n+1,«signed»(t))"},
			{Name: "diff", Text: "godement_differential(R,C,X,P,a,F,res,n,U,γ)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		γ *Expr[treeClass],
		τ *Expr[germTree],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the successor class module",
			"the chosen representative",
			"the differential is a class",
			"the coface classes")
		n1 := b.TermAs[Nat]("n+1")
		indices := b.TermAs[Set[Nat]]("0 .. n+1")
		terms := b.TermAs[Fun[Nat, treeClass]]("«signed»(τ)")
		finite := b.Have(
			"the indices of the differential form a finite interval",
			"finite(0 .. n+1)",
			By(num_segment.Finite.At(b.TermAs[Nat]("0"), n1)))
		signs := b.Have(
			"the alternating signs belong to the ring",
			"∀j:num. «sign»(j)∈R.carrier",
			By(comm_ring.AlternatingSignIn.Read(module.RingOn.Read(h[0]))))
		signed := b.Have(
			"every signed summand belongs to the successor class module",
			"∀j:num. j∈0 .. n+1 ⇒ «signed»(τ,j)∈«term».carrier",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				c.Show(
					"the successor class module is closed under scalar multiplication",
					By(
						c.Assume(),
						signs.At(j),
						h[3].At(j),
						module.SmulIn.Read(h[0]).AsFact().At(
							c.TermAs[B]("«sign»(j)"), c.TermAs[treeClass]("«cofaceClass»(τ,j)"))))
			}))
		sumClass := b.Have(
			"the candidate sum is a class in the successor module",
			"«sum»(τ)∈«term».carrier",
			By(finite, signed, module.ModuleSumIn.Read(h[0]).AsFact().At(indices, terms)))
		nested := b.Have(
			"the candidate sum is a subset of the differential union",
			"«sum»(τ) ⊆ «diff»",
			Simp(Fwd(GodementDifferentialDef), Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				c.FixAs[germTree]("w")
				in := c.Assume()
				member := c.Have(
					"the chosen representative supplies a class containing w",
					"∃t:(prod(num,num→prod(I,Z))→prod(A,prod(Z,D))). t∈γ ∧ w∈«sum»(t)",
					Derive(func(d *Argument) {
						d.Take(τ)
						d.Show(
							"the candidate class is the sum at the chosen tree",
							By(in, h[1]))
					}))
				c.Show(
					"the candidate class belongs to the family forming the union",
					BySets(member))
			}))
		b.Show(
			"containment of these two classes gives equality",
			By(
				h[0],
				h[2],
				sumClass,
				nested,
				godement_trees.GodementClassInclusion.At(R, C, X, P, a, F, res, n1, U,
					b.TermAs[treeClass]("«sum»(τ)"), b.TermAs[treeClass]("«diff»"))))
	}),
})}

// godementClassPackedZero detects zero on the active coordinate of a supported section.
var godementClassPackedZero = godementClassPackedZeroThm{family.Add(registry.ProofEntry{
	Name: "godementClassPackedZero",
	Key:  "prop_3a01357555994e90",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Conclusion: "«pack»(n,s)=«Q».zero ⇔ s=«level»(n,U).zero",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«level»(k,U).zero)"},
		},
	}, func(
		b *Argument,
		_ *Expr[RingOps[B]],
		_ *Expr[CategoryOps[A, M]],
		_ *Expr[Set[I]],
		_ *Expr[Fun3[I, A, Z, Bool]],
		_ *Expr[Fun3[I, M, Z, Z]],
		_ *Arrow[A, ModuleOps[B, D]],
		_ *Arrow2[M, D, D],
		_ *Expr[Nat],
		_ *Expr[A],
		_ *Expr[treeClass],
	) {
		b.Iff()
		b.Forward(
			"equality of cochains implies equality in degree n",
			func(c *Argument, eq Fact) {
				value := c.Simplified(
					eq,
					Fwd(GodementComplexDef),
					Fwd(cochain_complex.SupportedComplexDef),
					Fwd(chain_complex.ComplexZeroDef))
				c.Show(
					"evaluate at the degree of the insertion",
					By(value))
			})
		b.Backward(
			"inserting zero gives the zero family",
			func(c *Argument, zero Fact) {
				c.Do(Funext())
				c.FixAs[Nat]("m")
				c.Cases(c.Term("m=n"))
				c.When(
					"the active entry is the inserted zero",
					func(d *Argument, on Fact) {
						d.Show(
							"evaluate the inserted zero at degree n",
							Simp(
								Fwd(GodementComplexDef),
								Fwd(cochain_complex.SupportedComplexDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(on),
								Fwd(zero)),
							Basic())
					})
				c.Otherwise(
					"every off-degree entry is zero by definition",
					func(d *Argument, off Fact) {
						d.Show(
							"evaluate the inactive entry",
							Simp(
								Fwd(GodementComplexDef),
								Fwd(cochain_complex.SupportedComplexDef),
								Fwd(chain_complex.ComplexZeroDef),
								Fwd(off)),
							Basic())
					})
			})
	}),
})}

// GodementClassPackedCocycle characterizes cocycles by the differential on their active class.
var GodementClassPackedCocycle = godementClassPackedCocycleThm{family.Add(registry.ProofEntry{
	Name: "GodementClassPackedCocycle",
	Key:  "prop_7e609e5e27402b0e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{"s∈«level»(n,U).carrier"},
		Conclusion: "«pack»(n,s)∈cocycles(«Q»,n) ⇔ «d»(n,U,s)=«level»(n+1,U).zero",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "d", Text: "godement_differential(R,C,X,P,a,F,res)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«level»(k,U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		_ *Expr[treeClass],
		in Fact,
	) {
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		gamma := b.TermAs[cochainTreeFamily]("«pack»(n,s)")
		inTerm := b.Have(
			"the inserted carrier section is a complex term",
			"«pack»(n,s)∈«Q».terms(n)",
			By(
				in,
				At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma),
				chain_complex.ComplexModuleDef.At(Q, n),
				module_record.ModCarrierDef))
		packed := b.Have(
			"the differential inserts the active result at the next degree",
			"«Q».d(n,«pack»(n,s))=«pack»(n+1,«d»(n,U,s))",
			By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma)))
		zeroIff := At(
			godementClassPackedZero,
			R,
			C,
			X,
			P,
			a,
			F,
			res,
			b.TermAs[Nat]("n+1"),
			U,
			b.TermAs[treeClass]("«d»(n,U,s)"))
		termZero := b.Have(
			"the packed differential is zero precisely when its active class is zero",
			"«Q».d(n,«pack»(n,s))=«Q».zero ⇔ «d»(n,U,s)=«level»(n+1,U).zero",
			Simp(Fwd(packed)),
			By(zeroIff))
		cocycleRead := b.Have(
			"cocycle membership of the inserted term is its vanishing differential",
			"«pack»(n,s)∈cocycles(«Q»,n) ⇔ «Q».d(n,«pack»(n,s))=«Q».zero",
			By(
				inTerm,
				cochain_complex.CocyclesKernel.At(Q, n),
				group_homomorphism.InKernel.At(
					b.TermAs[cochainTreeFamily]("«Q».zero"),
					b.TermAs[Set[cochainTreeFamily]]("«Q».terms(n)"),
					b.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«Q».d(n)"),
					gamma)))
		b.Show(
			"combine the two characterizations",
			Simp(Fwd(cocycleRead), Fwd(termZero)),
			Basic())
	}),
})}

// GodementClassCoboundaryTwice reads the square-zero law on the section classes.
var GodementClassCoboundaryTwice = godementClassCoboundaryTwiceThm{family.Add(registry.ProofEntry{
	Name: "GodementClassCoboundaryTwice",
	Key:  "prop_6aa01cd4e23fb471",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))).",
		Hypotheses: []string{"cochain_complex(R,«Q»)", "s∈«level»(n,U).carrier"},
		Conclusion: "«d»(n+1,U,«d»(n,U,s))=«level»(n+1+1,U).zero",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "d", Text: "godement_differential(R,C,X,P,a,F,res)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«level»(k,U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		_ *Expr[treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the section complex",
			"the active carrier section")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		gamma := b.TermAs[cochainTreeFamily]("«pack»(n,s)")
		after := b.TermAs[cochainTreeFamily]("«Q».d(n,«pack»(n,s))")
		next := b.TermAs[Nat]("n+1")
		nextNext := b.TermAs[Nat]("n+1+1")
		inTerm := b.Have(
			"the inserted section belongs to the complex term",
			"«pack»(n,s)∈«Q».terms(n)",
			By(
				h[1],
				At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma),
				chain_complex.ComplexModuleDef.At(Q, n),
				module_record.ModCarrierDef))
		first := b.Have(
			"the first differential has the class differential in its active degree",
			"«Q».d(n,«pack»(n,s),n+1)=«d»(n,U,s)",
			By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma)))
		twice := b.Have(
			"the cochain square is zero on the inserted section",
			"«Q».d(n+1,«Q».d(n,«pack»(n,s)))=«Q».zero",
			By(inTerm, cochain_complex.CochainCoboundaryTwice.Read(h[0]).AsFact().At(n, gamma)))
		second := At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, next, after)
		packZero := b.Have(
			"the inserted result of the two class differentials is the zero cochain",
			"«pack»(n+1+1,«d»(n+1,U,«d»(n,U,s)))=«Q».zero",
			By(first, second, twice))
		b.Show(
			"read the active class of this zero cochain",
			By(
				packZero,
				At(
					godementClassPackedZero,
					R,
					C,
					X,
					P,
					a,
					F,
					res,
					nextNext,
					U,
					b.TermAs[treeClass]("«d»(n+1,U,«d»(n,U,s))"))))
	}),
})}

// GodementBoundarySection reads the boundary relation on the active coordinate of a supported cochain.
var GodementBoundarySection = godementBoundarySectionThm{family.Add(registry.ProofEntry{
	Name: "GodementBoundarySection",
	Key:  "prop_10da6154cc1ead3e",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀β:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))).",
		Hypotheses: []string{"cochain_complex(R,«Q»)", "β∈«Q».terms(n+1)"},
		Conclusion: "β∈coboundaries(«Q»,n+1) ⇔ β(n+1)∈image(«d»(n,U),«level»(n,U).carrier)",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "d", Text: "godement_differential(R,C,X,P,a,F,res)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«level»(k,U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		β *Arrow[Nat, treeClass],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the cochain complex",
			"the supported cochain")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		next := b.TermAs[Nat]("n+1")
		packedBeta := b.Have(
			"the supported cochain is determined by its active class",
			"«pack»(n+1,β(n+1))=β",
			By(h[1], At(GodementSupportedFamily, R, C, X, P, a, F, res, next, U, β)))
		boundaries := cochain_complex.CoboundariesSucc.Read(h[0]).AsFact().At(n)
		cochainImage := set_basic.InImage.At(
			b.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«Q».d(n)"),
			b.TermAs[Set[cochainTreeFamily]]("«Q».terms(n)"),
			β)
		classImage := set_basic.InImage.At(b.TermAs[Fun[treeClass, treeClass]]("«d»(n,U)"),
			b.TermAs[Set[treeClass]]("«level»(n,U).carrier"), b.TermAs[treeClass]("β(n+1)"))
		b.Iff()
		b.Forward(
			"a boundary is the active image of the preceding class",
			func(c *Argument, in Fact) {
				gamma, lift := c.ObtainAs[cochainTreeFamily](
					"take a cochain lifting the boundary",
					"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β=«Q».d(n,γ) ∧ γ∈«Q».terms(n)",
					By(in, boundaries, cochainImage))
				read := c.Have(
					"the preceding cochain has its active coordinate in the carrier",
					"γ(n)∈«level»(n,U).carrier",
					By(lift, At(GodementSupportedFamily, R, C, X, P, a, F, res, n, U, gamma)))
				coordinate := c.Have(
					"the differential reads the active coordinate",
					"«Q».d(n,γ,n+1)=«d»(n,U,γ(n))",
					By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma)))
				active := c.Have(
					"the inserted differential gives the boundary on its active coordinate",
					"β(n+1)=«d»(n,U,γ(n))",
					By(lift, coordinate))
				witness := c.Have(
					"the active class of the lifting cochain witnesses the image",
					"∃s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). β(n+1)=«d»(n,U,s) ∧ s∈«level»(n,U).carrier",
					Derive(func(d *Argument) {
						d.Take(d.TermAs[treeClass]("γ(n)"))
						d.Show(
							"the active value is in the carrier and has the right image",
							By(read, active))
					}))
				c.Show(
					"the active boundary is in the indicated image",
					By(witness, classImage))
			})
		b.Backward(
			"a class preimage gives a cochain boundary after insertion",
			func(c *Argument, in Fact) {
				_, lift := c.ObtainAs[treeClass](
					"choose a class mapping to the active value",
					"∃s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). β(n+1)=«d»(n,U,s) ∧ s∈«level»(n,U).carrier",
					By(in, classImage))
				gamma := c.TermAs[cochainTreeFamily]("«pack»(n,s)")
				supported := c.Have(
					"the inserted preimage is a cochain in the preceding degree",
					"«pack»(n,s)∈«Q».terms(n)",
					By(
						lift,
						At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma),
						chain_complex.ComplexModuleDef.At(Q, n),
						module_record.ModCarrierDef))
				differential := c.Have(
					"the differential of the new cochain inserts the active image",
					"«Q».d(n,«pack»(n,s))=«pack»(n+1,«d»(n,U,s))",
					Funext(),
					Derive(func(e *Argument) {
						e.FixAs[Nat]("m")
						e.Show(
							"evaluate the packed differential at this coordinate",
							By(At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, gamma)))
					}))
				image := c.Have(
					"the differential of the inserted preimage is the original supported cochain",
					"β=«Q».d(n,«pack»(n,s))",
					By(lift, packedBeta, differential))
				witness := c.Have(
					"the inserted preimage witnesses the cochain image",
					"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). β=«Q».d(n,γ) ∧ γ∈«Q».terms(n)",
					Derive(func(d *Argument) {
						d.Take(gamma)
						d.Show(
							"use the supported cochain just constructed",
							By(image, supported))
					}))
				c.Show(
					"this is a boundary by the successor formula",
					By(witness, cochainImage, boundaries))
			})
	}),
})}

// GodementSupportedFamily recovers a cochain from the class in its support degree.
var GodementSupportedFamily = godementSupportedFamilyThm{family.Add(registry.ProofEntry{
	Name: "GodementSupportedFamily",
	Key:  "prop_5d4d6df1cd665053",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A. " +
			"∀γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))).",
		Hypotheses: []string{"γ∈«Q».terms(n)"},
		Conclusion: "γ(n)∈«level»(n,U).carrier ∧ «pack»(n,γ(n))=γ",
		Abbrev: Abbrev{
			{Name: "level", Text: "godement_module(R,C,X,P,a,F,res)"},
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«level»(k,U).zero)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		γ *Arrow[Nat, treeClass],
		in Fact,
	) {
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		data := b.Have(
			"the cochain has a carrier class in degree n and zeros elsewhere",
			"γ(n)∈«level»(n,U).carrier ∧ (∀m:num. m≠n ⇒ γ(m)=«level»(m,U).zero)",
			By(
				in,
				At(GodementCochainCoordinates, R, C, X, P, a, F, res, U, n, γ),
				chain_complex.ComplexModuleDef.At(Q, n),
				module_record.ModCarrierDef))
		parts := b.Conjuncts(
			data,
			"the active class",
			"the off-degree zeros")
		b.Do(SplitConj(
			Case(
				"the active class belongs to its carrier",
				By(parts[0])),
			Case(
				"the cochain is the insertion of its active class",
				Derive(func(c *Argument) {
					c.Do(Funext())
					m := c.FixAs[Nat]("m")
					c.Show(
						"the inserted family has the same active entry and the same zeros",
						By(parts[1].At(m)))
				}))))
	}),
})}

// GodementCycleSectionMap identifies the linear evaluation on cocycles and its surjectivity onto the class kernel.
var GodementCycleSectionMap = godementCycleSectionMapThm{family.Add(registry.ProofEntry{
	Name: "GodementCycleSectionMap",
	Key:  "prop_7fa209a5ecaec8d",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"cochain_complex(R,«Q»)",
			"module_homomorphism(R,«godementTerm»(n,U),«godementTerm»(n+1,U),«godementDifferential»(n,U))",
		},
		Conclusion: "module_homomorphism(R,«cycleCochains»,«godementCycleSheaf»(n,U),«read») ∧ " +
			"image(«read»,«cycleCochains».carrier)=«godementCycleSheaf»(n,U).carrier",
		Abbrev: Abbrev{
			{Name: "Q", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "pack", Text: "λm:num. λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=m,s,«godementTerm»(k,U).zero)"},
			{Name: "cycleCochains", Text: "restrict_module(complex_module(«Q»,n),cocycles(«Q»,n))"},
			{Name: "read", Text: "λγ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). γ(n)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		given Fact,
	) {
		h := b.Conjuncts(
			given,
			"the Godement section complex",
			"the differential between term modules")
		Q := b.TermAs[chain_complex.ComplexOps[B, cochainTreeFamily]]("«Q»")
		Qn := b.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«Q»,n)")
		M := b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n,U)")
		N := b.TermAs[ModuleOps[B, treeClass]]("«godementTerm»(n+1,U)")
		Zs := b.TermAs[Set[treeClass]]("«godementCycles»(n,U)")
		Zc := b.TermAs[Set[cochainTreeFamily]]("cocycles(«Q»,n)")
		f := b.TermAs[Fun[cochainTreeFamily, treeClass]]("«read»")
		differential := b.TermAs[Fun[treeClass, treeClass]]("«godementDifferential»(n,U)")
		ev := b.Have(
			"evaluation at the active degree is linear",
			"module_homomorphism(R,complex_module(«Q»,n),«godementTerm»(n,U),«read»)",
			By(
				h[0],
				module_homomorphism.HomSource.Read(h[1]),
				At(GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U),
				module_homomorphism.ModuleIsomorphismDef.At(R, Qn, M, f)))
		left := b.Have(
			"the cocycles form a submodule of the complex term",
			"submodule(R,complex_module(«Q»,n),cocycles(«Q»,n))",
			By(cochain_complex.CocyclesSubmodule.Read(h[0]).AsFact().At(n)))
		right := b.Have(
			"the cycle sections form a submodule of the active term",
			"submodule(R,«godementTerm»(n,U),«godementCycles»(n,U))",
			By(h[1], module_homomorphism.KernelSubmodule.At(R, M, N, differential)))
		into := b.Have(
			"evaluation carries cocycles to cycle sections",
			Statement{
				Binders: "∀γ:(num → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))).",
				Hypotheses: []string{
					"γ ∈ cocycles(«Q», n)",
				},
				Conclusion: "γ(n) ∈ «godementCycles»(n,U)",
			},
			Derive(func(c *Argument) {
				gamma := c.FixAs[cochainTreeFamily]("γ")
				in := c.Assume()
				term := c.Have(
					"the cocycle is in the original degree",
					"γ∈«Q».terms(n)",
					BySets(in, cochain_complex.CocyclesDef.At(Q, n)))
				read := c.Have(
					"the active entry is in the class carrier and reconstructs the cochain",
					"γ(n)∈«godementTerm»(n,U).carrier ∧ «pack»(n,γ(n))=γ",
					By(term, At(GodementSupportedFamily, R, C, X, P, a, F, res, n, U, gamma)))
				class := c.TermAs[treeClass]("γ(n)")
				killed := c.Have(
					"the active differential is zero",
					"«godementDifferential»(n,U,γ(n))=«godementTerm»(n+1,U).zero",
					By(in, read, At(GodementClassPackedCocycle, R, C, X, P, a, F, res, n, U, class)))
				c.Show(
					"these two conditions define the class kernel",
					By(
						read,
						killed,
						group_homomorphism.InKernel.At(
							c.TermAs[treeClass]("«godementTerm»(n+1,U).zero"),
							c.TermAs[Set[treeClass]]("«godementTerm»(n,U).carrier"),
							differential,
							class)))
			}))
		linear := b.Have(
			"restrict evaluation to the cocycle modules",
			"module_homomorphism(R,«cycleCochains»,«godementCycleSheaf»(n,U),«read»)",
			By(ev, left, right, into, module_homomorphism.HomRestrict.At(R, Qn, M, f, Zc, Zs)))
		onto := b.Have(
			"evaluation maps the cocycle carrier onto all cycle classes",
			"image(«read»,«cycleCochains».carrier)=«godementCycleSheaf»(n,U).carrier",
			Simp(Fwd(module_record.RestrictModuleDef), Fwd(module_record.ModCarrierDef)),
			Derive(func(c *Argument) {
				members := c.Have(
					"membership in the image amounts to membership in the class kernel",
					"∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). "+
						"    s∈image(«read»,cocycles(«Q»,n)) ⇔ s∈«godementCycles»(n,U)",
					Derive(func(d *Argument) {
						s := d.FixAs[treeClass]("s")
						imageLaw := set_basic.InImage.At(f, Zc, s)
						d.Iff()
						d.Forward(
							"every evaluated cocycle is in the class kernel",
							func(e *Argument, in Fact) {
								gamma, rep := e.ObtainAs[cochainTreeFamily](
									"choose the evaluated cocycle",
									"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). s=γ(n) ∧ γ∈cocycles(«Q»,n)",
									By(in, imageLaw))
								e.Show(
									"apply the map into the class kernel",
									By(rep, into.At(gamma)))
							})
						d.Backward(
							"the insertion of a cycle class is a cocycle preimage",
							func(e *Argument, in Fact) {
								class := e.Have(
									"the class belongs to the term and has zero differential",
									"s∈«godementTerm»(n,U).carrier ∧ «godementDifferential»(n,U,s)=«godementTerm»(n+1,U).zero",
									By(
										in,
										group_homomorphism.InKernel.At(e.TermAs[treeClass]("«godementTerm»(n+1,U).zero"),
											e.TermAs[Set[treeClass]]("«godementTerm»(n,U).carrier"), differential, s)))
								witness := e.Have(
									"the insertion supplies a preimage of the class",
									"∃γ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). s=γ(n) ∧ γ∈cocycles(«Q»,n)",
									Derive(func(g *Argument) {
										g.Take(g.TermAs[cochainTreeFamily]("«pack»(n,s)"))
										g.Show(
											"apply the supported cocycle characterization",
											By(class, At(GodementClassPackedCocycle, R, C, X, P, a, F, res, n, U, s)))
									}))
								e.Show(
									"evaluation has the specified image",
									By(witness, imageLaw))
							})
					}))
				c.Show(
					"the carriers agree by extensionality",
					By(members, set_basic.Extension.At(c.TermAs[Set[treeClass]]("image(«read»,cocycles(«Q»,n))"), Zs)))
			}))
		b.Show(
			"evaluation is linear and onto the cycle sections",
			By(linear, onto))
	}),
})}

// GodementDifferentialLinear is the direct class differential read from the supported cochain differential.
var GodementDifferentialLinear = godementDifferentialLinearThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialLinear",
	Key:  "prop_9534b91055323cc8",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num. " +
			"∀U:A.",
		Hypotheses: []string{
			"coverage(C,J)",
			"«sitePoints»",
			"module_site_presheaf(R,C,F,res)",
			"U∈C.objects",
		},
		Conclusion: "module_homomorphism(R,«levels»(n,U),«levels»(n+1,U),«direct»)",
		Abbrev: Abbrev{
			{Name: "levels", Text: "λk:num. λW:A. godement_module(R,C,X,P,a,F,res,k,W)"},
			{Name: "restrictions", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "complex", Text: "godement_complex(R,C,X,P,a,F,res,U)"},
			{Name: "pack", Text: "λs:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). λk:num. " +
				"    COND(k=n,s,«levels»(k,U).zero)"},
			{Name: "evaluate", Text: "λγ:(num→set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D))))). γ(n+1)"},
			{Name: "direct", Text: "godement_differential(R,C,X,P,a,F,res,n,U)"},
		},
	}, func(
		b *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		U *Expr[A],
		h Fact,
	) {
		hs := b.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf",
			"the object")
		cc := b.Have(
			"the section complex is a cochain complex",
			"cochain_complex(R,«complex»)",
			By(hs[0], hs[1], hs[2], hs[3], At(GodementComplexes, R, C, J, X, P, a, F, res, U)))
		next := b.TermAs[Nat]("n+1")
		currentLevel := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«levels»(n)")
		currentRestriction := b.TermAs[Fun2[M, treeClass, treeClass]]("«restrictions»(n)")
		current := b.Have(
			"the source term is a module",
			"module_on(R,«levels»(n,U))",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[3],
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, n),
				site.ModuleSheafPresheaf.At(R, C, J, currentLevel, currentRestriction),
				site.ModulePresheafModule.At(R, C, currentLevel, currentRestriction, U)))
		followingLevel := b.TermAs[Fun[A, ModuleOps[B, treeClass]]]("«levels»(n+1)")
		followingRestriction := b.TermAs[Fun2[M, treeClass, treeClass]]("«restrictions»(n+1)")
		following := b.Have(
			"the target term is a module",
			"module_on(R,«levels»(n+1,U))",
			By(
				hs[0],
				hs[1],
				hs[2],
				hs[3],
				At(godement_terms.GodementLevelsSheaves, R, C, J, X, P, a, F, res, next),
				site.ModuleSheafPresheaf.At(R, C, J, followingLevel, followingRestriction),
				site.ModulePresheafModule.At(R, C, followingLevel, followingRestriction, U)))
		L := b.TermAs[ModuleOps[B, treeClass]]("«levels»(n,U)")
		N := b.TermAs[ModuleOps[B, treeClass]]("«levels»(n+1,U)")
		Lv := b.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«complex»,n)")
		Nv := b.TermAs[ModuleOps[B, cochainTreeFamily]]("complex_module(«complex»,n+1)")
		pack := b.TermAs[Fun[treeClass, cochainTreeFamily]]("«pack»")
		eval := b.TermAs[Fun[cochainTreeFamily, treeClass]]("«evaluate»")
		d := b.TermAs[Fun[cochainTreeFamily, cochainTreeFamily]]("«complex».d(n)")
		packed := b.Have(
			"inserting a class into the supported term is linear",
			"module_homomorphism(R,«levels»(n,U),complex_module(«complex»,n),«pack»)",
			By(cc, current, At(GodementDegreeEvaluation, R, C, X, P, a, F, res, n, U)))
		evaluated := b.Have(
			"evaluating a supported family in the next term is linear",
			"module_homomorphism(R,complex_module(«complex»,n+1),«levels»(n+1,U),«evaluate»)",
			By(
				cc,
				following,
				At(GodementDegreeEvaluation, R, C, X, P, a, F, res, next, U),
				module_homomorphism.ModuleIsomorphismDef.At(R, Nv, N, eval)))
		coboundary := b.Have(
			"the cochain differential is linear",
			"module_homomorphism(R,complex_module(«complex»,n),complex_module(«complex»,n+1),«complex».d(n))",
			By(cochain_complex.CochainCoboundaryHom.Read(cc).AsFact().At(n)))
		chain := b.Have(
			"packing followed by the cochain differential is linear",
			"module_homomorphism(R,«levels»(n,U),complex_module(«complex»,n+1),«complex».d(n) ∘ «pack»)",
			By(packed, coboundary, module_homomorphism.HomCompose.At(R, L, Lv, Nv, pack, d)))
		composite := b.Have(
			"packing, applying the differential, and evaluating is linear",
			"module_homomorphism(R,«levels»(n,U),«levels»(n+1,U),«evaluate» ∘ («complex».d(n) ∘ «pack»))",
			By(
				chain,
				evaluated,
				module_homomorphism.HomCompose.At(R, L, Nv, N,
					b.TermAs[Fun[treeClass, cochainTreeFamily]]("«complex».d(n) ∘ «pack»"), eval)))
		formula := b.Have(
			"the composite is the direct differential",
			"«evaluate» ∘ («complex».d(n) ∘ «pack»)=«direct»",
			Simp(
				Fwd(functions.ComposeApply),
				Fwd(GodementComplexDef),
				Fwd(cochain_complex.SupportedComplexDef),
				Fwd(chain_complex.ComplexDifferentialDef)),
			Basic())
		b.Show(
			"the direct differential is linear",
			By(composite, formula))
	}),
})}

// GodementDifferentialSheafMap combines linearity and restriction compatibility for the direct differential.
var GodementDifferentialSheafMap = godementDifferentialSheafMapThm{family.Add(registry.ProofEntry{
	Name: "GodementDifferentialSheafMap",
	Key:  "prop_6cb34bcaaf32e035",
	Build: family.Theorem(Statement{
		Binders: "∀R:ring_ops(B). " +
			"∀C:category_ops(A,M). " +
			"∀J:(A→set(set(M))). " +
			"∀X:set(I). " +
			"∀P:(I→A→set(Z)). " +
			"∀a:(I→M→Z→Z). " +
			"∀F:(A→module_ops(B,D)). " +
			"∀res:(M→D→D). " +
			"∀n:num.",
		Hypotheses: []string{"coverage(C,J)", "«sitePoints»", "module_site_presheaf(R,C,F,res)",
			"∀f:M. ∀s:set((prod(num,num→prod(I,Z))→prod(A,prod(Z,D)))). " +
				"    f∈C.morphisms ∧ s∈«levels»(n,C.target(f)).carrier ⇒ " +
				"    «directAt»(C.source(f),«restrictions»(n,f,s))=«restrictions»( " +
				"        n+1,f,«directAt»(C.target(f),s))"},
		Conclusion: "site_sheaf_map( " +
			"    R,C,«levels»(n),«restrictions»(n),«levels»(n+1),«restrictions»(n+1),«directAt»)",
		Abbrev: Abbrev{
			{Name: "levels", Text: "λk:num. λW:A. godement_module(R,C,X,P,a,F,res,k,W)"},
			{Name: "restrictions", Text: "godement_restriction(R,C,X,P,a,F,res)"},
			{Name: "directAt", Text: "godement_differential(R,C,X,P,a,F,res,n)"},
		},
	}, func(
		arg *Argument,
		R *Expr[RingOps[B]],
		C *Expr[CategoryOps[A, M]],
		J *Arrow2[A, Set[M], Bool],
		X *Expr[Set[I]],
		P *Expr[Fun3[I, A, Z, Bool]],
		a *Expr[Fun3[I, M, Z, Z]],
		F *Arrow[A, ModuleOps[B, D]],
		res *Arrow2[M, D, D],
		n *Expr[Nat],
		h Fact,
	) {
		hs := arg.Conjuncts(
			h,
			"the coverage",
			"each index is a point",
			"the coefficient presheaf",
			"compatibility with restriction")
		linear := arg.Have(
			"the differential is linear over every object",
			"∀W:A. W∈C.objects ⇒ module_homomorphism(R,«levels»(n,W),«levels»(n+1,W),«directAt»(W))",
			Derive(func(c *Argument) {
				W := c.FixAs[A]("W")
				c.Show(
					"read linearity of the direct differential",
					By(hs[0], hs[1], hs[2], c.Assume(), At(GodementDifferentialLinear, R, C, J, X, P, a, F, res, n, W)))
			}))
		arg.Show(
			"the differential gives a morphism of the degree terms",
			Simp(Fwd(site.SiteSheafMapDef)),
			By(linear, hs[3]))
	}),
})}
