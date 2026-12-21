package tensor_scalar_extension

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// ScalarRestrictionDegreeBound — when matrices with entries in a finite extension E of K carry a
// tensor U over K to a tensor T over K, a spectral point over K takes at T at most [E:K]^|J| times its
// value at U. Expand the entries of the matrices in a basis of E over K: the weight of the matrices
// then expands over the selections of one basis vector at each site. A K-linear retraction π of L onto
// K fixes the coefficients of T and moves each product of selected basis vectors into K, where it is
// absorbed into the coordinate matrices at one chosen site. Each selection thereby gives a
// restriction of U over K, T is the coefficientwise sum of these [E:K]^|J| restrictions, and
// subadditivity and monotonicity of the spectral point give the bound.
var ScalarRestrictionDegreeBound = scalarRestrictionDegreeBoundThm{family.Add(registry.ProofEntry{
	Name: "ScalarRestrictionDegreeBound",
	Key:  "prop_f0dea6a14a860f0e",
	Build: family.Sections(Statement{
		Binders: "∀L:field_on(A). " +
			"∀K E:set(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀f:(site_tensor(A, B) → real). " +
			"∀M:(B → (num → num) → (num → num) → A).",
		Hypotheses: []string{
			"subfield(L, K)",
			"subfield(L, E)",
			"K ⊆ E",
			"finite_extension(L, K, E)",
			"J ≠ ∅",
			"site_tensor_on(«baseRing», J, T)",
			"site_tensor_on(«baseRing», J, U)",
			"asymptotic_spectrum(«baseRing», J, f)",
			"∀s:B. ∀v u:(num → num). M(s, v, u) ∈ E",
			"∀y:(B → num → num). " +
				"    y ∈ «Words»(J, T.labels) ⇒ T.coeff(y) = «MatrixCoeff»(field_ring(L), J, U, M, y)",
		},
		Conclusion: "f(T) ≤ &(extension_degree(L, K, E) ^ card(J)) * f(U)",
		Abbrev: Abbrev{
			// The ring of K: the operations of L on the elements of K.
			{Name: "baseRing", Text: "restrict_ring(field_ring(L), K)"},
			// L as a module over itself.
			{Name: "ambientModule", Text: "regular_module(field_ring(L))"},
			// The elements of E in that module, a vector space over K.
			{Name: "extensionModule", Text: "restrict_module(regular_module(field_ring(L)), E)"},
			// The elements of K in that module, where the retraction π lands.
			{Name: "baseModule", Text: "restrict_module(regular_module(field_ring(L)), K)"},
			// The indices of a basis of E over K, the numbers below [E:K].
			{Name: "basisIndices", Text: "{i:num | i < extension_degree(L, K, E)}"},
			// The selections of one basis index at each site of J.
			{Name: "selections", Text: "indexed_functions(J, λs:B. 0, λs:B. «basisIndices»)"},
			// The tensor with the labels of T whose coefficient at a word of T is the one the matrices N carry
			// from U, and zero elsewhere.
			{Name: "Carried", Text: "λR:ring_ops(A). " +
				"λJ:set(B). " +
				"λT U:site_tensor(A, B). " +
				"λN:(B → (num → num) → (num → num) → A). " +
				"    site_tensor_of(T.labels, " +
				"        λy:(B → num → num). " +
				"            COND(y ∈ «Words»(J, T.labels), «MatrixCoeff»(R, J, U, N, y), R.zero))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		expansion := expandedWeights(ctx)
		absorbed := absorbedScalarWeight(ctx)
		projection := retractedCoefficient(ctx)
		carried := carriedRestriction(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			L field.FieldFact[on.L],
			K, E *Expr[Set[A]],
			J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]],
			f *Arrow[SiteTensor[A, B], Real],
			M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
			baseSubfield, extensionSubfield, baseInExtension, finiteExtension, nonempty, onT, onU, spectrum, entriesInE,
			carries Fact,
		) {
			fieldL := a.TermAs[FieldOps[A]]("L")
			ambient := a.TermAs[RingOps[A]]("field_ring(L)")
			base := a.TermAs[RingOps[A]]("«baseRing»")
			degree := a.TermAs[Nat]("extension_degree(L, K, E)")
			indices := a.TermAs[Set[Nat]]("«basisIndices»")
			selections := a.TermAs[Set[Fun[B, Nat]]]("«selections»")
			ambientRing := a.Have(
				"the ring of L is commutative",
				"comm_ring_on(field_ring(L))",
				By(L, field.RingOn.At(fieldL)))
			baseRing := a.Have(
				"so is the ring of K",
				"comm_ring_on(«baseRing»)",
				By(L, baseSubfield, field.SubfieldCommRing.At(fieldL, K)))
			baseFields := a.Have(
				"the ring of K has carrier K and the operations of L",
				"«baseRing».carrier = K ∧ "+
					"«baseRing».add = field_ring(L).add ∧ "+
					"«baseRing».zero = field_ring(L).zero ∧ "+
					"«baseRing».mul = field_ring(L).mul ∧ "+
					"«baseRing».one = field_ring(L).one",
				By(
					module_record.RestrictRingDef.At(ambient, K),
					module_record.RingCarrierDef,
					module_record.RingAddDef,
					module_record.RingZeroDef,
					module_record.RingMulDef,
					module_record.RingOneDef))
			baseInAmbient := a.Have(
				"K lies in L",
				"K ⊆ field_ring(L).carrier",
				By(
					baseSubfield,
					field.SubfieldSubset.At(fieldL, K),
					field.FieldRingDef.At(fieldL),
					module_record.RingCarrierDef))
			extensionInAmbient := a.Have(
				"so does E",
				"E ⊆ field_ring(L).carrier",
				By(
					extensionSubfield,
					field.SubfieldSubset.At(fieldL, E),
					field.FieldRingDef.At(fieldL),
					module_record.RingCarrierDef))
			finiteJ := a.Have(
				"there are finitely many sites",
				"finite(J)",
				By(onT, site_tensor.OnFinite.At(base, J, T)))
			finiteIndices := a.Have(
				"there are finitely many basis indices",
				"finite(«basisIndices»)",
				By(num_segment.FiniteBelowStrict.At(degree)))
			site, atSite := a.ObtainAs[B](
				"choose a site a",
				"∃a:B. a ∈ J",
				BySets(Normalized, nonempty),
				Named("a"))
			e, basis := a.ObtainAs[Fun[Nat, A]](
				"choose a basis e of E over K, indexed by the numbers below [E:K]",
				"∃e:(num → A). indexed_module_basis(«baseRing», «extensionModule», extension_degree(L, K, E), e)",
				By(
					L,
					baseSubfield,
					extensionSubfield,
					baseInExtension,
					finiteExtension,
					field_extension.DegreeIndexedBasis.At(fieldL, K, E)),
				Named("e"))
			π, retraction := a.ObtainAs[Fun[A, A]](
				"choose a K-linear retraction π of L onto K",
				"∃π:(A → A). "+
					"    module_homomorphism(«baseRing», «ambientModule», «baseModule», π) ∧ (∀c:A. c ∈ K ⇒ π(c) = c)",
				By(L, baseSubfield, field_extension.SubfieldRetraction.At(fieldL, K)),
				Named("π"))
			retracts := a.Conjuncts(
				retraction,
				"π is linear over K",
				"π fixes K")
			linear, fixesK := retracts[0], retracts[1]
			c, cDef := a.LetAs[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]](
				"c",
				"λi:num. λs:B. λv u:(num → num). "+
					"    module_basis_coordinates(«baseRing», "+
					"        «extensionModule», "+
					"        image(e, «basisIndices»), "+
					"        M(s, v, u), "+
					"        e(i))")
			entries := a.Have(
				"each entry of M is the sum of the basis vectors scaled by its coordinates, which lie in K",
				"∀s:B. ∀v u:(num → num). "+
					"    (∀i:num. c(i, s, v, u) ∈ K) ∧ "+
					"    module_sum(field_ring(L).add, "+
					"        field_ring(L).zero, "+
					"        «basisIndices», "+
					"        λi:num. field_ring(L).mul(c(i, s, v, u), e(i))) = "+
					"    M(s, v, u)",
				Derive(func(b *Argument) {
					s := b.FixAs[B]("s")
					v := b.FixAs[Fun[Nat, Nat]]("v")
					u := b.FixAs[Fun[Nat, Nat]]("u")
					b.Show(
						"expand the entry M(s, v, u) of E",
						Simp(Fwd(cDef)),
						By(
							L,
							baseSubfield,
							extensionSubfield,
							baseInExtension,
							basis,
							entriesInE.At(s, v, u),
							field_extension.ExtensionBasisExpansion.At(fieldL, K, E, degree, e, b.TermAs[A]("M(s, v, u)"))))
				}))
			coordinatesIn := a.Have(
				"the coordinates lie in L",
				"∀i:num. ∀s:B. ∀v u:(num → num). c(i, s, v, u) ∈ field_ring(L).carrier",
				BySets(Normalized, entries, baseInAmbient))
			basisIn := a.Have(
				"so do the basis vectors",
				"∀i:num. i ∈ «basisIndices» ⇒ e(i) ∈ field_ring(L).carrier",
				BySets(
					Normalized,
					basis,
					extensionInAmbient,
					At(
						linear_independence.IndexedBasisInCarrier.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()),
						base,
						a.TermAs[module_record.ModuleOps[A, A]]("«extensionModule»"),
						degree,
						e)))
			w, wDef := a.LetAs[Fun3[Fun[B, Nat], Fun2[B, Nat, Nat], Fun2[B, Nat, Nat], A]](
				"w",
				"λh:(B → num). λy z:(B → num → num). «Weight»(field_ring(L), J, λs:B. c(h(s), s), y, z)")
			products, bDef := a.LetAs[Fun[Fun[B, Nat], A]](
				"b",
				"λh:(B → num). module_sum(field_ring(L).mul, field_ring(L).one, J, λs:B. e(h(s)))")
			expanded := a.Have(
				"so each weight of M is the sum over the selections "+
					"h of the coordinate weight times the basis product",
				"∀y z:(B → num → num). "+
					"    «Weight»(field_ring(L), J, M, y, z) = "+
					"    module_sum(field_ring(L).add, "+
					"        field_ring(L).zero, "+
					"        «selections», "+
					"        λh:(B → num). field_ring(L).mul(w(h, y, z), b(h)))",
				Simp(Fwd(wDef), Fwd(bDef)),
				By(
					ambientRing,
					finiteJ,
					finiteIndices,
					basisIn,
					coordinatesIn,
					entries,
					At(expansion, ambient, J, indices, e, c, M)))
			weightsInK := a.Have(
				"each coordinate weight is a product of scalars of K, so lies in K",
				"∀h:(B → num). ∀y z:(B → num → num). w(h, y, z) ∈ K",
				Derive(func(b *Argument) {
					b.FixAs[Fun[B, Nat]]("h")
					b.FixAs[Fun2[B, Nat, Nat]]("y")
					b.FixAs[Fun2[B, Nat, Nat]]("z")
					b.Show(
						"a finite product of scalars of K",
						Simp(Fwd(wDef)),
						By(
							baseFields,
							finiteJ,
							entries,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(baseRing)),
								J,
								b.TermAs[Fun[B, A]]("λs:B. c(h(s), s, y(s), z(s))"))))
				}))
			basisProductsIn := a.Have(
				"the basis product of a selection lies in L",
				"∀h:(B → num). h ∈ «selections» ⇒ b(h) ∈ field_ring(L).carrier",
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, Nat]]("h")
					selection := b.Assume()
					picks := b.Have(
						"the selection picks a basis index at every site",
						"∀s:B. s ∈ J ⇒ h(s) ∈ «basisIndices»",
						By(
							selection,
							Where(indexed_functions.IndexedFunctionsCoordinate, "J", J).
								Where("z", b.TermAs[Fun[B, Nat]]("λs:B. 0")).
								Where("X", b.TermAs[Fun[B, Set[Nat]]]("λs:B. «basisIndices»")).
								Where("f", h)))
					b.Show(
						"a finite product of elements of L",
						Simp(Fwd(bDef)),
						By(
							finiteJ,
							basisIn,
							picks,
							At(
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(ambientRing)),
								J,
								b.TermAs[Fun[B, A]]("λs:B. e(h(s))"))))
				}))
			moduleCarriers := a.Have(
				"the regular module of L has carrier L, and its restriction to K has carrier K",
				"«ambientModule».carrier = field_ring(L).carrier ∧ «baseModule».carrier = K",
				By(
					module_record.RegularModuleDef.At(ambient),
					module_record.ModCarrierDef,
					module_record.RestrictModuleFields.At(
						a.TermAs[module_record.ModuleOps[A, A]]("«ambientModule»"), K)))
			projectedInK := a.Have(
				"π sends the basis product of a selection into K",
				"∀h:(B → num). h ∈ «selections» ⇒ π(b(h)) ∈ K",
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, Nat]]("h")
					selection := b.Assume()
					b.Show(
						"π maps L into K",
						By(
							moduleCarriers,
							selection,
							basisProductsIn.At(h),
							At(module_homomorphism.HomIn.Read(linear), b.TermAs[A]("b(h)"))))
				}))
			_, DDef := a.LetAs[Fun[Fun[B, Nat], Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]](
				"D",
				"λh:(B → num). λs:B. λv u:(num → num). "+
					"    field_ring(L).mul(COND(s = a, π(b(h)), field_ring(L).one), c(h(s), s, v, u))")
			absorbedIn := a.Have(
				"the absorbed matrices of a selection have entries in K",
				"∀h:(B → num). ∀s:B. ∀v u:(num → num). h ∈ «selections» ⇒ D(h, s, v, u) ∈ «baseRing».carrier",
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, Nat]]("h")
					s := b.FixAs[B]("s")
					v := b.FixAs[Fun[Nat, Nat]]("v")
					u := b.FixAs[Fun[Nat, Nat]]("u")
					selection := b.Assume()
					placed := b.Have(
						"the placed scalar is π(b(h)) or one, both in K",
						"COND(s = a, π(b(h)), field_ring(L).one) ∈ K",
						By(selection, projectedInK.At(h), baseFields, baseRing, comm_ring.OneIn.At(base)))
					b.Show(
						"a product of two scalars of K",
						Simp(Fwd(DDef)),
						By(
							baseFields,
							baseRing,
							placed,
							entries.At(s, v, u),
							comm_ring.MulIn.At(
								base,
								b.TermAs[A]("COND(s = a, π(b(h)), field_ring(L).one)"),
								b.TermAs[A]("c(h(s), s, v, u)"))))
				}))
			absorbedWeights := a.Have(
				"placing π(b(h)) at the site a scales the coordinate weight of h by it",
				Statement{
					Binders: "∀h:(B → num). ∀y z:(B → num → num).",
					Hypotheses: []string{
						"h ∈ «selections»",
					},
					Conclusion: "«Weight»(field_ring(L), J, D(h), y, z) = field_ring(L).mul(π(b(h)), w(h, y, z))",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, Nat]]("h")
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					z := b.FixAs[Fun2[B, Nat, Nat]]("z")
					selection := b.Assume()
					projectedIn := b.Have(
						"π(b(h)) lies in L",
						"π(b(h)) ∈ field_ring(L).carrier",
						BySets(Normalized, selection, projectedInK.At(h), baseInAmbient))
					b.Show(
						"absorb the scalar at a",
						Simp(Fwd(DDef), Fwd(wDef)),
						By(
							ambientRing,
							finiteJ,
							atSite,
							projectedIn,
							coordinatesIn,
							At(
								absorbed,
								ambient,
								J,
								site,
								b.TermAs[A]("π(b(h))"),
								b.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("λs:B. c(h(s), s)"),
								y,
								z)))
				}))
			G, GDef := a.LetAs[Fun[Fun[B, Nat], SiteTensor[A, B]]](
				"G",
				"λh:(B → num). «Carried»(«baseRing», J, T, U, D(h))")
			restrictions := a.Have(
				"each selection gives a restriction of U over K in the format of T, of value at most f(U)",
				Statement{
					Binders: "∀h:(B → num).",
					Hypotheses: []string{
						"h ∈ «selections»",
					},
					Conclusion: "site_tensor_on(«baseRing», J, G(h)) ∧ G(h).labels = T.labels ∧ f(G(h)) ≤ f(U)",
				},
				Derive(func(b *Argument) {
					h := b.FixAs[Fun[B, Nat]]("h")
					selection := b.Assume()
					restricts := b.Have(
						"the absorbed matrices carry U to G(h)",
						"site_tensor_on(«baseRing», J, G(h)) ∧ "+
							"G(h).labels = T.labels ∧ "+
							"site_restriction(«baseRing», J, G(h), U)",
						Simp(Fwd(GDef)),
						By(
							baseRing,
							onT,
							onU,
							selection,
							absorbedIn.At(h),
							At(carried, base, J, T, U, b.TermAs[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]("D(h)"))))
					b.Show(
						"a spectral point is monotone under restriction",
						By(
							restricts,
							spectrum,
							asymptotic_spectrum.SpectralMonotone.At(base, J, f, b.TermAs[SiteTensor[A, B]]("G(h)"), U)))
				}))
			finiteSelections := a.Have(
				"there are finitely many selections",
				"finite(«selections»)",
				By(
					finiteIndices,
					finiteJ,
					indexed_functions.IndexedFunctionsFinite.At(
						J,
						a.TermAs[Fun[B, Nat]]("λs:B. 0"),
						a.TermAs[Fun2[B, Nat, Bool]]("λs:B. «basisIndices»"))))
			sumOfCarried := a.Have(
				"the coefficients of T are the sums of those of the restrictions",
				"∀y:(B → num → num). "+
					"    T.coeff(y) = "+
					"    module_sum(«baseRing».add, «baseRing».zero, «selections», λh:(B → num). G(h).coeff(y))",
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[B, Nat, Nat]]("y")
					carriedCoefficients := b.Have(
						"read the coefficient of each restriction on and off the words of T",
						"∀h:(B → num). "+
							"    G(h).coeff(y) = "+
							"    COND(y ∈ «Words»(J, T.labels), «MatrixCoeff»(«baseRing», J, U, D(h), y), «baseRing».zero)",
						Simp(Fwd(GDef), Fwd(site_tensor.SiteCoeffDef)),
						Basic())
					b.Cases(b.TermAs[Bool]("y ∈ «Words»(J, T.labels)"))
					b.When(
						"on a word of T, π fixes the coefficient and the absorbed matrices give its terms",
						func(d *Argument, word Fact) {
							termwise := d.Have(
								"for each selection the inner sum is the coefficient the absorbed matrices give",
								Statement{
									Binders: "∀h:(B → num).",
									Hypotheses: []string{
										"h ∈ «selections»",
									},
									Conclusion: "module_sum(field_ring(L).add, " +
										"    field_ring(L).zero, " +
										"    «Words»(J, U.labels), " +
										"    λz:(B → num → num). " +
										"        field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z))) = " +
										"G(h).coeff(y)",
								},
								Derive(func(g *Argument) {
									h := g.FixAs[Fun[B, Nat]]("h")
									selection := g.Assume()
									g.Show(
										"the weight of the absorbed matrices is π(b(h)) times the coordinate weight",
										By(
											word,
											carriedCoefficients.At(h),
											baseFields,
											absorbedWeights.At(h),
											selection,
											finite_sum.ModuleSumCongruence.At(
												g.TermAs[Op[A]]("field_ring(L).add"),
												g.TermAs[A]("field_ring(L).zero"),
												g.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)"),
												g.TermAs[Fun[Fun2[B, Nat, Nat], A]](
													"λz:(B → num → num). field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z))"),
												g.TermAs[Fun[Fun2[B, Nat, Nat], A]](
													"λz:(B → num → num). field_ring(L).mul(«Weight»(field_ring(L), J, D(h), y, z), U.coeff(z))"))))
								}))
							d.Show(
								"π fixes the coefficient, and the absorbed matrices give the terms of its expansion",
								CalcEq(
									Leg(
										d.TermAs[A](
											"module_sum(field_ring(L).add, "+
												"    field_ring(L).zero, "+
												"    «selections», "+
												"    λh:(B → num). "+
												"        module_sum(field_ring(L).add, "+
												"            field_ring(L).zero, "+
												"            «Words»(J, U.labels), "+
												"            λz:(B → num → num). "+
												"                field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z))))"),
										"π moves the basis products into K",
										By(
											L,
											baseSubfield,
											linear,
											fixesK,
											onT,
											onU,
											weightsInK,
											basisProductsIn,
											expanded,
											word,
											carries.At(y),
											finiteSelections,
											At(
												projection,
												fieldL,
												K,
												π,
												J,
												T,
												U,
												M,
												selections,
												w,
												products,
												y))),
									FinalLeg(
										"each inner sum is the coefficient of the restriction its selection gives",
										By(
											termwise,
											baseFields,
											finite_sum.ModuleSumCongruence.At(
												d.TermAs[Op[A]]("field_ring(L).add"),
												d.TermAs[A]("field_ring(L).zero"),
												selections,
												d.TermAs[Fun[Fun[B, Nat], A]](
													"λh:(B → num). "+
														"    module_sum(field_ring(L).add, "+
														"        field_ring(L).zero, "+
														"        «Words»(J, U.labels), "+
														"        λz:(B → num → num). "+
														"            field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z)))"),
												d.TermAs[Fun[Fun[B, Nat], A]]("λh:(B → num). G(h).coeff(y)"))))))
						})
					b.Otherwise(
						"off the words of T every coefficient is zero",
						func(d *Argument, off Fact) {
							targetZero := d.Have(
								"T vanishes off its words",
								"T.coeff(y) = «baseRing».zero",
								By(onT, off, site_tensor.OnOffChoiceZero.At(base, J, T, y)))
							d.Show(
								"and so does each restriction",
								By(
									targetZero,
									off,
									carriedCoefficients,
									finiteSelections,
									At(
										finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(baseRing)),
										selections,
										d.TermAs[Fun[Fun[B, Nat], A]]("λh:(B → num). G(h).coeff(y)"))))
						})
				}))
			reassembled := a.Have(
				"so T is the coefficientwise sum of the restrictions",
				"T = "+
					"site_tensor_of(T.labels, "+
					"    λy:(B → num → num). "+
					"        module_sum(«baseRing».add, «baseRing».zero, «selections», λh:(B → num). G(h).coeff(y)))",
				Simp(
					Fwd(site_tensor.SiteTensorData.Ext),
					Fwd(site_tensor.SiteLabelsDef),
					Fwd(site_tensor.SiteCoeffDef)),
				By(sumOfCarried))
			bound := a.Have(
				"by subadditivity f(T) is at most one f(U) for each selection",
				"f(T) ≤ &card(«selections») * f(U)",
				By(
					reassembled,
					onT,
					baseRing,
					nonempty,
					spectrum,
					finiteSelections,
					restrictions,
					asymptotic_spectrum.SpectralFiniteSumBound.At(
						base, J, T, f, a.TermAs[Real]("f(U)"), selections, G)))
			selectionCount := a.Have(
				"there are [E:K] basis indices, so [E:K]^|J| selections",
				"card(«selections») = extension_degree(L, K, E) ^ card(J)",
				By(
					finiteJ,
					finiteIndices,
					num_segment.HasSizeBelowStrict.At(degree),
					cardinality.CardOfSized.At(indices, degree),
					indexed_functions.IndexedFunctionsDef.At(
						J,
						a.TermAs[Fun[B, Nat]]("λs:B. 0"),
						a.TermAs[Fun2[B, Nat, Bool]]("λs:B. «basisIndices»")),
					cardinality.CardFunspace.At(J, indices, a.TermAs[Nat]("0"))))
			a.Show(
				"so f(T) is at most [E:K]^|J| times f(U)",
				By(bound, selectionCount))
		})
	}),
})}

// expandedWeights states that matrices whose entries expand in a family e with coefficients c have
// weights that expand over the selections h of one index at each site: the weight is a product over
// the sites of sums over the indices, which is the sum over the selections of the products, and each
// such product splits into the weight of the coefficients h selects times the product of the selected
// vectors of e.
func expandedWeights(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀X:set(num). " +
			"∀e:(num → A). " +
			"∀c:(num → B → (num → num) → (num → num) → A). " +
			"∀M:(B → (num → num) → (num → num) → A). " +
			"∀y z:(B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"finite(X)",
			"∀i:num. i ∈ X ⇒ e(i) ∈ R.carrier",
			"∀i:num. ∀s:B. ∀v u:(num → num). c(i, s, v, u) ∈ R.carrier",
			"∀s:B. ∀v u:(num → num). module_sum(R.add, R.zero, X, λi:num. c(i, s, v, u) * e(i)) = M(s, v, u)",
		},
		Conclusion: "«Weight»(R, J, M, y, z) = " +
			"module_sum(R.add, " +
			"    R.zero, " +
			"    indexed_functions(J, λs:B. 0, λs:B. X), " +
			"    λh:(B → num). " +
			"        «Weight»(R, J, λs:B. c(h(s), s), y, z) * module_sum(R.mul, R.one, J, λs:B. e(h(s))))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		X *Expr[Set[Nat]],
		e *Arrow[Nat, A],
		c *Expr[Fun[Nat, Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]]],
		M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		y, z *Arrow2[B, Nat, Nat],
		finiteJ, finiteX, vectorsIn, coefficientsIn, expands Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		selections := a.TermAs[Set[Fun[B, Nat]]]("indexed_functions(J, λs:B. 0, λs:B. X)")
		termsIn := a.Have(
			"the terms of the expansions lie in the ring",
			"∀s:B. ∀i:num. i ∈ X ⇒ c(i, s, y(s), z(s)) * e(i) ∈ R.carrier",
			BySets(Normalized, coefficientsIn, vectorsIn, R, At(comm_ring.MulIn.Inst[A](), ringOps)))
		distributed := a.Have(
			"the product over the sites of the sums is the sum over the selections of the products",
			"module_sum(R.mul, "+
				"    R.one, "+
				"    J, "+
				"    λs:B. module_sum(R.add, R.zero, X, λi:num. c(i, s, y(s), z(s)) * e(i))) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    indexed_functions(J, λs:B. 0, λs:B. X), "+
				"    λh:(B → num). module_sum(R.mul, R.one, J, λs:B. c(h(s), s, y(s), z(s)) * e(h(s))))",
			By(
				finiteJ,
				finiteX,
				termsIn,
				comm_ring.ProductOfSumsOn.Read(R).At(
					J,
					a.TermAs[Fun[B, Nat]]("λs:B. 0"),
					a.TermAs[Fun2[B, Nat, Bool]]("λs:B. X"),
					a.TermAs[Fun2[B, Nat, A]]("λs:B. λi:num. R.mul(c(i, s, y(s), z(s)), e(i))"))))
		separated := a.Have(
			"each product splits into the selected coefficients and the selected vectors",
			Statement{
				Binders: "∀h:(B → num).",
				Hypotheses: []string{
					"h ∈ indexed_functions(J, λs:B. 0, λs:B. X)",
				},
				Conclusion: "module_sum(R.mul, R.one, J, λs:B. c(h(s), s, y(s), z(s)) * e(h(s))) = " +
					"«Weight»(R, J, λs:B. c(h(s), s), y, z) * module_sum(R.mul, R.one, J, λs:B. e(h(s)))",
			},
			Derive(func(b *Argument) {
				h := b.FixAs[Fun[B, Nat]]("h")
				selection := b.Assume()
				selected := b.Have(
					"the selected vectors lie in the ring",
					"∀s:B. s ∈ J ⇒ e(h(s)) ∈ R.carrier",
					Derive(func(d *Argument) {
						s := d.FixAs[B]("s")
						site := d.Assume()
						d.Show(
							"h selects an index of X at s",
							By(
								site,
								selection,
								vectorsIn,
								indexed_functions.IndexedFunctionsCoordinate.At(
									J,
									d.TermAs[Fun[B, Nat]]("λs:B. 0"),
									d.TermAs[Fun2[B, Nat, Bool]]("λs:B. X"),
									s,
									h)))
					}))
				b.Show(
					"a product of products over the sites",
					By(
						finiteJ,
						coefficientsIn,
						selected,
						finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(R)).At(
							J,
							b.TermAs[Fun[B, A]]("λs:B. c(h(s), s, y(s), z(s))"),
							b.TermAs[Fun[B, A]]("λs:B. e(h(s))"))))
			}))
		a.Show(
			"replace each entry of the weight by its expansion, so the weight is the sum over the selections",
			By(
				expands,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.mul"),
					a.TermAs[A]("R.one"),
					J,
					a.TermAs[Fun[B, A]]("λs:B. M(s, y(s), z(s))"),
					a.TermAs[Fun[B, A]](
						"λs:B. module_sum(R.add, R.zero, X, λi:num. R.mul(c(i, s, y(s), z(s)), e(i)))")),
				distributed,
				separated,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					selections,
					a.TermAs[Fun[Fun[B, Nat], A]](
						"λh:(B → num). module_sum(R.mul, R.one, J, λs:B. R.mul(c(h(s), s, y(s), z(s)), e(h(s))))"),
					a.TermAs[Fun[Fun[B, Nat], A]](
						"λh:(B → num). "+
							"    R.mul(«Weight»(R, J, λs:B. c(h(s), s), y, z), module_sum(R.mul, R.one, J, λs:B. e(h(s))))"))))
	})
}

// absorbedScalarWeight states that multiplying the matrix at one site a by a scalar x, and the
// matrices elsewhere by one, multiplies the weight by x: the product of the placed scalars is x.
func absorbedScalarWeight(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀a:B. " +
			"∀x:A. " +
			"∀C:(B → (num → num) → (num → num) → A). " +
			"∀y z:(B → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"a ∈ J",
			"x ∈ R.carrier",
			"∀s:B. ∀v u:(num → num). C(s, v, u) ∈ R.carrier",
		},
		Conclusion: "«Weight»(R, J, λs:B. λv u:(num → num). COND(s = a, x, R.one) * C(s, v, u), y, z) = " +
			"x * «Weight»(R, J, C, y, z)",
	}, func(
		arg *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		a *Expr[B],
		x *Expr[A],
		C *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		y, z *Arrow2[B, Nat, Nat],
		finiteJ, active, xIn, entriesIn Fact,
	) {
		ringOps := arg.TermAs[RingOps[A]]("R")
		placed := arg.TermAs[Fun[B, A]]("λs:B. COND(s = a, x, R.one)")
		placedIn := arg.Have(
			"each placed scalar is x or one, which lie in the ring",
			"∀s:B. COND(s = a, x, R.one) ∈ R.carrier",
			By(xIn, R, comm_ring.OneIn.At(ringOps)))
		atA := arg.Have(
			"at a the placed scalar is x",
			"COND(a = a, x, R.one) = x",
			TrivialNormalized())
		elsewhere := arg.Have(
			"at every other site it is one",
			"∀s:B. s ∈ J ∧ s ≠ a ⇒ COND(s = a, x, R.one) = R.one",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				away := b.Assume()
				b.Show(
					"s is not a, so the placed scalar is one",
					By(away))
			}))
		placedProduct := arg.Have(
			"so the product of the placed scalars is x",
			"module_sum(R.mul, R.one, J, λs:B. COND(s = a, x, R.one)) = x",
			By(
				finiteJ,
				active,
				placedIn,
				atA,
				elsewhere,
				finite_sum.ModuleSumAtOneIndex.Read(comm_ring.MulMonoidOn.Read(R)).At(J, a, placed)))
		arg.Show(
			"the product of the scaled entries is the product of the scalars times the product of the entries",
			By(
				finiteJ,
				placedIn,
				entriesIn,
				placedProduct,
				finite_sum.ModuleSumAdd.Read(comm_ring.MulMonoidOn.Read(R)).At(
					J,
					placed,
					arg.TermAs[Fun[B, A]]("λs:B. C(s, y(s), z(s))"))))
	})
}

// retractedCoefficient states that a K-linear retraction π of L onto K, applied to the coefficient
// at y of a tensor T over K that matrices over L carry from a tensor U over K, moves into K the
// vectors b(h) the weights of the matrices expand over: π fixes the coefficient, which lies in K, it
// passes through the sums, and it pulls out each scalar w(h, y, z) U(z) of K.
func retractedCoefficient(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀L:field_on(A). " +
			"∀K:set(A). " +
			"∀π:(A → A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀M:(B → (num → num) → (num → num) → A). " +
			"∀S:set(B → num). " +
			"∀w:((B → num) → (B → num → num) → (B → num → num) → A). " +
			"∀b:((B → num) → A). " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"subfield(L, K)",
			"module_homomorphism(«baseRing», «ambientModule», «baseModule», π)",
			"∀c:A. c ∈ K ⇒ π(c) = c",
			"site_tensor_on(«baseRing», J, T)",
			"site_tensor_on(«baseRing», J, U)",
			"finite(S)",
			"∀h:(B → num). h ∈ S ⇒ b(h) ∈ field_ring(L).carrier",
			"∀h:(B → num). ∀z:(B → num → num). w(h, y, z) ∈ K",
			"∀z:(B → num → num). " +
				"    «Weight»(field_ring(L), J, M, y, z) = " +
				"    module_sum(field_ring(L).add, " +
				"        field_ring(L).zero, " +
				"        S, " +
				"        λh:(B → num). field_ring(L).mul(w(h, y, z), b(h)))",
			"T.coeff(y) = «MatrixCoeff»(field_ring(L), J, U, M, y)",
		},
		Conclusion: "T.coeff(y) = " +
			"module_sum(field_ring(L).add, " +
			"    field_ring(L).zero, " +
			"    S, " +
			"    λh:(B → num). " +
			"        module_sum(field_ring(L).add, " +
			"            field_ring(L).zero, " +
			"            «Words»(J, U.labels), " +
			"            λz:(B → num → num). " +
			"                field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z))))",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		K *Expr[Set[A]],
		π *Arrow[A, A],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		M *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		S *Expr[Set[Fun[B, Nat]]],
		w *Expr[Fun3[Fun[B, Nat], Fun2[B, Nat, Nat], Fun2[B, Nat, Nat], A]],
		b *Arrow[Fun[B, Nat], A],
		y *Arrow2[B, Nat, Nat],
		baseSubfield, linear, fixesK, onT, onU, finiteS, vectorsIn, weightsInK, expanded, coefficient Fact,
	) {
		fieldL := a.TermAs[FieldOps[A]]("L")
		ambient := a.TermAs[RingOps[A]]("field_ring(L)")
		base := a.TermAs[RingOps[A]]("«baseRing»")
		regular := a.TermAs[module_record.ModuleOps[A, A]]("«ambientModule»")
		restricted := a.TermAs[module_record.ModuleOps[A, A]]("«baseModule»")
		sourceWords := a.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)")
		ambientRing := a.Have(
			"the ring of L is commutative",
			"comm_ring_on(field_ring(L))",
			By(L, field.RingOn.At(fieldL)))
		baseRing := a.Have(
			"so is the ring of K",
			"comm_ring_on(«baseRing»)",
			By(L, baseSubfield, field.SubfieldCommRing.At(fieldL, K)))
		baseFields := a.Have(
			"the ring of K has carrier K and the multiplication of L",
			"«baseRing».carrier = K ∧ «baseRing».mul = field_ring(L).mul",
			By(
				module_record.RestrictRingDef.At(ambient, K),
				module_record.RingCarrierDef,
				module_record.RingMulDef))
		regularFields := a.Have(
			"the regular module of L has the operations of L",
			"«ambientModule».carrier = field_ring(L).carrier ∧ "+
				"«ambientModule».add = field_ring(L).add ∧ "+
				"«ambientModule».zero = field_ring(L).zero ∧ "+
				"«ambientModule».smul = field_ring(L).mul",
			By(
				module_record.RegularModuleDef.At(ambient),
				module_record.ModCarrierDef,
				module_record.ModAddDef,
				module_record.ModZeroDef,
				module_record.ModSmulDef))
		restrictedFields := a.Have(
			"and its restriction to K has carrier K",
			"«baseModule».carrier = K ∧ "+
				"«baseModule».add = field_ring(L).add ∧ "+
				"«baseModule».zero = field_ring(L).zero ∧ "+
				"«baseModule».smul = field_ring(L).mul",
			By(regularFields, module_record.RestrictModuleFields.At(regular, K)))
		baseInAmbient := a.Have(
			"K lies in L",
			"K ⊆ field_ring(L).carrier",
			By(
				baseSubfield,
				field.SubfieldSubset.At(fieldL, K),
				field.FieldRingDef.At(fieldL),
				module_record.RingCarrierDef))
		finiteWords := a.Have(
			"U has finitely many words",
			"finite(«Words»(J, U.labels))",
			By(onU, site_tensor.WordsOfFormat.At(base, J, U)))
		sourceInK := a.Have(
			"the coefficients of U lie in K",
			"∀z:(B → num → num). U.coeff(z) ∈ K",
			By(
				onU,
				baseRing,
				baseFields,
				At(site_tensor.OnCoeffIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), base, J, U)))
		sourceInAmbient := a.Have(
			"so they lie in L",
			"∀z:(B → num → num). U.coeff(z) ∈ field_ring(L).carrier",
			BySets(Normalized, sourceInK, baseInAmbient))
		weightsInAmbient := a.Have(
			"so do the weights w",
			"∀h:(B → num). ∀z:(B → num → num). w(h, y, z) ∈ field_ring(L).carrier",
			BySets(Normalized, weightsInK, baseInAmbient))
		productsIn := a.Have(
			"each weight times its vector lies in L",
			Statement{
				Binders: "∀h:(B → num). ∀z:(B → num → num).",
				Hypotheses: []string{
					"h ∈ S",
				},
				Conclusion: "field_ring(L).mul(w(h, y, z), b(h)) ∈ field_ring(L).carrier",
			},
			By(weightsInAmbient, vectorsIn, ambientRing, At(comm_ring.MulIn.Inst[A](), ambient)))
		_, qDef := a.LetAs[Fun2[Fun[B, Nat], Fun2[B, Nat, Nat], A]](
			"q",
			"λh:(B → num). λz:(B → num → num). "+
				"    field_ring(L).mul(field_ring(L).mul(w(h, y, z), b(h)), U.coeff(z))")
		_, rDef := a.LetAs[Fun2[Fun[B, Nat], Fun2[B, Nat, Nat], A]](
			"r",
			"λh:(B → num). λz:(B → num → num). "+
				"    field_ring(L).mul(field_ring(L).mul(π(b(h)), w(h, y, z)), U.coeff(z))")
		termsIn := a.Have(
			"the terms q(h, z) lie in L",
			"∀h:(B → num). ∀z:(B → num → num). h ∈ S ⇒ q(h, z) ∈ field_ring(L).carrier",
			Simp(Fwd(qDef)),
			By(productsIn, sourceInAmbient, ambientRing, At(comm_ring.MulIn.Inst[A](), ambient)))
		distributed := a.Have(
			"each term of the coefficient distributes over the expansion of its weight",
			"∀z:(B → num → num). "+
				"    field_ring(L).mul(«Weight»(field_ring(L), J, M, y, z), U.coeff(z)) = "+
				"    module_sum(field_ring(L).add, field_ring(L).zero, S, λh:(B → num). q(h, z))",
			Derive(func(d *Argument) {
				z := d.FixAs[Fun2[B, Nat, Nat]]("z")
				d.Show(
					"distribute U(z) over the sum",
					Simp(Fwd(qDef), Fwd(expanded)),
					By(
						finiteS,
						sourceInAmbient.At(z),
						productsIn,
						At(
							ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(ambientRing)),
							S,
							d.TermAs[A]("U.coeff(z)"),
							d.TermAs[Fun[Fun[B, Nat], A]]("λh:(B → num). field_ring(L).mul(w(h, y, z), b(h))"))))
			}))
		projectedTerms := a.Have(
			"π takes each term q(h, z) to r(h, z), pulling out the scalar w(h, y, z) U(z) of K",
			"∀h:(B → num). ∀z:(B → num → num). h ∈ S ⇒ π(q(h, z)) = r(h, z)",
			Derive(func(d *Argument) {
				h := d.FixAs[Fun[B, Nat]]("h")
				z := d.FixAs[Fun2[B, Nat, Nat]]("z")
				inS := d.Assume()
				scalar := d.Have(
					"w(h, y, z) U(z) is a scalar of K",
					"field_ring(L).mul(w(h, y, z), U.coeff(z)) ∈ «baseRing».carrier",
					By(
						baseRing,
						baseFields,
						weightsInK.At(h, z),
						sourceInK.At(z),
						comm_ring.MulIn.At(base, d.TermAs[A]("w(h, y, z)"), d.TermAs[A]("U.coeff(z)"))))
				unprojected := d.Have(
					"regroup q(h, z) about that scalar",
					"q(h, z) = field_ring(L).mul(field_ring(L).mul(w(h, y, z), U.coeff(z)), b(h))",
					Simp(Fwd(qDef)),
					ByArith(
						Normalized,
						weightsInAmbient.At(h, z),
						vectorsIn.At(h),
						sourceInAmbient.At(z),
						inS,
						ambientRing))
				pulled := d.Have(
					"π is linear over K",
					"π(field_ring(L).mul(field_ring(L).mul(w(h, y, z), U.coeff(z)), b(h))) = "+
						"field_ring(L).mul(field_ring(L).mul(w(h, y, z), U.coeff(z)), π(b(h)))",
					By(
						regularFields,
						restrictedFields,
						vectorsIn.At(h),
						inS,
						scalar,
						At(
							module_homomorphism.HomSmul.Read(linear),
							d.TermAs[A]("field_ring(L).mul(w(h, y, z), U.coeff(z))"),
							d.TermAs[A]("b(h)"))))
				projectedIn := d.Have(
					"π(b(h)) lies in L",
					"π(b(h)) ∈ field_ring(L).carrier",
					BySets(
						Normalized,
						vectorsIn.At(h),
						inS,
						baseInAmbient,
						At(module_homomorphism.HomIn.Read(linear), d.TermAs[A]("b(h)"))))
				projected := d.Have(
					"regroup r(h, z) about the same scalar",
					"r(h, z) = field_ring(L).mul(field_ring(L).mul(w(h, y, z), U.coeff(z)), π(b(h)))",
					Simp(Fwd(rDef)),
					ByArith(Normalized, weightsInAmbient.At(h, z), sourceInAmbient.At(z), projectedIn, ambientRing))
				d.Show(
					"so π(q(h, z)) is r(h, z)",
					By(unprojected, projected, pulled))
			}))
		targetInK := a.Have(
			"the coefficient of T lies in K",
			"T.coeff(y) ∈ K",
			By(onT, baseRing, baseFields, site_tensor.OnCoeffIn.At(base, J, T, y)))
		innerProjected := a.Have(
			"π takes each inner sum to the sum of the terms r(h, z)",
			Statement{
				Binders: "∀h:(B → num).",
				Hypotheses: []string{
					"h ∈ S",
				},
				Conclusion: "π(module_sum(field_ring(L).add, " +
					"        field_ring(L).zero, " +
					"        «Words»(J, U.labels), " +
					"        λz:(B → num → num). q(h, z))) = " +
					"module_sum(field_ring(L).add, " +
					"    field_ring(L).zero, " +
					"    «Words»(J, U.labels), " +
					"    λz:(B → num → num). r(h, z))",
			},
			Derive(func(d *Argument) {
				h := d.FixAs[Fun[B, Nat]]("h")
				inS := d.Assume()
				passes := d.Have(
					"π passes through the sum over the words of U",
					"π(module_sum(field_ring(L).add, "+
						"        field_ring(L).zero, "+
						"        «Words»(J, U.labels), "+
						"        λz:(B → num → num). q(h, z))) = "+
						"module_sum(field_ring(L).add, "+
						"    field_ring(L).zero, "+
						"    «Words»(J, U.labels), "+
						"    λz:(B → num → num). π(q(h, z)))",
					By(
						finiteWords,
						inS,
						termsIn.At(h),
						regularFields,
						restrictedFields,
						linear,
						module_homomorphism.HomSum.At(
							base,
							regular,
							restricted,
							π,
							sourceWords,
							d.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λz:(B → num → num). q(h, z)"))))
				d.Show(
					"and takes each term to r(h, z)",
					By(
						passes,
						inS,
						projectedTerms.At(h),
						finite_sum.ModuleSumCongruence.At(
							d.TermAs[Op[A]]("field_ring(L).add"),
							d.TermAs[A]("field_ring(L).zero"),
							sourceWords,
							d.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λz:(B → num → num). π(q(h, z))"),
							d.TermAs[Fun[Fun2[B, Nat, Nat], A]]("λz:(B → num → num). r(h, z)"))))
			}))
		a.Show(
			"π fixes the coefficient, passes through the sums and takes each term q(h, z) to r(h, z)",
			CalcEq(
				Leg(
					a.TermAs[A]("π(T.coeff(y))"),
					"π fixes the coefficient, which lies in K",
					By(targetInK, fixesK.At(a.TermAs[A]("T.coeff(y)")))),
				Leg(
					a.TermAs[A](
						"π(module_sum(field_ring(L).add, "+
							"        field_ring(L).zero, "+
							"        «Words»(J, U.labels), "+
							"        λz:(B → num → num). "+
							"            module_sum(field_ring(L).add, field_ring(L).zero, S, λh:(B → num). q(h, z))))"),
					"the matrices carry U to T, and each weight expands over S",
					By(
						coefficient,
						distributed,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[A]]("field_ring(L).add"),
							a.TermAs[A]("field_ring(L).zero"),
							sourceWords,
							a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
								"λz:(B → num → num). field_ring(L).mul(«Weight»(field_ring(L), J, M, y, z), U.coeff(z))"),
							a.TermAs[Fun[Fun2[B, Nat, Nat], A]](
								"λz:(B → num → num). "+
									"    module_sum(field_ring(L).add, field_ring(L).zero, S, λh:(B → num). q(h, z))")))),
				Leg(
					a.TermAs[A](
						"π(module_sum(field_ring(L).add, "+
							"        field_ring(L).zero, "+
							"        S, "+
							"        λh:(B → num). "+
							"            module_sum(field_ring(L).add, "+
							"                field_ring(L).zero, "+
							"                «Words»(J, U.labels), "+
							"                λz:(B → num → num). q(h, z))))"),
					"exchange the two finite sums",
					By(
						finiteS,
						finiteWords,
						termsIn,
						finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(ambientRing)).At(
							sourceWords,
							S,
							a.TermAs[Fun2[Fun2[B, Nat, Nat], Fun[B, Nat], A]]("λz:(B → num → num). λh:(B → num). q(h, z)")))),
				Leg(
					a.TermAs[A](
						"module_sum(field_ring(L).add, "+
							"    field_ring(L).zero, "+
							"    S, "+
							"    λh:(B → num). "+
							"        π(module_sum(field_ring(L).add, "+
							"                field_ring(L).zero, "+
							"                «Words»(J, U.labels), "+
							"                λz:(B → num → num). q(h, z))))"),
					"π passes through the sum over S",
					By(
						finiteS,
						finiteWords,
						termsIn,
						At(finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ambientRing)), sourceWords),
						regularFields,
						restrictedFields,
						linear,
						module_homomorphism.HomSum.At(
							base,
							regular,
							restricted,
							π,
							S,
							a.TermAs[Fun[Fun[B, Nat], A]](
								"λh:(B → num). "+
									"    module_sum(field_ring(L).add, "+
									"        field_ring(L).zero, "+
									"        «Words»(J, U.labels), "+
									"        λz:(B → num → num). q(h, z))")))),
				FinalLeg(
					"and takes each inner sum to the sum of the terms r(h, z)",
					By(
						innerProjected,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[A]]("field_ring(L).add"),
							a.TermAs[A]("field_ring(L).zero"),
							S,
							a.TermAs[Fun[Fun[B, Nat], A]](
								"λh:(B → num). "+
									"    π(module_sum(field_ring(L).add, "+
									"            field_ring(L).zero, "+
									"            «Words»(J, U.labels), "+
									"            λz:(B → num → num). q(h, z)))"),
							a.TermAs[Fun[Fun[B, Nat], A]](
								"λh:(B → num). "+
									"    module_sum(field_ring(L).add, "+
									"        field_ring(L).zero, "+
									"        «Words»(J, U.labels), "+
									"        λz:(B → num → num). r(h, z))"))))))
	})
}

// carriedRestriction states that matrices with entries in a commutative ring carry a tensor U over
// it to a restriction of U in the format of a tensor T: the tensor with the labels of T whose
// coefficient on each word of T is the coefficient the matrices give, and zero off the words.
func carriedRestriction(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀R:comm_ring_on(A). " +
			"∀J:set(B). " +
			"∀T U:site_tensor(A, B). " +
			"∀N:(B → (num → num) → (num → num) → A).",
		Hypotheses: []string{
			"site_tensor_on(R, J, T)",
			"site_tensor_on(R, J, U)",
			"∀s:B. ∀v u:(num → num). N(s, v, u) ∈ R.carrier",
		},
		Conclusion: "site_tensor_on(R, J, «Carried»(R, J, T, U, N)) ∧ " +
			"«Carried»(R, J, T, U, N).labels = T.labels ∧ " +
			"site_restriction(R, J, «Carried»(R, J, T, U, N), U)",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		J *Expr[Set[B]],
		T, U *Expr[SiteTensor[A, B]],
		N *Expr[Fun3[B, Fun[Nat, Nat], Fun[Nat, Nat], A]],
		onT, onU, entriesIn Fact,
	) {
		ringOps := a.TermAs[RingOps[A]]("R")
		carried := a.TermAs[SiteTensor[A, B]]("«Carried»(R, J, T, U, N)")
		finiteJ := a.Have(
			"there are finitely many sites",
			"finite(J)",
			By(onT, site_tensor.OnFinite.At(ringOps, J, T)))
		labels := a.Have(
			"the carried tensor has the labels of T",
			"«Carried»(R, J, T, U, N).labels = T.labels",
			By(site_tensor.SiteLabelsDef))
		coefficients := a.Have(
			"its coefficient on a word of T is the one the matrices give, and zero off the words",
			"∀y:(B → num → num). "+
				"    «Carried»(R, J, T, U, N).coeff(y) = "+
				"    COND(y ∈ «Words»(J, T.labels), «MatrixCoeff»(R, J, U, N, y), R.zero)",
			Simp(Fwd(site_tensor.SiteCoeffDef)),
			Basic())
		coefficientsIn := a.Have(
			"the coefficients the matrices give lie in the ring",
			"∀y:(B → num → num). «MatrixCoeff»(R, J, U, N, y) ∈ R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Fun2[B, Nat, Nat]]("y")
				termsIn := b.Have(
					"each term is a weight, a finite product of entries, times a coefficient of U",
					"∀z:(B → num → num). R.mul(«Weight»(R, J, N, y, z), U.coeff(z)) ∈ R.carrier",
					Derive(func(c *Argument) {
						z := c.FixAs[Fun2[B, Nat, Nat]]("z")
						weight := c.Have(
							"the weight is a finite product of entries",
							"«Weight»(R, J, N, y, z) ∈ R.carrier",
							By(
								finiteJ,
								entriesIn,
								finite_sum.ModuleSumIn.Read(comm_ring.MulMonoidOn.Read(R)).At(
									J,
									c.TermAs[Fun[B, A]]("λs:B. N(s, y(s), z(s))"))))
						c.Show(
							"a product of two elements of the ring",
							By(R, weight, onU, site_tensor.OnCoeffIn.At(ringOps, J, U, z), comm_ring.MulIn.Read(R)))
					}))
				b.Show(
					"so does their finite sum over the words of U",
					By(
						onU,
						termsIn,
						site_tensor.WordsOfFormat.At(ringOps, J, U),
						finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)).At(
							b.TermAs[Set[Fun2[B, Nat, Nat]]]("«Words»(J, U.labels)"),
							b.TermAs[Fun[Fun2[B, Nat, Nat], A]](
								"λz:(B → num → num). R.mul(«Weight»(R, J, N, y, z), U.coeff(z))"))))
			}))
		carriedOn := a.Have(
			"so the carried tensor is a tensor on J",
			"site_tensor_on(R, J, «Carried»(R, J, T, U, N))",
			Simp(Fwd(site_tensor.SiteTensorOnDef), Fwd(labels)),
			By(
				finiteJ,
				At(site_tensor.OnLabelsFinite.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, T),
				At(site_tensor.OnOutside.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ringOps, J, T),
				onT,
				coefficients,
				coefficientsIn))
		restriction := a.Have(
			"the matrices witness that it restricts from U",
			"site_restriction(R, J, «Carried»(R, J, T, U, N), U)",
			By(
				R,
				carriedOn,
				onU,
				entriesIn,
				labels,
				coefficients,
				site_tensor.RestrictionByMatricesEverySite.At(ringOps, J, carried, U, N)))
		a.Show(
			"so the carried tensor is a restriction of U in the format of T",
			By(carriedOn, labels, restriction))
	})
}
