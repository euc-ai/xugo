package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PolygonWirePlacement — widening the wire between two sites p and q by h
// bits: a symmetric labeling of the widened web carries a top digit below
// 2^h on the wire, and for each such digit t, placing t above the wire's old
// value is a one-to-one map from the symmetric labelings of the old web onto
// the labelings of the widened web whose top digit is t: a wire value below
// 2^(u + h) splits at 2^u into its remainder and its quotient, the top digit.
var PolygonWirePlacement = polygonWirePlacementThm{family.Add(registry.ProofEntry{
	Name: "PolygonWirePlacement",
	Key:  "prop_11833651b3602ecf",
	Build: family.Sections(Statement{
		Binders: "∀N:num. ∀u:(prod(num, num) → num). ∀p q h:num.",
		Hypotheses: []string{
			"p < N",
			"q < N",
			"u((p, q)) = u((q, p))",
		},
		Conclusion: "(∀a:prod(num, num) → num. " +
			"    a ∈ «labelings»(«widened») ⇒ div(a((p, q)), 2 ^ u((p, q))) < 2 ^ h) ∧ " +
			"(∀t:num. " +
			"    t < 2 ^ h ⇒ " +
			"    injective_on(«labelings»(u), «place»(t)) ∧ image(«place»(t), «labelings»(u)) = «fiber»(t))",
		Abbrev: Abbrev{
			{Name: "grid", Text: "set_cross({i:num | i < N}, {i:num | i < N})"},
			{Name: "labelings", Text: "λv:prod(num, num) → num. " +
				"    {a:prod(num, num) → num | " +
				"        a ∈ " +
				"        indexed_functions(«grid», " +
				"            λe:prod(num, num). 0, " +
				"            λe:prod(num, num). {z:num | z < 2 ^ v(e)}) ∧ " +
				"        (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
			{Name: "widened", Text: "λe:prod(num, num). COND(e = (p, q) ∨ e = (q, p), u(e) + h, u(e))"},
			{Name: "place", Text: "λt:num. λa:prod(num, num) → num. λe:prod(num, num). " +
				"    COND(e = (p, q) ∨ e = (q, p), a(e) + 2 ^ u((p, q)) * t, a(e))"},
			{Name: "fiber", Text: "λt:num. " +
				"    {a:prod(num, num) → num | a ∈ «labelings»(«widened») ∧ div(a((p, q)), 2 ^ u((p, q))) = t}"},
			{Name: "lower", Text: "λa:prod(num, num) → num. λe:prod(num, num). " +
				"    COND(e = (p, q) ∨ e = (q, p), rem(a(e), 2 ^ u((p, q))), a(e))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {

			// A digit t below 2^h placed above a value b below 2^k gives a value
			// below 2^(k + h) whose quotient by 2^k is t.
			placeDigit := ctx.Lemma(Statement{
				Binders: "∀k h b t:num.",
				Hypotheses: []string{
					"b < 2 ^ k",
					"t < 2 ^ h",
				},
				Conclusion: "b + 2 ^ k * t < 2 ^ (k + h) ∧ div(b + 2 ^ k * t, 2 ^ k) = t",
			},
				func(a *Argument, k, h, b, t *Expr[Nat], low, digit Fact) {
					powers := a.Have(
						"2^(k + h) is 2^k times 2^h",
						"2 ^ (k + h) = 2 ^ k * 2 ^ h",
						By(nat_arith.PowAdd.At(a.TermAs[Nat]("2"), k, h)))
					scaled := a.Have(
						"t and one more fit under 2^h, scaled by 2^k",
						"2 ^ k * (t + 1) ≤ 2 ^ k * 2 ^ h",
						ByArith(digit))
					a.Show(
						"the placed value fits under 2^(k + h) and its quotient by 2^k is t",
						SplitConj(
							Case(
								"b + 2^k t is below 2^k (t + 1)",
								ByArith(low, scaled, powers)),
							Case(
								"dividing by 2^k gives the quotient t and the remainder b",
								ByArith(
									low,
									nat_div_mod.DivModUniq.At(
										a.TermAs[Nat]("b + 2 ^ k * t"),
										a.TermAs[Nat]("2 ^ k"),
										t,
										b)))))
				})

			// A value c below 2^(k + h) splits at 2^k into a remainder below 2^k and
			// a quotient below 2^h.
			splitDigit := ctx.Lemma(Statement{
				Binders: "∀k h c:num.",
				Hypotheses: []string{
					"c < 2 ^ (k + h)",
				},
				Conclusion: "rem(c, 2 ^ k) < 2 ^ k ∧ " +
					"div(c, 2 ^ k) < 2 ^ h ∧ " +
					"rem(c, 2 ^ k) + 2 ^ k * div(c, 2 ^ k) = c",
			},
				func(a *Argument, k, h, c *Expr[Nat], below Fact) {
					a.Show(
						"divide c by 2^k: a quotient of 2^h or more would make c at least 2^k 2^h",
						ByArith(
							below,
							nat_div_mod.Division.At(c, a.TermAs[Nat]("2 ^ k")),
							nat_arith.PowAdd.At(a.TermAs[Nat]("2"), k, h),
							nat_div_mod.LessEqRightDivEq.At(a.TermAs[Nat]("2 ^ k"), c, a.TermAs[Nat]("2 ^ h"))))
				})

			// A labeling is read pointwise: below 2^v on the grid, zero off it, and
			// symmetric.
			inLabelings := ctx.Lemma(Statement{
				Binders: "∀N:num. ∀v a:(prod(num, num) → num).",
				Conclusion: "a ∈ «labelings»(v) ⇔ " +
					"(∀e:prod(num, num). e ∈ «grid» ⇒ a(e) < 2 ^ v(e)) ∧ " +
					"(∀e:prod(num, num). e ∉ «grid» ⇒ a(e) = 0) ∧ " +
					"(∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))",
			},
				func(arg *Argument, N *Expr[Nat], v, a *Arrow[Prod[Nat, Nat], Nat]) {
					arg.Show(
						"open the assignments and read the memberships",
						Unfold(indexed_functions.IndexedFunctionsDef),
						BySets())
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					N *Expr[Nat],
					u *Arrow[Prod[Nat, Nat], Nat],
					p, q, h *Expr[Nat],
					pBelow, qBelow, symmetric Fact,
				) {
					wideWeb := arg.TermAs[Fun[Prod[Nat, Nat], Nat]]("«widened»")
					wireWidth := arg.TermAs[Nat]("u((p, q))")
					wireInGrid := arg.Have(
						"both ends of the wire are sites of the grid",
						"(p, q) ∈ «grid» ∧ (q, p) ∈ «grid»",
						By(pBelow, qBelow, set_product.InCross))
					swapped := arg.Have(
						"(i, j) is an end of the wire exactly when (j, i) is",
						"∀i j:num. ((i, j) = (p, q) ∨ (i, j) = (q, p)) ⇔ ((j, i) = (p, q) ∨ (j, i) = (q, p))",
						By(Normalized, pairs.PairEq))
					topDigit := arg.Have(
						"a labeling of the widened web has a top digit below 2^h on the wire",
						"∀a:(prod(num, num) → num). a ∈ «labelings»(«widened») ⇒ div(a((p, q)), 2 ^ u((p, q))) < 2 ^ h",
						Derive(func(b *Argument) {
							lab := b.FixAs[labeling]("a")
							labeled := b.Assume()
							wireValue := b.Have(
								"its value on the wire is below 2^(u(p, q) + h)",
								"a((p, q)) < 2 ^ (u((p, q)) + h)",
								By(labeled, wireInGrid, At(inLabelings, N, wideWeb, lab)))
							b.Show(
								"so its quotient by 2^u(p, q) is below 2^h",
								By(wireValue, At(splitDigit, wireWidth, h, b.TermAs[Nat]("a((p, q))"))))
						}))
					placement := arg.Have(
						"placing a top digit t below 2^h is one-to-one onto the labelings with top digit t",
						Statement{
							Binders:    "∀t:num.",
							Hypotheses: []string{"t < 2 ^ h"},
							Conclusion: "injective_on(«labelings»(u), «place»(t)) ∧ " +
								"image(«place»(t), «labelings»(u)) = «fiber»(t)",
						},
						Derive(func(b *Argument) {
							t := b.FixAs[Nat]("t")
							tBelow := b.Assume()
							cancels := b.Have(
								"two labelings carrying the same placed digit are equal",
								"∀x y:prod(num, num) → num. «place»(t, x) = «place»(t, y) ⇒ x = y",
								Derive(func(c *Argument) {
									c.FixAs[labeling]("x")
									c.FixAs[labeling]("y")
									agree := c.Assume()
									c.Do(Funext())
									c.FixAs[Prod[Nat, Nat]]("e")
									atE := c.Have(
										"the placed labelings agree at e",
										"«place»(t, x, e) = «place»(t, y, e)",
										By(agree))
									c.Show(
										"cancel the digit placed at e",
										ByArith(atE))
								}))
							injective := b.Have(
								"so placing t is one-to-one",
								"injective_on(«labelings»(u), «place»(t))",
								By(
									cancels,
									functions.InjectiveOnDef.At(
										b.TermAs[Set[labeling]]("«labelings»(u)"),
										b.TermAs[Fun[labeling, labeling]]("«place»(t)"))))
							placed := b.Have(
								"t placed on a labeling of u is a labeling of the widened web with top digit t",
								"∀a:prod(num, num) → num. a ∈ «labelings»(u) ⇒ «place»(t, a) ∈ «fiber»(t)",
								Derive(func(c *Argument) {
									lab := c.FixAs[labeling]("a")
									labeled := c.Assume()
									pointwise := c.Have(
										"the labeling is below 2^u on the grid, zero off it, and symmetric",
										"(∀e:prod(num, num). e ∈ «grid» ⇒ a(e) < 2 ^ u(e)) ∧ "+
											"(∀e:prod(num, num). e ∉ «grid» ⇒ a(e) = 0) ∧ "+
											"(∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))",
										By(labeled, At(inLabelings, N, u, lab)))
									reads := c.Conjuncts(
										pointwise,
										"below 2^u on the grid",
										"zero off the grid",
										"symmetric")
									bounded := c.Have(
										"the placed labeling is below 2^(widened width) on the grid",
										"∀e:prod(num, num). e ∈ «grid» ⇒ «place»(t, a, e) < 2 ^ «widened»(e)",
										Derive(func(d *Argument) {
											d.FixAs[Prod[Nat, Nat]]("e")
											onGrid := d.Assume()
											value := d.Have(
												"the old value at e is below 2^u(e)",
												"a(e) < 2 ^ u(e)",
												By(onGrid, reads[0]))
											d.Cases(d.TermAs[Bool]("e = (p, q) ∨ e = (q, p)"))
											d.When(
												"on the wire, t goes above the old value",
												func(f *Argument, onWire Fact) {
													width := f.Have(
														"both ends of the wire have its width",
														"u(e) = u((p, q))",
														By(Normalized, symmetric, onWire))
													f.Show(
														"the placed value fits under 2^(u(p, q) + h)",
														ByArith(tBelow, value, width, onWire, At(placeDigit, wireWidth, h, f.TermAs[Nat]("a(e)"), t)))
												})
											d.Otherwise(
												"off the wire nothing changes",
												func(f *Argument, offWire Fact) {
													f.Show(
														"the value and the width are the old ones",
														By(offWire, value))
												})
										}))
									zero := c.Have(
										"the placed labeling is zero off the grid",
										"∀e:prod(num, num). e ∉ «grid» ⇒ «place»(t, a, e) = 0",
										Derive(func(d *Argument) {
											e := d.FixAs[Prod[Nat, Nat]]("e")
											offGrid := d.Assume()
											offWire := d.Have(
												"a point off the grid is off the wire",
												"¬(e = (p, q) ∨ e = (q, p))",
												By(offGrid, wireInGrid))
											d.Show(
												"there the labeling is zero",
												By(offWire, offGrid, reads[1].At(e)))
										}))
									mirrored := c.Have(
										"the placed labeling is symmetric",
										"∀i j:num. i < N ∧ j < N ⇒ «place»(t, a, (i, j)) = «place»(t, a, (j, i))",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											j := d.FixAs[Nat]("j")
											sites := d.Assume()
											mirror := d.Have(
												"the labeling is symmetric at (i, j)",
												"a((i, j)) = a((j, i))",
												By(sites, reads[2]))
											d.Show(
												"t is placed at (i, j) exactly when it is placed at (j, i)",
												ByArith(swapped.At(i, j), mirror))
										}))
									wireValue := c.Have(
										"the old value on the wire is below 2^u(p, q)",
										"a((p, q)) < 2 ^ u((p, q))",
										By(wireInGrid, reads[0]))
									digit := c.Have(
										"the top digit of the placed value is t",
										"div(«place»(t, a, (p, q)), 2 ^ u((p, q))) = t",
										By(tBelow, wireValue, At(placeDigit, wireWidth, h, c.TermAs[Nat]("a((p, q))"), t)))
									c.Show(
										"so the placed labeling lies in the fiber of t",
										By(
											bounded,
											zero,
											mirrored,
											digit,
											At(
												inLabelings,
												N,
												wideWeb,
												c.TermAs[labeling]("«place»(t, a)"))))
								}))
							lifted := b.Have(
								"a labeling with top digit t is t placed on its lower part, a labeling of u",
								Statement{
									Binders:    "∀a:prod(num, num) → num.",
									Hypotheses: []string{"a ∈ «fiber»(t)"},
									Conclusion: "«lower»(a) ∈ «labelings»(u) ∧ «place»(t, «lower»(a)) = a",
								},
								Derive(func(c *Argument) {
									lab := c.FixAs[labeling]("a")
									inFiber := c.Assume()
									fiberParts := c.Conjuncts(
										inFiber,
										"a labeling of the widened web",
										"its top digit is t")
									pointwise := c.Have(
										"the labeling is below 2^(widened width) on the grid, zero off it, and symmetric",
										"(∀e:prod(num, num). e ∈ «grid» ⇒ a(e) < 2 ^ «widened»(e)) ∧ "+
											"(∀e:prod(num, num). e ∉ «grid» ⇒ a(e) = 0) ∧ "+
											"(∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))",
										By(fiberParts[0], At(inLabelings, N, wideWeb, lab)))
									reads := c.Conjuncts(
										pointwise,
										"below 2^(widened width) on the grid",
										"zero off the grid",
										"symmetric")
									wireSplit := c.Have(
										"on the wire the value is its remainder below 2^u(p, q) with t placed above",
										Statement{
											Binders:    "∀e:prod(num, num).",
											Hypotheses: []string{"e = (p, q) ∨ e = (q, p)"},
											Conclusion: "rem(a(e), 2 ^ u((p, q))) < 2 ^ u(e) ∧ " +
												"rem(a(e), 2 ^ u((p, q))) + 2 ^ u((p, q)) * t = a(e)",
										},
										Derive(func(d *Argument) {
											d.FixAs[Prod[Nat, Nat]]("e")
											onWire := d.Assume()
											width := d.Have(
												"both ends of the wire have its width",
												"u(e) = u((p, q))",
												By(Normalized, symmetric, onWire))
											same := d.Have(
												"both ends of the wire carry one value",
												"a(e) = a((p, q))",
												By(Normalized, pBelow, qBelow, reads[2], onWire))
											onGrid := d.Have(
												"the end e is a site of the grid",
												"e ∈ «grid»",
												By(wireInGrid, onWire))
											value := d.Have(
												"its value is below 2^(widened width)",
												"a(e) < 2 ^ «widened»(e)",
												By(onGrid, reads[0]))
											bound := d.Have(
												"which is 2^(u(p, q) + h)",
												"a(e) < 2 ^ (u((p, q)) + h)",
												ByArith(width, value, onWire))
											d.Show(
												"split it at 2^u(p, q): its quotient is the top digit t",
												ByArith(bound, width, same, fiberParts[1], At(splitDigit, wireWidth, h, d.TermAs[Nat]("a(e)"))))
										}))
									lowBounded := c.Have(
										"the lower part is below 2^u on the grid",
										"∀e:prod(num, num). e ∈ «grid» ⇒ «lower»(a, e) < 2 ^ u(e)",
										Derive(func(d *Argument) {
											e := d.FixAs[Prod[Nat, Nat]]("e")
											onGrid := d.Assume()
											value := d.Have(
												"the value at e is below 2^(widened width)",
												"a(e) < 2 ^ «widened»(e)",
												By(onGrid, reads[0]))
											d.Cases(d.TermAs[Bool]("e = (p, q) ∨ e = (q, p)"))
											d.When(
												"on the wire the lower part is the remainder",
												func(f *Argument, onWire Fact) {
													f.Show(
														"a remainder below 2^u(p, q)",
														ByArith(onWire, wireSplit.At(e)))
												})
											d.Otherwise(
												"off the wire the value and the width are the old ones",
												func(f *Argument, offWire Fact) {
													f.Show(
														"the old bound",
														By(offWire, value))
												})
										}))
									lowZero := c.Have(
										"the lower part is zero off the grid",
										"∀e:prod(num, num). e ∉ «grid» ⇒ «lower»(a, e) = 0",
										Derive(func(d *Argument) {
											e := d.FixAs[Prod[Nat, Nat]]("e")
											offGrid := d.Assume()
											offWire := d.Have(
												"a point off the grid is off the wire",
												"¬(e = (p, q) ∨ e = (q, p))",
												By(offGrid, wireInGrid))
											d.Show(
												"there the labeling is zero",
												By(offWire, offGrid, reads[1].At(e)))
										}))
									lowMirrored := c.Have(
										"the lower part is symmetric",
										"∀i j:num. i < N ∧ j < N ⇒ «lower»(a, (i, j)) = «lower»(a, (j, i))",
										Derive(func(d *Argument) {
											i := d.FixAs[Nat]("i")
											j := d.FixAs[Nat]("j")
											sites := d.Assume()
											mirror := d.Have(
												"the labeling is symmetric at (i, j)",
												"a((i, j)) = a((j, i))",
												By(sites, reads[2]))
											d.Show(
												"the lower part is taken at (i, j) exactly when at (j, i)",
												ByArith(swapped.At(i, j), mirror))
										}))
									lowered := c.Have(
										"so the lower part is a labeling of u",
										"«lower»(a) ∈ «labelings»(u)",
										By(lowBounded, lowZero, lowMirrored, At(inLabelings, N, u, c.TermAs[labeling]("«lower»(a)"))))
									restored := c.Have(
										"placing t on the lower part gives the labeling back",
										"«place»(t, «lower»(a)) = a",
										Derive(func(d *Argument) {
											d.Do(Funext())
											e := d.FixAs[Prod[Nat, Nat]]("e")
											d.Cases(d.TermAs[Bool]("e = (p, q) ∨ e = (q, p)"))
											d.When(
												"on the wire the remainder and t rebuild the value",
												func(f *Argument, onWire Fact) {
													f.Show(
														"the split of the wire value",
														ByArith(onWire, wireSplit.At(e)))
												})
											d.Otherwise(
												"off the wire nothing was changed",
												func(f *Argument, offWire Fact) {
													f.Show(
														"both read the old value",
														ByArith(offWire))
												})
										}))
									c.Show(
										"both parts",
										By(lowered, restored))
								}))
							labelingsOfU := b.TermAs[Set[labeling]]("«labelings»(u)")
							placeT := b.TermAs[Fun[labeling, labeling]]("«place»(t)")
							fiberT := b.TermAs[Set[labeling]]("«fiber»(t)")
							imageT := b.TermAs[Set[labeling]]("image(«place»(t), «labelings»(u))")
							into := b.Have(
								"the image of the labelings of u lies in the fiber of t",
								"image(«place»(t), «labelings»(u)) ⊆ «fiber»(t)",
								By(placed, set_image.ImageSubsetIff.At(placeT, labelingsOfU, fiberT)))
							covered := b.Have(
								"every labeling in the fiber is the image of its lower part",
								"∀a:prod(num, num) → num. a ∈ «fiber»(t) ⇒ a ∈ image(«place»(t), «labelings»(u))",
								Derive(func(c *Argument) {
									lab := c.FixAs[labeling]("a")
									inFiber := c.Assume()
									c.Do(Simp(Fwd(set_basic.InImage)))
									c.Take(c.TermAs[labeling]("«lower»(a)"))
									c.Show(
										"its lower part is a labeling of u that t is placed on",
										By(inFiber, lifted.At(lab)))
								}))
							onto := b.Have(
								"so placing t maps the labelings of u onto the fiber of t",
								"image(«place»(t), «labelings»(u)) = «fiber»(t)",
								By(
									into,
									covered,
									set_basic.SubsetDef.At(fiberT, imageT),
									set_order.SubsetAntisym.At(imageT, fiberT)))
							b.Show(
								"placing t is one-to-one and onto the fiber",
								By(injective, onto))
						}))
					arg.Show(
						"the top digit is below 2^h, and each digit is placed one-to-one onto its fiber",
						By(topDigit, placement))
				})
		}),
})}

// PolygonValueWire — widening the wire between two sites p and q by h bits
// splits the polygon value into a sum over the new top digit t: each term is
// the polygon value of the old web, with the corner tables at p and q reading
// the wire's value with t placed above it. The labelings of the widened web,
// grouped by their top digit on the wire, are the labelings of the old web
// with that digit placed, one for one.
var PolygonValueWire = polygonValueWireThm{family.Add(registry.ProofEntry{
	Name: "PolygonValueWire",
	Key:  "prop_70c3c808b5b103c5",
	Reading: "The symmetry of u on the wire is what lets one top digit serve both of its " +
		"entries, since a symmetric labeling carries one value there. Only the corner tables " +
		"at p and q change, each at the entry facing the other end; p and q may coincide.",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀p q h:num. " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"p < N",
			"q < N",
			"u((p, q)) = u((q, p))",
		},
		Conclusion: "polygon_value(N, s, w, «widened», g, x) = " +
			"Σ_{t<2 ^ h} polygon_value(N, s, w, u, «placed tables»(t), x)",
		Abbrev: Abbrev{
			{Name: "grid", Text: "set_cross({i:num | i < N}, {i:num | i < N})"},
			{Name: "labelings", Text: "λv:prod(num, num) → num. " +
				"    {a:prod(num, num) → num | " +
				"        a ∈ " +
				"        indexed_functions(«grid», " +
				"            λe:prod(num, num). 0, " +
				"            λe:prod(num, num). {z:num | z < 2 ^ v(e)}) ∧ " +
				"        (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}"},
			{Name: "widened", Text: "λe:prod(num, num). COND(e = (p, q) ∨ e = (q, p), u(e) + h, u(e))"},
			{Name: "place", Text: "λt:num. λa:prod(num, num) → num. λe:prod(num, num). " +
				"    COND(e = (p, q) ∨ e = (q, p), a(e) + 2 ^ u((p, q)) * t, a(e))"},
			{Name: "fiber", Text: "λt:num. " +
				"    {a:prod(num, num) → num | a ∈ «labelings»(«widened») ∧ div(a((p, q)), 2 ^ u((p, q))) = t}"},
			{Name: "weight", Text: "λa:prod(num, num) → num. " +
				"    Π_{i<N} g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))"},
			{Name: "placed tables", Text: "λt:num. λi z:num. λv:(num → num). " +
				"    g(i, z, λj:num. COND((i, j) = (p, q) ∨ (i, j) = (q, p), v(j) + 2 ^ u((p, q)) * t, v(j)))"},
		},
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			p, q, h *Expr[Nat],
			x *Arrow[Nat, Nat],
			pBelow, qBelow, symmetric Fact,
		) {
			a.Do(Unfold(PolygonValueDef))
			digits := a.Conjuncts(
				GroupPremises(pBelow, qBelow, symmetric, At(PolygonWirePlacement, N, u, p, q, h)),
				"a labeling of the widened web has a top digit below 2^h on the wire",
				"placing each such digit is one-to-one onto its fiber")
			sites := a.TermAs[Set[Nat]]("{i:num | i < N}")
			grid := a.TermAs[Set[Prod[Nat, Nat]]]("«grid»")
			gridFinite := a.Have(
				"the grid of pairs of sites is finite",
				"finite(«grid»)",
				By(finite_set.FiniteProduct.At(sites, sites), num_segment.FiniteBelowStrict.At(N)))
			assignments := a.Have(
				"the assignments of values below 2^(widened width) are finitely many",
				"finite(indexed_functions(«grid», "+
					"        λe:prod(num, num). 0, "+
					"        λe:prod(num, num). {z:num | z < 2 ^ «widened»(e)}))",
				By(
					gridFinite,
					num_segment.FiniteBelowStrict,
					indexed_functions.IndexedFunctionsFinite.At(
						grid,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λe:prod(num, num). 0"),
						a.TermAs[Fun[Prod[Nat, Nat], Set[Nat]]]("λe:prod(num, num). {z:num | z < 2 ^ «widened»(e)}"))))
			among := a.Have(
				"the labelings of the widened web are among them",
				"«labelings»(«widened») ⊆ "+
					"indexed_functions(«grid», "+
					"    λe:prod(num, num). 0, "+
					"    λe:prod(num, num). {z:num | z < 2 ^ «widened»(e)})",
				BySets())
			wideFinite := a.Have(
				"so the labelings of the widened web are finitely many",
				"finite(«labelings»(«widened»))",
				By(assignments, among, finite_set.FiniteSubset))
			labelingsWide := a.TermAs[Set[labeling]]("«labelings»(«widened»)")
			weight := a.TermAs[Fun[labeling, Real]]("«weight»")
			digitsBelow := a.TermAs[Set[Nat]]("{t:num | t < 2 ^ h}")
			regrouped := a.Have(
				"group the labelings of the widened web by their top digit on the wire",
				"Σ_{a∈«labelings»(«widened»)} «weight»(a) = Σ_{t<2 ^ h} Σ_{a∈«fiber»(t)} «weight»(a)",
				By(
					wideFinite,
					digits[0],
					set_image.ImageSubsetIff,
					real_sum.Regroup.At(
						labelingsWide,
						a.TermAs[Fun[labeling, Nat]](
							"λa:prod(num, num) → num. div(a((p, q)), 2 ^ u((p, q)))"),
						weight,
						digitsBelow)))
			perDigit := a.Have(
				"the fiber of a digit t sums as the labelings of u with t placed on the wire",
				"∀t:num. t < 2 ^ h ⇒ Σ_{a∈«fiber»(t)} «weight»(a) = Σ_{a∈«labelings»(u)} «weight»(«place»(t, a))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("t")
					tBelow := b.Assume()
					bijection := b.Conjuncts(
						GroupPremises(tBelow, digits[1].At(b.TermAs[Nat]("t"))),
						"placing t is one-to-one",
						"its image is the fiber of t")
					b.Show(
						"reindex the sum over the fiber by the placement",
						By(
							bijection[0],
							bijection[1],
							real_sum.Image.At(
								b.TermAs[Set[labeling]]("«labelings»(u)"),
								b.TermAs[Fun[labeling, labeling]]("«place»(t)"),
								weight),
							functions.ComposeApply))
				}))
			a.Show(
				"sum the fibers over the top digits",
				By(
					regrouped,
					perDigit,
					real_sum.Congruence.At(
						digitsBelow,
						a.TermAs[Fun[Nat, Real]]("λt:num. Σ_{a∈«fiber»(t)} «weight»(a)"),
						a.TermAs[Fun[Nat, Real]]("λt:num. Σ_{a∈«labelings»(u)} «weight»(«place»(t, a))"))))
		}),
})}

// PolygonValueCongruence — the polygon value reads each corner table only at
// the arguments it sums over: position i < N, its boundary digit (x(i) for a
// terminal, 0 otherwise, below 2^w either way) and a row of wire labels below
// 2^u((i, j)) for j < N and 0 past N. Two tables agreeing there give the same
// value. Every assignment the sum runs over has such rows, so the products
// agree termwise and so do the sums.
var PolygonValueCongruence = polygonValueCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PolygonValueCongruence",
	Key:  "prop_ec9bf0d4bd86efea",
	Reading: "Two corner tables that agree at every position on the " +
		"digits and wire labels the polygon allows give the same polygon value.",
	Build: family.Theorem(Statement{
		Binders: "∀N s w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g g':(num → num → (num → num) → real). " +
			"∀x:(num → num).",
		Hypotheses: []string{
			"∀i:num. i < s ⇒ x(i) < 2 ^ w",
			"∀i z:num. ∀v:(num → num). " +
				"    i < N ∧ z < 2 ^ w ∧ (∀j:num. j < N ⇒ v(j) < 2 ^ u((i, j))) ∧ (∀j:num. N ≤ j ⇒ v(j) = 0) ⇒ " +
				"    g(i, z, v) = g'(i, z, v)",
		},
		Conclusion: "polygon_value(N, s, w, u, g, x) = polygon_value(N, s, w, u, g', x)",
	},
		func(
			a *Argument,
			N, s, w *Expr[Nat],
			u *Arrow[Prod[Nat, Nat], Nat],
			g, gPrime *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], Real]],
			x *Arrow[Nat, Nat],
			digits, agree Fact,
		) {
			rows := a.TermAs[Set[Nat]]("{i:num | i < N}")
			grid := a.TermAs[Set[Prod[Nat, Nat]]]("set_cross({i:num | i < N}, {i:num | i < N})")
			unwired := a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λp:prod(num, num). 0")
			wired := a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λp:prod(num, num). {z:num | z < 2 ^ u(p)}")
			termwise := a.Have(
				"on a labeling of the wires the two tables agree at every position",
				Statement{
					Binders: "∀a:(prod(num, num) → num). ∀i:num.",
					Hypotheses: []string{
						"a ∈ " +
							"indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
							"    λp:prod(num, num). 0, " +
							"    λp:prod(num, num). {z:num | z < 2 ^ u(p)})",
						"i < N",
					},
					Conclusion: "g(i, COND(i < s, x(i), 0), λj:num. a((i, j))) = " +
						"g'(i, COND(i < s, x(i), 0), λj:num. a((i, j)))",
				},
				Derive(func(a *Argument) {
					lab := a.FixAs[labeling]("a")
					i := a.FixAs[Nat]("i")
					given := a.Conjuncts(
						a.Assume(),
						"a labels the wires",
						"i is a position")
					inRange := a.Have(
						"row i of a stays below the wire bounds",
						"∀j:num. j < N ⇒ a((i, j)) < 2 ^ u((i, j))",
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							early := a.Assume()
							a.Show(
								"(i, j) is a wire of the grid",
								By(
									early,
									given[1],
									given[0],
									indexed_functions.IndexedFunctionsCoordinate.At(
										grid,
										unwired,
										wired,
										a.TermAs[Prod[Nat, Nat]]("(i, j)"),
										lab),
									set_product.InCross.At(rows, rows, i, j)))
						}))
					offGrid := a.Have(
						"row i of a vanishes past N",
						"∀j:num. N ≤ j ⇒ a((i, j)) = 0",
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							late := a.Assume()
							outside := a.Have(
								"(i, j) lies off the grid",
								"(i, j) ∉ set_cross({i:num | i < N}, {i:num | i < N})",
								ByArith(late, set_product.InCross.At(rows, rows, i, j)))
							a.Show(
								"a takes the value 0 off the grid",
								By(
									outside,
									given[0],
									indexed_functions.IndexedFunctionsInactive.At(
										grid,
										unwired,
										wired,
										a.TermAs[Prod[Nat, Nat]]("(i, j)"),
										lab)))
						}))
					digit := a.Have(
						"the boundary digit at i is below 2^w",
						"COND(i < s, x(i), 0) < 2 ^ w",
						ByArith(digits.At(i)))
					a.Show(
						"the tables agree at the digit and the row position i reads",
						By(
							agree.At(
								i,
								a.TermAs[Nat]("COND(i < s, x(i), 0)"),
								a.TermAs[Fun[Nat, Nat]]("λj:num. a((i, j))")),
							given[1],
							digit,
							inRange,
							offGrid))
				}))
			a.Show(
				"sums over the same assignments of termwise equal products",
				Unfold(PolygonValueDef),
				By(termwise, real_sum.Congruence, real_product.Congruence))
		}),
})}
