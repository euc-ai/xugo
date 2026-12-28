package next_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// NewRecordRanges — the new records of a round keep the ranges a kit needs at the cap (K + 2)·Z: a
// record of the catalog has a terminal label at most n, a bit at a terminal, and its exponent and
// its charges below d + 4 within (K + 2)·Z, when the old records have their ranges at the cap Z,
// the descriptors hold at most K old records each, the alternatives show the terminal labels and
// bits of their descriptors, their exponent shifts lie in the low and high windows of the round,
// a new record carries the tariff of its alternative or nothing, and the buffer is at most Z. A
// terminal of a window shows the label and the bit of a terminal row of its descriptor; the
// tariff of a descriptor of at most K records is within (K + 2)·Z (TariffBound); and each new
// charge is 0 or a coordinate of the tariff.
var NewRecordRanges = newRecordRangesThm{family.Add(registry.ProofEntry{
	Name: "NewRecordRanges",
	Key:  "prop_b395c6558e94e9ec",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β θ:(A → num). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀e₁:(prod(prod(C, num), num) → int). " +
			"∀c₁:(prod(prod(C, num), num) → num → int). " +
			"∀a K M w Z d:num. " +
			"∀r:prod(prod(C, num), num).",
		Hypotheses: []string{
			"∀j:A. " +
				"    j ∈ R ⇒ " +
				"    t(j) ≤ n ∧ (t(j) ≠ 0 ⇒ β(j) < 2) ∧ θ(j) ≤ K ∧ |e(j)| ≤ &Z ∧ (∀k:num. k < d ⇒ |c(j, k)| ≤ &Z)",
			"∀x:C. x ∈ X₀ ⇒ finite(U(x)) ∧ card(U(x)) ≤ K ∧ «rows»(x) ⊆ R",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    {(Γ(x).terminal(j, u), Γ(x).bit(j, u)):prod(num, num) | " +
				"        u:num | " +
				"        u ∈ Γ(x).window(j) ∧ Γ(x).terminal(j, u) ≠ 0} = " +
				"    {(t(ρ(x, u)), β(ρ(x, u))):prod(num, num) | u:num | u ∈ U(x) ∧ t(ρ(x, u)) ≠ 0}",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    -&(«low»(a, K, M) * (2 * w)) ≤ Γ(x).exponent(j) ∧ " +
				"    Γ(x).exponent(j) ≤ &((«high»(a, K, M) + M) * (2 * w))",
			"∀q:prod(prod(C, num), num). ∀k:num. " +
				"    q ∈ disk_catalog_records(X₀, Γ) ∧ k < d ⇒ c₁(q, k) = &0 ∨ c₁(q, k) = «cost»(fst(fst(q)), k)",
			"∀q:prod(prod(C, num), num). " +
				"    q ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(q, d) = &0 ∨ c₁(q, d) = «exponent»(fst(fst(q)))",
			"∀q:prod(prod(C, num), num). " +
				"    q ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(q, d + 1) = &0 ∨ c₁(q, d + 1) = &«volume»(fst(fst(q)))",
			"∀q:prod(prod(C, num), num). " +
				"    q ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(q, d + 2) = &0 ∨ c₁(q, d + 2) = -«exponent»(fst(fst(q)))",
			"∀q:prod(prod(C, num), num). " +
				"    q ∈ disk_catalog_records(X₀, Γ) ⇒ " +
				"    c₁(q, d + 3) = &0 ∨ " +
				"    c₁(q, d + 3) = &(«density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), «new shift»(q)))",
			"∀q:prod(prod(C, num), num). " +
				"    q ∈ disk_catalog_records(X₀, Γ) ⇒ " +
				"    e₁(q) = &0 ∨ e₁(q) = «exponent»(fst(fst(q))) + «new shift»(q)",
			"0 < a",
			"0 < K",
			"«buffer»(a, K, M, w) ≤ Z",
			"r ∈ disk_catalog_records(X₀, Γ)",
		},
		Conclusion: "«new terminal»(r) ≤ n ∧ " +
			"(«new terminal»(r) ≠ 0 ⇒ «new bit»(r) < 2) ∧ " +
			"|e₁(r)| ≤ &((K + 2) * Z) ∧ " +
			"(∀k:num. k < d + 4 ⇒ |c₁(r, k)| ≤ &((K + 2) * Z))",
		Abbrev: Abbrev{
			{Name: "new terminal", Text: "λr:prod(prod(C, num), num). " +
				"    Γ(fst(fst(r))).terminal(snd(fst(r)), snd(r))"},
			{Name: "new bit", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).bit(snd(fst(r)), snd(r))"},
			{Name: "new shift", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).exponent(snd(fst(r)))"},
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "cost", Text: "λx:C. λk:num. Σ_{u∈U(x)} c(ρ(x, u), k)"},
			{Name: "exponent", Text: "λx:C. Σ_{u∈U(x)} e(ρ(x, u))"},
			{Name: "volume", Text: "λx:C. Σ_{u∈U(x)} «q»(a, K) ^ θ(ρ(x, u))"},
		},
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t, β, θ *Arrow[A, Nat],
		e *Arrow[A, Int],
		c *Arrow2[A, Nat, Int],
		X0 *Expr[Set[C]],
		U *Arrow[C, Set[Nat]],
		ρ *Arrow2[C, Nat, A],
		Γ *Arrow[C, catalog_round.DiskAlternatives[B]],
		e1 *Arrow[knit_catalog.CatalogRecord, Int],
		c1 *Arrow2[knit_catalog.CatalogRecord, Nat, Int],
		a, K, M, w, Z, d *Expr[Nat],
		r *Expr[knit_catalog.CatalogRecord],
		ranged, descriptors, observed, shifts, oldCharges, exponentCharge, volumeCharge, previousCharge, lowCharge,
		newExponent, positiveA, positiveK, buffered, isRecord Fact,
	) {
		p := arg
		x := p.TermAs[C]("fst(fst(r))")
		j := p.TermAs[Nat]("snd(fst(r))")
		window := p.TermAs[Set[Nat]]("U(fst(fst(r)))")
		heats := p.TermAs[Fun[Nat, Nat]]("λv:num. θ(ρ(fst(fst(r)), v))")
		shift := p.TermAs[Int]("«new shift»(r)")
		tagged := p.Have(
			"r is a vertex of the window of a tag",
			"fst(r) ∈ disk_catalog_tags(X₀, Γ) ∧ snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))",
			By(isRecord))
		alternative := p.Have(
			"the tag is an alternative of a descriptor",
			"fst(fst(r)) ∈ X₀ ∧ snd(fst(r)) < Γ(fst(fst(r))).count",
			By(tagged))
		rows := p.Have(
			"whose rows are records of R",
			"∀u:num. u ∈ U(fst(fst(r))) ⇒ ρ(fst(fst(r)), u) ∈ R",
			BySets(descriptors.At(x), alternative))
		terminal := p.Have(
			"a terminal of the window is a terminal row of the descriptor, with the same bit",
			"«new terminal»(r) ≤ n ∧ («new terminal»(r) ≠ 0 ⇒ «new bit»(r) < 2)",
			Derive(func(q *Argument) {
				q.Cases(q.TermAs[Bool]("«new terminal»(r) = 0"))
				q.When(
					"r is no terminal",
					func(v *Argument, none Fact) {
						v.Show(
							"its label 0 is at most n",
							ByArith(none))
					})
				q.Otherwise(
					"r is a terminal",
					func(v *Argument, marked Fact) {
						observedNew := v.Have(
							"its label and bit are observed in its window",
							"(«new terminal»(r), «new bit»(r)) ∈ "+
								"{(Γ(fst(fst(r))).terminal(snd(fst(r)), u), Γ(fst(fst(r))).bit(snd(fst(r)), u)):prod(num, num) | "+
								"    u:num | "+
								"    u ∈ Γ(fst(fst(r))).window(snd(fst(r))) ∧ Γ(fst(fst(r))).terminal(snd(fst(r)), u) ≠ 0}",
							BySets(tagged, marked, pairs.PairEta.At(r)))
						observedOld := v.Have(
							"so in its descriptor, the observed labels being the same",
							"(«new terminal»(r), «new bit»(r)) ∈ "+
								"{(t(ρ(fst(fst(r)), u)), β(ρ(fst(fst(r)), u))):prod(num, num) | "+
								"    u:num | "+
								"    u ∈ U(fst(fst(r))) ∧ t(ρ(fst(fst(r)), u)) ≠ 0}",
							By(observedNew, observed.At(v.TermAs[C]("fst(fst(r))"), v.TermAs[Nat]("snd(fst(r))")), tagged))
						u, origin := v.ObtainAs[Nat](
							"they are the label and the bit of a row",
							"∃u:num. "+
								"    u ∈ U(fst(fst(r))) ∧ "+
								"    «new terminal»(r) = t(ρ(fst(fst(r)), u)) ∧ "+
								"    «new bit»(r) = β(ρ(fst(fst(r)), u))",
							BySets(observedOld, pairs.PairEq))
						v.Show(
							"a record of R, whose label is at most n and whose bit is a bit",
							ByArith(origin, rows.At(u), ranged.At(v.TermAs[A]("ρ(fst(fst(r)), u)")), marked))
					})
			}))
		finiteWindow := p.Have(
			"the window of the descriptor is finite",
			"finite(U(fst(fst(r))))",
			By(descriptors.At(x), alternative))
		rowRanges := p.Have(
			"its rows have heat at most K and exponents and charges at most Z in size",
			Statement{
				Binders: "∀v:num.",
				Hypotheses: []string{
					"v ∈ U(fst(fst(r)))",
				},
				Conclusion: "θ(ρ(fst(fst(r)), v)) ≤ K ∧ " +
					"|e(ρ(fst(fst(r)), v))| ≤ &Z ∧ " +
					"(∀k:num. k < d ⇒ |c(ρ(fst(fst(r)), v), k)| ≤ &Z)",
			},
			By(rows, ranged))
		tariff := p.Have(
			"so its volume, its low charge and its exponent, moved by the shift or not, are within the cap",
			"«volume»(fst(fst(r))) ≤ (K + 2) * Z ∧ "+
				"«density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), «new shift»(r)) ≤ (K + 2) * Z ∧ "+
				"|«exponent»(fst(fst(r)))| ≤ &(K * Z) ∧ "+
				"|«exponent»(fst(fst(r))) + «new shift»(r)| ≤ &((K + 2) * Z)",
			By(
				finiteWindow,
				descriptors.At(x),
				alternative,
				positiveA,
				positiveK,
				rowRanges,
				shifts.At(x, j),
				buffered,
				At(
					catalog_round.TariffBound,
					window,
					heats,
					p.TermAs[Fun2[Nat, Nat, Int]]("λv:num. λi:num. e(ρ(fst(fst(r)), v))"),
					shift,
					a,
					K,
					M,
					w,
					Z)))
		costs := p.Have(
			"and each of its old charges sums to at most K·Z in size",
			"∀k:num. k < d ⇒ |«cost»(fst(fst(r)), k)| ≤ &(K * Z)",
			Derive(func(q *Argument) {
				q.FixAs[Nat]("k")
				old := q.Assume()
				q.Show(
					"a sum of at most K charges at most Z in size",
					By(
						finiteWindow,
						descriptors.At(x),
						alternative,
						positiveA,
						positiveK,
						rowRanges,
						old,
						shifts.At(x, j),
						buffered,
						At(
							catalog_round.TariffBound,
							window,
							heats,
							q.TermAs[Fun2[Nat, Nat, Int]]("λv:num. λi:num. c(ρ(fst(fst(r)), v), k)"),
							shift,
							a,
							K,
							M,
							w,
							Z)))
			}))
		exponent := p.Have(
			"the exponent of r is 0 or the descriptor's, moved by the shift",
			"|e₁(r)| ≤ &((K + 2) * Z)",
			ByArith(newExponent.At(r), isRecord, tariff))
		zero := p.Have(
			"a natural number is at least 0",
			"0 ≤ «density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), «new shift»(r))",
			ByArith())
		sign := p.Have(
			"so the density, where it is charged, is not negative as an integer",
			"int_of_num(0) ≤ "+
				"int_of_num(«density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), «new shift»(r)))",
			By(zero, int_embed.OfNumLe))
		fresh := p.Have(
			"each of the four new charges of r is 0 or one of these",
			"|c₁(r, d)| ≤ &((K + 2) * Z) ∧ "+
				"|c₁(r, d + 1)| ≤ &((K + 2) * Z) ∧ "+
				"|c₁(r, d + 2)| ≤ &((K + 2) * Z) ∧ "+
				"|c₁(r, d + 3)| ≤ &((K + 2) * Z)",
			ByArith(
				exponentCharge.At(r),
				volumeCharge.At(r),
				previousCharge.At(r),
				lowCharge.At(r),
				isRecord,
				tariff,
				sign))
		old := p.Have(
			"and each old charge of r is 0 or the descriptor's",
			"∀k:num. k < d ⇒ |c₁(r, k)| ≤ &((K + 2) * Z)",
			Derive(func(q *Argument) {
				k := q.FixAs[Nat]("k")
				below := q.Assume()
				q.Show(
					"at most K·Z in size",
					ByArith(oldCharges.At(r, k), isRecord, below, costs.At(k)))
			}))
		charges := p.Have(
			"so every charge of r below d + 4 is within the cap",
			"∀k:num. k < d + 4 ⇒ |c₁(r, k)| ≤ &((K + 2) * Z)",
			Derive(func(q *Argument) {
				k := q.FixAs[Nat]("k")
				bound := q.Assume()
				q.Cases(q.TermAs[Bool]("k < d"))
				q.When(
					"below d the coordinate is an old one",
					func(v *Argument, isOld Fact) {
						v.Show(
							"whose charge is bounded",
							By(old.At(k), isOld))
					})
				q.Otherwise(
					"from d on it is one of the four new coordinates",
					func(v *Argument, notOld Fact) {
						which := v.Have(
							"k is d, d + 1, d + 2 or d + 3",
							"k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3",
							ByArith(notOld, bound))
						v.Show(
							"whose charges are bounded",
							By(which, fresh))
					})
			}))
		p.Show(
			"these are the ranges of r",
			By(terminal, exponent, charges))

	}),
})}
