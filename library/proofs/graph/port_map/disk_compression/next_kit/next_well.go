package next_kit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/catalog_round"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/kit_deck"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_reset"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_window"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// NextWell — after a round the new records are well for the next round, at width 16384w, charge cap
// (K + 2)·Z and area 36·N: the full records over the windows of the catalog form a knit,
// finitely many and at most 2^((h + 1)·16384w) of heat at most h, with terminal labels at most n,
// bits at the terminals, heats at most K and exponents and charges at most (K + 2)·Z in size, in
// configurations of at most 36·N records. The records of the windows form a knit (CatalogSound),
// which the full records lie over (FullKnitSound). There are at most 2^w descriptors, the
// vocabulary bounding them (SmallSubsetFamilyCount), so at most 2^(6w) records (NewRecordCount)
// and, counted by the record they lie over, at most 2^((h + 1)·16384w) full records of heat at most
// h (FullRecordCount). A record keeps the ranges a kit needs at the new cap (NewRecordRanges). A
// configuration of full records lies one-to-one over a configuration of records
// (ProjectConfiguration), which expands a choice of alternatives over the parts of an old
// configuration (CatalogBack, CatalogConfigurations) and so has at most 36 records for each of its
// at most N records (PartsSums, ExpansionSums).
var NextWell = nextWellThm{family.Add(registry.ProofEntry{
	Name: "NextWell",
	Key:  "prop_f7faf2c5ccfbb8a",
	Reading: "R is the old deck, ready for a round at width w, charge cap Z and area N: a knit " +
		"with terminals t, bits β, heats θ, exponents e and d charges c, whose configurations at an " +
		"input y are «old»(y). X₀ are its descriptors: U(x), τ(x), b(x) and ρ(x) are the window, " +
		"port map, stubs and rows of x. Γ is the catalog: Γ(x) holds the alternatives of x, and a " +
		"new record ((x, j), u) is the vertex u of the window of alternative j, with the terminal " +
		"label, bit, heat and socket «new terminal», «new bit», «new heat» and «new socket» give it " +
		"and the exponent shift «new shift» of its alternative; it carries the tariff of its " +
		"window, ClipGate's charges at the density and the low window of the round with patch width " +
		"2w, or nothing. F is the set of full records, π(q) the record a full record q lies over " +
		"and ℓ(q, p) its label at port p; «next»(y) are their configurations at an input y.",
	Build: family.Theorem(Statement{
		Binders: "∀R:set(A). " +
			"∀n:num. " +
			"∀t β θ:(A → num). " +
			"∀κ:(A → num → prod(B, B)). " +
			"∀e:(A → int). " +
			"∀c:(A → num → int). " +
			"∀X₀:set(C). " +
			"∀U:(C → set(num)). " +
			"∀τ:(C → prod(num, num) → prod(num, num)). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀Γ:(C → disk_alternatives(B)). " +
			"∀e₁:(prod(prod(C, num), num) → int). " +
			"∀c₁:(prod(prod(C, num), num) → num → int). " +
			"∀F:set(E). " +
			"∀π:(E → prod(prod(C, num), num)). " +
			"∀ℓ:(E → num → num). " +
			"∀a K M w Z N d:num.",
		Hypotheses: []string{
			"disk_knit(R, n, t, κ)",
			"finite(R)",
			"(card(R) + 2) ^ K ≤ 2 ^ w",
			"∀y:(num → num). ∀T:set(A). T ∈ «old»(y) ⇒ card(T) ≤ N",
			"∀j:A. " +
				"    j ∈ R ⇒ " +
				"    t(j) ≤ n ∧ (t(j) ≠ 0 ⇒ β(j) < 2) ∧ θ(j) ≤ K ∧ |e(j)| ≤ &Z ∧ (∀k:num. k < d ⇒ |c(j, k)| ≤ &Z)",
			"finite(X₀)",
			"∀x:C. " +
				"    x ∈ X₀ ⇒ " +
				"    U(x) ≠ ∅ ∧ " +
				"    card(U(x)) ≤ K ∧ " +
				"    disk_window(U(x), τ(x), s(x), b(x), ρ(x), κ) ∧ " +
				"    injective_on(U(x), ρ(x)) ∧ " +
				"    «rows»(x) ⊆ R",
			"injective_on(X₀, «rows»)",
			"∀y:(num → num). ∀T:set(A). " +
				"    T ∈ «old»(y) ⇒ " +
				"    ∃P:set(C). ∀G:set(C). " +
				"        G ⊆ X₀ ∧ " +
				"        (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))) ∧ " +
				"        ⋃image(«rows», G) = T ⇔ " +
				"        G = P",
			"disk_catalog(t, β, κ, X₀, U, s, b, ρ, Γ)",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    Γ(x).window(j) = U(x) ∧ " +
				"    Γ(x).map(j) = τ(x) ∧ " +
				"    Γ(x).stub(j) = b(x) ∧ " +
				"    (∀u:num. u ∈ U(x) ⇒ Γ(x).terminal(j, u) = t(ρ(x, u))) ∨ " +
				"    ((∀u:num. u ∈ U(x) ⇒ t(ρ(x, u)) = 0) ∧ " +
				"        (∀u:num. u ∈ Γ(x).window(j) ⇒ Γ(x).terminal(j, u) = 0) ∧ " +
				"        port_patch(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)) ∧ " +
				"        port_disk(Γ(x).window(j), Γ(x).map(j), s(x), Γ(x).stub(j)))",
			"∀x:C. x ∈ X₀ ⇒ Γ(x).count ≤ 2 ^ (2 * (2 * w))",
			"∀x:C. ∀j:num. x ∈ X₀ ∧ j < Γ(x).count ⇒ card(Γ(x).window(j)) ≤ 36 * card(U(x))",
			"∀x:C. ∀j u:num. x ∈ X₀ ∧ j < Γ(x).count ∧ u ∈ Γ(x).window(j) ⇒ Γ(x).heat(j, u) ≤ K",
			"∀x:C. ∀j:num. " +
				"    x ∈ X₀ ∧ j < Γ(x).count ⇒ " +
				"    -&(«low»(a, K, M) * (2 * w)) ≤ Γ(x).exponent(j) ∧ " +
				"    Γ(x).exponent(j) ≤ &((«high»(a, K, M) + M) * (2 * w))",
			"image(π, F) ⊆ disk_catalog_records(X₀, Γ)",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ " +
				"    finite(«fibre»(r)) ∧ card(«fibre»(r)) ≤ 2 ^ (4 * (1000 * («new heat»(r) + 1) * (2 * w)))",
			"∀r:prod(prod(C, num), num). ∀k:num. " +
				"    r ∈ disk_catalog_records(X₀, Γ) ∧ k < d ⇒ c₁(r, k) = &0 ∨ c₁(r, k) = «cost»(fst(fst(r)), k)",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(r, d) = &0 ∨ c₁(r, d) = «exponent»(fst(fst(r)))",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(r, d + 1) = &0 ∨ c₁(r, d + 1) = &«volume»(fst(fst(r)))",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ c₁(r, d + 2) = &0 ∨ c₁(r, d + 2) = -«exponent»(fst(fst(r)))",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ " +
				"    c₁(r, d + 3) = &0 ∨ " +
				"    c₁(r, d + 3) = &(«density»(a, K) * disk_low_shift(«low»(a, K, M) * (2 * w), «new shift»(r)))",
			"∀r:prod(prod(C, num), num). " +
				"    r ∈ disk_catalog_records(X₀, Γ) ⇒ " +
				"    e₁(r) = &0 ∨ e₁(r) = «exponent»(fst(fst(r))) + «new shift»(r)",
			"0 < a",
			"0 < K",
			"36 * K ≤ w",
			"«buffer»(a, K, M, w) ≤ Z",
		},
		Conclusion: "disk_knit(F, n, λq:E. «new terminal»(π(q)), «full») ∧ " +
			"finite(F) ∧ " +
			"(∀q:E. " +
			"    q ∈ F ⇒ " +
			"    «new terminal»(π(q)) ≤ n ∧ " +
			"    («new terminal»(π(q)) ≠ 0 ⇒ «new bit»(π(q)) < 2) ∧ " +
			"    «new heat»(π(q)) ≤ K ∧ " +
			"    |e₁(π(q))| ≤ &((K + 2) * Z) ∧ " +
			"    (∀k:num. k < d + 4 ⇒ |c₁(π(q), k)| ≤ &((K + 2) * Z))) ∧ " +
			"(∀i:num. card({q:E | q ∈ F ∧ «new heat»(π(q)) ≤ i}) ≤ 2 ^ ((i + 1) * (16384 * w))) ∧ " +
			"(∀y:(num → num). ∀S:set(E). S ∈ «next»(y) ⇒ card(S) ≤ 36 * N)",
		Abbrev: Abbrev{
			{Name: "new terminal", Text: "λr:prod(prod(C, num), num). " +
				"    Γ(fst(fst(r))).terminal(snd(fst(r)), snd(r))"},
			{Name: "new bit", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).bit(snd(fst(r)), snd(r))"},
			{Name: "new heat", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).heat(snd(fst(r)), snd(r))"},
			{Name: "new socket", Text: "λr:prod(prod(C, num), num). λp:num. " +
				"    Γ(fst(fst(r))).socket(snd(fst(r)), snd(r), p)"},
			{Name: "new shift", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).exponent(snd(fst(r)))"},
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			{Name: "old", Text: "λy:(num → num). disk_configurations(R, n, t, β, κ, y)"},
			{Name: "cost", Text: "λx:C. λk:num. Σ_{u∈U(x)} c(ρ(x, u), k)"},
			{Name: "exponent", Text: "λx:C. Σ_{u∈U(x)} e(ρ(x, u))"},
			{Name: "volume", Text: "λx:C. Σ_{u∈U(x)} «q»(a, K) ^ θ(ρ(x, u))"},
			{Name: "fibre", Text: "λr:prod(prod(C, num), num). {q:E | q ∈ F ∧ π(q) = r}"},
			{Name: "full", Text: "λq:E. λp:num. socket_label(«new socket»(π(q), p), ℓ(q, p))"},
			{Name: "next", Text: "λy:(num → num). " +
				"    disk_configurations(F, n, λq:E. «new terminal»(π(q)), λq:E. «new bit»(π(q)), «full», y)"},
			// The entries below are read by the proof's claims only.
			{Name: "new", Text: "λy:(num → num). " +
				"    disk_configurations(disk_catalog_records(X₀, Γ), " +
				"        n, " +
				"        «new terminal», " +
				"        «new bit», " +
				"        «new socket», " +
				"        y)"},
			{Name: "back", Text: "λV:set(prod(prod(C, num), num)). " +
				"    ⋃image(λr:prod(prod(C, num), num). «rows»(fst(fst(r))), V)"},
			{Name: "choices", Text: "λP:set(C). indexed_functions(P, λx:C. 0, λx:C. {i:num | i < Γ(x).count})"},
			{Name: "expand", Text: "λP:set(C). λj:(C → num). " +
				"    {r:prod(prod(C, num), num) | " +
				"        r ∈ disk_catalog_records(X₀, Γ) ∧ fst(fst(r)) ∈ P ∧ snd(fst(r)) = j(fst(fst(r)))}"},
		},
	}, func(
		arg *Argument,
		R *Expr[Set[A]],
		n *Expr[Nat],
		t, β, θ *Arrow[A, Nat],
		κ *Arrow2[A, Nat, Prod[B, B]],
		e *Arrow[A, Int],
		c *Arrow2[A, Nat, Int],
		X0 *Expr[Set[C]],
		U *Arrow[C, Set[Nat]],
		τ *Arrow2[C, knit_catalog.CatalogDart, knit_catalog.CatalogDart],
		s *Arrow[C, Nat],
		b *Arrow2[C, Nat, knit_catalog.CatalogDart],
		ρ *Arrow2[C, Nat, A],
		Γ *Arrow[C, catalog_round.DiskAlternatives[B]],
		e1 *Arrow[knit_catalog.CatalogRecord, Int],
		c1 *Arrow2[knit_catalog.CatalogRecord, Nat, Int],
		F *Expr[Set[E]],
		π *Arrow[E, knit_catalog.CatalogRecord],
		ℓ *Arrow2[E, Nat, Nat],
		a, K, M, w, Z, N, d *Expr[Nat],
		knit, finiteR, vocabulary, sized, ranged, finiteX, descriptors, distinct, unique, catalog, replaced,
		alternatives, grown, newHot, shifts, over, fibres, oldCharges, exponentCharge, volumeCharge, previousCharge,
		lowCharge, newExponent, positiveA, positiveK, basic, buffered Fact,
	) {
		records := arg.TermAs[Set[knit_catalog.CatalogRecord]]("disk_catalog_records(X₀, Γ)")
		observed := arg.Conjuncts(
			arg.Unfolded(catalog, knit_catalog.DiskCatalogDef),
			"the new windows are nonempty connected windows",
			"joined off their stubs",
			"a socket off the stubs of a new window lies on one port of one new record",
			"the stubs of a new window carry the sockets of the descriptor's stubs",
			"a new window has as many roots as its descriptor",
			"and shows the terminal labels and bits of its descriptor")
		newWindows, observedLabels := observed[0], observed[5]
		windowsOf := arg.Have(
			"the window of a descriptor is a window of its records",
			Statement{
				Binders:    "∀x:C.",
				Hypotheses: []string{"x ∈ X₀"},
				Conclusion: "U(x) ≠ ∅ ∧ " +
					"finite(U(x)) ∧ " +
					"card(U(x)) ≤ K ∧ " +
					"port_window(U(x), τ(x), s(x), b(x)) ∧ " +
					"injective_on(U(x), ρ(x)) ∧ " +
					"«rows»(x) ⊆ R ∧ " +
					"(∀d:prod(num, num). " +
					"    d ∈ port_darts(U(x)) ∧ d ∉ port_boundary(s(x), b(x)) ⇒ " +
					"    κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d))))",
			},
			Derive(func(p *Argument) {
				x := p.FixAs[C]("x")
				inX := p.Assume()
				window := p.Conjuncts(
					GroupPremises(inX, descriptors.At(x)),
					"the window is not empty",
					"has at most K vertices",
					"is a window of its records",
					"lists them one-to-one",
					"and they are records of R")
				clauses := p.Conjuncts(
					p.Unfolded(window[2], knit_window.DiskWindowDef),
					"a window of the port map",
					"connected",
					"joined off its stubs to reversed sockets",
					"carrying the reverse of no stub's socket",
					"and lifting along its stubs")
				finiteWindow := p.Have(
					"a port map lives on finitely many vertices",
					"finite(U(x))",
					By(clauses[0], port_map.PortWindowDef, port_map.PortMapFinite))
				p.Show(
					"the clauses of the window that the round reads",
					By(window[0], window[1], clauses[0], window[3], window[4], finiteWindow, clauses[2]))
			}))
		recordsKnit := arg.Have(
			"the records of the windows form a knit (CatalogSound)",
			"disk_knit(disk_catalog_records(X₀, Γ), n, «new terminal», «new socket»)",
			By(
				knit,
				finiteR,
				finiteX,
				descriptors,
				catalog,
				replaced,
				knit_catalog.CatalogSound.At(R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ)))
		rowsOf := arg.Have(
			"the rows of a descriptor are a nonempty set of at most K records",
			"∀x:C. x ∈ X₀ ⇒ «rows»(x) ≠ ∅ ∧ «rows»(x) ⊆ R ∧ card(«rows»(x)) ≤ K",
			Derive(func(p *Argument) {
				x := p.FixAs[C]("x")
				inX := p.Assume()
				p.Show(
					"its rows are the image of its at most K vertices",
					BySets(
						windowsOf.At(x),
						inX,
						cardinality.BoundedCountOfImage.At(p.TermAs[Fun[Nat, A]]("ρ(x)"), p.TermAs[Set[Nat]]("U(x)"), K)))
			}))
		fewDescriptors := arg.Have(
			"the descriptors, told apart by their rows, number at most card(R)^K",
			"card(X₀) ≤ card(R) ^ K",
			By(
				finiteR,
				rowsOf,
				distinct,
				At(nat_product.SmallSubsetFamilyCount, R, X0, arg.TermAs[Fun[C, Set[A]]]("«rows»"), K)))
		withinWidth := arg.Have(
			"which the vocabulary puts below 2^w",
			"card(X₀) ≤ 2 ^ w",
			ByArith(
				fewDescriptors,
				vocabulary,
				nat_order.PowBaseMonotone.At(arg.TermAs[Nat]("card(R)"), arg.TermAs[Nat]("card(R) + 2"), K)))
		windowSizes := arg.Have(
			"a new window has at most 36K ≤ w < 2^w vertices",
			Statement{
				Binders:    "∀u:prod(C, num).",
				Hypotheses: []string{"fst(u) ∈ X₀ ∧ snd(u) < Γ(fst(u)).count"},
				Conclusion: "finite(Γ(fst(u)).window(snd(u))) ∧ card(Γ(fst(u)).window(snd(u))) ≤ 2 ^ w",
			},
			Derive(func(p *Argument) {
				p.FixAs[knit_catalog.CatalogTag]("u")
				alternative := p.Assume()
				descriptor := p.TermAs[C]("fst(u)")
				index := p.TermAs[Nat]("snd(u)")
				finiteWindow := p.Have(
					"the new window is finite",
					"finite(Γ(fst(u)).window(snd(u)))",
					By(newWindows.At(descriptor, index), alternative, port_map.PortWindowDef, port_map.PortMapFinite))
				grownWindow := p.Have(
					"with at most 36 vertices for each of the at most K vertices of its descriptor",
					"card(Γ(fst(u)).window(snd(u))) ≤ 36 * K",
					ByArith(grown.At(descriptor, index), windowsOf.At(descriptor), alternative))
				p.Show(
					"and 36K ≤ w < 2^w",
					ByArith(finiteWindow, grownWindow, basic, nat_order.LessThanPowTwoSelf.At(w)))
			}))
		recordsAre := arg.Have(
			"the new records are the vertices of the windows of the alternatives",
			"disk_catalog_records(X₀, Γ) = "+
				"{r:prod(prod(C, num), num) | "+
				"    fst(r) ∈ {c:prod(C, num) | fst(c) ∈ X₀ ∧ snd(c) < Γ(fst(c)).count} ∧ "+
				"    snd(r) ∈ Γ(fst(fst(r))).window(snd(fst(r)))}",
			BySets())
		fewRecords := arg.Have(
			"so the records number at most 2^(6w)",
			"finite(disk_catalog_records(X₀, Γ)) ∧ card(disk_catalog_records(X₀, Γ)) ≤ 2 ^ (6 * w)",
			By(
				recordsAre,
				finiteX,
				withinWidth,
				alternatives,
				windowSizes,
				catalog_round.NewRecordCount.At(
					X0,
					arg.TermAs[Fun[C, Nat]]("λx:C. Γ(x).count"),
					arg.TermAs[Fun[knit_catalog.CatalogTag, Set[Nat]]]("λc:prod(C, num). Γ(fst(c)).window(snd(c))"),
					w)))
		heat := arg.TermAs[Fun[knit_catalog.CatalogRecord, Nat]]("«new heat»")
		graded := arg.Have(
			"and the full records of heat at most i, counted by "+
				"the record they lie over, at most 2^((i + 1)·16384w)",
			"∀i:num. "+
				"    finite({q:E | q ∈ F ∧ «new heat»(π(q)) ≤ i}) ∧ "+
				"    card({q:E | q ∈ F ∧ «new heat»(π(q)) ≤ i}) ≤ 2 ^ ((i + 1) * (16384 * w))",
			Derive(func(p *Argument) {
				i := p.FixAs[Nat]("i")
				p.Show(
					"at most 2^(4·1000(θ₁ + 1)·2w) full records lie over a record",
					By(fewRecords, over, fibres, catalog_round.FullRecordCount.At(records, F, π, heat, w, i)))
			}))
		lying := arg.Have(
			"a full record lies over a record",
			"∀q:E. q ∈ F ⇒ π(q) ∈ disk_catalog_records(X₀, Γ)",
			BySets(over))
		allWarm := arg.Have(
			"the full records are those of heat at most K",
			"{q:E | q ∈ F ∧ «new heat»(π(q)) ≤ K} = F",
			BySets(lying, newHot))
		finiteF := arg.Have(
			"so they are finitely many",
			"finite(F)",
			By(allWarm, graded.At(K)))
		bounded := arg.Have(
			"a descriptor's rows are finitely many, at most K, records of R",
			"∀x:C. x ∈ X₀ ⇒ finite(U(x)) ∧ card(U(x)) ≤ K ∧ «rows»(x) ⊆ R",
			By(windowsOf))
		recordRanges := arg.Have(
			"a record has a terminal label at most n, a bit at a terminal, and "+
				"its exponent and its charges within (K + 2)·Z (NewRecordRanges)",
			Statement{
				Binders: "∀r:prod(prod(C, num), num).",
				Hypotheses: []string{
					"r ∈ disk_catalog_records(X₀, Γ)",
				},
				Conclusion: "«new terminal»(r) ≤ n ∧ " +
					"(«new terminal»(r) ≠ 0 ⇒ «new bit»(r) < 2) ∧ " +
					"|e₁(r)| ≤ &((K + 2) * Z) ∧ " +
					"(∀k:num. k < d + 4 ⇒ |c₁(r, k)| ≤ &((K + 2) * Z))",
			},
			By(
				ranged,
				bounded,
				observedLabels,
				shifts,
				oldCharges,
				exponentCharge,
				volumeCharge,
				previousCharge,
				lowCharge,
				newExponent,
				positiveA,
				positiveK,
				buffered,
				At(NewRecordRanges, R, n, t, β, θ, e, c, X0, U, ρ, Γ, e1, c1, a, K, M, w, Z, d)))
		full := arg.TermAs[Fun2[E, Nat, Prod[Prod[B, Nat], Prod[B, Nat]]]]("«full»")
		compatible := arg.Have(
			"full sockets that may be joined lie over sockets of records that may be joined",
			Statement{
				Binders: "∀q g:E. ∀i k:num.",
				Hypotheses: []string{
					"q ∈ F",
					"g ∈ F",
					"i < 4",
					"k < 4",
					"«full»(q, i) = pair_swap(«full»(g, k))",
				},
				Conclusion: "«new socket»(π(q), i) = pair_swap(«new socket»(π(g), k))",
			},
			Derive(func(q *Argument) {
				q.FixAs[E]("q")
				g := q.FixAs[E]("g")
				q.FixAs[Nat]("i")
				k := q.FixAs[Nat]("k")
				joined := q.Assume()
				there := q.TermAs[Prod[B, B]]("«new socket»(π(g), k)")
				label := q.TermAs[Nat]("ℓ(g, k)")
				q.Show(
					"reversing a labelled socket reverses the socket, and labelled sockets agree when their sockets do",
					By(joined, disk_knit.SocketLabelSwap.At(there, label), disk_knit.SocketLabelEq))
				_, _ = g, k
			}))
		projection := arg.Have(
			"the full records lie over the records, with their terminal labels and bits and joined sockets",
			"knit_projection(F, "+
				"    λq:E. «new terminal»(π(q)), "+
				"    λq:E. «new bit»(π(q)), "+
				"    «full», "+
				"    disk_catalog_records(X₀, Γ), "+
				"    «new terminal», "+
				"    «new bit», "+
				"    «new socket», "+
				"    π)",
			Unfold(disk_knit.KnitProjectionDef),
			By(over, compatible))
		arg.Show(
			"the full records are well for the next round",
			SplitConjAll(
				Case(
					"the full records lie over a knit, so form one (FullKnitSound)",
					By(
						recordsKnit,
						over,
						knit_reset.FullKnitSound.At(
							records,
							n,
							arg.TermAs[Fun[knit_catalog.CatalogRecord, Nat]]("«new terminal»"),
							arg.TermAs[Fun2[knit_catalog.CatalogRecord, Nat, Prod[B, B]]]("«new socket»"),
							F,
							π,
							ℓ))),
				Case(
					"they are finitely many",
					By(finiteF)),
				Case(
					"a full record has the ranges of the record it lies over",
					By(lying, recordRanges, newHot)),
				Case(
					"those of heat at most i are counted by the record they lie over",
					By(graded)),
				Case(
					"a configuration of full records has at most 36 records for each record of an old configuration",
					Derive(func(p *Argument) {
						y := p.FixAs[Fun[Nat, Nat]]("y")
						S := p.FixAs[Set[E]]("S")
						configured := p.Assume()
						under := p.TermAs[Set[knit_catalog.CatalogRecord]]("image(π, S)")
						T := p.TermAs[Set[A]]("«back»(image(π, S))")
						projected := p.Have(
							"so S lies one-to-one over a configuration of records (ProjectConfiguration)",
							"injective_on(S, π) ∧ image(π, S) ∈ «new»(y)",
							By(
								recordsKnit,
								finiteF,
								projection,
								configured,
								disk_knit.ProjectConfiguration.At(
									F,
									n,
									p.TermAs[Fun[E, Nat]]("λq:E. «new terminal»(π(q))"),
									p.TermAs[Fun[E, Nat]]("λq:E. «new bit»(π(q))"),
									full,
									records,
									p.TermAs[Fun[knit_catalog.CatalogRecord, Nat]]("«new terminal»"),
									p.TermAs[Fun[knit_catalog.CatalogRecord, Nat]]("«new bit»"),
									p.TermAs[Fun2[knit_catalog.CatalogRecord, Nat, Prod[B, B]]]("«new socket»"),
									π,
									y,
									S)))
						finiteS := p.Have(
							"S is finite, as F is",
							"finite(S)",
							BySets(configured, finiteF, finite_set.FiniteSubset.At(S, F)))
						sameSize := p.Have(
							"so it has as many records as the configuration under it",
							"card(image(π, S)) = card(S)",
							By(projected, finiteS, cardinality.CardImageInj.At(π, S)))
						oldWindows := p.Have(
							"the window of a descriptor is a window of the port map, listing records of R one-to-one",
							Statement{
								Binders:    "∀x:C.",
								Hypotheses: []string{"x ∈ X₀"},
								Conclusion: "port_window(U(x), τ(x), s(x), b(x)) ∧ " +
									"injective_on(U(x), ρ(x)) ∧ " +
									"image(ρ(x), U(x)) ⊆ R",
							},
							By(windowsOf))
						oldInside := p.Have(
							"and is joined off its stubs to reversed sockets",
							Statement{
								Binders:    "∀x:C. ∀d:prod(num, num).",
								Hypotheses: []string{"x ∈ X₀", "d ∈ port_darts(U(x))", "d ∉ port_boundary(s(x), b(x))"},
								Conclusion: "κ(ρ(x, fst(τ(x, d))), snd(τ(x, d))) = pair_swap(κ(ρ(x, fst(d)), snd(d)))",
							},
							By(windowsOf))
						oldUnder := p.Have(
							"the old records under that configuration form an old configuration (CatalogBack)",
							"«back»(image(π, S)) ∈ «old»(y)",
							By(
								knit,
								finiteR,
								finiteX,
								oldWindows,
								oldInside,
								catalog,
								projected,
								knit_catalog.CatalogBack.At(R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, y, under)))
						P, decomposition := p.ObtainAs[Set[C]](
							"which is cut into its parts P in exactly one way",
							"∃P:set(C). ∀G:set(C). "+
								"    G ⊆ X₀ ∧ "+
								"    (∀x z:C. x ∈ G ∧ z ∈ G ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))) ∧ "+
								"    ⋃image(«rows», G) = «back»(image(π, S)) ⇔ "+
								"    G = P",
							By(unique.At(y, T), oldUnder))
						partition := p.Have(
							"the parts are descriptors with disjoint rows that cover it",
							"P ⊆ X₀ ∧ "+
								"(∀x z:C. x ∈ P ∧ z ∈ P ∧ x ≠ z ⇒ disjoint(«rows»(x), «rows»(z))) ∧ "+
								"⋃image(«rows», P) = «back»(image(π, S))",
							By(decomposition.At(P)))
						fibre := p.Have(
							"the configurations of records over it are the expansions of the "+
								"choices of one alternative for every part (CatalogConfigurations)",
							"{V:set(prod(prod(C, num), num)) | V ∈ «new»(y) ∧ «back»(V) = «back»(image(π, S))} = "+
								"image(«expand»(P), «choices»(P))",
							By(
								knit,
								finiteR,
								finiteX,
								oldWindows,
								oldInside,
								catalog,
								oldUnder,
								decomposition,
								knit_catalog.CatalogConfigurations.At(R, n, t, β, κ, X0, U, τ, s, b, ρ, Γ, y, T, P)))
						inFibre := p.Have(
							"the configuration under S lies over the old configuration under it",
							"image(π, S) ∈ {V:set(prod(prod(C, num), num)) | V ∈ «new»(y) ∧ «back»(V) = «back»(image(π, S))}",
							BySets(projected))
						expanded := p.Have(
							"so it is the expansion of a choice",
							"image(π, S) ∈ image(«expand»(P), «choices»(P))",
							By(inFibre, fibre))
						j, chosen := p.ObtainAs[Fun[C, Nat]](
							"call the choice j",
							"∃j:(C → num). j ∈ «choices»(P) ∧ image(π, S) = «expand»(P, j)",
							By(
								expanded,
								set_basic.InImage.At(
									p.TermAs[Fun[Fun[C, Nat], Set[knit_catalog.CatalogRecord]]]("«expand»(P)"),
									p.TermAs[Set[Fun[C, Nat]]]("«choices»(P)"),
									under)))
						finiteP := p.Have(
							"the parts are finitely many",
							"finite(P)",
							By(partition, finiteX, finite_set.FiniteSubset.At(P, X0)))
						partWindows := p.Have(
							"the window of a part is finite and carries its rows one-to-one",
							"∀x:C. x ∈ P ⇒ finite(U(x)) ∧ injective_on(U(x), ρ(x))",
							BySets(partition, windowsOf))
						chosenWindows := p.Have(
							"the chosen window of a part is finite, with at most 36 vertices for each vertex of the part",
							"∀x:C. x ∈ P ⇒ finite(Γ(x).window(j(x))) ∧ card(Γ(x).window(j(x))) ≤ 36 * card(U(x))",
							Derive(func(q *Argument) {
								x := q.FixAs[C]("x")
								inP := q.Assume()
								index := q.TermAs[Nat]("j(x)")
								alternative := q.Have(
									"the chosen alternative of x is one of its alternatives",
									"x ∈ X₀ ∧ j(x) < Γ(x).count",
									BySets(
										partition,
										inP,
										chosen,
										indexed_functions.IndexedFunctionsCoordinate.At(
											P,
											q.TermAs[Fun[C, Nat]]("λx:C. 0"),
											q.TermAs[Fun[C, Set[Nat]]]("λx:C. {i:num | i < Γ(x).count}"),
											x,
											j)))
								q.Show(
									"whose window is finite and has grown at most 36 times",
									By(
										newWindows.At(x, index),
										grown.At(x, index),
										alternative,
										port_map.PortWindowDef,
										port_map.PortMapFinite))
							}))
						oldInR := p.Have(
							"the old configuration holds records of R",
							"«back»(image(π, S)) ⊆ R",
							BySets(oldUnder))
						finiteT := p.Have(
							"so it is finite",
							"finite(«back»(image(π, S)))",
							By(oldInR, finiteR, finite_set.FiniteSubset.At(T, R)))
						ones := p.Have(
							"counting the old records by their parts and the vertices of their windows (PartsSums)",
							"Σ_{a∈«back»(image(π, S))} 1 = Σ_{x∈P} Σ_{u∈U(x)} 1",
							By(finiteP, partition, partWindows, kit_deck.PartsSums.At(U, ρ, T, P)))
						perPart := p.Have(
							"the vertices of a window are as many as it has",
							"Σ_{x∈P} Σ_{u∈U(x)} 1 = Σ_{x∈P} card(U(x))",
							By(
								partWindows,
								nat_sum.SumOfOnes,
								nat_sum.Congruence.At(
									P,
									p.TermAs[Fun[C, Nat]]("λx:C. Σ_{u∈U(x)} 1"),
									p.TermAs[Fun[C, Nat]]("λx:C. card(U(x))"))))
						oldCount := p.Have(
							"so the old records are as many as the vertices of the windows of their parts",
							"card(«back»(image(π, S))) = Σ_{x∈P} card(U(x))",
							By(finiteT, ones, perPart, nat_sum.SumOfOnes.At(T)))
						fewExpanded := p.Have(
							"so the expansion has at most 36 records for each old record (ExpansionSums)",
							"card(«expand»(P, j)) ≤ 36 * card(«back»(image(π, S)))",
							By(finiteP, partition, chosenWindows, chosen, oldCount, kit_deck.ExpansionSums.At(X0, Γ, U, P, j)))
						p.Show(
							"and the old configuration has at most N records",
							ByArith(sameSize, chosen, fewExpanded, sized.At(y, T), oldUnder))
					}))))
	}),
})}
