package dsl

import (
	"slices"
	"testing"
	"unicode/utf8"
)

// writtenOffsetByDefinition is the offset in text of the token that
// begins at k in norm, read off the definition one offset at a time:
// inside the word that holds k, the shortest prefix whose normal form is
// the word's normal form up to k.
func writtenOffsetByDefinition(text, norm string, k int) (int, bool) {
	written, normal := blankWords(text), blankWords(norm)
	for w := range normal {
		if k < normal[w][0] || normal[w][1] <= k {
			continue
		}
		word, want := text[written[w][0]:written[w][1]], norm[normal[w][0]:k]
		for j := 0; ; {
			if n, _ := NormalizeTextSymbols(word[:j]); n == want {
				return written[w][0] + j, true
			}
			if j == len(word) {
				return 0, false
			}
			_, size := utf8.DecodeRuneInString(word[j:])
			j += size
		}
	}
	return 0, false
}

// TestWrittenOffsetsFollowTheDefinition holds writtenOffsets, which
// reads the offsets of a word from one pass over it, to the definition
// read one offset at a time, on texts that normalization rewrites: a
// subscript, an ASCII operator, a word of several tokens, an
// abbreviation, a word with no rewrite beside one with.
func TestWrittenOffsetsFollowTheDefinition(t *testing.T) {
	texts := []string{
		"x₁ + y₂ = z₁₀",
		"∀x₁:num. f(x₁,y₂)<=g(x₁) ==> p(x₁)",
		"!p /\\ q \\/ r ==> (a<=>b)",
		"f₁(g₂(h₃(x₁,y₁),z₁),w₁)≤n₀",
		"«R₀»(x₁) = «and»(a,b) ∧ a != b",
		"{x₁:A | x₁ ∈ s₁} ⊆ t₁ ∧ ∃!y. y = x₁",
		"Σ_{i∈0 .. n₀} a₁(i)*b₁(i) <= c₁",
		"m₀",
		"(λx₁. x₁+&1)(n₀)>=n₀",
	}
	inWord := 0
	for _, text := range texts {
		norm, _ := NormalizeTextSymbols(text)
		if norm == text {
			t.Errorf("%q is its own normal form — the case tests nothing", text)
			continue
		}
		toks, diag := lex(norm)
		if diag != nil {
			t.Errorf("%q: %s", text, diag.Message)
			continue
		}
		if n := len(toks); n > 0 && toks[n-1].kind == tokEOF {
			toks = toks[:n-1]
		}
		starts := make([]int, len(toks))
		for i, tok := range toks {
			starts[i] = tok.pos
		}
		got, err := writtenOffsets(text, norm, slices.Clone(starts))
		if err != nil {
			t.Errorf("%q: %v", text, err)
			continue
		}
		for i, k := range starts {
			want, found := writtenOffsetByDefinition(text, norm, k)
			if !found {
				t.Errorf("%q: the definition finds no offset for the token at %d of %q", text, k, norm)
				continue
			}
			if got[i] != want {
				t.Errorf("%q: the token at %d of %q begins at %d of the text, by the definition at %d", text, k, norm, got[i], want)
			}
			if i > 0 && got[i] > 0 && !isBlank(text[got[i]-1]) {
				inWord++
			}
		}
	}
	if inWord < 20 {
		t.Errorf("%d tokens begin inside a word — the texts hardly test the pass over a word", inWord)
	}
}

// TestLayoutTokensReadABarWhereItStands holds the kind LayoutTokens gives
// each `|` of a text to the parser's reading of it: a bar is LayoutOpen
// exactly where the parser reads an absolute value from it, each such
// bar has its LayoutClose, and the bars left are the separators of the
// set-builders, as bars spells them in the text's order (o opens, c
// closes, s separates). The texts put a bar after every kind of token
// an expression can begin after and an operand can end in.
func TestLayoutTokensReadABarWhereItStands(t *testing.T) {
	cases := []struct{ text, bars string }{
		{"|x| < e", "oc"},
		{"∀x:real. |x| ≥ &0", "oc"},
		{"|-x| = |x|", "ococ"},
		{"||x| - |y|| ≤ |x - y|", "oococcoc"},
		{"|f(|x|)| * |y| ≤ c", "ooccoc"},
		{"{x:real | x < e}", "s"},
		{"{x:real | |x| < e}", "soc"},
		{"{i:num | i < n ∧ |f(i)| < e}", "soc"},
		{"{i:num | |f(i)| < e ∧ i < n}", "soc"},
		{"{f(x) | x:real | x < e}", "ss"},
		{"{f(x) | x:real, y:real | |x| < |y| ∧ |f(x)| ≤ e}", "ssocococ"},
		{"{|x| | x:real | x < e}", "ocss"},
		{"{|x|:real | x:real | |x| < e}", "ocssoc"},
		{"{S.zero | x:real | |x| < e}", "ssoc"},
		{"{|a|, |b|}", "ococ"},
		{"f(|x|, {y:real | |y| < |x|})", "ocsococ"},
		{"{x:real | p(x)} ∪ {y:real | |y| > e}", "ssoc"},
		{"{x:real | x ∈ {y:real | |y| < e} ∧ |x| < e}", "ssococ"},
		{"|{x:num | x < n}| = n", "osc"},
		{"x ≡ y (mod |m|)", "oc"},
		{"{x:num | x ≡ y (mod |m|)}", "soc"},
		{"Σ_{i<n} |a(i)| ≤ c", "oc"},
		{"|Σ_{i<n} |a(i)| - s| < e", "oocc"},
		{"{n:num | Σ_{i<n} |a(i)| < e}", "soc"},
		{"{n:num | Σ_{i∈{j:num | j < n}} |a(i)| < e}", "ssoc"},
		{"{u:V | ‖|a| • u‖ < e}", "soc"},
		{"|‖u‖ - ‖v‖| ≤ ‖u - v‖", "oc"},
		{"{u:V | ‖u‖ * |a| < e}", "soc"},
		{"x:real ⊢ |x| ≥ &0", "oc"},
	}
	for _, c := range cases {
		if norm, _ := NormalizeTextSymbols(c.text); norm != c.text {
			t.Errorf("%q is not its own normal form %q, and its offsets are not the parser's", c.text, norm)
			continue
		}
		prop, err := parseStmtAST(c.text)
		if err != nil {
			t.Errorf("%q: %v", c.text, err)
			continue
		}
		var notations []int
		walkAST(prop.body, func(n astNode) {
			if outfix, isOutfix := n.(*astOutfix); isOutfix && outfix.open == "|" {
				notations = append(notations, outfix.pos)
			}
		})
		slices.Sort(notations)
		toks, err := LayoutTokens(c.text)
		if err != nil {
			t.Errorf("%q: %v", c.text, err)
			continue
		}
		var opened []int
		bars, open := "", 0
		for _, tok := range toks {
			spelled := c.text[tok.Start:tok.End]
			if spelled == "‖" && tok.Kind != LayoutAtom {
				t.Errorf("%q: the ‖ at %d is of kind %d, no atom", c.text, tok.Start, tok.Kind)
			}
			if spelled != "|" {
				continue
			}
			switch tok.Kind {
			case LayoutOpen:
				bars += "o"
				opened = append(opened, tok.Start)
				open++
			case LayoutClose:
				bars += "c"
				open--
			case LayoutPipe:
				bars += "s"
			default:
				bars += "?"
			}
			if open < 0 {
				t.Errorf("%q: the bar at %d closes no absolute value", c.text, tok.Start)
			}
		}
		if bars != c.bars {
			t.Errorf("%q: the bars are read %s, want %s", c.text, bars, c.bars)
		}
		if open != 0 {
			t.Errorf("%q: %d absolute values are left open", c.text, open)
		}
		if !slices.Equal(opened, notations) {
			t.Errorf("%q: bars open at %v, and the parser reads an absolute value at %v", c.text, opened, notations)
		}
	}
}

// A `-` is the binary minus after an operand, the closing bar of an
// absolute value among them, and the prefix one where an expression
// begins: after an opening bar, a set-builder's separator, and the
// index of a big operator, whose body follows it.
func TestLayoutTokensReadAMinusWhereItStands(t *testing.T) {
	cases := []struct {
		text   string
		binary []bool // of each `-` in the text's order
	}{
		{"|x| - y", []bool{true}},
		{"|-x| - -y", []bool{false, true, false}},
		{"{x:real | -x < e}", []bool{false}},
		{"Σ_{i<n} -a(i) - b", []bool{false, true}},
		{"f(x) - (-y)", []bool{true, false}},
	}
	for _, c := range cases {
		toks, err := LayoutTokens(c.text)
		if err != nil {
			t.Errorf("%q: %v", c.text, err)
			continue
		}
		var binary []bool
		for _, tok := range toks {
			if c.text[tok.Start:tok.End] == "-" {
				binary = append(binary, tok.Kind == LayoutInfix)
			}
		}
		if !slices.Equal(binary, c.binary) {
			t.Errorf("%q: the minus signs are binary at %v, want %v", c.text, binary, c.binary)
		}
	}
}
