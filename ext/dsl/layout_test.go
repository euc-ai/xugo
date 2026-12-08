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
