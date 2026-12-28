package gates

import (
	"flag"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// A rule owns its counters and diagnostics. Its visit can borrow the
// package's trees, source and scopes only until it returns. Its finish
// runs under the rule's own test, including any corpus-wide guards.
type chapterRule struct {
	setup        *testing.T
	visit        func(*chapterPackage)
	finish       func(*testing.T)
	errors, logs []string
}

func (r *chapterRule) Errorf(format string, args ...any) {
	r.errors = append(r.errors, fmt.Sprintf(format, args...))
}

func (r *chapterRule) Logf(format string, args ...any) {
	r.logs = append(r.logs, fmt.Sprintf(format, args...))
}

// perPackage adapts a check with no setup or whole-corpus counters.
func perPackage(check func(*chapterRule, *chapterPackage)) func(*chapterRule) {
	return func(r *chapterRule) { r.visit = func(pkg *chapterPackage) { check(r, pkg) } }
}

var chapterRules = map[string]func(*chapterRule){
	"TestClaimAppliedHeadCensus":           claimAppliedHeadCensus,
	"TestClaimSweepableCensus":             claimSweepableCensus,
	"TestEntryLintInlineBuild":             entryLintInlineBuild,
	"TestEntryLintNameMatchesVar":          entryLintNameMatchesVar,
	"TestKitAdoptionCensus":                kitAdoptionCensus,
	"TestLintAbbreviationIsCompound":       lintAbbreviationIsCompound,
	"TestLintArgumentDepth":                lintArgumentDepth,
	"TestLintBinderClosureNames":           lintBinderClosureNames,
	"TestLintCardsFileHoldsCards":          lintCardsFileHoldsCards,
	"TestLintCaseLabelLength":              perPackage(lintCaseLabelLength),
	"TestLintClaimCiteWitnessArity":        lintClaimCiteWitnessArity,
	"TestLintClaimParse":                   lintClaimParse,
	"TestLintClaimPartsByWidth":            lintClaimPartsByWidth,
	"TestLintClaimTextIsData":              lintClaimTextIsData,
	"TestLintClaimVarScope":                lintClaimVarScope,
	"TestLintFamilyProofs":                 lintFamilyProofs,
	"TestLintMintedTypePhantomInVocabFile": perPackage(lintMintedTypePhantomInVocabFile),
	"TestLintNarrationEconomy":             perPackage(lintNarrationEconomy),
	"TestLintNoAssertStaircase":            perPackage(lintNoAssertStaircase),
	"TestLintNoDiscardedAction":            lintNoDiscardedAction,
	"TestLintNoMachineTypeVarsInText":      perPackage(lintNoMachineTypeVarsInText),
	"TestLintNoPositionalBranchCases":      perPackage(lintNoPositionalBranchCases),
	"TestLintNoPositionalHypIndices":       perPackage(lintNoPositionalHypIndices),
	"TestLintNoProofSideCNFInstall":        perPackage(lintNoProofSideCNFInstall),
	"TestLintNoRawTranscription":           lintNoRawTranscription,
	"TestLintNoSprintfInProofFiles":        perPackage(lintNoSprintfInProofFiles),
	"TestLintNoStructuralTokenInLabel":     perPackage(lintNoStructuralTokenInLabel),
	"TestLintNoTerminalTrivialSimplify":    perPackage(lintNoTerminalTrivialSimplify),
	"TestLintNoTranscriptionMarks":         lintNoTranscriptionMarks,
	"TestLintNoTurnstileInStatementText":   perPackage(lintNoTurnstileInStatementText),
	"TestLintNoUngroundCitePile":           perPackage(lintNoUngroundCitePile),
	"TestLintNoWrapperInActionList":        perPackage(lintNoWrapperInActionList),
	"TestLintOneCiteVerb":                  perPackage(lintOneCiteVerb),
	"TestLintQuotientsUseTheDoor":          perPackage(lintQuotientsUseTheDoor),
	"TestLintReadmeDefinitionTypes":        lintReadmeDefinitionTypes,
	"TestLintSequenceBindersUseSubscripts": lintSequenceBindersUseSubscripts,
	"TestLintStatementInParts":             lintStatementInParts,
	"TestLintTypeLetterPhantomIsGenerated": perPackage(lintTypeLetterPhantomIsGenerated),
	"TestTwinBodyCensus":                   twinBodyCensus,
	"TestWitnessDecodingCommentCensus":     witnessDecodingCommentCensus,
}

// These top-level tests run serially. The first selected test walks
// the packages for the whole batch. Each test consumes its own report
// once, so a repeated test run starts another walk.
var chapterReports = map[string]*chapterRule{}

func checkChapters(t *testing.T) {
	t.Helper()
	name := t.Name()
	if chapterRules[name] == nil {
		t.Fatalf("%s has no chapter rule", name)
	}
	if chapterReports[name] == nil {
		names := chapterBatch(name, flag.Lookup("test.run").Value.String(), flag.Lookup("test.skip").Value.String())
		rules := make([]*chapterRule, len(names))
		for i, n := range names {
			r := &chapterRule{setup: t}
			chapterRules[n](r)
			r.setup = nil
			rules[i] = r
		}
		for pkg := range chapterPackages(t) {
			for _, r := range rules {
				r.visit(pkg)
			}
		}
		for i, n := range names {
			rules[i].visit = nil
			chapterReports[n] = rules[i]
		}
	}
	r := chapterReports[name]
	delete(chapterReports, name)
	for _, msg := range r.logs {
		t.Log(msg)
	}
	for _, msg := range r.errors {
		t.Error(msg)
	}
	if r.finish != nil {
		r.finish(t)
	}
}

// Selection belongs to testing. The flags only let us batch top-level
// names. For a subtest expression, run just the rule testing asked for.
func chapterBatch(name, run, skip string) []string {
	if strings.ContainsAny(run+skip, "/ ") {
		return []string{name}
	}
	include, err := regexp.Compile(run)
	if err != nil {
		return []string{name}
	}
	exclude, err := regexp.Compile(skip)
	if err != nil {
		return []string{name}
	}
	var names []string
	for _, n := range slices.Sorted(maps.Keys(chapterRules)) {
		if n == name || include.MatchString(n) && (skip == "" || !exclude.MatchString(n)) {
			names = append(names, n)
		}
	}
	return names
}
