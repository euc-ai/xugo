# The -exec wrapper for Integrity. Go builds the test
# binary once and invokes this script in each package's directory.
set -eu
case "$1" in
  */gates.test) ;;
  *) exec "$@" ;;
esac

# A fresh process releases the preceding group's caches. Identity and
# witness order share normalized statements. The two independent parses
# of a headline run without those statements or the source checks' data.
# The complement includes every new test by default.
identity='TestEntryKeyIsOwnKey|TestWitnessOrderCensus|TestLintTwiceBoundPrefixBinderIsReadPositionally'
surface='TestStatementSurfaceAgreement|TestStatementPrintRoundTrip|TestServedStatementSurface'
sources='TestLint.*|TestEntryLint.*|TestClaim.*|TestSetSpellingLint|TestCiteChainCommentCensus|TestKitAdoptionCensus|TestTwinBodyCensus|TestWitnessDecodingCommentCensus'
# Keep successful census output out of the log. The certificate process
# inherits -v so its log accounts for every verified member.
echo 'Integrity: lint and chapter sources'
"$@" -test.v=false -test.run="^($sources)$" -test.skip="^($identity)$"
echo 'Integrity: statement identity and witness order'
"$@" -test.v=false -test.run="^($identity)$"
echo 'Integrity: statement text'
"$@" -test.v=false -test.run="^($surface)$"
echo 'Integrity: remaining gates'
"$@" -test.v=false -test.skip="^(TestSourceCheck|TestReplayCertificates|$sources|$identity|$surface)$"
# Release the other gates' caches before loading the certificate batches.
echo 'Integrity: certificate replay'
exec "$@" -test.run='^TestReplayCertificates$'
