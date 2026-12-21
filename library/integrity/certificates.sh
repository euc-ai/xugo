#!/bin/sh
# Run from the module root. The audit pin must come from a trusted record run.
set -eu
if [ -n "${XUGO_SOURCE_ONE:-}${XUGO_SOURCE_SCOPE:-}" ]; then
  echo "select certificates with XUGO_REPLAY_ONE or XUGO_REPLAY_SCOPE" >&2
  exit 2
fi
export XUGO_CERT_MODE=${1:-}
export XUGO_CERT_DIR=${XUGO_CERT_DIR:-"$PWD/data/proofcert"}
case "$XUGO_CERT_DIR" in
  /*) ;;
  *) XUGO_CERT_DIR=$PWD/$XUGO_CERT_DIR ;;
esac
case "$XUGO_CERT_MODE" in
  source|record|family-record|family-verify) ;;
  verify) : "${XUGO_CERT_PIN:?set XUGO_CERT_PIN to the digest printed by record}" ;;
  *) echo "usage: sh library/integrity/certificates.sh source|record|verify|family-record|family-verify [-parallel N]" >&2; exit 2 ;;
esac
shift
case "$#:${1:-}" in
  0:) ;;
  2:-parallel) set -- "-test.parallel=$2" ;;
  *) echo "expected [-parallel N]" >&2; exit 2 ;;
esac

# Always link in the same mode. A go test temporary binary can omit
# debug sections and therefore have a different audit identity.
work=$(mktemp -d "${TMPDIR:-/tmp}/xugo-certificates.XXXXXXXX")
work=$(cd "$work" && pwd)
trap 'rm -f "$work/gates.test"; rmdir "$work"' EXIT
go test -c -o "$work/gates.test" ./library/integrity/gates/
cd library/integrity/gates
"$work/gates.test" -test.v -test.timeout=600m -test.run='^TestProofCertificates$' "$@"
