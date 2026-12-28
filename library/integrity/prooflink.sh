# Run from the module root. Each invocation owns its source overlay.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/xugo-prooflink.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
overlay="$(cd "$work" && pwd)/overlay.json"

case "${1:-}" in
  check)
    shift
    # Integrity always covers the whole checkout. Ignore authoring
    # selectors and never start a recorder from this command.
    unset XUGO_RECORD_FAMILY XUGO_FAMILY_GC XUGO_PASTE_KEYS XUGO_CERT_MODE XUGO_LINT_SCOPE
    unset XUGO_SURFACE_SWEEP XUGO_CENSUS_OUT XUGO_ROUNDTRIP_OUT XUGO_RECURATE_PROBE XUGO_WITNESS_PROBE_DEP
    unset XUGO_SOURCE_ONE XUGO_SOURCE_SCOPE XUGO_SOURCE_FAMILY
    # The bridge forces arithmetic through the kernel. The recorder
    # verifies actual builds in list and real_int against modified blobs,
    # and records a member of module_homomorphism with its audit armed.
    full=nat_num/peano,nat_num/nat_arith,nat_num/nat_order,datatypes/list,real/real_int,algebra/module/module_homomorphism
    go run ./library/cmd/prooflink -overlay "$overlay" -full "$full"
    go test -count=1 -v -p 1 -timeout 60m "$@" \
      -tags=xugo_declarations -overlay "$overlay" \
      -exec "sh '$PWD/library/integrity/check-groups.sh'" ./library/integrity/...
    ;;
  source-check)
    shift
    if [ -n "${XUGO_REPLAY_ONE:-}${XUGO_REPLAY_SCOPE:-}" ]; then
      echo "select sources with XUGO_SOURCE_ONE or XUGO_SOURCE_SCOPE" >&2
      exit 2
    fi
    if [ -z "${XUGO_REPLAY_HISTORY+x}" ] && mkdir -p "$PWD/data"; then
      export XUGO_REPLAY_HISTORY="$PWD/data/replay-history.json"
    fi
    go run ./library/cmd/prooflink -overlay "$overlay"
    go test -count=1 -v -timeout 600m "$@" -run '^TestSourceCheck$' \
      -tags=xugo_declarations -overlay "$overlay" \
      ./library/integrity/gates/ -args -prooflink="$overlay"
    ;;
  *)
    echo "usage: sh library/integrity/prooflink.sh check|source-check" >&2
    exit 2
    ;;
esac
