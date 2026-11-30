#!/bin/bash
#
# Audits every domain pack and writes one report per domain.
#
# Usage: audit_domains.sh <output directory>
#
# Runs the loopgt package in ${TRUSTED}, the checking code that CI
# trusts, against the tree in ${LOOPGT_ROOT}. An audit exits with status 1 while
# a target is still open, which is normal; ci/lean/audit_gate.py judges the
# reports.

set -euo pipefail

#######################################
# Audits each domain into <output directory>/<domain>.json.
# Globals:
#   TRUSTED
#   LOOPGT_ROOT
# Arguments:
#   The output directory.
#######################################
main() {
  local out="$1"
  local domains domain status
  mkdir -p "${out}"
  domains="$(cd "${TRUSTED}" && python -m loopgt domains | cut -f1)"
  for domain in ${domains}; do
    status=0
    (cd "${TRUSTED}" && python -m loopgt audit "${domain}") \
      > "${out}/${domain}.json" || status=$?
    echo "audit ${domain}: exit status ${status}"
    if (( status > 1 )); then
      echo "::warning::the audit of ${domain} exited with status ${status}"
    fi
  done
}

main "$@"
