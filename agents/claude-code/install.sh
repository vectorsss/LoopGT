#!/bin/bash
#
# Copies the Claude Code project configuration (subagents, hook, settings)
# from agents/claude-code/ into .claude/ at the repository root.
#
# Usage: bash agents/claude-code/install.sh
#
# Run once after cloning, and again whenever agents/claude-code/ changes.

set -euo pipefail

#######################################
# Installs the configuration into .claude/ under the repository root.
# Arguments:
#   None
# Outputs:
#   Writes the list of installed parts to stdout.
#######################################
main() {
  local source_dir
  source_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  readonly source_dir
  local repo_root
  repo_root="$(cd "${source_dir}/../.." && pwd)"
  readonly repo_root

  mkdir -p "${repo_root}/.claude"
  cp -R "${source_dir}/agents" \
    "${source_dir}/hooks" \
    "${source_dir}/settings.json" \
    "${repo_root}/.claude/"
  echo "Installed .claude/agents, .claude/hooks and .claude/settings.json"
}

main "$@"
