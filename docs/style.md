# Code style

All code in this repository follows the Google style guides. Comments,
docstrings, identifiers, commit messages and documentation are in English.

| Language | Guide | Enforced by |
|---|---|---|
| Python | [Google Python Style Guide](https://google.github.io/styleguide/pyguide.html) | `yapf`, `pylint` (configured in `pyproject.toml`) |
| Shell | [Google Shell Style Guide](https://google.github.io/styleguide/shellguide.html) | review |
| JavaScript | [Google JavaScript Style Guide](https://google.github.io/styleguide/jsguide.html) | review |
| CSS | [Google HTML/CSS Style Guide](https://google.github.io/styleguide/htmlcssguide.html) | review |
| Markdown | [Google Markdown Style Guide](https://google.github.io/styleguide/docguide/style.html) | review |
| JSON | [Google JSON Style Guide](https://google.github.io/styleguide/jsoncstyleguide.xml), except property names (see below) | review |
| Lean | Mathlib conventions (see below) | review |

## Python

The points that come up most often:

*   80-column lines, 4-space indentation, single quotes for strings.
*   `import x` for packages and modules, `from x import y` only where `y` is
    a module. Exception: names from `typing` and `collections.abc`.
    Imports are sorted by full module path.
*   Every module, public function and class has a docstring. Functions use
    the `Args:`, `Returns:` and `Raises:` sections.
*   Type annotations on every function signature.
*   `module_name`, `function_name`, `ClassName`, `CONSTANT_NAME`,
    `_private_name`.
*   No mutable default arguments, no bare `except:`. Catching `Exception`
    is allowed only at a documented isolation point.
*   Executable modules define `main()` and guard it with
    `if __name__ == '__main__':`.
*   Tests use `unittest`, in `tests/<module>_test.py`.

Before committing:

```bash
yapf --in-place --recursive loopgt ci domains tests \
  agents/claude-code
pylint loopgt ci domains tests agents/claude-code/hooks
python -m unittest discover -s tests -t . -p '*_test.py'
```

CI runs the same commands, with `yapf --diff`, and the exact tool versions
in `ci/lint-requirements.txt`:
`python -m pip install --require-hashes --no-deps -r ci/lint-requirements.txt`.

The verifier core (`loopgt/`) uses the standard library only. A domain
pack may depend on third-party packages for exploration, but its `checkers.py`
should not.

## JSON

Manifests and records use `snake_case` property names, not the guide's
`camelCase`, so that keys match the Python attribute names one to one.
Certificates contain no floating-point numbers: use integers or `"p/q"`
strings.

## Lean

Google publishes no Lean guide, so Lean code follows the [Mathlib
style](https://leanprover-community.github.io/contribute/style.html) and [naming
conventions](https://leanprover-community.github.io/contribute/naming.html):
100-column lines, 2-space indentation, `lowerCamelCase` for theorems and
definitions of terms, `UpperCamelCase` for types and `Prop`-valued structures, a
docstring on every definition. Target statements are named `Stmt_<theoremName>`.

Lean files use the [module
system](https://lean-lang.org/doc/reference/latest/The-Module-System), as
Mathlib does. Every source file under `lean/` has this header:

```lean
module

public import Mathlib
public import LoopGT.Core

/-!
# Title

What the file contains.
-/

@[expose] public section
```

*   `public import` keeps an import visible to the files that import this
    one. `@[expose] public section` makes the declarations public and lets
    other files unfold the definitions, which proofs about a Setup need.
*   A module can import only modules, so a file without the header cannot
    be imported by the rest of the library.
*   The one plain file is the audit's program,
    `loopgt/core/AuditCheck.lean`, which is not part of the library: Lean
    runs it with `lean --run` (`docs/verification.md`).

## Shell

Scripts start with `#!/bin/bash`, use `set -euo pipefail`, 2-space
indentation, `"${quoted}"` expansions, a header comment per file and per
function, and a `main` function called as `main "$@"`. Anything longer than
about 100 lines should be Python instead.
