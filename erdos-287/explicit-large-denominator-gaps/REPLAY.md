# Reproducing the Lean proof

Run these commands in `erdos-287/explicit-large-denominator-gaps` within a checkout of this repository. Keep [the preceding development](../large-denominator-gaps/) in its sibling directory. The proof uses the sources of 244 of its modules. No previously compiled project modules are needed.

The requirements are Elan with Lean 4.36.0, Git, Bash and Python 3.9 or later. Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Fetch Mathlib and its compiled dependencies before running the replay.

```sh
lake exe cache get
bash verify.sh 4
```

The argument limits simultaneous compiler processes. Use 1 for a serial replay. Each compiler runs with two Lean threads. The driver records its log in a new `replay.*` file and creates a separate `check.*` directory for compiled modules and individual compiler logs. It reads the 764 modules in [Explicit](Explicit/), follows their local imports, removes the usual project output from the search path and rejects any external search path already containing either project namespace. It writes all new project object files to the initially empty directory. The process checks that the sources remain unchanged during compilation.

Two separate Lean invocations then check the result.

1. [Verify.lean](Verify.lean) imports only the final module. It independently spells out the dimension, threshold and complete proposition. Its two equalities keep the dimension symbolic during type checking.
2. [audit.lean](audit.lean) asks Lean for the axioms of 748 distinct declarations, including the final theorem.

[check.py](check.py) compares both statements with [statement.txt](statement.txt) after indentation and insertion of the threshold condition. It checks the source hashes, rejects specified proof shortcuts, compares the built modules with the manifest and checks the names and axiom lists in the replay log. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The independent Lean imports are the substantive type and axiom checks. The text comparisons provide a separate check on the specification.

To check the distributed files and the recorded log without another compilation, run

```sh
shasum -a 256 -c SHA256SUMS
python3 check.py verification/rebuild.log
```

The [source manifest](verification/sources.sha256) uses paths relative to this directory for `Explicit/` and relative to the sibling project for `LargeGaps/`. The script resolves both roots. The [index](INDEX.md) lists the new source files by proof stage.
