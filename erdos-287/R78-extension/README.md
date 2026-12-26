# Erdős #287 · R78 extension through row 3290

For every strictly increasing sequence of at least two natural numbers starting above 1 with reciprocal sum exactly 1, some consecutive difference is at least 3 if its largest term satisfies

$$
M\le\left\lfloor 2e\cdot 20049282206614643039^{127}\right\rfloor.
$$

The [inclusive endpoint](up/Step3290.txt) has **2,453 digits**. This proves a finite range only. The [Lean statement](up/Step3290.lean) is `Erdos287.R78.Step3290.frozen_statement`. The [final audit](up/Audit3290.lean) also checks the literal decimal endpoint and digit count. [Axiom output](up/Step3290.log) · [Batch table in Chinese](up/progress.md)

## Coverage and verification

The [original R78 proof](../R78/) ends at row 2248. [Extended.lean](Extended.lean) adds 60 rows, then 22 successive modules in [up](up/) add 982 rows through 3290. Each module imports its predecessor. The 1,042 new rows certify overlapping intervals from the old endpoint, with no search needed for replay. Each row uses a certified base b and threshold t = 2b^127. The excluded interval is t < M ≤ ⌊et⌋. A separate [two-row check](up/Check64.lean) covers the transition from bases below 2^64 to bases above it.

The local verification used Lean 4.36.0, the original pinned Mathlib dependencies and the 98 previously verified R78 v2 objects. Only the extension was newly compiled. Each batch was imported in a separate process. The five final audit results depend only on `propext`, `Classical.choice` and `Quot.sound`. This is an AI-assisted internal verification by DCYYSOFT. See the [original provenance](../R78/PROVENANCE.md).

## Replay

Follow the [R78 setup](../R78/README.md) first. With its dependencies installed, run the following from this directory. Use a fresh output directory for the base build. If you already have that build, reuse its absolute lib path and skip the base build command.

```sh
shasum -a 256 -c SHA256SUMS
(cd ../R78 && python3 -Bu check.py --out ../r78-replay)
export R78_LIB="$PWD/../r78-replay/lib"
sh replay.sh
```

The script builds the new modules in an empty temporary directory and runs each audit. It uses the base project's dependency lookup unless you supply the same upstream-only ERDOS287_MATHLIB_PATH as in the base instructions. The first three axiom lines of [lean.log](lean.log) come from compiling Extended.lean and three more from Audit.lean.

For an optional arithmetic replay with Python 3.10+, a C compiler and GMP, run the commands below. Add the GMP include and library paths if needed. The last command checks the batch joins, decimal floors and stored audit logs. These checks supplement the Lean proof.

```sh
python3 -B check_rows.py
D=$(mktemp -d)
cc -O3 up/checktop.c -lgmp -o "$D/checktop"
python3 -B up/crosscheck.py "$D/checktop" 2309 3290
python3 -B up/inspect.py
```

## 中文说明

本次新增 1,042 行，连续覆盖至第 3290 行，最大分母上界包含等号，约为 1.26437454274602 × 10^2452。原第 2248 行证明包保持不变。复用其已核验对象，续证分批编译并由新进程导入。未证明无界情形。
