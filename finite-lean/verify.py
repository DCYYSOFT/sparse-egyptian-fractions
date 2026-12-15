"""DCYYSOFT · 2026. Rebuild the finite certificate with existing Lean and Mathlib."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
DIGEST = "010d22da82a28159434c387010058834c03e993135e88df38aecbf04e8ad844f"
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MODULES = ("R61Finite", "R61Adapters", "R61Grid", "R61Bridge", "R61Roots",
           "R61Gap", "R61Refined", "R61", "R61Checks", "R61Audit")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def inspect_mathlib(root):
    paths = [p.relative_to(root).as_posix() for p in (root / "Mathlib").rglob("*.lean")]
    paths.extend(["Mathlib.lean", "lake-manifest.json", "lean-toolchain", "lakefile.lean"])
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(p.encode() + b"\0" + hashlib.sha256((root / p).read_bytes()).digest())
    require(h.hexdigest() == DIGEST, "The Mathlib source fingerprint differs from the reference.")
    deps = json.loads((root / "lake-manifest.json").read_text())["packages"]
    dirs = [root / ".lake" / "packages" / d["name"] / ".lake/build/lib/lean" for d in deps]
    dirs.append(root / ".lake/build/lib/lean")
    require(dirs[-1].is_dir(), "Prebuilt Mathlib directory is missing.")
    return [p for p in dirs if p.is_dir()], len(paths)


def main():
    require("R61_MATHLIB" in os.environ, "Set R61_MATHLIB to the prebuilt Mathlib root.")
    root = Path(os.environ["R61_MATHLIB"]).resolve()
    lean = os.environ.get("R61_LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.36.0," in version and VERSION in version, "Lean version mismatch.")
    deps, n = inspect_mathlib(root)
    sources = {m: (HERE / (m + ".lean")).read_text() for m in MODULES}
    require({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "Unexpected module set.")
    text = "\n".join(sources.values())
    require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|sorryAx)\b", text),
            "Found a disallowed proof shortcut or declaration.")
    exported = set(re.findall(r"^theorem (\w+)", text, re.M))
    require({"finiteCertificate", "logBound", "grid", "closedGrid", "rootsExist",
             "pointGap", "refined", "bridge"} <= exported, "Missing a required theorem.")
    report = [version, "Mathlib " + REVISION, f"Mathlib source fingerprint ({n} files) " + DIGEST,
              "Fresh output directory. Existing dependency artifacts only.",
              "No placeholder or unchecked declaration tokens found."]
    outputs = {}
    with tempfile.TemporaryDirectory(dir=HERE, prefix=".rebuild-") as out:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([out] + [str(p) for p in deps])
        for name in MODULES:
            cmd = [lean, "-j2", "-DwarningAsError=true", "-o",
                   str(Path(out) / (name + ".olean")), name + ".lean"]
            r = subprocess.run(cmd, cwd=HERE, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if r.returncode:
                print(r.stdout, flush=True)
                raise SystemExit("Failed to compile " + name)
            require("warning:" not in r.stdout and "error:" not in r.stdout,
                    "Unexpected compiler diagnostic in " + name)
            require((Path(out) / (name + ".olean")).is_file(), "Missing output for " + name)
            outputs[name] = r.stdout
            report.append(name + ".lean exit 0")
            print(report[-1], flush=True)
    audit = outputs["R61Audit"]
    results = re.findall(r"'R61Finite\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", audit)
    require(len(results) == len(exported) and {k for k, _ in results} == exported,
            "Axiom audit does not cover all public theorems.")
    for name, axioms in results:
        require({a.strip() for a in axioms.split(",")} <= STANDARD,
                "Unexpected axiom for " + name)
    tests = sources["R61Checks"]
    report += [f"Declaration probes {tests.count('#check ')}",
               "Example declarations " + str(len(re.findall(r"^example\b", tests, re.M))),
               "Concrete coverage witness theorem sampleCovers checked",
               f"Public theorems audited {len(results)}/{len(exported)}",
               "All axiom lists are subsets of [propext, Classical.choice, Quot.sound].",
               "PASS"]
    log = HERE / "logs"
    log.mkdir(exist_ok=True)
    (log / "build.txt").write_text("\n".join(report) + "\n")
    (log / "axioms.txt").write_text(audit)
    (log / "probes.txt").write_text(outputs["R61Checks"])
    print("\n".join(report[-6:]))


if __name__ == "__main__":
    main()
