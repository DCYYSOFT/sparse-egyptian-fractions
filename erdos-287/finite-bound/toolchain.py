"""Check the provenance of the locally installed pinned source and build directories."""
from hashlib import sha256
from pathlib import Path
import json, os, subprocess, tarfile

if not __debug__:
    raise RuntimeError("assertions required")
here = Path(__file__).resolve().parent
manifest = json.loads((here/"lake-manifest.json").read_text())
entries = {e["name"]:e["rev"] for e in manifest["packages"]}
rev = entries.pop("mathlib")
assert rev == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
version = subprocess.check_output(["lean","--version"], text=True).strip()
assert "version 4.36.0," in version
print(version)
math = Path(os.environ["MATHLIB_ROOT"]).resolve()
assert (math/"lean-toolchain").read_text().strip() == (here/"lean-toolchain").read_text().strip()
deps = {e["name"]:e["rev"] for e in json.loads((math/"lake-manifest.json").read_text())["packages"]}
assert deps == entries
print("Pinned Mathlib revision",rev)
if (math/".git").exists():
    assert subprocess.check_output(["git","-C",str(math),"rev-parse","HEAD"], text=True).strip()==rev
    print("Git HEAD matched")
else:
    archive = Path(os.environ["MATHLIB_ARCHIVE"])
    digest = sha256(archive.read_bytes()).hexdigest()
    print("Pinned archive SHA256", digest)
    assert digest=="0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f"
    count=0
    with tarfile.open(archive, "r|gz") as z:
        for member in z:
            if not member.isfile():continue
            assert member.name.startswith("mathlib4-"+rev+"/")
            rel=member.name.split("/",1)[1]
            if rel.startswith("Mathlib/") and rel.endswith(".lean") or rel in ("Mathlib.lean","lean-toolchain","lake-manifest.json","lakefile.lean"):
                assert z.extractfile(member).read()==(math/rel).read_bytes(),rel
                count+=1
    assert count>5000
    print("Archive sources and metadata matched", count)
paths = [Path(d).resolve() for d in os.environ["ERDOS287_MATHLIB_PATH"].split(os.pathsep)]
assert len(paths)==len(entries)+2
assert (math/".lake/build/lib/lean").resolve() in paths
expected = {v for v in entries}
expected_roots = {p.parents[3].name for p in paths if "packages" in p.parts}
assert expected_roots==expected
for path in paths:
    assert not (path/"Erdos287").exists(),path
    if not path.is_dir():
        assert path.parents[3].name == "Cli"
        print("Unused Cli output directory absent",path)
    else:
        print("Dependency directory",path)
for name in sorted(entries):
    print("Dependency pin",name,entries[name])
print("Project module directories absent from the dependency path")
