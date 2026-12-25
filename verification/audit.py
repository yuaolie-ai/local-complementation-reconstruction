"""Cross-check every theorem name, reported logical dependency and source digest.
This is a log audit, not a theorem prover. Run Lean itself to replay the proof.
Usage: python audit.py [fresh_lean_output.log]
"""
import csv
import hashlib
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
source = (base / "HandProof.lean").read_bytes()
digest = hashlib.sha256(source).hexdigest().upper()
code = source.decode("utf-8")
stored = (base / "HandProof.log").read_text(encoding="utf-8-sig")
if stored.splitlines()[2] != digest or "Exit code 0" not in stored:
    raise ValueError("Source or recorded exit status does not match the supplied log")
report = Path(sys.argv[1]).read_text(encoding="utf-8-sig") if len(sys.argv) > 1 else stored
if re.search(r'\b(?:error|warning):|sorryAx|ofReduceBool', report):
    raise ValueError("Compiler diagnostic or untrusted dependency in report")
if re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|bv_decide|fin_cases)\b|\bdecide\s*\+',code):
    raise ValueError("Unexpected declaration or tactic")
allowed = {"propext", "Classical.choice", "Quot.sound"}
ns, expected, results = [], {}, {}
for pos, line in enumerate(code.splitlines(),1):
    if line.startswith("namespace "):
        ns.append(line[10:].strip())
    if line.startswith("end ") and line[4:].strip() != ns.pop():
        raise ValueError("Unexpected namespace close")
    if line.startswith("/-! ## "):
        part = line[7:-3].strip()
    t = re.search(r"\btheorem\s+(\S+)",line)
    if t:
        name = ".".join(ns+[t[1]])
        if name in expected:
            raise ValueError("Duplicate theorem " + name)
        expected[name]=(part,pos)
printed = re.findall(r"^#print axioms (\S+)",code,re.M)
if ns or printed != list(expected):
    raise ValueError("The theorem list and the requested reports differ")
for line in report.splitlines():
    t = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line.strip())
    if not t:
        continue
    name = re.sub(r"^_private\.HandProof\.\d+\.","",t[1])
    axioms = set(t[2].split(", ")) if t[2] else set()
    if not axioms <= allowed or name in results:
        raise ValueError((name,axioms))
    results[name]=axioms
if set(results) != set(expected) or len(expected)!=782:
    raise ValueError("Missing or unexpected results: "+str(set(results)^set(expected)))
with (base/"Theorems.csv").open("w", encoding="utf-8-sig", newline="") as out:
    w = csv.writer(out)
    w.writerow(["theorem","section","source_line","axioms"])
    for name, (part, line_no) in expected.items():
        w.writerow([name,part,line_no,", ".join(sorted(results[name])) or "none"])
print("SHA256",digest)
print("Named theorems checked:",len(expected))
print("Axioms in whole file:", ", ".join(sorted(set().union(*results.values()))))
for n in ("LC.bound_four","LC.bound_five","LC.Exhibit.eleven","LC.not_bound_six","LC.optimal","LC.prescribed","LC.eleven_threshold"):
    print(n,expected[n][1],", ".join(sorted(results[n])) or "none")

