"""Verify the attested preflight, its source binding and scope. Requires recent gh.
Use: python3 verify_evidence.py /path/to/clean/lean/checkout
A separate branch holds the substantive formalization at the exact revision.
"""
import hashlib, json, subprocess, sys
from pathlib import Path
if not __debug__:
    raise SystemExit("Run without -O")
if len(sys.argv)!=2:
    raise SystemExit("Pass the directory of the pinned Lean project.")
ROOT=Path(__file__).resolve().parent
PROJECT=Path(sys.argv[1]).resolve()
COMMIT="408a893d8cb2b8b7f25e4e8f56a60e99d596acd4"
REPO="gabrielareto/queens-lab"
RUN="53208385351"
REF="refs/heads/palomar-odd-queens"
WORKFLOW=".github/workflows/palomar.yml"
PIPELINE="e6254aed82dfc3bace3b4a7109c2c29a1cca56e8"
DIGEST="a60f04ba23364e8d400f0fc52fbf8596098c195dd9c4c25cc192173ccac2e8ef"
URL="https://github.com/"+REPO
E=ROOT/"evidence"
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
for row in (E/"lean-inputs.sha256").read_text().splitlines():
    d,p=row.split('  ',1)
    assert (PROJECT/p).resolve().is_relative_to(PROJECT) and digest(PROJECT/p)==d,p
report=E/"mechanical-report.json"
assert digest(report)==DIGEST
data=json.loads(report.read_bytes())
assert data["source"]["commit"]==COMMIT and data["source"]["repository"]==REPO
assert data["pipeline_commit"]==PIPELINE and data["verification_profile"]["id"]=="palomar-standard-v1"
assert data["workflow_url"]==URL+"/actions/runs/"+RUN
assert data["status"]=="pass" and not data["errors"] and not data["warnings"]
assert data["lean_toolchain"]=="leanprover/lean4:v4.37.1"
assert data["challenge"]["trust_level"]=="high" and not data["challenge"]["untrusted_sources"]
assert data["comparator"]["theorem_names"]==["OddQueens.entry_bound"]
assert data["comparator"]["definition_names"]==[]
assert sorted(data["comparator"]["permitted_axioms"])==["Classical.choice","Quot.sound","propext"]
assert {"con-ron","nanoda"} <= {x["name"] for x in data["kernels"]}
for k,path in {"license":"LICENSE","lakefile":"lakefile.toml","lake_manifest":"lake-manifest.json",
               "solution":"Solution.lean","challenge":"Challenge.lean","comparator":"comparator.json",
               "formalization":"formalization.yaml"}.items():
    assert data[k]["path"]==path and data[k]["sha256"]==digest(PROJECT/path),k
check=subprocess.run(["gh","attestation","verify","mechanical-report.json","--bundle","bundle.json",
        "--repo",REPO,"--source-digest",COMMIT,"--source-ref",REF,"--signer-workflow",REPO+"/"+WORKFLOW,
        "--deny-self-hosted-runners","--format","json"],cwd=E,capture_output=True,text=True)
if check.returncode:
    raise SystemExit("Verification failed. "+check.stderr)
def matches(row):
    s=row["verificationResult"]["statement"]
    return (s["predicateType"]=="https://slsa.dev/provenance/v1"
      and s["subject"]==[{"name":"mechanical-report.json","digest":{"sha256":DIGEST}}]
      and s["predicate"]["runDetails"]["metadata"]["invocationId"]==data["workflow_url"]+"/attempts/1"
      and s["predicate"]["buildDefinition"]["externalParameters"]["workflow"]==
          {"path":WORKFLOW,"ref":REF,"repository":URL})
assert any(map(matches,json.loads(check.stdout)))
print("Verified signed preflight for OddQueens.entry_bound at "+COMMIT)
print("Davies's Proposition 5.1 and the all-sizes conjecture are outside the comparison.")
