"""Check the tracked, Std-only projects against fixed Lean statements in separate builds."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit"
SCOPE = json.loads((AUDIT / "scope.json").read_text())
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
KERNELS = {"Lean default", "Lean paranoid", "nanoda", "lean4lean", "con-ron", "con-leche"}
# Primitives required for direct export, as in the paired queens replay.
PRIMITIVES = ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
              "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
              "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam "
              "Quot Quot.mk Quot.lift Quot.ind").split() + AXIOMS


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as f:
        return sha256(f.read()).hexdigest()


def git(*args):
    return sp.check_output(["git", *args], cwd=ROOT, text=True).strip()


def snapshot():
    require(not git("status", "--porcelain", "--untracked-files=all"), "Use a clean checkout")
    files = [p for p in git("ls-files").splitlines()
             if p.startswith(("audit/", ".github/workflows/")) or
             p.endswith((".lean", "/lean-toolchain", "/lakefile.toml", "/lake-manifest.json",
                         "/formalization.yaml", "/roots.txt", "/verify.py")) or
             "/comparator" in p or p in SCOPE["credit"]]
    require(all((ROOT/p).is_file() and not (ROOT/p).is_symlink() for p in files), "Missing or linked input")
    return {f: digest(ROOT / f) for f in files}


def run(cwd, *cmd, export=None):
    env = dict(os.environ, LEAN_NUM_THREADS="3", LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join([str(cwd/".lake/build/lib/lean"), str(cwd)]))
    env.pop("LEAN_SRC_PATH", None)
    p = sp.run(cmd, cwd=cwd, env=env, text=True, stdin=sp.DEVNULL,
               stdout=export or sp.PIPE, stderr=sp.PIPE, timeout=1200)
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} returned {p.returncode}\n{(p.stdout or '')[-3200:]}\n{p.stderr[-1400:]}")
    if p.stderr.strip():
        print(p.stderr[-1200:], file=sys.stderr)
    return p.stdout or ""


def prepare(group, base, role):
    directory = group["directory"]
    src = ROOT/directory
    out = base/directory/role
    if out.exists():
        return out
    out.mkdir(parents=True)
    require((src/"lean-toolchain").read_text().strip() == SCOPE["pin"], "Review the toolchain")
    shutil.copyfile(src/"lean-toolchain", out/"lean-toolchain")
    for p in src.rglob("*.lean"):
        if ".lake" in p.parts or "Challenge" in p.name:
            continue
        dest = out/p.relative_to(src)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dest)
    if role == "proof" and (src/"lakefile.toml").exists():
        for f in ("lake-manifest.json", "lakefile.toml"):
            shutil.copyfile(src/f, out/f)
        require(not json.loads((out/"lake-manifest.json").read_text())["packages"], "Expected Std only")
        log = run(out, "lake", "build")
        require("warning:" not in log and "error:" not in log, log[-2400:])
    return out


def compile_module(folder, name, question=False):
    stem = Path(*name.split("."))
    obj = stem.with_suffix(".olean")
    if (folder/obj).exists() or (folder/".lake/build/lib/lean"/obj).exists():
        return
    src = stem.with_suffix(".lean")
    for imp in re.findall(r"^import +([\w.]+)\s*$", (folder/src).read_text(), re.M):
        if imp != "Std":
            compile_module(folder, imp)
    flags = [] if question else ["-DwarningAsError=true"]
    run(folder, "lean", *flags, "-o", str(obj), str(src))


def inspect_proofs(folder, module, targets):
    lines = ["import " + module, "set_option format.width 150"]
    for t in targets:
        lines.extend(["#check @" + t, "#print axioms " + t])
    (folder/"InspectRoots.lean").write_text("\n".join(lines)+"\n")
    output = run(folder, "lean", "-DwarningAsError=true", "InspectRoots.lean")
    by_name = {}
    for key, raw in re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$", output, re.M):
        require(key not in by_name, "Repeated axiom line")
        by_name[key] = sorted(raw.split(", ")) if raw else []
        require(set(by_name[key]) <= set(AXIOMS), f"{key} uses {raw}")
    require(set(by_name) == set(targets), "Incomplete axiom audit")
    return by_name, output


def accept(data, config):
    require(data["sandboxed"] is True, "Missing Comparator sandbox")
    r = data["report"]
    require(data["judgement"] == "accepted", "Comparator did not accept the proof")
    require(all(r["config"][k] == v for k, v in config.items()), "Unexpected comparator configuration")
    for k in ("compare_statements", "check_axioms"):
        require(r[k]["judgement"] == "success", "Missing check " + k)
    kernels = {name: v["judgement"] for name, v in r["kernel_reports"].items()}
    require(set(kernels) == KERNELS and set(kernels.values()) == {"success"}, "Missing or failing kernel")
    return kernels


def verify(group, base, full):
    names = group["targets"]
    require(names and len(set(names)) == len(names), "Empty or repeated targets")
    ch, sol = group["challenge"], group["solution"]
    src = ROOT/group["directory"]
    if (src/"roots.txt").exists():
        require((src/"roots.txt").read_text().split() == names, "Check the root list")
    config = dict(challenge_module=ch, solution_module=sol, theorem_names=names, permitted_axioms=AXIOMS)
    if "config" in group:
        require(json.loads((src/group["config"]).read_text()) == config, "Config drift")
    print(f"{sol}: building and auditing {len(names)} targets", flush=True)
    proof = prepare(group, base, "proof")
    compile_module(proof, sol)
    axioms, types = inspect_proofs(proof, sol, names)
    result = dict(group, axioms=axioms, declarations=types, comparator="not requested")
    if not full:
        return result
    questions = prepare(group, base, "questions")
    origin = (src if "config" in group else AUDIT)/(ch+".lean")
    shutil.copyfile(origin, questions/origin.name)
    compile_module(questions, ch, question=True)
    job = base/ch
    job.mkdir()
    shutil.copyfile(src/"lean-toolchain", job/"lean-toolchain")
    (job/"comparator.json").write_text(json.dumps(config))
    hashes = {}
    for directory, module, name in [(questions, ch, "question"), (proof, sol, "proof")]:
        path = job/(name+".ndjson")
        with path.open("wb") as stream:
            run(directory, "leanexport", module, "--", *PRIMITIVES, *names, export=stream)
        require(path.stat().st_size > 0, "Empty Lean export")
        hashes[name] = digest(path)
    print(sol + ": comparing exports and replaying all six kernels", flush=True)
    data = json.loads(run(job, "lake", "comparator", "--config", "comparator.json",
                          "--challenge-from-export", "question.ndjson",
                          "--solution-from-export", "proof.ndjson", "--paranoid", "--json"))
    result.update(kernels=accept(data, config), export_sha256=hashes, comparator=data)
    return result


def main(mode, output):
    require(mode in ("quick", "full"), "Choose quick or full")
    rev = git("rev-parse", "HEAD")
    require(rev == os.getenv("GITHUB_SHA", rev), "Source revision mismatch")
    before = snapshot()
    require(SCOPE["groups"] and all(p in before for p in SCOPE["credit"]), "Check the scope")
    project = ROOT/SCOPE["groups"][0]["directory"]
    prefix = sp.check_output(["lean", "--print-prefix"], cwd=project, text=True).strip()
    os.environ["PATH"] = str(Path(prefix)/"bin") + os.pathsep + os.environ["PATH"]
    version = sp.check_output(["lean", "--version"], cwd=project, text=True).strip()
    require("version 4.37.1," in version and "6be762c4573d467cf3159beda61a8e74cc269a36" in version, version)
    print(version, flush=True)
    with tempfile.TemporaryDirectory() as work:
        groups = [verify(g, Path(work), mode == "full") for g in SCOPE["groups"]]
    require(snapshot() == before and git("rev-parse", "HEAD") == rev, "Inputs changed")
    result = dict(repository=os.getenv("GITHUB_REPOSITORY", SCOPE["repository"]), commit=rev,
                  run_id=os.getenv("GITHUB_RUN_ID"), attempt=os.getenv("GITHUB_RUN_ATTEMPT"),
                  mode=mode, outcome="passed", lean=version, sha256=before, groups=groups,
                  credit=SCOPE["credit"], limits="Trusted project sources. Comparison of prebuilt exports "
                  "does not sandbox their construction. No independent review of mathematical meaning, "
                  "authorship, paper coverage or registration is implied.")
    with open(output, "x", encoding="utf-8") as f:
        json.dump(result, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")
    print("Selected checks passed.", flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
