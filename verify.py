"""Run with lake env python3 verify.py [--fresh] after fetching dependencies.

Rebuild the two modules separately. Check printed declarations and axiom lists.
For kernel-level comparison of statements and definitions use Comparator.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(cwd, env, *cmd):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=1800)
    require(proc.returncode == 0, proc.stdout[-6000:])
    return proc.stdout


def verify(work, fresh):
    config = json.loads((ROOT / "comparator.json").read_text())
    names = (ROOT / "roots.txt").read_text().split()
    require(names and len(set(names)) == len(names), "Repeated or empty root list")
    require(config.get("theorem_names") == names and set(config["permitted_axioms"]) == AXIOMS
            and config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
            and not config.get("definition_names"), "Review the comparison scope")
    # Keep only paths of external dependencies from Lake. Exclude project builds.
    deps = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep)
            if p and Path(p).resolve() != ROOT and not Path(p).resolve().is_relative_to(ROOT / ".lake/build")]
    require(deps, "Run this script under lake env")
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_ABORT_ON_PANIC="1")
    env.pop("LEAN_SRC_PATH", None)
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    lean = run(work, env, "lean", "--version").strip()
    print(lean, flush=True)
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + expected + "," in lean, "Use the pinned Lean release")
    # This project uses one fully qualified namespace per block in Challenge.
    # Print the supporting definitions too, including their implicit arguments.
    definitions = []
    for line in (ROOT / "Challenge.lean").read_text().splitlines():
        if line.startswith("namespace "):
            namespace = line.split()[1]
        match = re.match(r"^(?:noncomputable )?(?:def|abbrev|structure) (\w+)\s", line)
        if match:
            definitions.append(namespace + "." + match[1])
    require(definitions and len(set(definitions)) == len(definitions), "Check the definitions")
    listings = {}
    for module in ("Challenge", "Solution"):
        folder = work / module
        folder.mkdir()
        file = module + ".lean"
        shutil.copyfile(ROOT / file, folder / file)
        source = (folder / file).read_text()
        require(source.startswith("module\n"), "Lean module header required")
        if module == "Challenge":
            require(len(source.encode()) <= 102400 and len(source.splitlines()) <= 1000,
                    "Challenge exceeds the size limit")
            require(source.count("  sorry\n") == len(names), "Review statement placeholders")
        else:
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|sorryAx|native_decide|ofReduceBool|"
                                  r"ofReduceNat|implemented_by|trustCompiler)\b", source),
                    "Review the proof source")
        print(module, sha256(source.encode()).hexdigest(), flush=True)
        env["LEAN_PATH"] = os.pathsep.join([str(folder), *deps])
        build = run(folder, env, "lean", "-j2", "-o", module + ".olean", file)
        if build.strip():
            print(build, end="")
        checks = ["import " + module, "set_option pp.all true", "set_option pp.proofs true"]
        checks += ["#check @" + name for name in names]
        checks += ["#print " + name for name in definitions]
        (folder / "Types.lean").write_text("\n".join(checks) + "\n")
        listings[module] = run(folder, env, "lean", "-DwarningAsError=true", "Types.lean")
    require(listings["Challenge"] and listings["Challenge"] == listings["Solution"],
            "Different printed declarations. Review both modules.")
    print(f"Matching printouts for {len(names)} theorem types and {len(definitions)} definitions")
    print("SHA-256", sha256(listings["Solution"].encode()).hexdigest())
    # Only the Solution is on this path.
    commands = ["import Solution"] + ["#print axioms " + n for n in names]
    (folder / "Audit.lean").write_text("\n".join(commands) + "\n")
    output = run(folder, env, "lean", "-DwarningAsError=true", "Audit.lean")
    print(output, end="")
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",
                      output, re.M)
    require(len(rows) == len(names) and set(dict(rows)) == set(names), "Incomplete axiom audit")
    for name, listing in rows:
        require(not listing or set(listing.split(", ")) <= AXIOMS, name + " uses " + listing)
    if fresh:
        print(run(folder, env, "leanchecker", "--fresh", "-v", "Solution"), end="")
    print("Local checks passed. Run Comparator separately.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="Replay Solution and imports via leanchecker")
    with tempfile.TemporaryDirectory() as work:
        verify(Path(work), parser.parse_args().fresh)
