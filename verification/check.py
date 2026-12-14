"""Replay the bundled export or build every local Lean module in a fresh directory."""
from __future__ import annotations

import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGETS = """
D2.Matrix.decide3_iff D2.Matrix.bound D2.Compute.visit_run D2.Compute.branch_spec
D2.U_iff D2.Trial_iff D2.rank_halves D2.small_conflict D2.survives_two
D2.Step.correct D2.Step.fewer_full D2.diameter_two
Review.valid_iff_ediam Review.exact_spec Review.join_bound Review.stronger_tree
Review.rechecked_matrix Review.rechecked Review.strict_spec Review.strict_chromatic
PaperCheck.raw PaperCheck.reject_empty PaperCheck.certificate PaperCheck.rows
PaperCheck.trial_sat PaperCheck.decode PaperCheck.small_tests PaperCheck.realize
PaperCheck.checked
""".split()
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bin", type=Path, help="Lean toolchain bin directory, if not on PATH")
    cli.add_argument("--build", action="store_true", help="compile and re-export from source")
    cli.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                     help="Lake packages directory containing built Mathlib and dependencies")
    cli.add_argument("--save", type=Path, help="save the rebuilt, checked export as a .gz file")
    cli.add_argument("--compare", action="store_true", help="run the small matrix test after building")
    cli.add_argument("--kernel-only", action="store_true", help="omit the separate Nanoda check")
    opt = cli.parse_args()
    if (opt.save or opt.compare) and not opt.build:
        cli.error("--save and --compare require --build")
    with TemporaryDirectory(prefix="d2-") as tmp:
        wd = Path(tmp)
        shutil.copyfile(ROOT / "lean-toolchain", wd / "lean-toolchain")
        libs = sorted(opt.packages.resolve().glob("*/.lake/build/lib/lean")) if opt.build else []
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [wd, *libs])))
        env.setdefault("LEAN_NUM_THREADS", "4")

        def run(tool, *args, out=None):
            exe = (opt.bin.resolve() / (tool + (".exe" if os.name == "nt" else ""))
                   if opt.bin else shutil.which(tool))
            require(exe, f"{tool} not found")
            print(">", tool, *args, flush=True)
            p = subprocess.run([str(exe), *args], cwd=wd, env=env,
                               stdout=out or subprocess.PIPE, stderr=subprocess.PIPE)
            msg = ((p.stdout or b"") + p.stderr).decode("utf-8", errors="replace").strip()
            if msg:
                print(msg, flush=True)
            require(p.returncode == 0, f"{tool} failed")
            if tool == "lean":
                require(not any(s in msg for s in ("sorryAx", "trustCompiler", "warning:")),
                        "Unexpected axiom or Lean warning")
            return msg

        require("version 4.36.0," in run("lean", "--version"), "Expected Lean 4.36.0")
        export = wd / "proof.export"
        if opt.build:
            require(libs, "Run lake update and lake exe cache get first")
            compiled = set()

            def compile_module(name):
                if name in compiled:
                    return
                source = name.replace(".", "/") + ".lean"
                path = wd / source
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / source, path)
                for line in path.read_text(encoding="utf-8").splitlines():
                    if line.startswith(("import D2", "import Review")):
                        compile_module(line.split()[1])
                print(sha256(path.read_bytes()).hexdigest(), source)
                run("lean", "-o", source[:-5] + ".olean", source)
                compiled.add(name)

            compile_module("Review")
            with export.open("wb") as f:
                run("leanexport", "Review", "--", *TARGETS, out=f)
        else:
            with gzip.open(HERE / "proof.export.gz", "rb") as src, export.open("wb") as f:
                shutil.copyfileobj(src, f)

        print(sha256(export.read_bytes()).hexdigest(), export.name)
        require("accepts" in run("leanchecker", "--from-export", export.name), "Kernel replay failed")
        if not opt.kernel_only:
            policy = dict(export_file_path=export.name, permitted_axioms=AXIOMS,
                          unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                          num_threads=4, pp_declars=TARGETS, pp_to_stdout=True,
                          pp_options={"proofs": False, "width": 110}, print_success_message=True)
            (wd / "proof.json").write_text(json.dumps(policy), encoding="utf-8")
            result = run("nanoda_bin", "proof.json")
            require("with no errors" in result and all("theorem " + t in result for t in TARGETS),
                    "Nanoda did not confirm all targets")
        if opt.save:
            opt.save.write_bytes(gzip.compress(export.read_bytes(), compresslevel=8, mtime=0))
        if opt.compare:
            for src in ["Examples.lean", "Compare.lean"]:
                shutil.copyfile(ROOT / "tests" / src, wd / src)
                result = run("lean", src)
            rows = [line.strip() for line in result.splitlines() if line.strip().startswith("(")]
            require(rows == ["(1, 1, 0)", "(2, 1, 0)", "(16, 1, 0)", "(512, 4, 0)", "(65536, 25, 0)"],
                    "Matrix comparison failed")
        print("All requested checks passed.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    main()
