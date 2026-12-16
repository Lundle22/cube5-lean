"""Rebuild the Cube5 proof from the archived Lean sources, using no package dependencies."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
VERSION = "4.19.0"
AUDIT = Path("Audit.lean")
PROHIBITED = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inspect():
    table = ROOT / "SHA256SUMS"
    names = set()
    for line in table.read_text(encoding="utf-8").splitlines():
        expected, rel = line.split("  ", 1)
        path = (ROOT / rel).resolve()
        if not path.is_relative_to(ROOT) or rel in names or digest(path) != expected:
            raise SystemExit(f"Broken manifest entry {rel}")
        names.add(rel)
    sources = {Path("Cube5.lean"), AUDIT}
    sources.update(p.relative_to(ROOT) for p in (ROOT / "Cube5").rglob("*.lean"))
    graph = {}
    for p in sorted(sources):
        if p.as_posix() not in names:
            raise SystemExit(f"Unlisted source {p}")
        links = []
        for n, line in enumerate((ROOT / p).read_text(encoding="utf-8-sig").splitlines(), 1):
            code = re.sub(r'"[^"]*"', "", line.split("--", 1)[0])
            if PROHIBITED.search(code):
                raise SystemExit(f"Review {p} line {n}")
            if code.startswith("import Cube5"):
                links.append(Path(code.split()[1].replace(".", "/") + ".lean"))
        graph[p] = tuple(links)
    needed = set()
    pending = [AUDIT]
    while pending:
        p = pending.pop()
        if p not in needed:
            needed.add(p)
            pending.extend(graph[p])
    if needed != sources:
        raise SystemExit(f"Unexpected source set {needed ^ sources}")
    print(f"Verified {len(names)} hashes and the {len(graph)}-file Lean import graph.", flush=True)
    return graph


def check(options, graph, dest):
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = str(dest)
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise SystemExit("Install Lean 4.19.0 and make lean available on PATH.")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True).strip()
    if "version " + VERSION + "," not in version:
        raise SystemExit("Expected Lean 4.19.0. Found " + version)
    print(version, flush=True)
    (dest / "Cube5").mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    workers = options.workers

    def build(p):
        obj = dest / p.with_suffix(".olean")
        marker = obj.with_suffix(".sha256")
        if p != AUDIT and options.resume and obj.is_file() and marker.is_file():
            if marker.read_text().strip() == digest(obj):
                return
        command = [lean, "-j", str(options.jobs)]
        if p != AUDIT:
            command.extend(["-o", str(obj)])
        subprocess.run([*command, str(p)], cwd=ROOT, env=env, check=True)
        if p != AUDIT and options.resume:
            marker.write_text(digest(obj), encoding="ascii")

    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    pending = []
    running = {}
    launched = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while scheduler.is_active():
            pending.extend(scheduler.get_ready())
            while pending and len(running) < workers:
                p = pending.pop()
                launched += 1
                print(f"[{launched}/{len(graph)}] {p} at {time.monotonic()-start:.1f}s", flush=True)
                running[pool.submit(build, p)] = p
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                scheduler.done(running.pop(future))
    print("PASS. Lean accepted the unconditional result and the axiom audit.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=1, help="Maximum parallel Lean processes.")
    p.add_argument("--jobs", type=int, default=1, help="Threads for each Lean process.")
    p.add_argument("--inspect", action="store_true", help="Check files only. Does not run Lean.")
    p.add_argument("--resume", action="store_true", help="Keep local build products and reuse them after interruption.")
    options = p.parse_args()
    if options.workers < 1 or options.jobs < 1:
        p.error("Choose positive values for both --workers and --jobs.")
    graph = inspect()
    if options.inspect:
        return
    if options.resume:
        check(options, graph, ROOT / ".rebuild" / digest(ROOT / "SHA256SUMS")[:20])
    else:
        with tempfile.TemporaryDirectory(prefix="build-", dir=ROOT) as tmp:
            check(options, graph, Path(tmp))


if __name__ == "__main__":
    main()
