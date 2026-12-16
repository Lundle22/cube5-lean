"""Partition the v1.0.0 import graph. Every module is built exactly once per run."""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import shutil
import subprocess
import time

from proof import verify

PROOF = verify.ROOT
DEST = Path.cwd() / "objects"
EXPORT = Path.cwd() / "outgoing"
GROUPS = ["group" + str(i) for i in range(1, 6)]


def partition(graph, sizes):
    # A file imported transitively by 200 modules or more is shared.
    imports = {}
    users = Counter()
    for path in TopologicalSorter(graph).static_order():
        imports[path] = {path}.union(*(imports[d] for d in graph[path]))
        users.update(imports[path])
    shared = {p for p in graph if users[p] >= 200}
    # Leave the modules that join many branches for the last machine.
    final = {p for p in graph if len(imports[p] - shared) >= 80}
    middle = set(graph) - shared - final
    # Each connected component belongs on just one worker.
    neighbors = {p: set() for p in middle}
    for path in middle:
        for dep in graph[path]:
            if dep in middle:
                neighbors[dep].add(path)
                neighbors[path].add(dep)
    components = []
    remaining = middle.copy()
    for start in sorted(middle):
        if start not in remaining:
            continue
        todo = [start]
        component = set()
        while todo:
            path = todo.pop()
            if path in remaining:
                remaining.remove(path)
                component.add(path)
                todo.extend(neighbors[path])
        size = sum(44000 + sizes[p] for p in component)
        components.append((size, start, component))
    # Save a checkpoint before compiling the larger shared certificates.
    late = {p for p in shared if p.stem.startswith(("Late", "Answers"))}
    second = {p for p in shared if imports[p] & late}
    stages = {"base": shared - second, "shared": second, **{g: set() for g in GROUPS}, "final": final}
    loads = {g: 0 for g in GROUPS}
    for size, _, component in sorted(components, key=lambda x: (-x[0], x[1])):
        group = min(GROUPS, key=loads.get)
        stages[group].update(component)
        loads[group] += size
    if Counter(p for batch in stages.values() for p in batch) != Counter(graph.keys()):
        raise ValueError("Incomplete or overlapping stages")
    if verify.AUDIT not in final or len(graph) != 9603:
        raise ValueError("Expected the complete v1.0.0 graph")
    for name, batch in stages.items():
        available = set(graph) if name == "final" else (batch | shared)
        if name == "base":
            available = batch
        if any(d not in available for p in batch for d in graph[p]):
            raise ValueError(f"Missing dependency for {name}")
        print(name, len(batch), "modules", sum(sizes[p] for p in batch), "source bytes", flush=True)
    return stages


def build_stage(graph, batch, workers, jobs):
    # Use the same compiler arguments and isolated search path as verify.py.
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = str(DEST)
    lean = shutil.which("lean")
    version = subprocess.check_output([lean, "--version"], env=env, text=True)
    if "version " + verify.VERSION + "," not in version:
        raise ValueError(version)
    (DEST / "Cube5").mkdir(exist_ok=True, parents=True)
    start = time.monotonic()

    def compile_one(path):
        obj = DEST / path.with_suffix(".olean")
        if obj.exists():
            raise ValueError(f"Unexpected existing object for {path}")
        subprocess.run([lean, "-j", str(jobs), "-o", str(obj), str(path)],
                       check=True, env=env, cwd=PROOF)

    scheduler = TopologicalSorter({p: [d for d in graph[p] if d in batch] for p in sorted(batch)})
    scheduler.prepare()
    pending = []
    running = {}
    count = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while scheduler.is_active():
            pending.extend(scheduler.get_ready())
            while pending and len(running) < workers:
                p = pending.pop()
                running[pool.submit(compile_one, p)] = p
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                path = running.pop(future)
                count += 1
                print(f"[{count}/{len(batch)}] finished {path} at {time.monotonic()-start:.1f}s", flush=True)
                scheduler.done(path)


def check_inputs(expected):
    objects = {p.with_suffix(".olean") for p in expected}
    markers = {p.with_suffix(".sha256") for p in expected}
    actual = {p.relative_to(DEST) for p in DEST.rglob("*") if p.is_file()}
    if actual != objects | markers:
        raise ValueError(f"Wrong object set. Expected {len(objects)} modules and their checksums")
    for p in sorted(objects):
        obj = DEST / p
        if verify.digest(obj) != obj.with_suffix(".sha256").read_text().strip():
            raise ValueError(f"Corrupt object {p}")
    print("Checked", len(objects), "inputs from earlier jobs in this same run", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["plan", "base", "shared", *GROUPS, "final"])
    parser.add_argument("--workers", default=4, type=int)
    parser.add_argument("--jobs", default=1, type=int)
    args = parser.parse_args()
    graph = verify.inspect()
    stages = partition(graph, {p: (PROOF / p).stat().st_size for p in graph})
    if args.stage == "plan":
        return
    batch = stages[args.stage]
    if args.stage == "final":
        check_inputs(set(graph) - batch)
        # The original verifier checks the input hashes again and always runs Audit.lean.
        args.resume = True
        verify.check(args, graph, DEST)
        return
    prerequisites = {
        "base": set(),
        "shared": stages["base"],
    }
    check_inputs(prerequisites.get(args.stage, stages["base"] | stages["shared"]))
    build_stage(graph, batch, args.workers, args.jobs)
    (EXPORT / "Cube5").mkdir(parents=True, exist_ok=False)
    for p in sorted(batch):
        rel = p.with_suffix(".olean")
        out = EXPORT / rel
        (DEST / rel).rename(out)
        out.with_suffix(".sha256").write_text(verify.digest(out), encoding="ascii")
    print(f"Built {len(batch)} modules from source for {args.stage}. Final audit pending.")


if __name__ == "__main__":
    main()
