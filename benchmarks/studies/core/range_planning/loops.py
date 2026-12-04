"""Paired optimizer, worker-render and complete-export clocks for the loop cutover."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import time

from benchmarks.measure import median_interval
from benchmarks.studies.core.pass_actor import build


HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Case:
    source: str
    root: str
    instance: str
    adapt_storage: bool = False


CASES = {
    "acyclic": Case("core/tests/integration/checked_optimizer/accesses.vive", "record_field", "record_field"),
    "byte-sum": Case("core/bench/optimizer/byte-loops/loops.vive", "sum_range", "sum_range"),
    "pcm": Case("benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive", "pcm_packet", "pcm_16_ll"),
    "checked-lanes": Case("benchmarks/studies/core/checked_lanes/fixtures/byte/multiview.vive", "combine", "combine", True),
    "sobel": Case("benchmarks/studies/ffmpeg/sobel_frames/rows.vive", "sobel_byte", "sobel_row", True),
    "sobel-fused": Case("benchmarks/studies/ffmpeg/sobel_frames/rows.vive", "sobel_icl", "sobel_row", True),
    "planar": Case("benchmarks/cases/ports/ffmpeg/swscale/video_swscale_planar/band.vive", "planar_band", "planar_direct"),
    "owned-utf8": Case("core/bench/utf8/client.vive", "owned", "byte_vector_from_bytes"),
    "fresh-owner": Case("core/tests/integration/initialization/owners.vive", "filled", "filled"),
    "channel-recurrence": Case("core/tests/integration/channel_recurrences/rows.vive", "rolling_row", "channel_scan"),
    "hash-probe": Case("core/bench/hash-bound/words.vive", "constant_set", "policy_find"),
    "idct": Case("benchmarks/studies/core/range_planning/idct.vive", "idct_export", "jpeg_idct_equation"),
    "deep-nest": Case("", "probe", "probe"),
    "many-loops": Case("", "probe", "probe"),
    "byte-prefixes": Case("", "probe", "probe"),
    "row-dispatch": Case("benchmarks/studies/core/range_planning/row_dispatch.vive", "visit", "visit"),
    "wide-fields": Case("", "probe", "probe"),
    "affine-budget": Case("", "probe", "probe"),
    "irreducible": Case("", "probe", "probe"),
}


def generated(name):
    """Put bounded, observable work in each CFG. Vary topology independently of input magnitude."""
    if name == "affine-budget":
        # Twelve unrolled planes yield 144 same-view store pairs.
        stores = [line for plane in range(12) for line in
                  (f"  add at pixel {512 * plane}", "  bytes.store dst at 0 ?")]
        return "\n".join(["proc probe in dst:mutbytes ok = err =",
                          "  locals r:word c:word pixel:word at:word", "  set r 0",
                          "rows: lt r 8 else done", "  set c 0", "cols: lt c 8 else next",
                          "  mul pixel c 16", "  add pixel pixel r", *stores,
                          "  add c c 1", "  jump cols", "next: add r r 1", "  jump rows",
                          "done: return ok", "end", ""])
    if name == "byte-prefixes":
        # Separate counters split the difference analysis. Each loop queries the same view at entry.
        width = 32
        lines = ["proc probe in src:bytes value?:word ok = value err = value",
                 "  locals byte:word " + " ".join(f"i{i}:word" for i in range(width)),
                 "  bytes.len value src"]
        for i in range(width):
            lines.extend([f"start{i}: set i{i} 0", f"loop{i}: lt i{i} {i+1} else start{i+1}",
                          f"  bytes.load byte src i{i} ?", "  add value value byte",
                          f"  add i{i} i{i} 1", f"  jump loop{i}"])
        return "\n".join([*lines, f"start{width}: return ok", "end", ""])
    if name == "wide-fields":
        fields = 128
        return "\n".join(["proc probe in view:bytes limit:word result?:word ok = result err = result",
                          "  locals i:word byte:word", "  set i 0", "  set result 0",
                          "head: lt i limit -> body done", "body:",
                          *(line for _ in range(fields) for line in ("  bytes.load byte view i ?", "  add result result byte")),
                          "  add i i 1", "  jump head", "done: return ok", "end", ""])
    if name == "irreducible":
        return """proc probe in n:word value?:word ok = value err =
  set value 0
  eq n 0 -> a b
a: add value value 1
  lt value n -> b done
b: add value value 2
  lt value n -> a done
done: return ok
end
"""
    width = 12 if name == "deep-nest" else 24
    lines = ["proc probe in n:word value?:word ok = value err =",
             "  locals " + " ".join(f"i{i}:word" for i in range(width)), "  set value 0"]
    for i in range(width):
        lines.extend([f"enter{i}: set i{i} 0", f"head{i}: lt i{i} n -> body{i} end{i}"])
        if name == "deep-nest" and i + 1 < width:
            lines.append(f"body{i}: jump enter{i+1}")
        else:
            lines.append(f"body{i}: add value value i{i}")
        if name == "many-loops":
            lines.extend([f"  add i{i} i{i} 1", f"  jump head{i}",
                          f"end{i}: jump " + (f"enter{i+1}" if i+1 < width else "done")])
    if name == "deep-nest":
        for i in reversed(range(width)):
            lines.extend([f"inc{i}: add i{i} i{i} 1", f"  jump head{i}",
                          f"end{i}: jump " + (f"inc{i-1}" if i else "done")])
    return "\n".join([*lines, "done: return ok", "end", ""])


def source(repo, folder, name, case):
    if case.source and not case.adapt_storage:
        return repo / case.source
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / (name + ".vive")
    if case.source:
        # The archived checked-lanes runner makes this same source adaptation.
        contents = (repo / case.source).read_text().replace("import storage\n", "")
    else:
        contents = generated(name)
    path.write_text(contents)
    return path


def actor(cache, role, core, module, lake):
    return build(cache / "loops" / role / module, core, package="loop_benchmark",
                 module=module, program=module, source=(HERE / (module + ".lean")).read_text(), lake=lake)


def run_command(argv, cpu, capture=True):
    command = list(argv)
    if cpu is not None:
        command = ["taskset", "-c", str(cpu), *command]
    return subprocess.run(command, stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                          stderr=subprocess.PIPE, text=True)


def result(command, cpu, capture=True):
    proc = run_command(command, cpu, capture)
    if proc.returncode:
        raise RuntimeError(f"{command}: {proc.stderr or proc.stdout}")
    return proc.stdout


def revision(core):
    # A frozen, prebuilt SDK can live outside a Git checkout.
    process = subprocess.run(["git", "-C", core, "rev-parse", "HEAD"], capture_output=True, text=True)
    return process.stdout.strip() if process.returncode == 0 else None


def decisions(cores, original, path, case, cpu):
    reports = {}
    for target in ("c", "rust"):
        reports[target] = {}
        for arm, core in cores.items():
            if arm == "before" and original is not None:
                report = json.loads(result([original, path, case.root, target], cpu))
                if report["status"] == "ok":
                    report["procedures"] = [w for w in report["procedures"]
                                            if case.instance in (w["procedure"], w["source_procedure"])]
                    if not report["procedures"]:
                        report["status"] = "missing-instance"
            else:
                current = run_command([core / ".lake/build/bin/vive", "loops", path, case.root,
                                       "--proc", case.instance, "--target", target, "--json"], cpu)
                try:
                    report = json.loads(current.stdout)
                except json.JSONDecodeError as error:
                    raise RuntimeError(f"Missing {arm} {target} report for {case.instance}: {current.stderr or current.stdout}") from error
            reports[target][arm] = report
    return reports


def compare(args, out):
    if args.list_cases:
        return list(CASES)
    if not args.before_core or not args.core:
        raise ValueError("loops requires --before-core and --core pointing to built Core trees")
    if args.cpu is not None and not hasattr(os, "sched_getaffinity"):
        raise ValueError("CPU pinning is available on Linux")
    cores = {"before": args.before_core.resolve(), "after": args.core.resolve()}
    if args.phase in ("decisions", "all"):
        original = None if (cores["before"] / "Vive/Core/Optimize/Loops/Plan.lean").is_file() else \
            actor(args.cache, "before", cores["before"], "HistoricalLoops", args.lake)
    if args.phase in ("costs", "all", "pass", "compiler", "export-stages"):
        if args.phase != "compiler":
            passes = {arm: actor(args.cache, arm, core, "LoopPass", args.lake) for arm, core in cores.items()}
        if args.phase in ("costs", "all", "pass"):
            stages = actor(args.cache, "after", cores["after"], "LoopStages", args.lake)
    elif args.phase != "decisions":
        raise ValueError("loops supports pass, compiler, export-stages, costs, all and decisions")
    names = args.case or (list(CASES) if args.full or args.all_cases else ["acyclic", "pcm", "deep-nest"])
    if args.prepare_only:
        return {"prepared": True, "phase": args.phase, "cases": names}
    rounds, pairs = (32, 32) if args.full else (8, 8)
    seed = args.seed if args.seed is not None else 20261102
    rng = random.Random(seed)
    rows, cells, reports, counters = [], [], {}, {}
    for name in names:
        case = CASES[name]
        path = source(args.repo.resolve(), out / "inputs", name, case)
        if args.phase in ("decisions", "all"):
            reports[name] = decisions(cores, original, path, case, args.cpu)
        if args.phase == "decisions":
            continue
        phases = ["optimizer", "c-workers"] if args.phase == "pass" else ["complete-c-export"]
        if args.phase in ("costs", "all"):
            phases = ["optimizer", "c-workers", "complete-c-export"]
        if args.phase == "export-stages":
            phases = ["source-load", "loaded-c-export", "source-to-c", "complete-c-export"]
        for phase in phases:
            ratios = []
            orders = [list(cores), list(reversed(cores))] * (pairs // 2)
            rng.shuffle(orders)
            for trial, order in enumerate([list(cores), *orders]):
                values = {}
                for arm in order:
                    if phase == "complete-c-export":
                        command = [cores[arm] / ".lake/build/bin/nativeC", "export", path, case.root, "vive_probe"]
                        start = time.perf_counter_ns()
                        result(command, args.cpu, capture=False)
                        elapsed, witness = time.perf_counter_ns() - start, None
                    else:
                        output = result([passes[arm], path, case.root, phase, str(rounds)], args.cpu)
                        elapsed, witness = map(int, output.split())
                        elapsed /= rounds
                        witness //= rounds
                    values[arm] = elapsed
                    rows.append(dict(case=name, phase=phase, arm=arm, trial=trial, ns=elapsed, witness=witness))
                if trial:
                    ratios.append(values["after"] / values["before"])
            cells.append(dict(case=name, phase=phase, median_ratio=statistics.median(ratios),
                              interval95=median_interval(ratios)))
        if args.phase in ("pass", "costs", "all"):
            for trial in range(pairs + 1):
                output = result([stages, path, case.root, case.instance, str(rounds)], args.cpu)
                profile = json.loads(output)
                observed = profile.pop("stages")
                counters[name] = profile
                for stage in observed:
                    rows.append(dict(case=name, phase=stage["stage"], arm="after", trial=trial,
                                     ns=stage["elapsed_ns"] / rounds, witness=stage["witness"] // rounds))
    revisions = {arm: revision(core) for arm, core in cores.items()}
    return dict(stage="loops", host=platform.platform(), revisions=revisions, seed=seed, cpu=args.cpu,
                rounds=rounds, pairs=pairs, cells=cells, counters=counters, observations=rows, reports=reports)
