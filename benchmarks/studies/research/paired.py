"""Paired comparisons for measurements that execute the Core compiler or reference machine."""

from argparse import Namespace
import random
import statistics
import subprocess

from benchmarks.studies.core.optimizer.probe import collect, export
from benchmarks.measure import median_interval, orders
from .common import HERE, ROOT
from . import private_names, reference


def summarize(blocks):
    results = {}
    for metric in blocks[0]["before"]:
        ratios = [block["after"][metric] / block["before"][metric] for block in blocks]
        results[metric] = dict(before=statistics.median(b["before"][metric] for b in blocks),
                               after=statistics.median(b["after"][metric] for b in blocks),
                               after_over_before=statistics.median(ratios), interval95=median_interval(ratios))
    return results


def elapsed(exe, arguments, units):
    raw = subprocess.check_output([exe, *map(str, arguments)], text=True)
    duration, *_ = map(int, raw.split())
    return {"ns_per_call": duration / units}


def run(out, args):
    cores = {"before": args.before_core.resolve(), "after": args.core.resolve()}
    workers = {}
    artifacts = {}
    for arm, core in cores.items():
        dest = out / arm
        dest.mkdir(exist_ok=True)
        selected = Namespace(**{**vars(args), "core": core})
        if args.study == "scalar-input-compile":
            # The native compiler is timed in the pairs below. Build the emitted
            # translation units once separately to collect their C and text sizes.
            selected.check_only = True
            selected.samples = 1
            artifacts[arm] = reference.scalar_inputs(dest, selected)
            source = reference.scalar_source(dest, core)
            binary = core / ".lake/build/bin/nativeC"
            tiny = dest / "single-add.vive"
            storage = "import storage\n" if reference.older_core(core) else ""
            tiny.write_text(storage + "proc bump in value:word out?:word ok = out err =\n"
                            "  add out value 1\n  return ok\nend\n")
            def observe(name, binary=binary, core=core, source=source, dest=dest, tiny=tiny):
                if name == "startup":
                    return collect([binary], core, dest / "usage.stdout", True, expected=2)
                if name == "single-add":
                    return collect([binary, *export(tiny, "bump")], core, dest / "bump.c", True)
                return collect([binary, *export(source, name)], core, dest / (name + ".c"), True)
            workers[arm] = observe
            names = ["startup", "single-add", "integer", "float_bits", "counted_prefix"]
        elif args.study == "private-proc-compile":
            checks = all((c / ".lake/build/bin/vive").is_file() for c in cores.values())
            commands = private_names.jobs(dest, core, checks)
            def observe(name, commands=commands, core=core, dest=dest):
                suffix = ".c" if name.endswith("-export") else ".stdout"
                return collect(commands[name], core, dest / (name + suffix), True)
            workers[arm] = observe
            names = list(commands)
        elif args.study == "reference-calls":
            exe = reference.executable(dest, selected, HERE / "Reference.lean")
            source = reference.scalar_source(dest, core)
            def observe(name, exe=exe, source=source):
                return elapsed(exe, [source, name, args.rows], args.rows)
            workers[arm] = observe
            names = ["fresh", "prepared", "prepare-only", "lower-keys"]
        else:
            original = ROOT / "core/bench/resource/fault-stack/timing/ReleaseBench.lean"
            exe = reference.executable(dest, selected, original)
            shapes = {"record": 8, "buffer": 256, "compact": 256, "indexed": 256}
            def observe(name, exe=exe):
                return elapsed(exe, [name, shapes[name], 64], 64)
            workers[arm] = observe
            names = list(shapes)
    rng = random.Random(491)
    observations = {name: [] for name in names}
    for order in orders(list(cores), args.samples, rng):
        shuffled = list(names)
        rng.shuffle(shuffled)
        for name in shuffled:
            block = {"order": list(order)}
            for arm in order:
                block[arm] = workers[arm](name)
            observations[name].append(block)
    return dict(core={k: reference.core_info(v) for k, v in cores.items()}, artifacts=artifacts, blocks=args.samples,
                cases={name: dict(summary=summarize(blocks), samples=blocks) for name, blocks in observations.items()})
