"""Run bounded FFmpeg CLI provider and ELF-placement experiments on Linux."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import filecmp
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time
from statistics import median, quantiles
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import registered
from command_fixtures import FIXTURES
from command_products import Product, Products, checked_probe, elf, stock
from benchmarks.measure import host


PROVIDERS = {
    "fifo": [(("fifo",), "external"), (("audio",), "external"), (("fifo", "audio"), "external")],
    "buffer": [(("buffer",), "external"), (("ungated",), "external")],
    "frame-pool": [(parts, linkage) for parts in (("buffer",), ("pool",), ("buffers",), ("frame",), ("buffers", "frame"))
                   for linkage in ("external", "local")],
    "channels": [(("channels",), "external"), (("channels",), "local")],
    "samplefmt": [(("samplefmt",), "external"), (("samplefmt", "fifo", "audio"), "external")],
}
MASKS = {"buffer": ("ungated", (0, 1, 2, 3, 4, 16, 31)), "samplefmt": ("samplefmt", (0, 8, 15))}


def run(argv, *, env=None, capture=True):
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        begin = time.perf_counter_ns()
        child = subprocess.Popen(argv, env=env, stdout=output if capture else subprocess.DEVNULL, stderr=errors)
        _, status, usage = os.wait4(child.pid, 0)
        elapsed = time.perf_counter_ns() - begin
        child.returncode = os.waitstatus_to_exitcode(status)
        errors.seek(0)
        err = errors.read()
        if child.returncode:
            raise RuntimeError(f"{argv} exited {child.returncode}: {err.decode(errors='replace')}")
        output.seek(0)
        return output.read(), err, {"pid": child.pid, "wall_ns": elapsed, "user_ns": round(usage.ru_utime * 1e9),
                                    "system_ns": round(usage.ru_stime * 1e9), "child_cpu_ns": round((usage.ru_utime + usage.ru_stime) * 1e9)}


def complete(product, fixture, *, trace=None, checked_trace=None, capture=True):
    env = os.environ.copy()
    if checked_trace:
        env["VIVE_CHECKED_CALLS"] = str(checked_trace)
    if product.mask is not None:
        env["VIVE_AVUTIL_MASK"] = str(product.mask)
        if product.name.endswith("-empty-gate"):
            env["VIVE_AVUTIL_EMPTY_GATE"] = "1"
        if trace:
            env["VIVE_AVUTIL_TRACE"] = str(trace)
    image, err, sample = run([product.image, *fixture.args, "-progress", "pipe:2", "pipe:1"], env=env, capture=capture)
    fields = dict(line.split("=", 1) for line in err.decode().splitlines())
    if fields["progress"] != "end":
        raise ValueError((product.name, fixture.name, fields))
    return image, {**sample, "output_bytes": int(fields["total_size"]), "output_us": int(fields["out_time_us"])}


def public_counts(path, mask):
    calls = {}
    for line in path.read_text().splitlines():
        name, bit, checked, native = line.split()
        if name == "unref_slots":
            calls[name] = {"empty": int(checked), "present": int(native)}
            continue
        checked, native = int(checked), int(native)
        assert not (checked if int(bit) & mask else native), (name, mask, checked, native)
        if checked + native:
            calls[name] = {"checked": checked, "stock": native, "bit": int(bit)}
    return calls


def select(build, family, jobs):
    images = [build.stock]
    specs = [(issuer, parts, link) for issuer in build.cores for parts, link in PROVIDERS[family]]
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        images.extend(workers.map(lambda item: build.image(*item), specs))
    if family in MASKS:
        group, masks = MASKS[family]
        for issuer in build.cores:
            image = build.image(issuer, (group,), switch=family)
            images.extend(replace(image, name=image.name + f"-mask-{mask}", mask=mask) for mask in masks)
            if family == "buffer":
                images.append(replace(image, name=image.name + "-empty-gate", mask=0))
    if family == "samplefmt":
        images.extend(build.placement())
    return images, specs


def stage_products(builder, specs, scratch):
    jobs = []
    selections = [(builder.stock, [])]
    for issuer, parts, linkage in specs:
        obj = [builder.unit(issuer, part, linkage) for part in parts]
        product = builder.image(issuer, parts, linkage)
        selections.append((product, [o for unit in obj for o in unit[:-1]] + [obj[0][-1]]))
    config = (builder.build / "ffbuild/config.mak").read_text()
    import re
    import shlex
    libraries = shlex.split(re.search(r"^EXTRALIBS-avutil=(.*)$", config, re.M)[1])
    for product, objects in selections:
        folder = scratch / product.name
        folder.mkdir()
        programs = registered.link_clients(SimpleNamespace(package="combined", cc=builder.args.cc), builder.upstream,
                                           builder.build, folder, objects, ["-O2"], libraries)
        jobs.append((product.name, programs))
    return jobs


def measure_stages(products, blocks):
    receipts, samples = {}, []
    for index, (stage, mode) in enumerate(products[0][1]):
        key = stage + "/" + mode
        for block in range(blocks):
            offset = (block + index) % len(products)
            for position, (arm, exes) in enumerate(products[offset:] + products[:offset]):
                output, err, row = run([exes[stage, mode], mode, "32"])
                observed, clock = output.decode().strip().rsplit(" ", 1)
                if err or observed != receipts.setdefault(key, observed):
                    raise ValueError((key, arm, observed, err))
                samples.append({"case": key, "arm": arm, "block": block, "position": position,
                                "stage_ns": int(clock), **row})
    return {"receipts": receipts, "samples": samples, "paired": summarize(samples, "stage_ns")}


def summarize(samples, clock):
    by_case = {}
    for row in samples:
        by_case.setdefault(row["case"], {}).setdefault(row["block"], {})[row["arm"]] = row
    result = []
    for case, blocks in by_case.items():
        for arm in next(iter(blocks.values())):
            values = [group[arm][clock] for group in blocks.values()]
            ratios = [group[arm][clock] / group["stock"][clock] for group in blocks.values() if group["stock"][clock]]
            row = {"case": case, "arm": arm, "blocks": len(values), "clock": clock, "median_ns": median(values),
                   "paired_over_stock": median(ratios) if ratios else None}
            if len(ratios) > 1:
                row["paired_stock_iqr"] = quantiles(ratios, n=4, method="inclusive")[::2]
            before = "before-" + arm.removeprefix("after-")
            if arm.startswith("after-") and before in next(iter(blocks.values())):
                comparison = [group[arm][clock] / group[before][clock] for group in blocks.values() if group[before][clock]]
                if comparison:
                    row["paired_over_before"] = median(comparison)
                if len(comparison) > 1:
                    row["paired_before_iqr"] = quantiles(comparison, n=4, method="inclusive")[::2]
            result.append(row)
    return result


def observe_exports(builder, family, fixtures, scratch):
    selections = {"fifo": [("fifo", "audio")], "buffer": [("buffer",), ("ungated",)],
                  "frame-pool": [("buffers", "frame")], "channels": [("channels",)],
                  "samplefmt": [("samplefmt", "fifo", "audio")]}[family]
    primary = {"fifo": "audio_fifo", "buffer": "buffer", "frame-pool": "frame", "channels": "channels", "samplefmt": "samplefmt"}[family]
    results = {}
    for issuer in builder.cores:
        for groups in selections:
            key = issuer + "-" + "-".join(groups)
            probe = Product(key, checked_probe(builder, issuer, groups))
            rows = {}
            for fixture in fixtures:
                trace = scratch / "checked-exports.tsv"
                payload, _ = complete(probe, fixture, checked_trace=trace)
                original, _ = complete(builder.stock, fixture)
                if payload != original:
                    raise ValueError((key, fixture.name, "instrumented product changed output"))
                counts = {}
                for line in trace.read_text().splitlines():
                    group, symbol, calls = line.split()
                    if int(calls):
                        counts.setdefault(group, {})[symbol] = int(calls)
                rows[fixture.name] = counts
            if not any(primary in r for r in rows.values()):
                raise ValueError((key, "complete commands never entered", primary))
            results[key] = rows
    return results


def qualify_and_time(images, fixtures, scratch, blocks):
    receipts, call_counts, samples = {}, {}, []
    for index, fixture in enumerate(fixtures):
        golden, original = complete(images[0], fixture)
        if fixture.expected is not None and golden != fixture.expected:
            raise ValueError(f"{fixture.name}: stock differs from the independent media oracle")
        receipt = {k: original[k] for k in ("output_bytes", "output_us")}
        assert len(golden) == receipt["output_bytes"] and golden
        receipts[fixture.name] = {**receipt, "oracle": "authored media" if fixture.expected is not None else
                                  "decoded source PCM" if fixture.decoded is not None else "pinned stock resampler output",
                                  "argv": [str(a) for a in fixture.args]}
        for product in images:
            trace = scratch / "public-calls.tsv" if product.mask is not None else None
            image, row = complete(product, fixture, trace=trace)
            if image != golden or any(row[k] != v for k, v in receipt.items()):
                raise ValueError((fixture.name, product.name, "output bytes or ending media time differs"))
            if fixture.decoded is not None:
                decoded = subprocess.run([images[0].image, "-nostdin", "-v", "error", "-threads", "1", "-f", "flac", "-i", "pipe:0",
                                          "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], input=image, capture_output=True, check=True)
                if decoded.stdout != fixture.decoded:
                    raise ValueError((product.name, fixture.name, "decoded samples differ"))
                receipts[fixture.name]["decoded_pcm_bytes"] = len(fixture.decoded)
            if trace:
                counts = public_counts(trace, product.mask)
                if not any(k != "unref_slots" for k in counts):
                    raise ValueError((fixture.name, product.name, "selected public API was never called"))
                call_counts.setdefault(fixture.name, {})[product.name] = counts
        for block in range(blocks):
            offset = (block + index) % len(images)
            for position, product in enumerate(images[offset:] + images[:offset]):
                _, row = complete(product, fixture, capture=False)
                if any(row[k] != v for k, v in receipt.items()):
                    raise ValueError((fixture.name, product.name, "measured output extent or PTS differs"))
                samples.append({"case": fixture.name, "arm": product.name, "block": block, "position": position, **row})
    return {"receipts": receipts, "public_calls": call_counts, "samples": samples,
            "paired_wall": summarize(samples, "wall_ns"), "paired_cpu": summarize(samples, "child_cpu_ns")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=FIXTURES)
    parser.add_argument("--core", type=Path, default=registered.ROOT / "core")
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--revision", help="explicit revision for a portable after-compiler bundle")
    parser.add_argument("--before-revision", help="explicit revision for a portable before-compiler bundle")
    parser.add_argument("--before-tools", type=Path, help="issuer's local_exports.py and header for an unpacked before compiler")
    parser.add_argument("--suite-revision", help="revision identifier for a source bundle outside a Git checkout")
    parser.add_argument("--source", type=Path, help="extracted pinned FFmpeg 8.1.1 source")
    parser.add_argument("--stock-build", type=Path, help="stock FFmpeg static build with ffmpeg_g and the original filters")
    parser.add_argument("--cache", type=Path, default=registered.ROOT / ".research-cache/microbench/avutil")
    parser.add_argument("--blocks", type=int, default=4)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--lake", help="Lake executable when a Core checkout has not built nativeC")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--json", type=Path, help="write the full receipt to a file")
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("these historical FFmpeg command, ELF and child CPU experiments run on Linux")
    if args.family == "samplefmt" and platform.machine() != "x86_64":
        parser.error("the archived five-byte ret/PLT placement controls require x86-64 Linux")
    if args.blocks < 1 or args.jobs < 1:
        parser.error("--blocks and --jobs must be positive")
    args.cache = args.cache.resolve()
    upstream = registered.source(args)
    build = stock(args, upstream)
    cores = {"after": args.core.resolve()}
    if args.before_core:
        cores["before"] = args.before_core.resolve()
    revisions = {}
    for issuer, core in cores.items():
        rev = args.before_revision if issuer == "before" else args.revision
        revisions[issuer] = rev or registered.run(["git", "-C", core, "rev-parse", "HEAD"]).strip()
        if not (core / ".lake/build/bin/nativeC").is_file():
            from benchmarks.build import lake_for
            registered.run([lake_for(core, args.lake), "build", "nativeC"], cwd=core)
    revision = args.suite_revision or registered.run(["git", "-C", registered.ROOT, "rev-parse", "HEAD"]).strip()
    # Different configured stock products have different FFmpeg ABIs and link layouts.
    stock_file = build / "ffmpeg_g"
    target = registered.run([args.cc, "-dumpmachine"]).strip()
    directory = args.cache / ("commands-" + revision) / target / (build.name + "-" + str(stock_file.stat().st_mtime_ns))
    builder = Products(args, upstream, build, directory, cores, revisions)
    images, specs = select(builder, args.family, args.jobs)
    with tempfile.TemporaryDirectory(prefix="vive-avutil-command-") as tmp:
        scratch = Path(tmp)
        fixtures = FIXTURES[args.family](scratch)
        stages = stage_products(builder, specs, scratch) if args.family == "frame-pool" else []
        exports = observe_exports(builder, args.family, fixtures, scratch)
        machine = host(args.cpu)
        result = qualify_and_time(images, fixtures, scratch, args.blocks)
        result["untimed_checked_export_calls"] = exports
        if stages:
            result["public_stages"] = measure_stages(stages, args.blocks)
    if args.family == "samplefmt":
        placement = {p.name: elf(p.image) for p in images if p.mask is None}
        initial = set(placement["stock-ret"]["imports"])
        added = set(placement["stock-plt"]["imports"]) - initial
        if "__stack_chk_fail" not in added:
            raise ValueError("the PLT witness must introduce __stack_chk_fail; rebuild stock with the documented settings")
        plain = next(p for p in images if p.name == "stock-relink")
        identical = filecmp.cmp(builder.stock.image, plain.image, shallow=False)
        if not identical:
            raise ValueError("the plain stock relink changed the executable bytes before adding either placement witness")
        result["plain_stock_relink_identical"] = identical
        result["placement"] = placement
        result["placement_added_imports"] = sorted(added)
    config = next(line.split("=", 1)[1] for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if line.startswith("FFMPEG_CONFIGURATION="))
    result.update(family=args.family, ffmpeg_revision=registered.PIN, suite_revision=revision, core_revisions=revisions,
                  host=machine, stock_configuration=config, registrations=builder.evidence,
                  programs={p.name: {"binary": str(p.image), "mask": p.mask, "executable_bytes": p.image.stat().st_size} for p in images})
    data = json.dumps(result, indent=2) + "\n"
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(data)
        print(f"{args.family}: {len(images)} arms, {len(fixtures)} commands, {len(result['samples'])} timed processes; {args.json}")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
