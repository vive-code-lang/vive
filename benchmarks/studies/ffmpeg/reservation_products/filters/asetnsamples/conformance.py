"""Replay the original registered graphs and complete FFTools callers, without timing them."""
import argparse
import gzip
import json
import os
from pathlib import Path
import resource
import re
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "original"))
import grade
import timeline

FATE = "https://fate-suite.ffmpeg.org/nellymoser/nellymoser.flv"


def films(directory, film):
    return grade.movies(directory / "ffmpeg", film)


def causal(origin, home, film, original, history, variants, retained, artifacts):
    output, normal, normal_films = {}, None, None
    for suffix in variants:
        witness = json.loads(gzip.decompress((HERE / "fixtures" / ("stock"+suffix+"-graphs.json.gz")).read_bytes()))
        native_films = None
        for name in ("native", "checked"):
            old_role = ("stock" if name == "native" else name) + suffix
            role = name + suffix
            directory = home / ("fixed/"+old_role if retained else role)
            graph = json.loads(json.dumps(grade.graphs(directory / "actor")))
            if graph != witness:
                raise ValueError(f"{origin}/{role} differs from an original causal event history")
            movie = films(directory, film)
            if native_films is None:
                native_films = movie
            elif movie != native_films:
                raise ValueError(f"{origin}/{role} changed a complete PCM stream")
            if original:
                prior = films(original / origin / "fixed" / old_role, film)
                if prior != movie:
                    raise ValueError(f"{origin}/{role} differs from the original complete FFTools caller")
            if normal is None:
                normal, normal_films = graph, movie
            changed = [i for i, (a,b) in enumerate(zip(normal, graph, strict=True)) if a != b]
            changed_films = [k for k in movie if normal_films[k] != movie[k]]
            expected = history["fixed"][old_role]
            sizes = {k:len(v) for k,v in movie.items()}
            if (changed, changed_films, sizes) != (expected["changed"], expected["changed_films"], expected["movie_bytes"]):
                raise ValueError(f"{origin}/{role} differs from the original graph or film intervention")
            output[role] = {"graphs":len(graph), "films":len(movie), "changed_graphs":len(changed),
                            "changed_films":len(changed_films), "pcm_bytes":sum(sizes.values())}
            if name == "native" and artifacts:
                directory = artifacts / origin / "registered" / role
                directory.mkdir(parents=True, exist_ok=True)
                (directory / "graphs.json.gz").write_bytes(gzip.compress(json.dumps(graph).encode(), mtime=0))
                for key, data in movie.items():
                    (directory / (key + ".pcm")).write_bytes(data)
    return output


def timeline_observations(origin, home, film, out, original, history, resource_dir, strict_failure):
    fixed = out / "fixed"
    fixed.mkdir()
    for role, directory in (("stock","native"),("checked","checked")):
        (fixed / role).symlink_to(home / directory, target_is_directory=True)
    resource_dir = resource_dir or Path(subprocess.check_output(["clang-18","-print-resource-dir"], text=True).strip())
    include = Path(subprocess.check_output(["clang-18","-print-resource-dir"], text=True).strip()) / "include"
    timeline.ASAN = ["-resource-dir="+str(resource_dir), "-isystem", str(include),
                     "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    result = out / "timeline"
    timeline.run(home / "issuer", fixed, film, result)
    observed = json.loads((result / "result.json").read_text())
    summary = {}
    for arm, expected in history["timeline"].items():
        rows = observed[arm]["movies"]
        partial = {}
        for key, record in rows.items():
            old = expected[key]
            pcm = (result / arm / (key + ".pcm")).read_bytes()
            before = (original / origin / "timeline" / arm / (key + ".pcm")).read_bytes() if original else None
            if arm.startswith("upstream-") and old["return"] != 0:
                # The original unpatched filter overflows its heap. Record partial output before the fault.
                repaired = (result / "stock-normal" / (key + ".pcm")).read_bytes()
                sanitizer = arm == "upstream-fatal"
                if sanitizer:
                    classes = [re.findall(r"AddressSanitizer: (\S+)", " ".join(x["diagnostic"])) for x in (old,record)]
                    valid = record["return"] == old["return"] and classes[0][:1] == classes[1][:1] == ["heap-buffer-overflow"]
                else:
                    valid = record["return"] < 0 and not record["diagnostic"]
                if not valid or not repaired.startswith(pcm):
                    raise ValueError(f"{origin}/{arm}/{key} changed the original upstream fault or audio prefix")
                partial[key] = {"original_return":old["return"], "observed_return":record["return"],
                                "original_partial_bytes":old["bytes"], "observed_partial_bytes":len(pcm),
                                "matches_archived_return_and_length":(record["return"],len(pcm)) == (old["return"],old["bytes"]),
                                "matches_archived_pcm":before == pcm if before is not None else None}
                if not strict_failure:
                    continue
            if (record["return"], len(pcm), bool(record["diagnostic"])) != (old["return"], old["bytes"], bool(old["diagnostic"])):
                raise ValueError(f"{origin}/{arm}/{key} changed the original outcome")
            if before is not None and pcm != before:
                raise ValueError(f"{origin}/{arm}/{key} differs from the original PCM bytes")
        summary[arm] = {"movies":len(rows), "failed":sum(x["return"] != 0 for x in rows.values()),
                        "diagnosed":sum(bool(x["diagnostic"]) for x in rows.values())}
        if partial:
            summary[arm]["original_upstream_failure_observations"] = partial
    return summary


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE", HERE.parents[5]/".research-cache/ffmpeg"))
    parser.add_argument("--origin", action="append", choices=("git","official"))
    parser.add_argument("--film", type=Path)
    parser.add_argument("--retained", type=Path, help="use the restored historical products as the target")
    parser.add_argument("--reference", type=Path, help="compare whole PCM against the restored original callers")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--timeline", action="store_true", help="rebuild and run the original normal and sanitized FFTools clients")
    parser.add_argument("--cpu", type=int, help="CPU for the complete historical replay, default first allowed CPU")
    parser.add_argument("--observe-upstream-fault", action="store_true", help="inherit the caller CPU set and record every pre-crash prefix and signal")
    parser.add_argument("--strict-failure-output", action="store_true", help="also require the original pre-crash upstream PCM and process signals")
    parser.add_argument("--resource-dir", type=Path, help="Clang 18 resource tree containing the sanitizer runtimes")
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args(argv)
    if args.timeline and args.retained:
        parser.error("--timeline rebuilds the source clients; use --reference to compare the archived PCM")
    if args.cpu is not None or not args.observe_upstream_fault:
        os.sched_setaffinity(0, {args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    cache = args.cache.resolve()
    output = cache / "historical/reservation-products/asetnsamples"
    film = args.film or ((args.retained/"nellymoser.flv") if args.retained else output/"fixtures/nellymoser.flv")
    if not film.is_file():
        film.parent.mkdir(parents=True, exist_ok=True)
        urllib.request.urlretrieve(FATE, film)
    if film.stat().st_size != 100020:
        raise ValueError("the original Nellymoser FATE input has 100020 bytes")
    histories = json.loads((HERE / "history.json").read_text())["origins"]
    variants = ("","-pad","-ready") if args.mutations else ("",)
    report = {"scope":"Functional AVFilter and complete FFTools observations", "film_bytes":film.stat().st_size,
              "compared_original_pcm":bool(args.reference), "cpu_affinity":sorted(os.sched_getaffinity(0)), "origins":{}}
    with tempfile.TemporaryDirectory() as temporary:
        root = (args.artifacts or Path(temporary)).resolve()
        root.mkdir(parents=True, exist_ok=True)
        for origin in args.origin or ("git","official"):
            home = (args.retained or output) / origin
            hist = histories[origin]
            item = {"registered":causal(origin, home, film, args.reference, hist, variants,
                                       bool(args.retained), root if args.artifacts else None)}
            if args.timeline:
                directory = root / origin
                directory.mkdir(exist_ok=True)
                item["timeline"] = timeline_observations(origin, home, film, directory, args.reference, hist, args.resource_dir, args.strict_failure_output or not args.observe_upstream_fault)
            report["origins"][origin] = item
        text = json.dumps(report, indent=2) + "\n"
        (root / "conformance.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
