"""Rebuild a provider in a configured FFmpeg and exercise its public callers."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from time import perf_counter

PORT = Path(__file__).resolve().parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from native_exports import locked
from upstream.packages import find_package
from upstream.provider_callers import active_roots, inspect_callers
from upstream.provider_delivery import declaration, dependencies
from upstream.provider_install import install


def load(path):
    return json.loads(path.read_bytes()) if path.is_file() else {}


def provider(manifest, feature):
    return next((p for p in manifest.get("providers", ()) if p["feature"] == feature), {})


def search_paths(build, flags):
    args = iter(shlex.split(flags))
    return [(build / (word[2:] or next(args))).resolve() for word in args if word.startswith("-L")]


@dataclass
class Installation:
    build: Path
    link: Path
    search: list[Path]
    cc: str
    manifest: dict

    @classmethod
    def configured(cls, build, feature, link=None):
        build = build.resolve()
        lines = (build / "ffbuild/config.mak").read_text().splitlines()
        config = dict(line.split("=", 1) for line in lines if "=" in line)
        source = (build / config["SRC_PATH"]).resolve()
        actual = (build / config["SRC_LINK"]).resolve()
        if source != actual:
            raise ValueError(f"FFmpeg source resolves to {actual}, configured source is {source}")
        paths = search_paths(build, config["LDFLAGS"])
        installed = [p for p in paths if (p / "providers" / feature).is_dir()]
        if link:
            link = link.resolve()
            if link.name == feature and link.parent.name == "providers":
                link = link.parents[1]
            if link not in paths:
                raise ValueError(f"{link} is outside the library search paths configured by {build}")
        else:
            candidates = installed or paths
            if len(candidates) != 1:
                raise ValueError(f"select --link from {', '.join(map(str, candidates))}")
            link, = candidates
        return cls(build, link, paths, config["CC"], load(link / "provider-delivery.json"))

    def work(self, feature):
        return self.link / "provider-work" / feature if (self.link / "providers").is_dir() else self.link

    def export(self, package, native, cc, runtime, jobs):
        args = (native, cc or self.cc, runtime)
        if (self.link / "providers").is_dir():
            result = install([package], PORT, self.link, *args, jobs, incremental=True,
                             delivery=self.manifest.get("delivery", "external"))
            return provider(result, package.feature)
        archive = package.library(self.link, *args)
        return {**declaration(package), "archives": [str(archive)]}

    def stale_callers(self, record):
        """Find objects whose depfile still names an older provider installation."""
        expected = {Path(path).name: Path(path).resolve() for path in record.get("headers", {}).values()}
        stale = {}
        for unit in active_roots(self.build, [record]):
            if not (self.build / (unit + ".o")).exists():
                continue
            if not (self.build / (unit + ".d")).exists():
                stale[unit] = "missing C dependencies"
                continue
            paths = dependencies(self.build, unit)
            for path in paths:
                header = expected.get(path.name)
                if header and header not in paths:
                    stale[unit] = f"includes {path}, expected {header}"
        return stale

    def make(self, record, jobs, targets):
        # FFmpeg records -l names. Make the resolved archive a normal prerequisite
        # of each unstripped program so make propagates edits through the strip step.
        deps = []
        for path in record["archives"]:
            archive = Path(path)
            resolved = next((p / archive.name for p in self.search if (p / archive.name).exists()), None)
            if resolved is None or resolved.resolve() != archive.resolve():
                raise ValueError(f"{archive.name} resolves to {resolved}, rebuilt {archive}")
            deps.append(str(archive))
        folders = {unit.split("/")[0] + "/%" for unit in active_roots(self.build, [record])}
        rules = ("programs := $(filter ffmpeg$(PROGSSUF)$(EXESUF) ffprobe$(PROGSSUF)$(EXESUF),$(PROGS))\n"
                 f"libraries := $(filter {' '.join(sorted(folders))},$(FF_DEP_LIBS))\n"
                 ".PHONY: vive-consumer\nvive-consumer: $(programs) $(libraries)\n")
        if deps:
            rules += "ifneq ($(strip $(programs)),)\n"
            rules += "$(programs:%$(EXESUF)=%_g$(EXESUF)): " + " ".join(deps) + "\nendif\n"
        stale = self.stale_callers(record)
        if stale:
            rules += ".PHONY: vive-refresh\n"
            rules += " ".join(unit + ".o" for unit in stale) + ": vive-refresh\n"
        subprocess.run(["make", f"-j{jobs}", "-f", "Makefile", "-f", "-", "vive-consumer", *targets],
                       input=rules, cwd=self.build, text=True, check=True)
        if stale := self.stale_callers(record):
            raise ValueError(f"stale FFmpeg callers after rebuild: {stale}")


def stamps(files):
    return {path: path.stat().st_mtime_ns for path in files if path.exists()}


def rebuild(installation, package, native, runtime, cc, jobs, targets=()):
    build, work = installation.build, installation.work(package.feature)
    callers = declaration(package)
    units = set(callers["callers"]) | {unit for unit, _, _ in callers["configured"]}
    objects = {unit: build / (unit + ".o") for unit in units}
    before = stamps([*work.glob("*.o"), *objects.values()])
    start = perf_counter()
    record = installation.export(package, native, cc, runtime, jobs)
    archives = record["archives"]
    exported = perf_counter()
    installation.make(record, jobs, targets)
    made = perf_counter()
    local = {}
    imports = inspect_callers(build, [record], exact=False, local_evidence=local, jobs=jobs)
    after = stamps([*work.glob("*.o"), *objects.values()])
    changed = {path for path, time in after.items() if time != before.get(path)}
    interfaces = []
    changed_exports = set()
    for archive in archives:
        sidecar = Path(archive + ".interface.json")
        if sidecar.is_file():
            interfaces.append(str(sidecar))
            for group in load(sidecar)["groups"]:
                for entry in group["exports"]:
                    if any((work / f).with_suffix(".o") in changed for f in entry["files"] if f.endswith(".c")):
                        changed_exports.add(entry["symbol"])
    recompiled = {unit for unit, path in objects.items() if path in changed}
    affected = {unit for unit, symbols in imports.items() if changed_exports.intersection(symbols)}
    return dict(feature=package.feature, build=str(build), link=str(installation.link),
                archives=archives, interfaces=interfaces, imports=imports, embedded=local,
                changed_exports=sorted(changed_exports), affected_callers=sorted(affected | recompiled),
                recompiled_callers=sorted(recompiled),
                seconds=dict(export=exported - start, make=made - exported, inspect=perf_counter() - made))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("feature", help="registered provider name")
    parser.add_argument("--build", type=Path, required=True, help="configured FFmpeg build")
    parser.add_argument("--link", type=Path, help="select a configured library directory if ambiguous")
    parser.add_argument("--stock", type=Path, help="compare a small public operation with this stock build")
    parser.add_argument("--case", type=Path, help="compare a saved input using --stock")
    parser.add_argument("--samples", type=Path, default=os.environ.get("SAMPLES"))
    parser.add_argument("--report", type=Path, help="write caller provenance and stage timings as JSON")
    parser.add_argument("--core", type=Path, default=CORE)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc")
    parser.add_argument("-j", "--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args(argv)
    if args.case and not args.stock:
        parser.error("--case needs --stock")
    args.build = args.build.resolve()
    native = (args.native or args.core / ".lake/build/bin/nativeC").resolve()
    with locked(args.build / "consumer"):
        installation = Installation.configured(args.build, args.feature, args.link)
        previous = provider(installation.manifest, args.feature)
        package = find_package(args.feature, previous.get("module"))
        if args.stock and package.observer is None:
            parser.error(f"{args.feature} has no registered public comparison")
        report = rebuild(installation, package, native, args.core.resolve() / "runtime", args.cc, args.jobs)
        print(f"{package.feature}: {len(report['imports'])} callers, "
              f"{len(report['recompiled_callers'])} recompiled", flush=True)
        status = 0
        if args.stock:
            start = perf_counter()
            stock = args.stock.resolve()
            for name in ("ffmpeg", "ffprobe"):
                program = args.build / name
                reference = stock / name
                if program.exists() and reference.exists() and program.samefile(reference):
                    raise ValueError(f"both builds resolve {name} to {reference.resolve()}")
            if args.case:
                result = package.observer.replay(stock, args.build, args.case.resolve())
                print(json.dumps(result, indent=2))
                report["replay"] = result
                status = int(result["first_difference"] is not None)
            else:
                samples = args.samples.resolve() if args.samples else None
                status = package.observer.focused(stock, args.build, samples)
            report["seconds"]["test"] = perf_counter() - start
            report["test_exit"] = status
        if args.report:
            args.report.write_text(json.dumps(report, indent=2) + "\n")
        return status


if __name__ == "__main__":
    raise SystemExit(main())
