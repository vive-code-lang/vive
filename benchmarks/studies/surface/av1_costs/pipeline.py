"""Execute the original AV1 cost commands and measure their historical process boundaries."""
from collections import Counter
import json
import os
from pathlib import Path
import runpy
import shutil
import sys

FIXTURE = Path("surface/tests/libraries/borrowed-bytes/av1")
RECEIPT = Path("docs/research/results/borrowed-byte-calls/header-costs.json")
MODES = ("O0", "O2", "Oz")
TIMED_MODES = ("O2", "Oz")
BASELINES = ("cpp", "rust")


class Pipeline:
    def __init__(self, source, work, tools):
        self.source = source
        self.work = work
        self.tools = tools
        self.fixture = source / FIXTURE
        self.provider = source / "ports/ffmpeg/av1_obu/header.vive"
        self.history = json.loads((source / RECEIPT).read_text())
        self.subjects = [row["subject"] for row in self.history["subjects"]]
        self.recorded = {row["label"]: row for row in self.history["commands"]}
        self.measure = runpy.run_path(str(self.fixture / "costs/measurement.py"))["measured"]
        self.commands = []
        (work / "commands").mkdir(parents=True, exist_ok=True)

    def expand(self, value):
        if value == "$VIVE_ROOT/.venv/bin/python":
            return sys.executable
        if value == "clang-18":
            return self.tools["clang"]
        return value.replace("$VIVE_ROOT", str(self.source)).replace("$RUNS", str(self.work))

    def call(self, label, argv, cwd=None):
        argv = list(map(str, argv))
        dest = self.work / "commands" / f"{len(self.commands):03d}-{label}"
        stats, stdout, stderr = self.measure(argv, dest, cwd=cwd or self.source)
        if stats["exit_code"] or stats.get("outcome"):
            raise RuntimeError(f"{label} failed: {stats}\n{stderr}{stdout}")
        if sys.platform == "darwin":
            stats["max_rss_kib"] //= 1024
        self.commands.append({"label": label, "argv": argv, **stats})
        return stdout

    def recorded_call(self, label):
        old = self.recorded[label]
        return self.call(label, [self.expand(arg) for arg in old["argv"]], self.expand(old["cwd"]))

    def check(self, label):
        actual = self.recorded_call(label)
        expected = self.history["stdout_pool"][self.recorded[label]["stdout_receipt"]]
        if actual != expected:
            raise ValueError(f"{label} differed from the original complete output: {actual!r}")

    def hand_core(self, directory, provider):
        lines = (self.fixture / "costs/control.vive").read_text().splitlines()
        lines[0] = "import " + os.path.relpath(provider, directory)
        (directory / "program.vive").write_text("\n".join(lines) + "\n")

    def emit(self, subject, label, provider):
        directory = self.work / label
        directory.mkdir()
        if subject == "core":
            self.hand_core(directory, provider)
        else:
            result = json.loads(self.recorded_call(label + "-emit"))
            if result["normal_admission"] or result["api"]["profile"] != "scalar-0-internal-byte-views":
                raise ValueError(f"{label} did not use the original internal byte-view frontend")
        self.recorded_call(label + "-admit")
        generated = self.recorded_call(label + "-export")
        (directory / "generated.c").write_text(generated)
        return directory

    def compiler_trial(self, trial):
        subject = trial["subject"]
        label = f"compile-{trial['iteration']}-{subject}"
        directory = self.work / label
        directory.mkdir()
        if subject == "core":
            self.hand_core(directory, self.provider)
        start = len(self.commands)
        for command in trial["commands"]:
            output = self.recorded_call(command)
            if command.endswith("-query"):
                (directory / "interface.json").write_text(output)
            elif command.endswith("-export"):
                (directory / "generated.c").write_text(output)
        stages = self.commands[start:]
        return {"subject": subject, "iteration": trial["iteration"],
                "commands": [row["label"] for row in stages],
                "elapsed_seconds": sum(row["elapsed_seconds"] for row in stages),
                "user_seconds": sum(row["user_seconds"] for row in stages),
                "system_seconds": sum(row["system_seconds"] for row in stages),
                "launcher_peak_rss_kib": max(row["max_rss_kib"] for row in stages),
                "emitted_c_bytes": (directory / "generated.c").stat().st_size,
                "object_bytes": (directory / "result.o").stat().st_size,
                "linked_bytes": (directory / "result.so").stat().st_size}

    def original_products(self, subject):
        directory = self.emit(subject, subject, self.provider)
        self.emit(subject, "guard-" + subject, self.fixture / "costs/domain-provider.vive")
        sizes = []
        for mode in MODES:
            prefix = subject + "-" + mode
            self.recorded_call(prefix + "-object")
            for observer in ("headers", "aliases"):
                self.recorded_call(prefix + "-" + observer + "-link")
                self.check(prefix + "-" + observer)
            self.recorded_call(prefix + "-guard-build")
            self.check(prefix + "-guards")
            self.recorded_call(prefix + "-shared")
            linked = directory / (mode + "-headers")
            stripped = directory / (mode + "-stripped")
            shutil.copy(linked, stripped)
            sections = {}
            if sys.platform == "darwin":
                self.call(prefix + "-strip", ["strip", "-x", stripped])
            else:
                self.recorded_call(prefix + "-strip")
                sizes_table = self.recorded_call(prefix + "-size").splitlines()[1:]
                sections = dict(zip(("object", "shared", "executable", "stripped"),
                                    (dict(zip(("text", "data", "bss"), map(int, line.split()[:3]), strict=True))
                                     for line in sizes_table), strict=True))
            sizes.append({"subject": subject, "mode": mode,
                          "object_bytes": (directory / (mode + ".o")).stat().st_size,
                          "shared_bytes": (directory / (mode + ".so")).stat().st_size,
                          "executable_bytes": linked.stat().st_size, "stripped_executable_bytes": stripped.stat().st_size,
                          "format": "Mach-O" if sys.platform == "darwin" else "ELF", "sections": sections})
            if mode in TIMED_MODES:
                self.recorded_call(prefix + "-bench-link")
        return sizes

    def baseline_products(self, subject, controls):
        directory = self.work / subject
        directory.mkdir()
        for mode in TIMED_MODES:
            prefix = subject + "-" + mode
            obj = directory / (mode + ".o")
            if subject == "cpp":
                argv = [self.tools["cxx"], "-std=c++17", "-" + mode, "-fPIC", "-c", controls / "av1_header.cpp"]
            else:
                argv = [self.tools["rustc"], "--edition=2021", "--crate-type=lib", "--emit=obj",
                        "-Copt-level=" + {"O2": "2", "Oz": "z"}[mode], "-Cpanic=abort", controls / "av1_header.rs"]
            self.call(prefix + "-object", [*argv, "-o", obj])
            for name, source in (("aliases", self.fixture / "aliases.c"), ("bench", self.fixture / "costs/bench.c")):
                binary = directory / (mode + "-" + name)
                self.call(prefix + "-" + name + "-link", [self.tools["clang"], "-std=c11", "-" + mode,
                                                          obj, source, "-o", binary])
                if name == "aliases":
                    expected = self.history["stdout_pool"][self.recorded["core-" + mode + "-aliases"]["stdout_receipt"]]
                    if self.call(prefix + "-aliases", [binary]) != expected:
                        raise ValueError(f"{prefix} failed the original alias and refusal controls")
            result = json.loads(self.call(prefix + "-headers", [directory / (mode + "-bench"),
                                                                self.fixture / "headers.bin", "1"]))
            if result["cases"] != 4381 or result["calls"] != 4381:
                raise ValueError(f"{prefix} did not validate all original headers")

    def prepare(self, controls):
        (self.work / "interface.json").write_text(self.recorded_call("declarations"))
        (self.work / "guard-interface.json").write_text(self.recorded_call("guard-declarations"))
        footprints = [row for subject in self.subjects for row in self.original_products(subject)]
        for subject in BASELINES:
            self.baseline_products(subject, controls)
        c_sizes = {s: (self.work / s / "generated.c").stat().st_size for s in self.subjects}
        expected = {row["subject"]: row["c_bytes"] for row in self.history["subjects"]}
        if c_sizes != expected:
            raise ValueError(f"The source-built seven C units differ in extent: {c_sizes} vs {expected}")
        return {"emitted_c_bytes": c_sizes, "footprints": footprints,
                "qualified": {"native_header_rows": 7 * 3 * 4381, "alias_controls": 7 * 3 * 7,
                              "domain_controls": 7 * 3 * 6, "baseline_header_rows": 2 * 2 * 4381,
                              "baseline_alias_controls": 2 * 2 * 7}, "commands": self.commands}

    def historical_grade(self):
        counts = Counter((row["subject"], row["mode"]) for row in self.history["runtime"])
        for subject in self.subjects:
            for mode in TIMED_MODES:
                if counts[subject, mode] != 9:
                    raise ValueError(f"Incomplete original runtime cohort: {subject} {mode}")
        for trial in self.history["compiler_runs"]:
            commands = [self.recorded[label] for label in trial["commands"]]
            if trial["elapsed_seconds"] != sum(row["elapsed_seconds"] for row in commands):
                raise ValueError(f"Original compiler sum disagrees: {trial['subject']}")
        return {"runtime_rows": len(self.history["runtime"]), "calls_per_row": 4381000,
                "compiler_rows": len(self.history["compiler_runs"]), "footprints": len(self.history["artifacts"]),
                "summary": self.history["summary"]}
