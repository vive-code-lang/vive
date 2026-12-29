# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise vive guide and its printed commands outside a project."""
import argparse
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOPICS = {"syntax", "ownership", "errors", "concurrency", "std", "migration"}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check(driver, directory, revision):
    def call(*args, status=0):
        proc = subprocess.run([*driver, *args], cwd=directory, capture_output=True)
        require(proc.returncode == status, f"{args} exited {proc.returncode}: {proc.stdout!r} {proc.stderr!r}")
        if status:
            require(not proc.stdout and b"vive guide" in proc.stderr, f"missing usage diagnostic: {proc}")
        return proc.stdout.decode("utf-8")

    version = call("--version").strip()
    require("guide" in call("--help"), "missing guide in command list")
    help_text = call("guide", "--help")
    require(all(name in help_text for name in TOPICS | {"--json"}), help_text)
    for args in (("unknown", "--json"), ("syntax", "errors"), ("--js",), ("--generate", "output"), ("../std",)):
        call("guide", *args, status=2)

    for topic in ("overview", *sorted(TOPICS)):
        args = ["guide"] if topic == "overview" else ["guide", topic]
        text = call(*args)
        raw = call(*args, "--json")
        budget = 5120 if topic == "std" else 2200
        for output in (text, raw):
            size = len(output.encode("utf-8"))
            require(size <= budget, f"{args} used {size} of {budget} bytes")
        page = json.loads(raw)
        require(page["topic"] == topic and set(page["topics"]) == TOPICS, raw)
        require(page["version"] == version and version in text and page["revision"] == revision, raw)
        if revision:
            require(revision in text, text)
        example = page["example"]
        require(page["text"] in text and example["source"] in text, f"{args}: text and JSON disagree")
        require(example["file"] == "demo.vive" and example["file"] in text, raw)
        if topic == "overview":
            require(not any(directory.iterdir()), "guide wrote to the working directory")
        source = directory / "demo.vive"
        source.write_text(example["source"], encoding="utf-8")
        lines = text.splitlines()

        def execute(command):
            name, verb, *operands = shlex.split(command)
            require(name == "vive" and verb in {"check", "signature", "context", "run"}, command)
            require(command in lines, f"not shown in text: {command}")
            return call(verb, *operands)

        require("vive check demo.vive" in example["commands"], raw)
        for command in example["commands"]:
            result = execute(command)
            if command.startswith("vive signature "):
                require(json.loads(result)["signatures"], command)
            elif command.startswith("vive context "):
                require(json.loads(result)["revision"], command)
            elif command.startswith("vive run "):
                require(json.loads(result) == {"status": "ok", "result": 2}, result)

        observed = []
        for run in example["runs"]:
            expected = run["expected"]
            actual = json.loads(execute(run["command"]))
            printed = json.loads(lines[lines.index(run["command"]) + 1])
            require(printed == expected, f"conflicting output for {run['command']}")
            require(actual == expected, f"{run['command']}: expected {expected}, observed {actual}")
            observed.append(actual)
        require(any(row["status"] == "ok" for row in observed), raw)
        if topic in {"overview", "std", "concurrency", "migration"}:
            require({"status": "err", "result": None} in observed, raw)
        if topic == "errors":
            require({"status": "err", "result": None, "error": 2, "edits": {"attempts": 4}} in observed, raw)
        source.unlink()
    print(f"Vive {version}: guide usage, text, JSON, byte budgets and executable examples passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--installed", action="store_true", help="use this Python's installed wheel")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive guide ") as tmp:
        directory = Path(tmp)
        if args.installed:
            python = [sys.executable, "-I"]
            revision = subprocess.check_output([*python, "-c", "from importlib.resources import files; "
                                                "print(files('vive').joinpath('revision').read_text().strip())"],
                                               cwd=directory, text=True).strip()
            require(revision, "missing installed revision")
            check([*python, "-m", "vive"], directory, revision)
        else:
            check([ROOT / "vive"], directory, None)


if __name__ == "__main__":
    main()
