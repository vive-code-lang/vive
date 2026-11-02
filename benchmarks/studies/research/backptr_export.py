"""Fresh compiler and authoring costs of checked FFmpeg backpointer edits."""

import json
import os
import random
import re
import statistics
import subprocess

from benchmarks.measure import orders
from benchmarks.studies.core.optimizer.probe import collect
from .common import ROOT
from .reference import core_info, older_core

PORT = ROOT / "ports/ffmpeg/avutil/backptr"
SPLIT = ROOT / "core/bench/byte-windows/split-at.vive"
EXPORTS = {
    "compile-av_backptr": ("controls", "av_backptr", "vive_probe"),
    "compile-swap_adjacent": ("controls", "swap_adjacent", "vive_probe"),
    "edit-av_backptr": ("edit", "av_backptr", "vive_edit"),
}
ORIGINAL = "  add to to 1\n"
EDIT = "  add to from back\n"


def procedure(text, name):
    return re.search(rf"^(?:private )?proc {name} .*?^end\n", text, re.MULTILINE | re.DOTALL)[0]


def counts(text, encodings):
    return dict(lines=len(text.splitlines()), bytes=len(text.encode()),
                **{name: len(encoding.encode(text)) for name, encoding in encodings.items()})


def authoring(controls, split, port, encodings):
    saved = json.loads((PORT / "results/authoring.json").read_text())
    adjacent = procedure(split, "swap_adjacent")
    # The historical count included the storage import and excluded surrounding comments.
    source = {
        "legacy-port-control": "import storage\n\n" + procedure(controls, "av_backptr"),
        "legacy-manual-swap": procedure(controls, "swap_adjacent"),
        "application-call-only": adjacent,
        "exchange-and-adjacent": "import storage\n\n" + procedure(split, "exchange") + "\n" + adjacent,
        "named-ordering-api": procedure(split, "swap_after"),
        "selected-port-file": port,
    }
    return dict(source={name: counts(text, encodings) for name, text in source.items()},
                archived_source_without_text={k: v for k, v in saved["source"].items() if k not in source},
                archived_diagnostics=[dict(case=r["case"], arm=r["arm"], exit=r["status"],
                                           text=r["short_diagnostic"],
                                           counts=counts(r["short_diagnostic"], encodings))
                                      for r in saved["commands"]])


def prepare(directory, core, controls, split, port, encodings):
    directory.mkdir(exist_ok=True)
    prefix = "import storage\n\n" if older_core(core) else ""
    edited = controls.replace(ORIGINAL, EDIT, 1)
    if edited == controls:
        raise ValueError("the backpointer control no longer contains its output cursor increment")
    inputs = {"controls": prefix + controls, "edit": prefix + edited, "split-at": prefix + split,
              "misuse": prefix + split.replace("buf[width,width] width ?", "buf[0,width] width ?", 1),
              "backptr": port.replace("../../../../core/std/byte_io.vive", os.path.relpath(core / "std/byte_io.vive", directory))}
    for name, source in inputs.items():
        (directory / f"{name}.vive").write_text(source)
    diagnostics = {}
    for name, source, expected in (("two-blocks", "split-at", 0), ("backptr", "backptr", 0),
                                   ("overlap", "misuse", 1)):
        path = directory / f"{source}.vive"
        result = subprocess.run([core / ".lake/build/bin/vive", "check", path], cwd=core,
                                text=True, capture_output=True)
        if result.returncode != expected:
            raise ValueError(f"{source}: expected check status {expected}, got {result.returncode}\n{result.stderr}")
        diagnostic = result.stderr.replace(str(path), path.name)
        diagnostics[name] = dict(exit=result.returncode, text=diagnostic, counts=counts(diagnostic, encodings))
    return diagnostics


def run(out, args):
    import tiktoken
    from .paired import summarize

    encodings = {name: tiktoken.get_encoding(name) for name in ("o200k_base", "cl100k_base")}
    controls = (PORT / "controls.vive").read_text()
    split = SPLIT.read_text()
    port = (PORT / "backptr.vive").read_text()
    cores = {"after": args.core.resolve()}
    if args.before_core:
        cores = {"before": args.before_core.resolve(), **cores}
    diagnostics = {arm: prepare(out / arm, core, controls, split, port, encodings)
                   for arm, core in cores.items()}

    def export(arm, name, measure):
        directory = out / arm
        stem, procedure_name, symbol = EXPORTS[name]
        target = directory / (name + ".c")
        observation = collect([cores[arm] / ".lake/build/bin/nativeC", "export",
                               directory / f"{stem}.vive", procedure_name, symbol], cores[arm], target, measure)
        return dict(**observation, emitted_c_bytes=target.stat().st_size)

    if not args.check_only:
        for arm in cores:
            for name in EXPORTS:
                export(arm, name, False)
    samples = {name: [] for name in EXPORTS}
    rng = random.Random(491)
    for order in orders(list(cores), args.samples, rng):
        names = list(EXPORTS)
        rng.shuffle(names)
        for name in names:
            samples[name].append(dict(order=order, **{arm: export(arm, name, True) for arm in order}))
    cases = {}
    for name, blocks in samples.items():
        summary = (summarize(blocks) if args.before_core else
                   {metric: statistics.median(b["after"][metric] for b in blocks)
                    for metric in blocks[0]["after"]})
        cases[name] = dict(samples=blocks, summary=summary)
    return dict(core={arm: core_info(core) for arm, core in cores.items()}, blocks=args.samples,
                cases=cases, fresh_diagnostics=diagnostics, tokenizer=tiktoken.__version__,
                authoring=authoring(controls, split, port, encodings),
                edit=dict(original=ORIGINAL.strip(), replacement=EDIT.strip(),
                          scope="The retained edit clock records argv and elapsed time. Its edited source was "
                                "not saved. This one-line replay recomputes the output cursor from the advanced "
                                "input cursor and back distance, preserving the same byte-copy behavior."))
