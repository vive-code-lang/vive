"""Replay the current Mac refusal assertions against the saved FFmpeg run, without launching media."""
import argparse
import json
from pathlib import Path
from runpy import run_path
import sys
import tarfile
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
CAPTURES = "m5-runtime/captures"
PROFILES = ("public", "diagnostic", "public-sanitized", "diagnostic-sanitized")
APPLICATION = "9e5bd7eff6890479ecba83b62c3e1c100e28e1a7"
AS_RUN_CHECKER = "8fd19af87cf2b28981c8335c24541c0b305b8dbc"


def must_reject(check, log):
    try:
        check(log)
    except AssertionError:
        return
    raise AssertionError("current refusal checker accepted an altered log")


def write_mutations(log):
    lines = log.splitlines()
    successes = [i for i, line in enumerate(lines) if line.startswith("VIVE_ENCODE write ok ")]
    attempts = [i for i, line in enumerate(lines) if line.startswith("VIVE_ENCODE_TS write ")]
    reject, = [i for i, line in enumerate(lines) if line.startswith("VIVE_ENCODE reject write ")]
    error, = [i for i, line in enumerate(lines) if line.startswith("VIVE_ENCODE write error ")]

    def change(index, *replacement):
        return "\n".join(lines[:index] + list(replacement) + lines[index+1:]) + "\n"

    swapped = lines.copy()
    swapped[reject], swapped[error] = swapped[error], swapped[reject]
    yield "missing-second-write-success", change(successes[1])
    yield "missing-third-attempt", change(attempts[2])
    yield "missing-rejection", change(reject)
    yield "wrong-rejection-ordinal", change(reject, lines[reject].rsplit(" ", 1)[0] + " 2")
    yield "error-before-rejection", "\n".join(swapped) + "\n"
    yield "missing-write-error", change(error)
    yield "wrong-write-errno", change(error, lines[error].rsplit(" ", 1)[0] + " -5")
    yield "different-error-packet", change(error, "VIVE_ENCODE write error 0 -22")
    for name, index in (("extra-write-attempt", attempts[0]), ("extra-write-success", successes[0]),
                        ("extra-write-error", error)):
        yield name, log + lines[index] + "\n"
    for kind, code in (("ok", 0), ("again", -35), ("eof", -541478725), ("error", -5)):
        yield "encoder-flush-" + kind, log + f"VIVE_ENCODE flush {kind} 1 {code}\n"
    for site in ("flush", "flush_again"):
        yield "injected-" + site, log + f"VIVE_ENCODE reject {site} 1 1\n"


def aliases(checker, log, diagnostic):
    def check_alias(text):
        return checker.check_alias_refusal(text, diagnostic=diagnostic)
    lifecycle = check_alias(log)
    mutations = {"missing-header-diagnostic": "", "wrong-header-error": "vive-ffmpeg: write Matroska header: Input/output error",
                 "wrong-error-site": "vive-ffmpeg: write encoded packet: Invalid argument",
                 "conflicting-error": checker.ALIAS_ERROR + "\nvive-ffmpeg: write encoded packet: Invalid argument"}
    for replacement in mutations.values():
        must_reject(check_alias, log.replace(checker.ALIAS_ERROR, replacement))
    row = {"header_error": checker.ALIAS_ERROR, "rejected_mutations": list(mutations)}
    if diagnostic:
        must_reject(check_alias, log + "VIVE_ENCODE phase header 0 1\n")
        row["rejected_mutations"].append("header-after-refusal")
        row["trace"] = lifecycle
    return row


def failure(checker, case, log):
    trace = checker.check_failure_trace(case, log)
    row = {"trace": trace}
    if case in ("read8", "cancel-full"):
        prefix = "VIVE_TRANSCODE reject read " if case == "read8" else "VIVE_PARALLEL queue refused "
        altered = "\n".join(line for line in log.splitlines() if not line.startswith(prefix))
        must_reject(lambda text: checker.check_failure_trace(case, text), altered)
        row["rejected_mutations"] = ["missing-read-rejection" if case == "read8" else "missing-refused-offer"]
    else:
        row["write_events"] = checker.check_write_refusal(log)
        rejected = []
        for name, altered in write_mutations(log):
            must_reject(checker.check_write_refusal, altered)
            rejected.append(name)
        row["rejected_mutations"] = rejected
        # Decoder-side flush is a distinct event from flushing the failed sink's encoder.
        checker.check_write_refusal(log + "VIVE_TRANSCODE flush ok 1 0\n")
        row["decoder_flush_control_accepted"] = True
    return row


def replay(archive, helpers):
    sys.path.insert(0, str(helpers.resolve()))
    checker = SimpleNamespace(**run_path(str(HERE / "check.py")))
    from recode import parallel_trace
    with tarfile.open(archive) as tar, patch.object(parallel_trace, "errno", SimpleNamespace(EAGAIN=35)):
        def read(relative):
            return tar.extractfile(CAPTURES + "/" + relative).read().decode()

        original = json.loads(read("exact-m5/faults.json"))
        independent, canonical = {}, {}
        for profile in PROFILES:
            path = f"exact-m5/{profile}/alias.log"
            alias = original[profile]["alias"]
            assert alias == {"exit": 1, "input_unchanged": True}
            independent[path] = {**aliases(checker, read(path), profile.startswith("diagnostic")), "as_run": alias}
            if not profile.startswith("diagnostic"):
                continue
            for case in ("read8", "write3", "cancel-full"):
                path = f"exact-m5/{profile}/{case}.log"
                saved = original[profile][case]
                result = failure(checker, case, read(path))
                assert saved["exit"] == 1 and all(saved[k] == v for k, v in result["trace"].items()), path
                independent[path] = {**result, "as_run_exit": saved["exit"]}
            path = f"exact-official/{profile}-refused.log"
            canonical[path] = failure(checker, "write3", read(path))
    rows = list(independent.values()) + list(canonical.values())
    return {"application_git": APPLICATION, "as_run_checker_git": AS_RUN_CHECKER, "darwin_eagain": 35,
            "independent_logs": independent, "additional_canonical_logs": canonical,
            "accepted_logs": len(rows), "rejected_mutations": sum(len(r.get("rejected_mutations", ())) for r in rows),
            "scope": "Offline trace assertions. Independent exit statuses and unchanged alias inputs are historical "
                     "observations. Packet payloads and input bytes were not re-read in this replay."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--helpers", type=Path, default=HERE.parents[4])
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    text = json.dumps(replay(args.archive, args.helpers), indent=2) + "\n"
    if args.report:
        args.report.write_text(text)
    else:
        print(text, end="")
