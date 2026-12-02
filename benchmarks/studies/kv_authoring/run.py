"""Compare one and two authors on the same native key-value service change."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import difflib
import os
from pathlib import Path
import platform
import random
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from benchmarks.studies.kv_authoring.actor import ask, integrate, save
from benchmarks.studies.kv_authoring.controls import controls, grade
from benchmarks.studies.kv_authoring.fixture import KV, ROOT, seed, snapshot, sources

LANGUAGES = ("vive", "rust")


def diff(original, current):
    return "".join(line for path, old in original.items() for line in difflib.unified_diff(
        old.splitlines(True), current[path].splitlines(True), "a/"+path, "b/"+path))


def tally(rows):
    known = [r for r in rows if r["tokens"] is not None]
    total = sum(r["tokens"] for r in known)
    metrics = dict(calls=len(rows), known_tokens=total, tokens=total if len(known) == len(rows) else None,
                   active_seconds=sum(r["seconds"] for r in rows))
    for key in ("input_tokens", "cached_input_tokens", "output_tokens", "reasoning_output_tokens"):
        values = [r.get("usage", {}).get(key) for r in rows]
        metrics[key] = sum(values) if None not in values else None
    return metrics


def trial(args, language, authors, directory, cache, probe):
    directory.mkdir()
    work = directory / "candidate"
    seed(language, work)
    original = current = sources(work)
    cache.mkdir()
    roles = ["solo"] if authors == 1 else ["network", "storage"]
    spent, feedback = 0, ""
    calls, grades = [], []
    pass_seconds = None
    findings = None
    start = time.monotonic()
    while spent < args.tokens:
        number = len(grades) + 1
        print(f"{directory.name} round {number} {','.join(roles)}", flush=True)
        with ThreadPoolExecutor(len(roles)) as pool:
            futures = [pool.submit(ask, args, role, current, feedback, directory / f"{number}-{role}")
                       for role in roles]
            batch = [f.result() for f in futures]
        calls.extend(batch)
        if any("error" in row for row in batch):
            break
        spent += sum(row["tokens"] for row in batch)
        handoffs, errors = [], []
        for row in batch:
            role, answer = row["role"], row["answer"]
            handoffs.append(f"{role} handoff: {answer['handoff']}")
            try:
                current = integrate(current, role, answer["edits"])
            except ValueError as exc:
                errors.append(f"{role} edits refused: {exc}")
        for path, body in current.items():
            (work / path).write_text(body)
        patch = diff(original, current)
        (directory / f"{number}.patch").write_text(patch)
        result = (dict(failure="edit", diagnostic="\n".join(errors)) if errors
                  else grade(language, work, cache, probe))
        save(directory / f"{number}-grade.json", result)
        failure = result.get("failure")
        grades.append(failure or "pass")
        print(f"  {grades[-1]}, {spent} author tokens", flush=True)
        if not failure:
            pass_seconds = time.monotonic() - start
            if spent < args.tokens:
                review = ask(args, "review", current, "Changes from the original:\n" + patch,
                             directory / "review")
                calls.append(review)
                if "error" not in review:
                    findings = review["answer"]["findings"]
            break
        diagnostic = result["diagnostic"].replace(str(work), "$WORK").replace(str(cache), "$BUILD")
        feedback = "\n".join([*handoffs, f"Previous submission failed {failure}.", diagnostic,
                              "Repair the integrated source above. You now own all four packages."])
        roles = ["repair"]
    cost = tally(calls)
    within = cost["tokens"] is not None and cost["tokens"] <= args.tokens
    passed = pass_seconds is not None
    reviewed = findings is not None
    row = dict(language=language, authors=authors, wall_seconds=time.monotonic()-start,
               rounds=grades, retries=sum(r["role"] == "repair" for r in calls),
               oracle_pass=passed, oracle_pass_seconds=pass_seconds, first_pass=bool(grades and grades[0] == "pass"),
               review_complete=reviewed, findings=findings, within_budget=within,
               accepted=passed and reviewed and within, total=cost,
               review=tally([r for r in calls if r["role"] == "review"]),
               repairs=tally([r for r in calls if r["role"] == "repair"]),
               provider_errors=[r["error"] for r in calls if "error" in r])
    save(directory / "summary.json", row)
    return row


def version(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True).splitlines()[0]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True, help="new private receipt directory")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--model", help="run a live Codex pilot after the controls")
    mode.add_argument("--replay", choices=LANGUAGES, help="grade supplied patches without calling a model")
    p.add_argument("--fixture-revision", help="Git revision of the services to patch during replay")
    p.add_argument("patches", nargs="*", type=Path)
    p.add_argument("--effort", help="same reasoning effort for all authors and reviewers")
    p.add_argument("--tokens", type=int, help="aggregate scoring budget per condition, including review")
    p.add_argument("--seed", type=int, default=0, help="shuffle the four conditions")
    args = p.parse_args()
    if bool(args.replay) != bool(args.patches):
        p.error("supply --replay LANGUAGE and one or more patches together")
    if args.fixture_revision and not args.replay:
        p.error("--fixture-revision requires --replay")
    if args.model and (not args.effort or not args.tokens or args.tokens < 0):
        p.error("--model requires --effort and a positive --tokens budget")
    out = args.out.resolve()
    out.mkdir(parents=True, mode=0o700)
    revision = ((ROOT/"revision").read_text().strip() if (ROOT/"revision").exists()
                else version("git", "rev-parse", "HEAD"))
    fixture_revision = (version("git", "rev-parse", "--verify", "--end-of-options",
                                args.fixture_revision + "^{commit}") if args.fixture_revision else revision)
    report = dict(utc=datetime.now(timezone.utc).isoformat(), revision=revision, fixture_revision=fixture_revision,
                  platform=platform.platform(), cc=version("clang", "--version"),
                  rustc=version("rustc", "--version"), cargo=version("cargo", "--version"),
                  compiler=os.getenv("VIVE_PACKAGE_CORE", str(ROOT/"core/.lake/build/bin/packageCore")),
                  deployment=os.getenv("MACOSX_DEPLOYMENT_TARGET"), controls={}, trials=[])
    plan = []
    if args.model:
        plan = [(lang, n) for lang in LANGUAGES for n in (1, 2)]
        random.Random(args.seed).shuffle(plan)
        report.update(model=args.model, effort=args.effort, tokens=args.tokens, seed=args.seed,
                      cli=version("codex", "--version"), plan=plan)
    save(out/"report.json", report)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        scratch = Path(temp)
        probe = scratch/"sync.so"
        subprocess.run(["clang", "-shared", "-fPIC", KV/"sync_probe.c", "-o", probe], check=True)
        if args.replay:
            root = ROOT
            if args.fixture_revision:
                root = scratch / "fixture"
                snapshot(fixture_revision, root)
            for i, patch in enumerate(args.patches):
                work, cache = scratch / f"src{i}", scratch / f"cache{i}"
                cache.mkdir()
                seed(args.replay, work, root)
                subprocess.run(["git", "apply", patch.resolve()], cwd=work, check=True)
                result = grade(args.replay, work, cache, probe)
                save(out/f"{i}-grade.json", result)
                outcome = result.get("failure", "pass")
                print(f"{patch.name}: {outcome}", flush=True)
                report["trials"].append(dict(language=args.replay, patch=patch.name, outcome=outcome))
                save(out/"report.json", report)
            if any(row["outcome"] != "pass" for row in report["trials"]):
                raise SystemExit(1)
            return
        for lang in LANGUAGES:
            for name, expected, result in controls(lang, scratch, probe):
                label = f"{lang}-{name}"
                save(out/(label+".json"), result)
                outcome = result.get("failure")
                print(f"{label}: {outcome or 'pass'}", flush=True)
                report["controls"][label] = outcome or "pass"
                save(out/"report.json", report)
                if outcome != expected:
                    raise SystemExit(f"unexpected control result in {label}.json")
        for lang, n in plan:
            name = f"{lang}-{n}"
            row = trial(args, lang, n, out/name, scratch/name, probe)
            report["trials"].append(row)
            save(out/"report.json", report)
            if row["provider_errors"]:
                raise SystemExit(f"incomplete provider turn in {name}")
    print(out/"report.json")


if __name__ == "__main__":
    main()
