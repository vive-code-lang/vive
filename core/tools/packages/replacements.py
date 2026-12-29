"""Bind Core's selected replacements to the exact checked package inputs."""
from hashlib import file_digest
from itertools import groupby
import json
from pathlib import Path
import sys

from .admission import source_request, sources_current
from .cache import file_stamps, files_current, metadata_key, stamp
from .compiler import write
from .manifest import SDK_ROOT, encode

# Direct checkout and isolated wheel launches have different import roots.
sys.path.insert(0, str(SDK_ROOT if (SDK_ROOT / "surface").is_dir() else SDK_ROOT.parent))
from surface.tools import edit
from surface.tools.source_file import open_regular


STALE = "stale package edits; inspect again with --edits"


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate edit field {key!r}")
        result[key] = value
    return result


def digest(path):
    with open_regular(path) as (stream, _):
        return file_digest(stream, "sha256").hexdigest()


def capture(args, packages, project, document, original):
    # Receipts include sibling imports, both sides of provider bindings and
    # packed dependencies. Contracts and manifest aliases are separate inputs.
    root = packages[-1]
    protected = set()
    if args.locked:
        protected.add(root.path.with_name("vive.lock"))
    for pkg in packages:
        protected.update(pkg.manifest_inputs)
        if pkg.contract:
            protected.add(pkg.path.parent / pkg.contract)
    sources = set()
    for i, row in project.receipts:
        (sources if packages[i] is root else protected).update(map(Path, row["files"]))
    bindings = {p: p.resolve(strict=True) for p in sources | protected}
    if document.resolve(strict=True) in bindings.values():
        raise ValueError("the edit document must be separate from checked package inputs")
    stamps = file_stamps([*bindings, args.compiler])
    stamps[str(document)] = original
    # A manifest replaced between resolution and capture must not authorize
    # the old graph under a new digest. Reject churn rather than repinning it.
    if any(s[-1] > args.capture_started for s in stamps.values()):
        raise ValueError(STALE)

    def verify():
        if (not files_current(stamps) or any(p.resolve(strict=True) != target for p, target in bindings.items())
                or any(not sources_current(packages[i], row) for i, row in project.receipts)):
            raise ValueError(STALE)

    verify()
    inputs = [[str(p.path), p.key] for p in packages]
    for path, target in sorted(bindings.items()):
        inputs.append([str(path), str(target), digest(target)])
    pins = dict(version=1, compiler=digest(args.compiler), inputs=metadata_key(inputs),
                allowLocalRenaming=args.allow_local_renaming)
    return pins, sources.difference({args.compiler}, (bindings[p] for p in protected)), verify


def candidates(rows, directory, sources, replay):
    if not isinstance(rows, list):
        raise ValueError("expected an array of replacements")
    fields = {"file", "start", "stop", "text"}
    if replay:
        fields.update(("index", "before"))
    for row in rows:
        if (not isinstance(row, dict) or row.keys() != fields or not isinstance(row["file"], str)
                or not isinstance(row["text"], str) or type(row["start"]) is not int
                or type(row["stop"]) is not int or not 0 <= row["start"] <= row["stop"]):
            raise ValueError("invalid replacement span")
        name = row["file"]
        if (not name or "\\" in name or "\0" in name or Path(name).is_absolute()
                or any(part in ("", ".", "..") for part in name.split("/"))):
            raise ValueError(f"expected a package-relative source path: {name!r}")
        path = directory / name
        if path not in sources or path.resolve(strict=True) != path:
            raise ValueError(f"not a direct source of the edited package: {name}")
    return rows


def plan(directory, spans, replay):
    """Splice Unicode scalar ranges from the original, preserving CRLF and final bytes."""
    updates = {}
    for name, group in groupby(spans, key=lambda row: row["file"]):
        path = directory / name
        try:
            data, info = edit.read_source(path)
        except edit.EditError as error:
            raise ValueError(f"{name}: {error}") from error
        source = data.decode("utf-8")
        stop, last = 0, None
        parts = []
        for row in group:
            start = row["start"]
            if start < stop or start == last or row["stop"] > len(source):
                raise ValueError(f"overlapping or invalid selected ranges in {name}")
            before = source[start:row["stop"]]
            if replay:
                if row["before"] != before:
                    raise ValueError(STALE)
                parts.extend((source[stop:start], row["text"]))
            else:
                row["before"] = before
            stop, last = row["stop"], start
        if replay:
            parts.append(source[stop:])
            after = "".join(parts).encode("utf-8")
            if data != after:
                updates[path] = data, after, info
    return updates


def position(row):
    return row["file"], row["start"]


def proposal(report, pins, spans):
    record = dict(**pins, spans=spans)
    record["revision"] = metadata_key([record, report["trials"], report["selected"], report["joint"]])
    return record


def selection(saved, directory, sources, pins):
    if (not isinstance(saved, dict) or saved.get("joint") is not True or not isinstance(saved.get("proposal"), dict)
            or not isinstance(saved.get("selected"), list) or not isinstance(saved.get("trials"), list)):
        raise ValueError("expected a successful --edits report with a revision-bound proposal")
    record = saved["proposal"]
    spans = candidates(record.get("spans"), directory, sources, True)
    if not spans or encode(record) != encode(proposal(saved, pins, spans)):
        raise ValueError(STALE)
    indices = [row["index"] for row in spans]
    trials = saved["trials"]
    if (any(type(i) is not int or not 0 <= i < len(trials) or trials[i] is not True for i in indices)
            or sorted(set(indices)) != saved["selected"] or len(indices) != len(saved["selected"])
            or spans != sorted(spans, key=position)):
        raise ValueError("invalid or mixed proposal selection")
    return spans


def inspect_edits(args, packages, session):
    root = packages[-1]
    if root.binary:
        raise ValueError("replacement inspection needs a source package")
    directory = root.path.parent
    document = (args.edits or args.proposal).absolute()
    with open_regular(document) as (stream, _):
        original = stamp(stream.fileno())
        saved = json.loads(stream.read().decode("utf-8"), object_pairs_hook=unique_fields)
    project = session.admit(packages, located=True)
    pins, sources, verify = capture(args, packages, project, document, original)
    if args.proposal:
        spans = selection(saved, directory, sources, pins)
        updates = plan(directory, spans, True)
        edits = [dict(file=r["file"], start=r["start"], stop=r["stop"], text=r["text"]) for r in spans]
    else:
        edits = candidates(saved, directory, sources, False)

    # Core reads our private copy, never a second version of the user's JSON.
    request = source_request(root, packages[:-1], project, full=True)
    request.update(edits=write(session.work / "replacements", edits),
                   allowLocalRenaming=args.allow_local_renaming, explain=args.explain)
    report = session.query("inspect-edits", request)
    if not args.proposal:
        if report["joint"] and report["selected"]:
            spans = sorted((dict(edits[i], index=i) for i in report["selected"]), key=position)
            plan(directory, spans, False)
            report["proposal"] = proposal(report, pins, spans)
        return report, verify

    # The digest detects stale/mixed reports, not authorization. Require the
    # actual compiler to accept every selected span and their entire overlay.
    if (report["joint"] is not True or report["selected"] != list(range(len(edits)))
            or len(report["trials"]) != len(edits) or any(ok is not True for ok in report["trials"])):
        raise ValueError(report.get("reason", "proposal did not pass the joint check"))
    result = dict(status="preview", joint=True, revision=saved["proposal"]["revision"], spans=spans,
                  files=[str(path.relative_to(directory)) for path in updates])

    def finish():
        if not args.apply:
            verify()
            return
        if not updates:
            raise ValueError("proposal makes no source changes")
        with edit.edit_lock():
            publication = edit.publish_many(updates, verify)
        result.update(status="applied", publication="per-file", **publication)

    return result, finish
