"""Check GraphQL point plans and capture their first differing public field."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from core.tools.observations import Difference, deletions, first_difference, run_case, save_case


ADAPTER = "defradb-point-plan"
SELECTIONS = {"_docID": 0, "year": 1, "title": 2, "_deleted": 4, "__typename": 5}
FIELDS = (
    "year title _docID _deleted __typename",
    "z:title a:year z:title a:year",
    "z:year a:title z:title a:_docID z:year",
    "short:year shorter:title short:year shortest:_deleted shorter:_deleted",
    " ".join(f"n{i}:title" for i in range(32, 0, -1)),
    " ".join(["same:title"] * 32),
)
EXTRA = (
    '{copy:Book(docID:"bae-03f1335f-0558-5c3d-8f5f-c688330cccc9"){title year}}',
    "{Book(showDeleted:true,offset:3,limit:2){_deleted title}}",
    "{Book(limit:bad,limit:5,offset:[a,b]){z:year tiTle z:title YeAr}}",
    "{book{year title}}",
    "{Book{_version}}",
)


def request(query):
    return json.dumps({"query": query}, separators=(",", ":")).encode()


def borrowed(text):
    return {"ownership": "input", "text": text}


def expected_fields(data):
    """Independent oracle over the flat Book selections in FIELDS."""
    selections = json.loads(data)["query"].removeprefix("{Book{").removesuffix("}}").split()
    groups = {}
    fields = []
    for ordinal, term in enumerate(selections):
        response, _, source = term.partition(":")
        source = source or response
        groups.setdefault(response, []).append(source)
        fields.append(dict(response=borrowed(response), source=borrowed(source), ordinal=ordinal,
                           selection=SELECTIONS[source]))
    errors = []
    for response, names in groups.items():
        for i, left in enumerate(names):
            for right in names[i + 1:]:
                if right != left:
                    errors.append({"message": f'Fields "{response}" conflict because {left} and '
                                   f"{right} are different fields. Use different aliases on the "
                                   "fields to fetch both if this was intentional."})
    return dict(request=0, open=True, validation=0, error_count=len(errors), errors=errors,
                source=borrowed("Book"), response=borrowed("Book"), resolved=True, flags=8,
                offset=0, limit=0, fields=sorted(fields, key=lambda item: item["response"]["text"]))


def observations(directory, bodies):
    result = subprocess.run([directory / "point-probe"], input=b"\n".join(bodies) + b"\n",
                            stdout=subprocess.PIPE)
    rows = result.stdout.split(b"\n")[:-1]
    # The probe flushes one complete line per input. Attribute a process
    # failure to the unfinished request (or the last one during cleanup).
    for i in range(len(bodies)):
        if i >= len(rows) or i + 1 == len(bodies):
            result.check_returncode()
            if len(rows) != len(bodies):
                raise ValueError(f"expected {len(bodies)} responses, got {len(rows)}")
        yield json.loads(rows[i])


def compare_many(stock, build, options, bodies):
    if options["reference"] == "stock":
        if stock is None:
            raise ValueError("This capture requires --stock DIR.")
        expected = observations(stock, bodies)
    else:
        expected = map(expected_fields, bodies)
    candidate = observations(build, bodies)
    for reference in expected:
        try:
            observed = next(candidate)
        except subprocess.CalledProcessError as exc:
            yield Difference(("status",), 0, exc.returncode, "exit")
            return
        except ValueError as exc:
            yield Difference(("output",), "one JSON result per query", str(exc), "format")
            return
        yield first_difference(reference, observed)


def candidates(options, data):
    query = json.loads(data)["query"]
    match = re.search(r"\{([^{}]*)\}\s*\}\s*$", query)
    if match is None:
        return
    terms = re.sub(r"\s*:\s*", ":", match[1]).replace(",", " ").split()

    def body(fields):
        return request(query[:match.start(1)] + " ".join(fields) + query[match.end(1):])

    for kept in deletions(terms):
        if kept:
            yield body(kept)
    for i, term in enumerate(terms):
        if ":" in term:
            yield body(terms[:i] + [term.split(":", 1)[1]] + terms[i + 1:])


def identity(diff):
    # Removing a selection can move the mismatching field to an earlier ordinal.
    names = tuple(term for term in diff.path if isinstance(term, str))
    return diff.kind, names, diff.expected, diff.actual


def replay(stock_build, build, case, *, reduce=None):
    def compare(options, data):
        return next(compare_many(stock_build, build, options, [data]))
    return run_case(case, ADAPTER, compare, reduce=reduce, candidates=candidates, identity=identity)


def add_arguments(parser):
    parser.add_argument("--build", type=Path, required=True, help="directory containing point-probe")
    parser.add_argument("--stock", type=Path, help="compare with point-probe from a reference build")
    parser.add_argument("--capture", type=Path, help="save a mismatch here (default: fresh temp directory)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--query", help="compare a single GraphQL query with --stock")
    group.add_argument("--case", type=Path, help="recheck a captured request")


def run(args):
    if args.case:
        report = replay(args.stock, args.build, args.case)
        return dict(qualified=not report["first_difference"], cases=1, **report)
    options = {"reference": "stock" if args.stock else "book-fields"}
    if args.query is not None:
        if not args.stock:
            raise ValueError("--query requires --stock DIR.")
        queries = [args.query]
    else:
        queries = ["{Book{" + fields + "}}" for fields in FIELDS]
        if args.stock:
            queries.extend(EXTRA)
    bodies = [request(query) for query in queries]
    for i, diff in enumerate(compare_many(args.stock, args.build, options, bodies)):
        if diff:
            out = args.capture or Path(tempfile.mkdtemp(prefix="vive-defra-point-"))
            save_case(out, ADAPTER, options, bodies[i], diff)
            return dict(qualified=False, cases=i + 1, reference=options["reference"],
                        query=queries[i], capture=str(out), first_difference=diff.as_dict())
    return dict(qualified=True, cases=len(queries), reference=options["reference"])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    add_arguments(parser)
    args = parser.parse_args(argv)
    try:
        result = run(args)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    print(json.dumps(result))
    return int(not result["qualified"])


if __name__ == "__main__":
    raise SystemExit(main())
