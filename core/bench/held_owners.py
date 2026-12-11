"""Check the two-owner settlement order shared by vector and heap fixtures."""
import os
from pathlib import Path
import subprocess as sp

from core.tests.integration.reference_cases import check_owner_rows

CORE = Path(__file__).resolve().parents[1]


def held_pair(case, deny):
    """Allocate a backing and two owners. Keep the first until the second settles."""
    first, second, _, _ = case
    if 0 <= deny < 3:
        return False, 0, deny + 1, [(1, 16, first)] if deny == 2 else []
    digest = ((7 * 33 + second) * 33 + first) % 2**64
    return True, digest, 3, [(2, 16, second), (1, 16, first)]


def record_pair(source, issuer, cases, native):
    """Save the checked source report, emitted C and native histories. Return Reference results."""
    out = native.parent
    bins = issuer / ".lake/build/bin"
    (out / "checked.stdout").write_bytes(sp.check_output([bins / "vive", "check", source]))
    (out / "unit.c").write_bytes(sp.check_output([bins / "nativeC", "export", source, "held_trace", "vive_shift"]))
    sp.run([os.environ["CC"], "-O2", "-std=c11", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            "-I", CORE / "runtime", "-I", out, CORE / "bench/vector-shifts/audit.c", "-o", native], check=True)
    tape = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    (out / "cases.tsv").write_text(tape)
    rows = sp.check_output([native], input=tape, text=True)
    (out / "native.tsv").write_text(rows)
    return check_owner_rows(issuer, source, "held_trace", rows.splitlines(), cases, held_pair)
