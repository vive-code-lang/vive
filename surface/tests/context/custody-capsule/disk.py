# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise private capsule publication and fresh FileStore lookups on Linux."""
from contextlib import nullcontext
import errno
import json
import os
from pathlib import Path
import stat
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from surface.tools import custody_capsule as capsule
from surface.tools.focused_store import FileStore


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def observe(fixture, directory, fail_sync):
    focus, record, wire = ((fixture / (name + ".jsonl")).read_bytes()
                           for name in ("focus", "capsule", "wire"))
    prepared = capsule.Prepared(focus, record, wire)
    reference = json.loads(focus)["capsule"]
    scope = reference["scope"]
    details = {"case": fixture.name, "inject_directory_eio": fail_sync}
    destination = directory / "snapshot.json"
    sync = os.fsync

    with FileStore(directory, create=True) as writer:
        previous = destination.stat().st_ino
        hits = []

        def fail_directory(fd):
            if stat.S_ISDIR(os.fstat(fd).st_mode):
                require(destination.stat().st_ino != previous, "fault preceded replacement")
                hits.append(errno.EIO)
                raise OSError(errno.EIO, "injected post-replace directory sync failure")
            sync(fd)

        with patch.object(os, "fsync", fail_directory) if fail_sync else nullcontext():
            try:
                returned = capsule.publish(prepared, writer, scope=scope)
            except capsule.CapsuleUnavailable as error:
                require(fail_sync and (error.phase, error.reason) ==
                        ("store", "durability-unconfirmed"), str(error))
                require(error.durability_status == writer.durability_status ==
                        "published-durability-unconfirmed", error.durability_status)
                require(writer.durability_confirmed is False and hits == [errno.EIO], hits)
                require(error.durability_error == writer.durability_error and
                        error.durability_error["errno"] == errno.EIO, error.durability_error)
                details.update(outcome=error.reason, error=error.durability_error)
            else:
                require(not fail_sync and returned == focus, "unexpected focus")
                require(writer.durability_confirmed is True and writer.durability_status ==
                        "published-fsync-confirmed-on-this-host", writer.durability_status)
                details.update(outcome="focus", focus_bytes=len(returned))
        details["publication"] = writer.durability_status

    with FileStore(directory) as reader:
        retained = capsule.lookup(reference, reader, scope=scope)
        require((retained.capsule, retained.wire) == (record, wire), "stored bytes differ")
        require(reader.durability_status == "reopened-no-fsync-confirmation",
                reader.durability_status)
        details.update(reopened=reader.durability_status, capsule_bytes=len(record),
                       wire_bytes=len(wire))
    return details


def main():
    fixtures = [HERE / "fixtures" / row["id"]
                for row in json.loads((HERE / "literals.json").read_bytes())["cases"]]
    with TemporaryDirectory(prefix="vive-capsule-disk-") as scratch:
        root = Path(scratch)
        for fixture in fixtures:
            print(json.dumps(observe(fixture, root / fixture.name, False)), flush=True)
        print(json.dumps(observe(fixtures[0], root / "uncertain", True)), flush=True)


if __name__ == "__main__":
    main()
