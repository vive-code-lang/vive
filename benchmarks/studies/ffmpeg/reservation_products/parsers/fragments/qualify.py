#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Check the whole original parser trace and frame bytes before calling the resident clock."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
directory, codec, mode, filename = Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path(sys.argv[4])
record = json.loads((HERE / "oracles.json").read_text())
chunk = 0 if mode == "fragmented" else 1 << 30
with tempfile.TemporaryDirectory(prefix="vive-parser-qualification-") as temporary:
    payload = Path(temporary) / "frames"
    observed = subprocess.check_output([directory / "observed", codec, filename, str(chunk), "131072", "1", "0", payload],
                                      env={**os.environ, "COMBINE_TRACE": "1"})
    frames = payload.read_bytes()
    reference = record["registered"][codec + "/" + mode]
    if hashlib.sha256(observed).hexdigest() != reference["trace_sha256"] or hashlib.sha256(frames).hexdigest() != reference["payload_sha256"]:
        raise ValueError(f"{codec}/{mode} changed the original ordered parser trace or frame bytes")
    if codec in record["installed"] and mode == "fragmented":
        reference = record["installed"][codec]
        output = subprocess.check_output([directory / "installed", codec, filename, payload], text=True).split()
        if (list(map(int, output)) != [reference["frames"], reference["bytes"]] or
                hashlib.sha256(payload.read_bytes()).hexdigest() != reference["payload_sha256"]):
            raise ValueError(f"{codec} changed the complete installed 29-byte-fragment parse")
    sys.stdout.buffer.write(frames)
