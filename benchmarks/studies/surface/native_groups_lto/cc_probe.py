#!/usr/bin/env python3
"""Run the publisher's native compiler and record just its compile/link clock."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter_ns

requested = sys.argv[1:]
command = [os.environ['STUDY_CC'], *json.loads(os.environ['STUDY_FLAGS']), *requested]
start = perf_counter_ns()
status = subprocess.run(command).returncode
elapsed = perf_counter_ns() - start
capture = Path(os.environ['STUDY_PHASE'])
capture.mkdir()
(capture / 'compile.json').write_text(json.dumps(dict(argv=command, elapsed_ns=elapsed, exit=status)) + '\n')
if 'STUDY_SAVE_UNITS' in os.environ:
    units = [Path(arg) for arg in requested if arg.endswith('.c')]
    umbrella = Path(requested[requested.index('-include') + 1])
    for unit in [*units, umbrella]:
        shutil.copyfile(unit, capture / unit.name)
raise SystemExit(status)
