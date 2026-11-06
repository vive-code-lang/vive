# Read retained observations independently

`audit.py` reconstructs the original eleven facts states and full dependency
descriptors from the frozen literal oracles. It reads saved process streams,
requests, Source offers, production approval, captured objects and producer/helper
bytes. It neither imports a compiler nor executes a worker or native query.

The reader and its exact-source companion cover **primary 33, FIFO 3,
cache/framing 5 and approval-fault 5 workers plus one external comparison per
mode**, plus the preserved zero-worker setup failure. The companion reconstructs
the unchanged old capture, actual model/cache fixture and every approved fault
variant without executing their code. See [PROGRESS.json](PROGRESS.json) for qualified stages. A procedure in
this document is not a passing audit or a release-retention result.

```sh
.venv/bin/python -B surface/tests/context/installed-refresh/audit.py \
  --root /absolute/downloaded-corpus --output /tmp/vive-refresh-audit.json
```

The corpus has `runs/primary-{normal-01,normal-02,optimized-01}` and
`runs/io-{normal,optimized}-01`, `runs/cache-framing-{normal,optimized}-01` and
`runs/ap-{normal,optimized}-01`. Original absolute paths remain evidence strings;
the reader never follows them. Its exact runtime check describes these recorded
CPython 3.12.7 processes, not a requirement on future supported runtimes.

Four original FIFO nodes are represented by `special-files.json` and causal
records. Their kinds, modes and historical device/inode identities must agree.
They are not opened, recreated or packaged as live FIFOs. This checks preserved
observations; it cannot reproduce a historical inode after extraction.

The saved build record is checked against the approved historical object. The
37.8 MB native query input is retained separately and is not duplicated here.
Its bytes, dynamic runtime and owner/build correspondence remain explicit
trust inputs; a downloaded receipt audit establishes no new native correctness
or source-equivalence result.

Before publication, run normal and optimized readers and targeted corrupted-copy
controls. Repair only mechanical stream-length fields when a fault changes a
reply's encoded length. Each fault needs an unchanged-copy positive, and any
accepted corruption is a failing audit gate. Verify every downloaded regular
file's bytes and mode before retiring the original scratch outputs.
