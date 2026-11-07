# Inspecting the retained ordinary-fault run

`check_saved.py` checks saved consistency after a producer exits. It launches no
worker or query. Root's normal and optimized runs accept all42 recorded actors,
84 raw target streams,40 complete worker replies and630 reconstructed saved-data
calls from the successful `e1bc3c1c9` producer. The original partial producer is
refused with its complete first failure preserved.

Select the report blob, producing revision, controller blob and original run
label externally. The script never treats a report's status as its own authority.
It binds reader `c0cfd1999` / `418ea17a`, manual `b5a4d41f`, the original saved
reader `c4dac579` / `ca5c698d`, and their fixed data selections. Use `--help` for
the explicit path/object arguments. `--origin-artifacts` is the historical run
label; `--artifacts` is the selected original or restored copy. Only that declared
run-prefix mapping changes. Incoming worker replies and old corpus labels are
never normalized.

The checks cover exact actor argv/environment/exit, request bytes and types,
source/dependency copies, complete W and calibration data, guard-label sequence,
transport claims, all recorded saved offerings and the physical file inventory.
They do not authenticate execution, reproduce the producer's source/ELF
freshness, reconstruct old inodes or observe worker-child PIDs. Replaying a saved
reader adds no new target observations or independent semantic histories.

The first consumer used a JSON-only comparator for raw bytes and failed before
reaching a passing result. That source and failure remain retained. Six raw-byte
sites now require exact `bytes` types and equality; the JSON comparator stays
strictly separate. The small regression exercises the actual byte helper:

```sh
.venv/bin/python -I -B surface/tests/context/scope-origins/captured/ordinary/check_saved_bytes.py
```

It passes three exact-byte values and rejects seven unequal/type-confused values,
without receipts, data-reader imports or child processes. Use isolated Python for
saved inspection as well. The maintained name `check_saved.py` avoids shadowing
the standard library's `inspect` module.
