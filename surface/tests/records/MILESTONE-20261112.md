# Private record milestone — November 12

| Delivered | Code | Runtime observations |
| --- | --- | --- |
| Private scalar records and helper snapshots | `2d7e11794` | 22 Reference / 44 native |
| Private record libraries behind scalar wrappers | `0829b6938` | 24 Reference / 48 native, explicitly reused |
| Nested private products and forward declarations | `9ade150fc` | 14 Reference / 28 native, five manual histories plus two reused rows |
| Informed four-level helper/projection control | `9ade150fc` | Separate 2 Reference / 4 native, reused value |

Both call strategies and O0/O2 are included. Counts describe recorded corpora,
not summed independent cases. The separate harness-compatibility replay repeats
22 Reference/44 native standalone observations. At the stable checkpoint
`b3bdbee79`, 80 focused Source methods pass. Earlier unit/optimized runs retain
their original bases; no historical audit campaign was repeated. Paired draft112 /
contract123 passes; Core code/build/ABI/source lock remain unchanged.

[Private raw receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-record-milestone-20261112.tar.gz)
are catalogued as `record-milestone`: 636 members, 926,351 raw bytes. All downloaded
members were compared byte-for-byte with the curated originals. The offline
[reader](review_saved.py) passes all five saved runtime reports on original and
restored files, including optimized Python. One changed native value correctly
refuses. This checks saved Source/observation bytes, not target execution or exact
source qualification. Reports retain their actual Git bases, dirty paths, argv,
first failures and original harnesses; they are not relabelled at code publication.

```sh
python3 scripts/artifacts.py restore record-milestone --from release
.venv/bin/python -B surface/tests/records/review_saved.py \
  .research-cache/evidence/pattern-in-scope/record-milestone-20261112/nested-records/vive-nested-records-green-1112 \
  --packet .research-cache/evidence/pattern-in-scope/record-milestone-20261112/packets/nested
```

The inherited Core executables and Lean4.19.0 installation were used without a
new build or source-qualification claim. Public/native record ABI, owning/outcome/
generic fields, first-failing guard traces, whole-agent token costs and complete
application performance remain separate. Own native executables were retired;
no Rust outputs were created. The shared 2GiB Core Lean cache remains available
for active consumers. Next continue the independently frozen private record input
inference; its new replays are outside this archive.
