# Resource helper milestone — November 12

| Delivered | Code | Focused runtime |
| --- | --- | --- |
| Sequential canonical families, one live Source owner | aedf4b043 |14 Reference/28 native, separate while14/28|
| Private consuming helpers/transfer/cleanup |36c3ae5ae|16 Reference/32 native, separate post-freeze prefix6/12|
| Public Source-only consuming policies |bdeb32766|6 Reference/12 native, explicitly reused histories|

Inline/shared and O0/O2 are included. Counts are observations of the recorded
corpora, not summed independent cases. At this stable checkpoint77 unit and166
focused resource/module methods pass. Earlier183 operation methods and targeted
optimized runs remain separate. Whole historical retention audits were not rerun.
Paired draft109/contract120 passes; no Core code/build/schema/ABI/source-lock change.

[Private raw receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-resource-milestone-20261112.tar.gz)
are catalogued as `resource-milestone`. All511 files were downloaded and compared
byte-for-byte; saved original/additive/module rows were checked without target
re-execution. Per-run reports retain their actual bases/dirty paths, patches,
first failures and corrected metadata assertions. These development runs are not
relabeled as fresh executions at the publication commits.

```sh
python3 scripts/artifacts.py restore resource-milestone --from release
```

Allocator evidence covers requests/frees/leaks/sentinels, not exact actors,
pointer identity, full lifecycle traces or native refinement. No token/size/speed
or minimum2x acceptance follows. Own native executables were retired; no Rust
outputs were produced. The shared2GiB Core Lean cache stays for active consumers.

Next: implement the separately frozen private scalar-record slice. Keep focused
correctness checks during development and batch broad audits at stable milestones.
