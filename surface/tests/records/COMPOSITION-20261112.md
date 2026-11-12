# Copyable record composition — November 12

| Delivered | Code | Recorded runtime |
| --- | --- | --- |
| Exact private record input inference | `f1bd38ac8` | 14 Reference / 28 native, explicitly reused |
| Closed public Source record APIs | `48cf7f430` | 10 / 20, plus separate direct/grouped 4 / 8 |
| Irrefutable copyable field bindings | `f67422b18` | 30 / 60, explicitly reused |
| Ordinary vector baseline before binding code | `dd12e449a` | Separate 2 / 4 |
| Baseline/binding/admitted duplicate-policy actor | `f67422b18` | Separate 6 / 12, scalar 8 / 8 / 9 |

Both call strategies and O0/O2 are included. Counts describe distinct corpora;
reused/informed/actor observations are not summed independent cases. The actor
has one Reference allocation and an empty heap after release. Its native observer
has no allocator/free/pointer counters; this is finite effect discrimination,
not a general call-count/native-refinement theorem.

The [private raw asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-record-composition-20261112.tar.gz)
is catalogued as `record-composition`:969 members,1,220,978 raw bytes. All downloaded
members were byte-compared. The [offline reader](review_saved.py) passes six saved
runtime reports on both original and restored files under optimized Python; one
altered Reference allocation correctly refuses. Manual expected Reference heap
rows remain distinct from pure zero-allocation defaults. No targets were rerun
for these saved-byte checks.

```sh
python3 scripts/artifacts.py restore record-composition --from release
.venv/bin/python -B surface/tests/records/review_saved.py \
  .research-cache/evidence/pattern-in-scope/record-composition-20261112/record-bindings/vive-record-binding-actors-green-1112 \
  --packet .research-cache/evidence/pattern-in-scope/record-composition-20261112/packets/actors
```

Reports retain exact producing Git bases, dirty paths, commands, original harnesses
and first failures. Selected implementation patches explain the working-tree
runs; none is relabelled as clean-source qualification. Paired draft115/contract126
passes. Inherited Core tools/Lean4.19.0 were reused, with actual compiled provider
queries for the vector actor; no Core code/build/ABI/source-lock change. Native
outputs were retired; no Rust outputs were created, and the shared2GiB Core Lean
cache remains available. No whole-agent minimum2x or timing/size claim follows.
Next continue the separately selected private record/outcome composition.
