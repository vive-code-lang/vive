# Does a fixed-width Surface field become a scalar load?

On Apple M5 Max, Clang 21 compiled the four-byte constant-width `std.be.read`
into a 32-bit load and byte reversal. The write used reversal and a 32-bit store.
The same load and store appear in a matching portable C byte loop. For eight-
byte reads the inline Surface path and portable C loop each emitted eight byte
loads. A C control using a constant-size `memcpy` and byte swap emitted a single
64-bit load. The shared Surface path also contained a 64-bit load and byte
reversal, with different surrounding control flow.

## Time per successful public call

The following are median ns over 131,072 calls per sample. Within each of twelve
blocks, all four implementations ran on the same inputs. Reversing object link
order produced the second value in each cell.

| Width and operation | Portable C loop | Surface inline | Surface shared | C memcpy and swap |
|---|---:|---:|---:|---:|
| 2-byte read | 1.64 / 1.66 | 1.54 / 1.64 | 1.66 / 1.87 | 1.48 / 1.51 |
| 4-byte read | 1.67 / 1.64 | 1.64 / 1.62 | 1.49 / 1.42 | 1.50 / 1.52 |
| 4-byte write | 1.90 / 1.90 | 1.89 / 1.88 | 1.89 / 1.86 | 1.89 / 1.88 |
| 8-byte read | 1.88 / 1.89 | 1.92 / 1.89 | 2.14 / 1.90 | 1.43 / 1.54 |
| 8-byte write | 1.64 / 1.68 | 1.66 / 1.65 | 1.66 / 1.65 | 1.44 / 1.54 |

The C controls implement the same public output-pointer and byte-view checks as
the generated exports. The first C loop omitted those checks and made a
four-byte read appear to take 0.94 ns against 1.53 ns for Surface. That comparison
mixes ABI validation and field lowering. The corrected controls were checked
on 486 concrete calls including null pointers, overlapping outputs, an output
inside the byte range, short fields, wide values, accepted effects and output
sentinels.

The eight-width sweep retained 936 matched timing samples across normal and
refusal paths. The two-layout tuned comparison retained another 576.
These clocks cover a fixed-width exported field operation. They do not include
storage-key classification or the caller’s Vec allocation. A production compiler
experiment would need to recognize a fixed counted byte fold, retain the
original short-field outcome, and compare against the tuned eight-byte control;
replacing all endian loops with a new syntax or target intrinsic is unnecessary
for the four-byte case.

The [source, public ABI controls, generated instructions and raw clocks](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/be-field-codegen-20261113.tar.gz)
include the earlier unmatched C baseline separately.

```sh
python3 scripts/artifacts.py restore be-field-codegen --from release
packet=.research-cache/evidence/pattern-in-scope/be-field-codegen-20261113
python3 -O "$packet/saved.py" "$packet"
```
