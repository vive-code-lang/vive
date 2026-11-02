# Warmed byte ordering by length and first difference

Vive’s pre- and post-unification C exports produced the same linked comparison loop and the same instruction count in all 61 inputs. Its eight-byte loop exits quickly on an early difference. Rust and Clang++ spend less time on long equal prefixes. The historical checked lowering provides a controlled comparison because it keeps the same caller and chooses a bulk operation for spans longer than 16 bytes.

The original caller uses separate stack arrays at offset three. It warms one comparison, measures 32 calls, and checks every returned order. Thirteen lengths and five outcomes produce 61 fields. Only equality applies to empty inputs. Four actors in both traversal orders produce 488 named instruction observations and eight residual termination dumps. Each termination dump recorded nine guest instructions after the final explicit dump.

The source-built executables reproduced every archived named and residual count. All four complete linked code sections matched the retained executables byte for byte. Moving the guest environment by 16 bytes selected a different aligned loop in glibc’s AVX2 memcmp. Zero padding changed five fields per applicable actor and order, at lengths 1,138 and 1,470. The held implementation has its own comparison loop and kept all 122 counts at both placements.

## Paired elapsed time on Xeon

Each ratio compares the same geometry and block. The two numbers are medians from separate 16-block seeds. The instruction columns count all 32 calls in the original marker interval.

| Bytes and outcome | Post Vive Ir | Rust Ir | Post / pre | Post / Rust | Post / Clang++ | Selected / held |
|---|---:|---:|---:|---:|---:|---:|
| 7, last difference | 3,499 | 3,179 | 1.01× / 0.99× | 1.86× / 1.87× | 1.68× / 1.66× | 0.48× / 0.47× |
| 16, equal | 2,667 | 3,083 | 1.01× / 0.88× | 1.93× / 2.30× | 2.18× / 1.90× | 0.55× / 0.58× |
| 40, equal | 3,435 | 3,019 | 0.79× / 0.88× | 1.36× / 1.27× | 1.25× / 1.03× | 0.73× / 0.92× |
| 256, last difference | 10,155 | 4,395 | 1.03× / 1.00× | 2.23× / 2.30× | 1.82× / 2.31× | 0.48× / 0.54× |
| 1,138, equal | 38,955 | 8,043 | 1.02× / 1.00× | 3.26× / 3.47× | 3.31× / 3.63× | 0.33× / 0.31× |
| 8,192, equal | 264,299 | 38,123 | 1.00× / 1.00× | 3.02× / 3.42× | 3.03× / 3.35× | 0.31× / 0.33× |
| 8,192, first difference | 2,219 | 2,923 | 0.96× / 1.01× | 0.48× / 0.50× | 0.49× / 0.51× | 1.96× / 2.01× |
| 8,192, middle difference | 133,291 | 21,163 | 1.00× / 1.00× | 2.87× / 2.99× | 2.87× / 2.98× | 0.33× / 0.34× |

The two-seed screen selected 69 case/baseline observations. It requires a median ratio of at least 1.05 and a paired 95% lower bound above one in both seeds. 54 rows cover the bulk comparison, 15 cover short spans and 0 cover the existing 40-byte DocID comparison.

The selected x86-64 Clang release export validates both view extents before calling its byte-order helper. The helper uses fixed-width head/tail comparisons through 16 bytes and libc memcmp above 16. On 8,192 equal bytes it used 38,315 guest instructions against 264,299 for the frozen loop and 38,123 for the Rust baseline. The first-byte-difference case instead used 2,219 instructions in frozen Vive and 2,923 in both selected Vive and Rust. Preserve that early-exit behavior when choosing a bulk threshold.

The full native rows, child witnesses, original-source joins and layout controls are in the [Linux qualification](../../studies/stdlib/byte_order_fields/qualification-linux.json.gz). Run the source-backed [normal selector](../../studies/stdlib/byte_order_fields/README.md) for the representative, full or frozen comparison.
