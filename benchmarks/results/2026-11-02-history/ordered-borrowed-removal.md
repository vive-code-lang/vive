# Borrowed ordered-map removal

Core unification preserved the machine program for both borrowed-removal APIs in the saved ordered-map proposal. The before and after compilers produced byte-identical Clang objects and the same instruction counts on all twelve inputs. The remaining differences come from how the selected library and its read-first alternative search and mutate a tree. The implementation handoff is open in [issue #51](https://github.com/vive-code-lang/vive/issues/51).

Each count below covers 257 removal queries against a prepared map of 257 residents. A hit removes the entry, a miss leaves the key absent, and the mixed case alternates. Construction and the final ordered readback occur outside the marks. Every child checked a digest of the query results and all remaining key/value pairs.

| API and queries | Selected Vive | Read-first Vive | Clang++ | Rust |
|---|---:|---:|---:|---:|
| Entry, hits | 105,340 | 157,830 | 76,168 | 66,100 |
| Entry, misses | 109,930 | 73,618 | 30,591 | 39,574 |
| Entry, mixed | 121,237 | 147,898 | 54,553 | 63,800 |
| Value, hits | 107,746 | 157,855 | 76,682 | 65,843 |
| Value, misses | 116,684 | 72,998 | 30,847 | 39,574 |
| Value, mixed | 127,317 | 147,583 | 54,939 | 63,671 |

The read-first change calls an immutable membership query before deletion. It avoids the deletion descent on misses, reducing the entry and value counts by 33% and 37%. Hits pay for both searches, increasing those counts by 50% and 47%. Both mixed histories also increase. A useful next control for #51 would count comparisons and node repairs on each path, then test whether a successful search can supply the removal position. The complete ordered result digest can qualify that change. [Measured source intervention](../../studies/stdlib/borrowed_ordered_removal/source/read-first.patch)

The original producer saved three 36-row tables. The initial and release tables agree in every cell. The read-first intervention changes the twelve Vive cells. We independently regraded all 108 original profiles and child outputs, then reproduced the 72 distinct source/arm cells with fresh checked, Clang++ and Rust programs. All six retained C exports matched fresh source-based emission byte for byte. Frozen Core separately reissued the selected library for 24 further cells. Each post-unification C export was 211 bytes shorter. Clang produced the same 11,488-byte entry object and 11,552-byte value object before and after.

On a Xeon Platinum 8573C with four logical CPUs assigned, preparing the six native programs from already-built issuers took 3.84 seconds. The 16-child default took 1.26 seconds. The full 96-child selector took 7.00 seconds. These are Linux Callgrind instruction observations, with Ubuntu Clang 18.1.3, Rust 1.88.0 and Valgrind 3.22.0. [All twelve inputs and object comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/borrowed-ordered-removal.json.gz) · [Reproduction commands](../../studies/stdlib/borrowed_ordered_removal/README.md)
