# JSON number projection for DefraDB

DefraDB’s numeric `OrderBy` converts each `serde_json::Number` to binary64. The pinned Rust implementation uses `Number::as_f64()`. This fixture runs that exact method and compares its result with three checked Vive procedures. Rust supplies the actual stored variant and payload via `deserialize_any`. Vive converts unsigned and signed integers and preserves the bits of a stored float. [DefraDB caller](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs) · [Vive source](../../../../core/design/ieee/consumers/number.vive)

The reproducer uses ordinary `nativeC` exports and the Core reference executor. Both matched `serde_json` on 3,376 x86-64 cases with Clang and GCC at `f48c20c`. The Rust factories cover 1,710 positive integers, 626 negative integers and 1,040 floats, including rounding ties near 2⁵³, extrema, signed zero and subnormals. A positive `i64` reaches the unsigned stored variant. Under upward rounding, both integer conversions refused and preserved the caller’s output. Float transport returned the exact negative-zero bits. [Corrected Core results](results-ordinary-f48.json)

The earlier `4a1b8c3` runtime could trap during admission if an unmasked x87 exception was already pending. `f48c20c` fixes that case. The Core physical regression exercises the pending exception, while this Rust fixture starts with a clean environment and changes rounding. The earlier arm64 experiment used the scalar-region compiler and a different ABI. [Physical regression](../../../../core/bench/ieee/check.py) · [Earlier ordinary results](results-ordinary.json) · [Earlier arm64 results](results.json)

The stock DefraDB node calls Rust. A separate opt-in stored-query build exercised the earlier scalar-region implementation through its public endpoint. This component runner checks the ordinary implementation independently of storage, sorting and query dispatch.

Run from the repository root with a built Core and Lean 4.19. Use a fresh work directory. It receives the three generated translation units, the Rust and checked-machine rows, and the rounding observations. Pass `--core` to select a different built Core tree and `--cc` to select a C compiler.

```sh
python3 ports/defradb/bench/number_projection/check.py \
  --lean "$LEAN/bin/lean" --work "$WORK/number-projection"
```
