# Captured DefraDB HTTP parser instructions

The DefraDB Rust client at `76e33a06` sent 24 PATCH and 24 DELETE requests for three collections and eight document IDs over a loopback socket. The original tape contains all 9,008 request bytes, including the HTTP headers and PATCH bodies. The caller uses the captured ID, collection and body boundaries as independent expected results.

Each process runs the five-field fixed-collection parser, the eight-field stock-compatible parser and the ten-field dynamic-collection parser. For each root it warms all 48 calls, then marks another 48 calls and their result stores with Callgrind. It checks every returned field outside that mark. The original six processes traverse the tape in both directions across the three roles. Socket capture, process startup and result comparison are outside the reported guest instruction counts.

| Source role | Narrow | Stock-compatible | Dynamic |
| --- | ---: | ---: | ---: |
| Manual search, held compiler | 174,138 | 180,569 | 192,588 |
| Ordinary loop, held compiler | 224,898 | 231,713 | 240,516 |
| Ordinary loop, search compiler | 161,336 | 168,943 | 178,068 |

Both original orders gave the same values. All three roles use the five-file public application at `0af3ab9a4`. The manual role uses its standard byte search. The other two substitute the archived ordinary byte loop. The held issuer is `9de1a725` and the search issuer is its child `d1b62b18`.

Run `./benchmarks/bench study defradb-http-captured-parser-instructions` on Linux with Clang 18 and Valgrind. The quick path links the nine original emitted C units and measures one complete order. `--profile original` measures both orders. `--profile reissue` builds the original Core compilers with Lean 4.19, emits all nine C units from the public application, compares their complete contents with the original units and measures both orders. `--profile recorded` reads the 18 original dumps. Use `--cache DIR` for prepared products, `--artifacts DIR` for a report and raw dumps, or `--core 9de1a725=DIR --core d1b62b18=DIR` for prepared original compiler roots.

`--profile controls` runs the same caller and all three roots with the frozen before/after Core compilers and two independent parsers written in Clang C++ and Rust. The native controls parse the captured PATCH and DELETE document routes, body lengths and collection boundaries. The historical Vive products implement the wider natural HTTP API. The Rust HTTP client generated the requests and is outside every parser measurement.

The original producer added the retained `capture.rs` as a CLI example to the pinned DefraDB workspace. Its `capture.py` runs that prebuilt client against a temporary loopback listener. The issued parser and recorded profiles use the 48 historical bytestrings in `inputs.tar.gz`. The original Scoped producer packet 29868 retains the six profiles. Scoped packet 29903 and the independent DefraLens review 29926 identify the application and emitter inputs. The public study retains the complete wire tape, expected fields, historical emitted C and named Callgrind dumps.

On the fresh Xeon, all nine historical C units and all 18 marked instruction totals reproduced exactly. The frozen before and after compilers returned the same counts on the ordinary-loop source. On the narrow root they each used 210,934 guest instructions. The bounded C++ and Rust controls used 33,534 and 88,342. All four checked every returned field on all 48 wires. [Per-root qualification](qualification.json)
