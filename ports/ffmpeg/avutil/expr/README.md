# FFmpeg expressions

The seven public functions in `libavutil/eval.h` use the same Surface parser and evaluator when FFmpeg is configured with `--enable-libvive-expr`. Applications continue to pass FFmpeg's opaque `AVExpr *`, native function pointers, and caller-owned constant arrays.

[Lexing](lex.vive) removes whitespace, recognizes names and numeric suffixes, and captures a custom function at parse time. A user constant can shadow a built-in constant. A built-in function takes precedence over a custom function of the same name. [Parsing](parser.vive) builds a packed tree using the pinned grammar, including left-associative powers, the sign of a decibel literal, and both depth limits. Each node records its operation, children, literal or sign, and optional binding.

[Evaluation](evaluate.vive) chooses when to visit each child. This preserves lazy branches, repeated evaluation, callback order, and persistent `st`/`ld` state. Each tree owns ten variables and ten [SFC64 generators](random.vive). Taylor series and root finding reuse the same evaluator and restore the variable they borrow. [Occurrence counts](count.vive) accumulate into the caller's counters and preserve the upstream traversal rule for nested functions of the same arity.

[Arithmetic](arithmetic.vive) uses the calling thread's floating-point environment. Remainder includes the complete subtraction of a product in one native expression. Interpolation and Taylor accumulation likewise preserve where the C compiler may contract multiply and add. The [C adapter](expr_vive.h) provides FFmpeg allocation and logging, C string and callback access, native ABI conversions, and libc/libm calls. The parsed program owns its captured function entries independently of the name and function tables that the caller supplied.

Run `make fate-eval` in a configured FFmpeg build for the upstream expression reference. Compare two registered builds using the public client:

```sh
python3 ports/ffmpeg/avutil/expr/check.py --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-expressions
```

The client compares literal values and tails, accepted and refused programs, diagnostics, nested counts, callback replacement and re-entry, and successive evaluations on one tree. Seeded numerical cases exercise cancellation, signed zero, NaN payloads, and the retained random state. The historical [expression and GEQ study](../../../../benchmarks/studies/ffmpeg/reservation_products/filters/expressions/README.md) preserves the earlier bounded implementations and measurements.
