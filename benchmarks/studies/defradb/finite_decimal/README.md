# Finite binary64 JSON rendering

`./benchmarks/bench study defradb-finite-decimal-instructions` renders the first 64 inputs of the W23 marked corpus. It compares the complete JSON spelling, including sign, exponent and every significand digit, against the original Go output. It then counts the formatter calls under Callgrind. Each GCC 13 or Clang 18 executable contains both the checked two-digit-table formatter and the C++ control. A command-line argument selects the implementation inside the same linked image.

`--original` runs the original C measurement client. It reads the full 200,914-row bit-pattern and JSON-token stream, selects every 49th finite value and stops at 4,096. Collection covers formatting and the original length-plus-final-byte result. Input selection and the complete-string checks run outside that region. All four original processes printed `4096 294098`. Supply an existing full stream with `--tokens FILE`, or let the original input generator and Go JSON oracle recreate it. `--history` reads the four original instruction counts. The default needs the Linux compiler toolchains, Lean 4.19, Valgrind and a prepared or buildable Core issuer. The fresh full Go stream also needs Go.

The checked port comes from application revision `26a23e97a` and library `36970dc42`. The original C++ service formatter at `d70f45239` uses `std::to_chars` to produce the shortest significand and applies the Go JSON notation cutoffs. The public issuer at `b7e2a5b7a` plus the retained runtime and Lake changes reconstructs the measured compiler. On the Xeon host it reissued the original 52,670-byte C export and both complete original formatter executables byte for byte. A fresh Go 1.27.3 oracle reproduced the complete retained stream. The original Go 1.26.7 and 1.26.10 checks covered 200,850 finite outputs, with separate halfway and Reference comparisons. Those broader checks measure correctness.

| Full 4,096-call region | Original C++ | Checked Vive |
| --- | ---: | ---: |
| GCC 13 guest instructions | 3,243,095 | 2,911,385 |
| Clang 18 guest instructions | 3,198,065 | 3,193,041 |

The source-built and reopened executables both reproduced these totals. These counters cover finite rendering inside the service. HTTP, database operations and parsing happen outside the measured calls. [Original source and instruction counts](original.json) · [Source-built Linux qualification](qualification-linux.json)
