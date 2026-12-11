# Run the standalone numeric control

Use `./vive numeric` with an arithmetic source file to experiment with checked integers and inferred numeric domains. This Python frontend emits C directly. If an older script calls `./vive check`, `api`, `run` or `build` on a numeric control, insert `numeric` before the command. Keep the source and options. Without `numeric`, the launcher uses the [Vive compiler](../surface/BUILDING.md#choose-the-entry-point).

## Run the sum of squares

Start at the repository root. Checking a file and inspecting its API use the Python 3 standard library. Running it also needs Clang on Linux. The [example kernel](../examples/domains/kernel.vive) takes an integer `n` from 0 through 10,000 and adds the squares of the integers from 0 up to, but excluding, `n`.

```sh
./vive numeric check examples/domains/kernel.vive
./vive numeric run examples/domains/kernel.vive --input 10
```

`check` returns JSON with `"ok": true` and the inferred contracts. `run` reads the source once, checks the entry and input, then compiles that program into a shared library and calls `kernel(10)`. Look for `"result": 285`, the sum of the squares from 0 through 9. The `artifact` field points to the library in `experiments/out/`. Use `--entry NAME` to call another function with one integer parameter and an integer result. In a file that declares domains, the entry must be public.

## Read the inferred contracts

<!-- vive:run -->
```sh
./vive numeric api examples/domains/kernel.vive
```

The kernel declares `domain Count = 0..10000;` and `domain Total = 0..333283335000;`. Both endpoints are inclusive. The public signature `kernel(n: Count) -> Total` fixes the input and output contracts. Follow the `functions` entries in the JSON to see how the checker uses that signature.

| Source expression | What the checker infers |
| --- | --- |
| `i < n` | The loop index `i` has the same domain as `n`, so its initial `0` has type `Count`. |
| `return total` | The accumulator `total` has the declared result domain `Total`. |
| `total + square(Total(i))` | `Total(i)` explicitly converts the index. The helper takes a `Total` and returns a `Total`, so its multiplication uses the larger range. |

`public_interface` contains `kernel` and the domains used in its signature. Changing a public bound changes `interface_fingerprint`. Editing the body of `square` while preserving the public contract leaves that fingerprint stable.

For your own file, declare domains before functions and annotate each public parameter and result. Each private helper has one signature shared by all its callers. If uses leave a type ambiguous (`E0302`), annotate the helper or local. If two named domains meet in an expression (`E0303`), choose the domain for the operation and convert the operand explicitly, as in `Total(i)`. Files without domain declarations use the [explicit `i64` and `bool` subset](../examples/prototype/branch.vive) with annotations on every function signature.

## Find where a range check fails

With `--input 10001`, `run` exits with status 1 and writes diagnostic `E0304` to stderr because the input exceeds the upper bound of `Count`. The same code identifies an out-of-range literal used as a domain value during `check`.

Once execution begins, a failed range check traps in the compiled code. Checks apply to incoming domain values, conversions and intermediate arithmetic results in every build profile. For example, with `n = 1` in a domain from −7 through 7, `(n + 7) - 7` traps at the addition because 8 exceeds the upper bound. Converting the result afterwards would be too late. In the kernel, converting `i` *before* squaring lets the square exceed 10,000.

- The [channel example](../examples/domains/channel.vive) increments only when the input is below 255. Saturation at 255 comes from the branch. A bound such as `0..255` still uses a signed 64-bit integer at the call boundary.
- The [counter example](../examples/domains/counter.vive) uses `wrapping_add` for addition modulo 2⁶⁴. It accepts the full signed 64-bit range, as required by this operation.
- Signed division truncates toward zero. In this control, both division and remainder trap for a zero divisor or for the signed 64-bit minimum paired with −1.

## Build a native or WebAssembly artifact

```sh
./vive numeric build examples/domains/kernel.vive --target native
./vive numeric build examples/domains/kernel.vive --target wasm
```

Native builds produce a Linux shared library (`experiments/out/kernel.so`). WebAssembly builds produce a bare module (`experiments/out/kernel.wasm`) and require a Clang with the `wasm32` target and a linker. The driver selects `wasm-ld` from `PATH` and tells Clang to use that executable. If `wasm-ld` is absent, the driver looks for `rust-lld` in the installed Rust toolchain. Both builds report the generated C path, artifact path, byte count and exports. Use `-o PATH` to choose a destination. The default `size` profile selects the smallest linked native candidate from `-O3`, `-Os` and `-Oz`, and uses `-Oz` for Wasm. The other profiles are `dev` and `speed`.

Domain programs export their public functions by default. The compiler prefixes exported function names with `bl_fn_` for its integration fixtures. To call the Wasm kernel from Node.js, pass its 64-bit argument as a `BigInt`. This prints `285`.

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const bytes = await readFile('experiments/out/kernel.wasm')
const { instance } = await WebAssembly.instantiate(bytes)
console.log(String(instance.exports.bl_fn_kernel(10n)))
JS
```

## Check a frontend change

For parser, inference and diagnostic changes, run the [frontend tests](../tests/test_numeric_domains.py) with Python alone.

<!-- vive:run -->
```sh
python3 -m unittest discover -s tests -p test_numeric_domains.py
```

For generated-code changes, run `python3 scripts/verify_domains.py` on Linux with both build targets and Node.js available. The [differential check](../scripts/verify_domains.py) compares arithmetic, conversions and traps with an independent oracle across all three profiles. Expected native traps must terminate with `SIGILL` or `SIGTRAP`. The check writes scratch under `experiments/out/domain-verification/` and prints a JSON report with the revision and artifact sizes.

The broader `./vive verify` also checks the original arithmetic fixtures, resource fixtures and atlas. It prints one JSON summary with the domain check counts under `domain_frontend`. Both commands leave the historical reports in `docs/vive/results/` unchanged. To save a new report, redirect either command’s output to a file of your choice.

```sh
python3 scripts/verify_domains.py > domain-report.json
```

To replay the Wasm checks without rebuilding, keep those modules in place and run the [checker](../experiments/wasm-check.mjs) on the saved cases.

```sh
node experiments/wasm-check.mjs experiments/out/domain-verification/wasm-fixtures.json
```

The [parser and C backend](../experiments/compiler.py) call the [domain inference and lowering pass](../experiments/domain_frontend.py) for files with domain declarations. The [original domain milestone](vive/18-domain-frontend.md) records the design decisions and measurements that motivated this control. To compare kernel sizes across build profiles, run the `size` probe in the [experiment guide](../experiments/README.md).
