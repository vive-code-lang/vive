# Mixing Surface and Core in one package

Can you move one procedure from Surface to Core while preserving its callers, its results and the instructions they execute? The UTF-8 study keeps a Core caller and a Core validator fixed and changes the language of the policy between them. The [package guide](../../core/design/packages.md#mix-surface-and-core-procedures) shows how to build a mixed module today. The [complete original design](https://github.com/vive-code-lang/vive/blob/848c53d6195705c41ea537d2e7fb3b7c1e00c814/docs/research/surface-core-interop.md) preserves the proposed syntax, alternatives and qualification plan.

## A real starting point

In the [November 15 prototype](https://github.com/vive-code-lang/vive/commit/96305ab3f758ffce8732705736c37bb88048b379), the build emitted the Surface policy as a named Core procedure. A handwritten Core caller imported that file. The policy borrowed the caller's bytes, called the Core validator and converted its outcome to a Boolean. The [package test](../../core/tests/integration/packages/mixed_oracle.py) now connects these procedures through a shared declaration in a module.

```text
Core accept  ── borrowed bytes ──►  Surface valid  ── same view ──►  Core scan
             ◄── Boolean word ───                 ◄── Ok(length) or Err(prefix, step)
```

| Input bytes | Validator observes | Caller receives |
| --- | --- | --- |
| Empty | Valid empty text | Success, value 1 |
| `41 c3 a9` | Valid `Aé` | Success, value 1 |
| `c3 28` | Invalid continuation byte | Success, value 0 |

On the last input, the validator takes its refusal exit. The policy handles that exit and returns `false`, so the caller's result slot contains zero on **success**. The prototype's Reference and native executions gave these results with either policy body.

## What an author writes

The `utf8` case in the [integration test](../../core/tests/integration/packages/mixed_oracle.py) constructs a package with a `text` module. Its interface declares `Word` as the full unsigned word domain and gives `scan` two possible outcomes.

```text
sum Scan { Ok(Word), Err(Word,Word) }
scan(view src:Bytes) -> Scan exits ok(valid) = Ok(valid), err(valid,error) = Err(valid,error);
pub valid(view input:Bytes) -> Bool;
```

The module's manifest names the shared interface and the files containing its Surface and Core bodies. The test switches from `policy.vive` in the `surface` list to `policy-core.vive` in the `core` list. Both implement `valid`. The client still calls `text.valid` and the host still enters through `vive_accept_utf8`. To try the same switch with checked-in files, open the [packet module](../../core/tests/integration/packages/mixed/vive.toml) and compare its [Surface policy](../../core/tests/integration/packages/mixed/policy.vive) with its [Core policy](../../core/tests/integration/packages/mixed/policy-core.vive).

## What a call means

In the declaration above, `valid` inside the exit clauses names the validator's output slot. On success, it holds the length. On refusal, it holds the valid prefix and the `error` slot holds the step. The caller can read only the slots declared live on its selected exit. The Surface policy matches the resulting constructor. The Core policy branches on the exit directly. Both yield the Boolean word that the outer caller expects. See the [validator](../../core/std/utf8.vive) and the [Surface library](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/utf8.vive).

The package fixture gives both fields the full `Word` domain. The standalone Surface library in the replay below bounds the error step to `0..3`. Its handwritten Core control therefore checks `error <= 3` before producing zero. Matching the declared ranges matters when comparing implementations. For calls carrying ownership, see how the interface [represents live slots and loan origins](../../core/design/checked-declarations.md).

## How the compiler builds it

The [package driver](../../core/design/packages.md) resolves each declaration to its defining body and checks the physical inputs and exits. It lowers the Surface policy into the same Core graph as the authored caller and validator. Reference interprets the checked program. Native compilation plans the reachable workers, emits C and invokes the C compiler. The host ABI applies at the exported entry. Inside this package the language transitions are calls between Core procedures. See [package admission](../../core/Vive/Compiler/Package/Admission.lean) and the [worker ABI](../../core/Vive/Compiler/Package/ABI.lean).

### Separate compilation and edits

A compiled package can publish its interface, selected bodies and target-specific objects. A consumer using an object-only import needs a compatible object. A consumer that uses the policy's body during optimization also depends on that body. The [artifact guide for packages](../../core/design/packages.md#what-a-library-publishes) explains what is available at each boundary. The [rebuild measurements](../../benchmarks/results/2026-11-15-mixed-packages/README.md#compiler-and-rebuild-costs) show exactly which frames and objects were reused when the packet policy moved.

## What zero overhead means

Compare the same entry, inputs, declared ranges, visible bodies, target and flags. In the original UTF-8 study, Apple Clang 21.0.0 on an M5 Max at `-O3` without LTO produced identical object files for the Surface and handwritten Core policies, including all 1,212 instruction bytes. That result applies to the three-procedure call chain at the [recorded revision](https://github.com/vive-code-lang/vive/commit/96305ab3f758ffce8732705736c37bb88048b379).

## Delivery and qualification

The [November 15 package study](../../benchmarks/results/2026-11-15-mixed-packages/README.md) used a separate four-byte packet reader to measure source packages, archives with bodies and object-only archives. For each placement on the M5 Max and Xeon 8573C, changing the policy's language produced identical linked instructions. The report records paired runtime measurements, compiler latency and rebuild work for each placement. The [UTF-8 package case](../../core/tests/integration/packages/mixed_oracle.py) checks both policy implementations on the three inputs above and on complete and truncated four-byte characters after a 31-byte ASCII prefix.

## Replay the existing route

To reproduce the standalone comparison, install the [pinned Core toolchain](../../core/README.md#try-it) and a system Clang, then run `./dev build` from the repository root. Run the following blocks in order in the same shell. The first emits the Surface policy and writes a caller into a fresh temporary directory.

```sh
work=$(mktemp -d)
./surface/vive emit-core-export surface/std/utf8.vive \
  --entry valid --export-name policy_valid \
  --core-library core/std/utf8.vive --output "$work/policy.vive"
cat > "$work/client.vive" <<'VIVE'
import policy.vive
proc accept in input:bytes out?:word ok = out err =
  call policy_valid input out ?
  return ok
end
VIVE
```

Keep the provider import from the emitted file and supply the equivalent Core policy. The second caller differs only in its import.

```sh
head -n 1 "$work/policy.vive" > "$work/control_policy.vive"
cat >> "$work/control_policy.vive" <<'VIVE'
proc policy_valid in input:bytes out?:word ok = out err =
  locals valid?:word error?:word
  call utf8_validate input valid error -> yes no
yes:
  set out 1
  return ok
no:
  le error 3 ?
  set out 0
  return ok
end
VIVE
sed 's/import policy.vive/import control_policy.vive/' "$work/client.vive" > "$work/control.vive"
```

Probe both callers on all three inputs and save the generated C. Read `reference` and `native` in each JSON report. Both should have `status` equal to `ok` and results `1`, `1`, `0` in order for each caller. The `match` field compares the two executors on that input.

```sh
for name in client control; do
  for input in hex: hex:41c3a9 hex:c328; do
    core/.lake/build/bin/vive opt probe "$work/$name.vive" accept \
      --save-c "$work/$name.c" -- "$input"
  done
done
```

Finally, compare the two optimized objects on your target. Feed both C sources to Clang through standard input so their source names agree in the object metadata. An ELF symbol table can otherwise record `client.c` in one file and `control.c` in the other.

```sh
for name in client control; do
  clang -std=c11 -O3 -I core/runtime -x c -c - -o "$work/$name.o" < "$work/$name.c"
done
cmp "$work/client.o" "$work/control.o"
```

A silent `cmp` with exit status zero means the complete objects are byte-identical. If they differ, inspect the instruction sections and compiler version alongside the six semantic results. The generated sources and objects are in `$work` for inspection. Remove that directory when finished.
