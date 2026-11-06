# Checked count loops

`for i in 0..n { ... }` captures its endpoint once and visits the indices
before it. The index inherits the endpoint's exact nominal domain and is
immutable. `continue` advances once; `break` and return bypass advancement.
Ordinary guards and lexical shadowing remain checked.

```vive
domain Count = 0..4;
domain Total = 0..6;

pub sum_before(n:Count)->Total {
  total := 0;
  for i in 0..n { total = total + Total(i); }
  return total;
}
```

Try the [complete example](../../spec/examples/count-iteration.vive) from the
repository root:

```sh
./surface/vive check surface/spec/examples/count-iteration.vive
./surface/vive run surface/spec/examples/count-iteration.vive --entry sum_before --inputs '[4]'
```

The result is six. The normal scalar and existing read-only-host profiles
admit this statement. Resources, failure scopes and builtin Bytes/Words mixtures
remain excluded. A scalar domain named Bytes or Words keeps its normal nominal
meaning. An index/count comparison never proves host-storage validity.

## Independent full-flow result

The latest completed run uses Source `9c49a7393` and actual Core tools built at
`0e10d74fa`, following the D89/C100 interface update. Its entire Core source tree
matches that build. The earlier Source `376cc4d51` / Core `179578946` run remains
a separate receipt. Newer optimizer-tool commits are not relabeled into either run.

| Gate | Observed scope |
| --- | --- |
| Frozen behavior | 60 distinct histories, candidate and separately authored while control |
| Source and APIs | 18 checked contexts, 38 full/selected API replies |
| Checked Core | 40 admitted units and complete declaration/source snapshots |
| Reference | 228 compiled scalar calls plus eight host tapes with 12 observations: 240 total |
| Native Rust | 480 observations, both call styles and O0/O2 |
| Rejections | 35 original refusals plus two unsupported-division controls |
| Process evidence | 1,064 actors and 6,402 Git operations |
| Cleanup | All 80 binaries retired; no output remains; 297,394,176 allocated bytes recovered |

An independent review restated every literal, reconstructed actor/guard order,
checked APIs, ABI masks, complete source closures, input-only observers and
maps, and inspected all 263 retained physical files. The false-count/empty-host
case returns its ordinary error instead of acquiring an unchecked bounds fact.
The [latest exact raw receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-count-iteration/runtime-core-0e10.json.gz),
[earlier receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-count-iteration/runtime.json.gz)
and [scope summary](../../../docs/research/results/surface-count-iteration/summary.json)
retain the actual inputs, streams, provenance and cleanup records.

Scalar Reference uses Core's existing compiled word-entry command and observes
only status/result. Host tapes retain their distinct fault/custody/allocation
fields. Native observers check results, unchanged inputs and allocation method
attempts. These fields are not interchangeable or a general no-allocation proof.

## Compiler envelope and retained failures

Rust builds explicitly use `RUST_MIN_STACK=16777216`. This compiler-thread
setting is part of the qualified envelope, not a measured memory cap or an
application runtime dependency. The original unqualified stack attempt crashed
before its first native observation. Its generated Core, map, Rust and observer
are byte-identical to the successful first unit; the program was not replaced.
[Failure and explicit probe](../../../docs/research/generated-control-depth.md) ·
[Core issue #304](https://github.com/vive-code-lang/vive/issues/304)

The current C-backed Rust interface passed the same 480 observations on Linux with the default compiler stack at O0 and O2 on rustc 1.87 and 1.99. [Linux replay and compile costs](../../../benchmarks/results/2026-11-06-core-followups/README.md#rust-default-stack-compilation-on-linux)

The [fixture corrections](CORRECTION.md) separately preserve the unsupported
division pilot and zero-actor legacy-import prerequisite. Original answers stay
unchanged. Three division runtime predictions remain deferred. A private large
interpreted Reference pilot also timed out; its caller did not retain streams,
so it is only a limited development observation. The completed scalar route
uses the existing compiled Core evaluator without changing fuel or answers.

## Reproduce and extend

Read [the intended contract](CONTRACT.md), [frozen cases](cases.json),
[refusals](rejections.json) and [receiver](runtime.py). Use the receiver's
`--help` for explicit source and actual tool-build pins. It requires clean,
matching execution inputs and a fresh ignored artifact directory. Missing tools,
failed stages and timeouts cannot become passing results. Runtime outputs are
retired after their final consumers; raw evidence stays outside them.

MAX32 is a first-trip/entry witness, not billions of iterations or a final-latch
test. Observable effectful endpoints, resource/span composition and broader
profiles need separate contracts. Default-stack compilation, native refinement,
performance, deployment size, matched source costs and the minimum 2× whole-agent
gate remain open. This functional result establishes none of those claims.
