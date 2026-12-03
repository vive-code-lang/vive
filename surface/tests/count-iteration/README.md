# Checked count loops

`for i in 0..n` reads `n` once, then visits indices from zero up to the captured endpoint, exclusive. Assigning to `n` inside the body leaves the number of iterations unchanged. The index inherits the endpoint's nominal domain and is immutable. A `continue` advances it once. A `break` or `return` leaves the loop immediately. [Iteration rules](../../spec/SPEC.md#s-iter-001)

From the repository root after `./dev build`, run the example. With endpoint 4 the body adds 0, 1, 2 and 3, so the result is 6. [Source](../../spec/examples/count-iteration.vive)

<!-- vive:run -->
```sh
./surface/vive run surface/spec/examples/count-iteration.vive --entry sum_before --inputs '[4]'
```

```json
{"value":6,"status":"ok"}
```

Run the count-loop unit tests to exercise endpoint capture and control flow.

```sh
python3 -m unittest surface.tests.unit.test_count_iteration
```

## Reproduce and extend

Choose the test by the operation inside the loop. From the root, run `python3 -m unittest` followed by the module in the middle column. [Test setup](../../TESTING.md)

| Behavior | Current test module | Fixture |
| --- | --- | --- |
| Endpoints through the full unsigned word, including early exits near the maximum | `surface.tests.component.test_full_word_counts` | [Full-word cases](full-word/README.md) |
| Byte reads under a captured endpoint | `surface.tests.component.test_count_bytes` | [Byte cases](bytes/README.md) |
| Reads through a word span or a helper window | `surface.tests.component.test_count_words` | [Word cases](words/README.md) |
| Acquiring or transferring a resource in the loop body | `surface.tests.component.test_iteration_local_transitions` | [Current custody rules](../../spec/SPEC.md#s-iter-004) |

A count bounds the index relative to its endpoint. Each reached read still checks the actual span. An endpoint larger than the span can succeed on an early return and trap on a later read. A loop carrying owners must account for the live duties on every back edge and exit.

## Independent full-flow result

The original corpus pairs 60 manual histories with separately written `while` controls. The receiver checks emitted Core, then runs Reference and native Rust with both call strategies. Source `9c49a7393` with tools built at `0e10d74fa` produced 240 Reference and 480 native observations. The MAX32 case exits after its first trip. The `376cc4d51` / `179578946` run has a separate receipt. [Frozen contract](CONTRACT.md) · [Cases](cases.json) · [Refusals](rejections.json) · [Receiver](runtime.py) · [Run summary](../../../docs/research/results/surface-count-iteration/summary.json)

## Compiler envelope and retained failures

The original Rust compiler crashed before the first native observation when compiling one generated unit. The successful replay set `RUST_MIN_STACK=16777216` for the compiler thread. A separate Linux run of the C-backed Rust interface passed the 480 observations with the default stack on rustc 1.87 and 1.99. [Failure and probe](../../../docs/research/generated-control-depth.md) · [Linux replay](../../../benchmarks/results/2026-11-06-core-followups/README.md#rust-default-stack-compilation-on-linux) · [Fixture corrections](CORRECTION.md) · [Full study, receipts and tool pins](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/count-iteration/README.md)
