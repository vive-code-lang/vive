# Native observation for count/resource fixtures

This authored test observer measures actual files, tokens, callbacks and caller
outputs. It is separate from the frozen expectations and scripted Reference
model. Its production qualification is pending; authored source alone is no
native correctness or performance result.

## Three explicit callable ABIs

Define exactly one macro when compiling the observer alongside the actual
generated callable C. The source rejects zero or multiple selections.

| Compile-time selection | Exact `vive_loop` declaration |
| --- | --- |
| `VIVE_OBSERVER_REPORT` | `bool vive_loop(uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*,uint64_t*)` |
| `VIVE_OBSERVER_PREHEADER` | `bool vive_loop(uint64_t,uint64_t,uint64_t,uint64_t*)` |
| `VIVE_OBSERVER_M1` | `bool vive_loop(uint64_t,uint64_t*)` |

Each selection makes a direct, correctly declared call. There is no cast or
generic incompatible function-pointer call. Actual Core export declarations
must be checked separately before selecting a macro. Both the Reader `vloop_*`
and M1 dependency's `vexit_*` foreign names have exact typed callback definitions
over the same observed state. An unexpected M1 callback remains observable.

The CLI receives the public inputs first, then the existing ten provider words:

1. `open_refused` (0 or 1).
2. `open_code`.
3. `read_error_at` (one-based read-attempt index; 0 disables injection).
4. `read_code`.
5. `close_refused` (0 or 1).
6. `close_code`.
7. File byte count (0 through 3).
8. First byte.
9. Second byte.
10. Third byte.

All supplied words, including unused byte slots, must be nonempty ASCII decimal
digits in uint64 range. Signs, whitespace, trailing characters and overflow
are rejected with exit 2 before entering the callable. Leading zeroes are
permitted. Each byte slot must fit 0 through 255; unused slots conventionally
contain zero. Error words are not restricted to Source Code's range: ordinary
error0 and malformed payload64 must reach the actual checked program.

## Measured observations

The single stdout JSON object has this common shape:

```json
{
  "ok": true,
  "words": [],
  "outputs_before": [],
  "outputs_after": [],
  "events": [],
  "acquisitions": 0,
  "read_attempts": 0,
  "close_attempts": 0,
  "finalizations": 0,
  "live": 0,
  "physical": {
    "live_before_open": null,
    "live_after_open": null,
    "live_at_each_read": [],
    "live_before_close": null,
    "live_after_close": null,
    "read_and_close_use_exact_opened_file": false,
    "logical_native_token": null
  }
}
```

This is a **field/schema illustration**, not an expected runtime row.
`outputs_before` is captured from the actual caller output places initialized
to `[91,92,93]` or `[91]`. `outputs_after` always reports every actual output
place, even after a false return or an unexpected partial write. `words` reports
those words only for a true callable result and is empty for false. The observer
does not decode Report tags, validate success payloads, invent a `fault:null`,
or turn a process/host failure into a Source trap. Receivers must compare these
raw words and physical observations to the frozen literals.

Counters and event strings are produced only by actual callbacks:

- A successful open creates, writes and positions a real temporary file, then
  publishes token1 and increments acquisitions. An ordinary refused open writes
  its exact error word, creates no file and publishes no handle/token.
- Every read attempt records liveness and verifies both the received opaque
  token and the exact still-live `FILE*` returned by that acquisition. Injected
  errors count once and do not advance the file. Actual EOF is `read:err:0`.
- Every close verifies that same token and physical file, records liveness,
  calls `fclose` once and increments finalizations only after it succeeds. It
  consumes the file on both ordinary outcomes. An ordinary close refusal then
  publishes its exact error word, including zero or64, without reopening or
  retrying. This permits separate tests of selected-error guarding and modeled
  trap-cleanup payload discard.

Liveness is integer0/1 derived from the real open/closed FILE lifetime. Open
fields are null if no open callback occurred; close fields are null if no close
occurred. Refused open records before0/after0. The per-read list has one measured
entry per read attempt. `live` records state immediately after the callable.
The identity field becomes true only after at least one read or close checked
the actual acquired file and token; it is false when neither occurred. A token
is reported only after actual acquisition, including after a successful close.
No dangling `FILE*` is read or compared after `fclose`.

## Finite limits and failure behavior

This observer supports one callable invocation per process, at most one open
attempt, at most three seed bytes, six read attempts and eight total provider
events. These finite capacities cover the separately frozen runtime rows; they
are test-harness limits, not language limits or general resource semantics.
An unexpected second open, excess callbacks, invalid pointer/token/file
identity, repeated close, real file I/O failure or stdout failure prints a
diagnostic to stderr and aborts. Such a process failure must remain a failed
observation. The harness must not coerce it into a false callable result.

No observer cleanup occurs before the complete JSON is written and flushed.
If the program leaked its file, that report retains `live:1`, zero finalizations
and absent close observations. A later observer-only `fclose` bounds the test
process's footprint without changing the published observations; it is not
counted as a provider close or successful resource settlement. A leak remains
a receiver failure even if this last cleanup succeeds.

Before qualifying a generated client, check its actual Core ABI and full provider
closure, select the matching observer macro, then compare every returned word,
output place, event and lifecycle field to the independent contract. Test parser
and callback failure controls separately. A missing stage or process failure
cannot become a Source trap or successful observation.

## Reproduce the independent observer controls

```sh
python3 surface/tests/resources/count-iteration/observer_controls.py \
  --artifacts "$PWD/.local/count-resource-observer-controls-01"
```

Use a fresh ignored directory for each attempt. This Linux-only manual runner
requires `/proc`, a compatible C compiler and linker `--wrap` support. It checks
139 independent C-stub cases across all three ABIs at O0/O2, five invalid macro
configurations, and nine additional libc observations of actual descriptor
closure and publication order. The deliberate leaked file remains visible in
the JSON before observer cleanup. These are observer controls, separate from
generated Surface/Core qualification.

Expectations and exact source texts are saved before commands run. Receipts
retain target and launcher argv, actual streams, return codes, first failures
and output retirement. A child exec lowers only its own core-dump limit; the
reviewed process helper handles timeout groups and partial output. Every output
is checked for ownership and active consumers before retirement. Failed or
missing stages cannot yield a passing receipt. Earlier private development's
diagnostic assertion mistake remains separate from this runner's new execution.
