# Additive count/resource literals

These are exactly 36 informed, postimplementation, authored and unrun rows for
the immutable Reader Source at
`7a9aa1b858579e54110695b1252e3bf868365551`. They are outside the original 20
legacy histories, 75 R1 histories and 45 refusals; none of those files was
modified. The expectations are frozen independently of the handwritten Core candidate.
This packet records no Source, Core, Reference or native behavior pass.

`cases.json` contains complete literal public, Reference and native observer
expectations, together with all 13 native argument words. Both entries receive
`[limit, mode, value]`. Provider bytes are `[2,3,5]` except the one explicit
`[64,3,5]` read-success case. All unspecified provider flags and codes are zero
or success. Every public and Reference outcome has `fault:null`; the exact
native observer schema has no `fault` field.

The expectations were derived manually from these immutable Git objects:

| Source | Blob at the pinned revision | Use |
| --- | --- | --- |
| `legacy/candidate.vive` | `6fbc7dfd41ad4511ee4bbc7a93a8075ae6209af7` | Entry domains, loop evaluation, owner lifetime, result construction |
| `legacy/observations.json` | `67ba62f24f583bbd9a7b27e1267d57ea58308568` | Independent original public Report codec, modeled traps and native observation conventions |
| `preserved/provider.vive` | `aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614` | Acquisition, retaining reads and consuming close on either ordinary outcome |

The paths in that table are relative to
`surface/tests/resources/count-iteration/`. Current `NATIVE.md`, `observer.c`,
`contract.py` and `supplement/aliases.json` were consulted only for the observer
schema, transport and publication conventions. No new handwritten Core control,
generated lowering or runtime result was inspected. No target, tokenizer or
model request ran. Python only serialized explicit row tables and reusable
literal observation shapes; it did not interpret Source or generate answers.

The 24 entry rows are 12 per export: first invalid values `4`, `6` and `64` in
their respective fields; `2^32` and `2^32+1` separately in each field; and
`UINT64_MAX` separately in each field. The other fields are zero. Entry domains
are `Count=0..3`, `Mode=0..5` and `Byte=0..63`, including the unused `early` mode.
Every row rejects before any callback, retains `[91,92,93]`, has no owner or
token, and has null open/close observations. These are raw callable `uint64_t`
inputs. They do not claim normal Source CLI acceptance of out-of-domain
literals.

The two `run` limit vectors at `2^32` and `2^32+1` repeat the earlier informed
transport supplement's inputs. They remain explicit rows in this requested
36-row packet; they are not newly independent histories or preimplementation
holdouts.

The 12 provider rows exercise these distinct Source obligations:

| Rows | Manual derivation |
| --- | --- |
| Both exports, open `Err(64)` | The selected `Code` is invalid; open refusal acquired nothing and must trigger no finalizer. |
| `run`, read `Ok(64)` | The selected `Byte` is invalid while the owner is live; cleanup consumes it once. |
| `run`, read `Err(64)` | The selected `Code` is invalid while the owner is live; cleanup consumes it once. |
| Both exports, intended close `Ok(1)` | The selected payload exceeds singleton `Done=0..0`; close has already consumed the owner, so the trap cannot close again. See the injection prerequisite below. |
| Both exports, close `Err(64)` | The selected payload exceeds `Code=0..63` after consumption; no second close is legal. |
| `run [1,5,4]`, intended close `Ok(1)` and close `Err(64)` | `ready` attempts `Small(4)` and traps before the read. Trap cleanup discards either finalizer payload, consumes the owner once and preserves the original false result. |
| `run`, read `Err(0)` plus close `Err(63)` | Ordinary zero remains the first cause: `Both(0,63)` has words `[3,0,63]`. |
| `run`, read `Err(63)` plus close `Err(0)` | Ordinary zero remains the second cause: `Both(63,0)` has words `[3,63,0]`. |

All 36 rows require adapter profile `cost-close-payload-v1`. That profile is
specified but has no adapter source pin or qualification result here. All false
callable outcomes retain all three caller sentinels. A successful
`Both` publishes the Report tag and both causes. A consumed close, including an
ordinary refusal or a malformed selected result, has one close attempt, one
physical finalization and final liveness zero. No row permits a second close.

The native literals describe the real-file observer's required behavior;
Reference literals contain only `inputs`, `ok`, `words` and `fault`. Reference
agreement establishes no physical file event, finalization or token identity.
With no callback, open and close fields remain null, rather than invented zero
events. A refused open records `0 -> 0`. Successful acquisition records
`0 -> 1`, each read observes `1`, and consuming close records `1 -> 0` with
token 1. The exact-file identity field is true only when an actual read or close
has checked the acquired file and token.

The adapter qualification prerequisite remains open. Current `observer.c` and
the existing scripted Reference raw-close success leaf assign successful close
data to zero regardless of `close_code`. Thus
`close_refused=false, close_code=1` cannot inject success payload 1. The two
selected-close literals intentionally require the malformed `Done(1)` trap;
executing them with the unchanged observer would instead expose ordinary
`Ok(0)`. The third affected row is already a condition trap, so its final JSON
cannot distinguish discarded success payload 0 from discarded payload 1.
Root will add `cost-close-payload-v1` using a separate thin native adapter for
the REPORT ABI: rename `vloop_close` through a CPP include of the unchanged
legacy observer, call that physical base close, then on success assign
`controls[CLOSE_CODE]` to the result data. Physical effects and ordinary status
remain unchanged. The separate scripted Reference profile extends only the
raw-close success set-data leaf. Preserve the original observer and Reference
helper bytes, their default semantics, the original 20 rows and the 13-word
transport. Both adapters must independently qualify and be pinned before any
of these 36 Source/Core native or Reference rows can be scored. No adapter pin
or qualification result has been established here. This is an injector
prerequisite, not evidence that either target passed or failed.

Final output and lifecycle observations have further limits. Some private
guard placements are indistinguishable when no intervening callback or public
write differs. A malformed selected read guard could move among private
operations before the same close and still produce identical final JSON.
Malformed selected close traps and earlier traps can also share the same
`open:ok, close:ok` event sequence. Those claims require separate inspected
product structure or stronger observations. This packet does not establish
general control-flow equivalence, native refinement, broad resource semantics,
performance, source costs or whole-agent efficiency.

Only JSON/schema, coverage, explicit argv and cross-field self-consistency are
reviewed here. No runtime result is recorded or inferred from those checks.
