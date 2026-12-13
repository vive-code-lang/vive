# Returning a sealed writer outcome

The [client](client.vive) passes a sealed writer outcome to the
[policy](policy.vive). Neither module may construct the variant. The
writer owns its constructors. A successful relay returns the same
nominal type with its selected payload. A refused gate consumes the
selected owner through the [terminal operation](../../match-return-arms/owning-candidate.vive).
The caller keeps the outcome if a later argument refuses before
`p.finish` takes it.

If you omit `move` in `p.relay(move report, gate)`, the compiler
shows the parameter as `take report:WriteState`, locates the declaration
and suggests `move report`. The type uses the caller's visible names
even inside a generic argument.

After building Vive, run

```sh
python3 -m unittest surface.tests.component.test_public_envelope_returns
python3 -m surface.tests.envelope_cases
```

The two scalar observers expose the terminal code and a success bit.
They use an imported relay and a private forwarding helper. The replay
uses the thirteen original publications and six
[returned-call publications](../public-envelope-call-returns/CASES.json)
for each observer. Reference receives scripted foreign replies. C checks
the original [file and event observations](../incoming-owning-sums/EXPECTATIONS.json)
and the output on both exits. The host and allocator remain trusted.
These finite checks exclude arbitrary schedules and failures outside
the recorded histories.

## Earlier qualification

The following notes describe the [original draft and runner](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/public-envelope-returns).

A Source helper may take and return the exact same public stored nominal while
remaining private or becoming a public library function. Checked nominal mapping,
formal origin, one take, scalar work, visibility and finalizer authority still apply.

```vive
pub relay(take report:w.WriteState,gate:Guard)->w.WriteState {
  checked:Tiny := Tiny(gate);
  return report;
}
```

[S-MODULE-020](../../../spec/SPEC.md#s-module-020) defines the bounded profile.
The shared writer policy is used by two importing scalar clients; a separate
client-local helper stays private. Public-nominal direct returned Source calls,
constructors, inferred results and native owning entries remain closed.

The frozen [packet](CONTRACT.md) precedes implementation. Its baseline passes15
expected statuses, including a distinct private-import refusal. The first33-method
run failed on test-harness import-directory/root-name assumptions. Test-only
`6c49d1297` fixes those; corrected33 passes using tools from `9d5c39fa4`.

At `e7be1a941`, all629 runtime statuses match:615success,10missing-trust refusals
and4public native-entry S_ENTRY refusals. Main104 Reference/208native observations
and separate local6/12 agree with exact reused actor outputs. The
[guarded host](OBSERVER.md) preserves the four-input ABI and complete actor JSON;
process exit checks its output canaries. Twenty executable ELFs were retired
(614400 allocated bytes). Full2856 tests pass at the same pin. A later ports-only
merge retains separate33-focused and new AdlerCore admission results.

[Verified evidence](../../../../docs/research/results/public-envelope-returns-linux-20261117.json)
retains original failures, corrected checks, full receipts and exact inputs. Gate1
traps happen before finish even for old post-match row IDs. Repetitions are not new
histories; finite actor counts do not establish helper-entry timing, allocator/OS
generality, a native theorem, deployment performance or whole-agent token gains.

The [stored-payload causal correction](../../../../docs/research/stored-payload-guard-correction.md)
supersedes historical Code64-before-helper descriptions in the frozen packet,
receiver prose and retained result metadata. Recorded words, actor effects,
statuses and qualification counts are unchanged; opaque stored transfer itself
does not refine selected scalar fields.
