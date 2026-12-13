# Settle each owner a call returns

In the [current example](settle.vive), `repack_ok` and `repack_error`
consume an owner and return its handle in a fresh resource. Writing
`invoke … either` does not discharge that new resource. Match the
appropriate exit and consume what it returns. A scalar cleanup result,
including the value 5 returned by `payload_stop`, can be ignored.

```sh
./vive run surface/tests/resources/finalizer-owned-results/settle.vive recover
python3 -m unittest surface.tests.component.test_finalizer_owned_results
```

The example returns 100, the original handle. The tests check both
live-owner refusals and compare the four direct or refused calls with
the original [literals](CASES.json) and [C observer](host.c).
This handle is a scalar in a private resource. The tests model no
external allocation or host finalizer.

## Earlier qualification

The [draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/finalizer-owned-results)
below use a designated finalizer. In the current example, the refusal
handler explicitly calls the terminal while it holds the resource.

A designated `using` finalizer must consume its input without returning another
owned duty on either Result arm. Explicit owner-producing operations remain legal;
call, match and settle them with a separate non-owning terminal. Supported copyable
payloads remain legal. This does not impose S-OWNER-016's stricter scalar terminal
map on all cleanup functions.

The frozen [four-case packet](CONTRACT.md), [literal oracle](CASES.json) and
[additive migration](ADOPTION.json) retain their original forecasts. Old tools
3555 at baseline1f3b admit all four Source APIs; both invalid clients emit but
fail ordinary Core admission in both modes. No invalid native program runs.
Four initial Reference commands fail because Root used the wrong working
directory; four corrected Core-directory commands pass eight observations.

Implementation40b77eb07 builds all five tools with exit0 in55.558s; focused96
methods pass0 (10.698 unittest/10.808 supervised seconds). The runtime receiver
at d0de5b372, using40b77 tools, passes55 expected statuses:49zero and six deliberate
Source refusals2. Eight Reference and16native positive observations cover both
call modes, GCC O0/O2, gate0 success[0,0] and gate1 modeled trap. Actual prototypes,
full output words, false-path sentinels and output canaries are checked. Eight
executables were retired:125408 logical/131072 allocated bytes; all are absent.

[Verified receipts and restoration inventory](../../../../docs/research/results/finalizer-owned-results-linux-20261117.json)
retain baseline failures, corrected calls, build, focused and runtime separately.
The last full2883 at3555 predates this guard; there is no fresh full-suite claim.
Only existing copyable scalar Payload5 is qualified here; copyable records/named
payloads remain separate. No physical resource lifecycle, invalid-native result,
general native theorem, termination, speed or minimum2x whole-agent gain follows.
