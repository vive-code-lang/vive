# An owned read with separate target and cancellation receipts

The read owns a buffer and a finite request ID. When cancellation is in flight, the target and the acknowledgement can arrive in either order. A target receipt returns the buffer immediately. The request ID becomes reusable only after both receipts arrive. This experiment implements that policy as ordinary Vive procedures with public opaque records, an affine permit and two typed exits. It changes no language rule. [Library](protocol.vive) · [Histories frozen before implementation](expectations.json)

For a smaller example, [consume a ready permit](../../../../surface/tests/operations/retire/README.md)
and inspect the private [helper’s](retire.vive) input and exit contracts.

| Event | Buffer after the event | Request ID after the event |
| --- | --- | --- |
| Submission refuses | Remains with caller | Original ready token |
| Ordinary target finishes | Returned to caller | Settled |
| Cancel acknowledgement arrives first | Still in the operation | Waits for the target |
| Target finishes first during cancellation | Returned to caller | Waits for the acknowledgement |
| Last outstanding receipt arrives | Already returned or returned now | Settled, eligible for recycling |
| Caller stops observing after an acknowledgement | Still in the operation | Transferred to the next observer |

The probe moves one initialized word through eight histories on five generations, including the last two values of a 64-bit word. It also denies allocation before admission. On target-first success it overwrites the returned word with 77 before settling the late acknowledgement. Allocator hooks observe the original address, its final contents and release. The reference CLI projects each of four outputs. Each native entry returns the four outputs together. [Probe](harness.vive.inc) · [Physical allocation observer](host.c)

The trace walks the actual interpreter one instruction at a time, reading the caller's live slots when each library call returns. It checks the buffer contents and generation against the original event tape. At generation 1 on the target-first path, the target returns word 23 with the ID still held. The caller changes that same word to 77, the late acknowledgement settles generation 1, and recycling yields generation 2. On the exhaustion path the test leaves 23 unchanged. The shutdown tape ends with the buffer and ID still in the operation. Its later drain is marked separately in the raw rows. [Machine observer](Trace.lean) · [Expected histories](histories.py)

The source checker rejects using the backing before its target returns, dropping an outstanding receipt, faulting with pending custody, settling twice, and swapping receipts between two different descriptors including two empty slices from the same buffer. External clients cannot construct a ready token or mint a target or acknowledgement. Five deliberately incorrect but well-typed implementations distinguish the library's own numerical and event policies. [Checker controls](exclusions.py) · [Policy counterexamples](countermodels.py)

Lean obtains instruction witnesses from the actual checked library. In the reference machine, the generation guard preserves the permit and chooses the right exit for all pairs of words. Recycle advances or retires without changing memory for any generation, allocation policy or incoming descriptor. Five checked procedure interfaces agree with the reactor's receipt ordering. Separately, every routed reactor receipt that leaves work outstanding retains the slot and denies another admission. Only a target receipt releases the device grant in that model. These statements cover the two checked instruction sequences and the reactor model. There is no simulation theorem for the whole library. [Source and proofs](Source.lean)

Lean also follows the generation comparison through its callers. For any two unequal generations, `late_ack` consumes the receipt and returns the same outstanding duty. The private `take_target` worker and public `target_first` entry return the exact pending read, including the capacity and every element in its backing. The fresh outputs stay vacant and all three procedures preserve the incoming machine memory. These proofs follow the actual checked instructions and call returns. They require no assumption about the successful continuation's contents. [Caller proofs](ReceiptCallers.lean)

The receipt probe checks four ordinary providers. Removing the target comparison still typechecks and lets a stale receipt replace the first word and expose the buffer. Removing the acknowledgement comparison still typechecks and lets a stale receipt settle the duty. Each edit loses its affected caller witnesses. Changing only the word stored on success keeps all three stale-receipt witnesses. The probe runs each provider on six generation pairs at all three entries and compares the complete terminal slots and machine memory. Theorems cover arbitrary unequal words. The probe also exercises matching generations at zero and at the maximum word. The witness recognizers cover the displayed checked instruction forms. An equivalent implementation with a different refusal path can require a different witness. [Source edits and machine calls](ReceiptWitness.lean)

The test supplies one initial authority per reactor and scripts completions through private adapter procedures. It does not perform an operating-system read or grant an external writer access to the backing. Receipt kind and generation travel separately in this fixture. The reactor's existing single-word tag encoding reserves one bit for kind, so a one-slot backend using that encoding may choose at most 2⁶³−1 as its final generation. The source experiment exercises the full word because its two fields stay separate. The adapter must also establish raw event origin and device quiescence before returning the backing.

## Replay

From `core/`, build the compiler commands and proof dependencies, then run the replay.

```sh
lake build vive nativeC declarations +Vive.DeviceGrants +Vive.Core.Reference.InstructionStep
python3 bench/resource/owned-read/check.py
```

Use `--out DIR` to keep the inputs, raw reference and native observations, generated C, test binaries, counterexamples and Lean output. GCC and Clang need their sanitizer runtimes and Clang LTO uses GNU gold. The runner accepts `VIVE_CORE`, `VIVE_GCC`, `VIVE_CLANG` and `VIVE_CLANG_SAN` for an alternate built Core, compilers and a Clang with a complete sanitizer runtime.

The full run also checks the caller proofs and runs all 72 receipt calls. To replay just these with the project's Lean toolchain, run the following command from `core/`. With `--out DIR`, `proof.log` lists each theorem's axioms and `receipts.tsv` records the provider variants and their terminal slots.

```sh
python3 bench/resource/owned-read/check.py --proof-only
```

On public D42's semantic compiler, the replay produced 200 interpreter observations and 80 native calls per profile across GCC 13 and Clang 18 at optimizing LTO and ASan/UBSan settings. All eleven paired static controls admitted the valid variant and refused the illegal one at its intended site. Both native compilers and the reference interpreter detected all five policy counterexamples. The machine observed 220 intermediate checkpoints, including ten post-shutdown drain checkpoints. A separate diagnostic replay used the same generated C and inserted observers of the live branch outputs. Each of four profiles observed the same 220 original pointer, payload and identity checkpoints and retained all 80 final outputs and allocation traces. These are functional results.
