# Operation contracts: the first independent corpus

**Profile `owned-read-correlated-1` · experimental S1 contract.**
This defines prospective observations for the first Surface/Core operation
connector. It is not language syntax, a runtime implementation, or a claim that
the existing scripted Core library implements every case. The
[Nuclei study](async-operation-contracts.md) supplies the research rationale;
the [frozen traces](../../tests/operation_contracts/histories.json) supply literal
expectations for testing a future implementation.

## Three obligations, three release conditions

An operation carries a backing allocation, a finite identity and a responsible
owner. A caller may stop observing without releasing any of these obligations.
Cancellation is a separate operation whose acknowledgement does not certify
that the target stopped accessing memory.

```mermaid
flowchart LR
  Q[Queued: backing held] -->|accepted submission| T[Target outstanding]
  Q -->|confirmed withdrawal| R[Backing returned]
  T -->|cancel accepted| B[Target and acknowledgement outstanding]
  B -->|acknowledgement first| A[Target still holds backing]
  B -->|terminal target first| L[Backing returned; identity held]
  A -->|terminal target| S[Both settled]
  L -->|late acknowledgement| S
  S -->|recycle or retire| I[Next identity or exhausted slot]
```

The first profile has one buffer, one request slot and one authenticated adapter
origin. Its correlation key is **origin, slot, generation and receipt kind**.
Using only a slot or generation is insufficient. A single-word backend tag
reserves a kind bit, so the largest generation is `2^63−1`; exhaustion retires
the slot. This bound deliberately differs from Core's separate-field fixture,
which can exercise a full-word generation. Existing Core evidence retains its
original meaning.

| Event | Required evidence | Observable consequence |
| --- | --- | --- |
| Queue admission | A free identity and caller-owned backing | Library holds backing; device has no access yet |
| Submission refusal | Work definitely never reached the device | Original identity and backing return unchanged |
| Queued withdrawal | Submission cannot race past the withdrawal | Same return; no cancellation acknowledgement is invented |
| Submission accepted | Adapter accepted the request and backing grant | Device may access backing; caller may not reuse it |
| Cancellation accepted | A correlated acknowledgement is now owed | Target duty and backing grant remain |
| Cancellation refused | No acknowledgement was enqueued | Target duty remains; no invented late-ack dependency |
| Target terminal | Authenticated matching receipt and adapter-established quiescence | Return backing exactly once; retain any late-ack identity |
| Observation dropped | Only interest in the result ended | Responsible owner and pending access remain |
| Pending transfer | An explicit authorized receiver accepts responsibility | Receiver owns the outstanding obligations; no scheduler is created |
| Shutdown deadline | A wait expired | Return unresolved responsibility; neither completion nor reclamation follows |

The selected abandoned-read policy returns the backing and its exact contents
to the responsible owner, including an authorized supervisor. It does not
silently discard bytes or deliver them twice. This is one library policy, not
a requirement that every eventual Vive I/O library use the same policy.

## What the traces observe

The initial corpus contains 13 histories and 93 event checkpoints.
Every event has a literal acceptance decision and a complete expected state:
queued/submitted work, outstanding target/ack duties, backing custodian, device
access, identity state, responsible owner, observer interest, generation,
contents and number of returned results. Named shapes only factor repeated
literal expectations; they are not a production state representation.

The external-write event is separate from target completion. It tests whether
the device grant is present before a write and revoked after terminal evidence.
A future native adapter must observe actual access and backing identity at these
points. A Python transition model or the current scripted target writing its own
result cannot establish that native property.

`accepted` means the event is a valid contract transition. An accepted
`submit_refuse` event still reports that submission refused; it restores the
original caller state. It is not successful device submission.

Rejected events preserve the entire preceding state. This includes premature
caller reuse, premature identity reuse, a duplicate/stale/foreign receipt,
unverified terminal notification, unsupported scope exit, unauthorized transfer
and writes without a grant. Infrastructure errors remain test failures, not
successful language rejections.

The shutdown prefix deliberately ends while access and identity remain held.
A separate trace labels its later explicit drain. Neither trace proves bounded
shutdown, fairness or eventual device completion. A positive example must be
reachable; a model that rejects every submission cannot pass this corpus.

## Current evidence

The [independent model](../../tests/operation_contracts/model.py) at `5309173c`
passes all 13 histories / 93 checkpoints frozen at `b18e297d`. Ten deliberately
incorrect policies produce concrete mismatches. The [retained report](results/operation-contracts-model.json)
includes every observed state and each counterexample. The model never imports
either compiler or the fixture shape table. This validates the finite contract
exercise; it does not establish actual device quiescence or native memory access.

## Implementation and proof boundaries

1. Freeze the literal corpus before writing its new transition model or Surface
   adapter. Record that it was designed after inspecting existing Core research;
   it is independent expected behavior, not a blinded holdout.
2. Validate a small independent model and require counterexamples for early
   acknowledgement release, early identity reuse, ignored correlation fields,
   generation wrap, lost responsibility and unguarded device access.
3. Review the source boundary with Core's owners. The current Surface bridge
   excludes the anchored, phase-indexed and split-result shapes needed here.
   Do not relax the synchronous finalizer rule to imply asynchronous settlement.
4. Lower actual Surface clients through ordinary Core admission, then compare
   Reference and native intermediate observations with the frozen histories.
   Add paired source misuse neighbors and admitted wrong-policy mutations.
5. Qualify one real adapter separately, including its event authentication,
   submission/withdrawal race, external memory access and shutdown behavior.

The finite corpus intentionally defers general short reads/EOF/errors, partial
writes and uncertain progress, multishot requests, multiple live operations,
descriptor closure/reuse races, weak-memory behavior and complete budget
accounting. These remain in the broader study and RP requirements. Nothing here
weakens files, sockets, transactions, SSH or the other resource profiles.

This work advances S1; S5 integration, S6 deployment costs and S3 whole-agent
token gates remain separate. An absent runtime stays absent from synchronous
programs. No smaller-binary or faster-execution claim follows from this corpus.
