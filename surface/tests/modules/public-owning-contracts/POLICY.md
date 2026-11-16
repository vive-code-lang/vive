# Two clients, one explicit resource contract

This receiver shares the public `writer_contract` declarations in `sources.py`.
The contract declares ownership and operation boundaries; each importing client
still chooses its retry, discard, resolution and error-precedence policy.
The receiver never infers a normal-exit settlement policy.

## Frozen expectations before execution

The first client is the retained fused writer policy. Its six original histories
and scalar wire values come unchanged from `uncertainty/CASES.json` and
`WIRE.json`, frozen at `ad72cdb1a`. Three separate cleanup controls are frozen
at `58f0c8d1d`. Repeating these through a public contract is **informed reuse**,
not six newly independent histories. The later CloseErr7 holdout is score-only;
its scripted native implementation does not observe real file events.

The alternate client has one independently specified policy history over the
**same retained DirtyLeft7 stimulus and native actor**. It immediately discards
the known remaining suffix instead of retrying it. This changes the result and
actual file effects while preserving ownership settlement. Its changed branch
is authored literally in `alternate_client`:

```vive
DirtyLeft(pending,first) => {
  match w.discard_dirty(pending) {
    Ok(_) => { return score(10,first,0,0); }
    Err(c) => { return score(11,first,c,0); }
  }
}
```

The frozen input is `[17,33,0,0]`; the actor first writes byte `17`, then returns
`DirtyLeft` with code `7` and known pending suffix `[33]`. The client discards
that suffix, so its public successful scalar is **2650112**
(`10 × 262144 + 7 × 4096`). This literal is fixed independently of compiler,
Reference or native outputs. The expected native history is:

```text
open:W17
queue:W17:17,33
write-prefix:W17:17
pending:W17:7
discard:W17:33:ok
```

Expected custody is `Clean → Dirty → Dirty → Dirty → Dead`. The actual file
contains `[17]`, write requests are `[[17]]`, write results are `[1]`, discarded
bytes are `[33]`, and released tracking bytes are empty. There is one flush,
one discard, one physical close, zero retries, zero resolves, zero unknown
releases and zero Clean closes. The owner is dead and no queue remains. These
literals live in `ALTERNATE` and `ALTERNATE_WIRE`; expected values never come
from generated code. This is one new **client-policy history**, not a new actor,
new provider stimulus, OS-generated uncertainty or a disjoint runtime cohort.

## Receiver matrix and limits

Both explicit call strategies pass through Surface emission and a real Core
check. Scripted Reference execution observes scores and `elements_held`;
native `-O0` and `-O2` executions separately observe actual temporary-file data,
events, custody and operation counts. Expected complete observation counts are:

| Cohort | Reference | Native |
| --- | ---: | ---: |
| Six reused writer histories | 12 | 24 |
| Three separate cleanup controls | 6 | 12 |
| Alternate discard-policy history | 2 | 4 |
| CloseErr7 score-only holdout | 2 | 4 |

Six additional same-score replay fault observations reuse the three Unknown
contexts and must fail the native effect observer. The false-output controls
preserve sentinel `987654321` and require exactly the selected owner's cleanup.
Foreign native calls require the existing explicit grant; missing-grant calls
must refuse independently of Surface's public Source-only resource contract.

Run only from the supplied clean committed source revision with prebuilt tools.
The receiver guards tracked source cleanliness, HEAD and tool size/mtime and
records every subprocess exit; it does not prove that a prebuilt tool belongs
to the requested revision or qualify the entire Lean import/SDK closure.
An explicit `--cc` selects the host compiler; its existing PATH precedes Lake's
tools to preserve the standard C headers. No compiler rebuild is performed.

Every attempted output directory retains its report and actual exit status.
The receiver retires only its own native binaries, after their final consumer.
There is no native correctness theorem, provider-freshness proof, complete
agent-task cost result, token-efficiency promotion, asynchronous cancellation
guarantee, durability claim or production database-parity claim in this packet.
