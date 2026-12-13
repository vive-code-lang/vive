# Call an imported reader

The client borrows a half-open window and returns the original reader’s variant. A domain defined in another file keeps its own identity. See [the client](client.vive).

```vive
pub import "../reader.vive" as r (Read)

pub fn read_window(xs:span, a b i:u32):Read => r.read(xs[a..b], i)?
```

Run `python3 -m unittest surface.tests.component.test_word_span_modules` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

Exactly two normal modules participate: one client import edge and an import-free
library. Both expose actual public defined Words/view APIs. Public contracts keep
their canonical module identities; private helpers, providers and types remain
private. A same-shaped local domain does not replace an imported domain.

The compiler checks complete original parsed authority before linking/expansion
and reconstructs current Linked partitions even without count loops. Forwarding
declarations, extra edges, projections and mixed Bytes/host/resource graphs receive
no new admission. Existing imported whole-root calls and nominal names spelled
Words stay unchanged. Provider/helper lowering is unchanged: existing checked
span frames retain relative coordinates, parent restoration, outcomes and trap
cleanup. No Core source, instruction, ABI or reviewed lock changed.

The [frozen inputs](CASES.json) reference nine exact earlier helper histories,
plus three separately labeled provider-route, provider-free and whole-root
controls. They are twelve module tapes, not twelve new numerical holdouts. The
earlier handwritten Core baseline is explicitly reused without a new baseline
run. Eleven canonical APIs were authored independently before compiler changes;
Source bodies and seventeen negative actors were frozen separately afterward.

Both requested emission routes pass **24 Reference / 48 native O0/O3**
observations: empty/nonzero-origin windows, nested relative windows, parent reuse
after Err0/Ok, helper-domain traps, argument ordering and the separate controls.
Native backing remains unchanged; trap outputs preserve sentinels. The run held
`0d27992d9` plus its retained two-file compiler patch, with unchanged captured
Core tools; this is not clean-commit qualification. All 36 owned executables
were retired: 586,120 logical bytes. No Rust outputs; active Lean caches remain.

Eight Source/authority methods pass normal/-O, covering all seventeen Root
actors and original/current metadata defects. Sixty-four adjacent methods and
eighty-one units pass normally. Paired draft142 / contract153 passes generation
and static checks. [Normal tool/edit histories](tools/README.md) pass four cases/
fifteen CLI calls at `f3b830505` with their saved packet/producer; no post-edit
runtime. [Retained evidence](EVIDENCE.md) restores 530 exact members with saved
inspection; whole-agent costs remain separate.
Finite integration proves no Fault finalization,
general lifetime/native theorem, deployment-size or performance improvement.

The later [Source-only module graph](../module-dag/README.md) extends ordinary
body-defined libraries to shared DAGs and domain-only leaves. This historical
provider/forwarding qualification retains its original two-module scope and
unchanged refusal/behavior packet.
