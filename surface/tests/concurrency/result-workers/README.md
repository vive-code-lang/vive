# Pure Result-valued task workers candidate

This unimplemented packet proposes private pure workers with scalar-payload
`Result[Work,AppError]` values for both foreground and child. The existing one
child, foreground call and immediate await shape remains intact. Application
Err0/Err1 are ordinary completed values; exhaustive postjoin matches choose the
parent's scalar policy. The enclosing `Result[Wide,SpawnError]` reserves Err0 for
actual launch refusal. No parser/checker/Core/Reference/native execution occurred.

Eight manual contexts give public successes15/105/230/115/231/301 and two traps.
Foreground application Err0 gives outer Ok105; child application Err0 gives
outer Ok230. Both differ from actual EAGAIN's enclosing Err0/outer true[1,0].
Ordered weighting distinguishes asymmetric successes and both-error payloads.
Mode-selected application errors precede otherwise invalid worker Small guards.
A child guard trap must remain outer false even beside foreground application
Err0, after joined settlement. A separate Small guard traps after both ordinary
results complete. False pointer sentinels and value-root zeros are explicit.

The EAGAIN actor control is separate and native-only; no Reference injection or
worker counts are claimed. Internal worker values are manual semantic forecasts.
Before admission, review vacant multiword Result outputs, disjoint scalar capture
cells, selected outcome validity and every joined failure/cleanup path. Existing
Source Result representation does not itself establish Core task transport.

Only pure private scalar inputs and scalar-payload Results are proposed. No
owners/providers/records/views/hosts, record-bearing outcomes, new spawn, nested
scope, general task graph, native theorem, token savings or performance claim.
Existing scalar-worker frozen packets remain unchanged and separately qualified.

Implemented2cc34366f: fixed Source/Core/Reference/native qualification passes16Reference/36native observations and32focused checks per Python mode. See [qualification](QUALIFIED.json) and [status](STATUS.md). Original CASES.json remains the pre-implementation packet. Earlier full2773 precedes this extension.
