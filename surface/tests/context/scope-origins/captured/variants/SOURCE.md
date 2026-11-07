# Known worker variants

These three workers implement only the interventions frozen at
`46cc118a007ea80d7441b9b8a3370b8d8bc7ea2f`. They derive from the original
`f1491150857d281e6fac8273ee58ff7100331635` worker, blob
`f96296d864d66c7a50ed77a59451a8fdb1533a64`. None has been encoded or executed.

| Worker | Exact change | Bytes | Git blob |
| --- | --- | ---: | --- |
| [Absolute label](worker_absolute_label.py) | Only the index label becomes `str(entry.path)` | 14,443 | `082b52bc9fa9786ba26e666c08a1f88774f00247` |
| [Omitted tracing](worker_omitted_trace.py) | Only the Graph tracing keyword is omitted | 14,373 | `9956f7ce789e63467f884e826b1dcad9b60b7f41` |
| [Closed query](worker_closed_session.py) | Only the existing query is closed immediately before final decode | 14,469 | `3f75b80b9b1cb38c8da08a13fcc26c4dfebfdccc` |

Root and an independent reviewer compared complete source bytes, ASTs, imports,
guard order and proposed full 43-member maps. Each source has exactly its named
intervention; the other 42 members remain the original approved objects. The
source-byte totals would be 493,257, 493,187 and 493,283 respectively. Equal length
does not make the absolute-label worker the original installation.

These files have separate [external source maps](APPROVALS.md). The original
`29ceb84e8` approval and `cac427124` recipe cannot approve them. Each needs a full
externally addressed map, fixed recipe/profile identity and reviewed receiver and
controller before launch. Requests cannot choose any intervention. Direct import
refuses without the captured loader.

Expected loaded sets, precise refusals and query-attempt counts remain source
predictions. In particular, closing the query rejects before its second child
launch, discards the prepared facts and skips later freshness checks. No new
query telemetry, successful freshness result, public context or edit authority
is claimed. All original facts, profiles and ordinary qualification remain intact.
