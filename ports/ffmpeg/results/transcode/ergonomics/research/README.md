# Research controls

Each patch independently targets the published 73f8847 media.vive. Only the top-level media-forwarding.patch is the adoption candidate. The compiled source and grades are listed in [summary.json](../summary.json).

| Replay name | Contents |
| --- | --- |
| [`error-forwarding-only`](error-forwarding-only.patch) | Eleven error propagations without the additive exits. |
| [`four-early-restores`](four-early-restores.patch) | Restore four retained handles before the leaf call. |
| [`eight-early-restores`](eight-early-restores.patch) | Restore all eight retained handles before the leaf call. |
| [`private-handle-copy`](private-handle-copy.patch) | Private checked procedures return internal word snapshots. |
| [`private-handle-references`](private-handle-references.patch) | Private checked procedures project a word using nested read-only loans. |
| [`direct-handle-references`](direct-handle-references.patch) | Inline checked projections on the repeated input and decoder paths. |
| [`proposed-field-word`](proposed-field-word.patch) | Unimplemented field.word abbreviation only. |
| [`proposed-acquire-consume`](proposed-acquire-consume.patch) | Unimplemented acquire/consume declarations for single-word resources only. |
| [`proposed-combined`](proposed-combined.patch) | Both unimplemented forms together. |

The three proposed forms must first be expanded with [lower.py](lower.py). The replayer does this only for those named controls. The normal Core parser and checker then enforce module privacy and ownership. With the published packet_probe source, demux_open, packet_new, demux_close and empty_free have the same structural pattern; the adoption patch makes no change there.

[Combined sketch replay receipt](proposed-replay.json)
