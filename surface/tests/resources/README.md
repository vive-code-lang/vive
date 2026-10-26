# Synchronous resource contract controls

This directory starts the independent S1 resource corpus. `pair.vive` is **hand-authored Core**, not Surface source or generated output. It uses Core's existing opaque cursor library without changing its implementation. The Surface `using`, imported resource and `Result` connectors remain unimplemented.

The paired client opens two cursors, reads one byte from each and closes in reverse acquisition order. An unsuccessful second acquisition closes only the first cursor. EOF or either close error still discharges every acquired cursor once. The exported result is published only when the reads and both closes succeed.

The retry client distinguishes two contracts: `cursor_try_destroy` may refuse while retaining custody; `cursor_destroy` consumes on both success and error. Retrying a consumed close must be rejected statically. Reading after a retained refusal is permitted. These are separate outcome policies, not a universal rule for SSH, transactions, workers or other resource families.

`cases.json` fixes literal expected outcomes and adapter event order before the native test harness is implemented. Inputs refer to bytes `[11, 23, 37, 49]`. The controlled host will use actual read-only files and record acquisition, reads and closure. `fail_open` identifies an acquisition attempt; `fail_close` identifies the acquired handle. A simulated close error occurs after consuming that handle. A try-close refusal occurs before any close and preserves the same handle. This is test injection, not evidence of a particular OS error.

The current fixture passes Core source admission. Native replay, adapter instrumentation and the misuse/rejection corpus are the next step; they are not yet a passed Surface integration claim. Native export will require an explicit grant for the defining cursor module, and reference execution must reject its foreign leaves. The trusted adapter remains responsible for the actual external action and accurate outcomes.
