# DefraDB bounded cursor decision

Ship the checked `deque_push_back_window` operation in the Vive stdlib. For DefraDB, keep the bounded adapter as an opt-in and retain Rust as the default. Every measured response agreed with the saved full query response. All four primary query medians favored the bounded operation over the original typed Vive sequence, while three of four middle-half intervals for the comparison with Rust included one. Several controls that do not invoke the bounded operation also shifted.

| Slow query | Window / original typed Vive (Q1–Q3) | Window / pristine Rust (Q1–Q3) |
| --- | ---: | ---: |
| `last: 1` | 0.9877 (0.9797–1.0005) | 0.9993 (0.9954–1.0095) |
| `last: 64` | 0.9847 (0.9803–0.9916) | 0.9998 (0.9960–1.0047) |
| `last: 1024` | 0.9891 (0.9818–0.9995) | 0.9950 (0.9913–1.0069) |
| `last: 0` | 0.9850 (0.9778–0.9907) | 0.9943 (0.9923–0.9991) |

DefraLens ran all four normal release executables against 12 stored cases in 12 paired blocks. Each of 576 fresh servers served three warm requests and twelve measured requests. All 8,640 responses matched. The ratios compare per-block medians, and the quartiles describe those twelve ratios. The source and product checks separately establish the actual opaque `Doc` provider, emitted entry and returned owner, seven existing tests, four async tests and 6,276 ordered response rows across the twelve cold cases. The retained executable sizes were 60,411,544 bytes (Rust), 60,414,064 (raw), 60,415,088 (typed) and 60,416,752 (window).

[All 12 cases and six contrasts](ratios.tsv) · [Original 12-block summary](summary.json) · [Component measurement](../RESULTS.md) · [Checked implementation](../../../../std/deque_window.vive) · [Reference transfer proof](../../Window.lean)

The product owner's full receipts and independent raw recomputation are under `actual-integration9220/typed-entry-followon/timing-run-20261027a` in the DefraDB ordering research workspace. MsgBoard release `9827-0` carries the signed-off result and its accompanying summary and review. The separately qualified exact-capacity FFmpeg FIFO uses the ring-range library, not this bounded document operation.
