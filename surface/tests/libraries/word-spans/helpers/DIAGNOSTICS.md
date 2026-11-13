# Preserved qualification failures

The initial private Core reader exited1 on a missing optional `classification`
label before issuing any target command. The existing control stores its reuse
classification in a nested record. The corrected reader accepts that existing
label shape; no frozen input, API, provider or expected behavior changed.
Both original and corrected scripts/reports remain under their producing paths.

The first private Source smoke completed its API/emission/equality operations
but exited1 while collecting platform metadata: `platform.platform()` attempted
a subprocess forbidden by the Source-only process guard. No summary was written,
so it supplied no pass claim. The corrected reader uses `os.uname`; normal and
optimized runs each exit0 with saved summaries. No compiler or Source algorithm
change followed either reader failure.

Runtime Core and Source reports retain each actual command status, full streams,
frozen inputs, captured tools and native cleanup. These reader corrections are
separate from target correctness and do not add independent behavior histories.
