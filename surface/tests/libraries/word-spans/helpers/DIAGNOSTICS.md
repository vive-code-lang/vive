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

The first normal-tool run retained twelve successful CLI replies, then failed
an overbroad inspect expectation. `context --dependencies` expands reachable
bodies; existing `edit inspect --context` deliberately requests root/direct-callee
signatures only. The corrected [tool packet](tools/README.md) records these
separate closures and its informed correction. Four histories/sixteen CLI calls
then pass, including the expected exit2 stale rejection. No target change or
post-edit runtime followed; preserve the failed original packet/producer/replies.

Runtime Core and Source reports retain each actual command status, full streams,
frozen inputs, captured tools and native cleanup. These reader corrections are
separate from target correctness and do not add independent behavior histories.
