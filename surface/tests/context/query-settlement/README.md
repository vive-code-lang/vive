# Direct query cancellation on Linux

A metadata query runs in its own session. Its worker now starts the query with a Linux parent-death signal. The launcher arms SIGKILL and verifies the parent before executing the sealed file descriptor. If the worker dies before the launcher arms the signal, the parent check exits 75 before the query executes. This applies to the selected unprivileged direct query and its single lifetime-governing creator thread.

## What ran

On Linux 6.2.0-1019-azure x86-64 with CPython 3.12.3, six independently specified histories exercised normal return, deadline, interruption, wrong parent, death before arming, and a live unarmed control. Every controller exited 0. The unarmed query answered a challenge after its worker died. See the [cases](CASES.md) and [complete expected streams](EXPECTED.json).

Two further cases used the production launcher with the same probe. It preserved SIGKILL across the unprivileged memfd exec and refused a wrong parent with status 75.

The real-provider gate compared the previous and current launcher using a freshly built Core `declarations` executable and [one explicit provider](provider.vive). Each pair delivered byte-identical complete snapshots with status 0, including every source byte and declaration field. The wire sizes were 334 bytes in ordinary Python and 340 under `-O` because the absolute provider paths differ. For cancellation, an observer identified the executed memfd and the open provider FIFO, signalled the worker via its pidfd, then waited for both the worker and its separate-session query. Both were killed by SIGKILL. Both observers exited 0 and both workers emitted zero bytes. The existing sealed-query component suite passed all 12 cases in each Python mode.

Two failed observations remain in the archive. The first production probe overwrote its ELF fd with its ready socket. The first real-provider run checked for the reader fd immediately after the writer opened the FIFO; the descriptor was not yet visible. Its clean query pair agreed, but the cancellation observer and outer run both exited 1. The corrected observers reserve separate fds and wait for the reader inode before signalling.

The [provider selection](PROVIDER.md) records the pre-run forecast. Core and the unarmed launcher are pinned to `57bc34d35`, the production launcher to `55005860e`, the corrected production probe to `537a524a2`, and the corrected real-provider observer to `fd6fa5adf`. The retained ELF is 39,556,104 bytes. Its exact build record, executable, interpreter and kernel selections, producer logs, terminal observations and complete streams are in the restored packet.

A fresh download matched the submitted compressed bytes. The inventory restored all 117 files, and the saved reader exited 0 under both Python modes. A second Linux execution using the downloaded ELF and build record reproduced each complete query pair and both independent SIGKILL waits; both command exits were 0.

## Read the receipt

From the repository root, with access to its private Release assets:

```sh
python3 scripts/artifacts.py --from release restore surface-query-settlement
evidence=.research-cache/evidence/pattern-in-scope/surface-query-settlement-20261115
case_dir=surface/tests/context/query-settlement
python3 -I -S -B "$case_dir/check_saved.py" "$evidence"
```

The saved reader runs on macOS or Linux. To execute the real query and cancellation again on the selected Linux runtime, give each run a new directory:

```sh
run_dir=$(mktemp -d)
python3 -I -S -B "$case_dir/known_provider.py" \
  "$evidence/issuer/declarations.elf" "$evidence/selection.json" \
  "$evidence/selected-inputs/original_sealed_query.py" "$run_dir/normal"
python3 -I -S -B -O "$case_dir/known_provider.py" \
  "$evidence/issuer/declarations.elf" "$evidence/selection.json" \
  "$evidence/selected-inputs/original_sealed_query.py" "$run_dir/optimized"
```

The private observer both adopts and waits for the query. The production change requests termination of its direct child. Process-tree containment, reaping by a production supervisor, arbitrary creator threads, privileged exec and changes of credentials each need a separate design.
