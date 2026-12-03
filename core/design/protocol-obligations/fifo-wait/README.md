# An accepted Core program waiting on its own FIFO

One task holds both ends of an empty channel. It sets a word to 11 and tries to receive before sending. Both return paths close both endpoints, so this program passes ordinary ownership checking and native compilation. Swapping the send and receive makes the program return 11. [Receive first](receive-first.vive) · [Send first](send-first.vive)

Ordinary admission checks who closes the endpoints on each exit. To check whether this program can reach an exit, try the [bounded FIFO checker](../fifo-progress/README.md). It can find a blocked receive after a branch or an allocation refusal. The [Core protocol contract](../../../spec/SPEC.md#vc-010) describes the assumptions for the separate network check.

The Lean check parses each source document, checks its actual host grants and inspects the instruction image. It extracts the order of the two blocking operations on the success path. The existing capacity-one FIFO network checker accepts both endpoint assignments, refuses receive-first and admits send-first. A single task can legitimately hold both endpoints. [Network checker](../../../Vive/Deadlock.lean) · [Source projection](Fifo.lean)

The kernel theorem applies to any checked instruction image with this initial word assignment and blocking receive. After the assignment, every finite list of reliable polls leaves exactly the same task at the receive instruction with the same queue. This holds for any literal word, any host identity, and any schedule paths or branch choices. Executable guards bind the two files to the recognized instructions and grants. The proof describes the Core reference machine. The source projection covers this two-operation success path.

The Linux replay builds the generated C and stock pthread runtime with Clang 18 at `-O3` and GCC 13 with ASan/UBSan, each in ordinary and observation-enabled configurations. All four receive-first processes had one thread parked in a kernel futex wait. The harness records that state before terminating its own test process. The send-first control returns 11, and the existing two-worker control sends and receives 11 and 22 across a real fork. All eight injected I/O-error runs of the serial programs returned through their error paths. The observed rows match the reference machine. Its receive-first driver reaches its 100,000-step bound. [Native replay](replay.py) · [Two-worker control](../../../bench/native/channel-stream.vive)

For Surface, the choice of progress rule depends on channel semantics. The capacity-one network proof can use one completing schedule when each channel has a unique sender and receiver. A library that allows competing receivers needs a rule that accounts for their choices. An admission guarantee on foreign pthread or socket adapters also needs a correspondence between the library operations and the actual adapter.

## Observe the blocked receive

From `core/` on Linux, use the [pinned Lean toolchain](../../../lean-toolchain), Python 3, `clang-18`, and `gcc-13` with ASan/UBSan. The replay reads `/proc/<pid>/wchan` for its own children. It stops each parked child after observing the wait.

```sh
lake build nativeC Vive.Deadlock
out=$(mktemp -d)
python3 design/protocol-obligations/fifo-wait/replay.py --out "$out"
```

Look for four physical waits, eight successes and eight injected I/O refusals. In `$out/commands.json`, each `wait/receive-first/` record contains the wait channel, one thread ID and exit `-15` from the harness's termination signal. The `success/send-first/` records show the control returning.
