# Progress for closed FIFO clients

Ownership checking accepts a procedure that holds both ends of a channel, receives before sending and closes both ends on either exit. Its one thread can sleep forever. A caller that needs a bounded return can apply `FifoProgress.check` to its already checked Core executable before launching it. The check runs at admission time and adds no instructions to the native program. [Original FIFO witness](../fifo-wait/README.md)

The `emit` command requires the certificate on the same checked executable it passes to the ordinary native emitter. Lean proves that it produces a given C text exactly when the source has bounded return and the ordinary emitter produces that text. A waiting program, an inconclusive result and an invalid input each leave standard output empty. The proof covers admission and equality of generated text. Native execution still depends on the C compiler, runtime and host. [Emission rule](Emit.lean)

The caller supplies a bound in machine turns. The result has three cases.

| Result | Meaning |
| --- | --- |
| `bounded` | Every schedule at least that long returns on an ordinary success or error exit, for every branch, allocation and I/O choice. |
| `wait` | The reported finite prefix reaches the stated procedure and instruction. With reliable I/O thereafter, every later turn leaves the worker and its store exactly there. |
| `inconclusive` | The exploration reached its bound or an operation outside the supported profile without establishing either result. |

Each reachable instruction selects a host input. A branch observes the branch bit. Allocation, growth and memory views can observe allocation success. FIFO send and receive observe I/O success. Other supported instructions ignore the turn. Lean proves that every real turn has an enumerated representative with exactly the same result from `Language.dispatch`. The checker executes that dispatch on the actual slots, queue, allocation history and program counter. The source-facing theorems apply to every host identity because the profile excludes transaction grants. [Checker and proofs](Progress.lean)

The profile covers one active task in the System interpreter, capacity-one FIFO operations, scalar and buffer operations, branches, jumps and tail calls. A reached ordinary call, fork, publication or transaction operation lacks a certificate here. The search can revisit states, and its turn budget does not bound the size of a requested allocation. Use it on small closed clients. A selective mailbox with competing receivers has a different scheduling obligation. [Closed worker groups](../closed-jobs/README.md)

## Source cases

| Program | Result |
| --- | --- |
| [Branch after send](branch-full.vive) | Taking the second arm attempts a second blocking send into the full FIFO at instruction 3. Taking the first arm drains it. |
| [Allocation refusal](allocation-failure.vive) | Only the refusal path tries a blocking receive from the empty FIFO at instruction 4. The success path releases the allocation and returns. |
| [Counted loop](counted.vive) | The program returns on turn 8. A budget of 7 is inconclusive. |
| [Busy loop](busy.vive) | The checker reports inconclusive. It has no reachable blocking FIFO instruction. |
| [Nonblocking and peer-closed operations](../../../bench/native/channel-discard.vive) | All success and refusal paths return within 12 turns. |
| [Split sender and receiver](../../../bench/native/channel-stream.vive) | The reachable fork puts this example outside the sequential profile. |

A small independent occupancy model predicts the outcome of all 341 sequences of zero through four send, receive, try-send and try-receive operations with immediate cleanup on failure. The checker agrees on 186 bounded programs and the exact first waiting instruction in the other 155. Another 99 checks exercise source examples across 11 bounds. The two new waiting paths parked the only native thread in a futex under both Clang 18 at `-O3` and GCC 13 with ASan/UBSan. Their eight normal and injected-error outcomes matched the reference machine, including its store and channel observations. These physical runs test the generated implementations. The Lean theorems describe the reference machine. [Replay](replay.py)

On three admitted sources the command emitted the same C bytes as `nativeC`. The ordinary and proof-required send-first executables matched byte for byte under each toolchain, 22,584 bytes with Clang 18 and 22,280 with GCC 13 on the tested Linux host. Seven refusal cases produced zero bytes of C, including the full FIFO, allocation denial, an exhausted bound, a fork and a double release.

Run on Linux from `core` with the pinned toolchain and readable child wait channels. The replay uses `nativeC --observe FILE` to compare both emitters with the same scheduler observation ABI.

```sh
lake build nativeC Vive.LowLevelRun
python3 design/protocol-obligations/fifo-progress/replay.py --core . --lean "$(command -v lean)" --out /tmp/vive-fifo-progress
LEAN_PATH=/tmp/vive-fifo-progress:.lake/build/lib/lean lean --run design/protocol-obligations/fifo-progress/Screen.lean 16 design/protocol-obligations/fifo-progress/branch-full.vive
LEAN_PATH=/tmp/vive-fifo-progress:.lake/build/lib/lean lean --run design/protocol-obligations/fifo-progress/Screen.lean emit 6 design/protocol-obligations/fifo-wait/send-first.vive > /tmp/bounded-client.c
```

## Forked groups

The `group` command checks a closed group on the same capacity-one FIFO. At every reachable unfinished state of an admitted group, at least one worker can change the machine or store with reliable I/O, for either branch choice and allocation outcome. Once a schedule makes the supplied number of changes, the whole group has returned on its success or error exit. A scheduler that keeps polling a waiting worker can waste arbitrarily many turns. The existing split sender and receiver demonstrate both properties in one program. [Source theorems](Group.lean) · [Unfair scheduler witness](GroupControls.lean)

The checker follows ordinary calls, tail calls and nested forks and joins. It enumerates finite representatives of arbitrary real scheduler paths and host inputs. Lean proves each representative has the same step on the original interpreter. The search visits each complete machine and store once per depth and is proved equivalent to the recursive judgment. A `stranded` result carries an actual finite trace to an unfinished group in which every later schedule with reliable I/O leaves the entire state unchanged. A busy loop, insufficient bound, transaction grant, or image containing a publication or transaction operation can return `inconclusive`. The search is designed for small closed programs. [Search and witnesses](Group.lean)

| Source | Result |
| --- | --- |
| [Split sender and receiver](../../../bench/native/channel-stream.vive) | Admitted at 14 changes. A budget of 13 is inconclusive. |
| [Ordinary call inside a nested fork](nested-stream.vive) | Admitted at 22 changes. The two words arrive in order. |
| [Stranded join](stranded-join.vive) | A five-turn prefix parks the worker on receive while its parent waits to join. Four turns are inconclusive. |

An independent two-worker FIFO model agreed with the checker on all 91 source programs, including 77 admitted and 14 stranded. Both admitted examples emit byte-identical C through the ordinary and proof-required paths. Twelve complete native returns matched the interpreter under Clang 18 and GCC 13 with ASan/UBSan. The stranded example parked two native threads in both ordinary and instrumented binaries under both compilers. In the instrumented runs the main thread was inside `pthread_join` and the worker was inside `pthread_cond_wait`. These observations exercise the runtime on Linux. The progress theorem applies to the reference machine. [Independent scheduler and native replay](group_cases.py) · [Emission rule](GroupEmit.lean)

```sh
python3 design/protocol-obligations/fifo-progress/replay.py --group --core . --lean "$(command -v lean)" --out /tmp/vive-fifo-group
LEAN_PATH=/tmp/vive-fifo-group:.lake/build/lib/lean lean --run design/protocol-obligations/fifo-progress/Screen.lean group emit 14 bench/native/channel-stream.vive > /tmp/split-stream.c
```

## Scheduling in rounds

An admitted group with a bound of `N` returns within `N` rounds under the following scheduler policy. At the start of a round, list the worker paths in the current machine. Offer each path one reliable I/O turn with a common pair of branch and allocation choices. The policy can choose a different pair each round, visit the paths in any order, and include any finite number of other turns, including I/O failures. The next round lists any newly forked workers that are still present. [Round definition and theorems](Rounds.lean)

The proof uses the existing change bound. If an unfinished machine stayed fixed through an entire round, the round would have offered a turn already proved to change it. Each unfinished round therefore spends at least one change. The scheduler records the turns it actually passed to the original interpreter. Replaying their concatenation reaches the same final machine and store. This gives a sufficient scheduling policy for the reference machine. The native pthread scheduler has its own behavior.

| Program | Policy | First return, in raw turns | State changes at return |
| --- | --- | ---: | ---: |
| Split sender and receiver | Forward order | 15 | 14 |
| Split sender and receiver | Forward order with 32 extra right-side polls | 170 | 14 |
| Split sender and receiver | Reverse order with 32 extra right-side polls | 171 | 14 |
| Nested fork and call | Forward order | 30 | 22 |
| Nested fork and call | Forward order with 32 extra right-side polls | 173 | 22 |
| Nested fork and call | Reverse order with 32 extra right-side polls | 174 | 22 |

Both forward policies use the same sweep order and host choices. An extra right-side turn can advance the main task before it forks. With injected I/O errors the examples return on their error exits, on turns 11 and 24. The separate stranded program stays unfinished through 22 rounds and 42 turns. Its five state changes lead to the previously certified wait. The group replay writes all 13 cases to `round-policies.tsv` and uses the interpreter to check both the first returning prefix and its unfinished predecessor. [Executable examples](RoundControls.lean)

