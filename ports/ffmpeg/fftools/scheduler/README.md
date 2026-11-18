# FFmpeg scheduler

The pinned FFmpeg 8.1.1 command calls 44 checked Surface procedures from
`fftools/ffmpeg_sched.o`. The scheduler keeps FFmpeg's existing public C API
and native task, queue and media objects.

| Source | Decisions |
| --- | --- |
| `registration.vive`, `release.vive` | Construct tasks, ports, sync queues and waiters. Negotiate queue sizes, allocate graph scratch, remove individual filters, and free partially initialized graphs in ownership order. |
| `connections.vive` | Connect compatible node types, route heartbeats, close task edges and merge cleanup errors. |
| `scheduler.vive` | Walk upstream filter inputs to detect cycles. Track trailing DTS, walk downstream dependencies, select runnable sources and propagate choke changes. |
| `lifecycle.vive` | Validate connections, launch and stop tasks in dependency order, wait for completion, propagate worker errors and interrupt waiters. |
| `mux.vive` | Start muxers as streams become ready, replace the owned SDP filename, coordinate SDP, and flush pre-mux queues in DTS order across stream time bases. |
| `encoder.vive` | Open encoders on their first frame, handle empty initialization frames, negotiate audio frame size, and drain sync queues. |
| `packet.vive`, `streams.vive` | Fan out packets and frames, propagate per-stream EOF, grow pre-mux FIFO storage, handle demux seek acknowledgements and select filter inputs. |

The C adapter exposes fields of FFmpeg's private structs, callback invocation,
atomics, pthread operations, timestamp conversion and comparison, native queues,
packet and frame references, allocation, diagnostics and the public ABI. A
downstream unchoke edge re-enters the checked walker on a fresh native stack
frame. Cycle detection uses an explicit stack in checked Surface.

Of the 72 original function bodies, 51 now call checked procedures and 15
were folded into those procedures. The final audit revisited the following
eleven callbacks from the original 39-procedure port.

| Upstream callback | Responsibility after the audit |
| --- | --- |
| `waiter_set` | Surface holds the waiter mutex while it stores the choke flag and signals the condition, including when the flag already has that value. |
| `sch_remove_filtergraph` | Surface clears the task, releases its queue and port arrays, clears both counts and records the exit. The waiter lives until scheduler destruction. |
| `sch_sdp_filename` | Surface releases the previous name before duplicating the replacement and propagates allocation failure. |
| `sch_mux_receive_finish` | Surface closes the queue stream before taking the scheduler lock, marks its source finished, runs scheduling and unlocks. |
| `sch_filter_choke_inputs` | Surface selects the control input under the scheduler lock and reschedules. Regular filter receives use the same checked selection procedure. |
| `waiter_uninit` | Native destructor for the pthread mutex and condition. Checked resource release selects when it runs. |
| `task_init` | Native assignments for parent, node type and index, callback and opaque context. |
| `sch_mux_stream_buffering` | Native index assertions and assignments of packet and byte thresholds. Checked FIFO growth consumes those thresholds. |
| `sch_mux_receive` | Native queue receive. Copies the returned stream index to the packet, including on EOF, and returns the queue status. |
| `sch_enc_receive` | Native queue receive and an assertion on the single stream index. |
| `sch_filter_command` | Native index assertion and forwarding to checked filter delivery on the reserved command input. |

Checked procedures also order mutex operations around task failure and wakeup,
mux completion, stream DTS and EOF publication, encoder sample-size negotiation
and task retirement.

From the repository root, set `stock` to the configured stock build directory
and `out` to a scratch directory, then run the following commands.

```sh
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$stock" --out "$out" ffmpeg_scheduler
python3 ports/ffmpeg/fftools/scheduler/check.py "$stock/ffmpeg" "$out/ffmpeg"
python3 ports/ffmpeg/fftools/scheduler/check_graph.py "$stock" "$out"
python3 ports/ffmpeg/fftools/scheduler/check_controls.py "$stock" "$out"
```

The CLI check compares full output bytes for stream copy, filtering, decoder
fanout with one early-finishing encoder, two inputs, and seek/flush. The C API
fixture runs against the stock and checked scheduler objects. It exercises an
empty schedule, a disconnected input, a three-filter cycle, startup rollback,
live cancellation, delayed mux startup with mixed packet time bases and EOF,
and pre-mux buffer exhaustion. A scratch build that selected the later buffered
DTS failed the packet-order assertion in the same graph fixture. See the
[initial qualification receipt](qualification.json). The
[scheduler controls receipt](control_qualification.json) records the 44-entry
builds, contended mutex and condition tests, allocation failures and comparison
with the composed FFmpeg command.
