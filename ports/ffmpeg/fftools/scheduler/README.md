# FFmpeg scheduler

The pinned FFmpeg 8.1.1 command calls 39 checked Surface procedures from
`fftools/ffmpeg_sched.o`. The scheduler keeps FFmpeg's existing public C API
and native task, queue and media objects.

| Source | Decisions |
| --- | --- |
| `registration.vive`, `release.vive` | Construct tasks, ports, sync queues and waiters. Negotiate queue sizes, allocate graph scratch, and free partially initialized graphs in ownership order. |
| `connections.vive` | Connect compatible node types, route heartbeats, close task edges and merge cleanup errors. |
| `scheduler.vive` | Walk upstream filter inputs to detect cycles. Track trailing DTS, walk downstream dependencies, select runnable sources and propagate choke changes. |
| `lifecycle.vive` | Validate connections, launch and stop tasks in dependency order, wait for completion, propagate worker errors and interrupt waiters. |
| `mux.vive` | Start muxers as streams become ready, coordinate SDP, and flush pre-mux queues in DTS order across stream time bases. |
| `encoder.vive` | Open encoders on their first frame, handle empty initialization frames, negotiate audio frame size, and drain sync queues. |
| `packet.vive`, `streams.vive` | Fan out packets and frames, propagate per-stream EOF, grow pre-mux FIFO storage, handle demux seek acknowledgements and select filter inputs. |

The C adapter exposes fields of FFmpeg's private structs, callback invocation,
atomics, pthread operations, timestamp conversion and comparison, native queues,
packet and frame references, allocation, diagnostics and the public ABI. A
downstream unchoke edge re-enters the checked walker on a fresh native stack
frame. Cycle detection uses an explicit stack in checked Surface.

From the repository root, set `stock` to the configured stock build directory
and `out` to a scratch directory, then run the following commands.

```sh
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$stock" --out "$out" ffmpeg_scheduler
python3 ports/ffmpeg/fftools/scheduler/check.py "$stock/ffmpeg" "$out/ffmpeg"
python3 ports/ffmpeg/fftools/scheduler/check_graph.py "$stock" "$out"
```

The CLI check compares full output bytes for stream copy, filtering, decoder
fanout with one early-finishing encoder, two inputs, and seek/flush. The C API
fixture runs against the stock and checked scheduler objects. It exercises an
empty schedule, a disconnected input, a three-filter cycle, startup rollback,
live cancellation, delayed mux startup with mixed packet time bases and EOF,
and pre-mux buffer exhaustion. A scratch build that selected the later buffered
DTS failed the packet-order assertion in the same graph fixture. See the
[qualification receipt](qualification.json).
