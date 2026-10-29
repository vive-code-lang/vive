# Binary choice with owned payloads

`WireChoice<L,R>` lets the sender select one of two continuations on a single
capacity-one channel. A successful `wire_left` returns a sender at `L`.
`wire_right` returns one at `R`. Either call returns the original sender if
the channel refuses the label.

The receiver calls `wire_offer`. A refused poll returns the unselected
receiver. An accepted poll returns a sealed `WireOffered<L,R>` containing
the endpoint and the actual label. `wire_match` consumes that offer. Its
two exits publish a receiver at `L` or `R`, respectively. The peer may
already have sent its next packet before the receiver matches the offer.
[Library source](../../../std/owned_channel.vive)

The label occupies the existing queue slot. A selected branch carrying an
owner uses a second transfer for the payload. A label carries no allocation
or generic type identifier. The provider reads the slot member selected by
the checked procedures, using the existing mutex, occupancy bit and wakeup.
The compiler requires an explicit trust grant for this provider.
[Native provider](../../../runtime/owned_channel.c)

## A transaction-shaped decision

DefraDB's `Held::take(&self)` at Rust revision
`76e33a06a85d4e5108a59f2aac92070df70e51de` returns an owned transaction
when it unwraps the outer strong reference. Its other result means this
call transferred no transaction. Another handle may be active, the holder
may already be empty, or another take may be in flight. An independently
held namespace view can still prevent settlement after the wrapper has
been returned.

The Vive fixture makes that distinction with
`WireChoice<WireStep<Granted,DbCursor,WireEnd>,WireEnd>`. It exercises an
existing Rust cursor resource in place of the transaction. The service can
settle a refused payload locally or retry until the client receives the
same backing. On the other branch the client receives only the label.
The source also selects twice on one slot before matching its first offer.
[Vive client](grant.vive) · [Rust cursor](../mobile-buffer/rust-cursor/cursor.rs)

## Proof and native execution

The model connects the earlier protocol's `select/offer` and `Emit`
relation to the capacity-one provider. It distinguishes label from data
in every reachable aligned state. It keeps the received branch even if
the sender fills the slot again while the receiver holds the offer. The
queue's inventory theorem counts each application's chosen resource
across sends, receives, refusals and closes. The C mutex implementation
and its trusted foreign boundary are exercised separately.
[Choice model](Choice.lean) · [Queue](../owned-channel/Queue.lean) · [Protocol](../../../Vive/Protocol.lean)

Both Clang 18 profiles ran nine joined decisions, two attempts to select on
a closed receiver, and a nested choice that delayed its first match. Three
original Rust handles crossed threads. Three other handles were closed by
their sender after a refused transfer. All were closed exactly once. The
compiler rejected an attempt to use an empty poll as the no-transfer branch
and an attempt to discard the owner on a refused send. The two existing
duplex exports emitted the same C as the unmodified compiler and library.
[Observations](results.json)

On the measured x86-64 host, the queue occupied 120 bytes, including its
24-byte slot. In a client linking only the data operations, the stripped
executable occupied 14,432 bytes in both versions. Its text stayed at 1,053
bytes at `-O3` and grew from 923 to 985 bytes at `-Oz`. No elapsed
measurement was taken. [Data client](size-data.c)

For a finite one-way route, a label has a third successful operation after
sending and taking it. The receiver must match the held choice before it
can receive again. The sender may already have filled the slot during that
interval. For any well-typed route with `n` packets and `b` labels, Lean
proves that unfinished work always has an enabled step, every successful
step reduces the remaining count by one, and exactly `2n + b` successful
steps deliver the original sequence in FIFO order. Both endpoints then
admit an ordinary close. A nested example sends the second label before
the first match and sends an owner before the second match. [Progress and
the nested schedule](Progress.lean)

The theorem assumes both endpoints stay open until the route drains and
that the chosen finite route reaches its terminal phase. It counts successful
steps. An execution that polls a disabled actor forever can still starve
the other actor. The two physical steps use the existing queue semantics.
Matching is a separate local step that consumes the held label. The theorem
covers one lane; application wait cycles and host scheduling are separate.

Run from `core/` with a built `vive` and `nativeC`, Lean 4.19, Rust and a
Clang driver with its matching sanitizer runtimes.

```sh
proof_dir=$(mktemp -d)
lake env lean -o "$proof_dir/Queue.olean" bench/concurrency/owned-channel/Queue.lean
LEAN_PATH="$proof_dir:$PWD/.lake/build/lib/lean" lean -o "$proof_dir/Choice.olean" bench/concurrency/wire-choice/Choice.lean
LEAN_PATH="$proof_dir:$PWD/.lake/build/lib/lean" lean bench/concurrency/wire-choice/Progress.lean
python3 bench/concurrency/wire-choice/check.py /tmp/vive-wire-choice --clang clang-18
```

To repeat the data size measurement, set `runtime` to the parent's or the
candidate's `core/runtime` and repeat with `-O3` and `-Oz`.

```sh
clang-18 -std=c11 -O3 -pthread -ffunction-sections -fdata-sections \
  -I "$runtime" -Wl,--gc-sections,--build-id=none -s \
  bench/concurrency/wire-choice/size-data.c "$runtime/owned_channel.c" -o /tmp/wire-data
/tmp/wire-data && size -A /tmp/wire-data && wc -c /tmp/wire-data
```
