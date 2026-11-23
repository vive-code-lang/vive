# Checked deque into-iterator family

Five independent [histories](CASES.json) run through the ordinary public
[Source client](application.vive). The client is mode-dispatched and each mode
takes one owned four-slot deque: mode 0 converts the wrapped ring (occupied
slots 1,2,3,0 with head 1) into an IntoIter and reads its front three
residents in logical order while into_len falls 4→3→2→1, leaving fourth+24 in
the wrapped slot 0 when release_into destroys the iterator; mode 1 consumes
the whole ring through the front cursor in logical order (the wrapped slot 0
read last), takes Empty from the fifth into_next, checks into_len at four and
at zero, and releases the empty iterator; mode 2 alternates the two cursors,
so the reads run second+12, fourth+24 (back cursor through the wrap),
third+13, third+23, the cursors meet exactly once, and the following
into_next and into_next_back both refuse with Empty before release_into;
mode 3 is the into_iter refusal history, whose Err payload rebinds the
returned deque owner for a length/capacity recheck and a release while the
success arm instead checks the fresh iterator's length and releases it
untouched; the final history refuses the initial allocation. The tuple
payload is (remaining iterator length, capacity, mode-local evidence mask);
the refusal history reports the surviving deque's length. Because into_iter
takes the deque and hands back an IntoIter resource, every history settles
its owner in every path: the into_iter Err payload rebinds the returned
deque, and each unexpected branch binds the release of the deque or iterator
it still holds before the ordinary return. Even release_into's own Err arm
consumes its owner, because the member takes the iterator and both payloads
are scalars.

| Check | Actual exit and scope |
| --- | --- |
| Provider snapshot | `vive check core/std/deque_into_iter.vive` exit 0 and `declarations --snapshot core/std/deque_into_iter.vive` exit 0; the pinned into edges (`deque_into_iter` packs the deque unchanged, `deque_into_next`/`next_back` are `deque_pop_front`/`deque_pop_back` on the held ring, `deque_into_len` is the inner ring length, `deque_into_discard` the destructive closer) were read from `core/std/deque_into_iter.vive` before the client was authored |
| Source check | 0, profile scalar-0, 33 facade functions against the current `surface/std/deque.vive` copied to a temporary `std/deque.vive` |
| API | 0, fingerprint `25f91e84eb220120d57987b99d05db6717cde79bd5e06d41b5552c6b87459d08`, entry `run(mode,first,second,third,fourth)->Report` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 88 procedures) |
| Reference | 0 for both call modes, ten observations (five histories × inline/shared); every tuple, `allocation_attempts` 1, `elements_held` 0 and `fault` null matched the hand-frozen rows |

The frozen fixture was authored and validated against `7c9ec2a67` with the
Core into family landed at `c63083b4f` and the facade members added at
`7c9ec2a67`; the test files are uncommitted working-tree additions. The
expectations were frozen by hand from the Core into internals (into_next
reads at the head, into_next_back at tail−1, and the ring wraps at capacity)
and matched the Reference interpreter row for row on the first run. Two
binder notes carry over from the drain packet, not semantic: returning
`Unexpected` while the taken deque was still live is refused (`S_RESOURCE`:
an ordinary return must consume the live owner), and settlement uses the
`settled:=deque.release(...)` binding form because a `match` is not accepted
inside an `if` block. The same binding form settles the into_iter Err deque
and every unexpected-success iterator arm through `release_into`.

The into_iter Err arm is admitted Source but runtime-unreachable, and the
frozen row records that finding rather than a refusal: `deque_into_iter`
packs the deque without allocating, and the Reference allocator counts only
the ring's `slots.init`, so no `deny_allocation` index can select the refused
arm. A denial probe on the emitted inline program confirmed it: deny 1
through 4 are inert and all return the success arm's words `[0,4,4,3]` with
`allocation_attempts` 1, while deny 0 refuses the initial allocation as
`[1,0,0,0]`. The refusal-case row therefore pins `deny_allocation` 1 — the
index the conversion's pack would occupy if it allocated — and freezes the
success-arm mask (into_len four, release_into Ok) plus the payload length
four and capacity four. The refused arm itself rebinds the returned deque,
rechecks length four and capacity four, and releases it.

Limits: these are finite histories over one four-slot wrapped ring shape with
values fixed at inputs 1,2,3,4; they observe only the scalar Result words and
the Reference allocator/custody counters, cover no native execution, and no
allocation-denied conversion exists to deny (the conversion allocates
nothing beyond the initial `init`). The into_len Refused arm and the scalar
Err arms of release_into are admitted but unreachable in these histories, no
release arm runs after a refused conversion, and no generic element type is
covered. They do not broaden provider authority or establish database parity.
