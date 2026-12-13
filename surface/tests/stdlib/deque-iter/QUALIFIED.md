# Checked deque anchored-iterator family

The [typed deque client](application.vive) builds a wrapped ring and checks
both cursors, the borrowed items from each end and the original residents after the
iterator closes. It attempts growth after an early close and reacquires
the ring after exhaustion. [Run the seven histories](NATIVE.md).

## Draft qualification

Six independent [histories](CASES.json) run through the ordinary public
[Source client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/deque-iter/application.vive). The client is mode-dispatched and each mode
takes one owned four-slot deque, releases it on every path, and reports the
tuple (final length, capacity, mode-local evidence mask); the refusal history
reports the empty InitRefused sum. Mode 0 iterates the whole wrapped ring
through the front cursor in logical order while iter_len falls 4→0, then
rechecks the parent's length and capacity after the close; mode 1 closes the
iterator early with two of four residents unvisited and verifies the restored
parent by growing it with a fifth push_back (capacity 4→8) and reading length
five; mode 2 alternates iter_next and iter_next_back over the odd-length
window [0,3) so the cursors meet exactly once on the middle element — the
front cursor takes third+13 — and both following reads refuse with Empty
while the parent keeps all four residents and both end values readable; mode
3 acquires the partial window [1,4), whose back end crosses the physical
wrap, and iterates it in window order (third+13, third+23, fourth+24 from the
wrapped slot 0) with the parent untouched afterwards; mode 4 exhausts an
iterator to Err(Empty), closes it, and acquires a fresh iterator on the same
deque, which reports iter_len four again and reads second+12 first, so
exhaustion leaves no residue in the ring descriptor; the final history
refuses the initial allocation.

The acquisition binds with the parent as a live view, so the deque is never
consumed and every history releases it in every path. Because an ordinary
return must consume the live owner, an unexpected branch outside an
acquisition arm settles the deque with the `settled:=deque.release(...)`
binding form first (a `match` is not accepted inside an `if` block), and a
defect recorded inside an acquisition arm — which cannot return while the
parent is still owned — is carried out through a mode-local `bad` flag and
settled after the arm closes, where the deque is editable again. The Err arm
of iter_next and iter_next_back binds nothing new (the Empty singleton); the
same reads record their evidence and fall through to the lexical close.

The lexical protocol: the Iter resource has no finalizer and no close member.
The resident exists only inside its acquisition arm — it cannot be rebound,
stored or returned (rebinding is refused with "a resident may only be used by
its lexical value projection", S_RESOURCE), it is unbound after the arm
(post-arm use is S_NAME), and its close is the arm exit itself, which is what
restores full parent access. While the resident is live the parent cannot be
edited or taken ("the parent cannot be edited or taken while its resident is
live", S_RESOURCE), although view reads of the parent are accepted, and every
registered operation must pass the issuing parent ("resident operation parent
differs from the iterator's resident", S_RESOURCE). All three refusals above
were reproduced as one-line probes of this client's shape before the packet
was frozen; a return from inside the acquisition arm is likewise refused with
"ordinary return must consume the live owner and retain exactly the borrowed
inputs" (S_RESOURCE), which is why no history returns from inside an arm.

| Check | Actual exit and scope |
| --- | --- |
| Provider snapshot | `core/.lake/build/bin/vive check core/std/deque_into_iter.vive` exit 0 and `core/.lake/build/bin/declarations --snapshot core/std/deque_into_iter.vive` exit 0; the pinned iter edges (`deque_iter`/`deque_range` take `ref<Deque<T>>` and return the `DequeIter<T>` carrier loaned from `deq`, `deque_iter_len` reads the remaining count, `deque_iter_next`/`next_back` borrow at `front` and `front+(left−1)` through the capacity wrap) were read from the `DequeIter` record in `core/std/owned_deque.vive` before the client was authored |
| Source check | 0, profile scalar-0, 45 facade functions against the current `surface/std/deque.vive` (revision `efea6f1fc`) copied to a temporary `std/deque.vive` |
| API | 0, fingerprint `47d7651bc5e2cd5657a742157c1812c70001df0280fdd087b69396fcc76fe108`, entry `run(mode,first,second,third,fourth)->Report` |
| Emitted Core | 0 for both `inline` and `shared` export modes; both programs Core-admitted (`vive check`, 90 procedures) |
| Reference | 0 for all twelve observations (six histories × inline/shared); every tuple, `allocation_attempts` (1, or 2 for the growing early-exit history), `elements_held` 0 and `fault` null matched the hand-frozen rows |

The frozen fixture was authored and validated against `513ef4c66` with the
facade members added at `efea6f1fc`; the test files are uncommitted
working-tree additions. The expectations were frozen by hand from the Core
ring internals (iter_next reads at the head, iter_next_back at
front+left−1 with the capacity wrap, range adds start to the front and sets
the remaining count to stop−start) and matched the Reference interpreter row
for row on the first run, in both call modes.

Two allocation findings are recorded rather than left implicit. The early
exit history is the packet's only growing history: the fifth push_back
requests the backing extension, so its frozen row carries
`allocation_attempts` 2, and the growth refusal is genuinely reachable — a
denial probe on the emitted inline program with `deny_allocation` 1 returns
the Unexpected words `[2,0,0,0]` through the release path, while deny 2 and
up are inert. Every other history allocates only the initial ring: deny 1 is
inert there (the acquisition packs nothing, matching the into-iterator
finding) and returns each success arm's frozen words with
`allocation_attempts` 1, while deny 0 refuses the initial allocation as
`[1,0,0,0]`. The iter and range Err arms are admitted Source; iter's is
runtime-unreachable (the acquisition allocates nothing), and range's two
guards (start above stop, stop above the length) are reachable but unexercised
in these histories.

Limits: these are finite histories over one four-slot wrapped ring shape with
values fixed at inputs 1,2,3,4; they observe only the scalar Result words and
the Reference allocator/custody counters, cover no native execution, and no
allocation-denied acquisition exists to deny. The iter and range Err arms,
the iter_len Refused arm, the growth-refused push_back arm outside the frozen
probe, and the empty-deque edges (iterating or windowing a deque with no
residents) are not exercised. The parent-loaned element is observed through
the copied-word snapshot only; no generic element type is covered. The
refusals above are Source-admission refusals over the checked word binding,
not runtime behavior, and no generic anchor, concurrent iterator pair on one
parent, or aliasing composition is qualified. These histories do not broaden
provider authority or establish database parity.
