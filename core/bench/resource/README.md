# Resource custody in native code

A resource carries an obligation that survives a call until its owner explicitly settles it. For example, a pending transaction can return to its caller on refusal. The caller must still finish it. Start with the [resource library](../../std/resource.md) for the source contract.

From `core/` with the [compiler built](../../README.md#try-it) and a C compiler available, compare Reference and native outcomes.

```sh
python3 bench/resource/check.py
```

The [driver](check.py) checks a direct drop, a drop through two generic calls, a fault in a callee while its caller owns a pending value, a reflexive comparison whose impossible branch contains a fault, and an importing module that tries to mint a receipt. The reference interpreter and optimized C export run the transaction and collection examples, including first-attempt projection, recovery from a refused projection, and two refused projections. The native caller checks that an error leaves its output word untouched.

## Follow an obligation across a boundary

- [Owned read](owned-read/README.md) follows the buffer and request ID when a read completes during cancellation. The target receipt releases the buffer. The ID becomes reusable after both receipts.
- [Read continuations](read-continuations/README.md) passes each combination of outstanding obligations to a handler with the matching parameter types.
- [Stored choice](escaping-choice/README.md) retains one of two resource types across a return, then moves the live payload to the caller that consumes it.
- [Cleanup across a fault](#cleanup-across-a-fault) traces the order in which the machine releases owners as it unwinds recursive calls.
- [Concurrent transfers](../concurrency/README.md) follows resources across workers. [Native adapters](../foreign/README.md) checks the host implementation of release and join.

## Code size of the type rule

We compiled the [transaction client](../../examples/resource/client.vive) twice on Linux x86-64-v3. The control replaces the two public resources with opaque records in [its library](../../examples/resource/transaction.vive). Both versions performed the same allocation and checked both reply tags. Inside each toolchain, the exported function's instructions and relocation entries were identical. The earlier comparison measured 108 bytes with Clang 18.1.3 and 124 with GCC 13.3. Running the recipe below with the Vive 1.0 compiler at `b5cd0ffa46` and the same C compilers gives 109 and 140 bytes, respectively. Each pair still has identical instructions and relocations. The resource version emitted one structural drop helper in its C text for the ordinary receipt. The opaque-record control emitted two more for the unsettled states. The C compiler eliminated the unused helpers from the control.

Reproduce from `core/` on Linux with GNU binutils.

```sh
out=$(mktemp -d)
mkdir "$out/resource" "$out/plain"
cp examples/resource/*.vive "$out/resource/"
cp examples/resource/client.vive "$out/plain/"
sed 's/^pub resource /pub opaque record /' examples/resource/transaction.vive > "$out/plain/transaction.vive"
for kind in resource plain; do
  d="$out/$kind"
  lake exe nativeC export "$d/client.vive" query vive_probe > "$d/query.c"
  for cc in clang-18 gcc; do
    "$cc" -O3 -march=x86-64-v3 -fPIC -ffunction-sections -Iruntime -c "$d/query.c" -o "$d/$cc.o"
    nm --print-size --radix=d "$d/$cc.o" | grep ' T vive_probe$'
    objcopy --dump-section ".text.vive_probe=$d/$cc.text" "$d/$cc.o"
    objdump -r -j .text.vive_probe "$d/$cc.o" | sed -n '/RELOCATION RECORDS/,$p' > "$d/$cc.reloc"
  done
done
for cc in clang-18 gcc; do
  cmp "$out/resource/$cc.text" "$out/plain/$cc.text"
  cmp "$out/resource/$cc.reloc" "$out/plain/$cc.reloc"
done
```

## Cleanup across a fault

The reference machine releases a faulting frame’s live slots in reverse order, then processes its saved callers from the nearest to the oldest. Within each value it visits owning fields and initialized elements. Borrowed views and vacant indexed cells contribute no owner. Lean proves a complete account for every finite reference value and stack. If the starting owners and host tokens are distinct, still live, and fit in the accounted storage, each receives one release entry and the corresponding capacity is restored. The theorem assumes that starting ownership condition. Relating every source instruction to it and relating a trusted provider’s real cleanup to the model are separate obligations. [Value release](../../Vive/Core/Reference/State.lean) · [Value inventory](../../Vive/Core/Reference/Destruction/Inventory.lean) · [Stack unwind](../../Vive/Core/Reference/Destruction/Stack.lean) · [Exact release and traversal](../../Vive/Core/Reference/ReleaseProof.lean)

The [recursive client](fault-stack/stack.vive) holds two owners per frame and distinguishes normal refusal from fault with a caller-visible byte. At depths 0, 2, 7 and 31, the receiver compares the reference and native release order at every allocation failure, on empty and one-byte outputs, and on the two terminal exits. Its mixed-value check covers sparse indexed cells, both live regions of a compactor, nested host tokens and borrowed aliases. From `core/`, run `python3 bench/resource/fault-stack/check.py . /tmp/vive-fault-stack`. The positional arguments are the Core checkout and scratch output directory. The receiver runs Lean in that checkout’s Lake environment. Use `--source PATH` to select another stack fixture, `--cc COMPILER` for the native C compiler or `--lean EXECUTABLE` for Lean. The optional `--sanitize` flag runs the native side with ASan and UBSan. [Receiver](fault-stack/check.py) · [Reference cost and raw samples](fault-stack/timing/README.md)

## Resource arguments across a call

A call transfers a whole value, including the owning fields of an aggregate. Lean proves that both ordinary and windowed argument checking select one position for such a resource. When the reference machine enters the call, that position contains the original value and the suspended caller's slot is vacant. Every unpassed caller slot retains its value. A failed window check takes the caller’s refusal edge with the same slots, stack and memory. On success or ordinary refusal the machine restores the callee's current slot, which may contain a replacement or be vacant after consumption. The proof starts at an admitted call with a live whole value. Preservation of global ownership across every other instruction and native callback behavior have separate evidence. [Call proof](../../Vive/Core/Reference/CallCustody.lean)

At entry, the [inventory proof](../../Vive/Core/Reference/CallInventory.lean) accounts for every slot of the callee and its suspended caller. Choose a property that excludes the empty inventory, such as containing a particular owner ID or host token. Every callee slot with that property comes from its corresponding caller argument. Unpassed slots keep their inventory. A resource held in just one caller slot therefore stays in one slot across an admitted unique transfer, including when nested inside a record. Projected byte views and initialized byte literals own nothing. The result concerns the call step under that starting assumption.

On either ordinary return, the [return inventory proof](../../Vive/Core/Reference/ReturnInventory.lean) accounts for every slot of the resumed caller. An unpassed slot keeps its value. For a repeated argument, the last corresponding formal determines what is restored. A projected formal restores its original byte parent, which owns nothing. The [return checker proof](../../Vive/Core/Check/ReturnAdmission.lean) shows that each non-scalar local without a byte literal must be vacant at an accepted return. When the reference slots agree with the checker's vacancies, no such local can carry an owner past the end of its frame. The frame certificates below establish that agreement for their supported instructions.

The [return receiver](fault-stack/ReturnSlots.lean) enters a checked procedure with a two-owner record beside two overlapping byte windows, while a file handle stays with the caller. It observes replacement, ordinary refusal, both allocation denials and consumption. Run it from `core/` with `lake env lean --run bench/resource/fault-stack/ReturnSlots.lean bench/resource/fault-stack/return-slots.vive`.

The [frame occupancy proof](../../Vive/Core/Reference/FrameOccupancy.lean) connects the checker’s per-instruction slot states to actual reference execution for owner allocation, move, drop, word comparison and jumps. For correctly occupied incoming arguments, a certified procedure that returns on either edge leaves every non-scalar local without a byte literal physically empty. This includes allocation refusal, repeated visits and joins that forget a scalar's occupancy. A fault has a separate disposal rule.

The [certificate reader](../../Vive/Core/Reference/FrameOccupancy/Certificate.lean) uses the ordinary flow analysis. Its result contains the checked proof, and source procedures need no annotations. The [receiver](fault-stack/FrameOccupancy.lean) exercises allocation denial, both routes for the same opaque file handle, and an accepted call procedure outside this fragment. Run it from `core/` with `lake env lean --run bench/resource/fault-stack/FrameOccupancy.lean bench/resource/fault-stack/frame-occupancy.vive bench/resource/fault-stack/returns.vive`. The [formal return proof](../../Vive/Core/Reference/FrameOccupancy/Return.lean) shows that each formal's physical occupancy equals the declaration on the taken exit. At the actual caller return step, the last formal for an unprojected actual supplies that slot's exact value. Every unpassed caller slot keeps its value. The receiver follows File/41 through a real Vive caller on both exits with an unpassed File/73 beside it. Its owner caller also preserves an unpassed scalar on allocation success and refusal. The receiver also runs the compositional certificate below on these callers.

The [transfer client](fault-stack/transfer.vive) passes a two-owner record beside a projected byte view and recurses while that record is live. An empty view at the deepest call forces refusal before the move. A nonempty view can reach a fault. The [return client](fault-stack/returns.vive) replaces the original word `11` with `41`, consumes the replacement on refusal and reads an unpassed owner containing `7`. The successful result is `48`. Denying any of its three allocations produces an ordinary refusal. Run both with `python3 bench/resource/fault-stack/check.py . /tmp/vive-call-custody --source bench/resource/fault-stack/transfer.vive` from `core/`. Add `--sanitize` to exercise the same programs with ASan and UBSan.

## Calls and collection loans

The [certificate reader](../../Vive/Core/Reference/FrameOccupancy/Composition/Reader.lean) checks the [local transfer rules](../../Vive/Core/Reference/FrameOccupancy/Composition/Rules.lean) against the flow states of the selected procedure and its transitive callees. The [execution theorems](../../Vive/Core/Reference/FrameOccupancy/Composition/Sound.lean) connect this certificate to the [input and return contracts](../../Vive/Core/Reference/FrameOccupancy/Composition/Contract.lean). `history` proves that definite slot occupancy agrees with the Reference machine at every visited instruction of the entry frame. `returned` proves the declared occupancy of every formal and vacancy of each local that cannot be forgotten and has no byte initializer. On the taken exit, an initially live unscoped reference that stays live retains its entry value. A live `ref<T>@root` result is a chain of concrete field or resident projections from that named input. Callers substitute actual slots for formal roots before applying the ordered return writes.

The [ordinary and destination readers](../../Vive/Core/Reference/FrameOccupancy/Composition/Sites.lean) share the declaration, entry and flow checks. Each reader supplies its own instruction rule. For ordinary primitives, the [transfer functions](../../Vive/Core/Reference/FrameOccupancy/Transition.lean) compute the frame on success and any possible refusal. The [operation proofs](../../Vive/Core/Reference/FrameOccupancy/Operations.lean) connect those facts to Reference execution. Both readers use one [slot table](../../Vive/Core/Check/SlotNames.lean) for entry and instruction checks. They compute frame facts on demand. Lean proves that the cached facts agree with the declared slots and flow states at every index.

For destination arenas, the [single-arena](../../Vive/Core/Reference/FrameOccupancy/Arena/Linear/Check.lean) and [scoped](../../Vive/Core/Reference/FrameOccupancy/Arena/Scoped/Check.lean) proofs apply different rules to the declared [pools, views and tickets](../../Vive/Core/Reference/FrameOccupancy/Arena/Operands.lean). Both use the [hosted worker profile](../../Vive/Core/Reference/Interleaving/HostProfile.lean) to check control flow and provider declarations. Their [operand checker](../../Vive/Core/Reference/FrameOccupancy/Arena/OperandRules.lean) checks routing at every instruction and occupancy wherever the flow analysis supplies a full row. Instruction failures from either profile and the [destination frame reader](../../Vive/Core/Reference/FrameOccupancy/Arena/Certificate.lean) give the procedure name, instruction index and reason. Run `lake env lean --run std/tests/sync/Arena.lean` from `core/` to exercise both profiles.

For a linked graph `p`, pass [`p.declarations`](../../Vive/Core/Declarations/Linked.lean) to `FrameOccupancy.Composition.certify p.declarations p name`. Its procedure table contains the specialized callees used by the checked instructions. When a frame, typing or scheduler check cannot establish an obligation, its [failure](../../Vive/Certification.lean) identifies the procedure, the instruction index when available, and the reason. Use that site to inspect the first gap in the proof.

For hosted workers, [`Hosted.controlFor p names mode`](../../Vive/Core/Reference/Interleaving/HostReader.lean) checks declarations and control flow in the supplied order. The failing name comes from that list, so the reader needs no separate entry name. Set `mode` to `true` to admit explicit faults. [`Hosted.unwind`](../../Vive/Core/Reference/Interleaving/Unwind.lean) then requires ordinary exits throughout each launched worker's call graph.

The [scheduler operand check](../../Vive/Core/Reference/Interleaving/Runnable/Operands.lean) visits resolved procedures in the supplied order and instructions in ascending order. It checks operands where flow analysis supplies a full frame. The [certificate reader](../../Vive/Core/Reference/Interleaving/Runnable/Reader.lean) pairs that evidence with a [protocol grant plan](../../Vive/Core/Reference/Interleaving/Authority/Plan.lean). The [progress theorem](../../Vive/Core/Reference/Interleaving/Runnable/Certificate.lean) requires a separate history of well-typed visits, which supplies that frame at each running instruction.

The host supplies the declared argument count and occupancy, live byte descriptors, and the outer field counts of live plain products. The proof establishes the corresponding preconditions at each supported call. It covers ordinary returns, including allocation refusal, read loans, last-use cleanup, packing, unpacking and taking an indexed resident. Projected byte calls, foreign or dispatched bodies and unsupported primitives have no certificate. Multi-root and scoped-record origins, termination, fault cleanup and native pointer identity are outside this theorem.

The [deque read proof](../../Vive/Core/Reference/DequeRead.lean) checks the actual lowered operations and resolves the wrap helper. For any ring with `length ≤ capacity ≤ 2^63` and an in-bounds head when nonempty, `execute` proves that `deque_get` selects the exact resident at `(head + index) % capacity`, and `deque_front` selects index zero. Out-of-range indices and vacant cells return refusal. The proof determines the complete returned frames and unchanged memory for any policy with at least 13 and 16 interpreter steps, respectively. These bounds apply only to the recognized code.

Lean callers of `DequeRead.certify?` need `DecidableEq Instr`. Import `Vive.Compiler.Correspondence.Equality` to use the compiler’s instance.
Resolve a reexport such as `deque_get` with [`Entries.inspectFile`](../../Vive/Compiler/Entries.lean).
Pass the resulting worker name to the certificate and the Reference machine.

Run `lake env lean --run bench/resource/DequeRead.lean` from `core/`. The [receiver](DequeRead.lean) loads the [generic deque](../../std/owned_deque.vive), certifies get, both ends and both pops, and exercises a wrapped ring of distinct owners with identical payloads. A re-admitted incorrect wrap helper still passes the origin and occupancy proof but returns the wrong owner. Both exact read certificates reject it. The pop identities and lengths are checked on concrete runs only.
