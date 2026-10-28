# Mutable-child exchange in the reference machine

The generated exchange worker takes a backing buffer, its child’s first cell and length, a child-relative index, and the value to exchange. The checked body compares the index with the child length, adds it to the first cell, exchanges the resident, and returns on the success or refusal edge. The receiver inspects the complete five-instruction body, including the register numbers and both destinations of every instruction. It also checks the five-formal, one-local frame layout in the compiler’s output.

`refused` and `accepted` execute the real `Reference.Machine.frame` and `exec`. They quantify over an arbitrary initialized `Array Value`, incoming `Value`, allocator state, allocation policy, continuation stack and remaining fuel. A refused child index takes two instructions and preserves the full starting frame, replacement and memory. An admitted index takes four instructions. It returns the displaced value in the item slot, writes the replacement at the mathematical backing index, and leaves allocator state unchanged. At root the machine returns the resulting frame. In a nested call it restores the ordinary formals into the saved caller and continues at the selected edge with the remaining fuel.

Success assumes that the supplied child fits the representable initialized length. `ExclusiveSlices.translated_index` then proves the machine-word addition does not wrap. The receiver binds the theorems to the actual worker emitted for the independent cross-module `apply_siblings` client. The study does not prove that every possible wrapper or forwarding path establishes the fit premise, or that a native emitter preserves the checked worker.

With Lean 4.19, normal Core imports, and the independent Xatu source `26cd0265` available, run from this directory with `CORE_LIB` pointing to the compiler’s `core/.lake/build/lib/lean` and `CLIENT` to the original `core/bench/typed-slice-loans/lexical/halves.vive`.

```sh
LEAN_PATH="$CORE_LIB" lean -o ExchangeMachine.olean ExchangeMachine.lean
LEAN_PATH=".:$CORE_LIB" lean --run Receiver.lean "$CLIENT"
```

## Where the two ranges come from

`SplitWrapper.refuses` and `SplitWrapper.enters` cover the actual seven-instruction split wrapper generated for the six ordinary operands of the independent client. The wrapper reads the initialized length of the live buffer. A cut beyond it returns with the original eight formals intact. The measured length and the literal zero remain in private scratch slots. A valid cut reaches the real callback frame with one backing operand and the ranges `(0, cut)` and `(cut, size−cut)`. The saved caller records the same argument mapping and both real continuation PCs. The length premise states that the initialized cell count is representable as a Core word.

`SplitWrapper.forwards` executes the next real call for either forwarding order. It preserves each start/count pair, the backing, all six ordinary arguments and the saved caller edges. The receiver checks both complete CFGs and follows their actual name bindings to checked private callbacks. The reversed control changes only the two child argument names in the independently authored source. Both packages check 29 procedures on `ff59b3a8`. The three wrapper/forwarding theorems use `propext` and `Quot.sound`.

Use a private copy of the client checkout for the reversed source. `LEXICAL` names its `core/bench/typed-slice-loans/lexical` directory. Compile `ExchangeMachine.olean` as above, then run the wrapper receiver.

```sh
sed 's/call apply_siblings<T> left right/call apply_siblings<T> right left/' \
  "$LEXICAL/forward_pair.vive" > "$LEXICAL/reverse_forward.vive"
LEAN_PATH=".:$CORE_LIB" lean -o SplitWrapper.olean SplitWrapper.lean
LEAN_PATH=".:$CORE_LIB" lean --run SplitReceiver.lean \
  "$LEXICAL/forward_pair.vive" "$LEXICAL/reverse_forward.vive"
```

These statements bind the observed callback arity and two forwarding orders. General source elaboration, native refinement and task lifetime remain separate obligations.

## Custody across successive exchanges

`ExchangeHistory.lean` uses the returned registers of `Reference.Machine.exec` to determine the backing and displaced item at each step. For a valid child extent, `call_has_step` gives the execution at the supplied index and the resulting custody step for the selected replacement slot. The returned status is true exactly when the index is below the child length. `history_preserves` covers an empty history or any finite sequence of these worker calls. The backing length and allocator state stay equal, and the caller’s replacements together with the resident values form a permutation of their original contents. `obligations_preserved` applies any projection from a value to a list of obligations. It preserves the multiplicity of nested owners even when payloads are equal.

The history starts at each worker entry with a valid child extent and enough instruction fuel. It models the caller selecting one existing replacement slot and retaining its other slots. Establishing this call discipline for an arbitrary callback body is a separate proof obligation.

`HistoryWitness.lean` reads the two real checked source packages. In each generated worker it executes eight exchanges over six nested owners with identical word payloads and distinct owner IDs. The sequence alternates child ranges and replacement slots, refuses an out-of-range index, the largest word and an empty child, and observes every intermediate owner position and the allocator state.

```sh
LEAN_PATH=".:$CORE_LIB" lean -o ExchangeHistory.olean ExchangeHistory.lean
LEAN_PATH=".:$CORE_LIB" lean -o SiblingOrder.olean SiblingOrder.lean
LEAN_PATH=".:$CORE_LIB" lean --run HistoryWitness.lean "$LEXICAL/halves.vive" "$LEXICAL/forward_pair.vive"
```

## Running both siblings in either order

`SiblingOrder.split_commute` starts with one initialized backing, a valid cut and one replacement per child. It runs the actual checked exchange worker once per child. In either order the final backing is identical, each child receives the same displaced value and status, and all allocator fields retain their initial values. The theorem permits arbitrary nested resource values, indices and valid endpoint cuts. The more general `commute` theorem also permits a gap between the two child ranges.

Both calls execute in this statement. The receiver runs seven disjoint pairs in both orders on each real generated worker, checking six owner identities with identical payloads. Two controls demonstrate the premises. Passing the same resident cell to both calls in a raw worker frame changes which owner each child receives. A caller that stops on the first refusal can skip the sibling’s write. The theorem compares completed reference-machine calls. Thread scheduling and native memory ordering have separate contracts.

## Returning from a split callback

`returns` and `returnsForwarded` start at the callback’s actual return instruction with its declared child formals. They execute that instruction and the generated wrapper’s return in the reference machine. On success and refusal the outer continuation receives the edited backing, the returned ordinary operands and the original order of child descriptors. The split wrapper passes the cut twice. The left length and right start restore the same word to that one caller slot. The transfer reads only the formals, so a private local tail does not change the caller’s result. The callback’s own checker determines which local obligations it may carry to a return.

The two source packages also run five complete callback histories each. A cut at one leaves child lengths one and three. The cases observe both return edges, a refusal after an earlier write, a cut that refuses before entry, and an index admitted only when the forwarder reverses the two children. Each run observes the full backing and all seven caller operands after return. These concrete histories start at the wrapper entry. The two theorems quantify over callback return states with the declared descriptor words, arbitrary private locals and arbitrary outer continuations.

`cut_retained` uses the compiler’s two certificates for the repeated scalar argument. The left child’s length and the right child’s start both equal the incoming cut at every visit in the callback’s reference history. `returns_checked_cut` therefore allows the two returned words to be supplied independently. The receiver checks both certificates on the real direct and reversed forwarding packages. The return theorem still starts at a reached ordinary return with the declared backing and other formals in place.
