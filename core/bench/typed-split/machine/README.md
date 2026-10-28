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
