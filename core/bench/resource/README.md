# Resource custody in native code

Run `python3 bench/resource/check.py` from `core/` after `lake build`. It checks a direct drop, a drop through two generic calls, a fault in a callee while its caller owns a pending value, a reflexive comparison whose impossible branch contains a fault, and an importing module that tries to mint a receipt. The reference interpreter and optimized C export run the transaction and collection examples, including first-attempt projection, recovery from a refused projection, and two refused projections. The native caller checks that an error leaves its output word untouched.

## Code size of the type rule

We compiled the [transaction client](../../examples/resource/client.vive) twice on Linux x86-64-v3. The second copy used `private record` in place of the two `resource` declarations in [its library](../../examples/resource/transaction.vive). Both versions performed the same allocation and checked both reply tags. Inside each toolchain, the exported function's instructions and relocation entries were identical. Clang 18.1.3 emitted 108 bytes and GCC 13.3 emitted 124 bytes. The resource version emitted one structural drop helper in its C text for the ordinary receipt. The private-record control emitted two more for the unsettled states. The C compiler eliminated the unused helpers from the control.

Reproduce from `core/` on Linux with GNU binutils.

```sh
out=$(mktemp -d)
mkdir "$out/resource" "$out/plain"
cp examples/resource/*.vive "$out/resource/"
cp examples/resource/client.vive "$out/plain/"
sed 's/^resource /private record /' examples/resource/transaction.vive > "$out/plain/transaction.vive"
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

The reference machine releases a faulting frame’s live slots in reverse order, then processes its saved callers from the nearest to the oldest. Within each value it visits owning fields and initialized elements. Borrowed views and vacant indexed cells contribute no owner. Lean proves a complete account for every finite reference value and stack. If the starting owners and host tokens are distinct, still live, and fit in the accounted storage, each receives one release entry and the corresponding capacity is restored. The theorem assumes that starting ownership condition. Relating every source instruction to it and relating a trusted provider’s real cleanup to the model are separate obligations. [Evaluator](../../Vive/Values/Reference/Primitive.lean) · [Proof](../../Vive/Values/Reference/ReleaseProof.lean)

The [recursive client](fault-stack/stack.vive) holds two owners per frame and distinguishes normal refusal from fault with a caller-visible byte. At depths 0, 2, 7 and 31, the receiver compares the reference and native release order at every allocation failure, on empty and one-byte outputs, and on the two terminal exits. Its mixed-value check covers sparse indexed cells, both live regions of a compactor, nested host tokens and borrowed aliases. From `core/`, run `python3 bench/resource/fault-stack/check.py . /tmp/vive-fault-stack`. The optional `--sanitize` flag runs the native side with ASan and UBSan. [Receiver](fault-stack/check.py) · [Reference cost and raw samples](fault-stack/timing/README.md)
