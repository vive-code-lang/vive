# Typed C providers

The [`twice` procedure](provider.vive) asks C to create a `Window`, puts the value in a box and lends C a reference to the resident. `using on fail box` frees the box if the first scan refuses. On success, `using moved := move box` transfers the descriptor and arranges to free it after the second scan. Both calls borrow through `box_ref` and forward `data` and `index` with `..`. The procedure adds the two results. The [C client](client.c) checks that both calls receive the same 32-byte-aligned address.

`advance` lends C a writable `Window` and a word with `adjust(edit p, edit tick, accept)?`. It reads `tick` after the call. A direct `extern c noescape` provider can edit a C object that stays live on success and refusal. Both exits preserve the provider’s edits. The provider must leave each value valid and release its pointers before returning. A `mutbytes` input keeps its pointer and byte count.

`revise` lends a selected range with `publish(edit rows[first,size], accept)?`. The caller supplies the default `step:i16=1`. C receives the pointer, window count, `accept` and `step`, followed by the result pointer. An empty view gives a null pointer and count zero. An invalid range refuses before C runs. On an ordinary refusal, the caller sees the edited windows and keeps its previous output count.

Run `./vive coverage core/tests/integration/object_providers/provider.vive revise`
from the repository root. `renderedObjects` proves the guard and the
temporary descriptor at the call. `providerABI` states the assumptions
about delivery and the foreign implementation.

A mutable view requires a C element type whose scalar fields admit every bit pattern. Lend the storage exclusively for the call. Edit only member bytes, preserving padding. In C or C++, use typed access only to live objects of the corresponding type. For storage backed by raw bytes, use byte offsets and `memcpy` of the fields or forward the view to a checked Vive worker.

If your C provider takes an edited input by value, change it to a writable pointer and rebuild against the generated header. Remove `edit` from the Vive signature if the input should stay by value.

A [Reference driver](../foreign_callback/Ownership.lean) supplies the updated inputs and fresh outputs separately to `Provider.commit`. [The accounting proof](../../../Vive/Core/Reference/Provider/Assets.lean) assumes that only admitted resource-free inputs change, each value retains its type, and byte writes stay inside the original grants. The host remains responsible for the C implementation and valid scalar refinements.

The same fixture lends three inline array fields of a shared record to a C provider. The provider checks their addresses, lengths and final elements. A generic Vive reader also takes one field as a typed view.

## Run the check

From the repository root, use the [Core toolchain](../../../README.md#try-it), Python 3.11+, a C11 compiler (`CC`, default `clang`) and a C++20 compiler (`CXX`, default `c++`).

```sh
./dev build vive nativeC
python3 core/tests/integration/object_providers/check.py
```

The [runner](check.py) compiles the worker once as C11 and links it to both C11 and C++20 builds of the client. With seed −3, coefficient −2 and selected value −8, each scan yields 13 and `twice` returns 26. On an invalid index, the provider writes 999 to its output and refuses. The caller's previous result stays 26. A zero seed makes creation refuse before either scan runs. Success prints `Providers observed the same aligned object across a box move and preserved output on refusal.` Run `./dev check source` for the surrounding source-form suite.

## Pass a value or lend an object

```vive
record Window repr C align 32 bias:i16 coefficients:array<i32,2> derive copy forget

extern c fn make(seed:i16) -> output:Window = make_window
extern c noescape fn scan(p:ref<Window>, data:slice<i16>, index:u8) -> sample:i32 = scan_window
extern c noescape fn adjust(edit p:Window, edit tick:word, accept:word) -> sample:word = adjust_window
extern c noescape fn publish(edit rows:mutview<Window>, accept:word) -> count:word = publish_windows
```

| Vive argument | What C receives |
| --- | --- |
| `seed:i16`, `index:u8` | An `int16_t` or `uint8_t` value. Public C records and inline arrays can also cross by value. |
| `output:Window`, `sample:i32` | A pointer to temporary output storage. The worker publishes only the values declared live on the selected exit. |
| `p:ref<Window>` | A `const vv_obj_Window *` pointing at the resident. |
| `edit p:Window`, `edit tick:word` | A writable `vv_obj_Window *` and a `uint64_t *`. |
| `edit rows:mutview<Window>` | A `vv_obj_Window *` and a `size_t` element count. |
| `data:slice<i16>` | A `const int16_t *` and a `size_t` **element count**. |
| [`rows:bytes[]`](../open_interface/rows.vive) | A `const struct vv_bytes *` and a `size_t` row count. Each descriptor has a read-only `data` pointer and a byte length `len`. |

The `.providers.h` and `.abi.h` headers share the generated C object declarations. Exporting `twice` requires `--trust-foreign-module` for `provider.vive`. The runner checks rejection both for a missing grant at export and for a slice declaration missing `noescape` at admission. Under the [foreign-input contract](../../../spec/SPEC.md#vc-013), C must respect the layout and integer refinements, initialize every promised output, keep borrowed pointers within the call and return without unwinding. Both loans stay live on success and ordinary refusal. See [object layout and stable addresses](../objects/README.md) for how the box retains its resident.
