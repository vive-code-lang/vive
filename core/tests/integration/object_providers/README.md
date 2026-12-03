# Typed C providers

The [`twice` procedure](provider.vive) asks C to create a `Window`, puts the value in a box and lends C a reference to the resident. It moves the box descriptor, lends the resident again and adds the two scan results. The [C client](client.c) checks that both calls receive the same 32-byte-aligned address.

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

extern c make(seed:i16) -> output:Window = make_window
extern c noescape scan(p:ref<Window>, data:slice<i16>, index:u8) -> sample:i32 = scan_window
```

| Vive argument | What C receives |
| --- | --- |
| `seed:i16`, `index:u8` | An `int16_t` or `uint8_t` value. Public C records and inline arrays can also cross by value. |
| `output:Window`, `sample:i32` | A pointer to temporary output storage. The worker publishes only the values declared live on the selected exit. |
| `p:ref<Window>` | A `const vv_obj_Window *` pointing at the resident. |
| `data:slice<i16>` | A `const int16_t *` and a `size_t` **element count**. |

The `.providers.h` and `.abi.h` headers share the generated C object declarations. Exporting `twice` requires `--trust-foreign-module` for `provider.vive`. The runner checks rejection both for a missing grant at export and for a slice declaration missing `noescape` at admission. Under the [foreign-input contract](../../../spec/SPEC.md#vc-013), C must respect the layout and integer refinements, initialize every promised output, keep borrowed pointers within the call and return without unwinding. Both loans stay live on success and ordinary refusal. See [object layout and stable addresses](../objects/README.md) for how the box retains its resident.
