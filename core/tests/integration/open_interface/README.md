# Borrowing an implementation from a plugin

[decoder.vive](decoder.vive) declares three methods, an associated type
and one generic measurement algorithm. A declaration without a list of
alternatives opens this interface to implementations selected by the host.

```vive
pub dynamic Decoder = Decode<word>;
```

[The host](host.vive) takes a `ref<Decoder>`. [The plugin](plugin.vive)
implements `Decode` for a concrete `Scale` using private procedures.
Calling the algorithm with a `ref<Scale>` specializes it statically.
Calling it with a `ref<Decoder>` uses the table in the borrowed descriptor.

Build `vive`, `nativeC` and `packageCore` under `core/`. From this folder
you can then generate both sides of the C boundary.

```sh
c=../../../.lake/build/bin/nativeC
$c export-vtable plugin.vive Decoder Scale vive_scale out
$c export-many --interface out/host.json host.vive out run vive_run \
    --trust-foreign-module decoder.vive
```

The exporter checks all methods and associated types before emitting
`vive_scale.c` and `vive_scale.abi.h`. It shares a constant table across
instances and gives each entry a typed adapter. For a linked plugin, use
the generated binder.

```c
#include "vive_run.abi.h"
#include "vive_scale.abi.h"

const vive_scale_state scale = {.field_factor = 14};
vive_scale_view reader = vive_scale_bind(&scale);
uint64_t result;
bool ok = vive_run(&reader, (const uint8_t *)"abc", 3, &result);
```

[The C client](host.c) loads the same table at runtime with
`dlopen` and `dlsym`. The [test](check.py) calls two states through
one table, then repeats the calls with a host built from an archived
interface. Run `python3 check.py` in this folder.

## Lifetime and trust

An open receiver is a shared reference. Its descriptor holds two pointers,
one to immutable state and one to a table of functions in declaration
order. Vive code cannot construct or own the descriptor. Its methods must
use the scoped C ABI. Value arguments travel by value. An editable byte
view lends writable storage. Methods cannot write back to a value
argument, transfer ownership or return a loan.
Each C function takes an opaque `const void *` first and returns a boolean
status. The plugin exporter requires C-representable state and fresh,
success-only results. A refused or faulted export leaves these results
untouched and returns `false` across the C boundary.

The C compiler checks the declared table shape. A loader must supply the
matching implementation and keep the library, table, state and descriptor
alive through every call. The host must preserve the read loan and the
plugin must honor the typed, synchronous, non-retaining, nounwind contract.
These obligations are trusted. The module declaring the open descriptor
requires a foreign-code grant when dispatch is reachable. A package
records that grant under `[native].trust`. Reference execution cannot
call host-supplied functions.
