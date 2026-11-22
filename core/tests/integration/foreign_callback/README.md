# Scoped callbacks from C

A C provider can drive a sequence of calls into a checked Vive worker. Bind
the provider in the module that owns the grant.

```vive
interface Visitor {
    fn line(edit self:Self, part:bytes) -> weight:word;
}

extern c noescape walk<C>(edit ctx:C, data:bytes) -> sum:word = visit_lines via Visitor.line<C>;
```

The first input is the state of the callback. It can be a nominal value or
a shared reference. A method call specializes on that input. The remaining
driver parameters have their ordinary scoped C representation. For example,
the generated provider header declares the equivalent of

```c
bool visit_lines(bool (*line)(void *, const uint8_t *, size_t, uint64_t *),
                 void *ctx, const uint8_t *data, size_t len, uint64_t *sum);
```

The [C provider](client.c) splits its input into lines and calls
`line(ctx, data + start, length, &weight)` for each one. The
[Vive closure](lines.vive) uses an editable row counter and a captured
limit. The [typed example](typed.vive) calls a named worker with a shared
context, a borrowed C record and a slice of words.

## Contract

Core checks the selected procedure, its input and output types, access to
the context, and its occupancy on success and refusal. The context must
survive both ordinary exits. A callback cannot return a loan to C. Fresh
outputs are staged and copied only on the promised exits. A fault stops
further execution of the callback in this invocation and propagates to the
Vive caller even if C reports success.

The provider is trusted. It must invoke the callback synchronously on the
calling thread, pass the original opaque pointer, honor the declared
layouts, lengths and exclusive access, and never unwind through the
boundary. It may invoke the callback zero or more times before returning.
It must not retain the callback, the context or any borrowed input.
The memory behind an argument handed to the callback must remain valid
until that invocation returns. An ordinary refusal returns `false` to C.
The driver decides whether to stop or continue.

Use `nativeC export-many --interface` with `--trust-foreign-module` for
the declaring file. Include the generated `.providers.h` and `.abi.h`
in the C client. A package records the grant under `[native].trust`.
The Reference interpreter does not execute C providers.

Build `vive`, `nativeC` and `packageCore`, then run
`python3 core/tests/integration/foreign_callback/check.py` from the root.
The test links the same client against direct C exports and a static package.
