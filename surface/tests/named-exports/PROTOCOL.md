# Named callable modules

Freeze this contract before extending emission. The existing `emit-core-export`
command emits `surface_export`. Two independently generated modules therefore
collide in one Core import graph. The [DefraDB clients](https://github.com/vive-code-lang/defradb/tree/main/ports/defradb/surface) exposed
the collision when imported together. Manual header edits helped isolate its cause.
The compiler must let callers name their exports directly.

## Opt-in contract

Add `--export-name NAME` only to `emit-core-export`. Its omission preserves the
current emitted source, source maps and callable ABI. An explicit name selects
one public Core procedure without renaming the Surface declaration, changing
its public API fingerprint, changing output order, or changing trap behavior.
Names must be a single ASCII identifier. Reject empty names, punctuation,
whitespace and a collision with any public procedure in the supplied provider.
Argument failures must not write an output or source map.

Both inline and shared calls must compose. In named shared emission, generated
helper procedures must remain private to that emitted module; two modules with
the same Surface helper spelling and generated helper numbering must coexist.
The selected export name must not collide with a generated helper. This requires
checking actual Core privacy and imports, not assuming that different filenames
isolate public procedure names. Ordinary duplicate public exports still reject
through Core. No automatic name inference, runtime loader or provider grant is
introduced. Existing unnamed output remains a control.

## Independent acceptance

The frozen left/right sources both declare `step`, but compute different
functions. An ordinary handwritten Core client calls both named entries and
returns their two results. Literal cases cover success, helper arithmetic traps
and public entry guards. Run inline/shared and mixed-mode pairs. On failure,
native output sentinels must remain unchanged. Duplicate default exports and
external helper access must reject at the intended Core boundary.

A second path must compose the actual array-compatibility and document-stream
Surface modules. Use independent input/expected-result cases, not output derived
from the compiler under test. Keep the original modules unchanged. Include
zero-valued alternatives, input-domain failures and inactive outcome padding
where the selected public contracts require it.

Test CLI validation and library-name collisions; a bound provider's operation
cannot be shadowed by the chosen export. Preserve default emitted bytes, maps,
API metadata and located diagnostics. Require both C compilers, both optimization
levels and sanitizers, and an admitted wrong-helper or wrong-result control that
the oracle catches. Freeze any additional literal application cases before
implementation. Passing this route establishes composition, not token savings.
