# Omit terminal scalar drops, retain entry facts

Follow-up to the lazy-local result at `dcf52c67`: shorter generated code did not
improve optimized fixture size, and the Core-to-C timing trial was slower. This
screen keeps the output-only emitter's eager scalar initialization and consumed
input restoration. It removes only **word-local** drops immediately before
ordinary `return ok`/`return err` in emitted typed procedures.

Core's checked return rule permits scalar locals to remain live. Formal result
slots still obey their declared exit mask: keep their error-path drops. Preserve
all resource slots and cleanup, temporary-output drops before calls/continuations,
argument snapshot ordering, guards and helper ABI. No source/ABI change, Core
implementation edit or normal compiler mode is proposed.

First apply a test-only transformation to output-only emission and renumber its
source map without changing mapped source positions. Require actual Core
admission and the existing frozen loop/branch, consumed-word, singleton,
helper/alias and owner/resource histories. Do not weaken a behavior oracle.
Compare matched native code/files and warm compilation stages; preserve negative
results. This screen does not inherit a lazy-local or output-only qualification.
