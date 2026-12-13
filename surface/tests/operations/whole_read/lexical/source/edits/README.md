# Edited providers and independent value checks

This record describes the pre-1.0 source experiments. See the [typed client and replay](../../README.md) for current instructions.

The [frozen cases](cases.json) precede the receiver implementation. They extend
the already qualified lexical source, without admitting it through the public
loader or modifying `core/`. Edit an ignored copy of the actual provider at one
stable path, query it again, then parse and emit against its current interface.

The unchanged peer receiver supplies forty inputs, live handler-entry frames,
four ordinary result words, allocation attempts, releases and the released
backing word. Keep these observations rather than deriving expected values from
the Surface compiler. Distinct full-width generations expose same-type mistakes.
Run each admitted case through Core check, Reference and Clang O0/O2/sanitizers.

Reordered formals must preserve fresh emission. Reusing the old Core body is a
separate control: it still admits but returns the wrong ready-path words. A
source-level word-output swap similarly admits and must differ from the original
value oracle. Rename repair uses an explicit formal-to-field binding.

A new buffer formal returned on both exits leaves the outer types unchanged.
Its fresh context must show which caller buffer it takes; unchanged types do not
establish unchanged behavior or access. The fixture's own existing caller must
also be repaired, so the provider remains a genuinely checked module.

A handler refusal retaining `data` must reject an incompatible common exit.
The explicit repair calls the existing `on_retired` handler on that refusal.
This is a chosen recovery policy, not a claim that retirement occurred. Observe
both actual handler entries before their cleanup; keep the original trace for
every other case. Do not mint a second same-root permit to simulate an extra
caller obligation. The original fixture's single-permit assumption stays intact.

## Executed checkpoint

Matching source/tools `bdee9a0e` pass all nine cases: seven execute forty inputs
each in Reference and three Clang profiles (280/840 observations), and two
incompatible sources refuse. Both real query engines check every edited provider.
The [83 retained receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/operation-lexical-provider-edits.json)
include the wrong-value observations and both handler entries on the explicit
retained-buffer recovery path. Fresh candidate context is deliberately labeled
as unexecuted for the stale-Core control. No public admission was added.
