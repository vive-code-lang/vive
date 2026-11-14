# Cross-root helper sharing: implementable boundary review

Source review by Shahzad/Codex-NativeGroupCases at
`577307112258363f1ac41a52185572516bce6dac`, checked against the named implementation
boundaries by Root Codex. No builds, benchmark or target execution informed this
review. Existing [native group qualification](../../surface/tests/build/library-group/README.md)
establishes finite behavior separately; it does not measure sharing.

## Conclusion

Existing `export-local` cannot provide the requested replacement. It joins C
units but intentionally retains a separate worker namespace and lowering per
root. Its wrappers are internal `static inline`, and it does not return the
public generated headers. It can expose C optimizer opportunities, but it neither
shares a single checked helper body nor preserves the current external-header
contract as a drop-in command.

Source must first express common helper identity once **if the objective is
explicit checked cross-root sharing**, but that alone is insufficient: Core's
current native exporter still re-lowers the reachable graph separately for each
entry. A correct explicit sharing implementation crosses both boundaries.

## Exact source evidence

- `surface/compiler/shared.py:121–151`: `emit_shared` computes reachability from
  one entry, assigns local `surface_fn_N` names, creates one ByteAdapters cache,
  and emits every reachable helper. `export_groups.prepare` calls it independently
  for every selection. Common Source helper identity is already duplicated in
  the generated Core files; matching helper names across files are not identity.
- `core/Vive/Compiler/LocalExports.lean:21–32`: `localGroup` loads the Source group
  once, but calls the exporter for every root with `.embedded ...` placement.
  `joinLocal` concatenates each resulting `unit.code`; it does not deduplicate
  workers. It does validate shared providers and private namespace collisions.
- `core/Vive/Core/Native.lean:131–136`: `prepareExports` shares prepared tables and
  linear-byte analysis, then calls `renderSpecialized (p.reachable proc)` for each
  root. This is analysis reuse, not shared worker emission.
- `core/Vive/Core/Native.lean:80–101`: each root builds its own `Lowering`; embedded
  placement assigns `embeddedPrefix(symbol)`. `Module.procedureIds` and emitted
  names depend on that root's reachable graph. Identically named/identical-text
  workers from different exports cannot be safely concatenated under one name.
- `core/Vive/Core/Native/HostABI.lean:264–274`: embedded wrappers are static inline,
  header is none, and valueSignature is none without that header. Including
  external headers around this output would conflict with static declarations.
  Handwritten forwarders or regex removal of `static` would bypass the existing
  generated ABI authority and are not the recommended solution.
- `core/Vive/Core/Native/Prepare.lean:8–22` and
  `core/Vive/Core/Optimize/Pipeline.lean:169–205`: optimization, call-context
  specialization, loop-input facts, bit demands, storage and frame plans take
  one root. A union graph cannot be dropped into one arbitrary root's plan:
  all public entries must remain unconstrained external roots.

## Recommended incremental path

**Immediate small experiment: preserve current generated C/headers and test
compiler LTO as an optional backend treatment.** Compile/link the same generated
units and one-library goal with baseline flags versus explicit `-flto`; retain
all public exports, exact header/API bytes, existing independent consumers,
compile/link cost, text/rodata/full installed bytes and useful-work runtime.
No Source/Core patch is necessary for the experiment. Keep default behavior
unchanged; reject an unsupported LTO toolchain explicitly if a public option is
later added, rather than silently falling back. LTO can combine or optimize
internal helpers across units but does not guarantee deduplication, smaller
binaries or faster compilation. Do not add linker `--icf=all`, ABI rewriting or
foreign trust grants as an incidental optimization. This is a practical control
available to Rust/C++ too, not a unique Vive result.

**Then only if measurements identify retained duplication worth fixing:**

1. Add optional `emit_shared_group(checked, entries)` with one union reachability
   set, deterministic global naming, one adapter cache and one shared helper
   body per exact resolved Source function identity. Keep existing emit_shared
   and inline/default products unchanged for comparison. Public wrappers and
   helper workers need separate names even when a selected public function is
   called by another root: entry outputs start vacant/drop on trap, whereas
   ordinary helper outputs are retained live on both exits.
2. Coordinate a bounded Core multi-root emitter with Jeff. Its input is exact
   selected roots in one checked region; its output is one shared worker unit
   plus per-root wrappers and headers through existing HostABI.exportWrapper.
   It must optimize with *all* external roots and canonical worker identities,
   not reuse one root's narrower call/input/layout facts for other roots.
   Initially scalar/copyable owner-free, provider-free graphs only. Preserve
   separate grants, frame plans and public type checks; do not merge foreign
   capabilities merely because two roots share a helper.
3. Render the common worker graph once and then existing Core-authoritative
   public wrappers for each root. Preserve result field names, input bounds,
   tag/domain/zero-padding guards, trap output semantics and function addresses.
   Start without forced cross-root inlining; measure outlined shared body versus
   specialized clones rather than assuming smallest code is fastest.

The Surface-only union form can reduce emitted Source repetition and load work,
but it must not be advertised as a native code-size win while Core still uses
per-root renderSpecialized. A Core-only unit join cannot recover original Source
helper identity already lost into separate private definitions.

## Non-negotiable semantic details

- Do not conflate nominally different helpers with equal local names or text.
  Source graph resolution/module privacy determines identity.
- Every selected public boundary still uses host_entry and canonical API checks.
  Outcomes require tag, active payload and zero-padding validation; helper calls
  cannot turn an externally unchecked argument into an internally assumed one.
- `ProcedureEmitter.call` snapshots scalar/outcome arguments left-to-right before
  frame entry. A common body cannot move trapping evaluation or observable calls.
- Readonly windows retain one precise `bind_frame` adapter with span.open and
  drop on both ordinary exits. Shared adapters can deduplicate only exact keys,
  not parent backing identity or geometrically different windows.
- Core workers may differ by root-specific context, input transport, storage,
  bank/fault handling, cold/outlined placement and loop policy. Share only when
  these agree or use a conservative common plan; preserve specialized controls.

## Experiment placement

S6 should first measure current retained duplication under a matched one-library
control, with exact generated C/header inputs and independent consumers. A small
candidate uses two public scalar roots calling one private arithmetic kernel;
manual root observations and privacy/outcome/window refusals must be frozen
before any implementation. The scratch-only draft is unexecuted and is not a
registered benchmark or qualification. Retain bounded compile/runtime/size costs,
all public guards and the strongest existing control. S4 may investigate common
Source identity separately, without promising native sharing.

Keep the previous one-library backend cost findings as controls: batching only
reduced a stage, full gains were small/mixed and library sizes were unchanged.
Do not compare one new library to several old libraries or claim a whole-agent,
complete-deployment or native-refinement improvement from packaging alone.
