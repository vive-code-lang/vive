# Callable native library bundle (#403)

Freeze these five Source programs, independent C callers and fourteen literal
calls before implementing build-lib. The native ABI is selected explicitly via
existing Core export-many --value-root, including Core's generated header; do
not hand-author a second signature or infer semantic facts from emitted C.
The C callers independently check dynamic inputs, nominal/Bool guards, outcome
tags/padding, selected readonly memory and traps. Payload fields are inspected
only when the generated result's ok flag is true. These calls are reused across
normal inline/shared and O2/size, not additional numerical holdouts.

Initial Linux bundle uses default symbol vive_entry, or explicit --export-name,
and contains libvive.so, generated header, selected api.json and manifest.json.
A manifest-last marker completes publication. Refuse every existing destination,
including empty directories/symlinks. Compiler/linker/freshness failure must not
publish a completed bundle or overwrite prior artifacts. Build inputs are runtime
parameters; reject --inputs specialization. Preserve existing run/build/emit.

Admit only export_groups' closed Source-defined scalar/outcome and normal
readonly Bytes/Words profile. No Core provider, owners, host, mutable roots or
native record expansion. Core rendering/CC remain trusted. No new Core ABI,
default transport policy, performance/size or whole-agent claim follows.
