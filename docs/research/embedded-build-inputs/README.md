# Explicit dependencies for embedded Lean text

A six-control isolated Lean4.19/Lake toy reproduces stale embedded text after an
unregistered include changes. An explicit `input_file` referenced by the library's
`needs` fixes the tested incremental invalidation. This is development-tooling
evidence for [issue314](https://github.com/vive-code-lang/vive/issues/314), not a
measurement of Vive compiler speed or evidence that any current Core artifact
contains stale text.

The two-module toy embeds watched.txt and hidden.txt through `include_str`; its
initial Lake configuration registers only watched.txt. The witness executable
prints the captured strings and does not read either file at runtime. Expected
literals were authored in the independent UNRUN recipe before Root executed it.

| Control | Mutation/build | Exact stdout |
| --- | --- | --- |
| A | Initial warm build | `W0:H0\n` |
| B | Only unregistered hidden changes to H1; warm build | `W0:H0\n` |
| C | Fresh cold workspace with W0/H1 | `W0:H1\n` |
| D | Watched changes to W1 in warm workspace | `W1:H1\n` |
| E | Register hidden with an input target and needs | `W1:H1\n` |
| F | Only hidden changes to H2; fixed warm build | `W1:H2\n` |

All twelve recorded build/witness commands return0. A/B have identical recorded
witness size/SHA256 and independently compared saved Payload products, despite
the changed hidden file. The cold control and registered-input control distinguish
stale compilation from an ineffective mutation. F matters because changing
configuration alone in E could rebuild without proving later tracking works.
The saved audit verifies sixty retained Payload products, complete permitted
source mutations and all stdout/stderr files. It invokes no compiler or witness.

Primary installed sources explain the result: `Lean/Elab/BuiltinTerm.lean:339`
reads `include_str` text without registering a build dependency. Lake's
`Build/Module.lean` parses module-import headers and combines source/import/
explicit-extra-dependency traces; `Build/Library.lean` selects library needs and
`Build/InputFile.lean` traces the configured input file. The installed Lake
inputFile fixture also labels includes outside its selected inputs untraced.
The original primary-source review and unexecuted recipe remain separate records.

Root ran this small sequential control in an owned `/tmp` tree with low priority
and LEAN_NUM_THREADS=1, without changing Core, its tools or shared caches. The
sixteen existing Core/compiler/embedded-input objects did not change. Current
Core explicitly names four Lake inputs but embeds five source members, including
word_byte_lanes. The toy supports coordinating a focused fifth-input control
with Core's owner; it does not reproduce stale Core behavior or authorize a Core
edit. Existing build/source approvals and their trust limitations remain intact.

Witness executables and both live toy caches were retired after inspection;
cleanup reports16,785,408 allocated bytes reclaimed. Raw evidence retains sixty
small saved Payload products, including six relocatable object files, outside
those retired caches. It contains no witness executable or Lean toolchain.
Because full witness binaries are gone, their historical A/B equality is a
recorded size/digest observation, not a fresh independent binary comparison.
Initial tool identities are saved; final equality is the producer's guarded
successful result rather than separately serialized final tool records.

These finite Linux controls use byte-traced (`text=false`) inputs and do not
qualify Core's separate line-ending policy, complete dependency extraction,
artifact-to-source proof, native correctness, cross-platform behavior, a new
qualification default or whole-agent efficiency. Root owns any later promotion,
Core-owner coordination and Conventional Commits.

The focused Core fix and its warm/cold qualification are owned by Jeff's team.
The toy and its dependency profiles are separate from current Surface/native
qualification and do not change its pinned compiler artifacts.

Primary references: [Lean 4.19 include elaborator](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/BuiltinTerm.lean#L339),
[Lake's input-file fixture](https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/tests/inputFile/test.lean),
and [Lake module build dependencies](https://github.com/leanprover/lean4/blob/v4.19.0/src/lake/Lake/Build/Module.lean).
The result also has independent local execution evidence; source reading alone
was not treated as a reproduced failure.

Raw evidence is retained in the [private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05),
asset `core-include-trace-control-20261107.tar.gz`, optional restore group
`embedded-build-inputs`. The archive contains 130 members and 284,073 bytes,
without witness executables or live caches. Restore with
`python3 scripts/artifacts.py restore embedded-build-inputs --from release`.
