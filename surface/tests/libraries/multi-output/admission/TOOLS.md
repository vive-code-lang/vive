# Word-call tools, freshness and authority

**Frozen next-gate contract; normal admission stays closed.** The independent
[declaration](DECLARATIONS.md), [argument](ARGUMENTS.md) and [Fault](FAULTS.md)
qualifications establish finite internal behavior. They do not qualify normal
authoring tools, provider freshness or trusted foreign execution.

## Preserve the closed baseline first

[tools.json](tools.json) references the sixteen literal modules frozen in
[faults.json](faults.json), without rewriting their source or behavior answers.
Before changing a loader, run the actual public commands below from one clean
revision. Keep all replies, source bytes, permissions, queried declarations and
absent artifacts. Process exit zero is not necessarily successful Source checking.

| Actual route | Required current result per module |
| --- | --- |
| `./surface/vive check SOURCE --core-library PROVIDER ...` | Exit 2, `S_LIBRARY` |
| `./surface/vive api SOURCE --entry run --core-library PROVIDER ...` | Exit 2, `S_LIBRARY` |
| `surface/tools/context.py SOURCE --entry run --core-library PROVIDER ...` | Exit 2, `S_LIBRARY` |
| Inline and shared `emit-core-export` | Exit 2, `S_LIBRARY`, no Core/map files |
| Provider-bound `edit inspect` | Exit 0, authored body/revision, `validation: surface-check-failed`, `S_LIBRARY` |
| Provider-bound `edit apply` using that current revision | Exit 2, `S_LIBRARY`, unchanged source/permissions, no temporary file |
| `./surface/vive core-api PROVIDER --select deliver ...` | Exit 0, actual visible checked Core facts; no Source or execution authority |

The context route is the existing script, not a new Surface subcommand.
`core-api` takes the Core provider as its source argument. Repeat the actual
Core checker/query independently and compare the selected projection; fabricated
JSON cannot supply the baseline. The planned 128 public operations comprise
96 refusals, sixteen semantic-failure inspections and sixteen successful Core
projections. Sixteen provider checks, sixteen queries and two version commands
bring the complete receiver to 162 commands. A partial run is not qualification.

The [closed receiver](../../../cross_layer/word_closed_tools.py) is implemented
but unrun. It preserves source bytes/modes and absent exports after every route,
with atomic progress, complete command receipts and owned timeout cleanup.
Run it from its clean committed pin into a fresh ignored directory:

```sh
.venv/bin/python surface/tests/cross_layer/word_closed_tools.py \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --core-tools-built-from 765744029d50f126464c476913c4dae9939cb795 \
  --artifacts .local/word-tools/closed
```

## Then review one bounded normal candidate

The proposed S-LIBRARY-001 extension keeps private explicit prototypes and
public nongeneric Core word-only procedures. Exactly `Ok` and `Err` carry zero
to three admitted numeric-domain/Bool fields. Preserve named input mapping,
independent snapshots, active-payload guards, ordinary refusal, Fault, canonical
padding, budgets and legacy scalar Result/singleton behavior. No generic,
owner/loan/view, outcome-valued input or borrowed-byte admission follows.

Before implementation, review Surface S-LIBRARY-001/S-OUTCOME rules and both
specifications' VC-003/007/013/015/018/019 obligations. Coordinate shared spec
paths, retain stable IDs and record why unchanged Core instructions/ABI suffice.
Neither a flag flip nor an editorial parity check qualifies a connector.

Freeze these separate candidate expectations before wiring normal admission:

- **Real tool coverage.** All selected APIs and structured/source/auto contexts
  describe the authored source and complete signature closure. Inspect and apply
  use the existing provider-bound revision scope and one-body transaction.
  Checking/editing still report `core_admission: not-run`. Compare both lowering
  forms against unchanged independent runtime answers, not a private success label.
- **Freshness.** Reject stale edits after root, sibling/private helper, imported
  or unused Source changes; provider body/signature/private/unused/transitive
  changes; and equal-byte provider/import symlink retargets with old targets
  intact. Include restored mtimes. A body change can preserve its API fingerprint
  while invalidating the edit revision. Re-inspection must produce the current
  dependency-bound revision; fresh emission/runtime must observe the intended
  changed provider, rather than a cached body with an unchanged ABI.
- **Failed publication.** Invalid/injected bodies, invalid Core source and stale
  revisions leave source bytes, mode and sibling files unchanged, with no edit
  temporary or Core/map publication. Keep the existing source, edit, loaded-Core
  and tool-failure categories; build/query/I/O failure cannot fall back to stale
  metadata. Do not promise atomic multi-file capture or protection from
  noncooperating writers after final verification.
- **Foreign authority.** A successful declaration query or Surface check grants
  no trusted host execution. Re-admit the emitted Core. Refuse native export
  without `--trust-foreign-module` and with the Source/wrapper/wrong declaring
  module; accept the exact provider grant only. Execute separately authored host
  success/refusal histories with output sentinels. Never execute a provider to
  inspect metadata. Trusted host behavior and C rendering remain outside the
  modeled Core theorem.
- **Controls and publication.** Replay legacy scalar Result/singletons and the
  bounded numeric/Bool/zero-input/argument/Fault histories at the candidate pin,
  preserving original oracle versions and failed reports. Qualify actual normal
  tools and complete artifacts before paired publication. Source token savings
  alone do not establish whole-task efficiency or a deployment-size win.

These are acceptance obligations, not completed freshness/host experiments.
The exact literal edit/grant manifest and receiver remain the next independent
slice after the closed baseline; do not mark them done from this document.
