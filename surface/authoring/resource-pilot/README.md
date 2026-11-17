# Resource agent development pilot

The first [generation diagnostic](DIAGNOSTIC.md) passes all six clients after
repairs, but teaching defects and mixed provider model metadata prevent a
controlled token comparison. Its failures, source and both usage views are
retained. Corrected primers, release screening and model checks precede another
cohort; no minimum token gate is established.

This extends the earlier scalar generation/repair work to the three already
public resource clients: vector fill/drain, one push/pop, and larger-of-two through
a real vector. The [protocol](PROTOCOL.md) counts failed turns, fixed teaching,
exact supplied interfaces and bounded compiler/test feedback. These visible tasks
do not constitute held-out S3 acceptance or adaptive agent retrieval.

Corrected [protocol v2](PROTOCOL-v2.md) is now physically qualified at source/tools
`8ddef579`: the six original clients plus the Core-authored wrapper-only release
control pass **1,044 Reference / 4,176 native observations**. The same eight
admitted wrong-policy controls are detected. The [separate v2 record](../../../docs/spec/results/surface-resource-agent-qualification-v2.json)
preserves that run; it is not another model cohort.
The same seven controls and eight mutants repeat after the deque carry at
source/tools `9b94ea41`, with identical expected observations. Its [reconciled
record](../../../docs/spec/results/surface-resource-agent-qualification-v2-reconciled.json)
keeps that execution separate from `8ddef579`; the compiler, vector and compaction
source files were unchanged by the carry.

The separately frozen v2 cohort at `a276418b`, using those `9b94ea41` tools,
stopped on its first request: Opus 5.5 returned an explicit provider refusal,
with no program and **12,303 reported tokens**. Both usage views agree. No
language grading or native execution ran for that request, no Core request ran,
and no retry or alternate model followed. The [stopped record](../../../docs/spec/results/surface-resource-agent-stopped-v2.json)
preserves the exact prompt, refusal and accounting; `stopped.py --check RECORD
--counts` independently validates it. This is neither a Surface rejection nor
a token comparison. The CLI's $0.174128 list estimate is not an invoice.

The original qualification at source/tools `1431e7cc` has six client controls passing **852 Reference /
3,408 native observations**. Eight admitted wrong-value or wrong-allocation
programs are detected by the independent observations. Surface runs both call
strategies; native profiles include Clang O0/O2, GCC O2 and Clang ASan/UBSan.
The earlier qualification at `f2949453` remains a separate local run. The
[retained current record](../../../docs/spec/results/surface-resource-agent-qualification.json)
contains actual commands and observations without generated C or binaries.

The runtime oracles are unchanged from the qualified resource study. The grader
checks ABI shape before calling native output, exact allocation/refusal/release
histories, untouched trap outputs, and sanitizer diagnostics. Required-operation
source screening is deliberately coarse; passing behavior still needs a source
review and is not a proof of the algorithm or native compiler.

Historical cohorts supplied Core with five exact type/procedure declarations
and Surface with the exact public bag source. Their saved prompts and protocols
remain unchanged. A prospective [v3 cohort](PROTOCOL-v3.md) instead supplies Core
with freshly checked declaration metadata for init/push/pop/drop, retaining all
selected frame fields and named-type dependencies; logical provider headers
alone omit required default/type context. Surface still receives exact bag
source. The grader copies unmodified libraries for compilation. This remains
runner-supplied retrieval, distinct from a model choosing files to browse.

```sh
python3 surface/authoring/resource-pilot/qualify.py \
  --artifacts /tmp/vive-resource-qualification \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION
python3 surface/authoring/resource-pilot/retain.py \
  --check docs/spec/results/surface-resource-agent-qualification.json
.venv/bin/python surface/authoring/resource-pilot/run.py \
  --artifacts /tmp/vive-resource-generation \
  --qualification /tmp/vive-resource-qualification/qualification.json \
  --lake /path/to/pinned/lake --claude /path/to/claude \
  --core-tools-built-from FULL_REVISION
```

New v3 model runs require a fresh current-source/tool qualification with its accepted release control.
The original six-control record remains historical evidence.

Use a clean, committed checkout with the exact qualified Core tools. `--resume`
reuses the existing generation directory only after checking bound source and
request records. An orphaned request may already have consumed tokens; inspect
it before continuing. The runner saves the response before grading and refuses
changed compiler/grader inputs. Missing provider usage is unknown, never zero.
Record every failed source and repair; do not rewrite submissions or tune the
primers during a cohort. Local raw artifacts remain ignored.

The runner now sets per-request `switchModelsOnFlag: false` and an explicit
model allowlist. It preserves refusals rather than switching models. Every
response is saved before checking declared model identity and agreement between
top-level and per-model usage. A mismatch or provider refusal ends that cohort
before language grading; it cannot be resumed as a clean comparison. This does
not change the completed diagnostic or guarantee the provider's routing.
