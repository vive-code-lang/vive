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

At source/tools `1431e7cc`, six accepted client controls pass **852 Reference /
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

Each model request sees one fixed language primer, shared operation semantics,
the task and actual selected interface text. Core gets five exact type/procedure
declarations from its provider; Surface gets the exact public bag source. The
runner copies unmodified library fixtures for compilation. This is controlled
source retrieval supplied by the runner, not a tool-using model choosing which
files to browse. Those distinct workflows need separate measurements.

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
