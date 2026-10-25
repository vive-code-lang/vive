# Current Go helper controls

On 25 October 2026 at approximately 23:04 UTC, six focused helper cases passed against the current Go source at `a19570c8200a4e4d98fb572183157e828379cb98`, compiled with local `go1.27.0 linux/amd64`.

This is an execution of the real `internal/connor` package with an added test supplied through Go's filesystem overlay. It is **not** a Go database, GraphQL, HTTP, index, or FFI execution. It confirms helper behavior at a lower boundary than the Rust application probes. Parser coercion, schema mapping, access paths, and whole-response parity remain outside this control.

## Observed results

| Helper/input | Result | Scope |
| --- | --- | --- |
| `gt(int64(9007199254740992), int64(9007199254740993))` | `true`, no error | `gt` takes condition first and document value second; exact integer ordering preserves the unit above `2^53`. |
| `eq("2026-10-25T00:00:00Z", "2026-10-24T17:00:00-07:00", true)` | `false`, no error | Two different strings remain unequal even though they represent the same RFC3339 instant. |
| `eq(int64(9007199254740993), float64(9007199254740992), true)` | `false`, no error | Mixed numeric equality rejects the rounded neighboring value for this operand order. |
| `_all {_gt:100}` over `[]int64{}` | `true`, no error | Empty universal predicate succeeds. |
| `_all {_gt:100}` over `[]int64{101}` | `true`, no error | Nonempty positive control. |
| `_all {_gt:100}` over `[]int64{0}` | `false`, no error | Nonempty negative control. |

The `_all` cases use a small test `FilterKey` whose only behavior is to return the original data and `_gt` operator. The actual `all` → `eq` → `matchWith` → `gt` helpers run unchanged. This does not execute the production parser's construction of that key.

The Rust application probes independently showed loss of the unit above `2^53`, timestamp-looking String equality changing after index creation, and empty-array matches disappearing after index creation. These Go helper controls strengthen the comparison but do not turn it into an end-to-end cross-runtime parity test. The Rust mixed numeric equality comparison in the planner memo is still source-derived. See [Rust application probes](semantic-probes.md).

## Source and method

- Pinned Go checkout: `/root/code/vive-code-lang/.research-cache/defradb-go-20261025`.
- Declared module minimum: `go 1.26.10`; execution compiler: `go1.27.0` with `GOTOOLCHAIN=local`. No toolchain or dependency version was substituted.
- Test file: [helper_probe_test.go](go-helper-probes/helper_probe_test.go).
- Filesystem overlay: [overlay.json](go-helper-probes/overlay.json).
- Full command: [command.sh](go-helper-probes/command.sh).
- Preserved test observations: [results.json](go-helper-probes/results.json).
- Full acquisition/build/test log remains in the research workdir: `/root/code/jeffniu-codex-workdir/work/2026-10-25/defralens-vive-defradb-design/go-helper-probes/go-test.log`.
- Final source/compiler/platform state: [environment.txt](go-helper-probes/environment.txt).

`-mod=readonly` preserved the module files, and all module/build caches were task-owned under the ignored `/root/code/vive-code-lang/.research-cache/semantic-probes-go`. `-vet=off` excluded Go's static vet checks. Only the named overlay test executed; package and test dependencies necessarily compiled. `git status --short` was empty afterward. No baseline source was edited and no full database build was performed.

The log's `0.043s` package result is ordinary test output, not a planner-performance measurement. No timing comparison should be derived from this run.

For reproduction, copy the test and command to a new scratch directory and update both absolute paths in `overlay.json`, the checkout path, cache paths and output-log destination. The command is the original execution receipt; rerunning it unchanged would overwrite the retained log. The task-owned caches were removed after the successful run, so a repeat may fetch dependencies again. Keep the pinned source and module versions unchanged.

## Pinned implementation references

- [Exact integer `gt` branch](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/gt.go#L34-L49).
- [String and numeric equality dispatch](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/eq.go#L64-L79).
- [Mixed numeric equality](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/numbers/equality.go#L3-L25).
- [Array dispatch and universal loop](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/all.go#L11-L62).
- [Operator dispatch](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/connor.go#L66-L103).
