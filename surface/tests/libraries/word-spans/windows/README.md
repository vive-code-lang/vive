# Pass a window to a Core provider

The bounds use coordinates in the parent. The index uses coordinates in the child. An empty window is valid. A reversed range refuses before the provider runs. See [the client](ordered.vive).

```vive
pub fn read_part(xs:span, first last i:u32):Read => read(xs[first..last], i)?
```

Run `python3 -m unittest surface.tests.component.test_word_span_windows` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

The compiler snapshots/checks endpoints before later arguments, then opens a
private child only after those arguments finish. Its retained outcome adapter
calls the provider and drops the child before result guards or parent reuse.
Core bracket actuals are byte-only; Words lowering uses span.open/call/drop.
Existing readonly host duties and element counts remain unchanged.

| Executed cohort | Reference | Native O0/O3 | Separate NULL-empty |
| --- | ---: | ---: | ---: |
| Handwritten Core baseline | 15 | 30 | 2 |
| Both Source routes | 28 | 56 | 4 |

The [frozen packet](CASES.json) has twelve normal histories and two separately
reused whole-root controls. Core adds one open-failure actor, which is not a
Source history. Inputs include nonzero parent origins, empty/reversed/OOB/extreme
ranges, exact Err0, selected payload guards, parent reuse and before-entry/later-
argument ordering. Eight APIs were authored independently before Source checks.
This provider-only qualification retained the [historical helper refusal](ADOPTION.json);
only a distinct informed provider derivative became admitted here. The later
[helper slice](../helpers/README.md) deliberately adopts that exact old source
separately, preserving this original record.

Eight new component methods pass normal/-O; 47 adjacent methods and 81 units
pass normally. Existing whole-root Words and controlled Bytes output/maps also
match their prior implementation. The compiler change shares endpoint/geometry
logic while preserving existing byte messages and generated instructions.

Core runs held `8d5ede816` and prebuilt tools; Source runs held that revision
plus the retained compiler patch and candidate, not clean-commit provenance.
No Core build/refresh/source/ABI/review-lock change occurred. All 18 Core and
32 Source executables were retired: 284,680 + 505,824 logical bytes. No Rust
outputs were created; shared active Core caches remain for current consumers.

First runner-only failures remain retained: extra warnings-as-errors flags
stopped two valid generated-C builds; the first Source reader used the wrong
APIS field and stopped with zero observations; the initial test capture missed
the imported production binding. Corrected runs changed no frozen behavior,
provider, APIs or compiler implementation. Ordinary cleanup is distinct from
Fault unwinding. Four normal-tool histories / 15 CLI calls at `2ae0655b1` pass without post-edit
runtime. [Evidence](EVIDENCE.md) restores 414 verified members with saved inspection;
no general lifetime/native theorem, speed/size or whole-agent result follows.
