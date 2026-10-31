# Matched bundle backend costs

Freeze this protocol before collecting timings. The goal is one public library
with the same selected entries, ordinary Boolean status/pointer-output ABI,
source completion contract, guards and outcomes. This is a compiler-command
experiment, not an agent authoring trial or a full deployment comparison.

Both arms invoke the actual public `emit-core-exports --bundle` command once,
check its complete manifest against qualified normal evidence, and admit the
same importing Core module once. The **separate** arm invokes existing
`nativeC export MODULE ROOT SYMBOL` once per entry and writes each returned C
unit. The **bulk** arm invokes existing `nativeC export-many` once for the same
ordered root/symbol pairs. Both compile the same separate C units into one
shared library with one identical Clang invocation. Do not inflate the control
by rebuilding or relinking one library per entry. No Core implementation changes
or persistent caches are part of either arm.

Use the original plain four-entry and module two-entry corpora, inline/shared,
and nine repetitions of both arms. Alternate arm order by repetition; retain
all 72 groups and all samples. Pin the receiver and inherited children to one
available CPU and record the available affinity. This bounds scheduler noise;
it does not control frequency or other users' load, and does not measure
multicore throughput. Do not run local builds or browser checks concurrently.
Prebuilt Core tools and the exact qualified Source/Core revisions are recorded.
No cold-cache, installation or dependency-fetch cost is claimed.

For every group retain complete argv/exit/stderr and measured child wall time,
user/system CPU and peak RSS. Include real Source emission, Git revision and
manifest work, Core admission, C generation and Clang compilation/linking. Keep
receiver wall time separate because validation/file/receipt work is not a child
compiler command. Match every Core file, source map, API, importing module and
C byte against the independent named-export/normal qualification. Retain the
complete output inventory: Core/maps/manifest/aggregation bytes, generated
C/header bytes and whole shared-library bytes. Both arms must have the same
products and paired artifact sizes. Qualification executes the independently
expected behavior; the timing receiver does not replace or relax those oracles.

Summarize medians, each paired bulk/separate ratio, direction counts and backend
C-export subtotals, preserving mixed or negative results. Do not turn command
count savings into a promised timing win. A successful command study does not
establish failure recovery across the whole build, runtime speed, agent-token
savings, native refinement, a smaller complete application or DefraDB parity.
Any later separate-library packaging comparison must be reported separately;
ordinary ELF-container sharing is available to other languages too.
