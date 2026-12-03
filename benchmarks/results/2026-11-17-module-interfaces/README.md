# Compatibility of calls across Vive modules

We built the six public compiler tools on an M5 Max with Lean 4.19.0 at
[`979bca524`](https://github.com/vive-code-lang/vive/commit/979bca524987d2b02b3f207c27b55704aa9a120e)
and [`67f2e8300`](https://github.com/vive-code-lang/vive/commit/67f2e8300eef0a7cdea148cdca4f447477d6f6be).
For each source tree, we enumerated every tracked `.vive` path and ran
`core/.lake/build/bin/vive check FILE` on each path as a root. This includes
rejection fixtures, fragments and programs that require a package context.

| Compiler | Source tree | Roots | Accepted | Previously accepted roots retained |
| --- | --- | ---: | ---: | ---: |
| Original | Original | 6,394 | 5,211 | 5,211 |
| New | Original | 6,394 | 5,215 | 5,210 |
| New | Migrated | 6,416 | 5,236 | 5,211 |

The one new rejection on the original tree was a call to `byte_copy(src, dst)`
through a transitive import. Resolving the declaration exposes `edit dst`.
The [migrated call](https://github.com/vive-code-lang/vive/blob/67f2e8300eef0a7cdea148cdca4f447477d6f6be/ports/ffmpeg/avutil/memory/allocation.vive) uses
`byte_copy(..)` to forward both inputs with their declared modes. Five original
FFmpeg roots gained admission, including DSF's inline `break` and three roots
using ordered arithmetic. The migrated tree gained ten previously rejected
roots and fifteen accepted additions. The comparison of successful admissions
exited 1 on frozen source and 0 on migrated source.

## FFmpeg exports and generated code

We captured 2,147 distinct compiler invocations from FFmpeg build recipes covering 733 features
at the original revision, including batch, individual and embedded exports,
table generation and one reference invocation. Of the 2,144 that originally
succeeded, 2,143 succeeded with the new compiler on the same inputs. Migrating
the `byte_copy` call recovered the last batch of twelve. Three requests that
already failed used an obsolete comparison helper in FFplay or omitted edit
modes for Snow reconstruction. Replacing those two modules and the byte-copy caller in the
original tree and replaying the entire capture yielded **2,147 successful
invocations**.
[FFplay scheduling](https://github.com/vive-code-lang/vive/blob/67f2e8300eef0a7cdea148cdca4f447477d6f6be/ports/ffmpeg/play/refresh/refresh.vive) ·
[Snow reconstruction](https://github.com/vive-code-lang/vive/blob/67f2e8300eef0a7cdea148cdca4f447477d6f6be/ports/ffmpeg/snow_decoder/coefficients.vive)

Apple Clang 21 compiled every standalone C unit with `-std=c11 -O3 -c`, using
the runtime headers from the corresponding compiler revision. Of 5,203 units
shared with the original, 4,533 produced byte-identical Mach-O objects. The
combined `__text` size rose from 6,355,420 to 6,395,764 bytes (+0.63%).
The three repaired requests produced seven additional standalone objects.
Object comparison exposed loop versioning on invariant addresses in
`vectorscope_finish`. Restricting scalar preflight to unresolved varying
addresses recovered its original 3,848 bytes. Runtime and rebuild measurements
for selected workloads are in the [region](../2026-11-17-typed-regions/README.md),
[storage](../2026-11-17-borrowed-storage/README.md) and
[public consumer](../2026-11-17-public-consumers/README.md) studies.

Removing repeated signature lookups and type inference from the frontend
preserved every byte across the repaired capture. Comparing the final compiler
with the preceding implementation gave 5,391 identical compiler outputs and
5,210 identical object files under the same Clang flags.
[Revision before the latency changes](https://github.com/vive-code-lang/vive/commit/4056fcddbabaff6e671cd9910170e3849d945500)

## Execution and package reuse

- All eleven package manifests passed admission. The ten with exports built
  successfully and repeated with zero checks, optimizations, object builds or
  links. Two clients using a library packed by the original compiler produced
  all 96 expected native outcomes, including refusal with untouched outputs.
- `python3 scripts/specs.py --check --conformance` passed 259 fixtures, 23
  oracle inputs, 58 native storage programs and four Rust-host inputs.
  `surface/tests/cross_layer/exports.py` checked 26 exports through 393
  reference and 393 Rust calls. The documented C host example ran as both an
  embedded and an external worker under address and undefined-behavior
  sanitizers. Each command exited 0. [Paired references](../../../docs/spec/README.md)
- The focused [DSF comparison](https://github.com/vive-code-lang/vive/blob/67f2e8300eef0a7cdea148cdca4f447477d6f6be/ports/ffmpeg/dsf/check.py) passed
  280 stock/Surface pairs, including 1,649 signature cases. The FFplay workers
  matched an independent binary64 scheduling calculation on 40,000 calls.
  The Snow wrappers matched the underlying row operations on 8,000 calls,
  including short rows and both byte orders. These checks each exited 0.

[Compiler latency and scaling](latency.md)
