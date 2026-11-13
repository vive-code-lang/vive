# Retained standalone-size evidence

The [private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `standalone-size-20261113-v2.tar.gz`: 66 selected regular files,
53,730 logical bytes (18,507 compressed). The archive includes frozen inputs,
producer and implementation patch, nine build/run/dependency receipts, exact Core
tool identities, and the actual failed-compiler publication check. The candidate
ran at `76f8cdea9` plus the retained patch, subsequently committed as `ed055846d`.

```sh
python3 scripts/artifacts.py restore standalone-size --from release
root=.research-cache/evidence/pattern-in-scope/standalone-size-20261113
python3 -O "$root/review_saved.py" "$root"
```

Fresh download and normal restore matched every member's bytes, mode and digest.
The saved reader checks the exact six baseline and three size observations,
raw Core JSON, recorded executable sizes/dependencies, matching captured tools,
and failure-publication receipt. It executes no compiler or native program.
Linux GCC14.2.1 produced 22,112/17,760/16,616-byte executables for opt0/2/s;
all nine input-specialized fixtures preserve their expected results. The actual
refusing compiler left the previous target unchanged, mode0751. All nine
binaries were removed after consumers, retiring169,464 logical bytes.

The Linux packet covers the nine scalar observations. The source/Git and patch provenance does not authenticate a new
Core build. License and notice files are included; machine caches are excluded.
Original scratch receipts remain available locally.


## Darwin arm64

The [Darwin evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/standalone-size-darwin-20261113.tar.gz)
contains the frozen case list, producer, build and execution receipts, Mach-O
sizes and dynamic dependencies, failure-publication check, and a saved reader.
The checkout was `65f74ddd8`, with existing Core tools from the `7af188acd`
workstream. This was a separate run on Darwin 25.6, using Apple Clang 21.
Replay the measurements from the repository root with the archive's
`python3 size_study.py OUT` and the frozen Source fixtures at that revision.

```sh
python3 scripts/artifacts.py restore standalone-size-darwin --from release
root=.research-cache/evidence/pattern-in-scope/standalone-size-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```
