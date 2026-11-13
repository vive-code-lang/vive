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

Darwin execution, throughput, full deployment and universal size savings remain
unqualified. The source/Git and patch provenance does not authenticate a new
Core build. License and notice files are included; machine caches are excluded.
Original scratch receipts remain available locally.
