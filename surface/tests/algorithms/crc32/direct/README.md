# CRC-32 without provider glue

The [client](candidate.vive) keeps the original public `whole`/`window` APIs and
Reply tags. Direct checked `Count(input.len)` and `Crc(input[i])` remove the
private Size/Octet protocols, provider declarations and per-byte provider-window
calls. The Source code still owns the existing xor/shift policy and checked
helper windows. No compiler, Core, ABI or specification-edition change is needed.

The [contract](CONTRACT.md), [reuse manifest](REUSE.json),
[public API expectations](APIS.json) and unrun client were frozen at `03f9f5244`.
This is an informed composition of the existing algorithm. It reuses exactly
the original 16 lawful/window cases and independent zlib answers. Repeated call
routes do not add independent numerical evidence.

The original provider-backed client remains unchanged. Its two scripted provider
refusals are inapplicable to this provider-free program and are not counted as
new passes. Empty successful checksum zero remains `Ok [1,0]`; invalid windows
trap without publishing either output. This does not grant rollback or general
exception handling.

The first Linux receiver run at `03f9f5244` plus its captured test driver exits 0
and its inspected report passes 32 Reference / 64 native observations at GCC
O0/O3 across inline/shared requests. All original APIs and fingerprints match.
Five normal check/API/context commands confirm the provider-free dependency
closure. Full tagged results, input bytes, backing canaries and trap sentinels
match the frozen cases. All eight owned executables were retired: 141,632 logical
bytes / 147,456 allocated bytes. Existing Core tools/cache are retained; no Rust
build, declaration query or unrelated baseline replay was required.

```sh
./surface/vive check surface/tests/algorithms/crc32/direct/candidate.vive
./surface/vive api surface/tests/algorithms/crc32/direct/candidate.vive --entry whole
python3 surface/tests/algorithms/crc32/direct/runtime.py /tmp/vive-crc-direct \
  --head "$(git rev-parse HEAD)"
```

The receiver captures source/tool identities and refuses changes during execution.
Historical Core controls retain their original runs; independent new platform,
code-shape or size comparisons have their own evidence. Passing these finite
functional cases establishes no speed, full deployment, native-proof or
whole-agent 2× result.

[Retained Linux evidence](EVIDENCE.md) restores the original actual run without
replaying targets; independent Darwin/Core/package comparisons remain separate.
