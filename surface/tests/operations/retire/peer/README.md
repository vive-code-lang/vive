# Independent Core receiver

Jeff's Core agent supplied `client.vive`, `provider-driver.vive.inc`, `root.vive`,
`host.c` and `hooks.h` after the original Surface-side receiver was frozen.
These five files retain the supplied contents. The original control ran on
private Core tools `1548b8f5cce3add66d98e947f28b45600d8f798e`; its packet's
"D48" build label was not a claim that the paired edition had already landed.
The original run used GCC 13 and Clang 18, and remains separate from local runs.

The literal observer requires scalar **73** on stock success, the unchanged
`0xbadc0ffee` output on refusal, exactly one allocation attempt and exactly one
release when allocation succeeds. Each compiler executes twelve calls across
three generations, two terminal policies and two allocator policies. Allocation
denial happens **before** Ready is minted; terminal refusal consumes Ready.

`../peer.py` replays this control with the installed GCC and Clang, recording
their actual versions. It requires fatal ASan/UBSan in the Clang profile. Core
must reject private-issuer access, private-sink access, a skipped terminal and
raw owning trampoline export. Run with already-built, pinned Core tools:

```sh
.venv/bin/python surface/tests/operations/retire/peer.py \
  --lake /path/to/pinned/lake --core-tools-built-from FULL_REVISION \
  --artifacts /tmp/vive-retire-peer-control
```

The `--surface` route needs the private typed-unit connector. It replaces only
the client body and adds `adapter.vive.inc`: `Ok(0)` publishes 73, `Err(0)` takes
ordinary Core refusal, and a Surface trap publishes nothing. Invalid tag or
payload faults instead of being mistaken for a valid refusal. The original C
observer remains unchanged. This adapter is explicit test glue and must count
in any source or deployment comparison.

The runner records six Reference observations and 24 native calls, plus four
boundary refusals. This scripted receiver is not an OS operation, native owning
ABI or asynchronous cleanup implementation. Generated C, binaries, copied
modules and full command logs belong in the ignored artifact directory.
