# Checked UTF-8 validation

Surface calls Core's existing UTF-8 validator through its normal readonly byte
adapter. `validate` returns `Ok(byte_length)` or `Err(prefix_bytes,step)`;
`valid` projects that outcome to Bool. Invalid encoding is an ordinary outcome,
including step0 truncation. Invalid window geometry or malformed provider output
traps and publishes no output. No decoder or Core operation is duplicated.

`prefix_bytes` counts complete scalar encodings before the bad fragment. Step0
means truncation;1 also covers an invalid leading byte or first continuation,
while2/3 identify later continuation failures. Preserve these provider details,
not an invented RFC error taxonomy. Success padding is canonical zero. The API
validates scalar encodings, including NUL/BOM/noncharacters; it does not count
graphemes, normalize text or guarantee assigned characters.

## First standalone gate (#401)

The33 whole-root/six window literals froze at1e1b1e4b9, with source-name correction
and four provider-control expectations atc4f6ca93c. At committed runner04c6e6aec,
the actual gate exits0/reportpasses:103commands all0,144 Reference/288 native
observations. The Boolean projection explicitly reuses33 histories; it adds no
independent decoder cases. Four separate controls pass8 Reference/16 native:
all six intentionally wrong-length outputs differ from the unchanged empty
literal, malformed step4 traps, and ordinary Err0 preserves outcome/Boolfalse.
All28 private libraries retired:435,520 logical/475,136 allocated bytes.

The first Source attempt requires explicit pinned Lake (tool-error3); the next
rejects the private prototype's input name instead of Core's exact src formal.
Only that declaration name changes; expected values remain frozen. Later
0b4978d1b makes the name-mismatch diagnostic actionable without changing admission.
Original attempts and exact tool/source captures remain in `/tmp/vive-utf8-runtime-401`
and `/tmp/vive-utf8-source-{first,second,third}.log`; release retention is pending.

```sh
python3 -B surface/tests/libraries/utf8/check.py /tmp/vive-utf8 \
  --lake /absolute/path/to/lake --revision "$(git rev-parse HEAD)"
```

The provider's loaded source closure is compared with456c5f342. Prebuilt compiler
executable build provenance is explicitly unknown; exact executable bytes are
captured separately. This is no fresh/matching-Core-build or native theorem claim.

## Ordinary std.utf8 module (#402)

The [frozen importing client](modules/client.vive) at5c83348da uses public canonical
Count/Step/Validation and private provider binding. The actual module lives in
[surface/std](../../../std/utf8.vive). Compilation supplies Core explicitly;
there is no implicit resolver/runtime. Its changed helper-window graph must be
qualified separately with `--modules`. It reuses the original numerical cases
and controls; implementation Source/API tests pass, module runtime is pending.

Existing S-LIBRARY-003/S-MODULE-002 and Core byte/outcome/frame contracts suffice
under D154/C165. Core source/ABI/review lock are unchanged. No Unicode ownership,
performance, binary-size or whole-agent token improvement follows from packaging.
