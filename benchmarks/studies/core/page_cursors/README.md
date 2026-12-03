# Mixed-endian page cursors

The captured Core worker reads a little-endian 16-bit tag followed by a big-endian 32-bit payload, writes both fields in little-endian order and appends the tag’s low byte to a separate marker span. A helper can refuse the tag after the first destination write. The eight original tapes retain the complete destination and marker bytes and expected success status. They cover one, four, 512 and 8,192 complete records, helper refusal and each of the three truncated spans.

From the [original catalog checkout](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks), `./benchmarks/bench run 'core-page-cursor-*'` compares both Vive issuers against the original Clang C++ and Rust page workers behind the same checked span wrapper. The suite driver checks all output bytes, the committed refusal prefix and all three surrounding guards before and after timing. `core-page-cursor-one` selects the shortest recorded successful operation.

The [replay guide](HISTORY.md) describes the pinned compilers, fixture preparation and conformance counts. To inspect the captured source forms from the repository root, run `python3 benchmarks/studies/core/page_cursors/replay.py source --list`. To find the catalog record, run `./benchmarks/bench coverage core-page-cursor-products --details`.
