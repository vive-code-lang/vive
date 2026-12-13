# Public editing across shared dependencies

Both diamond arms call the same edited `bump`. Their root keeps the same
public callable contract. Its revision changes and the expanded context
shows the edited body. An edit attempted with the old revision must fail
without changing the root. A caller cannot replace an imported body by
qualifying its name. A replacement that returns an unchecked word in place
of a nominal byte must leave the original source intact.

Changing an unused domain invalidates the full graph revision while
leaving the selected declarations unchanged. Changing the selected byte
domain updates its public bounds and the caller’s API fingerprint.

The six [frozen runtime cases](CASES.json) check the edited increment and
fill, including refusal after a partial edit. The current runner changes
the fill value in the imported [paint function](../paint.vive). The
[earlier runner](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/libraries/byte-module-dag/tools) edited a vendored library. The SDK remains
unchanged in the current replay.
