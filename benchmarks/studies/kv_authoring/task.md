Add a durable compare-and-set operation to this four-package key-value server.
Preserve the existing operations, wire format, journal and failure behavior.
The service, journal, index and wire dependencies are already configured.

- Use opcode 6. Opcode 5 stays invalid. The first eight bytes of the value
  field encode the expected revision as an unsigned little-endian integer.
  The remaining bytes form the new value and may be empty. Reject a short
  field or invalid key as malformed input and close the connection.
- Compare with this key's revision, or zero for an absent key. On mismatch
  reply with status 4, no payload and the actual revision. Keep the connection
  open. Leave the journal, index and global sequence unchanged. Do not sync.
- On a match, commit once like PUT. Store only the new value in the index.
  Keep the original opcode, expected revision and payload in the journal with
  the usual inverted header and checksum. The reply has status 0, no payload
  and the new global revision. Serialize comparison and publication. Never
  acknowledge or expose a mutation until its journal write and fsync succeed.
  On failure use the existing fatal server error path.
- After a crash, replay acknowledged writes with the same revisions and
  values. Preserve short-tail repair. A complete record whose expected
  revision does not match the history is corrupt, even with a valid checksum.
  Refuse to open it without changing the journal.

Work in the supplied source only. Preserve package boundaries. The harness
builds with the package compiler and tests the resulting executable over TCP.
