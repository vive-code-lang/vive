# Transfer an owner in a returning arm

In the [client](owning-candidate.vive), each arm of `settle` moves its
selected owner to a child and returns the child's outcome. Before the match,
a refused check is still responsible for the entire receipt. After transfer,
the selected child is responsible for its owner. Both handlers close the
clean writer, discard the known suffix, or release the uncertain writer.
The [provider](writer.vive) checks the receipt code before constructing the
sealed variant and releases the handle itself if that check fails.

The [replay](CONTRACT.md) uses the thirteen [writer histories](../modules/incoming-owning-sums/EXPECTATIONS.json).
For Reference it replaces the foreign calls with scripted replies from the
input actions. It checks returned words, refusal, and outstanding elements.

Native C uses the [file actor](../resources/buffered-writer/uncertainty/writer_actor.c)
and [host](../resources/buffered-writer/uncertainty/host.c). The test compares
the complete actor report, including writes, ownership transitions and final
file contents. Only the provider receives a foreign grant. The actor and system
calls are trusted. The observations include code 64, an invalid receipt, and a
valid error code of 7 from the terminal operation.

The [private retry policy](../modules/private-owning-variants/CONTRACT.md)
also uses this provider. It can retry a known suffix or request confirmation
of an unknown write. Those are separate operations with different input types.

The [draft pair](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/match-return-arms)
tested removal of braces around three transfers. The current client uses the
same histories, with explicit refusal handlers.
