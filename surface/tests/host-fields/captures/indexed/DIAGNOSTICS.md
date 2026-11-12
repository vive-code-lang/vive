# Indexed capture diagnostic adoption

Owner intent recorded before indexed-capture implementation. The original
`cf27207da` input packet and parent `66ea846ad` remain byte-identical.

The ten new refused cases retain their proposed codes: N01 scalar terminal,
N02 captured receiver, N03 text terminal, N04 second record index and N10
interleaved declaration use `S_UNSUPPORTED`; N05 local copy, N06 helper actual,
N07 returned handle and N08 rebind use `S_VIEW`; N09 duplicate uses `S_DUPLICATE`.

The earlier parent N03 recipe originally refused its indexed initializer with
`S_UNSUPPORTED`. The new profile admits that initializer as an exact Row handle.
The complete old recipe still uses that handle as a slice later, so it remains
invalid: the deliberately adopted diagnostic is now `S_TYPE` at that later
indexed misuse. Keep the historical forecast unchanged. A separate positive
uses the admitted initializer with a correct Row body; never claim the complete
old malformed program became accepted. Other parent refusal codes stay unchanged.

Receiver-before-index and partial-initialization tests must retain independent
manual expectations. This adoption does not permit captured receivers, text
handles, a second record index, nested scope, copying or escape.
