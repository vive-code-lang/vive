# Ordinary little-endian field contracts

An explicitly vendored std.le complements std.be with little-endian 1..8-byte
fields. Keep Width, Word and Error nominal to the defining module, with explicit
readonly/edit Bytes formals and unchanged existing word transport. Read returns
the leading field value. Write checks available extent before value fit; ordinary
Err0/Err1 writes nothing. Invalid width or window is a trap. No implicit package
search, compiler operation, unchecked reinterpretation or ABI extension.

The literal packet and three-module client are frozen before implementation.
Ten literal wire/value vectors expand to forty exact success/short histories;
fifteen separate boundaries include high-word values, zero, invalid widths,
fit failure, short-before-fit precedence, half-open window effects and an
explicit big-endian comparison. Expected bytes are fixed independently of the
implementation. Replay ordinary Source through Core/Reference/native O0/O3 in
both modes. Preserve traps versus encoded errors, sentinels and complete bytes.
No roundtrip-only oracle, native theorem, performance or whole-agent claim.
