# Private one-owner Source candidate

This unrun packet precedes the Source connector, informed by the existing
internal generator. It is currently unsupported; no parser/compiler/model or
Core/Reference/native execution selected the literals. Root must review/freeze
before admission changes. This does not freeze production syntax.

The existing `record Bundle { data:Numbers; stamp:Meta; ready:Bool; }` spelling
is a candidate for a separately classified private owned product, **not** a
copyable RecordType. Existing `Bundle(owner,Meta(n),flag)` must guard all metadata
before taking the first owner argument. Immediate tuplebinding destructively
consumes this wrapper, returns its exact child duty, and copies scalar metadata.
The child is then explicitly released through its existing declared terminal.
A trap before pack must still settle the original owner; physical buffer memory
disposal cannot substitute for that Source duty. No using/helper-result extension.

Four literal histories and six static recipes share one standalone Source.
Recipe selectors must match once; append is literal. Diagnostic codes are
prospective forecasts for review, not observed failures. Public-signature
visibility must win over accidental copyable-record treatment.

Integration constraints: the parser already uses these forms for copyable records,
so classification must precede ordinary record flattening/constructor copying.
Tuplebinding means destructive transfer only for the new linear descriptor;
ordinary records keep their existing snapshots. `alias := bundle` is deliberately
refused rather than silently choosing copy/move semantics. The whole RHS must
finish before installing wrapper cleanup; a later-argument Meta failure cannot
lose the original owner. No owner-field projection or unselected partial unpack.
Declaration classification must select a private descriptor before body checking;
the existing post-admission `check_product` precondition must not be forged to do
that job. Full-program custody checks still follow. Record-bind checking, duty
transfer and typed lowering need distinct owned branches, not a relaxed record fence.
