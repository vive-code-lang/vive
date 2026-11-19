# Numeric input references for resident word queries

The candidate maps one explicit numeric value parameter to a retained readonly
Core ref<word> query. It copies the Source value into a temporary word home and
opens a call-scoped reference. Both ordinary Core exits close the query reference
and then its word home before either Source match arm runs. The produced word
resident borrows only the original owner, independently of the query snapshot.

The control retains the qualified five-operation word-map module and caller.
The candidate adds copied get, empty/missing/MAX and duplicate-value checks while
retaining the original reports. Five exact original case objects are reused;
these internal lookup assertions do not create a new input/output corpus.

The corrected Core control admits closing query and key_home before reading the
still-live owner-borrowed result. Its negative swaps only those drops and must
refuse dropping key_home while query remains live. Initial malformed-header
controls remain separate historical baseline receipts.

The planned Source mapping requires genuine exact origins and one explicit
numeric value parameter. Extra references, Bool, writable/borrowed inputs,
nonparent result origins, arbitrary helpers and escaping query references are
excluded. No caller syntax or Core/native ABI change is introduced. Core-provider
hard faults remain within the existing trusted boundary; this is not a body
purity or general exceptional-cleanup theorem.
