# Result transport correction, without a language change

The independent author incorrectly applied the earlier named sum Reply={Err,Ok}
declaration-order tags to builtin Result. The stable Result contract is explicit:
[Surface SPEC](../../../spec/SPEC.md) publishes tag0 for Ok and tag1 for Err;
[named outcomes](../../../spec/SPEC.md) use their own declaration order.
The established [Result corpus](../../results/README.md) documents the same ABI.
Historical [local holdouts](../../results/local_holdouts.json) contain Ok0 as
words[0,0] and Err21 as[1,21]. ResultType.variants retains that Ok/Err order.

Keep original7338 CASES, b9f2 controls and all observations unchanged.
The Core19Reference/38native plus8native-only campaign passed the wrong transport
forecast and is **disqualified as a Result ABI integration control**. It is not
added to corrected positive counts. The first Source observer returned real
length results[0,0]; no result passed the mistaken forecast and no Source native
execution followed. Retain the actual raw observations, not just accepted counts.

TRANSPORT.json is the separately frozen informed mapping before rerun. Semantic
replies/payloads/final bytes are unchanged. For each ordinary row project its tag
from semantic expected.reply using Ok0/Err1; trap outputs remain empty. Both native
empty-length extent cases now expect[0,0]. No field of original CASES is rewritten.
controls-result.vive copies b9f2 controls and changes only sixteen tag constants.
No provider, Source program, compiler or language rule changes to fit this error.

Separately, the mutable raw S_UNSUPPORTED forecast is retained in CASES. The old
readonly helper raw control requires S_VIEW. The compatibility fix restores that
existing view-capability denial; the mutable raw regression adopts S_VIEW too.
This is a diagnostic priority correction with no newly admitted raw capability.
