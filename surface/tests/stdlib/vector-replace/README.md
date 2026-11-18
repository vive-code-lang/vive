# Word replacement with a fresh displaced result

Eight independent literal histories cover selected first/middle/last words,
self replacement, empty/end/MAX refusal, repeated replacement and later mutation.
The caller reuses its exact index/item scalar arguments and checks remaining
contents separately from the displaced result. Complete raw/free/live tuples
are frozen in CASES.json before runtime execution.

The concrete Core helper uses explicit val scalar formals and local exchange
slots. It publishes a fresh displaced word only on success. No Source binder,
generic owning-element or escaped-reference permission is added. The receiver
pins the existing compiler separately from the new library revision.
Runtime qualification is pending.
