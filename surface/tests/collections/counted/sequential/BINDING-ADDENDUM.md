# Closed provider-name correction — November 12, 2026

The original harness incorrectly expected an uninstantiated `vector_push`
procedure name. Its exact bytes are preserved in
`original-binding-expectation.py.txt`; Root's first focused run is copied
verbatim to `first-binding-failure.stderr` (three shared identity failures).

The frozen alpha/beta Sources explicitly select `vector_push[word]`, as does
the separately additive gamma Source. S-LIBRARY-002 in the maintained Surface
spec identifies such bindings as closed Core instances. Existing independent
count emission tests expect `call vector_push<word>` for that selection.
The exact bound procedure expectation is therefore `vector_push<word>`.

Only that expected string changed. Each binding must still retain its own
canonical Source nominal, although all bindings select the same closed Core
procedure. Frozen Sources/CASES, API values, refusal codes, owner custody,
behavior histories and both emission checks remain unchanged. The earlier
#330 N05 diagnostic adoption remains explicit and separate.

This author read Source fixtures, existing test contracts and specification
text, never compiler implementation. No compiler/tests were rerun here; the
corrected Python AST parses. Root owns execution and integration.
