# Full reply bindings before receiver implementation

[BOUND-FAULT-W.json](BOUND-FAULT-W.json) replaces only the original eight outer
`installation: null` slots with the independently selected profile identities.
All other values, types, list order, runtime, loaded-member associations and
three-field refusal results remain exactly as frozen at `48600144e`. The
original template file and seal are unchanged. Complete canonical JSON plus
one LF has these predicted sizes in both modes:

| Control | Expected complete fault bytes |
| --- | ---: |
| N06 | 2,066 |
| N07 | 2,068 |
| N09 | 2,076 |
| N10 | 2,063 |

The unchanged [eight healthy replies](HEALTHY-W.json) still bind the historical
healthy installation and their exact fresh-root requests. An encoded new
installation, receiver, controller, runtime selection and actual worker remain
separate gates. No observed reply supplies an expectation or installation ID.

The dedicated data receiver must admit only the sixteen exact actor IDs and
six-key sent requests in `ACTORS.json`. Its `expected_request(actor_id)` and
`expected_reply(actor_id)` return fresh copies of pinned manual data;
`receive(actor_id, *, sent_request, returncode, stdout, stderr)` checks complete
replies. It accepts only integer rc0, empty byte stderr, complete byte stdout
under16,384 bytes before UTF-8/JSON decoding, exact single final LF and strict
JSON without duplicate keys, floats or nonfinite values. Compare every
key/value/type/list in the full reply; preserve source labels without actual-path
normalization, field omissions or compact fallback. A successful healthy reply
returns a fresh full fact copy; a matching fault returns None, exposing no fact.

Before launch, pure controls must cover all sixteen literal frames and reject
wrong actor/request/mode/profile/runtime/member/source/provider/site/fact/result,
unknown or missing fields, integer/Boolean confusion, duplicate JSON, malformed
UTF-8, extra/truncated frames, exact-cap/over-cap and wrong rc/stderr. Construct
these from independently pinned manual data rather than a receiver oracle.
Prove oversized wire rejection precedes decoding/focusing and preserve fresh-copy
behavior. No Source, helper, worker, query, encoder or process is required for
this finite receiver gate. It supplies no public custody/edit authority.
