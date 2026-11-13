The first eight-method Source component run exited1 with one harness error:
`test_no_count_original_groups_require_complete_standalone_metadata` raised
`KeyError: 'groups'`. The other seven methods passed. The capture patched the
definition module, while production `checking.py` imports and calls its own
`prepare_word_spans` binding.

The corrected harness patches that actual production binding. It poisons each
of `public`, `imports` and `projections` during a fresh standalone load and still
requires `S_VIEW`. No compiler inspection hook, expected API, refusal or behavior
oracle changed. Both corrected normal and optimized Python runs exited0 with
eight tests/OK. These are Source checking/emission and synthetic metadata gates;
Core, Reference/native behavior and tool histories retain separate receipts.
