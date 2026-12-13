# Match in a helper while the caller holds a reader

[The caller](scopes.vive) installs an `on fail` handler before calling
a helper. The helper can [select a case or call a fallback](choices.vive),
read through `edit held`, or check the three words from a
[Core producer](providers/word-group.vive). The caller then removes
the handler and moves the reader into [settle](../pattern-in-scope/provider.vive).
A range failure in a payload, even one the match discards, triggers cleanup
before a fallback can run.

With the Vive tools and a C compiler available, run this check from the repository root.

```sh
python3 -m unittest surface.tests.component.test_pattern_scope_composition
```

The 29 outcomes from [the saved cases](cases.json) exercise both error
policies. Reference reopens the exported module with scripted file replies.
The native client uses the original file observer and compares events,
acquisitions, reads, close attempts, finalizations and live handles.
It also checks that refusal leaves all pointer results untouched.
Both use the actual three-word producer.

Only the behavior rows in the original table describe these runs.
The active tests separately check an unused helper, a missing qualified
callee and two ownership errors. The
[earlier experiment](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/pattern-scope-composition)
records the former syntax, limits and diagnostic expectations.
See the [same-function examples](../pattern-in-scope/README.md)
for matches directly inside the scope.
