# Receive several values from a Core procedure

[The client](triples.vive) imports the public [triple procedure](provider.vive).
`match try` binds three words on `ok` and none on `err`. The client narrows
each word to a `Digit` before returning a case of `Triple`.

From the repository root, run

```sh
./vive run surface/tests/libraries/multi-output/triples.vive --entry checksum --inputs 8 1
python3 -m unittest surface.tests.component.test_structured_library_calls surface.tests.component.test_normal_word_profile
python3 -m unittest surface.tests.component.test_structured_word_mutations
```

The checksum call returns `Ok(900)`. With input `9 1`, the third word
exceeds the domain. Even `ignore`, which reads only the first field, must
refuse that result. The test uses the original [cases](cases.json) and
exercises both exits when they share output slots. The [mutation
test](../../component/test_structured_word_mutations.py) checks that
swapping fields, skipping the guard, treating refusal as success and
reusing an earlier reply each change the result on an original input. The
[word provider tests](../../component/test_normal_word_profile.py) also
check separate outputs, empty alternatives, private procedures and invalid
frame bindings against the retained providers. See the
[original admission study](admission/CANDIDATE.md) for the earlier interface.
