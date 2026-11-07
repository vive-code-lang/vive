# Complete-reply data admission

The [reader](reader.py) validates saved replies for the four frozen healthy anchors. It is separate from the original single-file receiver and grants no live freshness, launch or public editing authority.

`Reader(manual_directory)` binds the exact manifest and its listed bytes. Each file is decoded from the buffer whose hash was checked. `expected_request(actor)` and `expected_reply(actor)` return copies. `receive(actor, sent_request=..., returncode=..., stdout=..., stderr=...)` returns a fresh complete fact only after admission.

Admission checks binary stdout and the whole 16,384-byte cap first, then exit zero, empty binary stderr, one final LF and strict UTF-8 JSON. Duplicate keys, floats and nonfinite values refuse. The exact request, runtime, 43-member map, loaded set, complete ordered provider closure, authority and facts must match the independent literals, including JSON types. No actual path is normalized or omitted to fit. Insignificant JSON whitespace is allowed; exact-cap positives retain the entire object. The fixed bootstrap's compact prediction remains 8,695 bytes.

Run the pure saved-data controls from the repository root:

```sh
python3 -I -S -B surface/tests/context/scope-origins/captured/n07/healthy/check_pure.py --manual surface/tests/context/scope-origins/captured/n07/healthy
python3 -I -S -B -O surface/tests/context/scope-origins/captured/n07/healthy/check_pure.py --manual surface/tests/context/scope-origins/captured/n07/healthy
```

Each mode passes 172 corruption refusals and 708 successful validations, with unchanged full positives adjacent to faults and four whole objects padded to exactly the cap. Returned and expected copies cannot overwrite stored answers. These are finite saved-data checks, with zero workers and queries. Their counters do not establish a general execution sandbox.

The parent of the later controller must separately bind canonical regular files, exact modes and identities, both providers and the alias target/identity before and after every worker. The reader's byte-bound manual is not such an identity approval. Do not replace the historical sealed query with current Core115 tools or reinterpret an earlier provider rejection as a successful healthy anchor.
