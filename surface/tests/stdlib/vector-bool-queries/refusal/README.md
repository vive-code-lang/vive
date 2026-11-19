# Separate controlled refusal supplement

Four independently specified controlled scenarios, each in inline/shared call modes, add eight Reference observations. This supplement does not alter the original eight reused normal histories or their native receiver.

The normal Core provider is the actual `core/std/vector_transfer.vive`. The refusal provider imports that file and adds only the already Core-admitted fail-only `refused_vector_len<T>` declaration. The test obtains both provider projections by actual Core admission and declaration snapshot. It copies the candidate vendor into temporary source trees, replacing exactly its len binding for the refusal treatment. It does not mutate production, a catalog, or any checked projection.

The caller allocates capacity one but leaves the vector empty, runs contains with key zero or is_empty, releases the vector, and returns the query result. The scalar key parameter supplies the existing Reference driver's ordinary input word for both roots; empty_query does not use it. Literal expectations in CASES.json are:

- Normal contains: Ok(false), words [0,0].
- Normal is_empty: Ok(true), words [0,1].
- Forced-len contains: Err(0), words [1,0].
- Forced-len is_empty: Err(0), words [1,0].

Every observation must report status returned, allocation_attempts one, elements_held zero, and fault null. This genuinely exercises find's ReadRefused-to-contains-Err and len-to-is_empty-Err paths, distinct from absent/empty successful values. It makes no native-refusal or general provider-failure claim.

The fixture provider import is relative to its maintained destination `surface/tests/stdlib/vector-bool-queries/refusal/provider.vive`. Root's prior actual admission used the equivalent relative provider in `/tmp/vive-vector-bool-refusal-proposal-20261118`; its initial absolute-import failure is preserved separately. This helper has not run the new test or these supplemental fixtures.

Apply REFUSAL-TEST.patch after adopting the original three-method test; alternatively the complete four-method draft is test_std_vector_bool_queries_with_refusal.py. The original delivered three-method draft remains unchanged. Only Python AST parsing was performed here.
