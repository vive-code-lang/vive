# Check package changes

From the checkout root, run `./dev check packages` for the full suite. Use the [Core toolchain](../../../README.md#try-it), C and C++ compilers, an archiver and Clang with ThinLTO support. For just the [native project tests](check.py), use `./dev check packages --test core/tests/integration/packages/check.py`. The runner builds `packageCore` once and runs the following clients in parallel, each in its own temporary directory.

| Change | Client |
| --- | --- |
| Executables, platform adapters or serialization | [native_applications.py](native_applications.py) |
| C and C++ entries, inline calls or named products | [native_exports.py](native_exports.py) |
| Name resolution, incremental linking or receiver methods | [native_linking.py](native_linking.py) |
| Which helper objects a consumer links or rebuilds | [native_objects.py](native_objects.py) |
| Edits, moves, partial writes and refusal paths | [native_ownership.py](native_ownership.py) |
| Service grants, callbacks or floating-point controls | [native_providers.py](native_providers.py) |
| Computed tables and prepared worker calls | [native_tables.py](native_tables.py) |

To rerun one client, pass its filename to `--match`. For example, `./dev check packages --match native_tables.py` exercises edits to table values and bounds, then calls the compiled workers. The runner reports each client’s exit code.

Use `./dev check packages --match edit_plans.py` to run all [incremental build checks](edit_plans.py). Select one of the following files to narrow the run. Edits that depend on an earlier build share the same checkout and cache.

| Change | Client |
| --- | --- |
| Grouped calls, imported loops and helper placement | [plan_calls.py](plan_calls.py) |
| Linked choices, services and borrowed queries | [plan_choices.py](plan_choices.py) |
| Toolchain inputs, checkout reuse and source locations | [plan_rebuilds.py](plan_rebuilds.py) |
| Record layouts, storage transfers and windows | [plan_storage.py](plan_storage.py) |
| Scalar expressions, return values and refusal | [plan_values.py](plan_values.py) |

The same filter selects [scoped imports](scoped_imports.py), [returned indices](returned_indices.py), [mixed-language clients](mixed_check.py), [independent histories](mixed_oracle.py), [task projections](../../../../surface/tests/package-interop/task-projection/check.py) or [effect proofs](Effects.lean). See the [package guide](../../../design/packages.md) to trace a source edit through admission and linking.
