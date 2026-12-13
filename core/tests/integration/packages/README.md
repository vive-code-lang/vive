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

Use `./dev check packages --match mixed_check.py` to run all [mixed-language clients](mixed_check.py). To check one boundary, select its filename. For example, `./dev check packages --match interop_policies.py` builds only `packageCore` and tests the same callers with Core and Surface implementations.

| Change | Client |
| --- | --- |
| Calls, signed views, byte windows or checked offsets in standalone files | [framed_files.py](framed_files.py) |
| Module calls, recursion, permissions or generated procedures | [interop_calls.py](interop_calls.py) |
| Catalog values shared with C and C++ | [interop_codes.py](interop_codes.py) |
| Proposed edits and local renaming | [interop_edits.py](interop_edits.py) |
| Exported edits, returned loans and inline workers | [interop_exports.py](interop_exports.py) |
| Replacing a procedure implementation behind a shared interface | [interop_policies.py](interop_policies.py) |
| Byte order, word subspans and checked writes | [interop_scalars.py](interop_scalars.py) |
| Filtered catalogs and imported row or record templates | [interop_templates.py](interop_templates.py) |

Use `./dev check packages --match scoped_imports.py` to run all [scoped import checks](scoped_imports.py). Each client keeps its source edits in order and compares cached results with a fresh check.

| Change | Client |
| --- | --- |
| File visibility and shared layouts | [import_files.py](import_files.py) |
| Public declarations, templates and table dependencies | [import_templates.py](import_templates.py) |
| Type families, field lookup and constructors | [import_types.py](import_types.py) |
| Receiver methods, explicit selections and projected inputs | [import_methods.py](import_methods.py) |
| Import aliases, inherited policies and export promises | [import_contracts.py](import_contracts.py) |

Use `./dev check packages --match mixed_oracle.py` to replay all [independent package cases](mixed_oracle.py). The [receiver](oracle_receiver.py) compares Reference and native results with the [original expectations](../../../../surface/tests/package-interop/independent/CASES.json). The clients use typed sources and separate package caches.

| Client | What to inspect |
| --- | --- |
| [oracle_effects.py](oracle_effects.py) | Storage, effects and [two ways to handle a joined worker's refusal](scopes/tasks.vive) |
| [oracle_libraries.py](oracle_libraries.py) | Word windows, UTF-8 and an [owned stack of revisions](../../../../surface/tests/algorithms/one-head-history/walk.vive) |
| [oracle_owners.py](oracle_owners.py) | An [opaque vector](bag/bag.vive), its [consumer](bag/application.vive) and [two cursors borrowing the same deque](../../../../surface/tests/modules/composition/deque_helpers.vive) |

The same filter selects [returned indices](returned_indices.py), [task projections](../../../../surface/tests/package-interop/task-projection/check.py) or [effect proofs](Effects.lean). See the [package guide](../../../design/packages.md) to trace a source edit through admission and linking.
