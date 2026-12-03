# Surface component tests

Put a test here when the behavior depends on several Surface stages. For example, a checked edit loads the imported modules, validates a replacement and decides whether the inspected source revision still matches. The module editor tests copy a small graph into a temporary directory, change a private dependency and check the rejection and original file bytes. [Regression](test_module_edits.py) · [Independent edit cases](../modules/edit-cases.json)

From the repository root, run the module with the compiled frontend and the driver’s Python environment.

```sh
./dev check surface --test component.test_module_edits
```

Append a class or method name to focus the run. To select just the stale private dependency case, append `--match private_dependency`. For a named test that reads a retained file, restore the required evidence group before running it. [Environment and selectors](../../TESTING.md#run-a-focused-test) · [Restore evidence](../../../docs/artifacts/README.md#restore-evidence)

To run all component modules after the driver has prepared its environment, put the pinned Lake on `PATH` and run the Make target. It restores the `research` group and runs discovery in parallel.

```sh
make test-surface-component PYTHON=.research-cache/dev/surface/bin/python
```

## Add a regression

Keep source fixtures and independent expected results under the feature’s directory. Use the request client to exercise the real frontend and the common fixtures for shared providers and source transformations. Assert the observation the caller depends on, such as the diagnostic code and source location, provider selection or bytes after an edit. When the defect concerns emitted behavior, follow the component case through Core Reference and a native caller. Put validation of a previously saved report under `retained_evidence/`. [Frontend request helpers](../native.py) · [Shared fixtures](../fixtures/) · [Cross-layer runners](../cross_layer/README.md) · [Saved-report tests](../retained_evidence/)
