# Surface cross-layer runners

Run these from the repository root with the Core toolchain available:

- `make test-surface-core` runs the scalar integration gate and the separate
  variant-result checker. The scalar gate emits checked Core, executes the
  reference route and compiles and runs native C against independent expectations.
- `make test-surface-exports` builds the Core native C exporter and exercises
  callable exports through the real reference and Rust/native routes.
- For a report at a chosen location, run
  `python3 surface/tests/cross_layer/integration.py --report /tmp/vive-scalar.json`.
  Pass `--lake /path/to/lake` when Lake is not on `PATH`.

The other runners belong to specific bounded qualification packets. Use their
owning fixture guides for required inputs, tool pins and evidence limits rather
than treating every script here as a general suite. See
[TESTING.md](../../TESTING.md) for the distinction between Source, reference and
native checks.
