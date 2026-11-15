# Surface component tests

Run `make test-surface-component` from the repository root. The target restores
the retained research evidence and discovers the Python tests in this directory.
For an isolated test after restoration, use Python's unittest module, for example
`python3 -m unittest surface.tests.component.test_word_values`.

These tests exercise combinations of Surface stages. They do not establish real
Core reference or native execution; use the separate cross-layer runners for that.
See [TESTING.md](../../TESTING.md) for the broader test map.
