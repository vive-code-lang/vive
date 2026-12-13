# Omitted singleton payloads

[The caller](finish.vive) fills a field explicitly when an exit has no
fresh slot. A success can carry 5. An ordinary error can carry zero.
A present payload still goes through its domain conversion.

Run `python3 -m unittest surface.tests.component.test_library_calls` from
the repository root. See [checked calls](../README.md) for a command-line example.

## Original study

The following receipts and commands apply to the earlier prototype interface.

Before implementation, twelve literal cases freeze how the checked word-library
bridge handles a missing output word. If the selected Surface payload domain
has exactly one value, it can reconstruct that value. `Done = 5..5` proves that
this is singleton reconstruction, not a hardcoded zero or truthy-success rule.
`Zero = 0..0` still carries an ordinary error when Core refuses.

Four negative sources require missing nonsingleton payloads to reject. Bool has
two values and is not an implicit Unit. A present output remains guarded even
for a singleton contract; its value is never silently replaced by the constant.
Unknown or unused formals still reject. This introduces no new source type,
foreign authority, cleanup behavior, public ABI elision or measured size win.

Run the actual bridge replay from the repository root:

```sh
python3 surface/tests/libraries/replay.py --suite singletons \
  --lake /path/to/lake --cc clang \
  --artifacts /tmp/vive-singletons --report /tmp/vive-singletons.json
```

Both call strategies must pass reference and O0/O2/sanitizer execution. The
runner separately tests five later present-word cases under both strategies
and an admitted wrong-constant mutation. It records missing tools or unfinished
work as failure, never a skipped pass.
