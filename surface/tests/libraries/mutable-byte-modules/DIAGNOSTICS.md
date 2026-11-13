# Focused harness review

The original eight-method harness at `9b70a6027` predicted that a successful
no-count `count_iteration.preflight` returned `False`. Its first post-patch run
passed seven methods and failed that assertion because the result was `None`.
The raw failure remains in the retained run's `source-first.stderr`.

Reviewing the pre-feature helper at `9b70a6027` confirms that the no-count branch
uses a bare `return`; `False` is returned for a different count-bearing,
owner-free branch. The maintained test therefore asserts `None` for this
no-count fixture. Missing original facts and dirty Linked partitions still must
reject with the frozen diagnostic codes. No compiler return convention, Source
fixture, admission expectation, semantic effect, API or runtime value changed.

The separate preimplementation run remains at eight methods with five failures
and four errors from the old mutable-module fence. It is not counted as passing
feature evidence. The initial harness and all frozen CASES remain in Git history.
