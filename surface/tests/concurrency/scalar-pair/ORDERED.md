# Ordered result holdout

The original eight contexts at `224e2d59f` remain unchanged. Their sum is
commutative: the unequal-value row cannot establish left/right result routing.
This separate [source](ordered.vive) observes `foreground*2+background` instead.
For `[0,2,4]`, foreground4/background7 gives15; swapped bindings give18.
[Manual contract](ORDERED.json). Both correct and faulty execution remain unrun.

Core requires physically disjoint actual slots, even for repeated readonly scalar
names or repeated literal spellings. Materialize a fresh scalar capture per
occurrence before dispatch. This does not prohibit Source shared scalar values.
Do not rewrite the original packet or count this holdout as one of its histories.
