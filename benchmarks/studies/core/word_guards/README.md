# Checked left shift

Compare two public entries with identical observations. The ordinary Surface
operator lowers its guards inline. The Core caller uses the library procedure
`word_shift_left_exact`. The `keep` entry also enforces the public input domain
2..17. Each trial measures fresh Core-to-C export, fresh Clang compilation/link,
and separately timed native calls through an external function pointer. Invalid
counts, lost high bits, and untouched failure outputs have independent witnesses.

```sh
python3 benchmarks/studies/core/word_guards/study.py /tmp/shift-variable
python3 benchmarks/studies/core/word_guards/study.py /tmp/shift-constant --entry keep
./dev probe --surface --core-library core/std/checked_word.vive \
  benchmarks/studies/core/word_guards/explicit.vive safe 2 63
```

The explicit Surface client exposes a tagged `Reply` through the ordinary provider
interface. Numeric `<<` traps on refusal. Each interface retains its own outcome.

Use `./benchmarks/bench study core-exact-shift --bounds CORE_FILE PROCEDURE`
to time range analysis and comparison queries **inside the native compiler**.
The observer admits and optimizes the file before starting the clock, then runs
200 iterations per observation on the same procedure. The normal arm reuses
production scheduling. The forced arm also solves procedures that normally skip
range analysis. Its witness counts decisions proved by this analysis alone.
