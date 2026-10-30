# Aliased relay custody replay

At a6db753be9965f843b90b2a389151af751869421, build the normal Core targets
`declarations`, `vive` and `nativeC`. In this extracted directory run:

```sh
python3 replay.py --checkout /path/to/vive --artifacts /tmp/relay-observed
```

The runner re-emits the accepted Surface files with machine-local import paths.
It prints each command and checks all eight raw trace rows under both native compilers.
Use `--normal` only to compare a normal-admission candidate. The pinned inputs use
the opt-in Surface loader. The positive intentionally consumes the result of the
caller’s close without propagating its error; the provider settles before reporting
that error. The two signed inputs fields following flow are allocation denial
(−1 means none) and injected open ordinal. The remaining fields are release mask
and provider variant. The host is the stock physical receiver with capacity for
three sequential opens/settlements: compiler define CHOICE_MAX_BLOCKS=3 and one
receiver assertion raised from two to three. No provider ABI changes.
