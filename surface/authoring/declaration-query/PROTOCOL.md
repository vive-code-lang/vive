# Declaration-query workflow experiment

Freeze this protocol before measuring. This is a tooling experiment, not a new
language rule, an agent-token result or a native application benchmark.

Compare the existing Surface declaration path with Core's optional compiled
`declarations` executable. Both must refresh their exact Lake dependency before
every query, acquire the existing Surface query lock across refresh and read,
and preserve every JSON field, order, diagnostic and exit status. Do not use a
timestamp shortcut, stale metadata cache or skipped build to manufacture a win.

The experimental child runs the real Surface CLI. Only the two subprocess
commands inside its declaration adapter change: the dependency build targets
`declarations`, then the executable replaces `lean --run`. The production
adapter remains unchanged during measurement. Preserve the interpreter's
timeout, environment, locking and result validation.

## Fixed workload

Use the qualified `surface/tests/collections/vector` program and provider.
One workflow has six fresh CLI processes, in this order:

1. Public `core-api` projection.
2. Lexical `core-api --within` projection.
3. Surface `check` with the Core provider.
4. Surface `api` with the provider.
5. Inline callable export of `run`.
6. Shared callable export of `run`.

Compare stdout/stderr/exit status and both emitted Core files byte-for-byte.
The two treatments write to equal-depth, separate artifact directories. Record
all commands, actual wall and child CPU time, peak process-tree RSS as reported
by the measurement mechanism, output lengths and dependency stages. Do not
describe a cumulative child high-water mark as a workflow peak.

Run eight warm pairs, alternating interpreter-first and executable-first. Keep
the same workload and toolchain throughout. Retain each cell and report paired
ratios, medians and ranges; this small local sample is not a portable speed claim.
Do not run concurrent compiler builds or timing studies in this checkout.

Before warm timing, record the first executable build on the existing development
cache separately. Then use two isolated, committed-source copies with **empty
Lake build directories**, one per treatment, and run one complete workflow in
each. These are cold build caches, not cold OS page caches. Retain both cold
totals and artifact sizes, including the optional executable. One cold sample
is descriptive, not a confidence interval. The language/toolchain itself is
already installed and is excluded equally; disclose that boundary.

## Correctness and decision

In fresh local copies of a small provider, compare both query scopes; alter a
declaration and require the next query to reflect it; replace the source with
an invalid declaration and require refusal instead of cached success. Run these
controls outside timing. Preserve independent mutation expectations. Verify the
changed commands still refresh before querying; malformed envelopes and failed
builds retain the adapter's existing checked behavior.

Adopt no automatic default solely from a warm win. If the executable materially
helps repeated actual Surface workflows while matching outputs/refresh/refusal,
consider an explicit opt-in with a clear cold-build and disk cost. Reject a
treatment with changed acceptance or stale results. A small/noisy speed change
does not justify another configuration. Keep language syntax, runtime code and
the vector oracle unchanged.

This workload is public development evidence. Subsequent agent studies must
count teaching, tools, errors and consumed failed attempts independently; a
faster metadata subprocess alone does not establish token efficiency.
