# Host reads and scalar input preservation

Core can certify an ordinary scalar input through immutable host projections.
`field`/`get` may replace their destination; text equality replaces no slot.
The conservative footprint applies on both ordinary edges. The reference proof
uses the existing host-frame theorem; it does not certify arbitrary native host
implementations, getter meaning, purity, backing stability or lifetime.

The [literal corpus](cases.json), [provider](provider.vive) and
[callers](positive.vive) were frozen at `38377c6f2` before the repair at
`f22aa58bc`. The runner still uses those exact literal cases. Its Vive 1.0 sources
are pinned at `99f4a54021`. The caller selects both host types and the
provider’s helpers explicitly. The observer resolves the tape’s names in the
caller’s scope. Eighteen histories cover successful/refused reads, forwarding,
literals, repeated inputs, exact NUL/Unicode names and caller-observed writeback.
Four distinct-named calls contrast eight rejected repeated/literal uses of
actual non-val writers. A val local copy can change without changing its caller.
The current conservative certificate also refuses write-then-restore bodies.

The targeted ScalarForwarding build and the three theorem axiom reports pass:
`planFormal_slot`, `preserves_slot`, `retainsFormal_slot` use only `propext`,
`Classical.choice` and `Quot.sound`. These are Core model results under Lean
4.19, separate from the minimal Lean4.35 Turing-model project.

The first focused run at `9b566daae` / actual tools `d1c1d7094` passes all
16 actors: 18 Reference histories, four named admissions and eight writeback
refusals, with 73 source guards. The existing scalar-input native C suite
passes at `399b92509` with the same actual compiler code. Its first two attempts
exposed stale diagnostic and writable-field negative expectations; focused
repairs preserve the original behavior literals and exercise a real shared
field reference before its rejected write. Both earlier failed logs are
retained separately. No Bag native run is added by the focused receiver.
[Exact Reference/native-attempt/axiom evidence](../../../../docs/research/results/host-scalar-preservation/summary.json)
retains those distinct pins and all earlier failures. The unchanged Source main and independently authored Core accessor ordering
policy now pass their separate safe Rust qualifications at `d5955dc88`: the
same36 Source histories and original36+controlled14 Core histories.
[Ordering evidence](../../../../docs/research/results/host-core-comparison/summary.json)
Fresh Source-controlled replay remains pending. No new native, performance or size result is claimed here.

From the repository root, after building matching actual Core tools:

```sh
.venv/bin/python core/bench/scalar-inputs/host_reads_check.py \
  --lake /absolute/path/to/lake \
  --core-tools-built-from FULL_ACTUAL_BUILD_COMMIT \
  --artifacts .local/host-scalar-qualification
```

The runner requires a fresh ignored output directory, clean whole Core and a
matching immutable build revision. It retains raw commands, guarded sources,
input-only host tapes, literal observations and failures. It does not build
tools or run native code. Keep the original frozen expectations intact if a
fixture needs a separately recorded setup repair.
