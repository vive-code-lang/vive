# Measuring incoming storage before a call

The compiler can now use the length read from an incoming owner or span to prove a call's source and destination bounds. On a span starting three words into its backing allocation, the 4,096-element weave used 15.2% less time for balanced inputs and 19.2% less for a short left run. The updated compiler won all 24 paired blocks in both cells.

These measurements compare `ee9fa1c` with its parent `450deee`. The observed input feeds a nested Vive caller. It measures the input, allocates the destination using that length, computes both endpoints and calls the weave. The parent emits the ordinary worker. The candidate emits a call to the specialized worker at this site. Replacing the destination with a one-word owner before the call makes both compilers emit identical checked C.

| Input and size | Parent µs | Candidate µs | Rust µs | C++ µs | Paired ratio [Q1, Q3] | Lower blocks |
|---|---:|---:|---:|---:|---:|---:|
| Owner, 4,096 balanced | 7.91 | 7.41 | 6.74 | 7.04 | 0.914 [0.895, 0.971] | 20/24 |
| Owner, 4,096 short left | 8.77 | 7.00 | 5.88 | 6.50 | 0.783 [0.769, 0.806] | 23/24 |
| Owner, 65,536 balanced | 335.79 | 329.05 | 311.49 | 367.64 | 0.975 [0.946, 1.009] | 16/24 |
| Owner, 65,536 short left | 347.95 | 317.20 | 319.74 | 371.07 | 0.911 [0.874, 0.926] | 24/24 |
| Span, 4,096 balanced | 8.74 | 7.30 | 6.81 | 6.98 | 0.848 [0.803, 0.872] | 24/24 |
| Span, 4,096 short left | 8.71 | 7.03 | 5.93 | 6.78 | 0.808 [0.769, 0.824] | 24/24 |
| Span, 65,536 balanced | 337.47 | 321.13 | 306.76 | 369.23 | 0.953 [0.917, 0.974] | 21/24 |
| Span, 65,536 short left | 336.04 | 331.73 | 329.46 | 368.45 | 0.970 [0.951, 0.988] | 20/24 |

Times are median microseconds per complete export. Ratios and quartiles come from candidate/parent times within each block. All four arms ran in balanced order on CPU 68 of the same Xeon Platinum 8573C, with Clang 18.1.3, Rust 1.88.0 and x86-64-v3. The owner and the Rust/C++ controls allocate and fill `n` source words. The Vive span allocates and fills `n + 3` words, then opens the final `n`. All four see the same logical sequence starting at 17. The controls zip the shared prefix and copy the tail. Each arm made two allocations and two frees in each audit. The driver checks the actual timed digest sum against the independent model before retaining its per-call expected digest in the row. [Owner timings](results/incoming-owner.tsv) · [Span timings](results/incoming-span.tsv) · [Owner allocations](results/incoming-owner-allocations.tsv) · [Span allocations](results/incoming-span-allocations.tsv)

The emitted units were identical for all 683 previous compile requests. The new fixtures account for the code changes under measurement. The candidate compiled the incoming owner and span exports in 6.60 and 6.84 ms, versus 6.37 and 6.51 ms for the parent. Paired ratios were 1.044 [1.017, 1.073] and 1.043 [1.017, 1.069]. [768 compiler observations](results/incoming-compile.tsv)

## Reproduce

Build each revision and set `PARENT` and `CANDIDATE` to the resulting `nativeC` executables. From `core/` in the `8f0c13ee3d` checkout containing the workload and its DefraDB inputs, select an isolated physical `CPU` and set `CC`, `CXX` and `RUSTC` to the desired toolchains.

```sh
for input in owner span; do
  python3 bench/optimizer/call-bounds/measure_weave.py --incoming "$input" \
    --parent "$PARENT" --candidate "$CANDIDATE" --parent-revision 450deee --candidate-revision ee9fa1c \
    --cpu "$CPU" --out "/tmp/vive-incoming-$input"
done
python3 bench/optimizer/value-ranges/measure_compile.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --export incoming_owner /tmp/vive-incoming-owner/measured.vive run \
  --export incoming_span /tmp/vive-incoming-span/measured.vive run \
  --ports ../ports/defradb --cpu "$CPU" --out /tmp/vive-incoming-compile.tsv
```

[Owner environment](results/incoming-owner-environment.json) · [Span environment](results/incoming-span-environment.json) · [Fixture and oracle](check_measured.py)
