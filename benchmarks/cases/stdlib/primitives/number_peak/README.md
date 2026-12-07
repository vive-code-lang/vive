# Minimum and maximum of a packed binary32 row

Does the typed [number key](../../../../../core/std/primitives.md) keep a reduction as fast as an inline integer key? Compare two compiler or library revisions with the same [fold](fold.vive). The [17-cell and 1,021-cell rows](case.toml) separate call and tail costs from sustained throughput. A repeatable 5% change in the long row warrants inspecting the generated loop for scalar calls, wider arithmetic or a loss of vectorization.

The timer alternates minimum and maximum on one warm, unaligned row of seeded raw encodings. Each call skips any NaNs and the three trailing bytes. It returns the winning bits, or a canonical NaN if there are no numbers. Negative zero ranks below positive zero. The [driver](workload.cpp) checks the bits by comparing floats and resolving ties by sign. It also checks both zeros and a signaling NaN. Results are nanoseconds per complete cell.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'number-peak-*' --out "$dir/build"
for seed in 101 202; do
  ./benchmarks/bench run 'number-peak-*' --built "$dir/build" --seed "$seed" --out "$dir/$seed"
done
```

Add `--compiler-stdlib` to compare each compiler with its own standard library. Both libraries must define `FloatNumberKey`. This case runs only when selected.
