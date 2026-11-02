# Running the method compiler studies

The bounded commands run the last historical parent/candidate pair and the two shipping issuers. They use up to four physical cores allowed by the caller's Linux affinity. Each count comes from a separate process. Repeated runs reuse the linked phase executables in `--cache`. `--jobs 1` runs serially, and `--profile original` selects serial execution by default. The original order visits each issuer's marked inputs in sequence. For complete exports, the parent runs first at widths 1 and 64 and the candidate first at 16 and 128.

A prepared Xeon Platinum 8573C took 3.29–6.35 seconds per bounded study on four physical cores. The component columns below use serial runs. Preparation includes SDK lookup, compiled phase preparation, ELF measurements and the normal resource and graph checks. Export verification compiles the returned C and exercises its complete six-word ABI.

| Study | Serial wall | Four-core wall | Preparation | Export verification | Callgrind children | Tool startup estimate | Direct selected children |
|---|---:|---:|---:|---:|---:|---:|---:|
| Method names | 19.20 s | 6.35 s | 1.64 s | 0.25 s | 17.27 s | 13.01 s | 0.048 s |
| Method disposal | 12.12 s | 3.29 s | 1.33 s | 0.25 s | 10.53 s | 9.20 s | 0.029 s |
| Instance traversal | 18.63 s | 6.07 s | 1.57 s | 0.25 s | 16.79 s | 13.50 s | 0.046 s |

The tool startup estimate uses the same executable, environment and instrumentation settings with no operation argument. It subtracts the direct no-argument process time. These controls account for about 68%, 76% and 72% of serial wall time respectively. The direct selected children execute the actual counted inputs without instrumentation and include ordinary process startup. Both estimates come from independent launches. The Callgrind child column already includes startup and instrumented execution. [Per-study observations](results/bounded-costs.json)

For a single issuer and input, these commands retain the selected complete output check. On the prepared worker they took 2.25, 3.05 and 2.04 seconds, respectively.

```sh
./benchmarks/bench study core-issued-method-names -- --role after --case repeated:64
./benchmarks/bench study core-source-method-disposal -- --role after --case export:1
./benchmarks/bench study core-concrete-instance-traversal -- --role after --case fan:16
```

Use `--jobs 1 --breakdown` to repeat the direct and no-work controls. `--products DIR` retains the linked phase, emitted C, raw profiles and logs. The full serial profiles produced 128, 24 and 76 counters in the three studies. Their historical inputs, compiler footprints and results are described in the [names](names/README.md), [disposal](disposal/README.md) and [traversal](traversal/README.md) guides.
