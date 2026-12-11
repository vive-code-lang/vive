# Migrate a Vive program from draft 490

Start with the source and build commands that work on draft 490. For older
releases, check the [edition changes](spec/CHANGES.md) for your starting point.

## Keep the same driver and result format

From a checkout, run `./dev build`. The root `./vive` now handles standalone
Surface and Core files as well as packages. **If you used the Python arithmetic
control, insert `numeric` before `check`, `api`, `build` or `run`.**
Keep the source and the rest of the command. Package commands stay the same.

| Previous command | Command from the checkout root |
| --- | --- |
| `./vive run kernel.vive --input 10` | `./vive numeric run kernel.vive --input 10` |
| `./surface/vive check FILE` | `./vive surface check FILE` for the same JSON report |
| `core/.lake/build/bin/vive check FILE` | `./vive check FILE` for Core admission |
| `./surface/vive run FILE --entry f --inputs '[10]'` | `./vive run FILE --entry f --inputs 10` |
| `core/.lake/build/bin/vive run FILE f 10` | `./vive run FILE f 10` |
| `core/.lake/build/bin/vive coverage FILE f` | `./dev coverage FILE f` to build and run the proof tools |

Standalone `--inputs` accepts an ordered list like `--inputs 2 true` or the
original JSON array `--inputs '[2,true]'`. Use `-o` or `--output` for a build.

The two `run` forms report different outcomes for the same input. The
[sum example](../surface/spec/examples/sum.vive) accepts 0 through 20.
The typed call reports a trap and exits 1 for 21.

<!-- vive:run exit=1 -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 21
```

```json
{"status":"trap"}
```

The positional call exits 0. A script must read `status` to detect refusal.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive sum_to 21
```

```json
{"status":"err","result":null}
```

For input 10 the typed call returns `"value":55` and the positional call
returns `"result":55`. See [driver selection](../surface/BUILDING.md#choose-the-entry-point)
and the [numeric control](numeric-control.md) for build options.
