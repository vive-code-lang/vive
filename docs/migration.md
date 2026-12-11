# Migrate a Vive program from draft 490

Start with the source and build commands that work on draft 490. For older
releases, check the [edition changes](spec/CHANGES.md) for your starting point.

## Preserve named procedure results

Check logical `fn` and `signature` headers with **one bare name after `->`**.
A built-in type or capitalized name now denotes an unnamed result of that type,
unless the name already denotes an input, a vacant parameter or a place with
a named default. A compound type such as `&Row@src` also denotes one unnamed
result. Lists of results, explicit `name:T` annotations and `!` exits keep
their meaning.

| Intent under `places: word` | Draft 490 | Write now |
| --- | --- | --- |
| Keep a word count called `bytes` | `-> bytes` | `-> bytes:word` |
| Keep an output called `Plan` | `-> Plan` | `-> Plan:word` |
| Name a count `size` | `-> size` | `-> size` |
| Return one unnamed `Plan` | `-> :Plan` | `-> Plan` or `-> :Plan` |
| Force a lowercase type alias | `-> :count` | `-> :count` |

`fn count(n) -> word = n` can give the same answer even though its output
has lost the name `word`. Use `-> word:word` to retain the name, or `-> :T`
to force a type when `T` also names a place.
Check `success` and `failure` in `./vive signature FILE --entry NAME` before
relying on named arguments or forwarding. The [bit writer](../core/std/bit_packer.vive)
now says `-> bytes:word ! writer`. It returns a count on success and the
writer on refusal.

<!-- vive:run -->
```sh
./vive signature core/std/bit_packer.vive --entry bits_le_finish |
  python3 -c 'import json,sys
sig = json.load(sys.stdin)["signatures"][0]
for outcome in ("success", "failure"):
    print(outcome, [(p["name"], p["type"]) for p in sig[outcome]])'
```

```text
success [('bytes', 'word')]
failure [('writer', 'LEBitWriter')]
```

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

## Optional shorter forms

In a value module, `sum Choice { Empty, Item(N) }` still declares a type.
You can use `sum` as a function, local or field name.

In a concrete logical body, `expand Clamp(dst, n, limit)` can be
`Clamp(dst, n, limit)` on its own line. Use `Name()` for a fragment without
arguments. Omit `?` because the inserted statements use the caller’s refusal
path. Keep `expand` in reusable templates and for computed or shared names.
A procedure of the same name takes precedence over a fragment.

For more examples, see [Writing Vive](agent-guide.md) and the
[Surface syntax guide](../surface/SYNTAX.md).
