# Vive examples

Start with [your first Surface program](../docs/first-program.md) to build the compiler and run a short sum. Then choose an example below. Run the commands from the repository root.

## Run an application

Pass a **package directory** to the root `./vive` launcher for these programs. The package manifest maps each executable name to a procedure.

| Try | What to look for |
| --- | --- |
| [Benchmarks Game](benchmarks-game/README.md) | Pick one of ten native programs. `n-body` updates a buffer of records in place. `fasta` can pipe records to `k-nucleotide`. |
| [Durable key-value server](durable-kv/README.md) | Write a value over TCP, restart the server and read the value back. Trace the borrowed request fields and the receipt that ties a write acknowledgement to a successful sync. |

## Inspect a Surface library client

The [search client](stdlib/search.vive) locates a key in a sorted word array. In `[1,4,4,6]`, searching for 4 returns `Bounds(1,3)` with an exclusive upper bound. Searching for 5 returns `Inserted(3)`, the index where it would fit.

The client selects `binary_search` and `upper_bound` from `std.search`.

<!-- vive:run -->
```sh
./vive run examples/stdlib/search.vive --entry run --inputs span:1,4,4,6 4
```

```json
{"status":"ok","result":{"tag":"Bounds","payload":[1,3]}}
```

To check the linked Core procedures and inspect the public contract, run both commands on the same file.

<!-- vive:run -->
```sh
./vive check examples/stdlib/search.vive
./vive signature examples/stdlib/search.vive --entry run
```

The function borrows a `span` of words and returns a `Report` with two cases.
`match try binary_search(edit input, key)` binds the first equal index on
success or the insertion index on refusal. Only a hit needs an upper bound.

The [vector client](stdlib/vector.vive) binds its owner with
`using vec := vector_init<word>(4)?`. The first refusal handler reports
`InitRefused`. After acquisition, a refusal reports `Unexpected` and the
scope releases the vector. The [map client](stdlib/hashmap.vive) transfers
the map to an owning iterator and releases whichever owner is live.

Other clients demonstrate [byte edits](stdlib/bytes.vive),
[deque iteration](stdlib/deque.vive) and [hash sets](stdlib/hashset.vive).
Find the modules in the [standard library guide](../core/std/README.md).

### Build the six clients together

The [package manifest](stdlib/vive.toml) selects the same dotted module names
and gives each `run` function its own C symbol. You can use the six standalone
files unchanged.

<!-- vive:run -->
```sh
work=$(mktemp -d)
./vive run examples/stdlib --cache "$work/cache" --entry stdlib_search.run --inputs span:1,4,4,6 4
./vive build examples/stdlib --cache "$work/cache" --kind shared -o "$work/clients.so" --header "$work/clients.h"
```

The package call returns the same `Bounds(1,3)` result as the standalone
client. The generated header declares `vive_search` and the other five
exports. See [standard modules](../core/design/packages.md#select-standard-modules)
and the [build and export guide](../surface/BUILDING.md).

## Reproduce a numeric experiment

`./vive numeric` selects the Python numeric prototype. On Linux with Clang, the [domain example](domains/kernel.vive) sums the squares of the integers from 0 through 9 and reports `"result": 285`.

```sh
./vive numeric run examples/domains/kernel.vive --input 10
```

The [checked integer version](prototype/kernel.vive) expresses the same calculation with explicit `i64` types. The [DefraDB counter primitive](defra/int64_counter.vive) uses wrapping addition for a two-operand merge. The [numeric prototype guide](../docs/numeric-control.md) covers its commands and supported inputs.

For programs written directly in Core, see the [Core examples](../core/examples/README.md). The [documentation map](../docs/README.md) links to the language references.
