# Generic maps and borrowed fields

Use `std.map` when keys or values have their own types. The standard
[owned hash map](owned_hash_map.vive) implements storage, lookup, resizing
and cleanup. [std.map](map.vive) publishes its operations with named inputs,
results and refusal contracts. For a standalone
program, `import std.map as table;` selects the library shipped with the
compiler unless a project copy is available. In a package, select the
module in `vive.toml`.

```toml
[package]
name = "catalog"
version = "1"

[dependencies]
std = { modules = ["map"] }

[[module]]
name = "catalog"
surface = ["catalog.vive"]
```

A generic value can own a buffer, a collection or another record. This
lookup lends one field to the caller. The function can finish while the loan
remains live because its result names the incoming map view.

```vive
module catalog;
import std.map as table;

pub record Row<T> {
  revision:word;
  value:T;
}

pub fn lookup<T>(rows:ref<table.Map<PackedBytes,Row<T>>>, key:bytes)
    -> value:ref<T>@rows {
  invoke table.borrow_bytes(rows,key,row)?;
  value = &row.value;
}
```

Use `import catalog as db;` in a consuming package. Its row type is
`db.Row<buffer<u8>>`, for example. Each package module owns its nominal
declarations even if two packages choose the same record name. A procedure
may explicitly specialize a call with `db.lookup<buffer<u8>>`. Place types
usually determine the arguments. Core checks their inferred requirements.
A returned loan protects the map through the last use of the borrowed
field. The caller may discard or reuse the query immediately.

| Operation | Success | Refusal |
| --- | --- | --- |
| `init(reserve)` | New, empty map | No map |
| `insert(map,key,value)` | Consume both inputs, retain existing entry on duplicate, return insertion flag | Keep key and value |
| `put(map,key,value)` | Consume both inputs, replace any old value | Keep key and value |
| `put_bytes(map,key,value)` | Store an owned packed key and consume value | Keep value |
| `put_text(map,key,value)` | Validate UTF-8, then perform the same write | Keep value, including for invalid UTF-8 |
| `get(map,query)` | Copy a value whose type permits duplication | Key absent |
| `borrow_get(map,query)` | Lend the resident value using a shared key of type `K` | Key absent |
| `borrow_bytes(map,query)` | Lend the resident value using a byte descriptor | Key absent |
| `borrow_text(map,query)` | Lend the resident value using a shared `Utf8String` | Key absent |
| `take_key`, `take_bytes` | Remove and return the owned value | Key absent |
| `next(map,cursor)` | Advance the cursor and lend a key and value | End of scan |
| `disjoint(map,queries)` | Transfer the map into a handle and separate value slots | Keep the map |
| `restore(held,values)` | Reassemble the map | Keep the handle and slots |

The byte and text operations use `Map<PackedBytes,V>`. Each key stores its
own bytes, including their length. Text matching uses exact UTF-8 bytes.
Use `put_text` for unvalidated input. A map also admits arbitrary byte keys
through `put_bytes`. Both lookup forms avoid allocation. `borrow_text`
borrows the query's octets without constructing a temporary key. A
`slice<u8>` or `ref<buffer<u8>>` can also supply `borrow_bytes`.
The [word façade](../../surface/std/hashmap.vive) retains its copied lookup.

## Carrying a loan

A record or variant that carries a reference or typed slice declares its
root type after `anchored`. Each place holding that type names its particular
root after `@`. The anchor itself takes no storage.

```vive
pub record Hit<T> anchored table.Map<PackedBytes,Row<T>> {
  value:ref<T>;
  revision:word;
}

pub variant Search<T> anchored table.Map<PackedBytes,Row<T>> {
  Found(row:Hit<T>),
  Missing
}
```

The declaring module constructs either case and opens the anchored record.
A consumer can open a public anchored variant with an exhaustive match.
Each arm gets a fresh lexical binding with the specialized payload type.
Matching an owning variant transfers its selected fields. Matching a reference
to a variant lends references to those fields.

```vive
match result {
  Found(hit) => { invoke db.read_hit(view,hit,field,revision)?; }
  Missing => { fail; }
}
```

A consumer may pass the selected payload to a helper. That helper can return the field as `ref<T>@rows`. Packing requires
every loan to derive from the declared view. Unpacking restores that
dependency. A record with owning fields transfers them along with the loan.
A stored owner cannot contain a loan with an untracked lifetime.

## Iteration and draining

`iter(view,cursor)` creates an iterator anchored to the shared map view.
`iter_len(view,cursor,left)` reports the number of remaining entries.
`iter_next(view,cursor,key,value)` lends a key and value until their last use.
They borrow the map, so the caller can advance the cursor while keeping
an earlier result. Release the cursor before releasing its view. The
map cannot be edited while these loans are live.

`drain(map,held)` takes ownership of the map. Each successful
`drain_next(held,key,value)` transfers one key and value to the caller.
`drain_finish_empty(held,map)` returns the original backing when empty
and retains the drain on refusal. `drain_close(held,map)` also disposes
of any unvisited entries. The key and value types must support disposal
for early close. The [iteration example](../tests/integration/typed_modules/map_iteration.vive)
opens a map with two owners, reads a borrowed value, attempts to finish a
nonempty drain, takes one value, then closes early and verifies the
restored map is empty.

## Running the examples

The [provider](../tests/integration/typed_modules/store.vive) and
[consumer](../tests/integration/typed_modules/consumer.vive) show both
ordinary exits, sibling field edits and repeated borrowed text lookups.
The package test compiles the provider, deletes its sources and links
a C caller to the consumer. It compares allocation attempts with zero,
one and 64 lookups of the same prepared string. The
[text example](../tests/integration/typed_modules/std_map.vive) reuses the
value retained after invalid UTF-8 and releases the successful query before
reading the stored field.

The [numeric reader](../tests/integration/typed_modules/reader.vive) calls
a public procedure with one word result, then narrows it explicitly to a
decimal digit. The [Core reader](../tests/integration/typed_modules/places.vive)
uses qualified types in a nested record and returns a loan through a generic
helper. Run the following from `core/`.

```sh
python3 tests/integration/typed_modules/check.py
python3 tests/integration/typed_modules/packages.py
```
