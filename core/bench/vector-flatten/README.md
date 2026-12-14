# Flatten a vector of fixed-width rows

`RowVector<W,T>` stores rows contiguously in a single `Vector<T>`. Each row offered to the vector must have type `FixedArray<W,T>`. The library checks its length when constructing the row. Clients cannot construct either representation directly. Pushing a row moves its elements into the common backing. If the backing cannot grow, the caller gets both the original table and the offered row back. Looking up a row borrows its elements from the table. [Library](../../std/fixed_rows.vive)

The [ticket client](owners.vive) borrows the table’s width while it builds a row.
It releases that loan before offering the row. If growth fails, it opens the
returned row and settles its tickets. The [word client](measure.vive) starts
the meter after the last push and stops it after reading the flattened
length and capacity.

Use `width_even(width_one()?)?` to build a width of two.
`width_even`, `width_odd`, `fixed_width` and `fixed_array` borrow
their width. `row_vector_len`, `row_vector_capacity`,
`row_vector_width` and `row_vector_row` borrow their table.
Close any returned loan before `row_vector_push(edit table, move row)?`.

`vector_into_flattened` consumes the table and returns its element vector. Flattening transfers the allocation without visiting or disposing of any element. Width zero supports empty rows and yields an empty flat vector. The representation uses explicit width witnesses and stores elements with Vive's existing `Vector<T>` layout. Rust's native fixed-array ABI and its capacity rules for arbitrary zero-sized element types have separate semantics. [Rust 1.88 implementation](https://doc.rust-lang.org/1.88.0/src/alloc/vec/mod.rs.html) 

## Ownership and costs

The Rust workload uses actual `Vec<[Ticket; N]>::into_flattened` at widths 0 through 3. It compares row counts, capacities, lookup, flattened length, and every original ticket released. The release and sanitizer builds agreed with Rust on 323 ordinary histories and 426 injected allocation failures. Across the 711 histories that reached flattening, the observing host found all live allocation addresses, byte sizes and ordinals unchanged, with no new allocation attempt or release. There were 2,568 original releases. A wrong-size input vector returned intact in 96 cases. Refused growth returned the already-validated row in 51. The interpreter reproduced 51 complete frames. The compiler rejected both mixed widths and direct construction of a private array. [Vive workload](owners.vive) · [Rust workload](stock.rs) · [Allocation observer](native.c) · [Receiver](check.py)

Callgrind counted the conversion plus reading the flat length and capacity, with construction and disposal outside the region. Each count below held at 0, 16, 4,096 and 65,536 rows. These are guest instructions on x86-64-v3. [Vive workload](measure.vive) · [Rust workload](measure.rs) · [Driver](profile.py)

| Elements per row | Vive | Rust 1.88 |
|---:|---:|---:|
| 0 | 9 | 13 |
| 1 | 8 | 16 |
| 3 | 8 | 18 |
| 8 | 8 | 18 |

## Check that flattening preserves the backing

The observer records each live allocation before and after converting the rows to one vector. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
python3 bench/vector-flatten/check.py "$PWD" "$(mktemp -d)/vector-flatten"
```
