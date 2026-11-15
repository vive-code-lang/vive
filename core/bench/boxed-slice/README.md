# Owning boxed slices

To replay the round-trip ownership and refusal checks, run `python3 bench/boxed-slice/check.py "$PWD" /tmp/vive-boxed-slice` from `core/`, using a built Core checkout as the first argument.

Converting a vector to a boxed slice trims spare capacity. If the allocation fails, the caller recovers the original vector and its elements. Converting the boxed slice back moves the backing descriptor directly. The vector then has capacity equal to its length. A shared slice borrows the boxed owner and keeps it alive. [Implementation](../../std/boxed_slice.vive) · [Rust Vec conversion](https://doc.rust-lang.org/1.88.0/std/vec/struct.Vec.html#method.into_boxed_slice) · [Rust boxed-slice conversion](https://doc.rust-lang.org/1.88.0/std/primitive.slice.html#method.into_vec)

The checked round trip matched safe Rust 1.88 in 124 cases. A Clang 18 sanitizer build tracked original payload addresses and release order across 1,824 allocation histories. It recovered the original backing on all 80 shrink refusals. The Reference interpreter agreed on 23 selected exits. The checker rejected consuming a borrowed boxed slice, opening its private backing and dropping a boxed slice containing a mandatory resource. [Checked workload](trace.vive) · [Stock Rust](stock.rs) · [Allocation and ownership checks](check.py)

At 4,096 elements with one spare slot, the checked conversion to a boxed slice executed 3,216 instructions for words and 10,654 for owning elements. Safe Rust executed 90 in both cases. These Callgrind measurements use eager dynamic linking and cover the conversion alone. The return to a vector took six instructions in the checked implementation and five in Rust in the default-linking cohort. [Rust cost roots](cost.rs) · [Vive cost roots](trace.vive)
