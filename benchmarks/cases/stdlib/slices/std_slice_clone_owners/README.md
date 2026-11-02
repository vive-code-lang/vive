# Deep-clone a slice of two-word owners

The original Core and C++ lifecycle entries reserve the destination and clone either the entire selected range or a bounded prefix into it. Rust uses slice repetition for words and Clone on boxed slices for owners. The common clock isolates repetition or deep cloning. Each arm then destroys the input and consumes the full output digest.

[Original workload and evidence](../../../../../core/bench/slice-clone/README.md)
