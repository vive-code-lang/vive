# B-tree keys ordered by priority

The map and set compare keys through shared references under `K:ord`. The fixture stores a resource whose priority is its only comparison field. Each incoming key, resident key and search key owns a different allocated payload and must be settled explicitly. Equal-priority insertions preserve the resident, and a lookup or removal can use a fresh key of the same priority. [Vive client](keys.vive)

The two workloads compare against Rust 1.88’s `BTreeMap` and `BTreeSet` and an independent sorted Python model. The Rust key implements equality and ordering by priority. It owns its payload and implements neither cloning nor hashing. On a duplicate, the set control uses a lookup to preserve the incoming key for the same observation. The runner checks the order in which each payload allocation is released and tests allocation refusal at every observed allocation on selected sizes. [Rust control](stock.rs) · [Allocation and value checks](check.py)

From `core/`, build `vive` and `nativeC`, then run `python3 bench/btree-order/check.py --sanitize`.
