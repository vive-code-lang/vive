# B-tree keys ordered by priority

The map and set compare keys through shared references under `K:ord`. The fixture stores a resource whose priority is its only comparison field. Each incoming key, resident key and search key owns a different allocated payload and must be settled explicitly. Equal-priority insertions preserve the resident, and a lookup or removal can use a fresh key of the same priority. [Vive client](keys.vive)

The two workloads compare against Rust 1.88’s `BTreeMap` and `BTreeSet` and an independent sorted Python model. The Rust key implements equality and ordering by priority. It owns its payload and implements neither cloning nor hashing. On a duplicate, the set control uses a lookup to preserve the incoming key for the same observation. The runner checks the order in which each payload allocation is released and tests allocation refusal at every observed allocation on selected sizes. [Rust control](stock.rs) · [Allocation and value checks](check.py)

From `core/`, build `vive` and `nativeC`, then run `python3 bench/btree-order/check.py --sanitize`.

The recovered-entry workload uses an independently owned key and value for every binding and a separately allocated equal candidate. It inspects the key in the occupied or vacant ticket, settles the returned candidate on a hit, then replaces, restores, inserts or cancels. Allocation-denial histories also retry growth. The stock Rust control retains its incoming object with `get_key_value` and `get_mut`. A separate `entry` control observes the two candidate scalars before giving the key to Rust. Both drain the map in key order. [Recovery suite](recover_check.py) · [Complete entry workload](recovery_measure.py)


From `core/`, run `python3 bench/btree-order/recover_check.py --sanitize` to check custody and allocation refusal. To reproduce the release workloads, run `CC=clang-18 RUSTC=rustc python3 bench/btree-order/recovery_measure.py --out /tmp/vive-entry-recovery --cpu <free-cpu>`. Omit `--cpu` to check every digest without timing.

The recorded native cohort used Clang 18 and Rust 1.88 on x86-64-v3, with the same C clock driver for all three implementations. Each sample includes construction, all visits and an ascending drain. The two shapes use ascending construction and visits, or descending construction and an affine permutation of the visit keys. Each cell retains all six arm orders. Every admitted child had zero SMT-sibling busy ticks and at least 98% CPU time relative to wall time. Ratios are paired Vive time divided by Rust time. [Native measurements](results/entry-recovery.tsv)
