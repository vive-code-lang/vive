# DefraDB document identities and production index selection

The identity clients use the 59 CIDs from the original stored-block journal at DefraDB Rust revision 76e33a06. One reported scan reads all 59 memory-resident inputs. The seed client checks 16 UUID bytes per input. The text client checks canonical base32 output and the written length. The whole constructor parses a CID, calls Rust `DocID::new_v0` and checks the two-byte version, 16-byte UUID and all 36 retained CID bytes. Its 54-byte observation differs from the public DocID wire encoder’s 17 bytes. The fixtures stage input and expected output before warmup and clocks. [Sources and original packets](provenance.json)

The SHA-1 study compares the original UUID v5 default provider with the 8d72 and 49f2 checked issuers. A second cohort builds the same public Rust constructor with RustCrypto SHA-1 0.11.0, which selects hardware on the original Xeon. C++ OpenSSL EVP and stack `SHA_CTX` are separate seed controls. CID body generation uses SHA-256 and has a separate benchmark. The CidText study preserves the original `Cid::to_string()` and the one-line upstream `CidText::new` change, then compares the forwarded and periodic checked encoders with Rust and C++ providers. Each source boundary retains its own whole-constructor or text-only observation.

The selector calls Rust `select_best_index_with_estimates` on real `Filter`, `IndexDescription` and `IndexEstimates` values. The 703 program performs Rust condition scoring and calls checked rank-step and finish exports. The 0839 first batch, 6236 inline batch, cc86 equality entry and bb92 estimate lookup are separate historical products. Each counting-allocator program uses 40 inputs and measures 64 calls on each. It records successful allocations, reallocations and requested bytes after an oracle call. The timing executable uses MiMalloc 0.1.52, checks the winning index pointer after every call and reports both thread CPU and wall time. Each of the three historical cohorts has seven inputs and all six three-arm orders. [Archived observations](history.json)

The normal CLI accepts `--products DIR` or `DEFRA_IDENTITY_INDEX_PRODUCTS` for Linux products built from the sources in this directory. Use `--history` on any host to inspect the original balanced measurements.

```sh
./benchmarks/bench study defradb-docid-sha1-providers --products "$PRODUCTS"
./benchmarks/bench study defradb-cidtext-constructor --products "$PRODUCTS"
./benchmarks/bench study defradb-index-selector-allocations --products "$PRODUCTS"
./benchmarks/bench study defradb-index-selector-orders --products "$PRODUCTS"
```

The bounded replay rotates each identity cell’s three programs and runs all six orders for every selector input. Its raw samples retain the clocks and exact denominators. The historical identity quartets and physical quiet-window admissions are in the original records.

## Rebuild and qualification

Use the upstream Git checkout containing 76e33a06, a Vive checkout with its public history, Lean 4.19.0, Rust 1.99.1, Clang 18, OpenSSL development files and Valgrind headers. The public build stages the original checked graphs and six historical nativeC issuers, emits the six identity and eight selector C units, then compiles and links the original Rust clients. Three exact Git patches restore the private CidText issuer chain from public 57226074. The 0839 issuer serves all five historical rank source/binding profiles. It restores the original document sources between provider builds and selects the locked query crate’s float-roundtrip serde_json dependency. The separately rebuilt unmodified upstream selector provides an additional allocation control. The archived 6236 allocation observer from Porter remains a distinct independently linked measurement.

```sh
python3 benchmarks/studies/defradb/identity_index/build.py all --work /tmp/defra-identity-index --rust-repo /path/to/defradb.rs --jobs 8
export DEFRA_IDENTITY_INDEX_PRODUCTS=/tmp/defra-identity-index/products
./benchmarks/bench study defradb-index-selector-orders
```

On November 2, all four study commands passed with the original Linux products and again after rebuilding from public sources. Each identity family ran 54 child processes, each selector cohort ran 126, and every allocation observer checked all 2,560 calls. The complete inputs, original binaries, rebuilt binaries, raw rows and compiler receipts are archived from the integration host. [Fresh measurements and archive location](qualification.json)

All six compilers rebuilt on Linux. Every one of the 14 exports was byte-identical to the corresponding original issued C. The normal public rebuild then linked the Rust and C++ clients and passed all four registered commands. [Compiler pins, per-unit comparisons and second source-host archive](issuer-qualification.json)
