# Storage-syntax local exports and usage controls

The two original compilers each emit one C file containing 16 named roots from the same checked derived-key source. Each also runs its no-argument usage command. Callgrind measures the entire process, including the expected exit with status 2 for the usage command. The receiver checks every emitted C byte and every usage diagnostic against the retained original output. It also counts the storage-key library edge into the program parser. [Original observations](original.json.gz) · [Checked derived-key source](../../../../core/bench/derived-keys/keys.vive)

```sh
./benchmarks/bench study core-storage-syntax-cli-controls --cache /tmp/scoped-exports --artifacts /tmp/storage-syntax-cli
./benchmarks/bench study core-storage-syntax-cli-controls --cache /tmp/scoped-exports --jobs 1 --artifacts /tmp/storage-syntax-cli-serial
```

The prepared default executes all four original operations. `--jobs 1` runs them in their original order. `--history` reads the original PIDs, instruction counts, complete C outputs and diagnostics. The source and SDK cache is shared with the single-root storage-syntax compiler study. [Compiler preparation](../scoped_copy_observers/products.py) · [CLI receiver](run.py)

On Linux x86-64, the prepared default took 4.108 and 4.059 seconds. All four operations reproduced their original outputs. Each 16-root export wrote 64,096 bytes and called the storage-key library parser once. Each usage command wrote a 267-byte diagnostic and recorded zero calls on that edge. The same four commands ran serially in 21.854 seconds. [Linux qualification](qualification-linux.json)
