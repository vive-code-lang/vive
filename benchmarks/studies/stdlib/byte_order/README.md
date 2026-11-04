# Byte comparison across common-prefix lengths

Run the exported stdlib comparator from two built Core SDKs over the same 64 pairs in each timing block. Each case varies pointer alignment and comparison direction. The mixed-length corpus also compares proper prefixes. Python byte ordering supplies the expected sum. The output records native nanoseconds per comparison for each arm and block.

```sh
python3 benchmarks/studies/stdlib/byte_order/run.py /path/to/before/core /path/to/after/core /tmp/keys --cc clang --flag=-mcpu=native
```

Add `--reference /path/to/earlier/core` for a third release. The 63-byte case is the historical diagnostic. Keep its inputs separate from the validation cases when interpreting results.
