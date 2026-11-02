# Stored identity controls

The CID control crosses grouped and per-digit base32 loops with arithmetic and lookup-table alphabets. Every variant checks the same 59 stored identifiers. On Xeon, grouping reduced the arithmetic variant from 1,335 to 560 guest instructions per CID and the table variant from 1,164 to 447. The checked Vive formatter took 1,714. [CID grouping investigation #187](https://github.com/vive-code-lang/vive/issues/187)

The UUIDv5 control counts successful checked SHA-1 hardware block dispatches over the driver's preflight, warmup and measured scans. Both tested Xeon compiler arms used the hardware provider for all 354 blocks. [Paired measurements and provider evidence](../../../results/2026-11-02-history/defradb-stored-identities.md)

```sh
./benchmarks/bench study defradb-stored-identity-controls --built /tmp/identity-checked --out /tmp/identity-controls
```
