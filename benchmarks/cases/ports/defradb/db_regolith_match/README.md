# Regolith overlapping LZ4 matches

`defradb-regolith-overlap` expands a 96-byte match in an initialized 128-byte output buffer. Calls cycle through distances of 2, 4, 8 and 13 bytes. At distance 2, a seed of `AB` generates `ABAB…` because the forward copy reads the bytes it just wrote. The decoder handles distance 1 through a separate fill operation. The suite reports time per **copied byte** and reuses the seeded buffers. [Case definition](case.toml) · [Decoder adapter](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/regolith_lz4/upstream.patch)

From the repository root, use the [suite](../../../../README.md) to check the copies or time the four distances together.

```sh
./benchmarks/bench inputs defradb
./benchmarks/bench check defradb-regolith-overlap
./benchmarks/bench run defradb-regolith-overlap
```

Before timing, the [driver](workload.cpp) repeats bytes from the original seed to predict the whole buffer and checks the returned cursor. With only three bytes available, it checks the exact written prefix, the untouched suffix and the caller's preserved cursor.

The [captured SSTable study](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/regolith_lz4/README.md) counted guest instructions across complete decoder loops on 30 blocks, including sink initialization. The four distances here are constructed inputs. The original distribution of match distances is unavailable.
