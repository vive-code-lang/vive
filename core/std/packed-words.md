# Packed integer lanes

A word can carry eight unsigned bytes, four 16-bit integers or two 32-bit integers. A lane is one of these fields. Its width is the final, literal argument to each operation. Lane zero occupies the least significant bits. Read a little-endian field to place the first byte in lane zero.

```vive
module pixels;
domain Word = 0..18446744073709551615;
pub distance(a:Word,b:Word)->Word {
  return lane.reduce_add(lane.absdiff(a,b,8),8);
}
```

The same expression works in a logical frame. When the interface uses the fixed integer `u64`, convert each packed input to `word` and convert the result back.

```vive
fn distance(a:u64,b:u64) -> score:u64
  delta = lane.absdiff(word(a),word(b),8)
  return u64(lane.reduce_add(delta,8))
```

In a physical Core frame, write the destination first and the width last.

```vive
proc distance in a:word b:word out?:word ok = out err =
  locals delta:word
  lane.absdiff delta a b 8
  lane.reduce_add out delta 8
  return ok
end
```

The packed value has the ordinary word calling convention. An ordinary domain must span the full unsigned word. Operations are total and leave memory alone. Loads and stores still check the declared field extent, and stores still check the value width. A grouped store publishes one field. If a short row must publish a partial prefix, lend the group as a checked call window and process a refused window one element at a time.

| Operation | Result at width `k` |
| --- | --- |
| `lane.add(a,b,k)`, `lane.sub(a,b,k)`, `lane.mul(a,b,k)` | Arithmetic modulo 2ᵏ in each field |
| `lane.add_sat(a,b,k)`, `lane.sub_sat(a,b,k)` | Clamp each result to [0, 2ᵏ − 1] |
| `lane.min(a,b,k)`, `lane.max(a,b,k)`, `lane.absdiff(a,b,k)` | Unsigned minimum, maximum or absolute difference |
| `lane.avg(a,b,k)`, `lane.avg_up(a,b,k)` | Exact mean rounded down or up |
| `lane.shl(a,n,k)`, `lane.shr(a,n,k)` | Logical shift by the same scalar count `n mod k` in each lane |
| `lane.splat(x,k)` | Broadcast the low `k` bits |
| `lane.widen_lo(a,k)`, `lane.widen_hi(a,k)` | Zero-extend the lower or upper half of the fields to width `2k` |
| `lane.pack(a,b,k)` | Truncate each `2k`-bit field to `k` bits. Place the fields from `a` below those from `b`. |
| `lane.reduce_add(a,k)`, `lane.dot(a,b,k)` | Sum the fields or their full-width pairwise products into a word modulo 2⁶⁴ |

The reference interpreter and constant folder share one element model. On little-endian Clang targets, emitted C uses vector operations and copies bits between words and vectors. Clang chooses the instructions. Other targets use unsigned C shifts and arithmetic. Define `VV_LANES_PORTABLE` when compiling to exercise that path. Neither form requires extra alignment.

The [half-pixel predictor](../../ports/ffmpeg/hpel/rows.vive) widens four rows before summing and packing them. [Motion comparison](../../ports/ffmpeg/me_cmp/pixels.vive) uses absolute differences and reductions. Run `python3 tests/integration/typed_lanes/check.py` from `core/` to compare the interpreter and both C paths with independent integer calculations, including short destinations.
