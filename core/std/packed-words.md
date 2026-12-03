# Packed integer lanes

Use `lane.*` to do the same unsigned operation on several fields of one 64-bit word. The width `k` is the final argument and must be a literal. Choose 8 for eight bytes, 16 for four halfwords or 32 for two integers. Lane zero occupies the least significant bits, so a little-endian load places the first byte in lane zero.

## Sum the absolute differences between bytes

Save this complete Surface module as `pixels.vive`. Its domain covers the full unsigned word, allowing any packed byte pattern as an argument.

```vive
module pixels;
domain Word = 0..18446744073709551615;
pub main(a:Word,b:Word)->Word { return lane.reduce_add(lane.absdiff(a,b,8),8); }
```

From the repository root, after [building the compiler](../../surface/README.md), run the module. Adjust the path if you saved it elsewhere.

```sh
./surface/vive run pixels.vive --inputs '[255,256]'
```

The JSON reports `"value":256`. The inputs are only one apart as whole words, but their low two bytes both differ. The [source-form check](../tests/integration/source_forms/frame_places.py) exercises these inputs and checks that using a variable as the width is rejected.

| From least to most significant | Lane 0 | Lane 1 | Lanes 2–7 |
| --- | ---: | ---: | ---: |
| `a = 255` | 255 | 0 | 0 |
| `b = 256` | 0 | 1 | 0 |
| `lane.absdiff(a,b,8)` | 255 | 1 | 0 |

`lane.reduce_add` adds all eight differences into a single word, so the result is 255 + 1 = 256. For a pixel block, [motion comparison](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/me_cmp/pixels.vive) uses the same two operations on successive loads.

## Use a framed procedure

In a logical frame with fixed `u64` inputs, convert each packed input to `word` and convert the reduced result back to `u64`.

```vive
fn distance(a:u64,b:u64) -> score:u64
  delta = lane.absdiff(word(a),word(b),8)
  return u64(lane.reduce_add(delta,8))
```

In a physical Core frame, give the destination first and the lane width last.

```vive
proc distance in a:word b:word out?:word ok = out err =
  locals delta:word
  lane.absdiff delta a b 8
  lane.reduce_add out delta 8
  return ok
end
```

## Choose the operation

| Operation | Result at width `k` |
| --- | --- |
| `lane.add(a,b,k)`, `lane.sub(a,b,k)`, `lane.mul(a,b,k)` | Wrap each field modulo 2ᵏ. |
| `lane.add_sat(a,b,k)`, `lane.sub_sat(a,b,k)` | Clamp each result to [0, 2ᵏ − 1]. |
| `lane.min(a,b,k)`, `lane.max(a,b,k)`, `lane.absdiff(a,b,k)` | Take the unsigned minimum, maximum or absolute difference in each field. |
| `lane.avg(a,b,k)`, `lane.avg_up(a,b,k)` | Round the exact mean down or up. |
| `lane.shl(a,n,k)`, `lane.shr(a,n,k)` | Shift all lanes logically by the same scalar count `n mod k`. |
| `lane.splat(x,k)` | Broadcast the low `k` bits. |
| `lane.widen_lo(a,k)`, `lane.widen_hi(a,k)` | Select the lower or upper half of the fields and zero-extend each to width `2k`. |
| `lane.pack(a,b,k)` | Keep the low `k` bits of each `2k`-bit field. Place the fields from `a` below those from `b`. |
| `lane.reduce_add(a,k)`, `lane.dot(a,b,k)` | Sum the fields or their full-width products modulo 2⁶⁴. |

When an intermediate sum needs more than `k` bits, widen before adding, then pack once the result fits. The [half-pixel predictor](https://github.com/vive-code-lang/ffmpeg/blob/main/ports/ffmpeg/hpel/rows.vive) widens inputs before averaging and packing them. For a dot product, `lane.dot` preserves each full product until the word reduction. Multiplying first with `lane.mul` truncates each product to `k` bits.

## Load, store and check the result

A packed value uses the ordinary word calling convention. The lane operations are total and act on words. Loads and stores check the extent of the whole field, and a store also checks its value width. A grouped store publishes one complete field. If a short row must publish its valid prefix, first try a checked call window for the group, then process one element at a time if the window is refused.

The interpreter and constant folder share the [lane model](../Vive/Core/IR/Lanes.lean). The [C emitter](../Vive/C/Lanes.lean) uses vector operations on little-endian Clang targets and unsigned shifts and arithmetic on other targets. Clang chooses the machine instructions. Both paths use ordinary word alignment. Defining `VV_LANES_PORTABLE` selects the scalar C implementation.

From the repository root, run `python3 core/tests/integration/typed_lanes/check.py` with the Core tools built and Lake available. It checks the [word fixture](../tests/integration/typed_lanes/words.vive) at all three widths, including short destinations, against independent integer calculations, the interpreter and both C paths.
