# Source sketches

These are proposed spellings of complete physical modules. The arithmetic, ownership and failure rules are described in the [design](README.md). The counter charges all code in each block, including the two helper definitions in the FFmpeg probe module. For an unchanged data-only control the block shows the declarations whose costs survive the payload exclusion.

### `core/std/crc32_portable.vive`

```vive
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import crc32_step.vive

# Continue a reflected IEEE CRC32. The caller chooses initial/final XOR values.
fn crc32_ieee_update_portable(src: bytes, edit crc: word)
  crc &= 0xffffffff
  for octet in src
    index = (crc ^ octet) & 255
    crc32_ieee_step8(edit index)?
    crc = (crc >> 8) ^ index
```

### `core/std/crc32_step.vive`

```vive
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# Advance the input word by eight reflected IEEE CRC32 steps with polynomial
# 0xedb88320. The same recurrence applies above the byte-table range.
@tabulate(u32, 256)
fn crc32_ieee_step8(edit value: word)
  repeat 8
    bit = value & 1
    value = (value >> 1) ^ (if bit then 0xedb88320 else 0)
```

### `core/std/boxed_slice.vive`

```vive
import slice.vive
import vector_transfer.vive

# A fixed-length owning slice. Conversion back to a vector moves its buffer
# directly, with capacity equal to the slice length.
private record BoxedSlice<T> data:Vector<T>

fn vector_into_boxed_slice<T>(take vec: Vector<T>) -> boxed: BoxedSlice<T> ! vec
  vector_shrink_to_fit(edit vec)?
  BoxedSlice(move vec)

fn boxed_slice_view<T>(boxed: ref<BoxedSlice<T>>) -> view: slice<T>@boxed
  vector_slice(&boxed.data, 0, boxed.data.len)?

fn boxed_slice_into_vec<T>(take boxed: BoxedSlice<T>) -> vec: Vector<T> ! vec
  move boxed.data
```

### `ports/defradb/uvarint/read.vive`

```vive
fn read_uvarint(input: bytes) -> width value: word ! width value
  width, value = 0, 0
  first = input[0]?
  if first < 240 return 1, first
  # F8 through FF accept one through eight payload bytes, including leading zeros.
  width, value, bias = if first <= 247 then (2, first - 240, 240) else (first - 246, 0, 0)
  for i in 1..width
    value = (value <<% 8) +% input[i]?
  return width, value +% bias
```

### `ports/defradb/docid/text.vive`

```vive
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

fn docid_text_valid(id: bytes)
  guard id.len == 40 && id.u32be[0]? == 0x6261652d
  for i in 4..id.len
    ch = id[i]?
    guard if i in [12,17,22,27] then ch == 45 else ch in 48..58 || ch in 97..103
```

### `ports/ffmpeg/dnxhd/quant.vive`

```vive
# SPDX-License-Identifier: LGPL-2.1-or-later
# VC-3 scales each of the 64 quantization weights by an 11-bit macroblock value.

fn dnxhd_scale_weights(weights: bytes, dst: mutbytes, qscale big_endian: word)
  guard weights.len >= 64 && dst.len >= 256 && qscale <= 2047
  for i in 0..64
    dst.u32(big_endian)[4*i]? = weights[i]? * qscale
```

### `ports/ffmpeg/aiff/packet.vive`

```vive
# SPDX-License-Identifier: LGPL-2.1-or-later
# AIFF packet scheduling from FFmpeg 8.1.1. Copyright (c) 2006 Patrick Guimond.

# Compressed block codecs request one block. PCM rounds down to a block
# boundary. The final physical packet may contain part of a sample.
fn aiff_packet_request(left align single: word) -> size: word
  guard left > 0 && align > 0
  target = align
  if single == 0
    blocks = 4096 / align
    guard blocks > 0
    target = blocks * align
  min(left, target)

# FFmpeg clears the corrupt flag from the requested size, including a short
# AVIO read. Duration counts only complete blocks actually returned.
fn aiff_packet_finish(request received align block_duration: word) -> whole duration: word
  (word(request >= align), (received / align)? *% block_duration)
```

### `core/std/byte_io.vive`

```vive
# Preserve an element when a byte map only rearranges or re-encodes it.
fn word_identity(element: word) = ()

fn read_le16(src: bytes, offset: word) -> value: word = src.u16le[offset]?
fn read_le32(src: bytes, offset: word) -> value: word = src.u32le[offset]?
fn write_le16(dst: mutbytes, offset value: word)
  dst.u16le[offset]? = value
fn write_le32(dst: mutbytes, offset value: word)
  dst.u32le[offset]? = value

# A zero order selects little endian and a nonzero order selects big endian.
fn read_u16_order(src: bytes, offset big: word) -> value: word = src.u16(big)[offset]?

# Read or write one 32-bit word at a byte offset. A zero order selects
# little endian and a nonzero order selects big endian.
fn read_u32_order(src: bytes, offset big: word) -> value: word = src.u32(big)[offset]?
fn write_u32_order(dst: mutbytes, offset big value: word)
  dst.u32(big)[offset]? = value

# A signed halfword is represented as a sign-extended word. Reject a write
# outside [-32768, 32767] before touching the destination.
fn read_i16_order(src: bytes, offset big: word) -> value: word = sext(read_u16_order(src, offset, big)?, 16)
fn write_i16_order(dst: mutbytes, offset value big: word)
  guard sext(value, 16) == value
  dst.u16(big)[offset]? = value & 65535
```

### `core/std/byte_swap.vive`

```vive
import byte_io.vive

# Reverse the bytes within each element.
map byte_swap16 u16le u16be word_identity
map byte_swap32 u32le u32be word_identity
map byte_swap64 u64le u64be word_identity
```

### `ports/defradb/natural_graphql_window/window.vive`

```vive
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# Go tests its wrapping endpoint once per Next call. Consuming the offset
# happens inside that call, so only the first poll and polls after a yield
# can stop at the endpoint.
fn collection_window(limit offset consumed: word) -> action: word
  if limit != 0 && (consumed == 0 || offset < consumed) && limit +% offset <= consumed return 0
  if consumed +% 1 <= offset return 1
  2
```

### `ports/ffmpeg/avutil/decimal.vive`

```vive
# SPDX-License-Identifier: LGPL-2.1-or-later

# Write an optional sign followed by an unsigned magnitude, including zero.
fn ff_decimal(dst: mutbytes, at magnitude negative: word) -> end: word
  pos = at
  if negative
    dst[pos]? = 45
    pos +%= 1
  value = magnitude
  repeat
    pos +%= 1
    value /= 10
  until value == 0
  walk, value = pos, magnitude
  repeat
    value, digit = divmod(value, 10)
    walk -%= 1
    dst[walk]? = digit + 48
  until value == 0
  pos
```

### `ports/ffmpeg/mpaudio/huffman_tables.vive`

```vive
# FFmpeg n8.1.1 239f2c733de417201d7ad3b3b8b0d9b63285b2b1, libavcodec/mpegaudiodec_common.c.
# MPEG audio codebook data and this representation: LGPL-2.1-or-later.
# Copyright (c) 2002 Fabrice Bellard. See ../upstream/licenses/COPYING.LGPLv2.1.
# Generated by huffman_tablegen.py. Values below 32768 are nodes; other values are leaves.

table mp3_huff_root u16
end

table mp3_huff_linbits u8
end

table mp3_huff_edge u16
end
```

### `ports/ffmpeg/imagepipe/formats.vive`

```vive
# SPDX-License-Identifier: LGPL-2.1-or-later
import ../../../core/std/byte_io.vive

private fn bytes.at(src: bytes, offset: word, pattern: bytes) -> yes: bool
  guard offset <= src.len && pattern.len <= src.len-offset else return false
  for i in 0..pattern.len
    if src[offset+i]? != pattern[i]? return false
  true

private fn round_up(x alignment: word) -> result: word
  (x +% (alignment -% 1)) & (0 -% alignment)

# Several formats return the extension score plus one for a four-byte signature.
private fn imagepipe_signature(src: bytes, magic: word) -> score: word
  if (src.u32be[0] or return 0) == magic then 51 else 0

signature probe(src: bytes, logical: word) -> score: word

# Cintel RAW starts with the four-byte DVCC tag.
fn imagepipe_cri: probe = if src.at(0, b"\x01\0\0\0\x04\0\0\0DVCC") then 99 else 0

# OpenEXR stores its signature little endian.
fn imagepipe_exr: probe = imagepipe_signature(src, 0x762f3101)?

# JPEG XS SOC and PIH markers.
fn imagepipe_jpegxs: probe = imagepipe_signature(src, 0xff10ff50)?

# Pictor stores 0x1234 little endian.
fn imagepipe_pictor: probe = if src.at(0, b"\x34\x12") then 12 else 0

# The supported PGX byte-order prefix is "PG ML ".
fn imagepipe_pgx: probe = if src.at(0, b"PG ML ") then 51 else 0

# Sun rasterfile magic.
fn imagepipe_sunrast: probe = imagepipe_signature(src, 0x59a66a95)?

# Radiance header "#?RADIANCE" followed by a newline.
fn imagepipe_hdr: probe = if src.at(0, b"#?RADIANCE\n") then 100 else 0

# X PixMap C source begins with "/* XPM */".
fn imagepipe_xpm: probe = if src.at(0, b"/* XPM */") then 99 else 0

# Vizrt Binary Image version 3.4.
fn imagepipe_vbn: probe = if src.at(0, b"\x1e\xf1\x0d\x90\x03\0\0\0\x04\0\0\0") then 99 else 0

# DDS header size is 124, with nonzero flags and height.
fn imagepipe_dds: probe
  on fail return 0
  guard src.at(0,b"DDS |\0\0\0") && src.u32le[8]? != 0 && src.u32le[12]? != 0
  99

# Accept the JP2 signature box or a JPEG 2000 SOC/SIZ codestream.
fn imagepipe_j2k: probe
  if src.at(0,b"\0\0\0\x0cjP  ") || src.at(0,b"\xff\x4f\xff\x51") then 51 else 0

# The TIFF byte-order mark selects the encoding of magic 42.
fn imagepipe_tiff: probe
  if src.at(0,b"II*\0") || src.at(0,b"MM\0*") then 51 else 0

# GIF87a and GIF89a require a nonempty logical screen.
fn imagepipe_gif: probe
  on fail return 0
  guard (src.at(0,b"GIF87a") || src.at(0,b"GIF89a")) && src.u16le[6]? != 0 && src.u16le[8]? != 0
  99

# QOI requires nonzero image size, three or four channels, and a known color space.
fn imagepipe_qoi: probe
  on fail return 0
  guard src.at(0,b"qoif") && src.u32be[4]? != 0 && src.u32be[8]? != 0
  guard src[12]? in [3,4] && src[13]? <= 1
  99

# SGI magic, compression flag, component size, and dimension count.
fn imagepipe_sgi: probe
  on fail return 0
  guard src.u16be[0]? == 474 && src[2]? <= 1 && src[3]? in 1..4 && src.u16be[4]? in 1..8
  51

# DPX accepts either byte order and positive signed 32-bit dimensions.
fn imagepipe_dpx: probe
  on fail return 0
  guard logical >= 780
  order = match src.u32be[0]? { 0x53445058 => 1, 0x58504453 => 0, _ => return 0 }
  guard read_u32_order(src,772,order)? in 1..0x80000000 && read_u32_order(src,776,order)? in 1..0x80000000
  51

# Check PCD_OPA at the start or PCD_IPI on the next sector.
fn imagepipe_photocd: probe
  if src.at(0,b"PCD_OPA") || logical >= 2055 && src.at(2048,b"PCD_IPI") then 99 else 0

# The X10 comment scores higher than the ordinary #define prefix.
fn imagepipe_xbm: probe
  if src.at(0,b"/* XBM X10 format */") return 100
  if src.at(0,b"#define") then 99 else 0

# PCX reserved bytes 74–127 can lower the score of an otherwise valid header.
fn imagepipe_pcx: probe
  on fail return 0
  guard logical >= 128 && src[0]? == 10 && src[1]? <= 5 && src[2]? <= 1 && src[3]? in [1,2,4,8]
  guard src.u16le[4]? <= src.u16le[8]? && src.u16le[6]? <= src.u16le[10]? && src[64]? == 0
  for i in 74..128
    if src[i]? != 0 return 12
  51

private fn imagepipe_qdraw_marker(src: bytes, base: word) -> yes: word
  on fail return 0
  guard src.u16be[base +% 6]? != 0
  v = src.u64be[base +% 8]?
  word(v >> 48 != 0 && v & 0xffffffffffff == 0x001102ff0c00)

# PSD version one earns two further points for zero reserved bytes and an admitted color mode.
fn imagepipe_psd: probe
  on fail return 0
  guard src.at(0,b"8BPS\0\x01")
  reserved = src.u32be[6]? == 0 && src.u16be[10]? == 0
  mode = src.u16be[24]?
  52 + word(reserved) + word(mode <= 9 && mode != 5 && mode != 6)

# A PICT header after a 512-byte file prefix scores higher than its bare form.
fn imagepipe_qdraw: probe
  if logical >= 528 && imagepipe_qdraw_marker(src,512)? != 0 return 75
  if imagepipe_qdraw_marker(src,0)? != 0 then 12 else 0

# GEM version/dimensions/plane count admit the header. Extended tags STTT, TIMG or XIMG raise its score.
fn imagepipe_gem: probe
  on fail return 0
  guard src.u16be[0]? in 1..4 && src.u16be[2]? in 8..780 && src.u16be[4]? in 1..33 && src.u16be[6]? in 1..9
  for i in 4..8
    guard src.u16be[2*i]? != 0
  if (src.u32be[16] or return 12) in [0x53545454,0x54494d47,0x58494d47] then 51 else 12

# SVG admits a direct tag or one at the start of a line following an XML declaration or comment.
fn imagepipe_svg: probe
  on fail return 0
  i = 0
  while i < logical && src[i]? in [9,10,11,12,13,32]
    i += 1
  guard i < logical && logical-i > 5
  if src.at(i,b"<svg") return 51
  guard src.at(i,b"<!--") || src.at(0,b"<?xml")
  while i < logical
    c = src[i]?
    guard c != 0
    if c in [10,13]
      while i < logical && src[i]? == 13
        i += 1
      guard i < logical
      if src[i]? == 10
        i += 1
      guard logical-i > 4
      if src.at(i,b"<svg") return 51
    else
      i += 1
  0

private fn imagepipe_xwd_unit(value: word)
  guard value in [8,16,32]

# Use the full-width padded scanline size so a forged width cannot wrap to zero.
fn imagepipe_xwd: probe
  on fail return 0
  guard logical >= 100 && src.u32be[0]? >= 100 && src.u32be[4]? == 7 && src.u32be[8]? == 2
  guard src.u32be[12]? in 1..33
  width = src.u32be[16]?
  guard width != 0 && src.u32be[20]? != 0 && src.u32be[28]? <= 1
  imagepipe_xwd_unit(src.u32be[32]?)?
  guard src.u32be[36]? <= 1
  pad = src.u32be[40]?
  imagepipe_xwd_unit(pad)?
  bpp = src.u32be[44]?
  guard bpp in 1..33 && src.u32be[68]? <= 256
  line = src.u32be[48]?
  guard round_up(width*bpp, pad)/8 <= line
  51

# WebP is a RIFF container with the WEBP type at byte eight.
fn imagepipe_webp: probe
  if src.at(0,b"RIFF") && src.at(8,b"WEBP") then 99 else 0
```

### `ports/ffmpeg/g711.vive`

```vive
# G.711 carries a sign, a three-bit segment and a four-bit position within it.
# The two laws differ in their bit masks, their bias and their first segment.
private fn g711_expand(edit sample: word, alaw: word)
  sign = sample & 0x80
  bits = sample ^ (if alaw then 0x55 else 0xff)
  segment = (bits >> 4) & 7
  fraction = bits & 15
  if alaw
    sample = fraction * 16 + 8
    if segment != 0
      sample = (sample + 256) << (segment-1)
  else
    sample = ((fraction*8 + 132) << segment) - 132
  if sign == 0
    sample = (0 -% sample) & 0xffff

# Encode on the signed 14-bit grid. At a segment boundary the adjacent
# reconstructed levels have different spacing; use their actual midpoint.
private fn g711_compand(edit sample: word, alaw: word)
  sign = sample & 0x8000
  if sign != 0
    sample = (65536 -% sample) +% 3
  sample &= 0xfffc
  if alaw == 0
    sample += 132
  mask = (if alaw then 0x55 else 0x7f) + (if sign then 0 else 0x80)
  if sample >= 32768
    sample = 127 ^ mask
    return
  level, segment = sample, 0
  for shift in [4,2,1]
    if level >= (128 << shift)
      level >>= shift
      segment += shift
  if alaw && segment == 0
    sample = level >> 4
  else
    sample = (segment << 4) | ((level >> 3) & 15)
    if level == 128 && segment != 0 && (alaw == 0 || segment != 1)
      sample -= 1
  sample ^= mask

# Each byte or 14-bit PCM bucket has one checked scalar result.
static for (law, a) in [(mulaw,0), (alaw,1)]
  @tabulate(u16,256)
  private fn expand_{law}(edit sample: word) = g711_expand(edit sample,a)?
  @tabulate(u8,16384)
  private fn compand_{law}(edit sample: word)
    sample <<%= 2
    g711_compand(edit sample,a)?

  # G.711 quantizes the high fourteen bits of each S16LE sample.
  private fn encode_{law}_sample(edit sample: word)
    sample >>= 2
    compand_{law}(edit sample)?

  map decode_{law} u8 u16le expand_{law}
  map encode_{law} u16le u8 encode_{law}_sample
```

### `core/std/vector_pop_if.vive`

```vive
import owned_vector.vive

# The original backing stays inside the decision until the caller settles the tail.
resource VectorPopIf<T> vec:Vector<T>

fn vector_pop_if<T>(take vec: Vector<T>) -> decision: VectorPopIf<T>, tail: T ! vec
  tail = buffer.take(edit vec)?
  return VectorPopIf(move vec), move tail

# Taking the tail opened exactly one slot. Refill uses that existing capacity.
fn vector_pop_if_keep<T>(take decision: VectorPopIf<T>, take tail: T) -> vec: Vector<T> ! vec
  vec = move decision.vec
  retry
    buffer.put(edit vec, move tail) or retry
  return move vec

fn vector_pop_if_remove<T>(take decision: VectorPopIf<T>) -> vec: Vector<T> ! vec
  move decision.vec
```

### `ports/defradb/cursor/backward_next.vive`

```vive
# Decide what a backward next() needs from the host. Fill an indexed page
# in a temporary buffer (0) or scan into the persistent window (1). After
# filling, emit the front document (2) or mark the node drained (3).
fn backward_next(take populated state indexed count: word) -> action: word ! action
  if populated == 0 return word(indexed == 0)
  match state
    0 => if count == 0 then 3 else 2
    1 => 3
    _ => fail 4
```
