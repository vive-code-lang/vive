# Porting integer loops over buffers

`buffers.py` translates the selected Clang function bodies into checked
logical Surface. The author supplies the byte views that the C API actually
owns. Clang supplies the pointee types, integer conversions and structure
layout. The output has no FFI operations. Use `-o FILE` for a maintained module
so imports of standard Surface arithmetic use relative paths.

```sh
tool=ports/ffmpeg/authoring/lift
python3 "$tool/buffers.py" "$ffmpeg/libavutil/fixed_dsp.c" "$tool/cases/fixed_dsp.json" \
    -I "$ffmpeg" -I "$configured" --cflag=-Wno-pointer-sign -o /tmp/fixed.vive
core/.lake/build/bin/vive check /tmp/fixed.vive
python3 "$tool/check_buffers.py" --source "$ffmpeg" --stock "$configured"
```

Each row in the JSON file names one C function, its resulting Surface
procedure and a binding for each C pointer parameter. For example, the
reverse multiply can write into one of its input arrays. For a caller that
owns one writable span containing all three vectors, use this binding:

```json
{"function":"vector_fmul_reverse_c","name":"reverse",
 "views":{"dst":"arena@dstAt","src0":"arena@leftAt","src1":"arena@rightAt"}}
```

This produces a single `mutbytes` argument. Every read sees the stores already
made to overlapping bytes, including when a source traverses the shared span
backwards. Use distinct view names for disjoint storage. A view becomes
writable if any of its pointer parameters can write. The host must have that
permission for the entire supplied view. A null binding specializes a
pointer-presence branch and removes the corresponding parameter. A reachable
dereference of a null binding rejects the lift.

Scalar arguments and each distinct view appear in their first C parameter
position. The named byte offsets follow in first-use order. The final
`nativeBig` word selects the C target's byte order for multibyte reads and
writes. All scalar arguments use the sign- or zero-extended C value. The
checked native export expects the usual base address and byte count for each
view. Structure offsets come from the selected Clang target. Revisit them when
porting code whose public layout varies between supported targets.

The buffered subset adds ordinary scalar and pointer locals, direct field
access on a bound structure, multidimensional fixed-size integer arrays, indexed
reads and writes, typed pointer offsets, prefix/postfix updates, sequenced
comma statements, if/else, conditional expressions, early returns and
counted loops. Both the containing view and an embedded array's extent bound
each dimension of an access. A packed, may-alias wrapper with a single
integer field can read or write unaligned words on a byte view. Integer stores
write exactly the destination width. Shift
direction, sign extension, and changes to pointer positions follow the typed
C expression. A direct call can include a pure scalar function whose body
the scalar lifter supports. Signed division and remainder use the standard
`signed_divmod` procedure. Compiler-recognized byte copies use checked byte
views, including the standard fortified form with a known destination.

FFmpeg’s fixed-endian macros can select different C bodies according to the
configured target. The lift preserves that selection. When maintaining a
cross-target module, use Surface’s explicit packed byte orders for format data.

Interfaces with externally retained pointers, user-defined allocation,
general unions, bit fields, global mutable state, volatile/atomic accesses,
indirect calls, floating point and inline assembly need separate treatment.
For deployed providers, simplify the translated code in Surface and qualify
the actual FFmpeg public entry or registered callback. The unedited lift can
remain an independent differential alongside the original C.

The native differential also exercises TEA/XTEA key setup, both packed byte
orders, ECB and CBC decryption against FFmpeg’s public APIs. The Blowfish
case traverses four substitution tables inside the original public context;
its input and output words can name the same cell or a cell inside the key.
