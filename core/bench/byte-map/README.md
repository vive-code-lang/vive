# Checked maps over packed bytes

```vive
private proc invert in sample:word ok = err =
  xor sample sample 255
  return ok
end

map invert_samples u8 u16le invert
```

`invert_samples` is an ordinary public procedure with `src:bytes`, `dst:mutbytes`, and a vacant word result. It reads each unsigned source element, calls `invert`, and writes the transformed value in the destination layout. All seven layouts are available in either position: `u8`, `u16le`, `u16be`, `u32le`, `u32be`, `u64le` and `u64be`.

An incomplete source element or insufficient destination space refuses before any write. A mapper refusal, fault or out-of-range destination value leaves the current element untouched and retains the successfully written prefix. A successful call returns the number of destination bytes written. Both byte views remain with the caller on either normal exit. The C ABI checks mutable aliasing when the program enters the host boundary.

Core constructs and checks a reference loop from the declaration. Native emission can use one preflight and an unaligned-safe loop because it only replaces the canonical checked body. Run the reference and native comparisons from `core/`:

```sh
lake env lean --run bench/byte-map/Reference.lean
python3 bench/byte-map/native.py --sanitize
```
