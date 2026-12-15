-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Document

namespace Vive.Surface.Driver
open Lean

private def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rotate (word n : UInt32) := (word >>> n) ||| (word <<< (32-n))

private structure Digest where
  (a b c d e f g h : UInt32)

private def Digest.compress (base : Digest) (bytes : ByteArray) (block : Fin (bytes.size / 64)) : Digest :=
  round (Array.mkEmpty 64) base.a base.b base.c base.d base.e base.f base.g base.h
where
  round (words : Array UInt32) (a b c d e f g h : UInt32) : Digest :=
    let i := words.size
    if _ : i < constants.size then
      let word := if _ : i < 16 then
        let offset := block.val*64 + i*4
        let byte := fun j : Fin 4 => bytes[offset+j.val].toUInt32
        (byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3
      else
        let x := words[i-15]; let y := words[i-2]
        let s0 := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
        let s1 := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
        words[i-16] + s0 + words[i-7] + s1
      let choice := (e &&& f) ^^^ (~~~e &&& g)
      let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t1 := h + (rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25) + choice + constants[i] + word
      let t2 := (rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22) + majority
      round (words.push word) (t1+t2) a b c (d+t1) e f g
    else ⟨base.a+a,base.b+b,base.c+c,base.d+d,base.e+e,base.f+f,base.g+g,base.h+h⟩
  termination_by constants.size - words.size

/-- SHA-256 of the selected semantic interface, as specified by the original public API. -/
def apiFingerprint (contract : Json) : String := Id.run do
  let source := (JsonOutput.canonical contract).toUTF8
  let bits := (source.size*8).toUInt64
  let mut padded := source.push 0x80
  while padded.size % 64 != 56 do padded := padded.push 0
  for i in [:8] do padded := padded.push ((bits >>> (8*(7-i)).toUInt64).toUInt8)
  let mut digest : Digest := ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                              0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩
  for h : block in [:padded.size/64] do
    digest := digest.compress padded ⟨block,h.2.1⟩
  let output := [digest.a,digest.b,digest.c,digest.d,digest.e,digest.f,digest.g,digest.h]
  return String.join (output.map fun word =>
    let hex := Nat.toDigits 16 word.toNat
    (String.mk (List.replicate (8-hex.length) '0' ++ hex)).toLower)

end Vive.Surface.Driver
