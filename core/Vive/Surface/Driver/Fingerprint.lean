-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.ApiJson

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

private def schedule (bytes : ByteArray) (start : Nat) : Array UInt32 := Id.run do
  let mut words := Array.mkEmpty 64
  for i in [:16] do
    let offset := start + i*4
    let byte := fun j => bytes[offset+j]!.toUInt32
    words := words.push ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  for i in [16:64] do
    let x := words[i-15]!; let y := words[i-2]!
    let s0 := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
    let s1 := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
    words := words.push (words[i-16]! + s0 + words[i-7]! + s1)
  return words

private structure Digest where
  (a b c d e f g h : UInt32)

private def Digest.compress (base : Digest) (words : Array UInt32) : Digest := Id.run do
  let mut s := base
  for word in words, k in constants do
    let choice := (s.e &&& s.f) ^^^ (~~~s.e &&& s.g)
    let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
    let t1 := s.h + (rotate s.e 6 ^^^ rotate s.e 11 ^^^ rotate s.e 25) + choice + k + word
    let t2 := (rotate s.a 2 ^^^ rotate s.a 13 ^^^ rotate s.a 22) + majority
    s := ⟨t1+t2,s.a,s.b,s.c,s.d+t1,s.e,s.f,s.g⟩
  return ⟨base.a+s.a,base.b+s.b,base.c+s.c,base.d+s.d,
          base.e+s.e,base.f+s.f,base.g+s.g,base.h+s.h⟩

/-- SHA-256 of the selected semantic interface, as specified by the original public API. -/
def apiFingerprint (contract : Json) : String := Id.run do
  let source := (canonicalJson contract).toUTF8
  let mut padded := source.push 0x80
  while padded.size % 64 != 56 do padded := padded.push 0
  let bits := (source.size*8).toUInt64
  for i in [:8] do padded := padded.push ((bits >>> (8*(7-i)).toUInt64).toUInt8)
  let mut digest : Digest := ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                              0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩
  for block in [:padded.size/64] do
    digest := digest.compress (schedule padded (block*64))
  let output := [digest.a,digest.b,digest.c,digest.d,digest.e,digest.f,digest.g,digest.h]
  return String.join (output.map fun word =>
    let hex := Nat.toDigits 16 word.toNat
    (String.mk (List.replicate (8-hex.length) '0' ++ hex)).toLower)

end Vive.Surface.Driver
