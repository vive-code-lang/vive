-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.PartitionPoint

/-! The compiler counts Unicode scalars, the editor counts UTF-16
    units and string slices address UTF-8 bytes. These offsets advance
    together between multibyte characters. -/
namespace Vive.Source.Encoding

/-- Three zero-based offsets of the same boundary in the text. -/
structure Offset where
  scalar : Nat
  byte : Nat
  utf16 : Nat
  deriving Inhabited

@[inline] def Offset.shift (p : Offset) (n : Nat) : Offset :=
  ⟨p.scalar+n,p.byte+n,p.utf16+n⟩

def units (c : Char) : Nat := if c.val ≤ 0xffff then 1 else 2

structure Wide where
  start : Offset
  character : Char
  deriving Inhabited

@[inline] def Wide.after (w : Wide) : Offset :=
  ⟨w.start.scalar+1,w.start.byte+w.character.utf8Size,w.start.utf16+units w.character⟩

/-- Find the last multibyte character that started before the
    requested offset. A position inside it selects its end. -/
@[inline] def locate (wide : Array Wide) (measure : Offset → Nat) (n : Nat) : Offset :=
  let cut := Analysis.partitionPoint wide (fun w => measure w.start < n)
  if cut == 0 then ⟨n,n,n⟩ else
    let p := wide[cut-1]!.after
    p.shift (n - measure p)

/-- Visit line feeds and multibyte characters in a single pass. Between
    the last multibyte character's end (`base`) and byte `i`, all three
    coordinates advance by the same amount. -/
@[specialize] def scan (text : String) (origin : Offset → α) (i : Nat)
    (base : Offset) (starts : Array α) (wide : Array Wide) : Array α × Array Wide :=
  if h : i < text.utf8ByteSize then
    let b := text.getUtf8Byte i h
    if b < 128 then
      let starts := if b == '\n'.toNat.toUInt8 then starts.push (origin (base.shift (i+1-base.byte))) else starts
      scan text origin (i+1) base starts wide
    else
      let c := text.get ⟨i⟩
      have := (text.get ⟨i⟩).utf8Size_pos
      let w : Wide := ⟨base.shift (i-base.byte),c⟩
      scan text origin (i+c.utf8Size) w.after starts (wide.push w)
  else (starts,wide)
termination_by text.utf8ByteSize - i

@[inline] def index (text : String) (origin : Offset → α) : Array α × Array Wide :=
  scan text origin 0 default #[origin default] #[]

end Vive.Source.Encoding
